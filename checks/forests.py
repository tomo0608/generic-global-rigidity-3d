"""Exact signed rooted-forest test for generic global rigidity in R^3.

Vertices are 1,...,n. The input is a simple undirected graph.
No dependencies beyond Python 3.8+. Intended for small examples.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def sign(perm):
    return (-1) ** sum(x > y for i, y in enumerate(perm) for x in perm[:i])


def add_counts(a, b):
    return tuple(x+y for x, y in zip(a, b))


def multiply(a, b):
    out = Counter()
    for h, x in a.items():
        for k, y in b.items():
            out[add_counts(h, k)] += x*y
    return {h: x for h, x in out.items() if x}


def zero(n):
    return (0,) * (3*(n-4))


def local(n, edges):
    """Signed counts for a sorted set of 3n-6 edges in the three local forests."""
    slots = [(c, u) for c in range(1, 4) for u in range(c+1, n+1)]
    assert len(edges) == len(slots)
    choices = []
    for c, u in slots:
        opts = []
        for i, (a, b) in enumerate(edges):
            if u not in (a, b):
                continue
            v = a+b-u
            # Mark the child (+) or its parent (-). Only anchor c+1 is allowed.
            marks = [(w, s) for w, s in ((u, 1), (v, -1)) if w > 4 or w == c+1]
            if marks:
                opts.append((i, v, marks))
        choices.append(opts)
    order = sorted(range(len(slots)), key=lambda k: len(choices[k]))
    parents = [{}, {}, {}, {}]
    perm = [0]*len(slots)
    used = set()
    hist = list(zero(n))
    out = Counter()

    def visit(j, s):
        if j == len(slots):
            out[tuple(hist)] += s*sign(perm)
            return
        k = order[j]
        c, u = slots[k]
        for i, v, marks in choices[k]:
            if i in used:
                continue
            w = v
            while w in parents[c]:
                w = parents[c][w]
            if w == u:
                continue
            parents[c][u] = v
            used.add(i)
            perm[k] = i
            for mark, delta in marks:
                if mark > 4:
                    h = 3*(mark-5)+c-1
                    hist[h] += 1
                visit(j+1, s*delta)
                if mark > 4:
                    hist[h] -= 1
            used.remove(i)
            del parents[c][u]
    visit(0, 1)
    return {h: x for h, x in out.items() if x}


def balance(n, layers, count):
    """Return the nonzero signed totals indexed by the aggregate histogram."""
    return minor_counts(n, tuple(zip(range(5, n+1), layers)), tuple(range(5, n+1)), count)


def rooted_sign(arcs, columns):
    """Orient the undirected edges towards the complement of columns."""
    seen = set(range(1, 5))
    active = set(columns)
    seen.update(v for edge in arcs for v in edge if v not in active)
    children = [None]*len(arcs)
    factor = 1
    for _ in arcs:
        for i, (u, v) in enumerate(arcs):
            if (u in seen) != (v in seen):
                if u in seen:
                    u, v = v, u
                    factor *= -1
                children[i] = u
                seen.add(u)
                break
        else:
            return 0
    return factor * sign(children)


def minor_counts(n, rows, columns, count):
    options = []
    for u, layer in rows:
        row = []
        for j, edge in enumerate(layer):
            if u in edge:
                hist = count(layer[:j]+layer[j+1:])
                if hist:
                    row.append((sum(edge)-u, (-1)**j, hist))
        options.append(row)
    out = Counter()
    for arcs in product(*options):
        orient = rooted_sign([(row[0], arc[0]) for row, arc in zip(rows, arcs)], columns)
        if not orient:
            continue
        cur = {zero(n): orient}
        for _, s, hist in arcs:
            cur = multiply(cur, hist)
            if s < 0:
                cur = {h: -x for h, x in cur.items()}
        out.update(cur)
    return {h: x for h, x in out.items() if x}


def witness(n, edges):
    """Return None on failure, otherwise (basis, extra edges, histogram, imbalance)."""
    edges = tuple(sorted(set(tuple(sorted(e)) for e in edges)))
    if n < 0 or any(not (1 <= a < b <= n) for a, b in edges):
        raise ValueError('expected a simple graph on 1,...,n')
    if n <= 4:
        return (edges, (), (), 1) if len(edges) == n*(n-1)//2 else None
    r = 3*n-6
    if len(edges) <= r:
        return None

    @lru_cache(None)
    def count(subset):
        return local(n, subset)

    for base in combinations(edges, r):
        if not count(base):
            continue
        extras = tuple(e for e in edges if e not in base)
        for chosen in product(extras, repeat=n-4):
            layers = [tuple(sorted(base+(f,))) for f in chosen]
            result = balance(n, layers, count)
            if result:
                h = min(result)
                return base, chosen, h, result[h]
        return None  # Any single valid base suffices.
    return None


def shared_nullity(n, edges, base):
    """Section 4. Requires a valid local basis, and n >= 5."""
    base = tuple(sorted(base))
    edges = set(edges)
    count = lru_cache(None)(lambda b: local(n, b))
    if (n < 5 or len(set(base)) != 3*n-6 or len(base) != 3*n-6 or
            not set(base) <= edges or not count(base)):
        raise ValueError("a local basis on at least five vertices is required")
    free = range(5, n+1)
    layers = [tuple(sorted(base+(f,))) for f in sorted(edges-set(base))]
    for k in range(n-4, 0, -1):
        for rows in combinations(product(free, layers), k):
            for cols in combinations(free, k):
                if minor_counts(n, rows, cols, count):
                    return n-k
    return n


if __name__ == '__main__':
    import json, sys
    graph = json.load(sys.stdin)
    print(json.dumps(witness(graph['n'], graph['edges'])))
