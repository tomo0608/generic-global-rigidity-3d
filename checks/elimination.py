"""Exact reference implementation of the vertex elimination criterion.

Python 3.10+ with the standard library. Graphs are simple and zero based.
A modular minor only proves a lower bound. Upper bounds are certified by
4-shellable covers. The exhaustive fallback is exponential, unlike the
local rank algorithm cited in the paper.
"""
from itertools import combinations
from random import Random


def pairs(vertices):
    return set(combinations(sorted(vertices), 2))


def adjacency(vertices, edges):
    nb = {v: set() for v in vertices}
    for a, b in edges:
        nb[a].add(b)
        nb[b].add(a)
    return nb


def separator(vertices, nb):
    # It suffices to test exactly three deletions for order at least five.
    for deleted in combinations(sorted(vertices), 3):
        rest = vertices.difference(deleted)
        todo = [rest.pop()]
        while todo and rest:
            hit = nb[todo.pop()] & rest
            rest -= hit
            todo.extend(hit)
        if rest:
            return deleted
    return None


def modular_rows(vertices, edges, seed=758):
    """Return one evaluation of rigidity rows over a prime field."""
    rng = Random(seed)
    p = {v: [rng.randrange(1000003) for _ in range(3)] for v in sorted(vertices)}
    return {(a, b): [((v == a) - (v == b)) * (p[a][j] - p[b][j])
                     for v in sorted(vertices) for j in range(3)]
            for a, b in edges}


def reduce_row(row, pivots):
    prime = 1000003
    row = [x % prime for x in row]
    for j in sorted(pivots):
        c = row[j]
        if c:
            row = [(x - c*y) % prime for x, y in zip(row, pivots[j])]
    return row


def basis(rows, edges, track=False):
    """With tracking, return also the union of fundamental circuit supports."""
    prime = 1000003
    order = sorted(edges)
    pivots = {}
    covered = set()
    for i, e in enumerate(order):
        row = rows[e]
        if track:
            row = row + [int(i == j) for j in range(len(order))]
        reduced = reduce_row(row, pivots)
        j = next((j for j in range(len(rows[e])) if reduced[j]), None)
        if j is None:
            if track:
                covered.update(order[h] for h, x in enumerate(reduced[len(rows[e]):]) if x)
            continue
        c = pow(reduced[j], -1, prime)
        pivots[j] = [(x*c) % prime for x in reduced]
    return pivots, covered


def shell_bound(edges, blocks):
    """Any blocks in a valid order give an upper bound, even if not maximal."""
    todo = list(blocks)
    while todo:
        for i, block in enumerate(todo):
            others = set().union(*todo[:i], *todo[i+1:])
            if len(block & others) <= 4:
                todo.pop(i)
                break
        else:
            return None
    covered = set()
    cost = 0
    for block in blocks:
        assert len(block) >= 5
        new = pairs(block)
        cost += 3*len(block)-6-len(covered & new)
        covered |= new
    return cost+len(edges-covered)


def clique_bound(vertices, edges, closure):
    # In a true local closure, three points in a maximal clique identify
    # the entire clique via their common neighbors. In a bad specialization
    # the candidates still have to pass the shellability test.
    nb = adjacency(vertices, closure)
    blocks = set()
    for a, b in closure:
        for c in nb[a] & nb[b]:
            if c <= b:
                continue
            block = frozenset({a, b, c} | (nb[a] & nb[b] & nb[c]))
            if len(block) >= 5 and pairs(block) <= closure:
                blocks.add(block)
    return shell_bound(edges, list(blocks))


def exhaustive_rank(vertices, edges):
    """Jackson-Tanigawa Thm 1.2. Keep the longest proper sequence for each union."""
    indexed = {e: 1 << j for j, e in enumerate(sorted(pairs(vertices)))}
    blocks = [sum(indexed[e] for e in pairs(S))
              for S in combinations(sorted(vertices), 5)]
    level = {0}
    longest = {0: 0}
    length = 0
    while level:
        length += 1
        level = {u | b for u in level for b in blocks if (u | b) != u}
        for u in level:
            longest[u] = length
    independent = 0
    for e in sorted(edges):
        trial = independent | indexed[e]
        if all((u & ~trial).bit_count() >= k for u, k in longest.items()):
            independent = trial
    return independent.bit_count()


def local_rank(vertices, edges):
    if len(vertices) <= 4:
        return len(edges)
    top = min(len(edges), 3*len(vertices)-6)
    for seed in (758, 107, 5123):
        rows = modular_rows(vertices, pairs(vertices), seed)
        pivots, _ = basis(rows, edges)
        if len(pivots) == top:
            return top
        closure = edges | {e for e in rows.keys()-edges
                           if not any(reduce_row(rows[e], pivots))}
        if clique_bound(vertices, edges, closure) == len(pivots):
            return len(pivots)
    return exhaustive_rank(vertices, edges)


def redundant_failure(vertices, edges):
    target = 3*len(vertices)-6
    if len(edges) <= target:
        return 'edge_count'
    pivots, covered = basis(modular_rows(vertices, edges), edges, track=True)
    if len(pivots) < target:
        covered = set()
    # At full modular rank each covered edge admits a basis omitting it.
    for e in sorted(edges-covered):
        if local_rank(vertices, edges-{e}) < target:
            return e
    return None


def k55(vertices, nb):
    if len(vertices) != 10:
        return False
    left = nb[min(vertices)]
    right = vertices-left
    return (len(left) == 5 and all(nb[i] == right for i in left)
            and all(nb[i] == left for i in right))


def decide(n, edges):
    """Return a Boolean, an elimination trace and a stopping reason."""
    if type(n) is not int or n < 0:
        raise ValueError('n must be a nonnegative integer')
    vertices = set(range(n))
    E = set()
    for i, j in edges:
        if type(i) is not int or type(j) is not int or i not in vertices or j not in vertices or i == j:
            raise ValueError('expected distinct endpoints in range(n)')
        E.add(tuple(sorted((i, j))))
    trace = []
    while len(vertices) >= 5:
        nb = adjacency(vertices, E)
        sep = separator(vertices, nb)
        if sep is not None:
            return False, trace, ['separator', sep]
        if k55(vertices, nb):
            return False, trace, ['K5,5']
        fail = redundant_failure(vertices, E)
        if fail is not None:
            return False, trace, ['redundancy', fail]
        if len(vertices) == 5:
            break
        for v in sorted(vertices, key=lambda u: (len(nb[u]), u)):
            remaining = {e for e in E if v not in e}
            target = 3*(len(vertices)-1)-6
            if len(remaining) < target-1:
                continue
            s = target-local_rank(vertices-{v}, remaining)
            if s <= 1:
                fill = pairs(nb[v])-remaining
                trace.append(dict(vertex=v, freedom=s, fill=sorted(fill)))
                vertices.remove(v)
                E = remaining | fill
                break
        else:
            raise ArithmeticError('deletion bound violated')
    return E == pairs(vertices), trace, ['completeness', sorted(vertices)]


if __name__ == '__main__':
    import json
    import sys

    data = json.load(sys.stdin)
    result, trace, reason = decide(data['n'], data['edges'])
    print(json.dumps(dict(globally_rigid=result, trace=trace, stop=reason)))
