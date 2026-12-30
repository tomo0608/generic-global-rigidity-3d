"""Regression tests. Compare signed forest counts to direct exact minors."""
from itertools import combinations, product
from functools import lru_cache
from random import Random
from forests import balance, local, witness, shared_nullity, rooted_sign


def det(a):
    a = [row[:] for row in a]
    prev = s = 1
    for j in range(len(a)-1):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            s = -s
        pivot = a[j][j]
        for i in range(j+1, len(a)):
            for k in range(j+1, len(a)):
                a[i][k], rem = divmod(pivot*a[i][k] - a[i][j]*a[j][k], prev)
                assert rem == 0
        prev = pivot
    return s*a[-1][-1]


def direct(n, layers, values):
    # Use edge differences, exact cofactors, and a dense determinant.
    p = [None, (0,0,0), (1,0,0), (0,1,0), (0,0,1)]
    p += [values[i:i+3] for i in range(0, len(values), 3)]
    rows = []
    for u, layer in enumerate(layers, 5):
        matrix = [[((a == i)-(b == i))*(p[a][c]-p[b][c])
                   for c in range(3) for i in range(c+2, n+1)] for a,b in layer]
        row = [0]*(n+1)
        for j, (a,b) in enumerate(layer):
            if u in (a,b):
                coef = (-1)**j * det(matrix[:j]+matrix[j+1:])
                row[u] += coef
                row[a+b-u] -= coef
        rows.append(row[5:])
    return det(rows)


def evaluate(hist, values):
    total = 0
    for h, a in hist.items():
        for v, k in zip(values, h):
            a *= v**k
        total += a
    return total


def run():
    rng = Random(314159)
    for n in range(1, 6):
        edges = tuple(combinations(range(1,n+1), 2))
        assert witness(n, edges)
        if n > 1:
            assert witness(n, edges[1:]) is None
    n = 6
    edges = tuple(combinations(range(1,7), 2))
    count = lru_cache(None)(lambda b: local(n,b))
    layers = [tuple(e for e in edges if e not in omit) for omit in combinations(edges,2)]
    outcomes = [0,0]
    for omitted, layer in zip(combinations(edges,2), layers):
        # K6 minus two adjacent edges has a degree-three vertex.
        # Disjoint deletions give a 1-extension of K5.
        ok = len(set(sum(omitted, ()))) == 4
        hist = balance(n, (layer,layer), count)
        assert bool(hist) == ok
        outcomes[int(ok)] += 1
        for _ in range(2):
            vals = [rng.randrange(-5,6) for _ in range(6)]
            assert evaluate(hist, vals) == direct(n, (layer,layer), vals)
    assert outcomes == [60,45]
    print("105 labelled 13-edge graphs on six vertices:", outcomes)
    # Two K5 subgraphs sharing the four anchors. Each layer is needed.
    base = tuple(e for e in edges if e not in ((4,5),(4,6),(5,6)))
    assert count(base)
    L,R = [tuple(sorted(base+(e,))) for e in ((4,5),(4,6))]
    for pair in product((L,R), repeat=2):
        hist = balance(n,pair,count)
        assert hist == ({(0,0,1,0,0,1): 1} if pair == (L,R) else {})
        for _ in range(3):
            vals = [rng.randrange(-7,8) for _ in range(6)]
            assert evaluate(hist, vals) == direct(n, pair, vals)
    assert witness(n,L+R)
    assert [shared_nullity(6,g,base) for g in (base,L,R,L+R)] == [6,5,5,4]
    # Compare signs for all ordered lists of 1, 2 and 3 arcs, allowing
    # repeated edges, reversed arcs and disconnected rootless components.
    free = (5,6,7)
    arcs = [(u,v) for u in free for v in range(1,8) if u != v]
    for k in range(1,4):
        for cols in combinations(free,k):
            for seq in product(arcs,repeat=k):
                matrix = [[(u == j)-(v == j) for j in cols] for u,v in seq]
                assert rooted_sign(seq,cols) == det(matrix)
    print("Nullities 6, 5, 5, 4 and all 6858 incidence signs passed.")
    print("Mixed layers and 222 exact evaluations passed.")


if __name__ == "__main__":
    run()
