"""Finite checks for the skeleton construction in Section 12, dimension four."""
from math import comb
from random import Random

from check_blocks import rank
from check_torso import clique, torso


def check(edges):
    d, D = 4, 10
    n, b = max(max(e) for e in edges) + 1, len(edges)
    assert (D - 1) * b == D * (n - 1)
    # Count induced edges by adjoining the least vertex of each subset.
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    counts = bytearray(1 << n)
    for mask in range(1, (1 << n) - 1):
        bit = mask & -mask
        rest = mask ^ bit
        inside = adj[bit.bit_length() - 1] & rest
        counts[mask] = counts[rest] + bin(inside).count('1')
        if rest:
            assert (D - 1) * counts[mask] < D * bin(rest).count('1')

    m = (d - 1) * b
    vertices = set(range(m))
    bodies = [set() for _ in range(n)]
    for i, (x, y) in enumerate(edges):
        hinge = set(range(3*i, 3*i+3))
        bodies[x].update(hinge)
        bodies[y].update(hinge)
    assert min(map(len, bodies)) >= d + 2
    graph = set().union(*(clique(body) for body in bodies))
    for i, (x, y) in enumerate(edges):
        # One representative per hinge suffices by symmetry.
        v = 3*i
        expected = clique((bodies[x] | bodies[y]) - {v})
        for j, body in enumerate(bodies):
            if j not in (x, y):
                expected |= clique(body)
        assert torso(vertices, graph, vertices - {v}) == expected

    upper = sum(d * len(body) - D for body in bodies) - b * comb(d - 1, 2)
    assert upper == d * m - D
    assert sum(len(body) - d - 1 for body in bodies) < m - d - 1
    rng = Random(758)
    p = [[rng.randrange(1, 500) for _ in range(d)] for _ in range(m)]
    rows = [[((i == a) - (i == b)) * (p[a][k] - p[b][k])
             for i in range(m) for k in range(d)] for a, b in sorted(graph)]
    assert rank(rows) == upper
    print(f'd={d}, {n} bodies, {b} hinges, {m} vertices, rank {upper}')


if __name__ == '__main__':
    edges = [(i, (i + 1) % 10) for i in range(10)]
    check(edges)
    edges.remove((0, 1))
    for path in [[0, 10, 1], [0, *range(11, 19), 1]]:
        edges.extend(zip(path, path[1:]))
    check(edges)
