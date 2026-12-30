"""Cross-check against Hendrickson obstructions and full-rank stress witnesses."""
from itertools import combinations
from check_edge import ring
from check_lines import check
from check_torso import torso
from elimination import decide, pairs, exhaustive_rank, local_rank, redundant_failure


def small():
    for n in range(7):
        vertices = set(range(n))
        edges = sorted(pairs(vertices))
        count = 0
        for mask in range(1 << len(edges)):
            graph = {e for j, e in enumerate(edges) if mask >> j & 1}
            # Every negative here has too few edges or a vertex of degree <= 3.
            expected = len(graph) == len(edges) if n <= 4 else (
                len(graph) >= 3*n-5 and
                all(sum(i in e for e in graph) >= 4 for i in vertices))
            if expected and n >= 5:
                assert check(n, sorted(graph)) == 'global'
            assert decide(n, graph)[0] == expected
            count += int(expected)
        print(n, 'vertices,', 1 << len(edges), 'graphs,', count, 'global')
    V = set(range(6))
    for k in range(16):
        E = set(sorted(pairs(V))[:k])
        assert exhaustive_rank(V, E) == local_rank(V, E)
    assert decide(2, [(0, 1), (1, 0)])[0]
    for graph in [[(0, 0)], [(1, 2)], [(-1, 0)]]:
        try:
            decide(2, graph)
        except ValueError:
            continue
        raise AssertionError(graph)


def verify(n, graph, expected):
    result, trace, stop = decide(n, graph)
    assert result == expected
    if expected:
        assert check(n, sorted(graph)) == 'global'
    V = set(range(n))
    B, T = V.copy(), graph.copy()
    for step in trace:
        v = step['vertex']
        B.remove(v)
        T = T & pairs(B)
        assert step['freedom'] == 3*len(B)-6-local_rank(B, T)
        assert set(step['fill']).isdisjoint(T)
        T.update(step['fill'])
        assert T == torso(V, graph, B)
    if not expected and stop[0] == 'redundancy':
        assert local_rank(B, T-{stop[1]}) < 3*len(B)-6
    print(n, 'vertices,', len(trace), 'steps,', stop)
    return trace, stop


def examples():
    k55 = {(a, b) for a in range(5) for b in range(5, 10)}
    assert verify(10, k55, False)[1] == ['K5,5']
    verify(10, k55 | {(0, 1)}, True)
    for k in (4, 6):
        h = [{2*i, 2*i+1} for i in range(k)]
        E = set().union(*(pairs(h[i] | h[(i+1)%k] | {2*k+i}) for i in range(k)))
        verify(3*k, E, k == 4)
    _, E, *_ = ring()
    verify(23, E, False)
    trace, stop = verify(23, E-{(0, 5)}, False)
    assert trace[0]['fill'] == [(0, 5)] and stop[1] == (0, 10)
    E = {(i, 10+(i+j)%10) for i in range(10) for j in range(5)}
    E |= {(i, i+5) for i in range(10, 15)}
    assert verify(20, E, True)[0][0]['freedom'] == 1
    # A two-point side opposite a triangle. Test an alternative first step.
    E = pairs([0, 1, 2]) | pairs([0, 3, 4, 5]) | {
        (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 6), (4, 6),
        (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8)}
    verify(9, E, True)
    V = set(range(1, 9))
    H = E & pairs(V)
    assert local_rank(V, H) == 17
    cross = {(i, j) for i in (1, 2) for j in (3, 4, 5)}
    assert all(local_rank(V, H | {e}) == 18 for e in cross)
    assert redundant_failure(V, H | cross) is None
    verify(8, {(i-1, j-1) for i, j in H | cross}, True)


if __name__ == '__main__':
    small()
    examples()
