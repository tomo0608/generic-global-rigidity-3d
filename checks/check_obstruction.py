"""Check generation, serialization and graph-only verification of obstructions."""
import json
from check_edge import ring
from elimination import pairs
from obstruction import obstruction, verify


def test(n, E, expected):
    result = json.loads(json.dumps(obstruction(n, E)))
    if expected:
        assert result is None
    else:
        assert verify(n, E, result)
    return result


def small():
    for n in (5, 6):
        all_edges = sorted(pairs(range(n)))
        for mask in range(1 << len(all_edges)):
            E = {e for j, e in enumerate(all_edges) if mask >> j & 1}
            expected = (len(E) >= 3*n-5 and
                        all(sum(i in e for e in E) >= 4 for i in range(n)))
            test(n, E, expected)
        print('certificates checked on', 1 << len(all_edges), 'graphs of order', n)


def cases():
    k55 = {(i, j) for i in range(5) for j in range(5, 10)}
    test(10, k55, False)
    test(10, k55 | {(0, 1)}, True)
    # A cut of size three, with minimum degree four.
    test(7, pairs(range(5)) | pairs(range(2, 7)), False)
    _, E, *_ = ring()
    F = E-{(0, 5)}
    proof = test(23, F, False)
    print('order 23', proof)
    assert sorted(map(len, proof['blocks'])) == [5]*5+[10]
    assert not proof['single_edges']
    proof['blocks'].pop()
    assert not verify(23, F, proof)
    assert not verify(23, F, dict(blocks=[list(range(23))], single_edges=[]))
    for k in (4, 6):
        h = [{2*i, 2*i+1} for i in range(k)]
        E = set().union(*(pairs(h[i] | h[(i+1)%k] | {2*k+i}) for i in range(k)))
        test(3*k, E, k == 4)
    # Four common vertices invalidate a purported obstruction.
    E = pairs(range(5)) | pairs(range(1, 6))
    assert not verify(6, E, dict(blocks=[list(range(5)), list(range(1, 6))], single_edges=[]))


if __name__ == '__main__':
    cases()
    small()
