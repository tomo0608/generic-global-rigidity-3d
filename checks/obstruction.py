"""Produce and verify a thin-cover obstruction on the input graph (Theorem 19).

The verifier uses just vertex sets and edges. The search uses local ranks.
Input graphs are simple, undirected, on 0,...,n-1, with sorted edge pairs.
"""
from itertools import combinations


def verify(n, edges, certificate):
    """Check a negative certificate without a rank calculation."""
    V = set(range(n))
    E = {tuple(sorted(e)) for e in edges}
    if n < 5 or any(not (0 <= i < j < n) for i, j in E):
        return False
    if 'bipartition' in certificate:
        A = set(certificate['bipartition'])
        return (n == 10 and A <= V and len(A) == 5
                and E == {tuple(sorted((i, j))) for i in A for j in V-A})
    singles = {tuple(sorted(e)) for e in certificate['single_edges']}
    blocks = [set(X) for X in certificate['blocks']]
    if not singles <= E:
        return False
    seen, covered = set(), set()
    cost = len(singles)
    for i, X in enumerate(blocks):
        if not (X <= V and len(X) >= 5 and len(seen & X) <= 4):
            return False
        if any(len(X & Y) > 3 for Y in blocks[:i]):
            return False
        new = set(combinations(sorted(X), 2))
        cost += 3*len(X)-6-len(new & covered)
        covered |= new
        seen |= X
    return (E <= covered | singles and cost <= 3*n-6
            and (cost < 3*n-6 or singles != set() or blocks != [V]))


def flat_blocks(B, A):
    from elimination import adjacency, local_rank, pairs
    r = local_rank(B, A)
    flat = A | {e for e in pairs(B)-A if local_rank(B, A | {e}) == r}
    nb = adjacency(B, flat)
    blocks = set()
    for a, b in sorted(flat):
        for c in nb[a] & nb[b]:
            if b < c:
                X = frozenset({a, b, c} | (nb[a] & nb[b] & nb[c]))
                if len(X) >= 5:
                    assert pairs(X) <= flat
                    blocks.add(X)
    reverse = []
    while blocks:
        X = next(X for X in sorted(blocks, key=sorted)
                 if len(X & set().union(*(blocks-{X}))) <= 4)
        blocks.remove(X)
        reverse.append(set(X))
    return reverse[::-1]


def obstruction(n, edges):
    """Return None for a positive answer, otherwise a certificate."""
    from elimination import adjacency, decide, local_rank, pairs
    if n < 5:
        raise ValueError('use completeness for graphs of order below five')
    E = {tuple(sorted(e)) for e in edges}
    if len(E) <= 3*n-6:
        proof = dict(blocks=[], single_edges=sorted(E))
        if not verify(n, E, proof):
            raise ValueError('invalid graph')
        return proof
    yes, trace, reason = decide(n, E)
    if yes:
        return None
    V = set(range(n))
    nb = adjacency(V, E)
    if reason[0] == 'K5,5':
        return {'bipartition': sorted(nb[0])}
    B, T = V.copy(), E.copy()
    for step in trace:
        B.remove(step['vertex'])
        T = (T & pairs(B)) | set(step['fill'])
    if reason[0] == 'separator' and min(map(len, nb.values())) >= 4:
        assert not trace
        S = set(reason[1])
        first = {min(V-S)}
        while True:
            new = set().union(*(nb[i] for i in first))-S-first
            if not new:
                break
            first |= new
        blocks = [first | S, V-first]
    else:
        A = T
        if local_rank(B, T) == 3*len(B)-6:
            if reason[0] == 'separator':
                v = min(V, key=lambda i: len(nb[i]))
                e = tuple(sorted((v, min(nb[v]))))
            elif reason[1] == 'edge_count':
                e = min(T)
            else:
                e = reason[1]
            A = T-{e}
        blocks = flat_blocks(B, A)
        exterior = V-B
        while exterior:
            Q = {min(exterior)}
            while True:
                adj = set().union(*(nb[i] for i in Q))
                new = (adj & exterior)-Q
                if not new:
                    break
                Q |= new
            exterior -= Q
            S = adj & B
            for X in blocks:
                if S <= X:
                    X.update(Q)
                    break
            else:
                assert len(S) == 4
                blocks.append(S | Q)
    singles = E-set().union(*(pairs(X) for X in blocks))
    proof = dict(blocks=[sorted(X) for X in blocks], single_edges=sorted(singles))
    if not verify(n, E, proof):
        raise ArithmeticError('invalid cover')
    return proof


if __name__ == '__main__':
    import json
    import sys

    data = json.load(sys.stdin)
    if 'certificate' in data:
        print(json.dumps(verify(data['n'], data['edges'], data['certificate'])))
    else:
        print(json.dumps(obstruction(data['n'], data['edges'])))
