"""Exact minor and cover checks for the two examples in Section 1."""
from itertools import combinations
from random import Random
from check_blocks import rank
from check_edge import ring


def clique(S):
    return set(combinations(sorted(S), 2))


def cut(E, v):
    return {e for e in E if v not in e}


def neighbors(E, v):
    return {a+b-v for a,b in E if v in (a,b)}


def check(V, E, v, hidden):
    rng = Random(758)
    p = {i: [rng.randrange(1,500) for _ in range(3)] for i in sorted(V)}
    def r(F):
        return rank([[((i==a)-(i==b))*(p[a][k]-p[b][k])
                      for i in sorted(V) for k in range(3)] for a,b in sorted(F)])
    for X in combinations(V, 3):
        R = V-set(X)
        reached = {min(R)}
        while True:
            more = set().union(*(neighbors(E, i) for i in reached)) & R
            if more <= reached:
                break
            reached |= more
        assert reached == R
    assert all(r(E-{e}) == 3*len(V)-6 for e in E)
    W, F, U = neighbors(E,v), cut(E,v), V-{v}
    full = 3*len(U)-6
    assert len(W) == 5 and r(F) == full-1
    assert all(r(F|{e}) == full for e in clique(W))
    print(len(V),len(E),v,sorted(W),'RR, 4-connected, D=K5')
    if hidden:
        A = set(range(5)) - {v}
        assert W == set(range(5,10))
        core = {(a,b) for a in A for b in W}
        assert core-F == {(0,5)}
        hinges = [(0,5),(10,11),(12,13),(14,15),(16,17),(1,6)]
        blocks = [set(hinges[i]+hinges[i+1]+(18+i,)) for i in range(5)]
        pairs = [clique(B) for B in blocks]
        assert all(len(B)==5 for B in blocks)
        assert F|core == core.union(*pairs)
        assert sum(map(len,pairs))+len(core)-len(F|core) == 6
        assert 20+5*9-6 == full-1
        # The cover gives the upper bound for F union core. For each
        # other candidate, a full-rank minor rules out a common neighbor.
        assert r(F | core) == full-1
        for i in U - (W | A):
            assert any(r(F | {tuple(sorted((i,j)))}) == full for j in W)
        print('common neighbors in closure:', sorted(A))
        assert all(len(B&set().union(*blocks[:i]))<=4 for i,B in enumerate(blocks))
        assert all(len(B&C)<=2 for B,C in combinations(blocks+[W|A],2))
        assert not any(len(set.intersection(*(neighbors(E,i) for i in S)))>=5
                       for S in combinations(V,5))
        print('K5,5 absent, exposed via one missing edge and five blocks')
    else:
        assert len(F) == full-1
        for i in U-W:
            assert any(r(F|{tuple(sorted((i,j)))})==full for j in W)
        F |= clique(W)
        order = []
        while len(U)>4:
            for i in sorted(U):
                S = neighbors(F,i)
                if len(S)>=4 and r(cut(F,i)) == 3*(len(U)-1)-6:
                    F = cut(F,i)|clique(S)
                    U = U-{i}
                    order.append(i)
                    break
            else:
                raise AssertionError(order)
        assert F == clique(U)
        assert order == list(range(1,16))
        print('no common neighbor in closure, rigid-deletion order',order)


if __name__ == '__main__':
    V,E,v,_,_ = ring()
    check(V,E-{(0,5)},v,True)
    E = {(i,10+(i+j)%10) for i in range(10) for j in range(5)}
    E.update((i,i+5) for i in range(10,15))
    check(set(range(20)),E,0,False)
