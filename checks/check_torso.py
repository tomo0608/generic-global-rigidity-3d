"""Certificates and combinatorial checks for the torso examples of Section 1."""
from itertools import combinations
from random import Random
from check_blocks import rank


def clique(W):
    return set(combinations(sorted(W),2))


def neighbors(E,v):
    return {a+b-v for a,b in E if v in (a,b)}


def torso(V,E,B):
    left = V-B
    F = E & clique(B)
    while left:
        Q = {min(left)}
        while True:
            adj = set().union(*(neighbors(E,i) for i in Q))
            if (adj & left) <= Q:
                break
            Q |= adj & left
        F |= clique(adj & B)
        left -= Q
    return F


def thin(E):
    return {(a,b) for a,b in E if len(neighbors(E,a)&neighbors(E,b))<=1}


def rank_test(V,E):
    rng = Random(758)
    p = {i:[rng.randrange(1,500) for _ in range(3)] for i in sorted(V)}
    rows = {(a,b): [((a==i)-(b==i))*(p[a][k]-p[b][k])
                    for i in sorted(V) for k in range(3)] for a,b in E}
    return rank([rows[e] for e in sorted(E)])


def rings(k):
    hinges = [{2*i,2*i+1} for i in range(k)]
    bodies = [hinges[i]|hinges[(i+1)%k]|{2*k+i} for i in range(k)]
    V = set(range(3*k))
    E = set().union(*(clique(B) for B in bodies))
    assert not thin(E)
    # If the ring is rigid, each of its edges lies in a K5 circuit.
    assert rank_test(V,E)==3*len(V)-6
    for X in combinations(V,3):
        R = V-set(X)
        Q = {min(R)}
        while True:
            adj = set().union(*(neighbors(E,i) for i in Q))&R
            if adj<=Q:
                break
            Q |= adj
        assert Q==R
    if k==6:
        W = V-{2*k}
        F = torso(V,E,W)
        assert F==E&clique(W)
        other = set().union(*(clique(B) for B in bodies[1:]))
        assert F-other=={(0,2),(0,3),(1,2),(1,3)}
        assert sum(len(clique(B)) for B in bodies[1:])-len(other)==4
        # Five K5 blocks in a chain and just three extra edges after one deletion.
        assert 5*9-4+3==3*len(W)-7
        assert rank_test(W,F-{(0,2)})==3*len(W)-7
        assert rank_test(W,F)==3*len(W)-6
        print('6 blocks: RR and 4-connected, torso on 17 vertices has an essential edge')
    else:
        U = V.copy()
        F = E.copy()
        order = []
        while len(U)>4:
            for v in sorted(U):
                W = U-{v}
                if len(neighbors(F,v))>=4 and rank_test(W,F&clique(W))==3*len(W)-6:
                    order.append(v)
                    F = torso(U,F,W)
                    assert F==torso(V,E,W)
                    U = W
                    break
            else:
                raise AssertionError(order)
        assert F==clique(U)
        assert order == list(range(8))
        print(k,'blocks: globally rigid by rigid deletions',order)


def small():
    V = set(range(6))
    pairs = sorted(clique(V))
    count = 0
    for mask in range(1<<len(pairs)):
        E = {e for i,e in enumerate(pairs) if (mask>>i)&1}
        # Use vertex symmetry for the one-step check.
        if len(neighbors(E,0))<4:
            continue
        F = torso(V,E,V-{0})
        assert thin(F)<=thin(E)&clique(V-{0})
        for i in range(1,6):
            W = V-{0,i}
            assert torso(V,E,W)==torso(V-{0},F,W)
        count+=1
    assert count==6144
    print(count,'six-vertex graphs with prescribed first vertex of degree at least four')


if __name__=='__main__':
    small()
    rings(4)
    rings(6)
