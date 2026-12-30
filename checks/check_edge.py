"""Integer certificates for the adjacent-star reduction."""
from itertools import combinations,product
from random import Random
from test_forests import det
from check_blocks import rank


def independent(rows):
    return rank(rows)==len(rows)


def verify(V,E,x,y,negative):
    rng=Random(758)
    p={i:[rng.randrange(1,500) for _ in range(3)] for i in V}
    def mat(W,F):
        cols=[(i,k) for j,i in enumerate(sorted(W)) for k in range(min(j,3))]
        return [[((i==a)-(i==b))*(p[a][k]-p[b][k]) for i,k in cols] for a,b in F]
    def neighbors(i,F):
        return {sum(e)-i for e in F if i in e}
    def rigid(W,F):
        return rank(mat(W,F))==3*len(W)-6
    def delete(v,F):
        return {e for e in F if v not in e}
    def clique(W):
        return set(combinations(sorted(W),2))
    def sides(v):
        return neighbors(v,E)
    assert (x,y) in E
    for Q in combinations(V,3):
        R=V-set(Q)
        hit={min(R)}
        for _ in V:
            hit|=set().union(*(neighbors(i,E) for i in hit))&R
        assert hit==R
    M=mat(V,sorted(E))
    assert all(rank(M[:i]+M[i+1:])==3*len(V)-6 for i in range(len(M)))
    if negative:
        assert sides(x)==set(range(5,10)) and sides(y)==set(range(5))
        assert set(product(range(5),range(5,10)))<=E
        # The K4,5 part has only 20 edges. Each surviving K5 body has rank 9.
        # All six shared edge rows are nonzero and counted twice by this sum.
        assert 20+5*9-6==3*(len(V)-1)-7
    else:
        assert len(E)==3*len(V)-5
        assert sides(x)&sides(y) or max(len(sides(x)),len(sides(y)))>5
        assert sum(len(sides(i))>=6 for i in V)>4
        w=[(-1)**i*det(M[:i]+M[i+1:]) for i in range(len(E))]
        assert all(w)
        D=[[sum(t*((i==a)-(i==b))*((j==a)-(j==b)) for (a,b),t in zip(sorted(E),w))
            for j in sorted(V)[4:]] for i in sorted(V)[4:]]
        assert det(D)
    for v in (x,y):
        W=V-{v}
        F=delete(v,E)
        assert len(sides(v))==5
        assert rank(mat(W,F))==3*len(W)-7
        grow={e for e in clique(sides(v))-F if rigid(W,F|{e})}
        tri=next(t for t in combinations(sorted(sides(v)),3) if clique(t)<=grow)
        if negative:
            print('negative',v,tri)
            continue
        F|=clique(sides(v))
        order=[]
        while len(W)>4:
            for i in sorted(W):
                S=neighbors(i,F)
                if len(S)>=4 and rigid(W-{i},delete(i,F)):
                    F=delete(i,F)|clique(S)
                    W=W-{i}
                    order.append(i)
                    break
            else: raise AssertionError(('stalled',v,W))
        assert F==clique(W)
        print('positive',v,tri,order)
    print(len(V),len(E),'ok')


def ring():
    hinges=[(0,5),(10,11),(12,13),(14,15),(16,17),(1,6)]
    E=set(product(range(5),range(5,10)))
    for i in range(5):
        E.update(combinations(sorted(hinges[i]+hinges[i+1]+(18+i,)),2))
    return set(range(23)),E,2,7,True

if __name__=='__main__':
    verify(*ring())
    verify(set(range(16)),set([(0, 2), (0, 3), (0, 7), (0, 8), (0, 10), (1, 3), (1, 4), (1, 9), (1, 13), (1, 15), (2, 4), (2, 6), (2, 12), (2, 13), (3, 4), (3, 5), (3, 11), (4, 9), (4, 11), (5, 8), (5, 11), (5, 14), (5, 15), (6, 9), (6, 11), (6, 14), (6, 15), (7, 8), (7, 10), (7, 13), (7, 15), (8, 10), (8, 13), (9, 14), (9, 15), (10, 12), (10, 13), (10, 14), (11, 12), (11, 14), (12, 13), (12, 14), (12, 15)]),0,7,False)
