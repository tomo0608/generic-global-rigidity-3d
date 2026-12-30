"""Independent finite checks of Section 9. Run with Python 3.8+, assertions on."""
from itertools import combinations, product
from random import Random
from test_forests import det


def subsets(A):
    for k in range(len(A)+1):
        yield from combinations(A,k)


def union(family):
    return set().union(*family)


def L(S, sets):
    return max(sum(len(a)-4 for a in sub)-len(union(sub)-S)
               for sub in subsets(sets))


def check_path():
    # Classes k,i,j,l. Enumerate all their sizes and all exception counts
    # that survive the elementary bounds before (6). Keep Z labeled.
    Z = set(range(3))
    masks = list(map(set,subsets(Z)))
    cases = 0
    for sizes in product((2,3),repeat=4):
        B = [set(range(3+3*i,3+3*i+m)) for i,m in enumerate(sizes)]
        for chosen in product(masks,repeat=4):
            A=[chosen[i]|union(B[j] for j in range(4) if abs(i-j)==1) for i in range(4)]
            if min(map(len,A))<5:continue
            if any(sum(len(a)-4 for a in sub)>len(union(sub))-5
                   for sub in subsets(A) if len(sub)>=2):continue
            if any(len(A[i])>sizes[j]+3 for i in range(4) for j in range(4) if abs(i-j)==1):continue
            cases += 1
            assert any(L(B[i]|Z,A) < min(sizes[i],len(A[j])-4)
                       for i in range(4) for j in range(4) if abs(i-j)==1)
    assert cases
    assert cases == 144
    print('Four-class paths surviving sparsity and size bounds:', cases, 'all excluded by (5)-(6)')


def check_two():
    # Only b1,b2<=3 need separate inspection. Each neighbor set is lifted.
    count=0
    for z in (2,3):
        Z=set(range(z))
        for a,b in product((2,3), repeat=2):
            X=set(range(3,3+a))
            Y=set(range(6,6+b))
            for L1,L2 in product(list(map(set,subsets(Z))),repeat=2):
                A=Y|L1
                B=X|L2
                if min(len(A),len(B))<5 or L1|L2!=Z:continue
                for extra in subsets(list(combinations(Z,2))):
                    E={frozenset(e) for e in [*product(X,A),*product(Y,B),*extra]}
                    if min(sum(i in e for e in E) for i in X|Y|Z)<4:continue
                    count+=1
                    # Four fixed values on one lifted block force its entire row.
                    def known(i,j):
                        return i==j or frozenset((i,j)) in E
                    if any(sum(known(i,j) for j in S)>=4 and
                           not all(known(i,j) for j in S)
                           for S in (A,B) for i in X|Y|Z):continue
                    # Every changed pair in a 5-set must be supported in a
                    # dependence of the unsigned incidence columns. A leaf or
                    # an isolated triangle contradicts that requirement.
                    def impossible(S):
                        nbr={i:{j for j in S if not known(i,j)} for i in S}
                        if any(len(row)==1 for row in nbr.values()):return True
                        return any(all(nbr[i]==set(T)-{i} for i in T)
                                   for T in combinations(S,3))
                    if any(impossible(S) for W in (A,B) for S in combinations(W,5)):continue
                    assert all(known(i,j) for i in A for j in B)
    assert count == 136
    print('Two-class small cases:',count,'all excluded or cross distances fixed')


def check_example():
    # A 13-vertex circuit with degree sequence (5^10, 6^3).
    # Each edge deletion attains the Maxwell upper bound.
    edges = [(0, 1), (0, 5), (0, 7), (0, 8), (0, 10), (1, 2), (1, 6), (1, 7), (1, 10), (2, 3), (2, 9), (2, 11), (2, 12), (3, 8), (3, 9), (3, 10), (3, 11), (4, 5), (4, 6), (4, 9), (4, 11), (4, 12), (5, 6), (5, 7), (5, 10), (6, 10), (6, 11), (7, 8), (7, 12), (8, 9), (8, 11), (9, 12), (10, 12), (11, 12)]
    V=set(range(13))
    N=[{j for j in V if tuple(sorted((i,j))) in edges} for i in V]
    assert len(set(edges))==34 and [len(row) for row in N]==[5]*10+[6]*3
    for removed in combinations(V,3):
        R=V-set(removed)
        reached={min(R)}
        for _ in V:reached|=union(N[i] for i in reached)&R
        assert reached==R
    rng=Random(204)
    p=[[rng.randrange(-15,16) for _ in range(3)] for i in V]
    def M(verts,E):
        cols=[(i,c) for j,i in enumerate(sorted(verts)) for c in range(min(3,j))]
        return [[((i==a)-(i==b))*(p[a][c]-p[b][c]) for i,c in cols] for a,b in E]
    R=M(V,edges)
    w=[(-1)**j*det(R[:j]+R[j+1:]) for j in range(len(R))]
    assert all(w)
    T={i for i in V if len(N[i])==5}
    assert len(T)==10
    for i in T:
        H=[e for e in edges if i not in e]
        D={e for e in combinations(sorted(N[i]),2) if e not in H and det(M(V-{i},H+[e]))}
        assert any(all(e in D for e in combinations(triple,2)) for triple in combinations(sorted(N[i]),3))
        # Check each filled graph by repeated rigid-vertex deletion.
        A=V-{i}
        E=sorted(set(H)|set(combinations(sorted(N[i]),2)))
        while len(A)>4:
            for v in sorted(A):
                B=A-{v}
                F=[e for e in E if v not in e]
                W={u for u in B if tuple(sorted((u,v))) in E}
                if len(W)<4 or rank(M(B,F))!=3*len(B)-6: continue
                A,E=B,sorted(set(F)|set(combinations(sorted(W),2)))
                break
            else:raise AssertionError(('no elimination',i,A))
        assert len(E)==6
    Omega=[[sum(t*((i==a)-(i==b))*((j==a)-(j==b)) for (a,b),t in zip(edges,w))
            for j in range(4,13)] for i in range(4,13)]
    assert det(Omega)
    print('13 vertices: connectivity, 34 cofactors, 10 branch proofs, stress rank 9')


def rank(M):
    # A nonzero modular minor certifies the same lower bound over Q.
    mod=1000003
    basis={}
    for row in M:
        r=[x%mod for x in row]
        for j in sorted(basis):
            if r[j]:r=[(x-r[j]*y)%mod for x,y in zip(r,basis[j])]
        if any(r):
            j=next(i for i,x in enumerate(r) if x)
            c=pow(r[j],-1,mod)
            basis[j]=[(c*x)%mod for x in r]
    return len(basis)


if __name__=='__main__':
    check_path()
    check_two()
    check_example()
