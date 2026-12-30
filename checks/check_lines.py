"""Finite verification for small line graphs and a full-rank stress test. Standard library only."""
from itertools import combinations, permutations, product
from random import Random
from collections import Counter
from functools import lru_cache

P = 1000003


def canonical(n, edges):
    """Minimize over permutations inside degree classes. Equal keys imply isomorphism."""
    adj = [[0]*n for i in range(n)]
    for i,j in edges:
        adj[i][j] += 1
        adj[j][i] += 1
    groups = {}
    for i,row in enumerate(adj):
        key = (sum(row),tuple(sorted((x, sum(adj[j])) for j,x in enumerate(row) if x)))
        groups.setdefault(key,[]).append(i)
    classes = [groups[k] for k in sorted(groups)]
    def orders(group):
        # Within a class of twins every order has exactly the same code.
        if all(adj[i][k]==adj[j][k] for i,j in combinations(group,2)
               for k in range(n) if k!=i and k!=j):
            return [group]
        return permutations(group)
    return min(bytes(adj[i][j] for i,j in combinations(sum(map(list,parts),[]),2))
               for parts in product(*(orders(g) for g in classes)))


@lru_cache(None)
def supports(b):
    """Connected simple triangle-free graphs by adding a non-cut vertex."""
    if b==1:
        return [()]
    seen = {}
    for F in supports(b-1):
        for mask in range(1,1<<(b-1)):
            S = {i for i in range(b-1) if mask>>i&1}
            if any(i in S and j in S for i,j in F):
                continue
            E = F + tuple((i,b-1) for i in sorted(S))
            seen.setdefault(canonical(b,E),E)
    return list(seen.values())


def separated(b,F):
    for S in range(1,1<<(b-1)):
        if sum((S>>i ^ S>>j)&1 for i,j in F) >= 4:
            continue
        if any(S>>i & S>>j & 1 for i,j in F) and any(~(S>>i | S>>j)&1 for i,j in F):
            return True
    return False


def candidates(limit):
    for b in range(2,(limit+1)//2+1):
        seen = set()
        for F in supports(b):
            deg = Counter(i for e in F for i in e)
            if min(deg.values()) < 2:
                continue
            for d in range(0,min(len(F),limit-len(F))+1):
                n = len(F)+d
                if 3*n-6*b+6-d < 1:
                    continue
                for doubles in combinations(F,d):
                    E = F+doubles
                    size = Counter(i for e in E for i in e)
                    if any(min(size[i],size[j])<2+(1+(e in doubles))
                           or size[i]+size[j]-(1+(e in doubles))<6
                           for e in F for i,j in [e]):
                        continue
                    key = canonical(b,E)
                    if key in seen:
                        continue
                    seen.add(key)
                    edges = [(i,j) for i,j in combinations(range(n),2) if set(E[i])&set(E[j])]
                    yield b,E,edges


def echelon(rows):
    pivots = {}
    for row in rows:
        r = [x%P for x in row]
        for j in sorted(pivots):
            c = r[j]
            if c:
                r = [(x-c*y)%P for x,y in zip(r,pivots[j])]
        if any(r):
            j = next(i for i,x in enumerate(r) if x)
            c = pow(r[j],-1,P)
            pivots[j] = [(x*c)%P for x in r]
    return pivots


def check(n,E):
    # A nonzero stress minor with maximal rigidity rank lifts to characteristic zero.
    rng = Random(475)
    p = [[rng.randrange(P) for k in range(3)] for i in range(n)]
    def matrix(E):
        return [[((a==i)-(b==i))*(p[a][k]-p[b][k])
                 for i in range(n) for k in range(3)] for a,b in E]
    rows = matrix(E)
    piv = echelon(zip(*rows))
    if len(piv)!=3*n-6:
        return 'unknown'
    w = [rng.randrange(P) for e in E]
    for j in sorted(piv,reverse=True):
        w[j] = 0
        w[j] = -sum(x*y for x,y in zip(piv[j],w))%P
    assert all(sum(x*y for x,y in zip(w,col))%P==0 for col in zip(*rows))
    D = [[0]*n for _ in range(n)]
    for (a,b),x in zip(E,w):
        D[a][a]+=x
        D[b][b]+=x
        D[a][b]-=x
        D[b][a]-=x
    if len(echelon(D))==n-4:
        return 'global'
    for v in range(n):
        if len(echelon([r for r,e in zip(rows,E) if v not in e]))==3*(n-1)-6:
            return 'deletion'
    return 'unknown'


def deficient(b,F):
    # Upper bound after deleting one vertex of the line graph.
    for v in range(len(F)):
        sets = [{i for i,e in enumerate(F) if i!=v and a in e} for a in range(b)]
        for a,c in combinations(range(b),2):
            parts = [sets[a]|sets[c]]+[sets[i] for i in range(b) if i not in (a,c)]
            covered, vertices, cost = set(), set(), 0
            for B in parts:
                if len(vertices&B)>4:
                    break
                pairs = set(combinations(sorted(B),2))
                cost += (3*len(B)-6 if len(B)>=3 else len(pairs))-len(pairs&covered)
                covered |= pairs
                vertices |= B
            else:
                if cost < 3*(len(F)-1)-7:
                    print("Deficient after deletion",b,F,v,(a,c),cost,flush=True)
                    return True
    return False


if __name__=='__main__':
    assert all(P%i for i in range(2,1001))
    counts = Counter()
    for b,F,E in candidates(18):
        result = 'cut' if separated(b,F) else check(len(F),E)
        if result=='unknown' and deficient(b,F):
            result = 'deficient'
        counts[b,result]+=1
        if result=='unknown':
            print(b,F,flush=True)
    print([len(supports(b)) for b in range(1,10)],counts,flush=True)
    assert counts == Counter({
        (4, 'global'): 1, (5, 'global'): 2, (6, 'global'): 30,
        (7, 'global'): 194, (8, 'global'): 1254, (9, 'global'): 952,
        (8, 'cut'): 31, (9, 'cut'): 24, (9, 'deficient'): 1,
    })
