"""Compare both edits on a common three-colour graph. Standard Python >=3.10."""
from reconstruct import adj, paths, construct, cycles, good, kernelpoly
from itertools import product
from collections import Counter

def walks(E):
    graph=adj(E)
    hits=set()
    for s in graph:
        stack=[(s,None)]
        seen=set()
        while stack:
            v,c=stack.pop()
            for y,d in graph[v].items():
                if c!=d and (y,d) not in seen:
                    seen.add((y,d))
                    hits.add((s,y))
                    stack.append((y,d))
    return hits

def sets(P):
    """Generate independent candidates and check absorption, no recurrence."""
    V=set(x for p in P for x in p)
    edges={v:set() for v in V}
    reachers={v:{v} for v in V}
    for a,b in P:
        if a==b: continue
        edges[a].add(b)
        edges[b].add(a)
        reachers[b].add(a)
    def gen(cand,need,chosen):
        if not need:
            yield frozenset(chosen)
            return
        while cand:
            x=min(cand)
            cand=cand-{x}
            yield from gen(cand-edges[x],need-reachers[x],chosen+[x])
    return set(gen(V,V,[]))

def two(h,k):
    E,H,B=construct(h,k)
    if h%2==0:
        # Keep W's endpoints, but make its second arc 2 for even h>=6.
        chain=['A']+B['W']+['C']
        cols=[1,2]*((h-2)//2-1)+[1,0]
        for x,y,c in zip(chain,chain[1:],cols):
            E[x,y]=H[x,y]=c
    assert E['W1','W2']==2
    graphs=[E,H,E|{('A','W1'):0},H|{('A','W1'):0}]
    X=set(product(B['Q']+B['U'],B['R']))
    Y=set(product(B['P'],B['W']+['C']+B['U']+B['R']))
    R=paths(E)
    assert R.isdisjoint(X|Y) and X.isdisjoint(Y)
    W=walks(E)
    rel={(i,j) for i,j in W if i!=j}
    n=adj(E)
    K=kernelpoly(n,rel)
    cyclelist=list(cycles(n))
    vals=[]
    for i,(g,gain,(a,b)) in enumerate(zip(graphs,[set(),X,Y,X|Y],
                 [(0,0),(h-1,(h-1)*(h-2)),(h-2,1+(h-2)**2),(1,h-1)])):
        assert good(g,cyclelist) and walks(g)==W
        D=paths(g)
        assert D==R|gain
        count=kernelpoly(n,D)
        for _ in range(k):
            a,b=b,a+(h-2)*b
        assert sum(count.values())==a+b
        if i==3:
            assert count==K
        if h<=8 and k<=3:
            A=sets(D)
            assert Counter(map(len,A))==count
            if i==1:
                assert not A&sets(rel)
            if i==3:
                assert A==sets(rel)
        vals.append(a+b)
    return vals

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    print('h k original U W both')
    for h in range(5,13):
        for k in [0,1,2,3,5,8]:
            print(h,k,*two(h,k),flush=True)
