"""Independent review of Paper 2 rev. 2. Standard Python >=3.10.
Run with python reconstruct.py (assertions enabled). No archive files needed.
Use --dump DIRECTORY to save each tested graph and both reachability relations.
"""
import sys, json, itertools, math
from pathlib import Path
from collections import Counter
from functools import lru_cache
if not __debug__: raise RuntimeError("Do not use -O")

def third(a,b):
    return min({0,1,2}-{a,b})

def construct(h,k):
    E={('C','B'):1,('B','A'):2}
    blocks={}
    def chain(name,s,t,cols):
        inner=[name+str(i) for i in range(1,len(cols))]
        blocks[name]=inner
        nodes=[s,*inner,t]
        for a,b,c in zip(nodes,nodes[1:],cols):
            assert a!=b and (a,b) not in E and (b,a) not in E
            E[a,b]=c
    for name,s,t,m,f,l in [('P','A','A',h,0,1),('Q','B','B',h,1,2),
                           ('R','C','C',h,2,1),('T','A','B',h-1,0,0),
                           ('U','B','C',h-1,0,2),('W','A','C',h-2,1,0)]:
        cols=[l]
        for _ in range(m-2): cols.insert(0,third(f,cols[0]))
        chain(name,s,t,[f]+cols)
    root='R1'
    beta=E['R1','R2']
    for i in range(k):
        name=f'F{i}.'
        cols=[2,beta]
        while len(cols)<h-1: cols.append(third(beta,cols[-1]))
        chain(name,root,root,cols+[beta])
        root=blocks[name][0]
    H=E.copy()
    edge=(blocks['U'][-1],'C')
    assert H[edge]==2
    H[edge]=0
    return E,H,blocks

def adj(E,und=False):
    g={x:{} for x in sorted(set(itertools.chain.from_iterable(E)))}
    for (x,y),c in E.items():
        g[x][y]=c
        if und: g[y][x]=c
    return g

def paths(E,pc=True,collect=False):
    g=adj(E)
    R=set()
    maximal=set()
    for s in g:
        def visit(p,prev):
            more=False
            for y,c in g[p[-1]].items():
                if y not in p and (not pc or c!=prev):
                    R.add((s,y))
                    more=True
                    visit(p+(y,),c)
            if collect and not more: maximal.add(p)
        visit((s,),None)
    return (R,maximal) if collect else R

def cycles(g,und=False):
    # Canonical root and, in the undirected case, canonical sense.
    for s in g:
        def search(p):
            for t in g[p[-1]]:
                if t==s and len(p)>=2:
                    if not und or (len(p)>2 and p[1]<p[-1]): yield p
                elif t>s and t not in p: yield from search(p+(t,))
        yield from search((s,))

def good(E,cs):
    for p in cs:
        c=[E[x,y] for x,y in zip(p,p[1:]+p[:1])]
        if any(a==b for a,b in zip(c,c[1:]+c[:1])): return False
    return True

def structural(E,H,B,h,k):
    g=adj(E,True)
    assert len(g)==6*h-7+(h-1)*k and len(E)==6*h-2+h*k
    assert len(paths(E,False))==len(g)*(len(g)-1)
    assert set(E.values())==set(H.values())=={0,1,2}
    assert E.keys()==H.keys() and sum(E[e]!=H[e] for e in E)==1
    cs=list(cycles(adj(E)))
    assert good(E,cs) and good(H,cs)
    assert len(cs)==6+k and all(len(c)==h for c in cs)
    expected=[['A',*B['P']],['B',*B['Q']],['C',*B['R']],
              ['A',*B['T'],'B'],['B',*B['U'],'C'],['A',*B['W'],'C','B']]
    v='R1'
    for i in range(k):
        f=B[f'F{i}.']
        expected.append([v,*f])
        v=f[0]
    edges=lambda p:frozenset(zip(p,p[1:]+p[:1]))
    assert set(map(edges,cs))==set(map(edges,expected))
    assert Counter(map(len,cycles(g,True)))=={h:6+k,2*h-2:2,3*h-4:1}
    side={'A':0}
    q=['A']
    for x in q:
        for y in g[x]:
            if y not in side:
                side[y]=1-side[x]
                q.append(y)
    assert len(side)==len(g)
    assert all(side[x]!=side[y] for x,y in E)==(h%2==0)
    # Place vertices on a circle. No two independent edges may interleave.
    order=['A',*B['P'],*B['T'],'B',*B['Q'],*B['U'],'C',*B['R'],*reversed(B['W'])]
    v='R1'
    for i in range(k):
        f=B[f'F{i}.']
        j=order.index(v)+1
        order[j:j]=f
        v=f[0]
    assert len(order)==len(g) and set(order)==set(g)
    pos={x:i for i,x in enumerate(order)}
    chords=[sorted((pos[x],pos[y])) for x,y in E]
    for (a,b),(c,d) in itertools.combinations(chords,2):
        assert not (a<c<b<d or c<a<d<b)
    # Minimum degree 2 excludes width 1. Find a width-2 fill order.
    m={x:set(n) for x,n in g.items()}
    assert min(map(len,m.values()))==2
    while m:
        x=min(m,key=lambda v:(len(m[v]),v))
        ns=m.pop(x)
        assert len(ns)<=2
        for y in ns:
            m[y].remove(x)
            m[y].update(ns-{y})

def kernelpoly(V,R):
    # Residual CNF, exact model count by size. Variables are vertices.
    # Positive clauses demand absorption or membership. Negative pairs
    # forbid conflicts. Memoize identical residual problems, not graph types.
    V=sorted(V)
    idx={v:1<<i for i,v in enumerate(V)}
    needs={x:idx[x] for x in V}
    conflict=[0]*len(V)
    for x,y in R:
        assert x!=y
        needs[x]|=idx[y]
        conflict[idx[x].bit_length()-1]|=idx[y]
        conflict[idx[y].bit_length()-1]|=idx[x]
    @lru_cache(None)
    def solve(free,clauses):
        if 0 in clauses: return Counter()
        if not free:
            assert not clauses
            return Counter({0:1})
        c=min(clauses,key=lambda a:(a.bit_count(),a)) if clauses else free
        x=c&-c
        left=free & ~(x|conflict[x.bit_length()-1])
        yes=solve(left,frozenset(a&left for a in clauses if not a&x))
        ans=Counter({i+1:n for i,n in yes.items()})
        if x not in clauses:
            ans.update(solve(free^x,frozenset(a&~x for a in clauses)))
        return ans
    return solve((1<<len(V))-1,frozenset(needs.values()))

def brute(V,R):
    V=sorted(V)
    mask=[sum(1<<i for i,y in enumerate(V) if (x,y) in R) for x in V]
    return {frozenset(x for i,x in enumerate(V) if s>>i&1) for s in range(1<<len(V))
            if all(bool(s>>i&1)==(s&m==0) for i,m in enumerate(mask))}

def table(V,edited):
    rows=dict(A='BCPQRTUW',B='ACPQRTUW',C='ABPRTUW',P='ABQT',Q='BCU',
              R='C',T='ABCPQRW',U='ABCPTW',W='ABCPRTU')
    if edited:
        rows['Q']+='R'
        rows['U']+='R'
    return {(x,y) for x in V for y in V if x!=y and y[0] in rows[x[0]]+x[0]}

def bysize(h,k):
    m=h-2
    def ways(n,j):
        return math.comb(n-j,j)*m**(n-2*j) if 2*j<=n else 0
    return Counter({k+2-j:(h-1)*(ways(k+1,j)+ways(k,j)) for j in range((k+1)//2+1)})

def test(h,k,dump):
    E,H,B=construct(h,k)
    structural(E,H,B,h,k)
    V=adj(E)
    R,S=paths(E),paths(H)
    grid=set(itertools.product(B['Q']+B['U'],B['R']))
    assert R.isdisjoint(grid) and S==R|grid
    for D in R,S:
        old=set(v for v in V if not v.startswith('F'))
        links={(x,y) for x,y in D if x not in old or y not in old}
        assert D-links==table(old,D is S)
        assert len(R)==20*h*h-47*h+28+k*h*(h-1)
        v='R1'
        for i in range(k):
            f=B[f'F{i}.']
            sub=set(itertools.permutations([v]+f,2))
            assert sub<=links
            links-=sub
            v=f[0]
        assert not links
    assert not kernelpoly(V,R)
    poly=kernelpoly(V,S)
    # Mark every selected vertex by z. a = port selected, b = port omitted.
    a,b=Counter({2:h-1}),Counter({2:(h-1)*(h-2)})
    for _ in range(k):
        a,b=Counter({j+1:n for j,n in b.items()}),a+Counter({j+1:(h-2)*n for j,n in b.items()})
    assert poly==a+b==bysize(h,k)
    if k==0 and h<=5:
        assert not brute(V,R)
        assert brute(V,S)==set(map(frozenset,itertools.product(B['P'],B['R'])))
    if dump:
        (dump/f'h{h}-k{k}.json').write_text(json.dumps(dict(
            blocks=B,arcs=[[x,y,c,H[x,y]] for (x,y),c in E.items()],
            old=sorted(R),new=sorted(S),counts_by_size=dict(poly)),indent=1))
    return [h,k,len(V),len(E),len(R),len(S),len(grid),sum(poly.values()),min(poly),max(poly)]

if __name__=='__main__':
    dump=Path(sys.argv[2]) if len(sys.argv)==3 and sys.argv[1]=='--dump' else None
    if dump: dump.mkdir(exist_ok=True,parents=True)
    print('h k vertices arcs old_pairs new_pairs gains kernels_after min_size max_size')
    for h in range(4,15):
        for k in [0,1,2,3,4,6,8]:
            print(*test(h,k,dump),flush=True)
