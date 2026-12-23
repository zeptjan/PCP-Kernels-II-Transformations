"""Direct enumeration of simple paths, simple cycles and all vertex subsets.
Python 3.10+. Adapted from Stage 7, review 019. No Lean output is used."""
from itertools import product
from collections import defaultdict

if not __debug__:
    raise RuntimeError('Please run Python with assertions enabled')

def clone(E,m):
    def reps(x):
        return ['v'+str(i+1) for i in range(m)] if x=='v' else [x]
    return {(s,t):c for (u,v),c in E.items() for s in reps(u) for t in reps(v)}

def test(E, nodes=None):
    V=sorted(set(z for pair in E for z in pair) if nodes is None else nodes)
    adj=defaultdict(list)
    for (u,v),c in E.items(): adj[u].append((v,c))
    R={v:set() for v in V}
    weak={v:set() for v in V}
    bad=[]
    def visit(p,cs,ok):
        s=p[0]
        for v,c in adj[p[-1]]:
            yes=ok and (not cs or c!=cs[-1])
            if v==s and s==min(p) and (not yes or c==cs[0]):
                bad.append((p+[v],cs+[c]))
            if v in p: continue
            weak[s].add(v)
            if yes: R[s].add(v)
            visit(p+[v],cs+[c],yes)
    for x in V:visit([x],[],True)
    ks=[]
    for flags in product((0,1),repeat=len(V)):
        k={x for x,h in zip(V,flags) if h}
        if all((x in k)==R[x].isdisjoint(k) for x in V): ks.append(sorted(k))
    return all(len(weak[x])==len(V)-1 for x in V),bad,ks,R

def check(E,nodes,limit=4):
    strong,bad,K,_=test(E,nodes)
    if not strong or bad: return
    incoming={c for (x,y),c in E.items() if y=='v'}
    outgoing={c for (x,y),c in E.items() if x=='v'}
    compatible=incoming.isdisjoint(outgoing)
    counts=[len(K)]
    B=sum('v' in k for k in K)
    projection=lambda x: 'v' if x.startswith('v') else x
    for m in range(2,limit+1):
        ss,bb,J,R=test(clone(E,m))
        assert ss
        assert (not bb)==compatible
        if compatible:
            assert len(J)==len(K)+(m-1)*B
        counts.append(len(J))
        if m==2:
            ref={(projection(x),projection(y)) for x in R for y in R[x]}
        for x in R:
            for y in R:
                assert (y in R[x]) == (x!=y and (projection(x),projection(y)) in ref)
        assert counts[-1]==counts[1]+(m-2)*B
        assert sum(any(z.startswith('v') for z in k) for k in J)==m*B
    return counts,B

base={('v','w1'):0,('v','w2'):1,('w1','u'):1,('w2','u'):0,('u','v'):2,('y','v'):1}
for c in [0,2]:
    values,B=check(base|{('v','y'):c},None,6)
    assert values==([4,6,7,8,9,10] if c==0 else [4,5,6,7,8,9]) and B==1
    print('v -> y colour',c,'counts for 1..6 copies',values,'B',B,'prediction at 100',values[1]+98*B)
for n in (2,3):
    nodes=['v','a','b'][:n]
    pairs=[(x,y) for x in nodes for y in nodes if x!=y]
    ok=0
    for labels in product([None,0,1,2],repeat=len(pairs)):
        E={p:c for p,c in zip(pairs,labels) if c is not None}
        if check(E,nodes): ok+=1
    print(n,'vertices,',4**len(pairs),'inputs,',ok,'qualifying graphs passed for 1..4 copies')

# The two triangles share v. It has two incoming and two outgoing neighbours.
# Their palettes are disjoint, so every cloned cycle must stay proper.
proper={('v','a'):0,('a','b'):1,('b','v'):2,('v','c'):1,('c','d'):0,('d','v'):2}
print('Two triangles with compatible turns, counts and B',check(proper,None,6))

# Clone each vertex of the Stage 7 eight-vertex input in turn.
eight=[[0, 3, 0], [0, 4, 0], [0, 7, 1], [1, 3, 2], [2, 5, 2], [3, 0, 2], [3, 1, 1], [3, 2, 0], [4, 0, 1], [5, 3, 1], [5, 6, 2], [6, 5, 1], [7, 5, 0]]
for i in range(8):
    def name(j):
        return 'v' if j==i else str(j)
    E={(name(x),name(y)):c for x,y,c in eight}
    counts,B=check(E,None,4)
    expected={0:[(5,),(2,6)],3:[(5,),(4,6),(2,6),(1,6)],5:[(1,6)]}.get(i,[])
    strong,bad,kernels,_=test(clone(E,2))
    assert strong and counts[0]==0 and B==0
    assert {tuple(k) for k in kernels}=={tuple(map(str,k)) for k in expected}
    if kernels:
        assert bad
        print('Doubled',i,'kernels',kernels,'improper cycle and colours',bad[0])
    print('Eight-vertex example, cloning',i,'counts',counts,'B',B)
print('All assertions passed.')
