"""Independent finite checks for the worked examples in revision 2. Python 3.10+."""
from itertools import combinations
from collections import Counter

def paths(arcs):
    V={a for edge in arcs for a in edge}
    rel={x:set() for x in V}
    for x in V:
        todo=[((x,),None)]
        while todo:
            p,last=todo.pop()
            for (a,b),col in arcs.items():
                if a==p[-1] and b not in p and col!=last:
                    rel[x].add(b)
                    todo.append((p+(b,),col))
    return rel

def kernels(rel):
    V=set(rel)
    result=set()
    for n in range(len(V)+1):
        for subset in combinations(sorted(V),n):
            K=frozenset(subset)
            if any(rel[x]&K for x in K): continue
            if all(rel[x]&K for x in V-K): result.add(K)
    return result

def squares():
    arcs={}
    def add(route,cols):
        nodes=route.split()
        assert len(nodes)==len(cols)+1
        for a,b,c in zip(nodes,nodes[1:],cols):arcs[a,b]=int(c)
    add('A P1 P2 P3 A','0121')
    add('B Q1 Q2 Q3 B','1202')
    add('C R1 R2 R3 C','2101')
    add('A T1 T2 B','010')
    add('A W C','10')
    add('C B A','12')
    P={'P1','P2','P3'}
    R={'R1','R2','R3'}
    base={frozenset((p,r)) for p in P for r in R}
    for k in range(2):
        if k: add('R1 X Y Z R1','2101')
        add('B U1 U2 C','012')
        old=paths(arcs)
        assert len(old)==17+3*k and not kernels(old)
        arcs['U2','C']=0
        new=paths(arcs)
        assert all(new[x]==old[x] | (R if x in {'Q1','Q2','Q3','U1','U2'} else set()) for x in old)
        assert sum(len(new[x]-old[x]) for x in old)==15
        K=kernels(new)
        if not k: assert K==base
        else:
            assert Counter(tuple(sorted(b-{'X','Y','Z'})) for b in K)=={tuple(sorted(b)):1 if 'R1' in b else 3 for b in base}
        print(len(new),'vertices, 15 gains, kernel sizes and frequencies',dict(Counter(map(len,K))))
    a,b=3,6
    expected={0:9,1:21,4:297,8:10089,20:395508969}
    for k in range(21):
        if k in expected:assert a+b==expected[k]
        a,b=b,a+2*b
    print('All five rows agree with the recurrence.')

def clones():
    for c in (0,2):
        A={(0,1):0,(2,3):0,(0,2):1,(1,3):1,(4,0):1,(3,0):2,(0,4):c}
        # Use 0,5 for the two copies of vertex zero.
        B={(i,j):A[i%5,j%5] for i in range(6) for j in range(6) if (i%5,j%5) in A}
        assert 2 not in paths(A)[4]
        assert [B[e] for e in zip([4,0,1,3,5],[0,1,3,5,2])]==[1,0,1,2,1]
        assert B[4,5]==B[5,2]
        assert kernels(paths(A))=={frozenset([v]) for v in (0,1,3)}|{frozenset([4] if c==0 else [2,4])}
        assert kernels(paths(B))=={frozenset([v]) for v in range(6) if c==0 or v!=4}
        print('Arc 04 colour',c,'kernel counts',len(kernels(paths(A))),len(kernels(paths(B))))
def blocks():
    for dest in [{'b'},{'b','c'}]:
        F={'a':dest,'b':{'c'},'c':{'b'}}
        assert kernels(F)==({frozenset('b'),frozenset('ac')} if len(dest)==1 else {frozenset('b'),frozenset('c')})
    print('Both three-vertex relations checked directly.')
if __name__=='__main__':
    if not __debug__: raise SystemExit('Run with Python assertions enabled.')
    squares()
    clones()
    blocks()
