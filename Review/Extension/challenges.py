"""Run next to reconstruct.py. Additional checks, with no external inputs."""
from reconstruct import adj, brute, bysize, construct, cycles, good, kernelpoly, paths, table
from itertools import product

def check_small():
    eight={(0,3):0,(0,4):0,(3,2):0,(7,5):0,(0,7):1,(6,5):1,(3,1):1,
           (5,3):1,(4,0):1,(1,3):2,(2,5):2,(3,0):2,(5,6):2}
    nine=eight.copy()
    del nine[6,5]
    nine.update({(7,6):1,(6,8):0,(8,6):1})
    for E in [eight,nine]:
        assert good(E,cycles(adj(E))) and all(adj(E).values())
        assert not brute(adj(E),paths(E))
    assert len(paths(eight,False))==56
    R,P=paths(eight,collect=True)
    assert {p for p in P if p[0] in [1,2,4]}=={(1,3,2,5),(2,5,3,0,4),(2,5,3,0,7),(4,0,3,1)}
    assert {y for x,y in R if x==6}=={5}
    assert len(list(cycles(adj(eight))))==6
    for c in [0,2]:
        D={(0,1):0,(2,3):0,(0,2):1,(1,3):1,(4,0):1,(3,0):2,(0,4):c}
        H={(x,y):D[x%5,y%5] for x,y in product(range(6),repeat=2) if (x%5,y%5) in D}
        assert good(D,cycles(adj(D))) and not good(H,cycles(adj(H)))
        assert len(paths(D,False))==20 and len(paths(H,False))==30
        assert (4,2) in paths(H)-paths(D)
        old=[[0],[1],[3],[4] if c==0 else [2,4]]
        new=[[0],[1],[2],[3],[5]]+([[4]] if c==0 else [])
        for E,expected in [(D,old),(H,new)]:
            assert brute(adj(E),paths(E))==set(map(frozenset,expected))
    print("Eight, nine and both cloning comparisons passed.")

def triangle():
    E={(0,5):0,(1,8):0,(3,2):0,(7,3):0,(9,0):0,(6,10):0,
       (0,4):1,(0,7):1,(3,1):1,(5,3):1,(10,5):1,
       (2,5):2,(3,0):2,(4,9):2,(8,3):2,(5,6):2}
    assert not brute(adj(E),paths(E))
    rescued=E|{(2,11):0,(11,12):1,(12,2):2}
    assert good(rescued,cycles(adj(rescued)))
    assert frozenset([1,6,11]) in brute(adj(rescued),paths(rescued))
    a,b=2,2
    root,beta=6,0
    for k in range(11):
        H=E|{(3,1):3}
        if k==0:
            assert brute(adj(H),paths(H))==set(map(frozenset,product([1,8],[6,10])))
        V=adj(E)
        assert len(V)==11+2*k and len(paths(E,False))==len(V)*(len(V)-1)
        R,S=paths(E),paths(H)
        assert R<=S and S-R==set(product([2,5],[1,8]))
        for D in E,H:
            cs=list(cycles(adj(D)))
            assert good(D,cs) and len(cs)==6+k and all(len(p)==3 for p in cs)
        assert not kernelpoly(V,R) and sum(kernelpoly(V,S).values())==a+b
        print("triangles",k,len(V),len(S-R),a+b)
        a,b=b,a+b
        x,y=11+2*k,12+2*k
        E.update({(root,x):2,(x,y):1-beta,(y,root):beta})
        root,beta=x,1-beta

def variations():
    for h in [4,5,6]:
        E,H,B=construct(h,0)
        cs=list(cycles(adj(E)))
        R=paths(E)
        # All internally proper fillings with the paper's endpoints and
        # penultimate U=1. Only h=4,5 to keep the Cartesian product small.
        if h<6:
            options=[]
            for tag,inner in B.items():
                es=list(zip(inner,inner[1:]))
                f=next(c for (x,y),c in E.items() if y==inner[0])
                l=next(c for (x,y),c in E.items() if x==inner[-1])
                group=[]
                for colors in product(range(3),repeat=len(es)):
                    full=(f,)+colors+(l,)
                    if any(a==b for a,b in zip(full,full[1:])): continue
                    if tag=='U' and full[-2]!=1: continue
                    group.append(dict(zip(es,colors)))
                options.append(group)
            count=0
            for filling in product(*options):
                D=E.copy()
                for sub in filling: D.update(sub)
                F=D|{(B['U'][-1],'C'):0}
                assert good(D,cs) and good(F,cs)
                assert paths(D)==R and paths(F)==table(adj(E),True)
                count+=1
            print("fixed-endpoint fillings",h,count)
        hits=[]
        for e in E:
            for c in sorted({0,1,2}-{E[e]}):
                F=E|{e:c}
                if not good(F,cs): continue
                S=paths(F)
                if R<S and kernelpoly(adj(E),S):
                    hits.append((e,c,len(S-R),sum(kernelpoly(adj(E),S).values())))
        print("monotone, cycle-proper, kernel-creating edits",h,2*len(E),"tested",hits)
    for h in range(5,16,2):
        E,_,B=construct(h,0)
        H=E|{('A','W1'):0}
        R,S=paths(E),paths(H)
        assert good(H,cycles(adj(H)))
        assert R<S and S-R==set(product(B['P'],B['W']+['C']+B['U']+B['R']))
        assert kernelpoly(adj(H),S)=={1:1,2:(h-1)*(h-2)}
        print("alternative W edit",h,len(S-R),sum(kernelpoly(adj(H),S).values()))
    E,H,B=construct(4,20)
    R,S=paths(E),paths(H)
    assert R<S and S-R==set(product(B['Q']+B['U'],B['R']))
    assert not kernelpoly(adj(E),R)
    poly=kernelpoly(adj(H),S)
    assert poly==bysize(4,20) and sum(poly.values())==395508969
    print("77 vertices, counted from PC paths",len(R),len(S),sum(poly.values()),sorted(poly.items()))

if __name__=='__main__':
    check_small()
    triangle()
    variations()
