"""Run with Python 3.10 or later. Standard library only."""
from pathlib import Path
from collections import deque
import json

root = Path(__file__).resolve().parent

def insist(test, message):
    if not test:
        raise ValueError(message)

def load(name, ident):
    src = (root.parent / 'Strong.lean').read_text(encoding='utf8')
    data = json.loads((root / name).read_text())
    n = data['n']
    rows = src.split(f'def {ident} : Graph {n} := fun i j => match i.val, j.val with',1)[1]
    rows = rows.split('| _,_ => none',1)[0]
    arcs = []
    for row in rows.strip().splitlines():
        matches, colour = row.split('=> some ')
        for pair in matches.strip().split('|')[1:]:
            x,y = map(int,pair.split(','))
            arcs.append([x,y,int(colour)])
    insist(sorted(arcs)==sorted(data['arcs']), 'Mismatch with Lean source')
    return n, arcs

def verify(n, arcs, palette, oriented):
    adj = [{} for _ in range(n)]
    for x,y,c in arcs:
        insist(0<=x<n and 0<=y<n and x!=y and 0<=c<palette and y not in adj[x], 'bad arc')
        adj[x][y] = c
    insist(all(adj), 'sink')
    if oriented:
        insist(all(x not in adj[y] for x,y,c in arcs), 'opposite arcs')
    # Ordinary connectivity independently of colours.
    for start in range(n):
        seen = {start}
        todo = [start]
        while todo:
            for y in adj[todo.pop()]:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        insist(len(seen)==n, 'ordinary connectivity failed')
    # Start at the least vertex and explore even colour-invalid prefixes.
    cycles = []
    def walk(path, cs):
        for y,c in adj[path[-1]].items():
            if y == path[0]:
                colours = cs+[c]
                insist(all(a!=b for a,b in zip(colours, colours[1:]+colours[:1])), 'bad cycle')
                cycles.append((path+[y],colours))
            elif y > path[0] and y not in path:
                walk(path+[y],cs+[c])
    for x in range(n):
        walk([x],[])
    if oriented:
        insist(all(len(c)==3 for p,c in cycles), 'nontriangle')
    # Reachability states store every used vertex to forbid repeated vertices.
    R = [0]*n
    for x in range(n):
        initial = (x, 1<<x, None)
        q = deque([initial])
        seen = {initial}
        while q:
            v,mask,last = q.popleft()
            for w,c in adj[v].items():
                if mask & (1<<w) or c==last:
                    continue
                R[x] |= 1<<w
                t = (w,mask|(1<<w),c)
                if t not in seen:
                    seen.add(t)
                    q.append(t)
    # Enumerate all subsets. Separate independence from absorption.
    for k in range(1<<n):
        if any(k & (1<<x) and R[x]&k for x in range(n)):
            continue
        if all((k & (1<<x)) or (R[x]&k) for x in range(n)):
            raise ValueError(f'kernel found: mask {k}')
    return cycles, [[j for j in range(n) if r&(1<<j)] for r in R]

def clone(n,arcs,m):
    # m total copies including vertex 6 itself
    E = [row for row in arcs if 6 not in row[:2]]
    for j in [6]+list(range(n,n+m-1)):
        E.extend([[j if x==6 else x, j if y==6 else y, c] for x,y,c in arcs if x==6 or y==6])
    return n+m-1,E

if __name__=='__main__':
    for name, ident, p in [('strong8.json','eight',3),('strong11.json','eleven',3),('strong7-four.json','sevenFour',4)]:
        n,E = load(name,ident)
        oriented = n==11
        C,R = verify(n,E,p,oriented)
        print(name, n,'vertices,',len(E),'arcs,',p,'colours,',n*(n-1),'ordinary reaches,',len(C),'cycles,',2**n,'subsets, zero kernels')
        for path,colours in C:
            print(' cycle',path,'colours',colours)
        for x,targets in enumerate(R):
            print(' PCP',x,'->',targets)
        for m in range(2,6):
            size,A = clone(n,E,m)
            cycles,rows = verify(size,A,p,oriented)
            for x in range(size):
                expected = {y for y in range(size) if x!=y and
                   ((y if y<n else 6) in R[x if x<n else 6] or
                    (x if x<n else 6)==(y if y<n else 6))}
                insist(set(rows[x])==expected, 'clone reach mismatch')
        print(' 2 through 5 copies of vertex 6 passed.\n')
