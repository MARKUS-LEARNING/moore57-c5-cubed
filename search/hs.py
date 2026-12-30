# Facts used about C5xC5 acting on the Hoffman-Singleton graph (Robertson's pentagon/pentagram model)
import itertools
V=[(t,h,j) for t in 'PQ' for h in range(5) for j in range(5)]
def adj(a,b):
    if a[0]==b[0]: return a[1]==b[1] and (a[2]-b[2])%5 in ((1,4) if a[0]=='P' else (2,3))
    if a[0]=='Q': a,b=b,a
    return (a[1]*b[1]+a[2]-b[2])%5==0
assert all(sum(adj(a,b) for b in V)==7 for a in V)
assert all(sum(adj(a,c) and adj(c,b) for c in V)==(0 if adj(a,b) else 1) for a in V for b in V if a!=b)
c=lambda v:('P',v[1],(v[2]-v[1])%5) if v[0]=='P' else ('Q',(v[1]+1)%5,v[2])
z=lambda v:(v[0],v[1],(v[2]+1)%5)
d=lambda v:('P',(v[1]+1)%5,v[2]) if v[0]=='P' else ('Q',v[1],(v[2]+v[1])%5)
for f in (c,z,d): assert all(adj(a,b)==adj(f(a),f(b)) for a in V for b in V)
idx={v:i for i,v in enumerate(V)}; P=lambda f:tuple(idx[f(v)] for v in V); mul=lambda a,b:tuple(a[i] for i in b)
e=tuple(range(50)); G={e}; fr=[e]; gens=[P(c),P(z),P(d)]
while fr:
    n=[]
    for g in fr:
        for h in gens:
            k=mul(h,g)
            if k not in G: G.add(k); n.append(k)
    fr=n
print('Sylow 5-subgroup order',len(G),'(|Aut|=252000, 5-part 125)')
subs=set()
for a in G:
    for b in G:
        if a!=e and b!=e and mul(a,b)==mul(b,a):
            S=set();x=e
            for i in range(5):
                y=x
                for j in range(5): S.add(y); y=mul(y,b)
                x=mul(x,a)
            if len(S)==25: subs.add(frozenset(S))
print('C5xC5 subgroups',len(subs))
A=[[adj(a,b) for b in V] for a in V]
for S in subs:
    fix=lambda g:sum(g[i]==i for i in range(50)); a1=lambda g:sum(A[i][g[i]] for i in range(50))
    orb={frozenset(g[i] for g in S) for i in range(50)}
    line={}
    for g in S:
        if g!=e:
            p=[g]; 
            for _ in range(3): p.append(mul(p[-1],g))
            line[frozenset(p)]=(sorted({fix(x) for x in p}),[a1(x) for x in p])
    pair=[]
    for o in orb:
        i=min(o); pair.append(len({g[i] for g in S if A[i][g[i]]}))
    print('orbit sizes',sorted(map(len,orb)),'nbrs inside own orbit',sorted(pair),'subgroups (fixed, a1 of powers):',sorted(line.values()))
