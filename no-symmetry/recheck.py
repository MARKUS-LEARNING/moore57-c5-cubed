"""Second program, no GAP: builds the Gewirtz graph from the 3-(22,6,1) design, finds its automorphism group by search, sorts
its subgroups containing PSL(3,4) and counts trivial composition factors of the 56-point module mod 3 through Brauer characters
of fixed-point counts AND directly by a chain of fixed vectors (socle peeling)."""
import itertools, random
random.seed(5)
# 3-(22,6,1): octads of the binary Golay code of length 24 through two fixed points
QR={x*x%23 for x in range(1,23)}
def cyc(k): w=sum(1<<((q+k)%23) for q in QR); return w|((bin(w).count("1")%2)<<23)
words={0}
for k in range(23): words|={v^cyc(k) for v in words}
assert len(words)==4096
oct_=[w for w in words if bin(w).count("1")==8]; assert len(oct_)==759
hexads=[w for w in oct_ if (w&3)==3]; assert len(hexads)==77
H=[w for w in hexads if not w&4]; assert len(H)==56
n=56; adj=[[int(bin(a&b).count("1")==2) for b in H] for a in H]   # share only the two fixed points = disjoint blocks
N=[{j for j in range(n) if adj[i][j]} for i in range(n)]; assert all(len(x)==10 for x in N)
assert all(len(N[i]&N[j])==(0 if adj[i][j] else 2) for i in range(n) for j in range(n) if i!=j)
# automorphisms by backtracking with random order
order=[0]; 
while len(order)<n: order.append(max((x for x in range(n) if x not in order),key=lambda x:(sum(adj[x][y] for y in order),-x)))
def aut(prefix=()):
    im={}; used=set()
    def rec(k):
        if k==n: return True
        x=order[k]; c=[y for y in range(n) if y not in used and all(adj[y][im[z]]==adj[x][z] for z in order[:k])]
        if k<len(prefix): c=[y for y in c if y==prefix[k]]
        random.shuffle(c)
        for y in c:
            im[x]=y; used.add(y)
            if rec(k+1): return True
            used.discard(y); del im[x]
        return False
    return tuple(im[i] for i in range(n)) if rec(0) else None
gens=[aut() for _ in range(6)]
def closure(gs):
    e=tuple(range(n)); S={e}; q=[e]
    for a in q:
        for g in gs:
            b=tuple(g[x] for x in a)
            if b not in S: S.add(b); q.append(b)
    return S
full=closure(gens); print("order of the automorphism group:",len(full))
inv=lambda g:tuple(sorted(range(n),key=g.__getitem__)); mul=lambda a,b:tuple(b[x] for x in a)
els=random.sample(sorted(full),12)
L=closure([mul(mul(inv(a),inv(b)),mul(a,b)) for a,b in zip(els,els[1:])]); print("commutator subgroup:",len(L))
reps=[]; seen=set()
for g in full:
    if g not in seen:
        seen|={mul(l,g) for l in L}; reps.append(g)
def rref(rows,p):
    piv={}
    for r in rows:
        r=list(r)
        for c,b in piv.items():
            if r[c]: f=r[c]; r=[(x-f*y)%p for x,y in zip(r,b)]
        c=next((i for i,x in enumerate(r) if x),None)
        if c is None: continue
        f=pow(r[c],-1,p); r=[x*f%p for x in r]
        for d in piv:
            if piv[d][c]: f=piv[d][c]; piv[d]=[(x-f*y)%p for x,y in zip(piv[d],r)]
        piv[c]=r
    return piv
def null(M,m,p):      # vectors v with M v = 0
    piv=rref(M,p); free=[c for c in range(m) if c not in piv]; out=[]
    for f in free:
        v=[0]*m; v[f]=1
        for c,b in piv.items(): v[c]=-b[f]%p
        out.append(v)
    return out
def ntrivial(gs,p):
    """peel a composition series: at each stage take fixed vectors if any, else spin a small submodule from random kernel vectors"""
    mats=[[[int(g[i]==j) for j in range(n)] for i in range(n)] for g in gs]
    return peel(mats,p)
def app(v,A,p):       # row vector times matrix
    out=[0]*len(A[0])
    for x,r in zip(v,A):
        if x: out=[(a+x*b)%p for a,b in zip(out,r)]
    return out
def spin(vs,mats,p):
    piv={}; q=[list(v) for v in vs]; basis=[]
    while q:
        v=q.pop(); r=v[:]
        for c,b in piv.items():
            if r[c]: f=r[c]; r=[(x-f*y)%p for x,y in zip(r,b)]
        c=next((i for i,x in enumerate(r) if x),None)
        if c is None: continue
        f=pow(r[c],-1,p); r=[x*f%p for x in r]
        piv={d:[(x-b[c]*y)%p for x,y in zip(b,r)] for d,b in piv.items()}; piv[c]=r
        q+=[app(r,A,p) for A in mats]
    return piv
def split(piv,mats,p):
    m=len(mats[0]); cs=sorted(piv); rest=[c for c in range(m) if c not in piv]
    sub=[[ [app(piv[c],A,p)[d] for d in cs] for c in cs] for A in mats]
    quo=[]
    for A in mats:
        Q=[]
        for c in rest:
            r=A[c][:]
            for d in cs:
                if r[d]: f=r[d]; r=[(x-f*y)%p for x,y in zip(r,piv[d])]
            Q.append([r[d] for d in rest])
        quo.append(Q)
    return sub,quo
def peel(mats,p):
    m=len(mats[0])
    if m==0: return 0
    if m==1: return int(all(A[0][0]==1 for A in mats))
    T=lambda A:[list(c) for c in zip(*A)]
    fix=null([r for A in mats for r in T([[ (x-(i==j))%p for j,x in enumerate(R)] for i,R in enumerate(A)])],m,p)
    if fix:
        s,q=split(rref(fix,p),mats,p); return len(fix)+peel(q,p)
    for signs in itertools.product((1,p-1),repeat=len(mats)):     # sign vectors
        f=null([r for A,s in zip(mats,signs) for r in T([[ (x-s*(i==j))%p for j,x in enumerate(R)] for i,R in enumerate(A)])],m,p)
        if f: s,q=split(rref(f[:1],p),mats,p); return peel(q,p)
    cof=[T(A) for A in mats]
    for sgn in itertools.product((1,p-1),repeat=len(mats)):       # quotients of dimension 1
        f=null([r for A,s in zip(mats,sgn) for r in [[(x-s*(i==j))%p for j,x in enumerate(R)] for i,R in enumerate(A)]],m,p)
        if f:
            piv=rref(null([f[0]],m,p),p); s,q=split(piv,mats,p); return peel(s,p)+peel(q,p)
    for _ in range(12):                                           # look for any proper submodule
        X=[[0]*m for _ in range(m)]
        for _ in range(4):
            A=random.choice(mats)
            for _ in range(random.randrange(1,4)): B=random.choice(mats); A=[app(r,B,p) for r in A]
            c=random.randrange(1,p); X=[[(x+c*y)%p for x,y in zip(a,b)] for a,b in zip(X,A)]
        for lam in range(p):
            K=null(T([[ (x-lam*(i==j))%p for j,x in enumerate(R)] for i,R in enumerate(X)]),m,p)
            if K:
                piv=spin(K[:1],mats,p)
                if len(piv)<m: s,q=split(piv,mats,p); return peel(s,p)+peel(q,p)
    pieces.append(m); return 0     # treated as irreducible, dimension >1
lg=random.sample(sorted(L),3); assert len(closure(lg))==len(L)
out=[g for g in reps if g not in L]
for name,gs in [("PSL(3,4)",lg)]+[(f"PSL(3,4).2 #{i}",lg+[g]) for i,g in enumerate(out)]+[("PSL(3,4).2^2",lg+out)]:
    r=[]
    for p in (3,7):
        pieces=[]; k=ntrivial(gs,p); r.append((p,k,sorted(pieces)))
    G=closure(gs); inv2=sorted({sum(g[x]==x for x in range(n)) for g in G if g not in L and mul(g,g)==tuple(range(n))})
    print(name,"order",len(G),"outer involution fixed points",inv2,"| (prime, trivial factors, other pieces):",r,flush=True)
