"""Builds PSL(3,4).2^2 on 56 points without GAP, as the symmetries of the Gewirtz graph; recomputes the facts used to choose the two
starting cases; writes group.bin, case1.txt and case2.txt for search2."""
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
import numpy as np
from math import gcd
I=tuple(range(n)); G=sorted(full); assert len(G)==80640
move=lambda h: all(h[x]!=x for x in range(n))
def order(h):
    k=1;a=h
    while a!=I: a=mul(a,h);k+=1
    return k
D={}
for h in G:
    if move(h): D.setdefault(order(h),[]).append(h)
print('everywhere-moving elements by order',{k:len(v) for k,v in sorted(D.items())})
cj=lambda h,a: (lambda hi: tuple(h[a[hi[x]]] for x in range(n)))(inv(h))   # h a h^-1
def klass(a):
    S={a};q=[a]
    for b in q:
        for h in gens:
            c=cj(h,b)
            if c not in S:S.add(c);q.append(c)
    return S
# case 1: order 4
r1=D[4][0]; assert klass(r1)==set(D[4]) and len(D[4])==2520 and all(h in L for h in D[4])
# the index 2 subgroup that contains the everywhere-moving elements of order 14
half=L|{mul(l,D[14][0]) for l in L}; assert len(half)==40320 and all(h in half for h in D[14])
Hm=[h for k in D for h in D[k] if h in half]
o={}
for h in Hm:o[order(h)]=o.get(order(h),0)+1
print('in that half:',o)
r2=next(h for h in D[8] if h in half); assert klass(r2)=={h for h in D[8] if h in half}
# fixed space check of the degree 20 character: chi20(g) = (8 - #{x : g x adjacent to x in the Gewirtz graph})/6 for everywhere-moving g
chi={}
for h in Hm: chi.setdefault(order(h),set()).add((8-sum(adj[x][h[x]] for x in range(n)))/6)
print('degree 20 character there:',chi)
allchi={(8-sum(adj[x][h[x]] for x in range(n)))/6 for k in D for h in D[k]}; print('all values on everywhere-moving elements:',sorted(allchi)); assert max(allchi)<=0
np.array(G,dtype=np.uint8).tofile('group.bin')
def reps(r,name):
    C=[h for k in D for h in D[k] if all(h[x]!=r[x] for x in range(n))]
    cen=[h for h in G if cj(h,r)==r]; ri=inv(r); h0=next(h for h in G if cj(h,ri)==r)
    maps=[('c',h) for h in cen]
    # each symmetry as a function on cells (x,y) meaning t(x)=y
    A=[]
    X=np.arange(n)
    def cellmap(fx): return np.array([[fx(x,y) for y in range(n)] for x in range(n)]).reshape(-1)
    base=[cellmap(lambda x,y,h=h:h[x]*n+h[y]) for h in cen]+[cellmap(lambda x,y:y*n+r[x]),cellmap(lambda x,y:h0[r[x]]*n+h0[y])]
    S={b.tobytes():b for b in base};q=list(base)
    for a in q:
        for b in base:
            c=b[a]
            if c.tobytes() not in S:S[c.tobytes()]=c;q.append(c)
    Cs=np.array(C);cells=Cs+np.arange(n)*n; pos={c.tobytes():i for i,c in enumerate(cells.astype(np.int64))}
    best=None
    for z in range(n*n):
        x,y=divmod(z,n)
        if x==y or r[x]==y: continue
        st=[m for m in q if m[z]==z]
        if best and len(st)<best[3]: continue
        at=np.nonzero(Cs[:,x]==y)[0]
        lab={}
        cnt=0;first=[];sizes=[]
        for i in at:
            if i in lab: continue
            orb={pos[np.sort(m[cells[i]]).astype(np.int64).tobytes()] for m in st}
            assert orb<=set(at.tolist())
            for j in orb: lab[j]=cnt
            first.append(int(i));sizes.append(len(orb));cnt+=1
        assert sum(sizes)==len(at)
        if best is None or cnt<best[0]: best=(cnt,z,first,len(st),len(at))
    print(name,'candidates',len(C),'symmetries',len(q),'first cell',divmod(best[1],n),'options',best[4],'up to symmetry',best[0],flush=True)
    with open(name+'.txt','w') as f:
        f.write(' '.join(map(str,r))+'\n');f.write(str(len(best[2]))+'\n')
        for i in best[2]: f.write(' '.join(map(str,C[i]))+'\n')
reps(r1,'case1'); reps(r2,'case2')
