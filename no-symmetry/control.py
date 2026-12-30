"""Controls: Hoffman-Singleton graph (degree 7), Latin parity rule."""
import itertools, random, numpy as np
from sympy.combinatorics import Permutation, PermutationGroup
# Robertson's pentagon/pentagram construction
idx=lambda s,h,j:25*s+5*h+j
A=np.zeros((50,50),int)
for h in range(5):
  for j in range(5):
    for d in (1,4): A[idx(0,h,j),idx(0,h,(j+d)%5)]=1
    for d in (2,3): A[idx(1,h,j),idx(1,h,(j+d)%5)]=1
    for i in range(5): a,b=idx(0,h,j),idx(1,i,(h*i+j)%5); A[a,b]=A[b,a]=1
assert (A@A+A-6*np.eye(50,dtype=int)==1).all()
def system(v):
  N=[int(x) for x in np.nonzero(A[v])[0]]; L=[[int(x) for x in np.nonzero(A[w])[0] if x!=v] for w in N]
  k=len(N); P={}
  for i in range(k):
    for j in range(k):
      if i!=j: P[i,j]=[next(b for b in range(k-1) if A[L[i][a],L[j][b]]) for a in range(k-1)]
  # label branch j by its matching with branch 0: g_ij = loop 0->i->j->0
  g={}
  for i in range(k):
    for j in range(k):
      if i!=j:
        f=lambda a,i=i,j=j:(lambda b:(lambda c:c if j==0 else P[j,0][c])(P[i,j][b]))(a if i==0 else P[0,i][a])
        g[i,j]=[f(a) for a in range(k-1)]
  return k,g
orders=set()
for v in range(50):
  k,g=system(v); G=PermutationGroup([Permutation(p) for p in g.values()]); orders.add((G.order(),G.is_primitive()))
print("degree 7: (order, primitive) of generated group over all 50 base points:",orders)
M=np.zeros((k*(k-1),)*2)
for (i,j),p in g.items():
  for a,b in enumerate(p): M[i*(k-1)+a,j*(k-1)+b]=1
print("spectrum on 7x6 points",dict(zip(*np.unique(np.round(np.linalg.eigvalsh(M)).astype(int),return_counts=True))))
# generated group transitive for t branches <=> induced graph connected; rule: t>=4 (degree 7)
for t in range(2,8):
  c=set()
  for T in itertools.combinations(range(k),t):
    S=[i*(k-1)+a for i in T for a in range(k-1)]; B=np.linalg.matrix_power(M[np.ix_(S,S)]+np.eye(len(S)),50)>0
    c.add(len({tuple(r) for r in B}))
  print(" t=%d branches: numbers of components seen %s"%(t,sorted(c)))
# Latin squares: row+column+symbol parity = n(n-1)/2 mod 2
def par(p): return (len(p)-Permutation(list(p)).cycles)%2
for n in (4,5,6,7,8):
  ok=True
  for _ in range(20):
    x,y,z=[random.sample(range(n),n) for _ in range(3)]
    L=[[0]*n for _ in range(n)]
    for r in range(n):
      for s in range(n): L[x[r]][y[s]]=z[(r+s)%n]
    # random intercalate switches leave the cyclic class when available
    for _ in range(200):
      a,b=random.sample(range(n),2); c,d=random.sample(range(n),2)
      if L[a][c]==L[b][d] and L[a][d]==L[b][c]: L[a][c],L[a][d],L[b][c],L[b][d]=L[a][d],L[a][c],L[b][d],L[b][c]
    R=sum(par(r) for r in L); C=sum(par([L[r][s] for r in range(n)]) for s in range(n)); Y=sum(par([L[r].index(v) for r in range(n)]) for v in range(n))
    ok&=(R+C+Y-n*(n-1)//2)%2==0
  print("Latin parity rule n=%d: %s"%(n,ok))
