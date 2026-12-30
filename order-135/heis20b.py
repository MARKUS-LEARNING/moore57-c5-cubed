# |S_O|=8 on the 20 orbits not next to F: the -8 space has dimension 4 and is spanned by the six known rows.
from sympy import Matrix, Rational
import itertools
sz=[5,5,135,135,135,135]; c=Rational(50,3250)
for t in range(5):
  B=[[2,1,27,27,0,0],[1,2,0,0,27,27],[1,0,2,0,t,4-t],[1,0,0,2,4-t,t],[0,1,t,4-t,2,0],[0,1,4-t,t,0,2]]
  g=lambda i,j,b,si,sj:(Rational(si)*((7 if i==j else 0)-b)+c*si*sj)/15
  G0=Matrix(6,6,lambda i,j:g(i,j,B[i][j],sz[i],sz[j])); pin=G0.pinv(); r=G0.rank()
  T=[]
  for a in range(6):
    for b in range(6):
      row=[0,0,a,5-a,b,5-b]; v=Matrix([g(0,1,row[j],135,sz[j]) for j in range(6)])
      if G0.row_join(v).rank()!=r: continue
      T.append(((a,b),v))
  need=g(0,0,8,135,135)
  T=[(ab,v) for ab,v in T if (v.T*pin*v)[0]==need]
  n=len(T); BB=[[None]*n for _ in T]
  for i in range(n):
    for j in range(n):
      ip=(T[i][1].T*pin*T[j][1])[0]
      BB[i][j]=(c*135*135-15*ip)/135   # value of B between two different orbits of these types
  print('t',t,[x[0] for x in T]); 
  for row in BB: print('   ',row)
  # multiplicities m_i, sum 20; entries used must be nonneg integers; row sums: 8+ (m_i-1)*BB_ii + sum m_j BB_ij = 47
  cnt=0
  def comp(k,s):
    if k==1: yield (s,);return
    for x in range(s+1):
      for y in comp(k-1,s-x): yield (x,)+y
  if n:
   for m in comp(n,20):
    if sum(mi*T[i][0][0] for i,mi in enumerate(m))!=50 or sum(mi*T[i][0][1] for i,mi in enumerate(m))!=50: continue
    ok=True
    for i in range(n):
      if not m[i]: continue
      if any(m[j] and (j!=i or m[i]>1) and (BB[i][j]<0 or BB[i][j].q!=1) for j in range(n)): ok=False;break
      if 8+(m[i]-1)*BB[i][i]+sum(m[j]*BB[i][j] for j in range(n) if j!=i)!=47: ok=False;break
      a,b=T[i][0]
      if 64+(m[i]-1)*BB[i][i]**2+sum(m[j]*BB[i][j]**2 for j in range(n) if j!=i)+a*a+(5-a)**2+b*b+(5-b)**2+8!=191: ok=False;break
    if ok: cnt+=1; print('   sol',m)
  print('   solutions',cnt)
