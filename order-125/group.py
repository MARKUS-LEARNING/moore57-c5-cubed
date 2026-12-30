# M = <a,b | a^25=b^5=1, b a b^-1 = a^6>; elements (i,j)=a^i b^j
from itertools import product
E=[(i,j) for i in range(25) for j in range(5)]
def mul(x,y): return ((x[0]+y[0]*pow(6,x[1],25))%25,(x[1]+y[1])%5)
e=(0,0); inv={x:y for x in E for y in E if mul(x,y)==e}
def order(x):
    n=1;y=x
    while y!=e:y=mul(y,x);n+=1
    return n
from collections import Counter
print('orders',Counter(map(order,E)))
Zc=[x for x in E if all(mul(x,y)==mul(y,x) for y in E)];print('centre',Zc)
def gen(*g):
    S={e};F=[e]
    while F:
        F={mul(x,y) for x in F for y in g}-S;S|=set(F)
    return frozenset(S)
o5=[x for x in E if order(x)==5]; S5={gen(x) for x in o5}; S25={gen(x,y) for x in E for y in E}; S25={H for H in S25 if len(H)==25}
print('subgroups order 5:',len(S5),' order 25:',len(S25),' cyclic ones:',sum(any(order(x)==25 for x in H) for H in S25))
print('every order 25 subgroup contains centre:',all(set(Zc)<=H for H in S25))
Om=gen(*o5);print('order 5 elements generate a group of order',len(Om))
conj=lambda H,g:frozenset(mul(mul(g,h),inv[g]) for h in H)
nc=[H for H in S5 if H!=frozenset(Zc)];print('noncentral order 5 subgroups in one class:',{conj(nc[0],g) for g in E}==set(nc),len(nc))
cl={frozenset(mul(mul(g,x),inv[g]) for g in E) for x in E};print('class sizes',Counter(map(len,cl)),'noncentral classes are cosets of centre:',all(c==frozenset(mul(x,z) for z in Zc) for c in cl if len(c)>1 for x in c))
print('g^5 in centre for all g:',all(gen(x) and mul(x,mul(x,mul(x,mul(x,x)))) in Zc for x in E))
print('--- possible (|Fix Z|, m, N, |Fix B|)')
for F in (0,5,50):
  for x in ((0,) if F==0 else (0,5)):
    for m in range(0,131):
      r=3250-F-25*m
      if r>=0 and r%125==0 and 5*m+x in (0,5,50): print(F,m,r//125,5*m+x)
