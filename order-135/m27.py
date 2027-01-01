# C5 x (C9:C3): line 0 = order 3 noncentral part (k0), lines 1..3 = order 9 (s,k). Per N2-type capacity: 20 orbits without x.
import itertools
# Pure order-nine elements fix ten points. Mixed elements retain the 500 bound.
P=[(s,k) for s in range(12) for k in range(12) if (s-k)%5==0 and 2*s+8*k<=40 and 45*k+5<=500 and 45*s<=490]
before=[]
for k0 in (0,5):
  for t in itertools.combinations_with_replacement(P,3):
    N=8+8*k0+sum(2*s+8*k for s,k in t)
    # Four central C5 pairs use four orbits. See orbit_degree.py.
    if N > 8 + 20*6 or N%15!=3: continue
    # characters of P/Z trivial on line i : trace over 24 orbits = 15m-192
    val=[8*k0]+[2*s+8*k for s,k in t]; S=sum(val)
    if all((8+val[i]-(S-val[i])//2+192)%15==0 for i in range(4)): before.append((k0,t,N,25-(N+4+143)//15))
# Characters nontrivial on C5 and with kernel line i on P/Z. With d=s-k on each line and D their sum,
# the trace is -2+3*d_i-D = 15m-192. Every d is 0 mod 5, so D = 10 mod 15. See characters.py.
out=[o for o in before if (sum(s-k for s,k in o[1])-o[0])%15==10]
if __name__=='__main__':
  from collections import Counter
  for name,L in (('before the last test',before),('surviving',out)): print(name,len(L),dict(sorted(Counter(o[2] for o in L).items())))
