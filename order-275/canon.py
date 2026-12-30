# reduce orbit matrices up to T-swap and permutation of O's; use refinement + canonical by brute within classes
import sys, itertools
def full(l):
    p=l.split('|');a,b,c=map(int,p[0].split());t1=list(map(int,p[1].split()));t2=list(map(int,p[2].split()));u=list(map(int,p[3].split()))
    M=[[0]*8 for _ in range(8)];k=0
    for i in range(8):
        for j in range(i,8): M[i][j]=M[j][i]=u[k];k+=1
    return a,b,c,t1,t2,M
def canon1(a,b,c,t1,t2,M):
    col=[(t1[i],t2[i],M[i][i]) for i in range(8)]
    for _ in range(4):
        sig=[(col[i],tuple(sorted((M[i][j],col[j]) for j in range(8) if j!=i))) for i in range(8)]
        idx={s:k for k,s in enumerate(sorted(set(sig)))};col=[idx[s] for s in sig]
    best=None
    cl=[[i for i in range(8) if col[i]==k] for k in sorted(set(col))]
    for ps in itertools.product(*[itertools.permutations(x) for x in cl]):
        o=[i for p in ps for i in p]
        key=(tuple(t1[i] for i in o),tuple(t2[i] for i in o),tuple(M[o[i]][o[j]] for i in range(8) for j in range(i,8)))
        if best is None or key<best: best=key
    return (a,b,c)+best
S=set()
for l in open('orb.txt'):
    a,b,c,t1,t2,M=full(l)
    S.add(min(canon1(a,b,c,t1,t2,M),canon1(c,b,a,t2,t1,M)))
print(len(S),file=sys.stderr)
from collections import Counter
print(Counter(s[:3] for s in S),file=sys.stderr)
for s in sorted(S): print(*s[:3],*s[3],*s[4],*s[5])
