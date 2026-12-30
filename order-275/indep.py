# Independent rebuild of the 5x10 difference tables: whole rows as vectors + clique search (no column-by-column search)
import itertools,numpy as np
base=np.repeat(np.arange(5),2)
def bal(M): # rows of M: each value twice
    return np.all([(M==v).sum(1)==2 for v in range(5)],axis=0)
rows=[]
def gen(pre,left):
    if len(pre)==10: rows.append(pre);return
    for v in range(5):
        if left[v]: gen(pre+(v,),left[:v]+(left[v]-1,)+left[v+1:])
gen((),(2,)*5)
R=np.array(rows,dtype=np.int8);print("balanced rows",len(R))
R=R[bal((R-base)%5)];n=len(R);print("compatible with row 1",n)
adj=np.zeros((n,n),dtype=bool)
for i in range(n): adj[i]=bal((R-R[i])%5)
print("compatible pairs",adj.sum())
tables=set();tot=0
A=R.astype(np.int64);w5=5
code=A
import sys
for i in range(n):
    # use column swaps: only take i minimal under the 32 swaps (sorted inside each pair of equal columns)
    r=R[i]
    if any(r[2*k]>r[2*k+1] for k in range(5)): continue
    J=np.nonzero(adj[i])[0]
    sub=adj[np.ix_(J,J)]
    a,b=np.nonzero(sub)
    if not len(a): continue
    X=np.stack([np.broadcast_to(r,(len(a),10)),R[J[a]],R[J[b]]],1).astype(np.int64) # m x3x10
    key=X[:,0]*25+X[:,1]*5+X[:,2]
    for k in range(5):
        p=key[:,2*k:2*k+2].copy();p.sort(1);key[:,2*k:2*k+2]=p
    key=np.unique(key,axis=0)
    for q in key: tables.add(bytes(q.astype(np.uint8)))
print("tables",len(tables))
other=set()
for l in open('dm.txt'):
    l=l.strip();other.add(bytes(int(l[10+j])*25+int(l[20+j])*5+int(l[30+j]) for j in range(10)))
print("from dm.cpp",len(other),"identical sets:",tables==other)
