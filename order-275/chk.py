# independent check: for every class rep, solve for y rows by a different method, then test cliques of 4 pairwise-orthogonal rows
import itertools,sys
reps=[l.strip() for l in open('rep.txt')]
def sols(e):
    # exact: choose per column multiset; constraint vector of 25 entries =2, weight 10, sum squares 12. MITM over columns halves
    cols=[]
    for j in range(10):
        opts=[]
        for y in itertools.product(range(3),repeat=5):
            if sum(v==2 for v in y)>1: continue
            vec=[0]*25
            for k,v in enumerate(y):
                for m in range(5): vec[5*m+(k-e[m][j])%5]+=v
            if max(vec)<=2: opts.append((y,tuple(vec),sum(v==2 for v in y)))
        cols.append(opts)
    def half(js):
        st={(tuple([0]*25),0):[()]}
        for j in js:
            n={}
            for (vec,d),L in st.items():
                w=sum(vec)//5
                for y,v2,dd in cols[j]:
                    if d+dd>1 or w+sum(y)>10: continue
                    nv=tuple(a+b for a,b in zip(vec,v2))
                    if max(nv)>2: continue
                    n.setdefault((nv,d+dd),[]).extend(t+(y,) for t in L)
            st=n
        return st
    A=half(range(5));B=half(range(5,10));out=[]
    for (v,d),L in A.items():
        for b in B.get((tuple(2-a for a in v),1-d),[]):
            out+= [t+b for t in L]
    return out
me=int(sys.argv[1])
for idx,l in enumerate(reps):
    if idx%4!=me: continue
    e=[[0]*10]+[[int(l[10*m+j]) for j in range(10)] for m in range(4)]
    S=sols(e)
    def orth(a,b): return all(sum(a[j][k]*b[j][(k+s)%5] for j in range(10) for k in range(5))==2 for s in range(5))
    n=len(S);ad=[[orth(S[i],S[j]) for j in range(n)] for i in range(n)]
    # max clique
    def ext(c,cand):
        best=len(c)
        for i,v in enumerate(cand): best=max(best,ext(c+[v],[u for u in cand[i+1:] if ad[v][u]]))
        return best
    print("class",idx,l,"rows",n,"orth pairs",sum(map(sum,ad))//2,"max mutually orthogonal",ext([],list(range(n))),flush=True)
