from collections import Counter
C=Counter();n=0;out=open('orbf.txt','w')
for l in open('orbc.txt'):
    v=list(map(int,l.split()));a,b,c=v[:3];k=19;d=[]
    for i in range(8): d.append(v[k]);k+=8-i
    tr=sum(d);ac=a+c;opts=[]
    for (cc,s),T in {(1,4):52,(4,13):172,(7,7):112}.items():
        m0=(T-4-3*ac)//3
        r=tr-m0
        if r<0 or r%8: continue
        e=r//8; x=m0-4*e+64
        if x%15 or not 0<=x//15<=8: continue
        opts.append((cc,s,m0,e,x//15))
    C[(a,b,c,tr,tuple(opts))]+=1
    if opts: n+=1;out.write(l)
print(n)
for k,v in sorted(C.items()): print(k,v)
