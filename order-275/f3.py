import glob
from collections import Counter
for name,pat in [('a=0','a275_[0-3].txt')]+[(g,f'a3_g{g}_?.txt') for g in ['01','0123','0112','011223']]:
    C=Counter();n=0
    for f in glob.glob(pat):
        for l in open(f):
            v=list(map(int,l.split()));k=40;d=[]
            for p in range(10): d.append(v[k]);k+=10-p
            C[sum(d)]+=1; ok=(sum(d)-18)%12==0 and sum(d)>=30 and sum(x>=2 for x in d)>=7; n+=ok
    print(name,dict(C),'pass',n)
