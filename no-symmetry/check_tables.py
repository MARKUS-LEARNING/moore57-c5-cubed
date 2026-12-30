import re,json
t=open('../lean/Holonomy/Data.lean').read()
D={}
for m in re.finditer(r'def p(\d)([ab]) .*?ofTables #(\[.*?\]) #(\[.*?\])',t): D.setdefault(m[1],[]).append(json.loads(m[3]))
for i,gs in sorted(D.items()):
    e=tuple(range(56));S={e};q=[e]
    for a in q:
        for g in gs:
            b=tuple(g[x] for x in a)
            if b not in S:S.add(b);q.append(b)
    der2=sorted({sum(g[x]==x for x in range(56)) for g in S if g!=e and all(g[g[x]]==x for x in range(56))})
    print('group',i,'order',len(S),'fixed points of involutions',der2)
