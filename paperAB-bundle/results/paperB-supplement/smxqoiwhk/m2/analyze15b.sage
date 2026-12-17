from sage.all import *
import json
data=json.load(open('rank15_classes.json'))
def analyze(G):
    Q=QuadraticForm(ZZ,G)
    roots=[tuple(r) for r in Q.short_vector_list_up_to_length(2)[1]]
    S=set(roots)
    # generic v
    import random
    rng=random.Random(int(123))
    n=G.nrows()
    while True:
        v=[rng.randint(-100,100) for _ in range(n)]
        vals=[sum(a[i]*v[i] for i in range(n)) for a in roots]
        if all(x!=0 for x in vals): break
    pos=[a for a,x in zip(roots,vals) if x>0]
    posset=set(pos)
    simple=[]
    for a in pos:
        is_sum=False
        for b in pos:
            c=tuple(a[i]-b[i] for i in range(n))
            if c in posset:
                is_sum=True; break
        if not is_sum: simple.append(a)
    V=matrix(QQ, simple)
    m=len(simple)
    Gram=matrix(ZZ,m,m,lambda i,j: ZZ((V[i]*G*V[j].column())[0]))
    # components
    seen=set(); comps=[]
    for i in range(m):
        if i in seen: continue
        stack=[i]; comp=[]; seen.add(i)
        while stack:
            u=stack.pop(); comp.append(u)
            for w in range(m):
                if w not in seen and Gram[u,w]!=0:
                    seen.add(w); stack.append(w)
        comps.append(comp)
    desc=[]
    for comp in comps:
        sub=Gram.matrix_from_rows_and_columns(comp,comp)
        desc.append((len(comp), int(sub.det())))
    return len(roots), len(simple), V.rank(), desc, Gram.det()
for d in data:
    G=matrix(ZZ,d['G'])
    print('class',d['idx'], analyze(G), flush=True)
