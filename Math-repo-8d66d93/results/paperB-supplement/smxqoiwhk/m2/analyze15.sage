from sage.all import *
import json
data=json.load(open('rank15_classes.json'))
def simple_roots(roots):
    # roots: list of tuples (all roots, including negatives)
    S=set(tuple(r) for r in roots)
    simple=[]
    for a in S:
        if all(tuple(a[i]-b[i] for i in range(len(a))) not in S for b in S):
            simple.append(a)
    return simple
def identify(G):
    Q=QuadraticForm(ZZ,G)
    roots=[tuple(r) for r in Q.short_vector_list_up_to_length(2)[1]]
    assert len(roots)==len(set(roots))
    # include negatives? short_vector_list_up_to_length(2)[1] gives vectors of length 2? check
    S=simple_roots(roots)
    # filter essential: simple roots should have pairwise inner products <=0 and rank len
    # get a basis subset
    # Build graph on S
    m=len(S)
    # Check S is independent and Cartan
    A=matrix(QQ, S)
    rk=A.rank()
    C=matrix(ZZ, [[2*0 for _ in range(m)] for _ in range(m)])
    # Gram matrix of simple roots
    V=matrix(QQ,S)
    # bilinear form G: (x,y)=x G y^T? vectors as rows: x*G*y^T
    Gram=matrix(ZZ, m, m, lambda i,j: ZZ(V[i]*G*V[j].column()))
    return len(roots), rk, m, Gram
for d in data:
    G=matrix(ZZ,d['G'])
    Q=QuadraticForm(ZZ,G)
    roots=[tuple(r) for r in Q.short_vector_list_up_to_length(2)[1]]
    S=simple_roots(roots)
    print('class',d['idx'],'nroots',len(roots),'nsimple',len(S))
    # verify simple roots rank
    if S:
        V=matrix(QQ,S)
        print(' rank simple',V.rank())
        Gram=matrix(ZZ,len(S),len(S),lambda i,j: ZZ(V[i]*G*V[j].column()))
        # components by nonzero offdiag
        n=len(S)
        seen=set(); comps=[]
        for i in range(n):
            if i in seen: continue
            stack=[i]; comp=[]; seen.add(i)
            while stack:
                u=stack.pop(); comp.append(u)
                for v in range(n):
                    if v not in seen and Gram[u,v]!=0:
                        seen.add(v); stack.append(v)
            comps.append(comp)
        for comp in comps:
            sub=Gram.matrix_from_rows_and_columns(comp,comp)
            # count roots in component
            print('  comp size',len(comp),'det',sub.det(),'rows',sub.rows())
        print(' total det', Gram.det())
