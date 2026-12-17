from common import *
import os, glob, itertools

classes14=load_grams('classes14.txt')
lattices = {
 'R10_D10': D(10),
 'R10_E8+A1^2': block_diagonal_matrix(E8(), matrix(ZZ,[[2,0],[0,2]])),
 'R14_D14': D(14),
 'R14_E8+D6': block_diagonal_matrix(E8(), D(6)),
 'R14_L4': classes14[2],
 'R14_L5': classes14[3],
}

def load_gens(name):
    fn='gens/'+name.replace('+','p').replace('^','').replace('_','')+'.txt'
    lines=[l.strip() for l in open(fn) if l.strip()]
    def parse(s): return matrix(ZZ,[[ZZ(x) for x in r.split(',')] for r in s.split(';')])
    G=parse(lines[0]); gs=[parse(l) for l in lines[1:]]
    return G,gs

def disc_info(G):
    n=G.nrows()
    D,U,V,gens,coords=discr_group(G)
    elems=list(itertools.product(*[range(d) for d in coords]))
    vec={}
    q={}
    for c in elems:
        x=sum((c[i]*gens[i] for i in range(len(gens))), start=vector(QQ,n,[0]*n))
        vec[c]=x; val=qval(G,x); q[c]=val-floor(val)
    return elems,vec,q

def action_perm(G,M,elems,vec):
    return {c: class_coords(G, M*vec[c]) for c in elems}

for name,G in lattices.items():
    print("="*60)
    print(name)
    elems,vec,q=disc_info(G)
    ident={c:c for c in elems}
    # check -I in kernel
    n=G.nrows()
    negI=-identity_matrix(ZZ,n)
    permm=action_perm(G,negI,elems,vec)
    print("  -I action trivial:", permm==ident, " -I^2=I:", negI*negI==identity_matrix(ZZ,n))
    Gsaved,gs=load_gens(name)
    assert Gsaved==G, (name,"Gram mismatch")
    # find involutions outside kernel among saved gens
    found=[]
    for j,M in enumerate(gs):
        assert M.transpose()*G*M==G
        perm=action_perm(G,M,elems,vec)
        triv=(perm==ident)
        inv=(M*M==identity_matrix(ZZ,n))
        if (not triv) and inv:
            found.append(j)
    print("  saved gens that are involutions outside kernel:",found)
    # construct structural involutions where none listed
    if name=='R10_E8+A1^2':
        # block diag I8, swap
        S=identity_matrix(ZZ,10)
        S[8,8]=0; S[9,9]=0; S[8,9]=1; S[9,8]=1
        assert S.transpose()*G*S==G and S*S==identity_matrix(ZZ,10)
        perm=action_perm(G,S,elems,vec)
        print("  structural swap involution: trivial?",perm==ident,"action",[list(perm[c]) for c in elems])
        found.append('S')
    if name=='R14_L5':
        S=identity_matrix(ZZ,14)
        S[0:7,0:7]=zero_matrix(ZZ,7,7); S[7:14,7:14]=zero_matrix(ZZ,7,7)
        S[0:7,7:14]=identity_matrix(ZZ,7); S[7:14,0:7]=identity_matrix(ZZ,7)
        assert S.transpose()*G*S==G and S*S==identity_matrix(ZZ,14)
        perm=action_perm(G,S,elems,vec)
        print("  structural block swap involution: trivial?",perm==ident,"action",[list(perm[c]) for c in elems])
        found.append('S')
    print("  HAS involution outside kernel:", len(found)>0)
    if name in ['R14_E8+D6','R14_L4','R10_D10','R14_D14']:
        j=found[0]
        M=gs[j]
        print("  involution matrix (gen",j,"):")
        for row in M.rows(): print("   ",list(row))
