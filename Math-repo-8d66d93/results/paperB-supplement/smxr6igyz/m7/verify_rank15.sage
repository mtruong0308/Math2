from sage.all import *
import json, re
from collections import Counter, defaultdict
exec(open('structure_lib_ref.sage').read())

def parse_sections(fn):
    """Parse rank15_sections.txt -> dict class idx -> matrix ZZ."""
    txt=open(fn).read()
    blocks=re.split(r'=== class (\d+) ===', txt)
    out={}
    for i in range(1,len(blocks),2):
        idx=int(blocks[i]); body=blocks[i+1]
        rows=[]
        for line in body.strip().split('\n'):
            line=line.strip()
            if line.startswith('[') and line.endswith(']'):
                vals=[int(x) for x in line[1:-1].split()]
                if len(vals)==15:
                    rows.append(vals)
                    if len(rows)==15: break
        if rows:
            out[idx]=matrix(ZZ,rows)
    return out

def action_on_D(G, N):
    # column-action N on L; return permutation of discriminant group
    L=IntegralLattice(G); D=L.discriminant_group(); el=list(D)
    lifts=[vector(QQ,list(x.lift())) for x in el]
    def key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
    keys={key(v):i for i,v in enumerate(lifts)}
    perm=[]
    for v in lifts:
        w=N*v
        k=key(w)
        if k not in keys: return None
        perm.append(keys[k])
    return perm

print("=== Rank 15 Delta_3^2 genus: independent verification ===")
data=json.load(open('rank15_grams.json'))
assert len(data)==9
mass=QuadraticForm(ZZ,matrix(ZZ,data[0]['G'])).conway_mass()
print("genus mass =", mass)
assert mass == QQ(3773551)/QQ(385648863215616000)
secs=parse_sections('rank15_sections.txt')
print("parsed section matrices for classes:", sorted(secs.keys()))
assert sorted(secs.keys())==[0,1,2,3,5,6,7,8]

sum_inv=QQ(0); roots=[]; status={}
for d in data:
    idx=d['idx']; G=matrix(ZZ,d['G'])
    assert G.is_symmetric() and G.is_positive_definite() and G.det()==8
    assert all(G[i,i]%2==0 for i in range(15))
    L=IntegralLattice(G); D=L.discriminant_group()
    assert D.cardinality()==8 and D.invariants()==(2,2,2)
    qc=Counter(x.q() for x in D)
    assert qc==Counter({QQ(0):3, QQ(3)/2:3, QQ(1):1, QQ(1)/2:1}), (idx,qc)
    aut=QuadraticForm(ZZ,G).number_of_automorphisms()
    assert aut==ZZ(d['aut'])
    roots.append(d['nroots']); sum_inv += QQ(1)/QQ(aut)
    if idx in secs:
        M=secs[idx]
        assert M.transpose()*G*M==G, (idx,'not isometry')
        assert M*M==identity_matrix(ZZ,15), (idx,'not involution')
        perm=action_on_D(G,M)
        assert perm is not None and perm!=list(range(8)), (idx,'trivial discriminant action')
        status[idx]='SPLIT'
        if idx!=0:
            info=analyze_class(G)
            assert info['rankR']==15
            print("class",idx,"types",info['types'],"#roots",d['nroots'],"|O|",aut,
                  "|Out(R)|",info['out_order'],"|Stab|",info['stab_order'],
                  "explicit involution section OK, action",perm)
        else:
            print("class 0 (root rank 13): explicit involution section OK, action",perm)
    else:
        info=analyze_class(G)
        assert info['rankR']==15
        assert info['stab_order']==1 and not info['action_nonTrivial'], (idx,'not trivial-stab non-surjective')
        status[idx]='NON-SURJECTIVE'
        print("class",idx,"types",info['types'],"#roots",d['nroots'],"|O|",aut,
              "|Out(R)|",info['out_order'],"|Stab|",info['stab_order'],
              "action_nontrivial",bool(info['action_nonTrivial']),
              "=> Stab trivial => O(L)=W(R) acts trivially on A_L")
assert len(set(roots))==9
assert sum_inv==mass
print("root counts:", roots, "(all distinct)")
print("sum 1/|O(L)| =", sum_inv, "= mass: EXACT")
print("statuses:", status)
split_idx=[i for i in status if status[i]=='SPLIT']
nons=[i for i in status if status[i]=='NON-SURJECTIVE']
assert len(split_idx)==8 and nons==[4]
print("CERTIFIED: 8 split classes, 1 non-surjective class (index 4), all with A_L = Delta_3^2 and signature (15,0).")
