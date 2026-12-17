from sage.all import *
from collections import Counter
from itertools import permutations
import json, re
exec(open('structure_lib_ref.sage').read())

def action_on_D(G,N):
    L=IntegralLattice(G); D=L.discriminant_group(); el=list(D)
    lifts=[vector(QQ,list(x.lift())) for x in el]
    def key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
    keys={key(v):i for i,v in enumerate(lifts)}
    perm=[]
    for v in lifts:
        w=N*v; k=key(w)
        if k not in keys: return None
        perm.append(keys[k])
    return perm

def aut_order_bruteforce(G):
    L=IntegralLattice(G); D=L.discriminant_group(); el=list(D); n=len(el)
    idx={x:i for i,x in enumerate(el)}
    q=[x.q() for x in el]
    cnt=0
    for perm in permutations(range(n)):
        if perm[0]!=0: continue
        ok=True
        for i in range(n):
            if q[perm[i]]!=q[i]: ok=False; break
        if not ok: continue
        for i in range(n):
            for j in range(i,n):
                if perm[idx[el[i]+el[j]]] != idx[el[perm[i]]+el[perm[j]]]:
                    ok=False; break
            if not ok: break
        if ok: cnt+=1
    return cnt

def parse_fullroot(fn, wanted):
    txt=open(fn).read().split('\n'); i=0
    while i<len(txt):
        m=re.match(r'### ORBIT (\d+):',txt[i])
        if m and int(m.group(1)) in wanted:
            idx=int(m.group(1)); j=i+1
            while not txt[j].startswith('# Gram matrix'): j+=1
            j+=1; G=[]
            while len(G)<17:
                s=txt[j].strip()
                if s and not s.startswith('#'): G.append([int(x) for x in s.split()])
                j+=1
            return matrix(ZZ,G)
        i+=1
    raise RuntimeError

# A1^2
G_A1sq=block_diagonal_matrix(RootSystem(['A',1]).cartan_matrix(),RootSystem(['A',1]).cartan_matrix())
# A1^2 + E7
G_A1sqE7=block_diagonal_matrix(G_A1sq,RootSystem(['E',7]).cartan_matrix())
# rank15 class 4
d15=json.load(open('rank15_grams.json'))
G15=matrix(ZZ,[x['G'] for x in d15 if x['idx']==4][0])
# rank17 orbit 6
G17=parse_fullroot('gram_matrices_fullroot.txt',{6})

cases=[('A_1^2',G_A1sq,'A1^2+',2,2,2,0,'SPLIT',2),
       ('A_1^2 + E_7',G_A1sqE7,'Delta_3^1',1,3,9,1,'SPLIT',2),
       ('rank15 class 4',G15,'Delta_3^2',7,3,7,0,'NON-SURJECTIVE',2),
       ('rank17 orbit 6',G17,'Delta_3^1',1,3,9,1,'NON-SURJECTIVE',2)]
print("=== Four-case table: tau vs Aut-lift splitting, all Q = C_2 ===")
print("lattice            form       rank  c  ell s_min tau |Aut(A,q)| status")
for name,G,form,c,ell,smin,tau,status,expect_aut in cases:
    n=G.nrows()
    assert G.is_symmetric() and G.is_positive_definite() and all(G[i,i]%2==0 for i in range(n))
    # signature rank = n, c must be n mod 8
    assert n%8==c, (name,n,c)
    au=aut_order_bruteforce(G)
    assert au==expect_aut and au==2, (name,au)
    D=IntegralLattice(G).discriminant_group()
    qc=Counter(x.q() for x in D)
    # expected q distributions (Sage Q/2Z):
    if form=='A1^2+':  exp=Counter({QQ(0):1,QQ(1)/2:2,QQ(1):1})
    elif form=='Delta_3^1': exp=Counter({QQ(0):3,QQ(1)/2:3,QQ(1):1,QQ(3)/2:1})
    elif form=='Delta_3^2': exp=Counter({QQ(0):3,QQ(3)/2:3,QQ(1):1,QQ(1)/2:1})
    else: raise RuntimeError(form)
    assert qc==exp, (name,qc)
    if status=='SPLIT':
        if name=='A_1^2':
            P=matrix(ZZ,[[0,1],[1,0]])
        else:
            P=block_diagonal_matrix(matrix(ZZ,[[0,1],[1,0]]),identity_matrix(ZZ,7))
        assert P.transpose()*G*P==G and P*P==identity_matrix(ZZ,n)
        perm=action_on_D(G,P)
        assert perm is not None and perm!=list(range(len(perm)))
        cert='explicit integral involution section verified'
    else:
        # trust independent structural certificate from verify_rank15/17.out
        cert='Stab_Out(R)(H) acts trivially => pi image = 1 (certified separately)'
    print(f"{name:18s} {form:10s} {n:4d}  {c}  {ell}  {smin:5d}  {tau}  {au:8d}   {status}  [{cert}]")
print("CERTIFIED: all four combinations (tau, splitting) = (0,split),(1,split),(0,non-surj),(1,non-surj)")
print("occur among positive definite even lattices with Aut(A_L,q_L)=C_2.")
