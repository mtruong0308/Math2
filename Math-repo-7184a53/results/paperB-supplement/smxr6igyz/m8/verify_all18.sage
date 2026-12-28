from sage.all import *
import json
from collections import Counter

def red(x): return x-floor(x)
def qval(y,C):
    s=QQ(0); n=len(y)
    for i in range(n):
        if y[i]:
            t=QQ(0)
            for j in range(n):
                if y[j]: t+=C[i,j]*y[j]
            s+=y[i]*t
    return red(s/2)
def enum_module(C):
    n=C.nrows(); Cinv=C.change_ring(QQ).inverse()
    zero=tuple(QQ(0) for _ in range(n))
    gens=[tuple(red(QQ(Cinv[i,j])) for i in range(n)) for j in range(n)]
    elems={zero}; fr=[zero]
    while fr:
        nw=[]
        for x in fr:
            for g in gens:
                y=tuple(red(a+b) for a,b in zip(x,g))
                if y not in elems: elems.add(y); nw.append(y)
        fr=nw
    assert len(elems)==int(C.det())
    keys=[zero]+sorted(k for k in elems if k!=zero)
    return keys,{k:i for i,k in enumerate(keys)}
def dual_action_perm(M,G):
    keys,idx=enum_module(G)
    Ginv=G.change_ring(QQ).inverse()
    A=Ginv*M.transpose().inverse()*G
    res=[]
    for k in keys:
        yp=A*vector(QQ,k)
        kp=tuple(red(QQ(x)) for x in yp)
        res.append(idx[kp])
    return res
def root_system_type(G):
    Q=QuadraticForm(ZZ,G)
    roots=[vector(ZZ,v) for v in Q.short_vector_list_up_to_length(2)[1]]
    N=len(roots)
    R=matrix(ZZ,roots); Inn=R*G*R.transpose()
    adj=[[] for _ in range(N)]
    for i in range(N):
        for j in range(i+1,N):
            if Inn[i,j]!=0:
                adj[i].append(j); adj[j].append(i)
    seen=[False]*N; types=[]
    for i in range(N):
        if seen[i]: continue
        st=[i]; seen[i]=True; inds=[]
        while st:
            u=st.pop(); inds.append(u)
            for v in adj[u]:
                if not seen[v]: seen[v]=True; st.append(v)
        rc=[roots[k] for k in inds]; rk=matrix(ZZ,rc).rank(); n=len(inds)
        if n==rk*(rk+1): typ=f'A{rk}'
        elif n==2*rk*(rk-1): typ=f'D{rk}'
        elif n==72 and rk==6: typ='E6'
        elif n==126 and rk==7: typ='E7'
        elif n==240 and rk==8: typ='E8'
        else: typ=f'?{n}/{rk}'
        types.append((typ,rk,n))
    types.sort(key=lambda x:(-x[1],x[0]))
    return types

def cartan_D(n):
    M=matrix(ZZ,n,n,0)
    for i in range(n): M[i,i]=2
    for i in range(n-3): M[i,i+1]=M[i+1,i]=-1
    M[n-3,n-2]=M[n-2,n-3]=-1
    M[n-3,n-1]=M[n-1,n-3]=-1
    return M

data=json.load(open('explore18c_state.json'))
res=json.load(open('analyze18_explicit_results.json'))
assert len(data)==13 and len(res)==13
Qseed=QuadraticForm(ZZ,cartan_D(18))
mass=Qseed.conway_mass()
print('Genus mass (conway_mass of D18 seed):', mass)
mass_sum=QQ(0)
for i,(d,r) in enumerate(zip(data,res)):
    G=matrix(ZZ,d['gram']); Q=QuadraticForm(ZZ,G)
    assert G==G.transpose()
    assert all(G[j,j]%2==0 for j in range(18))
    assert Q.is_positive_definite()
    assert G.det()==4
    keys,idx=enum_module(G)
    qd=Counter(qval(k,G) for k in keys)
    assert qd==Counter({QQ(0):1, QQ(1)/4:2, QQ(1)/2:1}), (i,qd)
    assert Q.is_locally_equivalent_to(Qseed), ('different genus',i)
    assert Q.number_of_automorphisms()==int(d['aut']), ('aut mismatch',i)
    mass_sum += QQ(1)/QQ(int(d['aut']))
    rs=root_system_type(G)
    # compare to analyze blocks string
    print(f'class {i+1}: aut={d["aut"]} roots={rs} status={r["status"]} |S|={r["S_order"]} img={r["img_order"]}')
    if r['status']=='split':
        M=matrix(ZZ,r['section_matrix'])
        assert M.change_ring(ZZ)==M
        assert M.transpose()*G*M==G, ('not isometry',i)
        assert M*M==identity_matrix(ZZ,18), ('not involution',i)
        perm=dual_action_perm(M,G)
        assert perm!=list(range(len(perm))), ('acts trivially on A_L',i)
        # also check not identity? already
        assert any(M[j,k]!= (1 if j==k else 0) for j in range(18) for k in range(18))
    else:
        assert r['section_matrix'] is None
print('sum 1/|O(L)| =', mass_sum)
print('mass equality:', mass_sum==mass)
assert mass_sum==mass
# pairwise non-isometric
for i in range(13):
    Qi=QuadraticForm(ZZ,matrix(ZZ,data[i]['gram']))
    for j in range(i+1,13):
        Qj=QuadraticForm(ZZ,matrix(ZZ,data[j]['gram']))
        assert not Qi.is_globally_equivalent_to(Qj), ('isometric pair',i+1,j+1)
print('all 13 pairwise non-isometric: True')
print('VERIFY_ALL18 PASSED')
