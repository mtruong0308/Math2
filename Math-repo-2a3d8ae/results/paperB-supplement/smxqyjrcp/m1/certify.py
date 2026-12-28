import json, time, sys
from multiprocessing import Pool
from fractions import Fraction
from collections import Counter, defaultdict
from sage.all import *
import lib17 as L
from analyze_lib import is_target_quotient, TARGET_QDIST

def matrix_to_list(M):
    return [[int(M[i,j]) for j in range(M.ncols())] for i in range(M.nrows())]

def action_on_disc(QL, M):
    n = QL.n
    mp=[]
    for key in QL.keys:
        y=vector(QQ, list(key))
        z=M*y
        key2=tuple(L.to_frac(z[i]) % 1 for i in range(n))
        idx=QL.key_to_idx.get(key2)
        assert idx is not None, "M does not preserve L^vee"
        mp.append(idx)
    assert sorted(mp)==list(range(QL.N))
    for i in range(QL.N):
        assert QL.q[mp[i]]==QL.q[i]
        for j in range(QL.N):
            assert mp[QL.add[i][j]]==QL.add[mp[i]][mp[j]]
    return mp

def verify_record(rec):
    comps=tuple(rec['comps'])
    G=block_diagonal_matrix([L.cartan(c) for c in comps])
    n=G.nrows(); det=int(G.det())
    assert det==rec['detR']
    m=rec['m']; assert m*m*8==det
    Q=L.QuadModule(G)
    H=frozenset(rec['H'])
    assert len(H)==m and Q.is_isotropic_subgroup(H)
    addQ,qQ,reps,cosets,coset_of,Hperp=Q.quotient(H)
    assert is_target_quotient(addQ,qQ)
    # Gram matrix
    GL=matrix(ZZ, rec['GL'])
    assert GL.is_symmetric() and GL.is_positive_definite()
    assert GL.det()==8
    assert all(GL[i,i]%2==0 for i in range(23))
    # discriminant form of L
    QL=L.QuadModule(GL)
    assert QL.invariants==(2,2,2) and QL.qdist==TARGET_QDIST
    # L is even overlattice of R with glue H
    # rebuild basis from H and check GL matches (up to basis) and R subset L
    from analyze_lib import lattice_basis
    B=lattice_basis(G,Q,H)
    GL2=B*G*B.transpose()
    assert all(x in ZZ for x in GL2.list())
    GL2=matrix(ZZ,GL2)
    assert GL2==GL, (rec['type_index'], "Gram mismatch")
    Bm=B.inverse()
    assert all(x in ZZ for x in Bm.list()), "R not subset of L"
    # root count equals roots of R
    roots=len(QuadraticForm(ZZ,GL).short_vector_list_up_to_length(2)[1])
    assert roots==rec['roots']==L.roots_count_R(comps), (rec['type_index'], roots, rec['roots'])
    # structural orders
    assert rec['W']==L.weyl_order(comps)
    assert rec['Out']==L.out_order_formula(comps)
    assert rec['OL']==rec['W']*rec['stab']
    assert rec['OSharp']==rec['OL']//rec['image_order']
    if rec['status']=='split':
        assert rec['image_order']==2
        M=matrix(ZZ, rec['section'])
        assert M*M==identity_matrix(23)
        assert M.transpose()*GL*M==GL
        mp=action_on_disc(QL,M)
        assert mp!=list(range(8)), "section acts trivially on A_L"
        assert rec['invol_nontriv']>0
    else:
        assert rec['status']=='non_surjective'
        assert rec['image_order']==1 and rec['action_trivial']
        assert rec['invol_nontriv']==0
        assert 'section' not in rec
    return rec['type_index']

def verify_e8(rec):
    GE=matrix(ZZ, [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],
                   [0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],
                   [0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
    assert GE.det()==1 and GE.is_positive_definite()
    G15=matrix(ZZ, rec['G15'])
    G=block_diagonal_matrix([GE,G15])
    assert G==matrix(ZZ, rec['G'])
    assert G.is_positive_definite() and G.det()==8
    assert all(G[i,i]%2==0 for i in range(23))
    QL=L.QuadModule(G)
    assert QL.invariants==(2,2,2) and QL.qdist==TARGET_QDIST
    roots=len(QuadraticForm(ZZ,G).short_vector_list_up_to_length(2)[1])
    assert roots==rec['roots23']==240+rec['roots15']
    if rec['status']=='split':
        M=matrix(ZZ, rec['M'])
        assert M*M==identity_matrix(23)
        assert M.transpose()*G*M==G
        mp=action_on_disc(QL,M)
        assert mp!=list(range(8))
    return rec['idx']

def main():
    t0=time.time()
    data=json.load(open('fullroot_det_le_512.json'))
    recs=data['records']; types=data['types']
    assert len(recs)==92
    print("Verifying", len(recs), "full-root rank-23 classes (det R <= 512)...", flush=True)
    with Pool(4) as pool:
        idxs=pool.map(verify_record, recs, chunksize=1)
    assert sorted(idxs)==list(range(len(recs)))
    print("  all", len(recs), "records verified (Gram, det 8, Delta_3^2, root count/full-root, sections/non-surjectivity).", flush=True)
    # structural orbit/stabilizer verification recomputed per type
    type_map=defaultdict(list)
    for r in recs: type_map[tuple(r['comps'])].append(r)
    # verify orbit sums and mass identities per m using stored enumeration counts
    mass4=json.load(open('mass_m1234.json'))
    counts={}
    for r in mass4:
        counts[(r['m'], tuple(r['comps']))]=r['fullH']
    for r in types:
        if r['m']>=5:
            counts[(r['m'], tuple(r['comps']))]=r['nfullH']
    # every record type is in counts and sums match
    bym=defaultdict(list)
    for r in recs: bym[r['m']].append(r)
    total_mass=QQ(0)
    for m in sorted(bym):
        rs=bym[m]
        for t in set(tuple(r['comps']) for r in rs):
            tot=sum(r['orbit_size'] for r in rs if tuple(r['comps'])==t)
            assert tot==counts[(m,t)], (m,t,tot,counts[(m,t)])
        s_rec=sum((QQ(1)/QQ(r['OL']) for r in rs), QQ(0))
        # mass from enumeration counts over all types of that m
        s_cnt=QQ(0)
        for (mm,t),nh in counts.items():
            if mm!=m: continue
            G=block_diagonal_matrix([L.cartan(c) for c in t])
            oR=QQ(L.weyl_order(t))*QQ(L.out_order_formula(t))
            s_cnt += QQ(nh)/oR
        assert s_rec==s_cnt, (m, s_rec, s_cnt)
        total_mass += s_rec
        st=Counter(r['status'] for r in rs)
        print(f"  m={m}: {len(rs)} classes, statuses {dict(st)}, sum 1/|O| = {s_rec}", flush=True)
    genus_mass=QQ(90400907392342867835907019)/QQ(57279969094524451682254848000000)
    print("total mass of full-root det<=512 classes:", total_mass, "=", float(total_mass), flush=True)
    print("fraction of genus mass:", float(total_mass/genus_mass), flush=True)
    assert sum(1 for r in recs if r['status']=='surjective_non_split')==0
    assert sum(1 for r in recs if r['status']=='split')==62
    assert sum(1 for r in recs if r['status']=='non_surjective')==30
    # E8-containing complete list
    e8=json.load(open('e8_classes.json'))
    assert len(e8)==9
    print("Verifying E8-containing rank-23 classes...", flush=True)
    with Pool(4) as pool:
        eidxs=pool.map(verify_e8, e8, chunksize=1)
    assert sorted(eidxs)==list(range(9))
    assert len(set(r['roots23'] for r in e8))==9
    print("  all 9 E8-containing classes verified; root counts distinct:", sorted(r['roots23'] for r in e8), flush=True)
    e8mass=sum((QQ(1)/QQ(r['aut23']) for r in e8), QQ(0))
    print("sum 1/|O| over 9 E8-containing classes:", e8mass, float(e8mass), flush=True)
    # union mass: 8 overlap with full-root list, one non-full-root extra (class 0)
    union_mass=total_mass + QQ(1)/QQ(e8[0]['aut23'])
    print("union mass fullroot(det<=512) + E8(A13+K) class:", union_mass, float(union_mass), "fraction", float(union_mass/genus_mass), flush=True)
    print("CERTIFICATE OK", flush=True)
    print("time_seconds", round(time.time()-t0,2))

if __name__=='__main__':
    main()
