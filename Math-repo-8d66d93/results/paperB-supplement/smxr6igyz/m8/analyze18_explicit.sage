from sage.all import *
from collections import Counter, deque
from math import factorial, gcd, lcm
import json, itertools, time, random
def red(x):
    return x - floor(x)
# ---------- standard Cartan matrices ----------
def cartan_A(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n):
        M[i,i]=2
        if i+1<n: M[i,i+1]=M[i+1,i]=-1
    return M
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i]=2
    for i in range(n-3): M[i,i+1]=M[i+1,i]=-1
    M[n-3,n-2]=M[n-2,n-3]=-1
    M[n-3,n-1]=M[n-1,n-3]=-1
    return M
def cartan_E6():
    return matrix(ZZ, [[2,-1,0,0,0,0],[-1,2,-1,0,0,0],[0,-1,2,-1,0,-1],[0,0,-1,2,-1,0],[0,0,0,-1,2,0],[0,0,-1,0,0,2]])
def cartan_E7():
    return matrix(ZZ, [[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,-1],[0,0,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],[0,0,-1,0,0,0,2]])
def cartan_E8():
    return matrix(ZZ, [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]])
def cartan_std(typ):
    t=typ[0]
    if t=='A': return cartan_A(typ[1])
    if t=='D': return cartan_D(typ[1])
    if typ=='E6': return cartan_E6()
    if typ=='E7': return cartan_E7()
    if typ=='E8': return cartan_E8()
    if typ=='M4': return matrix(ZZ,[[4]])
    raise ValueError(typ)

# ---------- root components of a lattice given by Gram G ----------
def root_components(G):
    Q = QuadraticForm(ZZ,G)
    roots = [vector(ZZ,v) for v in Q.short_vector_list_up_to_length(2)[1]]
    N=len(roots)
    R = matrix(ZZ, roots)
    Inn = R*G*R.transpose()
    adj=[[] for _ in range(N)]
    for i in range(N):
        for j in range(i+1,N):
            if Inn[i,j]!=0:
                adj[i].append(j); adj[j].append(i)
    seen=[False]*N; comps=[]
    for i in range(N):
        if seen[i]: continue
        st=[i]; seen[i]=True; inds=[]
        while st:
            u=st.pop(); inds.append(u)
            for v in adj[u]:
                if not seen[v]: seen[v]=True; st.append(v)
        comps.append([roots[k] for k in inds])
    # identify type
    out=[]
    for rc in comps:
        rk = matrix(ZZ, rc).rank()
        n=len(rc)
        if n==rk*(rk+1): typ=('A',rk)
        elif n==2*rk*(rk-1): typ=('D',rk)
        elif n==72 and rk==6: typ='E6'
        elif n==126 and rk==7: typ='E7'
        elif n==240 and rk==8: typ='E8'
        else: typ=('?',n,rk)
        out.append({'type':typ,'roots':rc,'rank':rk})
    out.sort(key=lambda d:(-d['rank'], str(d['type'])))
    return out

def simple_roots_component(rc, G):
    # rc list of integer vectors; return simple root list ordered somehow
    rk = matrix(ZZ, rc).rank()
    rootset = set(tuple(v) for v in rc)
    # choose generic w as linear combo of rc with random integer coeffs
    import random
    rng = random.Random(int(12345))
    for attempt in range(50):
        coeffs = [rng.randint(-5,5) for _ in rc]
        if all(c==0 for c in coeffs): continue
        w = sum((coeffs[i]*rc[i] for i in range(len(rc))), vector(ZZ,[0]*G.nrows()))
        vals = [ (r*G*w) for r in rc ]
        if all(v!=0 for v in vals):
            break
    else:
        raise RuntimeError('no generic w')
    pos = [r for r,v in zip(rc,vals) if v>0]
    posset = set(tuple(v) for v in pos)
    simple=[]
    for r in pos:
        tr=tuple(r)
        decomp=False
        for r1 in pos:
            d = tuple(r-r1)
            if d in posset:
                decomp=True; break
        if not decomp:
            simple.append(r)
    assert len(simple)==rk, (len(simple), rk)
    return simple

def cartan_graph(C):
    r=C.nrows()
    Gg=Graph(r)
    for i in range(r):
        for j in range(i+1,r):
            if C[i,j]!=0: Gg.add_edge(i,j)
    return Gg

def normalize_cartan(Cb, typ):
    Cstd = cartan_std(typ)
    r=Cb.nrows()
    if Cb == Cstd: return list(range(r))
    Gb=cartan_graph(Cb); Gs=cartan_graph(Cstd)
    ok, mp = Gb.is_isomorphic(Gs, certificate=True)
    assert ok
    # determine direction of mp
    # test building perm from mp both ways
    for direction in ('b2s','s2b'):
        if direction=='b2s':
            # mp: node in Gb -> node in Gs
            inv = {v:k for k,v in mp.items()}
            order = [inv[j] for j in range(r)]
        else:
            # mp: node in Gs -> node in Gb
            order = [mp[j] for j in range(r)]
        Cp = matrix(ZZ, r, r, lambda i,j: Cb[order[i],order[j]])
        if Cp == Cstd:
            return order
    # try brute permutations for small r? fallback
    raise RuntimeError(f'could not align Cartan for {typ}, Cb={Cb}')

# ---------- finite quadratic module helpers ----------
def frac_tuple(v):
    return tuple(red(QQ(x)) for x in v)

def add_mod1(a,b):
    return tuple(red(x+y) for x,y in zip(a,b))

def neg_mod1(a):
    return tuple(red(-x) for x in a)

def q_frac(y, C):
    # y tuple Fractions, C integer matrix
    s=QQ(0)
    n=len(y)
    for i in range(n):
        if y[i]:
            t=QQ(0)
            for j in range(n):
                if y[j]: t += C[i,j]*y[j]
            s += y[i]*t
    return red(s/2)

def b_frac(x,y,C):
    s=QQ(0)
    n=len(x)
    for i in range(n):
        if x[i]:
            t=QQ(0)
            for j in range(n):
                if y[j]: t += C[i,j]*y[j]
            s += x[i]*t
    return red(s)

def enum_quad_module(C):
    """Return list of element keys (tuple Fractions mod 1) of A_R = C^{-1}Z^n/Z^n, order det C."""
    n=C.nrows()
    Cinv = C.change_ring(QQ).inverse()
    zero = tuple(QQ(0) for _ in range(n))
    gens = [tuple(red(QQ(Cinv[i,j])) for i in range(n)) for j in range(n)]
    elems = {zero}
    frontier=[zero]
    while frontier:
        new=[]
        for x in frontier:
            for g in gens:
                y=add_mod1(x,g)
                if y not in elems:
                    elems.add(y); new.append(y)
        frontier=new
    N=int(C.det())
    assert len(elems)==N, (len(elems), N)
    keys=[zero]+sorted(k for k in elems if k!=zero)
    return keys, {k:i for i,k in enumerate(keys)}

# ---------- local Out actions on A_block ----------
def local_action_generators(Cb, typ):
    """Return list of (name, perm dict local_key -> local_key), and abstract local group name."""
    keys, idx = enum_quad_module(Cb)
    r=Cb.nrows()
    res=[]
    t=typ[0] if isinstance(typ,tuple) else typ
    if typ=='M4':
        # negation
        perm={k: neg_mod1(k) for k in keys}
        res.append(('neg', perm)); return res, 'C2'
    if t=='A':
        n=typ[1]
        if n==1: return [], '1'
        perm={k: neg_mod1(k) for k in keys}
        res.append(('diagram_neg', perm)); return res, 'C2'
    if t=='D':
        n=typ[1]
        if n==4:
            # identify 3 leaves
            Cg=cartan_graph(Cb)
            leaves=[v for v in Cg.vertices() if Cg.degree(v)==1]
            assert len(leaves)==3
            Cinv=Cb.change_ring(QQ).inverse()
            classes=[]
            for v in leaves:
                col=tuple(red(QQ(Cinv[i,v])) for i in range(r))
                classes.append(col)
            # the three nonzero classes
            nonzero=[k for k in keys if any(x!=0 for x in k)]
            assert set(classes)==set(nonzero) and len(nonzero)==3, (classes, nonzero)
            # generate transpositions among leaves classes (0,1) and (0,2)
            for a,b in [(0,1),(0,2)]:
                perm={}
                perm[tuple(QQ(0) for _ in range(r))]=tuple(QQ(0) for _ in range(r))
                ca,cb=classes[a],classes[b]
                third=[c for c in classes if c not in (ca,cb)][0]
                perm[ca]=cb; perm[cb]=ca; perm[third]=third
                # verify isometry q
                for k in keys:
                    assert q_frac(perm[k],Cb)==q_frac(k,Cb)
                res.append((f'S3_swap_{a}{b}', perm))
            return res, 'S3'
        else:
            # n>=5, find branch, long-arm leaf, short leaves
            Cg=cartan_graph(Cb)
            branch=[v for v in Cg.vertices() if Cg.degree(v)==3][0]
            leaves=[v for v in Cg.vertices() if Cg.degree(v)==1]
            # short leaves are neighbors of branch
            short=[v for v in leaves if Cg.has_edge(v,branch)]
            long=[v for v in leaves if v not in short]
            assert len(short)==2 and len(long)==1, (branch,leaves,short,long)
            Cinv=Cb.change_ring(QQ).inverse()
            def wclass(j): return tuple(red(QQ(Cinv[i,j])) for i in range(r))
            vc=wclass(long[0]); s1=wclass(short[0]); s2=wclass(short[1])
            zero=tuple(QQ(0) for _ in range(r))
            nonzero=[k for k in keys if any(x!=0 for x in k)]
            assert set([vc,s1,s2])==set(nonzero) and len(nonzero)==3, (vc,s1,s2,nonzero)
            assert len(set([vc,s1,s2]))==3
            perm={zero:zero, vc:vc, s1:s2, s2:s1}
            for k in keys:
                assert q_frac(perm[k],Cb)==q_frac(k,Cb)
                for k2 in keys:
                    assert b_frac(perm[k],perm[k2],Cb)==b_frac(k,k2,Cb)
            res.append(('D_swap_spinors', perm))
            return res, 'C2'
    if typ=='E6':
        perm={k: neg_mod1(k) for k in keys}
        for k in keys:
            assert q_frac(perm[k],Cb)==q_frac(k,Cb)
        res.append(('E6_diagram_neg', perm)); return res, 'C2'
    if typ in ('E7','E8'):
        return [], '1'
    raise ValueError(typ)

# ---------- explicit matrices for local outer automorphisms ----------
def dual_perm_from_mat(P, C, keys, keyidx):
    n=C.nrows()
    Cinv=C.change_ring(QQ).inverse()
    A=Cinv*P.transpose().inverse()*C
    res=[]
    for k in keys:
        yv=vector(QQ,k)
        yp=A*yv
        kp=tuple(red(QQ(x)) for x in yp)
        assert kp in keyidx, (k,kp)
        res.append(keyidx[kp])
    return tuple(res)

_LOCAL_MAT_CACHE={}
def local_matrices(Cb, typ, gl):
    """Return list of explicit integer matrices P (column convention P^T C P=C),
    aligned with gl=(name, perm_local_dict) from local_action_generators."""
    key=(typ, tuple(name for name,_ in gl))
    if key in _LOCAL_MAT_CACHE:
        return _LOCAL_MAT_CACHE[key]
    keys,keyidx=enum_quad_module(Cb)
    r=Cb.nrows()
    out=[]
    t=typ[0] if isinstance(typ,tuple) else typ
    if typ=='M4':
        Ps=[matrix(ZZ,[[-1]])]
    elif t=='A':
        n=typ[1]
        if n==1: Ps=[]
        else:
            P=matrix(ZZ,n,n,0)
            for i in range(n): P[n-1-i,i]=1
            Ps=[P]
    elif t=='D':
        n=typ[1]
        if n==4:
            # find two transposition matrices inducing the two S3 swaps
            targets=[]
            for name,pm in gl:
                tp=tuple(keyidx[pm[k]] for k in keys)
                targets.append(tp)
            Ps=[None]*len(targets)
            L=IntegralLattice(Cb)
            Im=identity_matrix(ZZ,4)
            for Pe in L.automorphisms():
                P=matrix(ZZ,Pe).transpose()
                if P*P!=Im or P.transpose()*Cb*P!=Cb: continue
                dp=dual_perm_from_mat(P,Cb,keys,keyidx)
                for j,tp in enumerate(targets):
                    if Ps[j] is None and dp==tp:
                        Ps[j]=P
                if all(x is not None for x in Ps): break
            assert all(x is not None for x in Ps)
        else:
            # D_n n>=5 odd sign change in standard coordinates
            B=matrix(ZZ,n,n,0)
            for i in range(n-1):
                B[i,i]=1; B[i+1,i]=-1
            B[n-2,n-1]=1; B[n-1,n-1]=1
            assert B.transpose()*B==Cb
            S=diagonal_matrix(ZZ,[-1]+[1]*(n-1))
            P=B.inverse()*S*B
            assert P.change_ring(ZZ)==P
            P=P.change_ring(ZZ)
            Ps=[P]
    elif typ=='E6':
        # find an outer involution inducing negation on A_{E6}=Z/3
        targets=[tuple(keyidx[pm[k]] for k in keys) for name,pm in gl]
        Ps=[None]*len(targets)
        L=IntegralLattice(Cb)
        Im=identity_matrix(ZZ,6)
        for Pe in L.automorphisms():
            P=matrix(ZZ,Pe).transpose()
            if P*P!=Im or P.transpose()*Cb*P!=Cb: continue
            dp=dual_perm_from_mat(P,Cb,keys,keyidx)
            for j,tp in enumerate(targets):
                if Ps[j] is None and dp==tp:
                    Ps[j]=P
            if all(x is not None for x in Ps): break
        assert all(x is not None for x in Ps)
    elif typ in ('E7','E8'):
        Ps=[]
    else:
        raise ValueError(typ)
    assert len(Ps)==len(gl), (typ,len(Ps),len(gl))
    for P,(name,pm) in zip(Ps,gl):
        assert P.transpose()*Cb*P==Cb
        assert P.det() in (1,-1)
        dp=dual_perm_from_mat(P,Cb,keys,keyidx)
        tp=tuple(keyidx[pm[k]] for k in keys)
        assert dp==tp, (typ,name)
    _LOCAL_MAT_CACHE[key]=Ps
    return Ps

# ---------- build blocks for each lattice ----------
def build_blocks(G, comps, is_class7=False):
    blocks=[]
    Ucols=[]
    for comp in comps:
        typ=comp['type']; rc=comp['roots']
        simple = simple_roots_component(rc, G)
        Cb_raw = matrix(ZZ, len(simple), len(simple), lambda i,j: simple[i]*G*simple[j])
        # verify type
        order = normalize_cartan(Cb_raw, typ)
        simple_norm = [simple[i] for i in order]
        Cb = matrix(ZZ, len(simple_norm), len(simple_norm), lambda i,j: simple_norm[i]*G*simple_norm[j])
        assert Cb == cartan_std(typ), (typ, Cb)
        blocks.append({'type':typ,'rank':len(simple_norm),'C':Cb})
        Ucols.extend(simple_norm)
    if is_class7:
        # find orthogonal complement vector in L to root span
        Ur = matrix(ZZ, 18, len(Ucols), lambda i,j: Ucols[j][i])  # columns roots
        A = Ur.transpose()*G  # rank17 x 18
        K = A.right_kernel_matrix()  # basis rows over QQ?
        assert K.nrows()==1, K.nrows()
        v = vector(QQ, K.row(0))
        # clear denominators primitive
        den = lcm(*[int(x.denominator()) for x in v])
        vi = [int(x*den) for x in v]
        from math import gcd
        g=0
        for x in vi: g=gcd(g,abs(x))
        vi=[x//g for x in vi]
        m=vector(ZZ, vi)
        assert m*G*m == 4, m*G*m
        assert all((m*G*u)==0 for u in Ucols)
        blocks.append({'type':'M4','rank':1,'C':matrix(ZZ,[[4]])})
        Ucols.append(m)
    assert len(Ucols)==18
    U = matrix(ZZ, 18, 18, lambda i,j: Ucols[j][i])
    C = U.transpose()*G*U
    # verify block diagonal
    Cstd = block_diagonal_matrix([b['C'] for b in blocks])
    assert C == Cstd, (C, Cstd)
    return blocks, U, C

# ---------- main analysis ----------
def analyze_lattice(G, label, is_class7=False, aut_known=None):
    comps = root_components(G)
    blocks, U, C = build_blocks(G, comps, is_class7=is_class7)
    n=18
    keys, keyidx = enum_quad_module(C)
    N=len(keys)
    assert N==int(C.det())
    # glue H = L/R' in A_{R'} from columns of U^{-1}
    Uinv = U.change_ring(QQ).inverse()
    gen_cols=[]
    for j in range(n):
        col=tuple(red(QQ(Uinv[i,j])) for i in range(n))
        # verify in A_R
        assert col in keyidx, (j,col)
        gen_cols.append(col)
    # subgroup generated by the columns (closure under addition in A_R)
    zero=tuple(QQ(0) for _ in range(n))
    Hkeys={zero}
    frontier=[zero]
    while frontier:
        new=[]
        for x in frontier:
            for g in gen_cols:
                y=add_mod1(x,g)
                if y not in Hkeys:
                    Hkeys.add(y); new.append(y)
        frontier=new
    m = int(round((QQ(int(C.det()))/4).sqrt()))
    assert len(Hkeys)==m, (len(Hkeys), m, int(U.det()))
    Hidx=set(keyidx[k] for k in Hkeys)
    # verify isotropic
    for h in Hkeys:
        assert q_frac(h,C)==0, ('H not isotropic',h,q_frac(h,C))
    # verify quotient
    Hperp=[x for x in range(N) if all(b_frac(keys[x],keys[h],C)==0 for h in Hidx)]
    assert len(Hperp)==N//m
    # cosets
    cosets=[]; coset_of={}
    for x in Hperp:
        if x in coset_of: continue
        cid=len(cosets)
        c=set()
        for h in Hidx:
            # add x+h: use global key addition
            y=add_mod1(keys[x], keys[h])
            yi=keyidx[y]
            c.add(yi); coset_of[yi]=cid
        assert len(c)==m
        cosets.append(c)
    assert len(cosets)==4
    qQ=[]
    for c in cosets:
        vals={q_frac(keys[x],C) for x in c}
        assert len(vals)==1
        qQ.append(next(iter(vals)))
    assert Counter(qQ)==Counter({QQ(0):1, QQ(1)/4:2, QQ(1)/2:1}), (label, Counter(qQ))

    # offsets of blocks
    offsets=[]; off=0
    for b in blocks:
        offsets.append((off, off+b['rank'])); off+=b['rank']
    assert off==18

    # local actions
    local_gens=[]
    local_group_info=[]
    local_gls=[]
    local_Ps=[]
    for bi,b in enumerate(blocks):
        gl, gname = local_action_generators(b['C'], b['type'])
        local_group_info.append((b['type'],gname))
        local_gls.append(gl)
        local_Ps.append(local_matrices(b['C'], b['type'], gl))
        for name, perm_local in gl:
            # lift to global perm on indices
            a=offsets[bi][0]; e=offsets[bi][1]
            gp=[None]*N
            for ki,key in enumerate(keys):
                loc=key[a:e]
                im=perm_local[loc]
                newkey = key[:a]+im+key[e:]
                gp[ki]=keyidx[newkey]
            assert len(set(gp))==N
            local_gens.append((f'local{bi}:{name}', gp))

    # group blocks by type for permutations
    type_groups={}
    for bi,b in enumerate(blocks):
        type_groups.setdefault(b['type'],[]).append(bi)

    # abstract points allocation and generators
    # For each type group: local group size via local_group_info and multiplicity
    # build abstract X points
    abs_gens=[]  # (name, abs_perm, A_perm)
    gen_mats=[]
    # first assign abstract point slices per type group
    # For Out C2: 2 points per block; Out S3: 3 per block; trivial: 1 per block
    abs_offset=0
    type_abs={}
    for typ,bis in type_groups.items():
        # determine local outer group name from first block
        gname = local_group_info[bis[0]][1]
        if gname=='C2': xsize=2
        elif gname=='S3': xsize=3
        else: xsize=1
        type_abs[typ]={'bis':bis,'xsize':xsize,'start':abs_offset}
        abs_offset += xsize*len(bis)
    M=abs_offset
    ident_abs=tuple(range(M)); ident_A=tuple(range(N))
    def compose(p,q): # p after q
        return tuple(p[q[i]] for i in range(len(q)))
    # local generators per block
    for bi,b in enumerate(blocks):
        gl=local_gls[bi]
        gname=local_group_info[bi][1]
        typ=b['type']
        info=type_abs[typ]
        pos_in_group=info['bis'].index(bi)
        xsize=info['xsize']; st=info['start']
        for gi,(name,perm_local) in enumerate(gl):
            # A_perm already computed in local_gens? find matching
            # rebuild global A perm
            a=offsets[bi][0]; e=offsets[bi][1]
            gp=[None]*N
            for ki,key in enumerate(keys):
                loc=key[a:e]; im=perm_local[loc]
                gp[ki]=keyidx[key[:a]+im+key[e:]]
            # abs perm
            ap=list(ident_abs)
            base=st+xsize*pos_in_group
            if gname=='C2':
                # the single local generator swaps two points in block
                assert gi==0
                ap[base],ap[base+1]=ap[base+1],ap[base]
            elif gname=='S3':
                # we have two generators: swap (0,1) and (0,2)
                if gi==0: # swap 0,1
                    ap[base],ap[base+1]=ap[base+1],ap[base]
                elif gi==1: # swap 0,2
                    ap[base],ap[base+2]=ap[base+2],ap[base]
                else: raise ValueError
            else:
                assert False
            abs_gens.append((f'{typ}#{pos_in_group}:{name}', tuple(ap), tuple(gp)))
            # explicit matrix on R' basis
            P_local=local_Ps[bi][gi]
            Pgen=identity_matrix(ZZ,18)
            a0=offsets[bi][0]
            for ii in range(b['rank']):
                for jj in range(b['rank']):
                    Pgen[a0+ii,a0+jj]=P_local[ii,jj]
            gen_mats.append(Pgen)
    # factor permutation generators (adjacent swaps)
    for typ,info in type_abs.items():
        bis=info['bis']; c=len(bis); xsize=info['xsize']; st=info['start']
        for j in range(c-1):
            bi1,bi2=bis[j],bis[j+1]
            # A perm: swap block slices
            a1,e1=offsets[bi1]; a2,e2=offsets[bi2]
            assert e1-a1 == e2-a2
            gp=[None]*N
            for ki,key in enumerate(keys):
                k1=key[a1:e1]; k2=key[a2:e2]
                newkey=list(key)
                newkey[a1:e1]=k2
                newkey[a2:e2]=k1
                gp[ki]=keyidx[tuple(newkey)]
            assert len(set(gp))==N
            # abs perm swap X-blocks
            ap=list(ident_abs)
            b1=st+xsize*j; b2=st+xsize*(j+1)
            for t in range(xsize):
                ap[b1+t],ap[b2+t]=ap[b2+t],ap[b1+t]
            abs_gens.append((f'swap_{typ}_{j}{j+1}', tuple(ap), tuple(gp)))
            # explicit block permutation matrix
            rk=e1-a1
            Pswap=zero_matrix(ZZ,18,18)
            used=set(range(a1,e1))|set(range(a2,e2))
            for ii in range(18):
                if ii not in used: Pswap[ii,ii]=1
            for t in range(rk):
                Pswap[a1+t,a2+t]=1
                Pswap[a2+t,a1+t]=1
            gen_mats.append(Pswap)

    assert len(gen_mats)==len(abs_gens), (len(gen_mats), len(abs_gens))
    for (nm,ap,gp),Pgen in zip(abs_gens,gen_mats):
        assert Pgen.transpose()*C*Pgen==C, ('gen not isometry',nm)
        assert Pgen.det()**2==1
    # BFS group closure with parent pointers
    gens=[(ap,gp) for _,ap,gp in abs_gens]
    # compose pairs
    def comp_pair(x,y):
        return (compose(x[0],y[0]), compose(x[1],y[1]))
    ident=(ident_abs,ident_A)
    parent={ident:None}
    order_list=[ident]
    ptr=0
    while ptr < len(order_list):
        x=order_list[ptr]; ptr+=1
        for gi,g in enumerate(gens):
            z=comp_pair(g,x)
            if z not in parent:
                parent[z]=(x,gi); order_list.append(z)
    group=set(parent.keys())
    # element order
    def perm_order(p):
        seen=[False]*len(p); o=1
        from math import gcd
        for i in range(len(p)):
            if not seen[i]:
                l=0; j=i
                while not seen[j]:
                    seen[j]=True; j=p[j]; l+=1
                o=o*l//gcd(o,l)
        return o

    # stabilizer of H
    S=[]
    for ap,gp in group:
        imgH={gp[h] for h in Hidx}
        if imgH==Hidx:
            S.append((ap,gp))
    # induced quotient permutation
    def quotient_perm(gp):
        perm=[]
        for c in cosets:
            imgs={gp[x] for x in c}
            # should be one coset
            cid=None
            for c2 in cosets:
                if imgs <= c2:
                    cid=cosets.index(c2); break
            assert cid is not None
            perm.append(cid)
        return tuple(perm)
    qperms=set(quotient_perm(gp) for ap,gp in S)
    # image order
    img_order=len(qperms)
    # check existence involution in S with nontrivial quotient action
    has_inv_nontriv=False
    has_order4_nontriv=False
    invol_orders=Counter()
    for ap,gp in S:
        o=perm_order(ap)  # order in Out(R')
        qp=quotient_perm(gp)
        if o==2:
            invol_orders[qp!=tuple(range(4))]+=1
            if qp!=tuple(range(4)): has_inv_nontriv=True
        if qp!=tuple(range(4)) and o>2:
            has_order4_nontriv=True
    assert img_order in (1,2)
    if img_order==1:
        status='non-surjective'
    else:
        status='split' if has_inv_nontriv else 'SURJECTIVE-NON-SPLIT'
    section_matrix=None
    if status=='split':
        # pick an involution in S acting nontrivially on quotient
        target=None
        for elem in S:
            ap,gp=elem
            if perm_order(ap)==2 and quotient_perm(gp)!=tuple(range(4)):
                target=elem; break
        assert target is not None
        chain=[]
        z=target
        while parent[z] is not None:
            x,gi=parent[z]
            chain.append(gi)
            z=x
        # P_z = P_gi_1 * P_gi_2 * ... in collected order
        P_R=identity_matrix(ZZ,18)
        for gi in chain:
            P_R=P_R*gen_mats[gi]
        assert P_R*P_R==identity_matrix(ZZ,18)
        assert P_R.transpose()*C*P_R==C
        M=U*P_R*Uinv
        assert M.change_ring(ZZ)==M, ('section matrix not integral',label)
        M=M.change_ring(ZZ)
        assert M.transpose()*G*M==G
        assert M*M==identity_matrix(ZZ,18)
        # verify nontrivial action on A_L = L^v/L
        keysL,keyidxL=enum_quad_module(G)
        Ginv=G.change_ring(QQ).inverse()
        Adual=Ginv*M.transpose().inverse()*G
        acts=[]
        for k in keysL:
            yp=Adual*vector(QQ,k)
            kp=tuple(red(QQ(x)) for x in yp)
            acts.append(keyidxL[kp])
        assert acts != list(range(len(keysL))), ('section acts trivially',label)
        section_matrix=[[int(x) for x in row] for row in M.rows()]
    return {
        'label':label,'blocks':[str(b['type']) for b in blocks],'N':N,'m':m,
        'Out_order':len(group),'S_order':len(S),'img_order':img_order,
        'status':status,'invol_nontriv':has_inv_nontriv,
        'invol_counts':dict(invol_orders),
        'local_groups':[str(x) for x in local_group_info],
        'm_detU':int(abs(U.det())),
        'Hidx':sorted(Hidx),
        'qdist':{str(k):v for k,v in Counter(q_frac(k,C) for k in keys).items()},
        'aut_known':aut_known,
        'section_matrix':section_matrix,
        'num_generators':len(abs_gens)
    }

def main():
    data=json.load(open('explore18c_state.json'))
    rootsys = [
     [('D',18)], [('D',10),('E',8)], [('E',8),('E',8),('A',1),('A',1)],
     [('A',15),('A',3)], [('D',12),('D',6)], [('E',7),('E',7),('D',4)],
     [('A',11),('E',6)], [('D',10),('E',7),('A',1)], [('D',16),('A',1),('A',1)],
     [('D',8),('D',8),('A',1),('A',1)], [('D',6),('D',6),('D',6)], [('A',9),('A',9)], [('A',17),('A',1)]
    ]
    out=[]
    for i,d in enumerate(data):
        G=matrix(ZZ,d['gram'])
        t=time.time()
        res=analyze_lattice(G, f'class{i+1}', is_class7=(i+1==7), aut_known=int(d['aut']))
        print(f"=== class {i+1}: {res['blocks']} N={res['N']} m={res['m']} Out={res['Out_order']} |S|={res['S_order']} img={res['img_order']} status={res['status']} inv_nontriv={res['invol_nontriv']} t={time.time()-t:.1f}", flush=True)
        out.append(res)
    json.dump(out, open('analyze18_explicit_results.json','w'), indent=1, default=str)
    print('done explicit' )

main()
