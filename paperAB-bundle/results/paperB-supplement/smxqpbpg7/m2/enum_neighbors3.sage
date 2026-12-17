from sage.all import *
import json, time, os, random
exec(open('/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/repo/.ultramath/smxqoiwhk/m2/structure_lib.sage').read())

def W_order(types):
    w=1
    for typ,rank in types:
        if typ.startswith('A'): w*=factorial(rank+1)
        elif typ.startswith('D'): w*=2**(rank-1)*factorial(rank)
        elif typ=='E6': w*=51840
        elif typ=='E7': w*=2903040
        elif typ=='E8': w*=696729600
        else: raise RuntimeError(typ)
    return w

def root_info(G):
    roots,simple,C,B=root_simple_data(G)
    comps=components_of_C(C)
    types=[]
    for comp in comps:
        Csub=C.matrix_from_rows_and_columns(comp,comp)
        types.append(ade_type_from_cartan(Csub))
    return (len(roots), len(simple), tuple(sorted(t[0] for t in types))), roots, simple, C, B, types

def structural_aut(G, roots=None, simple=None, C=None, B=None, types=None):
    if roots is None:
        inv, roots, simple, C, B, types = root_info(G)
    else:
        inv=None
    r=len(simple); n=G.nrows()
    if r<n:
        return None  # caller handles
    info=analyze_class(G)
    assert info['rankR']==n
    W=W_order(info['types'])
    aut=W*info['stab_order']
    return aut, info

p=3
max_neighbors=int(os.environ.get('MAXN','100'))
outfile=os.environ.get('OUT','rank17_genus.json')
time_limit=float(os.environ.get('TL','1500'))
seed=int(os.environ.get('SEED','12345'))
set_random_seed(seed)
t0=time.time()
classes=[]
basefiles=os.environ.get('BASEFILES','').split(',')
for bf in basefiles:
    if not bf or not os.path.exists(bf): continue
    raw=json.load(open(bf))
    for d in raw:
        G=matrix(ZZ,d['G'])
        inv, roots, simple, C, B, types = root_info(G)
        aut=int(d['aut'])
        # verify structural aut if full rank
        if len(simple)==G.nrows():
            sa=structural_aut(G, roots, simple, C, B, types)
            if sa is not None:
                assert sa[0]==aut, (bf, aut, sa[0])
        classes.append({'G':[[int(x) for x in row] for row in G.rows()],'aut':str(aut),'inv':list(inv),'source':bf})
    print('loaded',len(classes),'from',bf,flush=True)

def Q_from_d(d): return QuadraticForm(ZZ,matrix(ZZ,d['G']))
def sum_inv():
    return sum(QQ(1)/QQ(c['aut']) for c in classes)
def save():
    with open(outfile,'w') as f: json.dump(classes,f)
# dedup by isometry among loaded? assume files distinct; check
print('initial sum/mass', float(sum_inv()/QQ(642332179)/QQ(74044581737398272000)**(-1)) if False else '', flush=True)
mass=QQ(642332179)/QQ(74044581737398272000)
print('initial sum',sum_inv(),'mass',mass,'frac',float(sum_inv()/mass),flush=True)

idx=0
while idx < len(classes):
    c=classes[idx]; idx+=1
    Q=Q_from_d(c)
    print(f'process class {idx-1}/{len(classes)} inv={c["inv"]} aut={c["aut"]} elapsed={time.time()-t0:.1f}',flush=True)
    nbrs_done=0
    for k in range(max_neighbors):
        if time.time()-t0>time_limit:
            print('TIME LIMIT',flush=True); break
        v=Q.find_primitive_p_divisible_vector__random(p)
        Qn=Q.find_p_neighbor_from_vec(p,v).lll()
        G=Qn.matrix()
        inv, roots, simple, C, B, types = root_info(G)
        # order candidate comparisons: current class index-1 first, then same inv
        cands=[]
        cur=idx-1
        if tuple(classes[cur]['inv'])==inv: cands.append(cur)
        for j,d in enumerate(classes):
            if j==cur: continue
            if tuple(d['inv'])==inv: cands.append(j)
        found=None
        for j in cands:
            if Qn.is_globally_equivalent_to(Q_from_d(classes[j])):
                found=j; break
        if found is None:
            print('  candidate NEW inv',inv,'computing aut...',flush=True)
            t=time.time()
            if len(simple)==G.nrows():
                sa=structural_aut(G, roots, simple, C, B, types)
                aut=sa[0]; how='struct'
            else:
                aut=Qn.number_of_automorphisms(); how='sage'
            dt=time.time()-t
            classes.append({'G':[[int(x) for x in row] for row in G.rows()],'aut':str(aut),'inv':list(inv),'source':'new','how':how})
            s=sum_inv()
            print(f'  NEW class {len(classes)-1}: inv={inv} aut={aut} ({how},{dt:.2f}s) sum/mass={float(s/mass):.8f} elapsed={time.time()-t0:.1f}',flush=True)
            save()
            if s==mass:
                print('MASS REACHED',flush=True); break
        nbrs_done+=1
    print(f'  finished class {idx-1}: {nbrs_done} neighbors, elapsed {time.time()-t0:.1f}',flush=True)
    if sum_inv()==mass or time.time()-t0>time_limit:
        break
s=sum_inv()
print('DONE classes',len(classes),'sum',s,'mass',mass,'eq',s==mass,'elapsed',time.time()-t0,flush=True)
save()
