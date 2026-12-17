from sage.all import *
import json, time, os, random
exec(open('/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/repo/.ultramath/smxqoiwhk/m2/structure_lib.sage').read())

def bd(*Ms):
    n=sum(M.nrows() for M in Ms)
    B=matrix(ZZ,n,n,0); s=0
    for M in Ms:
        r=M.nrows(); B[s:s+r,s:s+r]=M; s+=r
    return B

def root_invariant(G):
    roots,simple,C,B=root_simple_data(G)
    comps=components_of_C(C)
    types=[]
    for comp in comps:
        Csub=C.matrix_from_rows_and_columns(comp,comp)
        types.append(ade_type_from_cartan(Csub)[0])
    return (len(roots), len(simple), tuple(sorted(types)))

A1=matrix(ZZ,[[2]])
E7=RootSystem(['E',7]).cartan_matrix()
E8=RootSystem(['E',8]).cartan_matrix()
G17=bd(A1,A1,E7,E8)
Q0=QuadraticForm(ZZ,G17)
mass=Q0.conway_mass()
p=3
max_neighbors=int(os.environ.get('MAXN','150'))
outfile=os.environ.get('OUT','rank17_classes.json')
time_limit=float(os.environ.get('TL','1500'))
startfile=os.environ.get('START','')
t0=time.time()
classes=[]
if startfile and os.path.exists(startfile):
    raw=json.load(open(startfile))
    for d in raw:
        G=matrix(ZZ,d['G'])
        inv=root_invariant(G)
        d['inv']=list(inv)
        classes.append(d)
    print('loaded',len(classes),'classes from',startfile,flush=True)
else:
    Q=Q0; G=G17
    inv=root_invariant(G)
    aut=Q.number_of_automorphisms()
    classes.append({'G':[[int(x) for x in row] for row in G.rows()],'aut':str(aut),'inv':list(inv)})
    print('seed inv',inv,'aut',aut,'mass',mass,flush=True)

def Q_from_d(d): return QuadraticForm(ZZ,matrix(ZZ,d['G']))
def sum_inv():
    return sum(QQ(1)/QQ(c['aut']) for c in classes)
def save():
    with open(outfile,'w') as f: json.dump(classes,f)

idx=0
while idx < len(classes):
    c=classes[idx]; idx+=1
    Q=Q_from_d(c)
    print(f'process class {idx-1}/{len(classes)} inv={c["inv"]} aut={c["aut"]} elapsed={time.time()-t0:.1f}',flush=True)
    for k in range(max_neighbors):
        if time.time()-t0>time_limit:
            print('TIME LIMIT',flush=True); break
        v=Q.find_primitive_p_divisible_vector__random(p)
        Qn=Q.find_p_neighbor_from_vec(p,v).lll()
        G=Qn.matrix()
        inv=root_invariant(G)
        found=None
        for j,d in enumerate(classes):
            if tuple(d['inv'])!=inv: continue
            if Qn.is_globally_equivalent_to(Q_from_d(d)):
                found=j; break
        if found is None:
            print('  candidate new inv',inv,'computing aut...',flush=True)
            t=time.time(); aut=Qn.number_of_automorphisms(); dt=time.time()-t
            classes.append({'G':[[int(x) for x in row] for row in G.rows()],'aut':str(aut),'inv':list(inv)})
            s=sum_inv()
            print(f'  NEW class {len(classes)-1}: inv={inv} aut={aut} (auttime {dt:.2f}) sum/mass={float(s/mass):.8f} elapsed={time.time()-t0:.1f}',flush=True)
            save()
            if s==mass:
                print('MASS REACHED',flush=True); break
    if sum_inv()==mass or time.time()-t0>time_limit:
        break
s=sum_inv()
print('DONE classes',len(classes),'sum',s,'mass',mass,'eq',s==mass,'elapsed',time.time()-t0,flush=True)
save()
