from sage.all import *
import json, time, os
exec(open('lattice_lib.sage').read())

mass=QQ(642332179)/QQ(74044581737398272000)
max_neighbors=int(os.environ.get('MAXN','40'))
time_limit=float(os.environ.get('TL','500'))
outfile=os.environ.get('OUT','rank17_complete.json')
startfile=os.environ.get('START','rank17_seed15.json')
set_random_seed(int(os.environ.get('SEED','2024')))
t0=time.time()
classes=[]
raw=json.load(open(startfile))
for d in raw:
    G=matrix(ZZ,d['G'])
    inv=root_invariant(G)
    classes.append({'G':[[int(x) for x in row] for row in G.rows()],'aut':str(d['aut']),'inv':list(inv),'how':'seed'})
print('loaded',len(classes),'seed classes; sum/mass',float(sum(QQ(1)/QQ(c['aut']) for c in classes)/mass),flush=True)

def Q_from_d(d): return QuadraticForm(ZZ,matrix(ZZ,d['G']))
def sum_inv(): return sum(QQ(1)/QQ(c['aut']) for c in classes)
def save():
    with open(outfile,'w') as f: json.dump(classes,f)

idx=0
while idx < len(classes):
    c=classes[idx]; idx+=1
    Q=Q_from_d(c)
    print(f'process {idx-1}/{len(classes)} inv={c["inv"]} aut={c["aut"]} elapsed={time.time()-t0:.1f}',flush=True)
    for k in range(max_neighbors):
        if time.time()-t0>time_limit:
            print('TIME LIMIT',flush=True); break
        v=Q.find_primitive_p_divisible_vector__random(3)
        Qn=Q.find_p_neighbor_from_vec(3,v).lll()
        G=Qn.matrix()
        inv=root_invariant(G)
        cur=idx-1
        cands=[]
        if tuple(classes[cur]['inv'])==inv: cands.append(cur)
        for j,d in enumerate(classes):
            if j!=cur and tuple(d['inv'])==inv: cands.append(j)
        found=None
        for j in cands:
            if Qn.is_globally_equivalent_to(Q_from_d(classes[j])):
                found=j; break
        if found is None:
            if time.time()-t0>time_limit:
                print('TIME LIMIT before aut',flush=True); break
            print('  NEW candidate inv',inv,'computing aut...',flush=True)
            t=time.time()
            if inv[1]==17:
                info=analyze_full_rank(G)
                aut=info['aut']; how='struct'
            else:
                aut=Qn.number_of_automorphisms(); how='sage'
            dt=time.time()-t
            classes.append({'G':[[int(x) for x in row] for row in G.rows()],'aut':str(aut),'inv':list(inv),'how':how})
            s=sum_inv()
            print(f'  NEW class {len(classes)-1}: inv={inv} aut={aut} ({how},{dt:.2f}s) sum/mass={float(s/mass):.8f} elapsed={time.time()-t0:.1f}',flush=True)
            save()
            if s==mass:
                print('MASS REACHED',flush=True); break
    if sum_inv()==mass or time.time()-t0>time_limit:
        break
s=sum_inv()
print('DONE classes',len(classes),'sum/mass',float(s/mass),'eq',s==mass,'elapsed',time.time()-t0,flush=True)
save()
