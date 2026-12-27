from sage.all import *
import json, time, sys, os, random

def bd(*Ms):
    n=sum(M.nrows() for M in Ms)
    B=matrix(ZZ,n,n,0); s=0
    for M in Ms:
        r=M.nrows(); B[s:s+r,s:s+r]=M; s+=r
    return B

A1=matrix(ZZ,[[2]])
E7=RootSystem(['E',7]).cartan_matrix()
E8=RootSystem(['E',8]).cartan_matrix()
G17=bd(A1,A1,E7,E8)
Q0=QuadraticForm(ZZ,G17)
mass=Q0.conway_mass()

p=3
max_neighbors=int(os.environ.get('MAXN','100'))
outfile=os.environ.get('OUT','rank17_neighbors.json')
time_limit=float(os.environ.get('TL','1200'))

def rootcount(Q):
    return len(Q.short_vector_list_up_to_length(2)[1])

t0=time.time()
classes=[]  # dict G, Q, aut, roots
def add_class(G, aut=None, roots=None):
    Q=QuadraticForm(ZZ,G)
    if aut is None: aut=Q.number_of_automorphisms()
    if roots is None: roots=rootcount(Q)
    d={'G':[[int(x) for x in row] for row in G.rows()],'aut':str(aut),'roots':int(roots)}
    classes.append(d)
    return d

def Q_from_d(d): return QuadraticForm(ZZ,matrix(ZZ,d['G']))

# seed
d=add_class(G17)
print('seed roots',d['roots'],'aut',d['aut'],'mass',mass,flush=True)

def sum_inv():
    return sum(QQ(1)/QQ(c['aut']) for c in classes)

idx=0
while idx < len(classes):
    c=classes[idx]; idx+=1
    Q=Q_from_d(c)
    print(f'processing class {idx-1}/{len(classes)} roots={c["roots"]} aut={c["aut"]} elapsed={time.time()-t0:.1f}',flush=True)
    for k in range(max_neighbors):
        if time.time()-t0 > time_limit:
            print('TIME LIMIT',flush=True); break
        v=Q.find_primitive_p_divisible_vector__random(p)
        Qn=Q.find_p_neighbor_from_vec(p,v).lll()
        G=Qn.matrix()
        rc=rootcount(Qn)
        # quick: compare with classes having same root count
        found=None
        for j,d in enumerate(classes):
            if d['roots']!=rc: continue
            Qd=Q_from_d(d)
            if Qn.is_globally_equivalent_to(Qd):
                found=j; break
        if found is None:
            aut=Qn.number_of_automorphisms()
            dnew=add_class(G,aut=aut,roots=rc)
            s=sum_inv()
            print(f'  NEW class {len(classes)-1}: roots={rc} aut={aut} sum={s} mass={mass} eq={s==mass} elapsed={time.time()-t0:.1f}',flush=True)
            with open(outfile,'w') as f:
                json.dump(classes,f)
            if s==mass:
                print('MASS REACHED',flush=True); break
    if sum_inv()==mass or time.time()-t0>time_limit:
        break
s=sum_inv()
print('DONE classes',len(classes),'sum',s,'mass',mass,'eq',s==mass,'elapsed',time.time()-t0,flush=True)
with open(outfile,'w') as f:
    json.dump(classes,f)
