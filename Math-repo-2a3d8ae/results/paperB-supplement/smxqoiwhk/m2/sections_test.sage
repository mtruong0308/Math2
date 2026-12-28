exec(open('structure_lib.sage').read())
import json
data=json.load(open('rank15_classes.json'))
def act_on_D(G, M):
    L=IntegralLattice(G)
    D=L.discriminant_group()
    el=list(D)
    lifts=[vector(QQ,list(x.lift())) for x in el]
    def frac_key(v): return tuple((v[i]-v[i].floor()) for i in range(len(v)))
    keys={frac_key(v):i for i,v in enumerate(lifts)}
    perm=[]
    for v in lifts:
        w=M.transpose()*v
        k=frac_key(w)
        if k not in keys: return None
        perm.append(keys[k])
    return perm
for d in data:
    idx=d['idx']; G=matrix(ZZ,d['G'])
    if idx==0: continue
    info=analyze_class(G)
    if 'stab' not in info: continue
    # choose nonidentity stab permutation if exists
    nonid=[p for p in info['stab'] if p!=tuple(range(len(p)))]
    print('class',idx,'stab size',info['stab_order'],'nonid count',len(nonid))
    if nonid:
        p=nonid[0]
        P=perm_to_matrix(p)
        B=info['B']  # 15x15
        M=B.inverse()*P*B
        print(' M integral?', all(x in ZZ for x in M.list()))
        Mz=matrix(ZZ,M)
        print(' M^T G M=G?', Mz*G*Mz.transpose()==G, 'M^2=I?', Mz*Mz==identity_matrix(ZZ,15))
        perm=act_on_D(G,Mz)
        print(' action perm',perm,'nontriv',perm!=list(range(8)))
        # also det
        print(' det',Mz.det())
