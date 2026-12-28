from sage.all import *
import re
from collections import Counter
exec(open('structure_lib_ref.sage').read())

def parse_fullroot(fn):
    txt=open(fn).read().split('\n')
    orbits={}
    i=0
    while i < len(txt):
        line=txt[i]
        m=re.match(r'### ORBIT (\d+): R=(\[.*\]) detR=(\d+) m=(\d+) #roots=(\d+)', line)
        if m:
            idx=int(m.group(1)); Rtypes=m.group(2); detR=int(m.group(3)); mm=int(m.group(4)); nroots=int(m.group(5))
            j=i+1
            while j < len(txt) and not txt[j].startswith('# Gram matrix'):
                j+=1
            assert j < len(txt), idx
            G=[]
            j+=1
            while j < len(txt) and len(G)<17:
                s=txt[j].strip()
                if s and not s.startswith('#'):
                    vals=[int(x) for x in s.split()]
                    assert len(vals)==17, (idx,vals)
                    G.append(vals)
                j+=1
            orbits[idx]={'R':Rtypes,'detR':detR,'m':mm,'nroots':nroots,'G':matrix(ZZ,G)}
            i=j
        else:
            i+=1
    return orbits

def action_on_D(G, N):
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

def W_order(types):
    w=1
    for typ,rk in types:
        if typ[0]=='A': w*=factorial(rk+1)
        elif typ[0]=='D': w*=2**(rk-1)*factorial(rk)
        elif typ=='E6': w*=51840
        elif typ=='E7': w*=2903040
        elif typ=='E8': w*=696729600
        else: raise RuntimeError(typ)
    return w

def perm_square(p):
    return tuple(p[p[i]] for i in range(len(p)))

orbits=parse_fullroot('gram_matrices_fullroot.txt')
print("=== Rank 17 Delta_3^1 full-root 14 orbits: independent verification ===")
print("parsed orbits:", sorted(orbits.keys()))
assert sorted(orbits.keys())==list(range(14))
status={}; summary=[]
for idx in sorted(orbits):
    o=orbits[idx]; G=o['G']
    assert G.is_symmetric() and G.is_positive_definite() and G.det()==8, idx
    assert all(G[i,i]%2==0 for i in range(17))
    L=IntegralLattice(G); D=L.discriminant_group()
    assert D.cardinality()==8 and D.invariants()==(2,2,2)
    qc=Counter(x.q() for x in D)
    assert qc==Counter({QQ(0):3, QQ(1)/2:3, QQ(1):1, QQ(3)/2:1}), (idx,qc)
    info=analyze_class(G)
    assert info['rankR']==17, idx
    types=info['types']; W=W_order(types)
    # root count check
    roots_len=info['nroots']
    assert roots_len==o['nroots'], (idx,roots_len,o['nroots'])
    surf=bool(info['action_nonTrivial'])
    if surf:
        # find an involution in stab acting nontrivially on A_L
        found=None
        for p,ap in zip(info['stab'], info['action_perms']):
            if perm_square(p)==tuple(range(17)) and ap!=list(range(8)):
                found=(p,ap); break
        assert found is not None, (idx,'no involutive nontrivial stabilizer action')
        p,ap=found
        P=perm_to_matrix(p); B=info['B']
        Mrow=B.inverse()*P*B
        assert all(x in ZZ for x in Mrow.list()), (idx,'nonintegral')
        M=matrix(ZZ,Mrow).transpose()
        assert M.transpose()*G*M==G and M*M==identity_matrix(ZZ,17), (idx,'bad involution')
        perm=action_on_D(G,M)
        assert perm is not None and perm!=list(range(8)), (idx,'trivial action')
        status[idx]='SPLIT'
        print("orbit",idx,"R",types,"#roots",roots_len,"|Out(R)|",info['out_order'],"|Stab|",info['stab_order'],
              "explicit involution section OK, action",perm)
    else:
        assert all(ap==list(range(8)) for ap in info['action_perms']), (idx,'stabilizer action not trivial')
        status[idx]='NON-SURJECTIVE'
        print("orbit",idx,"R",types,"#roots",roots_len,"|Out(R)|",info['out_order'],"|Stab|",info['stab_order'],
              "=> Stab acts trivially on A_L => image pi = 1")
    summary.append((idx,types,roots_len,status[idx]))
nons=[i for i in status if status[i]=='NON-SURJECTIVE']
split=[i for i in status if status[i]=='SPLIT']
print("split orbits:",split,"count",len(split))
print("non-surjective orbits:",nons,"count",len(nons))
assert nons==[6,8,10] and len(split)==11
print("CERTIFIED: 14 full-root rank-17 classes with A_L=Delta_3^1; 11 split, 3 non-surjective (orbits 6,8,10).")
