import sys, json, itertools
sys.path.insert(0,'scripts')
from collections import Counter, defaultdict
from fractions import Fraction
from metric import MG, canonicalize
from enum_small import all_classes
from smin_data import data_of, combine, smin_data

# rebuild classes and s via exact formula data
classes=[]
for N in range(1,33):
    for g in all_classes(N):
        g=canonicalize(g); d=data_of(g); s=smin_data(d)
        c=d['c']; q=(s-c)//8
        assert s%8==c and q in (0,1)
        classes.append({'N':N,'g':g,'d':d,'s':s,'c':c,'q':q})

# index by (N,mods,a,c_ab)
for i,cl in enumerate(classes):
    cl['idx']=i
print("classes",len(classes),"q dist",Counter(cl['q'] for cl in classes))

# pair rows and stats
pair_counts=Counter(); by_qq=Counter(); by_c=defaultdict(Counter)
rows=[]
for i in range(len(classes)):
    A=classes[i]; dA=A['d']
    for j in range(i,len(classes)):
        B=classes[j]; dB=B['d']
        dAB=combine(dA,dB); sAB=smin_data(dAB); cAB=(A['c']+B['c'])%8
        assert sAB%8==cAB
        eps=(A['c']+B['c'])//8
        qAB=(sAB-cAB)//8
        val=(sAB-A['s']-B['s'])//8
        assert val == qAB-A['q']-B['q']-eps
        pair_counts[val]+=1
        by_qq[(A['q'],B['q'],qAB,eps)]+=1
        by_c[(A['c'],B['c'])][val]+=1
        if val!=0:
            rows.append((i,j,A['N'],B['N'],A['g'].mods,A['g'].a,A['c'],B['g'].mods,B['g'].a,B['c'],A['s'],B['s'],sAB,val))
print("d distribution:",dict(sorted(pair_counts.items())))
print("by (qA,qB,qAB,eps):")
for k,v in sorted(by_qq.items()): print(" ",k,v)
# q/eps criteria for d=-1,-2
print("d nonzero examples d=-2:")
for r in rows:
    if r[-1]==-2: print(r); break
print("d=-1 examples:")
c=0
for r in rows:
    if r[-1]==-1:
        print(r); c+=1
        if c>=5: break
# write CSV all nonzero pairs (indices and classes)
with open('work/pairs_d_nonzero.csv','w') as f:
    f.write("i,j,N_A,N_B,mods_A,a_A,c_A,mods_B,a_B,c_B,s_A,s_B,s_AB,d\n")
    for r in rows:
        f.write(','.join(str(x).replace(',',';') for x in r)+'\n')
print("nonzero pair rows written:",len(rows))

# same c pair different d
print("\n(cA,cB) -> d distribution:")
for k,v in sorted(by_c.items()):
    if len(v)>1:
        print(k,dict(sorted(v.items())))
# same group types and c values but different d: search
by_type=defaultdict(set); ex_type={}
for i in range(len(classes)):
    A=classes[i]
    for j in range(i,len(classes)):
        B=classes[j]
        dAB=combine(A['d'],B['d']); sAB=smin_data(dAB)
        val=(sAB-A['s']-B['s'])//8
        key=(A['g'].mods,B['g'].mods,A['c'],B['c'])
        by_type[key].add(val)
        ex_type.setdefault((key,val),(A['g'].mods,A['g'].a,B['g'].mods,B['g'].a,A['c'],B['c'],A['s'],B['s'],sAB))
print("\nsame (modsA,modsB,cA,cB) with multiple d:")
n=0
for k,v in by_type.items():
    if len(v)>1:
        n+=1
        if n<=8:
            print(k,v)
            for val in sorted(v): print("   d=",val,ex_type[(k,val)])
print("count such keys:",n)

# Witt non-invariance: E1 metabolic
def mk(blocks): return canonicalize(MG.from_blocks(blocks))
E1=mk([('E',1)])
def s_of(g): return smin_data(data_of(g))
def d_direct(g,h):
    return (s_of(canonicalize(g.orthogonal(h)))-s_of(g)-s_of(h))//8
print("\nE1 metabolic test: s(E1)=",s_of(E1),"c=",data_of(E1)['c'])
for name,bl in [('C1(3)',[('C',1,3)]),('C3(3)',[('C',3,3)]),('C3(5)',[('C',3,5)]),('F1',[('F',1)]),('F2',[('F',2)]),('O3,1,2',[('U',3,1,2)]),('O5,1,1',[('U',5,1,1)]),('O5,1,2',[('U',5,1,2)]),('E1',[('E',1)])]:
    h=mk(bl)
    print(name,"d(E1,-)=",d_direct(E1,h),"s(th)=",s_of(canonicalize(E1.orthogonal(h))))
# key examples x,y relation
x=mk([('U',3,1,1)]); y=mk([('U',3,1,2)])
print("\nx,y: s",s_of(x),s_of(y),"c",data_of(x)['c'],data_of(y)['c'])
print("d(x,x)",d_direct(x,x),"d(y,y)",d_direct(y,y),"d(x,y)",d_direct(x,y),"d(x+y,x+y)",d_direct(canonicalize(x.orthogonal(y)),canonicalize(x.orthogonal(y))))
# verify x+x isometric y+y explicitly
xx=canonicalize(x.orthogonal(x)); yy=canonicalize(y.orthogonal(y))
from metric import isometry_search
print("x+x vs y+y isometry search:",isometry_search(xx,yy) is not None, "s",s_of(xx),s_of(yy))
# also relation C1(3)^2 etc
