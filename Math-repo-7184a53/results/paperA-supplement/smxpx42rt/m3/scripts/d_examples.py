import sys
sys.path.insert(0,'scripts')
from collections import Counter, defaultdict
from metric import MG, canonicalize, direct_sum
from enum_small import all_classes
from smin_data import data_of, combine, smin_data

def G(name, blocks): return MG.from_blocks(blocks)
blocks={
 '0':[], 'C1(1)':[('C',1,1)], 'C1(3)':[('C',1,3)],
 'C2(1)':[('C',2,1)], 'C2(3)':[('C',2,3)], 'C2(5)':[('C',2,5)], 'C2(7)':[('C',2,7)],
 'C3(1)':[('C',3,1)], 'C3(3)':[('C',3,3)], 'C3(5)':[('C',3,5)], 'C3(7)':[('C',3,7)],
 'E1':[('E',1)], 'E2':[('E',2)], 'F1':[('F',1)], 'F2':[('F',2)],
 'O3,1,1':[('U',3,1,1)],'O3,1,2':[('U',3,1,2)],'O5,1,1':[('U',5,1,1)],'O5,1,2':[('U',5,1,2)],
}
data={k:(data_of(MG.from_blocks(v)), MG.from_blocks(v)) for k,v in blocks.items()}
for k,(d,g) in data.items():
    print(f"{k:9s} c={d['c']} ell={d['ell']} U2={d['U2']} hasC1={d['hasC1']} oddprod={d['oddprod']} smin={smin_data(d)}")
print("\nd with E1:")
for k,(d,g) in data.items():
    dab=combine(data['E1'][0],d)
    val=(smin_data(dab)-smin_data(data['E1'][0])-smin_data(d))//8
    if val: print(k,val,'sAB',smin_data(dab))
print("\nd with F1:")
for k,(d,g) in data.items():
    dab=combine(data['F1'][0],d)
    val=(smin_data(dab)-smin_data(data['F1'][0])-smin_data(d))//8
    if val: print(k,val,'sAB',smin_data(dab))
print("\nd with x=O3,1,1 and y=O3,1,2:")
for nm in ['O3,1,1','O3,1,2']:
    print('---',nm)
    for k,(d,g) in data.items():
        dab=combine(data[nm][0],d)
        val=(smin_data(dab)-smin_data(data[nm][0])-smin_data(d))//8
        if val: print(k,val)
print("\nsame c pair different d examples:")
# all classes
classes=[]
for N in range(1,33):
  for g in all_classes(N):
    g=canonicalize(g); classes.append((N,g,data_of(g)))
byc=defaultdict(list)
for i in range(len(classes)):
  for j in range(i,len(classes)):
    di,dj=classes[i][2],classes[j][2]
    sab=smin_data(combine(di,dj))
    val=(sab-smin_data(di)-smin_data(dj))//8
    byc[(di['c'],dj['c'])].append(val)
for k,v in sorted(byc.items()):
    print(k, Counter(v))
