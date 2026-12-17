import sys, itertools, time
sys.path.insert(0,'scripts')
from collections import Counter, defaultdict
from fractions import Fraction
from metric import MG, canonicalize, primary_part, isometry_search
from enum_small import all_classes
from smin_data import data_of, combine, smin_data

# Build all classes <=32
classes=[]
for N in range(1,33):
    for g in all_classes(N):
        g=canonicalize(g)
        d=data_of(g)
        s=smin_data(d)
        classes.append((N,g,d,s))
print("classes",len(classes))
print("smin dist", Counter(s for _,_,_,s in classes))
print("by N")
for N in range(1,33):
    cs=[x for x in classes if x[0]==N]
    print(N, len(cs), Counter(x[3] for x in cs))
print("blocks:")
blocks={
 'C1(1)':MG.from_blocks([('C',1,1)]),'C1(3)':MG.from_blocks([('C',1,3)]),
 'C2(1)':MG.from_blocks([('C',2,1)]),'C2(3)':MG.from_blocks([('C',2,3)]),
 'C2(5)':MG.from_blocks([('C',2,5)]),'C2(7)':MG.from_blocks([('C',2,7)]),
 'C3(1)':MG.from_blocks([('C',3,1)]),'C3(3)':MG.from_blocks([('C',3,3)]),
 'C3(5)':MG.from_blocks([('C',3,5)]),'C3(7)':MG.from_blocks([('C',3,7)]),
 'C4(1)':MG.from_blocks([('C',4,1)]),'C4(3)':MG.from_blocks([('C',4,3)]),
 'C4(5)':MG.from_blocks([('C',4,5)]),'C4(7)':MG.from_blocks([('C',4,7)]),
 'E1':MG.from_blocks([('E',1)]),'E2':MG.from_blocks([('E',2)]),'E3':MG.from_blocks([('E',3)]),
 'F1':MG.from_blocks([('F',1)]),'F2':MG.from_blocks([('F',2)]),'F3':MG.from_blocks([('F',3)]),
 'O3,1,1':MG.from_blocks([('U',3,1,1)]),'O3,1,2':MG.from_blocks([('U',3,1,2)]),
 'O3,2,1':MG.from_blocks([('U',3,2,1)]),'O3,2,2':MG.from_blocks([('U',3,2,2)]),
 'O5,1,1':MG.from_blocks([('U',5,1,1)]),'O5,1,2':MG.from_blocks([('U',5,1,2)]),
 'O5,2,1':MG.from_blocks([('U',5,2,1)]),'O5,2,2':MG.from_blocks([('U',5,2,2)]),
 'O7,1,1':MG.from_blocks([('U',7,1,1)]),'O7,1,3':MG.from_blocks([('U',7,1,3)]),
}
for k,g in blocks.items():
    d=data_of(g); s=smin_data(d)
    print(f"{k:10s} c={d['c']} ell={d['ell']} U2={d['U2']} hasC1={d['hasC1']} oddprod={d['oddprod']} smin={s}")
