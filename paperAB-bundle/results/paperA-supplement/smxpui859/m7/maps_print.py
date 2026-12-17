import sys
sys.path.insert(0,'../../../.ultramath/smxplacod/m4')
from metric import MG,canonicalize,find_anti_isometry,isometry_search,apply_aut
def Bk(blocks): return canonicalize(MG.from_blocks(blocks))
B1=Bk([('C',1,1),('C',2,3)])
B2=Bk([('C',1,1),('C',2,7)])
C=Bk([('C',1,1),('C',3,3)])
Cp=Bk([('C',1,3),('C',3,1)])
Ap=Bk([('C',1,1),('C',1,1),('C',2,1),('C',3,1)])
Am=Bk([('C',1,1),('C',1,1),('C',2,5),('C',3,1)])
for name,g in [('B1',B1),('B2',B2),('C',C),('Cp',Cp),('Ap',Ap),('Am',Am)]:
    sig=find_anti_isometry(g)
    print(name,"mods",g.mods,"a",g.a,"c",g.c,"cval",g.gauss_c()[0],"anti?",sig)
# isometry maps
def iso(g1,g2):
    # canonicalize both; return images
    return isometry_search(g1,g2)
print("B1+B2 iso?", iso(B1,B2))
print("C+Cp iso?", iso(C,Cp))
print("C+C iso?", iso(C,C))
# sums
for bn,B in [('B1',B1),('B2',B2)]:
    for cn,CC in [('C',C),('Cp',Cp)]:
        X=canonicalize(B.orthogonal(CC))
        target = Ap if bn=='B1' else Am
        print(bn,"+",cn,"mods",X.mods,"iso target?", iso(X,target))
# cancellation isometries B+C -> B+Cp (unsorted mods)
BC=canonicalize(B2.orthogonal(C)); BCp=canonicalize(B2.orthogonal(Cp))
print("B2+C vs B2+Cp iso?", iso(BC,BCp))
# find explicit isometry
m=iso(BC,BCp); print("iso map B2+C -> B2+Cp:",m)
