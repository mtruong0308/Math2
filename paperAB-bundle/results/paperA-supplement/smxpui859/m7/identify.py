import sys
sys.path.insert(0,'../../../.ultramath/smxplacod/m4')
from metric import MG, canonicalize, isometry_search, find_anti_isometry
B=canonicalize(MG((4,2),(2,1),{(0,1):1}))
C=canonicalize(MG((8,2),(12,1),{}))
A=canonicalize(B.orthogonal(C))
def Bk(blocks): return canonicalize(MG.from_blocks(blocks))
candsB=[('C1(1)+C2(3)',[('C',1,1),('C',2,3)]),('C1(1)+C2(7)',[('C',1,1),('C',2,7)]),('C1(3)+C2(1)',[('C',1,3),('C',2,1)]),('C1(3)+C2(5)',[('C',1,3),('C',2,5)])]
print("B mods",B.mods)
for name,bl in candsB:
    X=Bk(bl)
    if X.mods==B.mods:
        iso=isometry_search(B,X)
        if iso: print("B isometric to",name,"iso images of basis",iso)
CandsC=[('C1(1)+C3(3)',[('C',1,1),('C',3,3)]),('C1(3)+C3(1)',[('C',1,3),('C',3,1)]),('C1(1)+C3(5)',[('C',1,1),('C',3,5)]),('C1(3)+C3(7)',[('C',1,3),('C',3,7)])]
print("C mods",C.mods)
for name,bl in CandsC:
    X=Bk(bl)
    if X.mods==C.mods:
        iso=isometry_search(C,X)
        if iso: print("C isometric to",name,"iso",iso)
print("A mods",A.mods,"A c",A.gauss_c()[0])
print("C c",C.gauss_c()[0],"C real?",find_anti_isometry(C) is not None)
print("B real?",find_anti_isometry(B) is not None)
print("A real?",find_anti_isometry(A) is not None)
# check C negative isometric to which block
Cn=canonicalize(C.neg())
print("Cn mods",Cn.mods)
for name,bl in CandsC:
    X=Bk(bl)
    if X.mods==Cn.mods:
        iso=isometry_search(Cn,X)
        if iso: print("-C isometric to",name,"iso",iso)
# find explicit anti-isometries
sigB=find_anti_isometry(B); sigA=find_anti_isometry(A)
print("anti B images:",sigB)
print("anti A images:",sigA)
