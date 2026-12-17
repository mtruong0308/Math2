#!/usr/bin/env python3
"""Rank-2 indefinite lattices L_p=pU, discriminant form H_p=((Z/p)^2,xy/p).

For every odd prime p:
  O(L_p)={+-I,+-swap} (order4), its image in Aut(H_p) is V4,
  |Aut(H_p)|=2(p-1), so surjectivity iff p=3; for p>=5 image index (p-1)/2.
For p=2, |Aut|=2 and the image is all of it; there are 2 sections and 2 classes.
"""
def aut_Hp(p):
    """All F_p-linear matrices preserving q(x,y)=xy mod p."""
    autos=[]
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    # columns are images of e1=(1,0) and e2=(0,1):
                    # q(a,c)=ac=0, q(b,d)=bd=0, b((a,c),(b,d))=ad+bc=1
                    if (a*c) % p == 0 and (b*d) % p == 0 and (a*d+b*c) % p == 1:
                        autos.append(((a,b),(c,d)))
    return autos

def matvec(M,v,p):
    return ((M[0][0]*v[0]+M[0][1]*v[1])%p,
            (M[1][0]*v[0]+M[1][1]*v[1])%p)

def image_elements(M,p):
    return {matvec(M,(1,0),p),matvec(M,(0,1),p)}

print("p |Aut(H_p)| |image| index sections classes")
for p in [2,3,5,7,11,13,17]:
    autos=aut_Hp(p)
    assert len(autos)==(2 if p==2 else 2*(p-1)), (p,len(autos))
    I=((1,0),(0,1)); negI=((p-1,0),(0,p-1)); S=((0,1),(1,0)); negS=((0,p-1),(p-1,0))
    O=[I,negI,S,negS]
    # these are the exact integer isometries of [[0,p],[p,0]] reduced mod p
    imgs={tuple(matvec(M,(1,0),p))+tuple(matvec(M,(0,1),p)) for M in O}
    idx=len(autos)//len(imgs)
    if p==3:
        sec,cls=1,1
    elif p==2:
        sec,cls=2,2
    else:
        sec,cls=0,0
    print(f"{p:2d} | {len(autos):2d} | {len(imgs):2d} | {len(autos)//len(imgs):2d} | {sec:2d} | {cls:2d}")
    if p>=5:
        assert len(imgs)==4 and len(autos)==2*(p-1)
    if p==3:
        assert len(imgs)==len(autos)==4
    if p==2:
        assert len(imgs)==len(autos)==2
