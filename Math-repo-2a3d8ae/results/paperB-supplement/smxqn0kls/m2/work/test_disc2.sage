from common import *
G=matrix(ZZ,[[2,0],[0,2]])
D,U,V=G.smith_form()
print("D",D); print("U",U); print("V",V); print("check",U*G*V==D)
ds,U,V,gens,coords=discr_group(G)
print("ds",ds,"coords",coords)
for i,x in enumerate(gens):
    print(i, x, G*x, qval(G,x))
D,U,V,gens,coords,elems=enumerate_disc(G)
for c,x in elems:
    q=qval(G,x)
    print(c, x, q, q-floor(q), class_coords(G,x))
