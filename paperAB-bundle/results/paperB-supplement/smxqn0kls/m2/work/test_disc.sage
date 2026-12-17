from common import *
G=matrix(ZZ,[[2,0],[0,2]])
D,U,V=G.smith_form()
print(D,U,V)
print(U*G*V==D)
ds,U,V,gens,coords=discr_group(G)
print(ds,gens,coords)
for i,x in enumerate(gens):
    print(i, x, G*x, qval(G,x))
D,U,V,gens,coords,elems=enumerate_disc(G)
for c,x in elems:
    print(c, x, qval(G,x)%1, class_coords(G,x))
