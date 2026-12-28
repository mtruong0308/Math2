from common import *
print("imported", flush=True)
G=matrix(ZZ,[[2,0],[0,2]])
ds,U,V,gens,coords=discr_group(G)
print("ds",ds,"gens",gens,"coords",coords, flush=True)
for i,x in enumerate(gens):
    print("gen",i,x, flush=True)
    y=G*x
    print("Gx",y, flush=True)
    q=(x*G*x)/2
    print("q",q, flush=True)
    print("cc", class_coords(G,x), flush=True)
print("done gens", flush=True)
D,U,V,gens,coords,elems=enumerate_disc(G)
print("elems",elems, flush=True)
for c,x in elems:
    print("elem",c,x, flush=True)
    q=(x*G*x)/2
    print(" q",q, flush=True)
    print(" cc", class_coords(G,x), flush=True)
