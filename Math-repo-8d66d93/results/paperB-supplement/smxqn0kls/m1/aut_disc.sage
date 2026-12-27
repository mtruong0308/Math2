from sage.all import *
def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M
def kernel_basis(G):
    F=GF(2); K=G.change_ring(F).right_kernel()
    return [vector(ZZ,v) for v in K.basis()]
def qval(G,v):
    num=(v*G*v)
    x=QQ(num)/8
    return x - floor(x)
G=cartan_D(6)
B=kernel_basis(G)
print('basis',B)
# enumerate elements
elems=[]
for a in range(2):
    for b in range(2):
        elems.append((a,b,(a*B[0]+b*B[1])))
for e in elems: print(e[0],e[1],tuple(e[2]),qval(G,e[2]))
# GL2(F2) matrices
mats=[]
for a in range(2):
 for b in range(2):
  for c in range(2):
   for d in range(2):
    M=matrix(GF(2),[[a,b],[c,d]])
    if M.det()!=0: mats.append(M)
print('GL2 size',len(mats))
# aut of q: map basis coords x -> M x; q(v)=q(Mv)
count=0
for M in mats:
    ok=True
    for a in range(2):
     for b in range(2):
        v=a*B[0]+b*B[1]
        w=(M*vector(GF(2),[a,b]))
        wv=ZZ(w[0])*B[0]+ZZ(w[1])*B[1]
        if qval(G,v)!=qval(G,wv): ok=False
    if ok: count+=1
print('aut count',count)
