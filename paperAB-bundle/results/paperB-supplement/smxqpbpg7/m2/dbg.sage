from sage.all import *
exec(open('lattice_lib.sage').read())
def spinor_short(n):
    v=[QQ(0)]*n
    for i in range(1,n-2,2): v[i-1]=QQ(1)/2
    v[n-1]=QQ(1)/2
    return v
C=block_diag([cartan_type('D10'),cartan_type('A1'),cartan_type('D6')])
A=discr_elements(C); print('lenA',len(A),'det',C.det())
h=vector(QQ,spinor_short(10)+[QQ(0)]+spinor_short(6))
hh=vec_mod1(h); H=subgroup([hh],C); print('lenH',len(H))
Hperp=orth_complement(A,C,H); print('lenHperp',len(Hperp))
# check bilin values q
print('q(h)',qval(C,tuple(h)))
# compare with expected
print('A first',A[:2])
