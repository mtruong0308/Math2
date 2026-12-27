from sage.all import *
exec(open('lattice_lib.sage').read())
def spinor_short(n):
    v=[QQ(0)]*n
    for i in range(1,n-2,2): v[i-1]=QQ(1)/2
    v[n-1]=QQ(1)/2
    return v
C=block_diag([cartan_type('D10'),cartan_type('A1'),cartan_type('D6')])
A=discr_elements(C)
h=vector(QQ,spinor_short(10)+[QQ(0)]+spinor_short(6)); hh=vec_mod1(h)
for x in A[:10]:
    val=QQ(vector(QQ,list(x))*C*vector(QQ,list(hh)))
    print(x, 'val',val,'mod',val%1, 'inZZ', val%1 in ZZ)
print('h square',QQ(h*C*h.T))
print('q raw', QQ(h*C*h.T)/2, 'mod1', (QQ(h*C*h.T)/2)%1)
