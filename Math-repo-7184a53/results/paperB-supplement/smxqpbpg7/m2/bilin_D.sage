from sage.all import *
exec(open('lattice_lib.sage').read())
for n in [10,18,6,8]:
    C=cartan_type('D%d'%n); A=discr_elements(C)
    print('D',n)
    for x in A:
        print(' ',tuple(str(t) for t in x),'q',qval(C,x))
    # bilinear table
    for i,x in enumerate(A):
        row=[]
        for j,y in enumerate(A):
            row.append(str(bilin(C,x,y)))
        print('  b row',i,row)
