from sage.all import *
from collections import Counter
exec(open('/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/repo/.ultramath/smxqoiwhk/m2/structure_lib.sage').read())
for n in [6,8,10,12,14,16,18,20]:
    C=RootSystem(['D',n]).cartan_matrix()
    A=discr_elements(C)
    print('==== D',n,'Cartan det',C.det(),'|A|',len(A))
    # print nonzero elements by lift, qval in Q/Z
    for x in A:
        xv=vector(QQ,list(x))
        if all(xv[i]==0 for i in range(n)): continue
        q=qval(C,x)
        # order
        for k in range(1,5):
            if all((k*xv[i]).denominator()==1 for i in range(n)): ordh=k; break
        print(' q=',q,'ord',ordh,'lift=',tuple(str(y) for y in x))
    # Out action on A
    perms=graph_automorphisms(C)
    print(' |Out|',len(perms))
    P=perm_to_matrix(perms[1])
    for x in A:
        if all(QQ(x[i])==0 for i in range(n)): continue
        y=vec_mod1(vector(QQ,list(x))*P)
        print('  map',tuple(str(z) for z in x),'->',tuple(str(z) for z in y),'q',qval(C,x),'->',qval(C,y))
