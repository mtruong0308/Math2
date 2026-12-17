from sage.all import *
def cartan_D(n):
    M=matrix(ZZ,n,n,0)
    for i in range(n): M[i,i]=2
    for i in range(n-3): M[i,i+1]=M[i+1,i]=-1
    M[n-3,n-2]=M[n-2,n-3]=-1
    M[n-3,n-1]=M[n-1,n-3]=-1
    return M
Q1=QuadraticForm(ZZ,cartan_D(18))
Q2=QuadraticForm(ZZ,cartan_D(18))
print([m for m in dir(Q1) if 'genus' in m or 'positive' in m or 'local' in m])
print('is_genus', Q1.is_genus(Q2) if hasattr(Q1,'is_genus') else None)
