from sage.all import *
import json
classes=json.load(open('work/classes.json'))
def cartan_A(n):
    M=matrix(ZZ,n,n,0)
    for i in range(n): M[i,i]=2
    for i in range(n-1): M[i,i+1]=M[i+1,i]=-1
    return M
def cartan_E(n):
    if n==6:
        G=[[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],[0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]]
    return matrix(ZZ,G)
Ghyp=matrix(ZZ,classes[2]['G'])
Gstd=block_diagonal_matrix([cartan_E(6),cartan_A(2)])
Q1=QuadraticForm(ZZ,Ghyp); Q2=QuadraticForm(ZZ,Gstd)
print([m for m in dir(Q1) if 'equiv' in m.lower() or 'isom' in m.lower()])
try:
    print('equiv?', Q1.is_globally_equivalent_to(Q2))
    T=Q1.is_globally_equivalent_to(Q2, return_matrix=True)
    print('T', T)
except Exception as e: print('err', type(e), e)
# A8 compare standard
GA8=matrix(ZZ,classes[0]['G'])
print('A8 roots', Q1.short_vector_list_up_to_length(2)[1].__len__())
Qa=QuadraticForm(ZZ,GA8); Qa8=QuadraticForm(ZZ,cartan_A(8))
try:
    print('A8 equiv?', Qa.is_globally_equivalent_to(Qa8))
except Exception as e: print('A8 err',e)
