import random
from hermlib import discriminant_form
from collections import Counter

random.seed(1)
bad=0; tested=0; betas=Counter(); exps_seen=Counter()
for trial in range(40):
    n=random.choice([1,2,3])
    # random Hermitian H=A+iB with small entries
    A=[[0]*n for _ in range(n)]; B=[[0]*n for _ in range(n)]
    for i in range(n):
        A[i][i]=random.choice([1,2,3,4])
        for j in range(i+1,n):
            A[i][j]=A[j][i]=random.choice([0,1,2])
            B[i][j]=random.choice([0,1,-1])
            B[j][i]=-B[i][j]
    try:
        res=discriminant_form(A,B)
    except Exception as e:
        continue
    if res['order']>1024: continue
    tested+=1
    betas[res['beta']]+=1
    mult=Counter(res['exps'])
    if any(v%2 for v in mult.values()):
        bad+=1
        print("ODD MULT", A, B, res['exps'])
    if res['beta'] is None or res['beta']%2:
        print("BAD BETA", A,B,res['beta'],res['tau'])
        bad+=1
print("tested",tested,"bad",bad,"betas",betas)
