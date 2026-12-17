#!/usr/bin/env python3
"""
Certificates for direction d1 (swarm smxqjlyks, member m1):
  (A) classification of nondegenerate exponent-2 quadratic forms on (Z/2)^n
      with |Aut(A,q)|=2;
  (B) explicit even lattices (positive definite and indefinite) realising all
      five forms, exact discriminant-form computation, Gauss sums and signatures.
Pure Python, exact Fractions only.
"""
from fractions import Fraction
from collections import Counter
from itertools import product
import cmath, math

# ----------------------------------------------------------------------------
# Part A1: exhaustive enumeration of all nondegenerate forms on F_2^n, n<=3
# ----------------------------------------------------------------------------
def inv_flag(B,n):
    rows=[sum(B[i][j]<<j for j in range(n)) for i in range(n)]
    r=0
    for col in range(n):
        piv=None
        for i in range(r,n):
            if (rows[i]>>col)&1: piv=i;break
        if piv is None: continue
        rows[r],rows[piv]=rows[piv],rows[r]
        for i in range(n):
            if i!=r and ((rows[i]>>col)&1): rows[i]^=rows[r]
        r+=1
    return r==n

def qval(c,B,n,x):
    s=0
    for i in range(n):
        if (x>>i)&1: s+=c[i]
    for i in range(n):
        if (x>>i)&1:
            for j in range(i+1,n):
                if (x>>j)&1: s+=2*B[i][j]
    return s%4

def mat_vec(P,n,x):
    y=0
    for i in range(n):
        bit=0
        for j in range(n):
            if P[i][j] and ((x>>j)&1): bit^=1
        if bit: y|=1<<i
    return y

def invertible_matrices(n):
    mats=[]
    for bits in range(1<<(n*n)):
        P=[[(bits>>(i*n+j))&1 for j in range(n)] for i in range(n)]
        rows=[sum(P[i][j]<<j for j in range(n)) for i in range(n)]
        r=0
        for col in range(n):
            piv=None
            for i in range(r,n):
                if (rows[i]>>col)&1: piv=i;break
            if piv is None: continue
            rows[r],rows[piv]=rows[piv],rows[r]
            for i in range(n):
                if i!=r and ((rows[i]>>col)&1): rows[i]^=rows[r]
            r+=1
        if r==n: mats.append(P)
    return mats

def gauss_from_counts(cnt):
    a=cnt[0]-cnt[2]; b=cnt[1]-cnt[3]
    order=sum(cnt.values())
    n=int(round(math.log2(order)))
    val=(a+1j*b)/(2**(n/2))
    for cc in range(8):
        if abs(val-cmath.exp(2j*cmath.pi*cc/8))<1e-8:
            return cc,(a,b)
    return None,(a,b)

def classify_small(n, verbose=True):
    forms=[]
    offs=[(i,j) for i in range(n) for j in range(i+1,n)]
    for c in product(range(4), repeat=n):
        for bits in range(1<<len(offs)):
            B=[[0]*n for _ in range(n)]
            for i in range(n): B[i][i]=c[i]%2
            for idx,(i,j) in enumerate(offs):
                if (bits>>idx)&1: B[i][j]=B[j][i]=1
            if inv_flag(B,n):
                forms.append((tuple(c),tuple(tuple(r) for r in B)))
    GL=invertible_matrices(n)
    index={f:i for i,f in enumerate(forms)}
    seen=set(); orbits=[]
    for idx,f in enumerate(forms):
        if idx in seen: continue
        c,B=f
        orb=set(); aut=0
        for P in GL:
            c2=tuple(qval(c,B,n,sum(P[i][j]<<i for i in range(n))) for j in range(n))
            B2=[[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    s=0
                    for a in range(n):
                        if P[a][i]:
                            for b in range(n):
                                if P[b][j]: s^=B[a][b]
                    B2[i][j]=s
            key=(c2,tuple(tuple(r) for r in B2))
            orb.add(key)
            if key==f: aut+=1
        for key in orb: seen.add(index[key])
        cnt=Counter(qval(c,B,n,x) for x in range(1<<n))
        cc,ab=gauss_from_counts(cnt)
        orbits.append((aut,cc,tuple(sorted(cnt.items()))))
    orbits.sort()
    if verbose:
        print(f'n={n}: |GL_n(F_2)|={len(GL)}, nondeg forms={len(forms)}, orbits={len(orbits)}')
        for aut,cc,cnt in orbits:
            print(f'   |Aut|={aut:2d}  c={cc}  value counts (k/4): {dict(cnt)}')
    return orbits

# ----------------------------------------------------------------------------
# Part A2: Aut orders of diagonal forms D_n^r (r entries 3/4, n-r entries 1/4)
#          via enumeration of O(I_n,F_2) for n<=6
# ----------------------------------------------------------------------------
def dot(x,y): return bin(x & y).count('1') % 2

def OI_bases(n):
    noniso=[v for v in range(1,1<<n) if bin(v).count('1')%2==1]
    bases=[]
    def rec(basis,avail):
        if len(basis)==n: bases.append(tuple(basis)); return
        for v in avail:
            rec(basis+[v],[w for w in avail if w!=v and dot(v,w)==0])
    rec([],noniso)
    return bases

def aut_D_table(n):
    bases=OI_bases(n)
    res=[]
    for r in range(n+1):
        s=sum(1<<i for i in range(r))  # r entries 3/4, code s_i=1
        aut=0
        for cols in bases:
            ok=True
            for j in range(n):
                w=cols[j]; wt=bin(w).count('1'); ss=bin(w&s).count('1')
                if ((wt+2*ss)-(1+2*((s>>j)&1)))%4!=0:
                    ok=False;break
            if ok: aut+=1
        res.append(aut)
    return len(bases),res

# ----------------------------------------------------------------------------
# Part B: exact lattice discriminant forms and automorphisms
# ----------------------------------------------------------------------------
def cartan_D(n):
    G=[[0]*n for _ in range(n)]
    for i in range(n-1):
        G[i][i]=2
        if i+1<n-1: G[i][i+1]=G[i+1][i]=-1
    G[n-1][n-1]=2
    G[n-3][n-1]=G[n-1][n-3]=-1
    return G

def cartan_E(n):
    G=[[0]*n for _ in range(n)]
    edges={7:[(0,1),(1,2),(2,3),(3,4),(4,5),(2,6)],
           8:[(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7)]}[n]
    for i in range(n): G[i][i]=2
    for i,j in edges: G[i][j]=G[j][i]=-1
    return G

def block_diag(*Ms):
    n=sum(len(M) for M in Ms); G=[[0]*n for _ in range(n)]; off=0
    for M in Ms:
        m=len(M)
        for i in range(m):
            for j in range(m): G[off+i][off+j]=M[i][j]
        off+=m
    return G

def inv_rat(G):
    n=len(G)
    A=[[Fraction(G[i][j]) for j in range(n)]+[Fraction(1 if i==j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv=next(r for r in range(col,n) if A[r][col]!=0)
        A[col],A[piv]=A[piv],A[col]
        pv=A[col][col]; A[col]=[x/pv for x in A[col]]
        for r in range(n):
            if r!=col and A[r][col]!=0:
                f=A[r][col]; A[r]=[A[r][c]-f*A[col][c] for c in range(2*n)]
    return [[A[i][n+j] for j in range(n)] for i in range(n)]

def det_rat(G):
    n=len(G); A=[[Fraction(x) for x in row] for row in G]; sign=1; prev=Fraction(1)
    for k in range(n-1):
        if A[k][k]==0:
            piv=next(r for r in range(k+1,n) if A[r][k]!=0)
            A[k],A[piv]=A[piv],A[k]; sign=-sign
        for i in range(k+1,n):
            for j in range(k+1,n):
                A[i][j]=(A[i][j]*A[k][k]-A[i][k]*A[k][j])/prev
        prev=A[k][k]
    return sign*A[n-1][n-1]

def inertia(G):
    n=len(G); A=[[Fraction(G[i][j]) for j in range(n)] for i in range(n)]
    pos=neg=0; i=0
    while i<n:
        piv=None
        for r in range(i,n):
            if A[r][r]!=0: piv=r;break
        if piv is None:
            found=False
            for r in range(i,n):
                for s in range(r+1,n):
                    if A[r][s]!=0:
                        for k in range(n): A[r][k]+=A[s][k]
                        for k in range(n): A[k][r]+=A[k][s]
                        piv=r; found=True; break
                if found: break
            assert found
        if piv!=i:
            A[i],A[piv]=A[piv],A[i]
            for k in range(n): A[k][i],A[k][piv]=A[k][piv],A[k][i]
        d=A[i][i]
        if d>0: pos+=1
        else: neg+=1
        for r in range(i+1,n):
            if A[r][i]!=0:
                f=A[r][i]/d
                for c in range(i,n): A[r][c]-=f*A[i][c]
                for c in range(i,n): A[c][r]-=f*A[c][i]
        i+=1
    return pos,neg

def add_mod1(x,y): return tuple((x[i]+y[i])%1 for i in range(len(x)))

def disc_form(G):
    n=len(G); Gi=inv_rat(G)
    gens=[tuple(Gi[i][j] for i in range(n)) for j in range(n)]
    zero=tuple(Fraction(0) for _ in range(n))
    elems={zero}; frontier=[zero]
    while frontier:
        new=[]
        for x in frontier:
            for g in gens:
                y=add_mod1(x,g)
                if y not in elems: elems.add(y); new.append(y)
        frontier=new
    elems=list(elems)
    def q(x):
        s=Fraction(0)
        for i in range(n):
            for j in range(n): s+=Fraction(x[i])*G[i][j]*Fraction(x[j])
        s=s/2
        return s - (s.numerator//s.denominator)
    vals=Counter(q(x) for x in elems)
    # basis of A as F_2-vector space (all elements here have order 2)
    basis=[]
    span={zero}
    for x in elems:
        if x not in span:
            basis.append(x)
            span={add_mod1(u,v) for u in span for v in [zero,x]}
            if len(span)==len(elems): break
    # form dictionary on coordinates
    assert 2**len(basis)==len(elems), 'discriminant group not elementary abelian 2'
    coords={}
    for mask in range(1<<len(basis)):
        x=zero
        for j in range(len(basis)):
            if (mask>>j)&1: x=add_mod1(x,basis[j])
        coords[x]=mask
    qarr=[q(x) for x in elems]
    # Aut: GL_n(F_2) acting on coordinates
    nA=len(basis)
    GL=invertible_matrices(nA)
    def add_mask(a,b):
        # addition of group elements via coords
        return coords[add_mod1(elems_by_mask[a], elems_by_mask[b])]
    # build mask->element
    mask_to_elem={}
    for x,m in coords.items(): mask_to_elem[m]=x
    aut=0
    # precompute q on masks
    qmask=[q(mask_to_elem[m]) for m in range(1<<nA)]
    for P in GL:
        ok=True
        for mask in range(1<<nA):
            # y_j = sum_i P[j][i] x_i? Define y = sum_i x_i P(e_i), P acts on basis columns: image basis vector of e_i is sum_j P[j][i] e_j
            y=0
            for i in range(nA):
                if (mask>>i)&1:
                    for j in range(nA):
                        if P[j][i]: y^=1<<j
            if qmask[y]!=qmask[mask]: ok=False;break
        if ok: aut+=1
    return len(elems), vals, aut

def fmt_vals(vals):
    cnt=Counter()
    for k,v in vals.items():
        num=k*4; assert num.denominator==1
        cnt[int(num)%4]+=v
    return cnt

def main():
    print('='*74)
    print('PART A1: exhaustive nondegenerate exponent-2 forms on (Z/2)^n, n<=3')
    print('='*74)
    allorb={}
    for n in [1,2,3]:
        allorb[n]=classify_small(n)
    # checks
    aut2=[]
    for n in [1,2,3]:
        for aut,cc,cnt in allorb[n]:
            if aut==2: aut2.append((n,cc,dict(cnt)))
    print('\nForms with |Aut|=2 found for n<=3:')
    for x in aut2: print('  ',x)
    assert len(aut2)==5
    print('\n'+'='*74)
    print('PART A2: diagonal forms D_n^r on (Z/2)^n, Aut orders via O(I_n)')
    print('='*74)
    for n in range(1,7):
        order,auts=aut_D_table(n)
        print(f'n={n}: |O(I_n,F_2)|={order}; Aut(D_n^r) for r=0..n: {auts}')
        if n>=4: assert min(auts)>=4
    print('\n'+'='*74)
    print('PART B: explicit even lattices realising the five forms')
    print('='*74)
    A1=[[2]]; D6=cartan_D(6); D8=cartan_D(8); E7=cartan_E(7)
    data={
      'H_2 (order 4, c=0)': [('D_8 (positive definite)',D8),('2U = [[0,2],[2,0]] (signature (1,1))',[[0,2],[2,0]])],
      'A_1^2+ = C_1(1)^2 (order 4, c=2)': [('A_1^2 = diag(2,2) (positive definite)',block_diag(A1,A1)),
                                         ('A_1^2+U (signature (3,1))',block_diag(A1,A1,[[0,1],[1,0]]))],
      'A_1^2- = C_1(3)^2 (order 4, c=6)': [('D_6 (positive definite)',D6),
                                          ('-A_1^2+U (signature (1,3))',block_diag([[-2]],[[-2]],[[0,1],[1,0]]))],
      'D_3^1 = C_1(1)^2+C_1(3) (order 8, c=1)': [('A_1^2+E_7 (positive definite rank 9)',block_diag(A1,A1,E7)),
                                                  ('diag(2,2,-2) (signature (2,1))',[[2,0,0],[0,2,0],[0,0,-2]])],
      'D_3^2 = C_1(1)+C_1(3)^2 (order 8, c=7)': [('A_1+D_6 (positive definite rank 7)',block_diag(A1,D6)),
                                                  ('diag(2,-2,-2) (signature (1,2))',[[2,0,0],[0,-2,0],[0,0,-2]])],
    }
    expected={'H_2 (order 4, c=0)':(4,0),'A_1^2+ = C_1(1)^2 (order 4, c=2)':(4,2),
              'A_1^2- = C_1(3)^2 (order 4, c=6)':(4,6),
              'D_3^1 = C_1(1)^2+C_1(3) (order 8, c=1)':(8,1),
              'D_3^2 = C_1(1)+C_1(3)^2 (order 8, c=7)':(8,7)}
    for name,variants in data.items():
        orderexp,cexp=expected[name]
        for label,G in variants:
            order,vals,aut=disc_form(G)
            cnt=fmt_vals(vals)
            cc,ab=gauss_from_counts(cnt)
            p,q=inertia(G); det=det_rat(G)
            print(f'{name} | {label}')
            print(f'    rank={len(G)}, det={det}, |A|={order}, Aut(A,q) order={aut}')
            print(f'    sig=({p},{q}), p-q mod 8={(p-q)%8}, q-values(k/4)={dict(sorted(cnt.items()))}, c={cc}, tau numerator={ab}')
            assert order==orderexp and cc==cexp and aut==2 and (p-q)%8==cc
    print('\nAll assertions passed.')

if __name__=='__main__':
    main()
