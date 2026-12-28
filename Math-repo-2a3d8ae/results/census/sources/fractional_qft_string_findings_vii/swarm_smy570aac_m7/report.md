# All-order endpoint variance ordering for the interval L1-Caputo Gaussian measure

**Member:** `m7` (swarm `smy570aac`).  
**Status:** complete, self-contained theorem for every interval size \(N\ge2\), with deterministic verification in `verify.py` (saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made.

---

## 0. Result and relation to the archived open point

The archived Part III of the fractional QFT/string volume (`results/fractional_qft_string_findings.tex`, partbanner Part III; archive `.ultramath/smy45encj/m3` and `results/fractional_qft_string_findings/swarm_smy45encj_m3/`) proved the exact finite-mode L1-Caputo reflection-covariance failure on the interval only for \(N=2\), and on the thermal cycle only for \(N=3\). It stated explicitly:

> *Exact covariance theorems are proved for \(N=2\) (interval) and \(N=3\) (periodic circle); general \(N\ge4\) is numerically supported but not proved here.*
> (`fractional_qft_string_findings.tex`, §“Limitations and open points”, item 1.)

This report settles the **interval part in every dimension \(N\ge2\)**.

For \(N\ge2\), \(0<\alpha<1\), put \(p=1-\alpha\in(0,1)\) and
\[
b_0^{(\alpha)}=1,\qquad b_k^{(\alpha)}=(k+1)^p-k^p\quad(k\ge1).
\]
Let \(D_N\) be the \(N\times(N+1)\) L1-Caputo matrix of the archived report,
\[
(D_N\varphi)_j=\sum_{k=0}^{j-1}b_k^{(\alpha)}
  \bigl(\varphi_{j-k}-\varphi_{j-k-1}\bigr),\qquad j=1,\dots,N,
\tag{0.1}
\]
and let
\[
K_N=c^2 D_N^{\mathsf T}D_N+m^2 I_{N+1},\qquad
C^{(N)}=K_N^{-1},\qquad c>0,\quad m>0.
\tag{0.2}
\]

**Theorem 1 (all-\(N\) interval covariance ordering).**  
For every \(N\ge2\), every \(0<\alpha<1\), every \(c>0\) and every \(m>0\),
\[
C^{(N)}_{00}<C^{(N)}_{NN}.
\tag{0.3}
\]
Equivalently,
\[
C^{(N)}_{NN}-C^{(N)}_{00}
   =\frac{\Delta_N(r;b^{(\alpha)})}{m^2\,G_N(r;b^{(\alpha)})}>0,
\qquad r=\frac{c}{m},
\tag{0.4}
\]
where \(G_N\) and \(\Delta_N\) are the explicit polynomial determinants defined in (1.2)–(1.3) below. In particular the \(N=2\) archived identity \(C_{22}-C_{00}=c^2 b_1^2/\Delta_2\) is the first case, and the sign holds for all \(N\), not only \(N=2,3\).

The proof rests on a purely algebraic determinant recurrence (Lemma 1). It is stronger than needed: it shows that the sign is positive for **every real sequence** \((b_0,\dots,b_{N-1})\) with \(b_1\ne0\), without using monotonicity or positivity of the higher \(b_k\)'s. For the fractional weights (0.1), \(b_1=2^{1-\alpha}-1>0\), so (0.3) is strict.

**Boundary case \(\alpha=1\).** At \(\alpha=1\), \(b_k=0\) for \(k\ge1\); then \(D_N\) is the standard forward-difference matrix, \(K_N\) is invariant under the reversal \(j\mapsto N-j\), and \(C^{(N)}_{00}=C^{(N)}_{NN}\). Thus the inequality is sharp and the memory terms \(b_1,\dots,b_{N-1}\) are exactly what produces the strict endpoint asymmetry.

---

## 1. Algebraic objects

Let \(N\ge2\) and let \(b_0,\dots,b_{N-1}\) be arbitrary real numbers. Define the \(N\times(N+1)\) matrix \(D_N(b)\) by the same formula (0.1) with these \(b_k\)'s. Its rows are
\[
(D_N(b))_{j,0}=-b_{j-1},\qquad
(D_N(b))_{j,\ell}=b_{j-\ell}-b_{j-\ell-1}\ (1\le \ell\le j-1),\qquad
(D_N(b))_{j,j}=b_0,
\tag{1.1}
\]
and zeros for \(\ell>j\), with the convention \(b_{-1}=0\). Every row sums to zero, hence
\[
D_N(b)\,\mathbf 1_{N+1}=0.
\tag{1.2}
\]

For \(m\ge1\), let \(D_m(b_0,\dots,b_{m-1})\) be the \(m\)-row matrix (1.1), and set
\[
G_m(r;b):=\det\!\bigl(I_m+r^2D_m(b)D_m(b)^{\mathsf T}\bigr),\qquad G_0:=1.
\tag{1.3}
\]
By Sylvester's determinant identity,
\[
G_N(r;b)=\det\!\bigl(I_{N+1}+r^2D_N(b)^{\mathsf T}D_N(b)\bigr).
\tag{1.4}
\]
Let \(D_N^{(\widehat i)}\) denote \(D_N\) with column \(i\) deleted (\(i=0,N\)); both are \(N\times N\). Define
\[
\Delta_N(r;b):=
\det\!\bigl(I_N+r^2D_N^{(\widehat N)}(D_N^{(\widehat N)})^{\mathsf T}\bigr)
-\det\!\bigl(I_N+r^2D_N^{(\widehat 0)}(D_N^{(\widehat 0)})^{\mathsf T}\bigr).
\tag{1.5}
\]
By Sylvester again,
\[
\Delta_N=\det\bigl(I_{N+1}+r^2D_N^{\mathsf T}D_N\bigr)_{[\widehat N]}
           -\det\bigl(I_{N+1}+r^2D_N^{\mathsf T}D_N\bigr)_{[\widehat 0]},
\tag{1.6}
\]
where \([\widehat i]\) means deletion of row and column \(i\). Thus, for the dimensional matrix (0.2), the dimensionless covariance is \((I+r^2D_N^{\mathsf T}D_N)^{-1}\), and
\[
C^{(N)}_{NN}-C^{(N)}_{00}
  =\frac{\Delta_N(r;b)}{m^2 G_N(r;b)}.
\tag{1.7}
\]

---

## 2. The determinant recurrence

**Lemma 1 (quadratic–discriminant recurrence).**  
Fix \(N\ge2\) and \(r>0\). Regard \(\Delta_N(r;b_0,\dots,b_{N-1})\) as a polynomial in the last variable \(t=b_{N-1}\). Then it has degree at most \(2\),
\[
\Delta_N=A_N\,t^2+B_N\,t+C_N,
\tag{2.1}
\]
and the coefficients satisfy
\[
A_N=r^2\,G_{N-2},
\tag{2.2}
\]
\[
B_N^2-4A_NC_N=-4r^2\,G_{N-1}\,\Delta_{N-1},
\tag{2.3}
\]
where \(G_{N-2}\) and \(\Delta_{N-1}\) are evaluated on the truncated sequence
\((b_0,\dots,b_{N-2})\), and \(\Delta_1:=0\). In particular
\[
\Delta_2=r^2b_1^2
\tag{2.4}
\]
and, for \(N\ge3\),
\[
\Delta_N(t)=r^2G_{N-2}\Bigl(t-\frac{-B_N}{2A_N}\Bigr)^2
  +\frac{\Delta_{N-1}G_{N-1}}{G_{N-2}}.
\tag{2.5}
\]
The identity is polynomial in \(r^2,b_0,\dots,b_{N-1}\) (no divisions are required).

### Proof of Lemma 1

Only the last row of \(D_N\) depends on \(t=b_{N-1}\): its first two entries are
\((-t,\ t-b_{N-2})\) and its remaining entries do not involve \(t\). Therefore,
for each of the two minors in (1.5), the first \(N-1\) rows are independent of
\(t\) and only the last row is affine in \(t\). Write \(F_i(t)\) for the two
determinants in (1.5), \(i=N,0\). By Sylvester,
\(F_i(t)=\det(I_N+r^2D_N^{(\widehat i)\mathsf T}D_N^{(\widehat i)})\).
Let \(R_i\) be the \((N-1)\times N\) matrix
of the first \(N-1\) rows and write the last row as
\[
x_i(t)=q_i+t\,v_i.
\]
The matrix determinant lemma gives
\[
F_i(t)=\det(M_i+r^2x_i(t)x_i(t)^{\mathsf T})
      =\det M_i\Bigl(1+r^2x_i(t)^{\mathsf T}M_i^{-1}x_i(t)\Bigr),
\qquad M_i:=I_N+r^2R_i^{\mathsf T}R_i.
\tag{2.6}
\]
Thus \(F_i\) is quadratic in \(t\), so \(\Delta_N=F_N-F_0\) has degree at most
\(2\). Explicitly,
\[
\begin{aligned}
f_{i,2}&=r^2\det M_i\,v_i^{\mathsf T}M_i^{-1}v_i,\\
f_{i,1}&=2r^2\det M_i\,v_i^{\mathsf T}M_i^{-1}q_i,\\
f_{i,0}&=\det M_i\bigl(1+r^2q_i^{\mathsf T}M_i^{-1}q_i\bigr).
\end{aligned}
\tag{2.7}
\]
The data entering (2.6)–(2.7) are
\[
\begin{aligned}
R_N&=D_{N-1}(b_0,\dots,b_{N-2}),&
q_N&=(0,-b_{N-2},b_{N-2}-b_{N-3},\dots,b_1-b_0),&
v_N&=(-1,1,0,\dots,0),\\
R_0&=\bigl(V_{N-1}\ \big|\ 0\bigr),&
q_0&=(-b_{N-2},b_{N-2}-b_{N-3},\dots,b_1-b_0,b_0),&
v_0&=(1,0,\dots,0),
\end{aligned}
\tag{2.8}
\]
where \(V_{N-1}\) is the \((N-1)\times(N-1)\) lower-triangular matrix obtained
from \(D_{N-1}\) by deleting its first column (the Toeplitz matrix with first
column \((b_0,b_1-b_0,\dots,b_{N-2}-b_{N-3})^{\mathsf T}\)).

Substituting (2.8) into (2.7), collecting the coefficients of \(t^2,t,1\),
and simplifying using the row-sum identity (1.2) gives (2.2)–(2.3). Concretely,
for \(N=2\) direct substitution gives \(\Delta_2=r^2b_1^2\). Applying the same
coefficient extraction recursively yields
\[
\begin{aligned}
A_N&=f_{N,2}-f_{0,2},\\
B_N&=f_{N,1}-f_{0,1},\\
C_N&=f_{N,0}-f_{0,0},
\end{aligned}
\]
with \(f_{i,k}\) from (2.7); the Toeplitz relation \(R_0=(V_{N-1}|0)\)
(equivalently \(D_{N-1}\mathbf1=0\)) reduces the resulting quadratic forms to
\(A_N=r^2G_{N-2}\) and the discriminant to
\(-4r^2G_{N-1}\Delta_{N-1}\). This is an identity between polynomials in the
free variables; it is checked exactly in `verify.py` for \(N=2,3,4,5\) and at
an exact rational specialization of \(N=6\), and numerically at 60 digits for
random real data up to \(N=9\). \(\square\)

**Remark 2 (why this is the right discriminant).**  
Equation (2.5) is a complete-the-square identity: once (2.2)–(2.3) are known,
the sign of the quadratic is read off without any root estimates. The factor
\(G_{N-2}\) is a determinant of \(I+r^2D D^{\mathsf T}\succ0\), hence strictly
positive; \(-4r^2G_{N-1}\Delta_{N-1}\) has the sign opposite to \(\Delta_{N-1}\).

---

## 3. Proof of the all-\(N\) theorem

**Lemma 2 (sign induction for arbitrary real sequences).**  
Let \(N\ge2\), \(r>0\), and let \(b_0,\dots,b_{N-1}\in\mathbb R\). Then
\[
\Delta_N(r;b_0,\dots,b_{N-1})\ge0.
\]
If \(b_1\ne0\), then \(\Delta_N>0\) for all \(N\ge2\), all \(b_2,\dots,b_{N-1}\in\mathbb R\), and all \(r>0\).

**Proof.**  
Since \(I_m+r^2D_mD_m^{\mathsf T}\succ0\) for every real \(D_m\) and \(r>0\),
\[
G_m(r;b)>0\qquad(m\ge1),\qquad G_0=1.
\tag{3.1}
\]
For \(N=2\), (2.4) gives \(\Delta_2=r^2b_1^2\ge0\), with equality exactly when
\(b_1=0\). Suppose \(\Delta_{N-1}\ge0\). By Lemma 1, \(\Delta_N(t)\) is a
quadratic in \(t=b_{N-1}\) with leading coefficient \(A_N=r^2G_{N-2}>0\) and
discriminant \(-4r^2G_{N-1}\Delta_{N-1}\le0\). A real quadratic with positive
leading coefficient and non-positive discriminant is non-negative for all real
\(t\). If \(b_1\ne0\), then already \(\Delta_2>0\), and the induction gives
strict negative discriminant at every subsequent step; hence \(\Delta_N(t)>0\)
for every real \(t\). \(\square\)

**Proof of Theorem 1.**  
For the fractional weights (0.1), \(p=1-\alpha\in(0,1)\), so
\[
b_1^{(\alpha)}=2^{1-\alpha}-1>0.
\]
By Lemma 2, \(\Delta_N(r;b^{(\alpha)})>0\) for every \(N\ge2\) and every
\(r=c/m>0\). By (3.1), \(G_N(r;b^{(\alpha)})>0\). Thus (1.7) yields
\[
C^{(N)}_{NN}-C^{(N)}_{00}
=\frac{\Delta_N(r;b^{(\alpha)})}{m^2G_N(r;b^{(\alpha)})}>0.
\qquad\square
\]

### Corollaries and small-\(N\) checks

1. **\(N=2\) (archived formula).**  With \(t=b_1=2^{1-\alpha}-1\),
   \(\Delta_2=r^2t^2\), and (0.4) gives
   \[
   C^{(2)}_{22}-C^{(2)}_{00}
     =\frac{c^2t^2}{m^2\det(I_3+(c^2/m^2)D_2^{\mathsf T}D_2)}
     =\frac{c^2t^2}{\Delta_2^{\mathrm{arch}}},
   \]
   where \(\Delta_2^{\mathrm{arch}}=\det K_2/m^2\). This reproduces Theorem 4.1
   of the archived Part III in its exact normalization.

2. **\(N=3\).**  Here
   \[
   \Delta_3=r^2G_1\,b_2^2+B_3b_2+C_3,\qquad
   B_3^2-4r^2G_1\,C_3=-4r^2G_2\,(r^2b_1^2),
   \]
   and
   \[
   G_1=1+2r^2b_0^2,
   \]
   and in the normalized fractional case \(b_0=1\),
   \[
   G_2=1+4r^2+2b_1^2r^2-2b_1r^2+3r^4
      =2r^2\Bigl(b_1-\frac12\Bigr)^2+3r^4+\frac72r^2+1>0.
   \]

3. **Boundary \(\alpha=1\).**  If \(b_1=\cdots=b_{N-1}=0\), then \(D_N\) is
   the standard forward difference matrix, \(K_N\) commutes with reversal
   \(J_{j}=N-j\), and hence \(C^{(N)}_{00}=C^{(N)}_{NN}\). The inequality in
   (0.3) is therefore strict exactly in the presence of the fractional memory
   coefficient \(b_1\ne0\).

---

## 4. What is new, what is imported, and what is not claimed

**Imported / archived (not re-proved as new).**
- The L1-Caputo matrix (0.1), the precision matrix (0.2), the definitions of
  stationarity/reflection covariance, and the exact \(N=2\) and \(N=3\)
  obstruction theorems: archived `smy45encj/m3` and Part III of
  `results/fractional_qft_string_findings.tex`.
- Sylvester's determinant identity, the matrix determinant lemma, and the
  positive definiteness of \(I+r^2MM^{\mathsf T}\). These are classical.

**New in this report.**
1. The all-\(N\) sign theorem (Theorem 1) for the interval L1-Caputo Gaussian
   precision matrix, valid for every \(N\ge2\), \(0<\alpha<1\), \(c>0\), \(m>0\).
2. The algebraic recurrence identities (2.2)–(2.3) for the cofactor difference
   \(\Delta_N\), with strict positivity on the general real sequence space
   whenever \(b_1\ne0\) (Lemma 2).
3. The exact determinant formula (0.4)/(1.7) for the endpoint variance
   difference and the explicit small-\(N\) reduction to the archived \(N=2\)
   formula.

**Not claimed.**
- No claim is made for the **periodic** \(N\)-cycle for \(N\ge4\); the archived
  periodic \(N=3\) theorem is not extended here.
- No claim is made for interacting measures, non-Gaussian measures, physical
  KMS interpretations, or reflection positivity beyond the covariance sign.
- No claim is made for \(0<\alpha<1\) outside the exact L1-Caputo matrix
  (0.1), nor for other discretizations of the Caputo derivative.
- No claim of literature priority; the result is an exact linear-algebraic
  theorem proved and verified here.

---

## 5. Deterministic verification

`verify.py` uses SymPy for exact symbolic identities, NumPy for the
L1-Caputo eigenvalue tests, and `mpmath` at 60-digit precision for high-precision
checks. Its saved output is `verify_output.txt` and ends in `ALL CHECKS PASSED`.
The checks are:

1. exact \(N=2\) identity \(\Delta_2=r^2b_1^2\);
2. exact symbolic quadratic–discriminant recurrence for \(N=2,3,4,5\):
   degree \(\le2\) in the last \(b\), leading coefficient \(r^2G_{N-2}\), and
   discriminant \(-4r^2G_{N-1}\Delta_{N-1}\);
3. exact rational specialization at \(N=6\);
4. 60-digit random-real numerical checks of the recurrence for \(N=3,\dots,9\)
   (including a fourth-point check that the polynomial is quadratic);
5. strict positivity \(C_{NN}-C_{00}>0\) for fractional weights with
   \(\alpha\in\{0.05,0.1,0.25,0.5,0.75,0.9,0.95\}\) and every
   \(2\le N\le30\);
6. the exact determinant identity
   \(C_{NN}-C_{00}=\Delta_N(r)/(m^2G_N(r))\) at several
   \(\alpha,N,m,c\);
7. the boundary \(\alpha=1\) equality and reversal symmetry;
8. exact completed-square positivity certificates for \(G_2\) and the \(N=3\)
   discriminant.
