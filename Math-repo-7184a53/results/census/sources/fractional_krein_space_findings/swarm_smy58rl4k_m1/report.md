# Exact Pontryagin index of finite-cycle reflection forms for rational spectral fractional covariances

**Status.** This report proves one narrow finite-dimensional theorem: for a rational spectral covariance on a finite cycle, the reflection-positivity matrix on the half-cycle has an explicitly computable inertia; in particular, for the massive spectral fractional covariance of order $s=2$, $g_\mu(\lambda)=(\lambda^2+\mu^4)^{-1}$, the reflection form has exactly two negative squares for every cycle length $N\ge 6$ and every mass $\mu>0$. The exact Pontryagin index is $2$, independent of $N$ and $\mu$. All assertions are proved below and independently checked in `verify.py`; the saved output is `verify_output.txt`.

## 1. Definitions and main theorems

Let $N\ge 2$ and let $L_N$ be the cycle graph Laplacian with eigenvalues
$$
\lambda_\ell := 2-2\cos\frac{2\pi\ell}{N},\qquad \ell=0,\dots,N-1.
$$
For a real rational function $g$ finite on $[0,4]$, define the periodic covariance sequence
$$
C_n^{(N)}:=\frac1N\sum_{\ell=0}^{N-1} g(\lambda_\ell)\,e^{2\pi i\ell n/N},\qquad n\in\mathbb Z.
$$
Then $C_{-n}^{(N)}=C_n^{(N)}$ and $C_{n+N}^{(N)}=C_n^{(N)}$. Let
$$
m:=\Big\lfloor\frac N2\Big\rfloor,\qquad H_+:=\{0,1,\dots,m\},
$$
and let $\theta(j):=-j\bmod N$. The reflection-positivity (Osterwalder--Schrader) matrix on the half-cycle is the real symmetric $(m+1)\times(m+1)$ matrix
$$
A_N(g):=\big(C_{(i+j)\bmod N}^{(N)}\big)_{i,j\in H_+}.
\tag{1.1}
$$
For real fields $x=(x_j)_{j\in H_+}$ it represents $Q_N(x)=x^TA_N(g)x$. Denote the inertia of a real symmetric matrix $M$ by
$$
\operatorname{In}(M)=\big(n_+(M),n_-(M),n_0(M)\big),
$$
where $n_+,n_-,n_0$ are the numbers of positive, negative and zero eigenvalues (counted with multiplicity). The number $n_-(M)$ is the **Pontryagin index** (number of negative squares) of the nondegenerate quotient space $\mathbb R^{s}/\ker M$ equipped with the form $M$.

**Theorem 1 (rational-symbol inertia formula).** Let $g$ be a real rational function, regular on $[0,4]$, with partial fraction decomposition
$$
g(\lambda)=\sum_{a=1}^{r}\frac{R_a}{\lambda-\lambda_a},
\qquad \lambda_a\notin[0,4]\ \text{distinct},\quad R_a\in\mathbb C\setminus\{0\},
\tag{1.2}
$$
and assume $\deg(\text{numerator})<\deg(\text{denominator})$ (so $g(\infty)=0$). For each pole $\lambda_a$ let $q_a$ be the unique root in the open unit disc $|z|<1$ of
$$
z+z^{-1}=2-\lambda_a,
\tag{1.3}
$$
and set
$$
\beta_a:=\frac{R_a\,q_a}{(1-q_a^2)(1-q_a^N)}\ne 0.
\tag{1.4}
$$
Let $r_R^+$ (respectively $r_R^-$) be the number of real poles $\lambda_a\in\mathbb R$ for which $\beta_a>0$ (respectively $\beta_a<0$), and let $r_C$ be the number of complex-conjugate pairs of poles. If
$$
m+1\ge 2r,
\tag{1.5}
$$
then
$$
\operatorname{In}\big(A_N(g)\big)
=
\big(2r_R^+ + 2r_C,\; 2r_R^- + 2r_C,\; m+1-2r\big).
\tag{1.6}
$$
In particular the nonzero quotient has dimension $2r$ and the Pontryagin index is
$$
n_-\big(A_N(g)\big)=2r_R^-+2r_C.
\tag{1.7}
$$

**Theorem 2 (massive spectral fractional covariance of order $s=2$).** Fix $\mu>0$ and put
$$
g_\mu(\lambda):=\frac{1}{\lambda^2+\mu^4}.
\tag{1.8}
$$
Then for every $N\ge 6$,
$$
\operatorname{In}\big(A_N(g_\mu)\big)
=
\left(2,\;2,\;\Big\lfloor\frac N2\Big\rfloor-3\right).
\tag{1.9}
$$
Thus the reflection form on the half-cycle has rank $4$, exactly two positive and exactly two negative squares, and the quotient is a Pontryagin space $\Pi_2$ with Pontryagin index $2$, independently of $N\ge 6$ and $\mu>0$. In particular reflection positivity fails with an exact negative index $2$ for every $N\ge 6$ and every $\mu>0$.

**Corollary 3 (recovery of the local $s=1$ case, consistency check).** For $g(\lambda)=(\lambda+\mu^2)^{-1}$ ($\mu>0$), there is one real pole $\lambda_1=-\mu^2<0$, $R_1=1$, and $q_1\in(0,1)$ solves $q_1+q_1^{-1}=2+\mu^2$; then $\beta_1>0$. For every $N\ge2$, (1.6) gives
$$
\operatorname{In}\big(A_N(g)\big)=\left(2,0,\Big\lfloor\frac N2\Big\rfloor-1\right),
\tag{1.10}
$$
i.e. $A_N$ is positive semidefinite of rank $2$. This is the archived rank-$\le2$ statement and is included only as a consistency check; it is not claimed as new.

## 2. Proof of Theorem 1

### 2.1 Step 1: cyclic exponential representation

Set $\lambda(z):=2-z-z^{-1}$. Then $\lambda(e^{i\theta})=2-2\cos\theta$. For a pole $\lambda_a\notin[0,4]$, the equation $\lambda(z)=\lambda_a$ is
$$
z^2-(2-\lambda_a)z+1=0.
\tag{2.1}
$$
The product of its two roots is $1$. Neither root lies on the unit circle: if $|z|=1$, then $z+z^{-1}=2\cos\theta\in[-2,2]$ is real and therefore $\lambda(z)\in[0,4]$, contradicting $\lambda_a\notin[0,4]$. Hence there is exactly one root with $|z|<1$ (call it $q_a$) and the other is $q_a^{-1}$ with $|q_a^{-1}|>1$.

Let $A_a:=\operatorname{Res}_{z=q_a}g(\lambda(z))$. Since
$$
\lambda'(z)=-1+z^{-2}=\frac{1-z^2}{z^2},
\qquad
A_a=\frac{R_a}{\lambda'(q_a)}=\frac{R_a q_a^2}{1-q_a^2}
\tag{2.2}
$$
and at $q_a^{-1}$ one has $\lambda'(q_a^{-1})=q_a^2-1=-(1-q_a^2)$, hence
$$
\operatorname{Res}_{z=q_a^{-1}}g(\lambda(z))=-\frac{R_a}{1-q_a^2}=-\frac{A_a}{q_a^2}.
\tag{2.3}
$$
Because $g$ is proper, $z\mapsto g(\lambda(z))$ is regular at $z=0$ and at $z=\infty$ (it vanishes at both ends). Its Laurent expansion on the unit circle therefore comes only from the poles $q_a$ and $q_a^{-1}$.

For the inside pole $q_a$ one uses, for $|z|>|q_a|$,
$$
\frac{A_a}{z-q_a}=A_a\sum_{k\ge0}q_a^k z^{-k-1}.
\tag{2.4}
$$
For the outside pole $q_a^{-1}$ one uses, for $|z|<|q_a^{-1}|$,
$$
\frac{-A_a/q_a^2}{z-q_a^{-1}}
=
\frac{-A_a}{q_a^2}\left(-\sum_{k\ge0}q_a^{k+1}z^k\right)
=
A_a\sum_{k\ge0}q_a^{k-1}z^k.
\tag{2.5}
$$
Writing $g(\lambda(z))=\sum_{m\in\mathbb Z}c_m z^m$ on $|z|=1$, (2.4)--(2.5) give
$$
c_m=
\begin{cases}
\displaystyle\sum_{a=1}^r A_a q_a^{m-1}, & m\ge0,\\[1ex]
\displaystyle\sum_{a=1}^r A_a q_a^{-m-1}, & m<0.
\end{cases}
\tag{2.6}
$$
Since the poles are off the unit circle, $|q_a|<1$ and the Laurent coefficients decay exponentially. By the discrete Fourier/aliasing identity on the cycle,
$$
C_n^{(N)}=\sum_{k\in\mathbb Z}c_{n+kN}.
\tag{2.7}
$$
For $0\le n\le N-1$ we split $k\ge0$ and $k\le-1$:
$$
\sum_{k\ge0}c_{n+kN}
=\sum_{a=1}^r A_a q_a^{n-1}\sum_{k\ge0}q_a^{kN}
=\sum_{a=1}^r\frac{A_a q_a^{n-1}}{1-q_a^N},
$$
and, using (2.6) for the negative indices $n-kN<0$,
$$
\sum_{k\ge1}c_{n-kN}
=\sum_{a=1}^r\sum_{k\ge1}A_a q_a^{kN-n-1}
=\sum_{a=1}^r\frac{A_a q_a^{N-n-1}}{1-q_a^N}.
$$
Adding and inserting $A_a=R_a q_a^2/(1-q_a^2)$ gives
$$
C_n^{(N)}
=\sum_{a=1}^r\frac{A_a}{1-q_a^N}\left(q_a^{n-1}+q_a^{N-n-1}\right)
=\sum_{a=1}^r\beta_a\left(q_a^n+q_a^{N-n}\right),
\tag{2.8}
$$
with $\beta_a$ as in (1.4). The formula also holds at $n=N$ because both $C_N^{(N)}=C_0^{(N)}$ and $q_a^N+q_a^{0}=1+q_a^N$. This proves (2.8) and $\beta_a\neq0$ (all factors in (1.4) are nonzero).

### 2.2 Step 2: rank-$2r$ feature factorization

For $i,j\in\{0,\dots,m\}$ one has $0\le i+j\le 2m\le N$ and $(i+j)\bmod N$ coincides with $i+j$ modulo the period $N$; hence, by (2.8),
$$
A_N(g)_{ij}=C_{i+j}^{(N)}
=\sum_{a=1}^r\beta_a\left(q_a^{i+j}+q_a^{N-i-j}\right).
\tag{2.9}
$$
Choose any nonzero square root $q_a^{1/2}$ and define the two complex column vectors
$$
(v_a)_i:=q_a^i,\qquad (w_a)_i:=q_a^{N/2-i}\quad (i=0,\dots,m).
\tag{2.10}
$$
Then
$$
A_N(g)=\sum_{a=1}^r\beta_a\left(v_a v_a^T+w_a w_a^T\right).
\tag{2.11}
$$
Because $g$ is real, nonreal poles occur in conjugate pairs with conjugate residues, and real poles have real $q_a,\beta_a$.

### 2.3 Step 3: elementary two- and four-dimensional forms

**(a) Real pole.** If $\lambda_a\in\mathbb R\setminus[0,4]$, then $q_a\in(-1,1)$ is real, and $\beta_a\in\mathbb R\setminus\{0\}$. The contribution $\beta_a(v_av_a^T+w_aw_a^T)$ is a real symmetric form of rank $2$ on the real span of $v_a,w_a$ (they are linearly independent: if $w_a=cv_a$, then comparing coordinates $i$ and $i+1$ gives $q_a^{-2}=1$, impossible since $|q_a|<1$ and $q_a\ne0$). Its inertia is $(2,0)$ if $\beta_a>0$ and $(0,2)$ if $\beta_a<0$.

**(b) Complex conjugate pair.** Suppose $\lambda_b=\overline{\lambda_a}$ with $\lambda_a\notin\mathbb R$. Then $q_b=\overline{q_a}$ and $\beta_b=\overline{\beta_a}$. For real $x$, set $y_1=v_a^Tx$, $y_2=w_a^Tx\in\mathbb C$. The pair contributes
$$
2\operatorname{Re}\Big[\beta_a\big(y_1^2+y_2^2\big)\Big].
\tag{2.12}
$$
On $\mathbb C\cong\mathbb R^2$ the elementary quadratic form $y\mapsto2\operatorname{Re}(\beta_a y^2)$ has matrix
$$
\begin{pmatrix}
2\operatorname{Re}\beta_a & -2\operatorname{Im}\beta_a\\
-2\operatorname{Im}\beta_a & -2\operatorname{Re}\beta_a
\end{pmatrix},
\qquad
\det=-4|\beta_a|^2<0,
$$
so its inertia is $(1,1)$ whenever $\beta_a\ne0$. Therefore the pair's contribution on $\mathbb C^2$ has inertia $(2,2)$.

### 2.4 Step 4: surjectivity and Vandermonde independence

After grouping conjugate poles, the elementary form of Step 3 depends on the following real coordinates: for a real pole $a$ the pair $(v_a^Tx,w_a^Tx)\in\mathbb R^2$, and for a complex-conjugate pair represented by $a$ the pair $(v_a^Tx,w_a^Tx)\in\mathbb C^2\cong\mathbb R^4$. The total number of real coordinates is $2r_R^++2r_R^-+4r_C=2r$. Complexifying these real functionals, their coefficient rows are, up to nonzero scalar factors $q_a^{N/2}$,
$$
\big(1,\rho,\rho^2,\dots,\rho^m\big),
\qquad \rho\in\{\,q_a,\;q_a^{-1}\ (a=1,\dots,r)\,\}.
\tag{2.13}
$$
(For a complex pair $\{a,\bar a\}$, the real and imaginary parts of $v_a^Tx$ and $w_a^Tx$ have complex span generated by $v_a,\bar v_a,w_a,\bar w_a$, i.e. by the four bases $q_a,q_a^{-1},\bar q_a,\bar q_a^{-1}$, which are precisely the rows contributed by the two poles $a$ and $\bar a$.) There are $2r$ numbers $\rho$ in (2.13), all nonzero and pairwise distinct: the $q_a$'s are distinct because the poles $\lambda_a=\lambda(q_a)$ are distinct; the $q_a^{-1}$'s are distinct; and $|q_a|<1<|q_b^{-1}|$, so $q_a\ne q_b^{-1}$. Under the hypothesis $m+1\ge2r$, the leftmost $2r$ columns of the $2r$ rows (2.13) form a $2r\times2r$ Vandermonde matrix whose determinant is
$$
\prod_{1\le k<l\le 2r}(\rho_l-\rho_k)\ne0.
\tag{2.14}
$$
Hence the complexified rows are linearly independent, and therefore the grouped real-linear map
$$
L:\mathbb R^{m+1}\longrightarrow \mathbb R^{2r},
\qquad
x\longmapsto \big(\text{real and imaginary parts of the grouped }v_a^Tx,w_a^Tx\big),
\tag{2.15}
$$
has rank $2r$ and is surjective. The quadratic form $x\mapsto x^TA_N(g)x$ is the pullback by $L$ of a nondegenerate form on $\mathbb R^{2r}$ whose inertia is, by Step 3,
$$
\big(2r_R^++2r_C,\;2r_R^-+2r_C\big).
$$
For a surjective pullback the inertia of the domain form is the pullback's inertia plus $m+1-2r$ zeros. This proves (1.6) and (1.7). $\square$

## 3. Proof of Theorem 2 and corollary

For $g_\mu(\lambda)=(\lambda^2+\mu^4)^{-1}$ with $\mu>0$, the partial fraction decomposition is
$$
g_\mu(\lambda)=\frac{1}{2i\mu^2}\frac{1}{\lambda-i\mu^2}-\frac{1}{2i\mu^2}\frac{1}{\lambda+i\mu^2}.
\tag{3.1}
$$
There are $r=2$ simple poles $\lambda_\pm=\pm i\mu^2\notin[0,4]$, a single conjugate pair, so $r_C=1$, $r_R^\pm=0$. A root $q$ of $q+q^{-1}=2-i\mu^2$ cannot be real (otherwise $2-i\mu^2=q+q^{-1}\in\mathbb R$), so $q\notin\mathbb R$ and $|q|<1$; the other inside root is $\bar q$. The residues are $R_\pm=\pm1/(2i\mu^2)\ne0$, and by (1.4) both $\beta_\pm\ne0$. Hypothesis (1.5) is $m+1=\lfloor N/2\rfloor+1\ge4$, i.e. $N\ge6$. Formula (1.6) gives
$$
\operatorname{In}\big(A_N(g_\mu)\big)=\left(2,2,\Big\lfloor\frac N2\Big\rfloor+1-4\right)
=\left(2,2,\Big\lfloor\frac N2\Big\rfloor-3\right),
$$
which is (1.9). This proves Theorem 2.

For Corollary 3, $g(\lambda)=(\lambda+\mu^2)^{-1}$ has the single real pole $\lambda_1=-\mu^2<0$ and $R_1=1$. The roots of $z+z^{-1}=2+\mu^2$ are positive reciprocal reals, so the inside root $q_1\in(0,1)$ is real and positive. Formula (1.4) gives $\beta_1=q_1/((1-q_1^2)(1-q_1^N))>0$. For $N\ge2$, $\lfloor N/2\rfloor+1\ge2$ gives (1.10) with no negative squares. $\square$

## 4. Explicit formula for the $s=2$ covariance and comparison with archived data

Take $\mu=1$ and let $q$ be the unique root with $|q|<1$ of $q+q^{-1}=2-i$; set $R_+=1/(2i)$ and
$$
\beta=\frac{q}{2i(1-q^2)(1-q^N)}.
\tag{4.1}
$$
From (2.8) with the conjugate pole included,
$$
C_n^{(N)}=2\operatorname{Re}\!\big[\beta\,(q^n+q^{N-n})\big],\qquad 0\le n\le N.
\tag{4.2}
$$
For $N=8$, (4.2) gives exactly the archived values
$$
(C_0,\dots,C_7)=\left(\frac{33}{85},\frac4{17},\frac7{85},0,-\frac2{85},0,\frac7{85},\frac4{17}\right),
\tag{4.3}
$$
and for $N=6$ it gives
$$
(C_0,\dots,C_5)=\left(\frac{32}{85},\frac{19}{85},\frac{13}{170},\frac2{85},\frac{13}{170},\frac{19}{85}\right).
\tag{4.4}
$$
The exact inertia of the $5\times5$ matrix $A_8$ is $(2,2,1)$ and that of the $4\times4$ matrix $A_6$ is $(2,2,0)$, in agreement with (1.9). The archived $A_4$ matrix has inertia $(2,1,0)$ (this is the small-$N$ case $m+1=3<2r=4$, not covered by Theorem 1). The single-site negative value $C_4=-2/85$ at $N=8$ from the archive is one component of the two-dimensional negative subspace; the new content is the exact rank and the exact negative index for all $N\ge6$ and all $\mu>0$.

## 5. Scope, limitations, and relation to archived work

* **Archived inputs (not re-proved, not claimed as new).** The model
  $C_{s,\mu}=((-\Delta)^s+\mu^{2s})^{-1}$ on finite cycles, the Källén--Lehmann/Stieltjes threshold $0<s\le1$, the finite-cycle positivity theorem for $0<s\le1$, the rank-$\le2$ statement at $s=1$, and the explicit $s=2$ counterexamples at $N=8$ and $N=4$ are in `results/fractional_qft_string_findings.tex`, Part I (Theorems `p1:stieltjes`, `p1:rp`, `p1:nogo`, `p1:cycle`). The numerical values (4.3) and the $A_4$ matrix are archived. Corollary 3 reproduces the archived $s=1$ rank statement only as a consistency check.
* **New content of this report.** (i) The cyclic-exponential identity (2.8); (ii) the feature factorization (2.11) and the general inertia formula (1.6)--(1.7) for proper rational symbols with simple poles off $[0,4]$; (iii) the exact all-$N$, all-$\mu$ index statement (1.9) for the $s=2$ massive spectral fractional covariance, including exact rank $4$ and nullity $\lfloor N/2\rfloor-3$; (iv) exact rational verification for $N=6,8$ and symbolic/arithmetic verification of the hypotheses.
* **What is not claimed.** No claim is made about non-rational orders $1<s<2$ (where the covariance is not a finite sum of exponentials and the rank can grow with $N$), about the continuum limit, about interacting or non-Gaussian models, or about a lorentzian Krein-space quantization of the full field. The result is a finite-dimensional, free, time-reflection statement on a cycle. It does not settle the archived open problem on the precise positive-metric/Krein-space boundary for general non-Gaussian fractional fields; it gives an exact finite-dimensional Pontryagin index for one rational fractional covariance. No literature-priority claim is made.
* **Verification.** `verify.py` checks the exact quotient-ring computation of (4.2) at $N=6,8$, exact DFT values, exact rational inertias, the general formula (2.8) for several rational symbols against direct DFT, the rank/surjectivity condition, and numerical inertia (1.9) for a range of $N$ and $\mu$; its output is saved in `verify_output.txt` and ends in `ALL CHECKS PASSED`.

## 6. Deterministic verification summary

The exact check at $\mu=1$ uses the quadratic algebra $\mathbb Q(i)[q]/(q^2-(2-i)q+1)$ (so all operations are exact rational arithmetic), verifies $q^2=(2-i)q-1$, computes $\beta$ and $C_n$ by (4.2), and compares to the direct discrete Fourier sums. The $N=8$ direct DFT is evaluated symbolically in $\mathbb Q(\sqrt2)$; the $N=6$ direct DFT uses the rational eigenvalues $\{0,1,3,4,3,1\}$. Exact symmetric congruence (fraction arithmetic) gives $\operatorname{In}(A_6)=(2,2,0)$, $\operatorname{In}(A_8)=(2,2,1)$, $\operatorname{In}(A_4)=(2,1,0)$. Separate complex-arithmetic checks confirm (2.8) for general $N$, (1.9) for $6\le N\le40$ and several $\mu$, and the full signs/inertia formula for rational symbols with one, two and three poles.
