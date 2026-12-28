# Third-order nonabelian Caputo Picard defect and cocycle/gauge obstructions

**Member:** `m3` — **swarm:** `smy52qsdd` — **direction:** `d2` (DG2/DG9).  
**Status:** complete, self-contained theorem with proof, exact constants, explicit matrix witnesses, and deterministic verification in `verify.py` / `verify_output.txt`. No literature priority is claimed. This extends the archived second-order result for \(0<\alpha<1\) (swarm `smy518nlu`, member `m3`) and the first-order nonabelian calculation and order-\(1<\alpha<2\) remark in the archived Part II report (swarm `smy3n6sgg`, member `m7`).

---

## 0. Scope and result in one paragraph

We compute the complete third-order Picard term of the nonabelian Caputo transport
\[
{}^C D_{0+}^{\alpha}U(t)=-\kappa A(t)U(t)
\]
for \(0<\alpha<2\), \(\alpha\ne1\), with the standard zero initial slope when \(1<\alpha<2\). For the two-step piecewise-constant coefficient \(A_\lambda(t)=\lambda X\) on \([0,\tfrac12]\) and \(\lambda Y\) on \((\tfrac12,1]\), the direct transport and the re-anchored concatenation agree at second order in the pure \(Y\)-word and first differ in the pure \(X\)-word already at second order, while the **third-order defect** is governed by two explicit scalar coefficients \(\Delta_0(\alpha)\) and \(\Delta_1(\alpha)\) built from Gamma functions and one incomplete Beta integral:
\[
-\kappa^3\lambda^3\bigl[\Delta_0(\alpha)(X^3+Y^2X)+\Delta_1(\alpha)\,YX^2\bigr]+O(\lambda^4).
\]
The coefficient \(\Delta_0(\alpha)\) is proved nonzero for every \(0<\alpha<2\), \(\alpha\ne1\) (it has the sign of \(\alpha-1\)), and explicit closed constants are obtained at \(\alpha=\tfrac12\) and \(\alpha=\tfrac32\). We also give the complete third Picard/Magnus coefficient for general time-dependent \(A(t)\), and an exact Volterra-series formula for the first infinitesimal time-dependent gauge defect together with its nonvanishing leading asymptotic.

---

## 1. Setup, Volterra equation, and Picard expansion

Let \(\mathbb K=\mathbb R\) or \(\mathbb C\), \(d\ge1\), \(\kappa>0\), and \(0<\alpha<2\), \(\alpha\ne1\).

For \(0<\alpha<1\), the Caputo equation is imposed with \(U(0)=I\). For \(1<\alpha<2\), it is imposed with the two initial data
\[
U(0)=I,\qquad U'(0)=0.
\]
(The need for the second datum and the restriction to zero slope are discussed in §6; the zero-slope equation is the Volterra equation below.)

In both ranges the Caputo transport is equivalently written as the linear Volterra equation
\[
U(t)=I-\frac{\kappa}{\Gamma(\alpha)}
 \int_0^t (t-s)^{\alpha-1}A(s)U(s)\,ds,
 \qquad 0\le t\le T,
\tag{1.1}
\]
with matrix-valued \(A\in L^\infty([0,T];\mathrm{Mat}_d(\mathbb K))\). Indeed, for \(1<\alpha<2\), applying the Riemann--Liouville integral \(I_{0+}^{\alpha}\) to \({}^C D_{0+}^{\alpha}U=-f\) with \(U(0)=I\), \(U'(0)=0\) gives \(U-I=-I_{0+}^{\alpha}f\); for \(0<\alpha<1\) the same identity holds with only \(U(0)=I\). In the piecewise-continuous cases used below, the Volterra solution solves the Caputo problem on each smooth subinterval.

Set \(M=\|A\|_{L^\infty([0,T])}\). Exactly as in the archived Proposition 1.2 (the proof is unchanged for any \(\alpha>0\)), the unique continuous solution is the uniformly convergent Picard series
\[
U(t)=I+\sum_{n=1}^{\infty}(-\kappa)^n
 \int_{0\le s_n\le\cdots\le s_1\le t}
 \prod_{j=1}^{n}\frac{(s_{j-1}-s_j)^{\alpha-1}}{\Gamma(\alpha)}
 A(s_1)\cdots A(s_n)\,ds_n\cdots ds_1,
\tag{1.2}
\]
where \(s_0=t\), with
\[
\|U(t)\|\le \sum_{n=0}^{\infty}\frac{(\kappa M t^{\alpha})^n}{\Gamma(n\alpha+1)}
\tag{1.3}
\]
for any fixed submultiplicative matrix norm. For constant \(A(t)\equiv A_0\) this gives
\[
U(t)=E_\alpha(-\kappa t^\alpha A_0),\qquad
E_\alpha(z)=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+1)}.
\tag{1.4}
\]
In particular, for \(1<\alpha<2\) and zero slope, the second initial datum is respected because differentiating (1.1) gives \(U'(0)=0\).

### Two-step coefficient and re-anchored concatenation

Fix \(X,Y\in\mathrm{Mat}_d(\mathbb K)\) and set
\[
A_\lambda(t)=
\begin{cases}
\lambda X, & 0\le t\le \tfrac12,\\[2pt]
\lambda Y, & \tfrac12<t\le 1.
\end{cases}
\tag{1.5}
\]
Let \(U_\lambda(t)\) be the solution of (1.1) with \(A=A_\lambda\). Its re-anchored concatenation consists of solving the half-interval fractional problems separately; by (1.4) each half has length \(2^{-1}\) and constant coefficient, so
\[
U_{\lambda,\mathrm{concat}}
 =E_\alpha\!\left(-\kappa\lambda\,2^{-\alpha}Y\right)
  E_\alpha\!\left(-\kappa\lambda\,2^{-\alpha}X\right).
\tag{1.6}
\]
For \(1<\alpha<2\), both half-interval solutions are taken with zero initial derivative at their own left endpoint, which is precisely the re-anchored prescription used in the archived Part II work. For \(0<\alpha<1\) no extra datum is needed.

---

## 2. Exact scalar coefficients and main theorem

For \(0<\alpha<2\) define
\[
q_0(\alpha):=\frac{2^{-3\alpha}}{\Gamma(3\alpha+1)},\qquad
q_1(\alpha):=\frac{2^{-3\alpha}}{\Gamma(2\alpha+1)\Gamma(\alpha+1)},
\tag{2.1}
\]
and
\[
D(\alpha):=\frac{1}{\Gamma(\alpha)\Gamma(2\alpha+1)}
 \int_{1/2}^{1}x^{\alpha-1}(1-x)^{2\alpha}\,dx
 =\frac{B_{1/2}(2\alpha+1,\alpha)}
        {\Gamma(\alpha)\Gamma(2\alpha+1)},
\tag{2.2}
\]
where \(B_z(p,q)=\int_0^z t^{p-1}(1-t)^{q-1}\,dt\) is the incomplete Beta function. Put
\[
\Delta_0(\alpha):=D(\alpha)-q_0(\alpha),
\qquad
\Delta_1(\alpha):=\frac{1}{\Gamma(3\alpha+1)}-2D(\alpha)-2q_1(\alpha).
\tag{2.3}
\]
Also define the second-order scalar coefficient (the same algebraic expression as in the archived second-order theorem, now considered for \(0<\alpha<2\))
\[
A_2(\alpha):=
\frac{1}{4\alpha\,\Gamma(2\alpha)}
-\frac{2^{-2\alpha}}{2\alpha^2\Gamma(\alpha)^2}
-\frac{2^{-2\alpha}}{2\alpha\,\Gamma(2\alpha)}.
\tag{2.4}
\]

### Lemma 2.1 (sign and special values)

1. For every \(\alpha>1\),
\[
\Delta_0(\alpha)>0,
\tag{2.5}
\]
and for every \(0<\alpha<1\),
\[
\Delta_0(\alpha)<0.
\tag{2.6}
\]
In particular \(\Delta_0(\alpha)\ne0\) for every \(0<\alpha<2\), \(\alpha\ne1\).
2. At \(\alpha=\tfrac12\),
\[
D\!\left(\tfrac12\right)=\frac{8-5\sqrt2}{6\sqrt\pi},\quad
q_0\!\left(\tfrac12\right)=\frac{\sqrt2}{3\sqrt\pi},\quad
q_1\!\left(\tfrac12\right)=\frac{\sqrt2}{2\sqrt\pi},
\tag{2.7}
\]
\[
\Delta_0\!\left(\tfrac12\right)=\frac{8-7\sqrt2}{6\sqrt\pi},\qquad
\Delta_1\!\left(\tfrac12\right)=\frac{2(\sqrt2-2)}{3\sqrt\pi},\qquad
A_2\!\left(\tfrac12\right)=-\frac1\pi.
\tag{2.8}
\]
3. At \(\alpha=\tfrac32\),
\[
D\!\left(\tfrac32\right)=\frac{512-319\sqrt2}{15120\sqrt\pi},\quad
q_0\!\left(\tfrac32\right)=\frac{\sqrt2}{945\sqrt\pi},\quad
q_1\!\left(\tfrac32\right)=\frac{\sqrt2}{144\sqrt\pi},
\tag{2.9}
\]
\[
\Delta_0\!\left(\tfrac32\right)=\frac{512-335\sqrt2}{15120\sqrt\pi}>0,
\qquad
\Delta_1\!\left(\tfrac32\right)=\frac{107\sqrt2-128}{3780\sqrt\pi}>0,
\qquad
A_2\!\left(\tfrac32\right)=\frac{9\pi-16}{144\pi}.
\tag{2.10}
\]

### Theorem 2.2 (complete third-order nonabelian Picard defect)

Let \(0<\alpha<2\), \(\alpha\ne1\), \(\kappa>0\), and \(X,Y\in\mathrm{Mat}_d(\mathbb K)\). Let \(U_\lambda(1)\) and \(U_{\lambda,\mathrm{concat}}\) be as in (1.5)--(1.6), with zero initial derivative when \(1<\alpha<2\). Then, as \(\lambda\to0\) in \(\mathbb C\),
\[
\boxed{
\begin{aligned}
U_\lambda(1)-U_{\lambda,\mathrm{concat}}
={}&-\frac{\kappa\lambda}{\Gamma(\alpha+1)}
   \bigl(1-2^{\,1-\alpha}\bigr)X
 +\kappa^2\lambda^2 A_2(\alpha)\,(X^2+YX)\\
&-\kappa^3\lambda^3\Bigl[
   \Delta_0(\alpha)\bigl(X^3+Y^2X\bigr)
   +\Delta_1(\alpha)\,YX^2
 \Bigr]
 +O(\lambda^4).
\end{aligned}}
\tag{2.11}
\]
The remainder is uniform in matrix entries and satisfies, for \(|\lambda|\le1\),
\[
\|O(\lambda^4)\|\le |\lambda|^4 C(\alpha,\kappa,M)
\tag{2.12}
\]
for a finite constant \(C\) depending only on \(\alpha,\kappa,M\), where
\(M=\max\{\|X\|,\|Y\|\}\) (any convenient submultiplicative matrix norm).
Indeed, the Picard bound (1.3) gives
\[
\|U_\lambda(1)-\text{(terms of degrees }0,1,2,3)\|
 \le \sum_{n=4}^{\infty}\frac{(\kappa|\lambda|M)^n}{\Gamma(n\alpha+1)}
 =O(|\lambda|^4),
\tag{2.13}
\]
and the Mittag--Leffler product in (1.6) is entire in \(\lambda\), so the indicated remainder is uniform.

### Corollary 2.3 (every admissible order has a nonvanishing third-order defect)

For every \(0<\alpha<2\), \(\alpha\ne1\), every \(\kappa>0\), choose any \(X\in\mathrm{Mat}_d(\mathbb K)\) with \(X^3\ne0\) (for instance \(X=E_{11}\) in dimension \(d\ge2\), or any nonzero scalar when \(d=1\)), and take \(Y=0\). Then the degree-three term of \(U_\lambda(1)-U_{\lambda,\mathrm{concat}}\) equals
\[
-\kappa^3\lambda^3\,\Delta_0(\alpha)X^3\ne0
\tag{2.14}
\]
for every \(\lambda\ne0\) (and in particular the third Taylor coefficient is nonzero). Thus the third Picard defect cannot vanish identically at any order in \((0,2)\setminus\{1\}\).

For a concrete matrix pair that also tests both scalar coefficients, at \(\alpha=\tfrac32\) and \(X=E_{11}\), \(Y=E_{21}\),
\[
X^2=X^3=E_{11},\qquad Y^2=0,\qquad YX=YX^2=E_{21},
\tag{2.15}
\]
so (2.11) reads
\[
\begin{aligned}
U_\lambda(1)-U_{\lambda,\mathrm{concat}}
={}&-\frac{4\kappa\lambda}{3\sqrt\pi}\left(1-\frac1{\sqrt2}\right)E_{11}
 +\kappa^2\lambda^2\,\frac{9\pi-16}{144\pi}\,(E_{11}+E_{21})\\
&-\kappa^3\lambda^3\left[
 \frac{512-335\sqrt2}{15120\sqrt\pi}\,E_{11}
 +\frac{107\sqrt2-128}{3780\sqrt\pi}\,E_{21}\right]
 +O(\lambda^4),
\end{aligned}
\tag{2.16}
\]
whose degree-three coefficient matrix is a nonzero linear combination of \(E_{11}\) and \(E_{21}\).

At \(\alpha=\tfrac12\), for general \(X,Y\),
\[
\begin{aligned}
U_\lambda(1)-U_{\lambda,\mathrm{concat}}
={}&\frac{2\kappa\lambda(\sqrt2-1)}{\sqrt\pi}X
 -\frac{\kappa^2\lambda^2}{\pi}(X^2+YX)\\
&-\kappa^3\lambda^3\left[
 \frac{8-7\sqrt2}{6\sqrt\pi}(X^3+Y^2X)
 +\frac{2(\sqrt2-2)}{3\sqrt\pi}YX^2\right]
 +O(\lambda^4).
\end{aligned}
\tag{2.17}
\]

---

## 3. Proof of Theorem 2.2

### 3.1. The four normalized third-order integrals

By (1.2), the coefficient of \(\lambda^3\) in \(U_\lambda(1)\) is \((-\kappa)^3\) times
\[
\int_{0\le s_3\le s_2\le s_1\le1}
 \prod_{j=1}^{3}\frac{(s_{j-1}-s_j)^{\alpha-1}}{\Gamma(\alpha)}
 A_1(s_1)A_1(s_2)A_1(s_3)\,ds_3ds_2ds_1,
\tag{3.1}
\]
where \(A_1(t)=X\) for \(t\le\tfrac12\), \(A_1(t)=Y\) for \(t>\tfrac12\), and \(s_0=1\). On the region \(0\le s_3\le s_2\le s_1\le1\), the matrix product is one of the four ordered words
\[
XXX,\qquad YXX,\qquad YYX,\qquad YYY,
\]
according as the number of variables in \((1/2,1]\) is \(0,1,2,3\). Define the normalized integrals
\[
\begin{aligned}
d_{XXX}&=\frac1{\Gamma(\alpha)^3}
 \int_{0\le s_3\le s_2\le s_1\le1/2}
 (1-s_1)^{\alpha-1}(s_1-s_2)^{\alpha-1}(s_2-s_3)^{\alpha-1}
 \,ds_3ds_2ds_1,\\
d_{YXX}&=\frac1{\Gamma(\alpha)^3}
 \int_{0\le s_3\le s_2\le1/2\le s_1\le1}
 (1-s_1)^{\alpha-1}(s_1-s_2)^{\alpha-1}(s_2-s_3)^{\alpha-1}
 \,ds_3ds_2ds_1,\\
d_{YYX}&=\frac1{\Gamma(\alpha)^3}
 \int_{0\le s_3\le1/2\le s_2\le s_1\le1}
 (1-s_1)^{\alpha-1}(s_1-s_2)^{\alpha-1}(s_2-s_3)^{\alpha-1}
 \,ds_3ds_2ds_1,\\
d_{YYY}&=\frac1{\Gamma(\alpha)^3}
 \int_{1/2\le s_3\le s_2\le s_1\le1}
 (1-s_1)^{\alpha-1}(s_1-s_2)^{\alpha-1}(s_2-s_3)^{\alpha-1}
 \,ds_3ds_2ds_1.
\end{aligned}
\tag{3.2}
\]
All four integrals converge absolutely for every \(\alpha>0\). We evaluate them using the gap variables
\[
x_0=1-s_1,\quad x_1=s_1-s_2,\quad x_2=s_2-s_3,\quad x_3=s_3,
\qquad x_i\ge0,\quad x_0+x_1+x_2+x_3=1.
\tag{3.3}
\]
The integrand is \(x_0^{\alpha-1}x_1^{\alpha-1}x_2^{\alpha-1}\) and the Jacobian from \((s_1,s_2,s_3)\) to independent gap coordinates is \(1\).

### 3.2. Dirichlet integrals

The standard Dirichlet simplex integral
\[
\int_{\substack{x_i\ge0\\ x_1+\cdots+x_m\le R}}
 x_1^{a_1-1}\cdots x_m^{a_m-1}\,dx
 =\frac{\prod_{j=1}^{m}\Gamma(a_j)}
        {\Gamma(1+\sum_{j=1}^{m}a_j)}\,
   R^{\sum_{j=1}^{m}a_j}
\tag{3.4}
\]
for \(a_j>0\) and \(R>0\) gives the following identities.

#### (a) Evaluation of \(d_{YYY}\)

On the region \(1/2\le s_3\le s_2\le s_1\le1\), put \(u_i=2s_i-1\). Then \(0\le u_3\le u_2\le u_1\le1\), and each factor \((s_{j-1}-s_j)\) with \(s_0=1\) is a difference of \(u\)'s divided by \(2\). Thus the gap variables sum to \(1\), and all three kernels acquire a factor \(2^{-(\alpha-1)}\), while the three \(ds\)-integrals give \(2^{-3}\). Using (3.4) with \(m=3\), \(a_1=a_2=a_3=\alpha\), and with the fourth gap exponent \(0\):
\[
d_{YYY}
 =2^{-3\alpha}\int_{\substack{x_0,x_1,x_2,x_3\ge0\\ \sum x_i=1}}
 x_0^{\alpha-1}x_1^{\alpha-1}x_2^{\alpha-1}\,dx_0dx_1dx_2
 =\frac{2^{-3\alpha}}{\Gamma(3\alpha+1)}
 =q_0(\alpha).
\tag{3.5}
\]

#### (b) Evaluation of \(d_{XXX}\)

On \(0\le s_3\le s_2\le s_1\le\tfrac12\), the condition is \(x_0=1-s_1\ge\tfrac12\). For fixed \(x_0\in[\tfrac12,1]\), integrate over \(x_1,x_2\ge0\) with \(x_1+x_2\le1-x_0\). Formula (3.4) gives the inner integral
\[
\int_{\substack{x_1,x_2\ge0\\ x_1+x_2\le1-x_0}}
 x_1^{\alpha-1}x_2^{\alpha-1}\,dx_1dx_2
 =\frac{\Gamma(\alpha)^2}{\Gamma(2\alpha+1)}(1-x_0)^{2\alpha}.
\tag{3.6}
\]
Hence
\[
d_{XXX}
 =\frac{1}{\Gamma(\alpha)\Gamma(2\alpha+1)}
  \int_{1/2}^{1}x_0^{\alpha-1}(1-x_0)^{2\alpha}\,dx_0
 =D(\alpha).
\tag{3.7}
\]
After the substitution \(y=1-x_0\), the integral is
\[
D(\alpha)=\frac{1}{\Gamma(\alpha)\Gamma(2\alpha+1)}
 \int_0^{1/2}y^{2\alpha}(1-y)^{\alpha-1}\,dy
 =\frac{B_{1/2}(2\alpha+1,\alpha)}
        {\Gamma(\alpha)\Gamma(2\alpha+1)}.
\tag{3.8}
\]

#### (c) The \(YYX\)-integral

In gap variables, the region \(s_1\ge s_2\ge\tfrac12\ge s_3\) is described by
\[
0\le x_0+x_1\le\frac12,\qquad 0\le x_3\le\frac12,
\]
with \(x_2=1-x_0-x_1-x_3\ge0\). Put \(y=x_0+x_1\in[0,\tfrac12]\) and integrate \(x_0\in[0,y]\) first:
\[
\int_0^y x_0^{\alpha-1}(y-x_0)^{\alpha-1}\,dx_0
 =B(\alpha,\alpha)y^{2\alpha-1}
 =\frac{\Gamma(\alpha)^2}{\Gamma(2\alpha)}y^{2\alpha-1}.
\tag{3.9}
\]
Therefore
\[
d_{YYX}
 =\frac{1}{\Gamma(\alpha)\Gamma(2\alpha)}
 \int_0^{1/2}\int_0^{1/2}
 y^{2\alpha-1}(1-y-x_3)^{\alpha-1}\,dx_3\,dy.
\tag{3.10}
\]
Integrating in \(x_3\) yields
\[
d_{YYX}
 =\frac{1}{\alpha\Gamma(\alpha)\Gamma(2\alpha)}
 \int_0^{1/2}y^{2\alpha-1}
 \bigl[(1-y)^\alpha-(\tfrac12-y)^\alpha\bigr]\,dy.
\tag{3.11}
\]
Since \(\Gamma(2\alpha+1)=2\alpha\Gamma(2\alpha)\), this is
\[
d_{YYX}=\frac{2}{\Gamma(\alpha)\Gamma(2\alpha+1)}(I_1-I_2)
\tag{3.12}
\]
where
\[
I_1:=\int_0^{1/2}y^{2\alpha-1}(1-y)^\alpha\,dy,\qquad
I_2:=\int_0^{1/2}y^{2\alpha-1}(\tfrac12-y)^\alpha\,dy.
\tag{3.13}
\]
The second integral is a scale Beta integral:
\[
I_2=2^{-3\alpha}B(2\alpha,\alpha+1)
   =2^{-3\alpha}\frac{\Gamma(2\alpha)\Gamma(\alpha+1)}
                    {\Gamma(3\alpha+1)}.
\tag{3.14}
\]
For \(I_1\), integrate by parts using
\[
\frac{d}{dy}\bigl(y^{2\alpha}(1-y)^\alpha\bigr)
 =2\alpha y^{2\alpha-1}(1-y)^\alpha
  -\alpha y^{2\alpha}(1-y)^{\alpha-1}.
\]
The boundary term is \(2^{-3\alpha}\) at \(y=\tfrac12\) and \(0\) at \(y=0\) (because \(2\alpha>0\)). Thus, with
\[
J_0:=\int_0^{1/2}y^{2\alpha}(1-y)^{\alpha-1}\,dy,
\tag{3.15}
\]
one has
\[
I_1=\frac12 J_0+\frac{2^{-3\alpha}}{2\alpha}.
\tag{3.16}
\]
Substituting (3.14) and (3.16) into (3.12) and using
\[
d_{XXX}=\frac{J_0}{\Gamma(\alpha)\Gamma(2\alpha+1)}
\tag{3.17}
\]
gives
\[
\begin{aligned}
d_{YYX}
 &=d_{XXX}
   +\frac{2}{\Gamma(\alpha)\Gamma(2\alpha+1)}
    \left[
      \frac{2^{-3\alpha}}{2\alpha}
     -2^{-3\alpha}\frac{\Gamma(2\alpha)\Gamma(\alpha+1)}
                           {\Gamma(3\alpha+1)}
    \right]\\
 &=d_{XXX}
   +\frac{2^{-3\alpha}}{\Gamma(\alpha+1)\Gamma(2\alpha+1)}
   -\frac{2^{-3\alpha}}{\Gamma(3\alpha+1)}\\
 &=d_{XXX}+q_1(\alpha)-q_0(\alpha).
\end{aligned}
\tag{3.18}
\]
Here we used \(\Gamma(\alpha+1)=\alpha\Gamma(\alpha)\) and \(\Gamma(2\alpha+1)=2\alpha\Gamma(2\alpha)\).

#### (d) The \(YXX\)-integral and the partition identity

The four regions in (3.2) partition the simplex \(0\le s_3\le s_2\le s_1\le1\) up to boundaries of measure zero (the kernels are integrable; for non-integer \(\alpha-1\) the diagonal is still of measure zero). Hence
\[
d_{XXX}+d_{YXX}+d_{YYX}+d_{YYY}
=\frac1{\Gamma(\alpha)^3}
 \int_{0\le s_3\le s_2\le s_1\le1}
 (1-s_1)^{\alpha-1}(s_1-s_2)^{\alpha-1}(s_2-s_3)^{\alpha-1}\,ds_3ds_2ds_1.
\tag{3.19}
\]
In gap variables the right side is the full Dirichlet integral over \(x_0+x_1+x_2+x_3=1\) with exponents \((\alpha-1,\alpha-1,\alpha-1,0)\). Formula (3.4) gives
\[
d_{XXX}+d_{YXX}+d_{YYX}+d_{YYY}
 =\frac{1}{\Gamma(3\alpha+1)}.
\tag{3.20}
\]
Using \(d_{YYY}=q_0\) and (3.18), we obtain
\[
d_{YXX}
 =\frac{1}{\Gamma(3\alpha+1)}
  -d_{XXX}-(d_{XXX}+q_1-q_0)-q_0
 =\frac{1}{\Gamma(3\alpha+1)}-2d_{XXX}-q_1.
\tag{3.21}
\]
Equivalently, the four direct weights are
\[
\begin{aligned}
d_{XXX}&=D,\\
d_{YYX}&=D+q_1-q_0,\\
d_{YXX}&=\frac1{\Gamma(3\alpha+1)}-2D-q_1,\\
d_{YYY}&=q_0.
\end{aligned}
\tag{3.22}
\]

### 3.3. The direct and concatenated coefficients

From (1.2) and (3.2), the direct transport satisfies
\[
\begin{aligned}
U_\lambda(1)
={}&I-\kappa\lambda\bigl(u_{X}X+u_{Y}Y\bigr)
  +\kappa^2\lambda^2\bigl(c_{XX}X^2+c_{YY}Y^2+c_{YX}YX\bigr)\\
&-\kappa^3\lambda^3\bigl(
 d_{XXX}X^3+d_{YXX}YX^2+d_{YYX}Y^2X+d_{YYY}Y^3\bigr)
 +O(\lambda^4),
\end{aligned}
\tag{3.23}
\]
where
\[
u_X=\frac{1-2^{-\alpha}}{\Gamma(\alpha+1)},\qquad u_Y=\frac{2^{-\alpha}}{\Gamma(\alpha+1)}.
\tag{3.24}
\]
The second-order direct coefficients are the same Beta integrals as in the archived derivation, valid for every \(\alpha>0\):
\[
c_{YY}=b:=\frac{2^{-2\alpha}}{\Gamma(2\alpha+1)},\qquad
c_{YX}=c_{XX}+b_c-b,\qquad
b_c:=\frac{2^{-2\alpha}}{\Gamma(\alpha+1)^2},
\tag{3.25}
\]
and
\[
c_{XX}-b=A_2(\alpha).
\tag{3.26}
\]
For completeness, (3.25)--(3.26) follow by integrating first over the inner variable:
\[
c_{YY}=\frac{2^{-2\alpha}}{\alpha\Gamma(\alpha)^2}
 \int_0^1(1-v)^{\alpha-1}v^\alpha\,dv=b,
\tag{3.27}
\]
Put
\[
K:=\int_0^{1/2}s^\alpha(1-s)^{\alpha-1}\,ds,\qquad
J:=\int_0^{1/2}t^{\alpha-1}(1-t)^\alpha\,dt,
\]
and
\[
L:=\int_{1/2}^1(1-s)^{\alpha-1}(s-\tfrac12)^\alpha\,ds
 =\alpha\Gamma(\alpha)^2 b.
\]
Then \(c_{XX}=K/(\alpha\Gamma(\alpha)^2)\) and
\(c_{YX}=(J-L)/(\alpha\Gamma(\alpha)^2)\), while
\[
J+K=\frac{\Gamma(\alpha)^2}{2\Gamma(2\alpha)},\qquad
J-K=\frac{2^{-2\alpha}}{\alpha},
\tag{3.28}
\]
which yield \(c_{XX}-b\) equal to (2.4) and \(c_{YX}-b_c=c_{XX}-b\). These calculations require only \(\alpha>0\).

Now expand the concatenated product (1.6). Put \(z=-\kappa\lambda2^{-\alpha}\). Then
\[
E_\alpha(zY)E_\alpha(zX)
 =I+\frac{z}{\Gamma(\alpha+1)}(Y+X)
  +z^2\left[\frac{Y^2+X^2}{\Gamma(2\alpha+1)}
                 +\frac{YX}{\Gamma(\alpha+1)^2}\right]
  +z^3\left[\frac{Y^3+X^3}{\Gamma(3\alpha+1)}
       +\frac{Y^2X+YX^2}{\Gamma(2\alpha+1)\Gamma(\alpha+1)}\right]
  +O(z^4).
\tag{3.29}
\]
Since \(z=-\kappa\lambda2^{-\alpha}\), \(z^2=\kappa^2\lambda^2 2^{-2\alpha}\), and \(z^3=-\kappa^3\lambda^3 2^{-3\alpha}\), this is
\[
\begin{aligned}
U_{\lambda,\mathrm{concat}}
={}&I-\frac{\kappa\lambda2^{-\alpha}}{\Gamma(\alpha+1)}(X+Y)
 +\kappa^2\lambda^2\bigl[b(X^2+Y^2)+b_c\,YX\bigr]\\
&-\kappa^3\lambda^3\Bigl[
 q_0(\alpha)(X^3+Y^3)+q_1(\alpha)(Y^2X+YX^2)\Bigr]
 +O(\lambda^4).
\end{aligned}
\tag{3.30}
\]

### 3.4. Subtraction

Subtract (3.30) from (3.23). The first-order difference is
\[
-\frac{\kappa\lambda}{\Gamma(\alpha+1)}
 \bigl(1-2^{-\alpha}-2^{-\alpha}\bigr)X
 =-\frac{\kappa\lambda}{\Gamma(\alpha+1)}(1-2^{1-\alpha})X.
\tag{3.31}
\]
At second order, using (3.25)--(3.26),
\[
\kappa^2\lambda^2\bigl[(c_{XX}-b)X^2+(c_{YY}-b)Y^2+(c_{YX}-b_c)YX\bigr]
 =\kappa^2\lambda^2 A_2(\alpha)(X^2+YX).
\tag{3.32}
\]
At third order, using (3.22), the coefficients are
\[
\begin{aligned}
X^3 &: d_{XXX}-q_0 =D-q_0=\Delta_0,\\
Y^2X &: d_{YYX}-q_1 =(D+q_1-q_0)-q_1=\Delta_0,\\
YX^2 &: d_{YXX}-q_1 =\frac1{\Gamma(3\alpha+1)}-2D-2q_1=\Delta_1,\\
Y^3 &: d_{YYY}-q_0=0.
\end{aligned}
\tag{3.33}
\]
Multiplying by \((-\kappa)^3=-\kappa^3\) gives precisely the third-order term in (2.11). The remainder estimates follow from the convergent Picard bound (1.3) and absolute convergence of the Mittag--Leffler series. This proves Theorem 2.2.

### 3.5. Proof of Lemma 2.1

The identities in (2.7)--(2.10) are direct evaluations: for \(\alpha=\tfrac12\) the integral in (2.2) is
\[
\int_{1/2}^1 x^{-1/2}(1-x)\,dx
 =\left[2x^{1/2}-\frac23x^{3/2}\right]_{1/2}^{1}
 =\frac43-\frac{5\sqrt2}{6},
\]
and \(\Gamma(\tfrac12)=\sqrt\pi\), \(\Gamma(2)=1\), \(\Gamma(\tfrac52)=\tfrac34\sqrt\pi\), \(\Gamma(4)=6\), \(\Gamma(\tfrac{11}{2})=\tfrac{945}{32}\sqrt\pi\). For \(\alpha=\tfrac32\),
\[
\int_{1/2}^1 x^{1/2}(1-x)^3\,dx
 =\frac{32}{315}-\frac{319\sqrt2}{5040},
\]
and the same Gamma values give (2.9). The signs in (2.10) follow from the exact integer inequalities
\[
512^2=262144>224450=2\cdot335^2,\qquad
2\cdot107^2=22898>16384=128^2.
\]
At \(\alpha=\tfrac12\), \(8<7\sqrt2\) since \(64<98\), while \(\sqrt2<2\); this gives the signs in (2.8).

It remains to prove the sign of \(\Delta_0(\alpha)=\Delta_0\). Put
\[
J_0=\int_0^{1/2}y^{2\alpha}(1-y)^{\alpha-1}\,dy.
\]
By (3.8),
\[
\Gamma(\alpha)\Gamma(2\alpha+1)D(\alpha)=J_0.
\tag{3.34}
\]
On the other hand, using the complete Beta integral and the substitution \(t=1-2y\),
\[
\begin{aligned}
\Gamma(\alpha)\Gamma(2\alpha+1)q_0(\alpha)
 &=2^{-3\alpha}B(\alpha,2\alpha+1)\\
 &=2^{-3\alpha}\int_0^1t^{\alpha-1}(1-t)^{2\alpha}\,dt\\
 &=2^{-3\alpha}\int_0^{1/2}(1-2y)^{\alpha-1}(2y)^{2\alpha}2\,dy\\
 &=2^{1-\alpha}\int_0^{1/2}y^{2\alpha}(1-2y)^{\alpha-1}\,dy.
\end{aligned}
\tag{3.35}
\]
For \(y\in(0,\tfrac12)\), one has \(0<1-2y<1-y<1\).

- If \(\alpha>1\), then \(\alpha-1>0\), so \((1-2y)^{\alpha-1}<(1-y)^{\alpha-1}\), and also \(2^{1-\alpha}<1\). Hence the right side of (3.35) is strictly smaller than \(J_0\), so \(\Delta_0>0\).
- If \(0<\alpha<1\), then \(\alpha-1<0\), so \((1-2y)^{\alpha-1}>(1-y)^{\alpha-1}\), and \(2^{1-\alpha}>1\). Hence the right side of (3.35) is strictly larger than \(J_0\), so \(\Delta_0<0\).

This proves Lemma 2.1. \(\square\)

---

## 4. General time-dependent \(A(t)\): third Picard and Magnus coefficient

The two-step formula is a specialization of a general statement that holds for any matrix-valued \(A:[0,T]\to\mathrm{Mat}_d(\mathbb K)\), bounded measurable (or continuous), and any \(0<\alpha<2\). Introduce the Volterra kernel
\[
K_\alpha(t,s):=\frac{(t-s)^{\alpha-1}}{\Gamma(\alpha)}\,\mathbf 1_{\{s<t\}}.
\tag{4.1}
\]
Let \(U_\lambda(t)\) solve (1.1) with \(A\) replaced by \(\lambda A\), with the same initial convention as above. Then
\[
U_\lambda(t)=I+\lambda V_1(t)+\lambda^2V_2(t)+\lambda^3V_3(t)+O(\lambda^4),
\tag{4.2}
\]
where
\[
\begin{aligned}
V_1(t)&=-\kappa\int_0^t K_\alpha(t,s_1)A(s_1)\,ds_1,\\
V_2(t)&=\kappa^2\int_{0\le s_2\le s_1\le t}
 K_\alpha(t,s_1)K_\alpha(s_1,s_2)A(s_1)A(s_2)\,ds_2ds_1,\\
V_3(t)&=-\kappa^3\int_{0\le s_3\le s_2\le s_1\le t}
 K_\alpha(t,s_1)K_\alpha(s_1,s_2)K_\alpha(s_2,s_3)
 A(s_1)A(s_2)A(s_3)\,ds_3ds_2ds_1.
\end{aligned}
\tag{4.3}
\]
For fixed \(t>0\) and sufficiently small \(\lambda\), \(U_\lambda(t)\) lies in a neighborhood of \(I\), so its principal matrix logarithm exists and is analytic in \(\lambda\). Writing
\[
\log U_\lambda(t)=\lambda\Omega_1(t)+\lambda^2\Omega_2(t)+\lambda^3\Omega_3(t)+O(\lambda^4),
\tag{4.4}
\]
the formal identity \(\log(I+W)=W-\tfrac12W^2+\tfrac13W^3-\cdots\) gives the complete degree-three Magnus coefficients
\[
\boxed{
\Omega_1=V_1,\qquad
\Omega_2=V_2-\frac12 V_1^2,\qquad
\Omega_3=V_3-\frac12(V_1V_2+V_2V_1)+\frac13V_1^3,
}
\tag{4.5}
\]
with all \(V_j\) evaluated at the same time \(t\). This is the complete third-order Picard/Magnus term for general time-dependent \(A(t)\). Unlike the classical \(\alpha=1\) Magnus expansion, the fractional kernel \(K_\alpha(t,s)\) does not reduce \(\Omega_2\) and \(\Omega_3\) to pure nested commutators; the algebraic products \(V_1^2,V_1V_2,V_2V_1,V_1^3\) remain in (4.5). For the two-step coefficient \(A_1(t)\) and \(t=1\), the evaluations (3.22) give the exact constants in Theorem 2.2.

---

## 5. Exact first infinitesimal time-dependent gauge defect

A connection coefficient transforms under a frame change \(e'(t)=e(t)g(t)\) by
\[
A^g(t)=g(t)^{-1}A(t)g(t)+g(t)^{-1}\dot g(t).
\tag{5.1}
\]
For ordinary parallel transport (\(\alpha=1\)) one has \(U_{A^g}(t)=g(t)^{-1}U_A(t)g(0)\). We now compute the exact first variation of the Caputo transport under a time-dependent gauge family and exhibit its defect.

Let \(h:[0,T]\to\mathrm{Mat}_d(\mathbb K)\) be \(C^1\) with \(h(0)=0\), and put
\[
g_s(t):=e^{s h(t)},\qquad
A_s(t):=g_s(t)^{-1}A(t)g_s(t)+g_s(t)^{-1}\partial_t g_s(t),
\tag{5.2}
\]
for \(s\in\mathbb R\). Let \(U_s(t)\) be the Caputo transport associated with \(A_s\) (for \(1<\alpha<2\), with zero initial derivative). Differentiating at \(s=0\), we have
\[
B(t):=\left.\partial_s A_s(t)\right|_{s=0}
 =h'(t)+[A(t),h(t)],\qquad [A,h]:=Ah-hA.
\tag{5.3}
\]
Let
\[
(\mathcal V_A\varphi)(t):=-\frac{\kappa}{\Gamma(\alpha)}
 \int_0^t(t-s)^{\alpha-1}A(s)\varphi(s)\,ds.
\tag{5.4}
\]
Then (1.1) reads \(U_A=I+\mathcal V_A U_A\). Differentiating the equation for \(U_s\) at \(s=0\), with forcing \(f(t):=-\kappa I_{0+}^\alpha(BU_A)(t)\), gives
\[
\dot U(t):=\left.\partial_s U_s(t)\right|_{s=0}
 =\mathcal V_A\dot U(t)+f(t).
\tag{5.5}
\]
Since \(\mathcal V_A\) is a convergent Volterra operator on \(C([0,T];\mathrm{Mat}_d(\mathbb K))\), (5.5) has the unique solution
\[
\boxed{
\dot U(t)=\sum_{m=0}^{\infty}\mathcal V_A^m f(t),
\qquad
f(t)=-\frac{\kappa}{\Gamma(\alpha)}
 \int_0^t(t-s)^{\alpha-1}B(s)U_A(s)\,ds,
}
\tag{5.6}
\]
with \(B=h'+[A,h]\). The physical gauge covariance prediction is
\(U_{A_s}(t)=g_s(t)^{-1}U_A(t)g_s(0)\), whose derivative at \(s=0\) is \(-h(t)U_A(t)\) (because \(h(0)=0\)). Hence the exact infinitesimal gauge defect is
\[
\boxed{
\mathcal G_{A,h}(t):=\dot U(t)+h(t)U_A(t).
}
\tag{5.7}
\]
Formula (5.6)--(5.7) is exact for general \(A,h\).

A simple nonvanishing asymptotic follows when \(A(t)\equiv A_0\) is constant and \(1<\alpha<2\). Take \(h(t)=tZ\) with any \(Z\in\mathrm{Mat}_d(\mathbb K)\), \(Z\ne0\). Then \(B(t)=Z+t[A_0,Z]\), and \(U_{A_0}(t)=I+O(t^\alpha)\) by (1.4). Consequently
\[
f(t)=-\frac{\kappa}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}
 \bigl(Z+O(s)\bigr)\,ds
 =-\frac{\kappa Z}{\Gamma(\alpha+1)}t^\alpha+O(t^{\alpha+1}).
\tag{5.8}
\]
Every term \(\mathcal V_A^m f\) with \(m\ge1\) is \(O(t^{2\alpha})\), and \(2\alpha>\alpha+1\) for \(\alpha>1\); hence
\[
\dot U(t)=-\frac{\kappa Z}{\Gamma(\alpha+1)}t^\alpha+O(t^{\alpha+1}).
\tag{5.9}
\]
Therefore
\[
\mathcal G_{A,h}(t)
 =tZ-\frac{\kappa Z}{\Gamma(\alpha+1)}t^\alpha+O(t^{\alpha+1}).
\tag{5.10}
\]
For every \(Z\ne0\), the leading term \(tZ\) is nonzero for small \(t>0\); thus the Caputo transport with zero initial derivative is not even infinitesimally gauge covariant under a generic time-dependent gauge. At \(A=0\) this is consistent with the archived finite gauge obstruction (there \(U_s=E_\alpha(-\kappa s Zt^\alpha)\)). We do not duplicate that archived finite calculation; (5.6)--(5.7) provide its exact linear response in the presence of nonzero \(A\).

---

## 6. Scope, sharpness, and limitations

1. **Order range.** The algebraic third-order coefficient formulas (2.11) and (3.22) hold for every \(\alpha>0\) for which the Caputo Volterra equation (1.1) is considered, hence in particular for \(0<\alpha<1\) and \(1<\alpha<2\). For \(1<\alpha<2\) the displayed solutions use the zero initial derivative \(U'(0)=0\); for \(0<\alpha<1\) no derivative datum is required. At \(\alpha=1\) all defect coefficients vanish and the ordinary classical transport is recovered; for instance \(\Delta_0(1)=0\) because the inequality proving its sign is an equality at \(\alpha=1\).
2. **Nonvanishing third order.** By Lemma 2.1 and Corollary 2.3, the degree-three coefficient does not vanish identically at any \(\alpha\in(0,2)\setminus\{1\}\). The witness \(Y=0,\ X^3\ne0\) isolates \(-\kappa^3\Delta_0X^3\). The pair \(X=E_{11},Y=E_{21}\) at \(\alpha=\tfrac32\) gives two independent matrix entries in the cubic coefficient.
3. **Not a claim about nonzero \(U'(0)\).** For \(1<\alpha<2\) the value \(U'(0)\) is additional initial data not supplied canonically by a connection. Our theorem is stated for the standard zero-slope problem already identified in the archived open points; classifying \(\alpha\)-dependent choices of \(U'(0)\) or their effect on cocycles/gauge covariance is outside this note.
4. **General time-dependent \(A(t)\).** Formula (4.5) is an exact formal degree-three Magnus expansion. It is not asserted to reduce to finitely many commutators, and the Volterra products in (4.5) are retained. The two-step model is the explicit exact evaluation used to produce constant-symbol formulas and matrix witnesses.
5. **Numerics.** The deterministic script `verify.py` checks exact symbolic constants, high-precision quadrature identities over a grid in \((1,2)\), the matrix algebra, and an independent graded-mesh product-integration solver for the Volterra equation. Numerical evidence corroborates the analytic proof and does not replace it.
