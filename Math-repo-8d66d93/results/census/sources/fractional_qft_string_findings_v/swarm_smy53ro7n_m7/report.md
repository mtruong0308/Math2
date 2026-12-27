# Exact zeta determinants, multiplicative anomaly and Weyl scaling of the GJMS operators $P_2$, $P_4$ and the fractional spectral Laplacian on $\mathbb{CP}^2$

**Swarm `smy53ro7n`, member `m7`, direction `d2` (target Q7).**

**Status.** Complete proofs of all numbered results below (Lemmas 1–2, Corollary 2, Proposition 3, Theorems 1–5), with deterministic numerical verification in `verify.py` (saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`, 67 checks). All classical and archived inputs are separated in §8 and detailed in `sources.md`. No literature-priority claim is made.

---

## 0. Summary of results

Let $(\mathbb{CP}^2,g)$ be the complex projective plane with the Fubini–Study metric normalized to have holomorphic sectional curvature $4$. Thus $\dim_{\mathbb R}\mathbb{CP}^2=4$, $\operatorname{Vol}(\mathbb{CP}^2,g)=\pi^2/2$, $\operatorname{Ric}=6g$ and scalar curvature $R=24$. Let $A=-\Delta_g\ge 0$ be the positive scalar Laplace–Beltrami operator. Its eigenvalues and multiplicities are

$$
\lambda_m=4(m^2-1),\qquad d_m=m^3,\qquad m=1,2,\dots,
\tag{0.1}
$$

so that the zero eigenvalue occurs for $m=1$ with multiplicity one (the constant functions).

Let $P_2$ and $P_4$ be the Branson–GJMS conformal Laplacian and Paneitz operator. On any Einstein four-manifold $P_2=A+\frac R6$ and $P_4=A\circ P_2$; on $\mathbb{CP}^2$, where $R=24$,

$$
P_2=A+4,\qquad P_4=A(A+4).
\tag{0.2}
$$

Consequently, with the same multiplicities $m^3$,

$$
\operatorname{spec}(P_2):\quad 4m^2,\quad m\ge1;
\qquad
\operatorname{spec}(P_4):\quad 16m^2(m^2-1),\quad m\ge1,
\tag{0.3}
$$

and $P_4$ has the same one-dimensional kernel as $A$, while $P_2>0$ has no zero mode. For $r>0$ let $A^r$ denote the spectral fractional Laplacian (eigenvalues $\lambda_m^r$, $m\ge2$).

Write primed zeta functions and determinants for the nonzero spectrum. The main results are:

1. **Exact meromorphic zeta functions.** With $(s)_k=\Gamma(s+k)/\Gamma(s)$ the Pochhammer symbol,

   $$
   \zeta_A(s)=4^{-s}\sum_{k=0}^{\infty}\frac{(s)_k}{k!}\Big[\zeta_R(2s+2k-3)-1\Big],
   \tag{0.4}
   $$

   $$
   \zeta_{P_4}(s)=16^{-s}\sum_{k=0}^{\infty}\frac{(s)_k}{k!}\Big[\zeta_R(4s+2k-3)-1\Big],
   \qquad
   \zeta_{P_2}(s)=4^{-s}\zeta_R(2s-3).
   \tag{0.5}
   $$

   The right-hand sides converge locally uniformly away from their poles and give the meromorphic continuations. The zeros of $(s)_k$ cancel all non-positive-integer poles; $\zeta_A$ has only the simple poles $s=2,1$, with residues $1/32,1/8$; $\zeta_{P_2}$ has only the simple pole $s=2$, residue $1/32$; $\zeta_{P_4}$ has simple poles at $s=1,1/2$ with residues $1/64,1/32$, and further simple poles at $s=-\frac12,-\frac32,\dots$. All three are regular at $s=0$.

2. **Values and derivatives at zero.** In terms of Riemann zeta values,

   $$
   \zeta_A(0)=-\frac{89}{120},\qquad
   \zeta_{P_2}(0)=\frac{1}{120},\qquad
   \zeta_{P_4}(0)=-\frac{13}{15},
   \tag{0.6}
   $$

   $$
   \zeta_A'(0)=2\zeta_R'(-3)+6\zeta_R'(-1)+\frac{149}{60}\log 2-\frac23,
   \tag{0.7}
   $$

   $$
   \zeta_{P_2}'(0)=2\zeta_R'(-3)-\frac{1}{60}\log 2,
   \tag{0.8}
   $$

   $$
   \zeta_{P_4}'(0)=4\zeta_R'(-3)+6\zeta_R'(-1)+\frac{67}{15}\log 2-\frac{19}{24}.
   \tag{0.9}
   $$

   Also $\zeta_{P_4}(2)=1/4096$ and $\zeta_A(-1)=-241/630$.

3. **Exact zeta determinants.** Let $\mathcal A=1.2824271291\ldots$ be the Glaisher–Kinkelin constant, so that $\zeta_R'(-1)=\frac1{12}-\log\mathcal A$. Then

   $$
   \log\det{}'A=-2\zeta_R'(-3)+6\log\mathcal A-\frac{149}{60}\log 2+\frac16,
   \tag{0.10}
   $$

   $$
   \det P_2=2^{1/60}e^{-2\zeta_R'(-3)},
   \tag{0.11}
   $$

   $$
   \log\det{}'P_4=-4\zeta_R'(-3)+6\log\mathcal A-\frac{67}{15}\log 2+\frac{7}{24}.
   \tag{0.12}
   $$

   Numerically,
   $$
   \det{}'A=0.929713204886555\ldots,\qquad
   \det P_2=1.000795616628917\ldots,\qquad
   \det{}'P_4=0.263585316120499\ldots.
   \tag{0.13}
   $$

4. **Multiplicative anomaly of $P_4=A\,P_2$.** The zeta determinants are not multiplicative for this factorization:

   $$
   \frac{\det{}'P_4}{\det{}'A\cdot\det P_2}=\frac{e^{1/8}}{4}
   =0.283287113266706\ldots,
   \qquad
   \log(\text{anomaly})=\frac18-2\log 2.
   \tag{0.14}
   $$

5. **Comparison with the spectral square $A^2$.** Both $P_4$ and $A^2$ have order $4$ and the same principal symbol, but

   $$
   \frac{\det{}'P_4}{\det{}'A^2}
   =\sqrt{2}\,e^{-1/24}\mathcal A^{-6}
   =0.304946191701530\ldots.
   \tag{0.15}
   $$

6. **Constant-Weyl scaling anomaly.** Under a constant rescaling $g\mapsto c^2g$ ($c>0$), the eigenvalues of an operator of order $2q$ scale by $c^{-2q}$, and $\det'$ scales by $c^{-2q\zeta(0)}$. The exact exponents are

   $$
   \det{}'A_c=c^{89/60}\det{}'A,\qquad
   \det P_{2,c}=c^{-1/60}\det P_2,
   $$
   $$
   \det{}'P_{4,c}=c^{52/15}\det{}'P_4,\qquad
   \det{}'A^2_c=c^{89/30}\det{}'A^2.
   \tag{0.16}
   $$

   Hence the multiplicative anomaly (0.14) scales as $c^{2}$, while the ratio (0.15) scales as $c^{1/2}$; the zeta-value anomaly mismatch is
   $\zeta_{P_4}(0)-\zeta_{A^2}(0)=-\frac18$ and
   $\zeta_{P_4}(0)-\zeta_A(0)-\zeta_{P_2}(0)=-\frac{2}{15}$.

7. **Fractional spectral Laplacian.** For every $r>0$,

   $$
   \zeta_{A^r}(s)=\zeta_A(rs),\qquad
   \zeta_{A^r}(0)=-\frac{89}{120},\qquad
   \zeta_{A^r}'(0)=r\zeta_A'(0),\qquad
   \det{}'A^r=(\det{}'A)^r.
   \tag{0.17}
   $$

   In particular the exact spectral fractional determinant at $r=\frac12$ is
   $$
   \det{}'A^{1/2}
   =\mathcal A^3\,2^{-149/120}\,e^{1/12-\zeta_R'(-3)},
   \tag{0.18}
   $$
   and $\det{}'A^{1/2}$ has constant-Weyl scaling exponent $89/120$.

8. **Heat-kernel consistency.** For $A$ the standard heat coefficients are $a_0=1/32$, $a_2=1/8$, $a_4=31/120$, and indeed $\zeta_A(0)=a_4-\dim\ker A=-89/120$; for $P_2=A+4$ one has $a_2(P_2)=0$, $a_4(P_2)=1/120=\zeta_{P_2}(0)$. All these agree independently with the series evaluations.

---

## 1. Geometry, spectra and the GJMS operators

Let $(\mathbb{CP}^2,g)$ be the Fubini–Study manifold with holomorphic sectional curvature $4$. In this normalization (the one in which the scalar Laplace spectrum is (1.2) below) one has

$$
\dim_{\mathbb R}\mathbb{CP}^2=4,\qquad
\operatorname{Vol}(\mathbb{CP}^2,g)=\frac{\pi^2}{2},\qquad
\operatorname{Ric}=6g,\qquad R=24.
\tag{1.1}
$$

The volume and scalar curvature follow from the standard normalization (holomorphic sectional curvature $4$): for $\mathbb{CP}^n$ one has $V_0=\pi^n/n!$ and scalar curvature $s_0=4n(n+1)$; for $n=2$ this gives $\pi^2/2$ and $24$. The same normalization is recorded, for example, in [N2] (and in [N1] after converting $\Lambda=6$, where $V=18\pi^2/\Lambda^2=\pi^2/2$).

The scalar Laplace–Beltrami operator $A=-\Delta_g\ge0$ has spectrum (0.1); this is the Ikeda–Taniguchi spectrum [I1], quoted for $\mathbb{CP}^2$ in [N1, eq. (3.3)] (with $\Lambda=6$ their $(2\Lambda/3)n(n+2)=4n(n+2)$ and degeneracy $(n+1)^3$, i.e. $m=n+1$ below). We write it with $m=k+1\ge1$:

$$
A\,1=0,\qquad
A\phi_m=4(m^2-1)\phi_m,\qquad
d_m=m^3,\qquad m\ge1.
\tag{1.2}
$$

Two cheap consistency checks will be used later:
* the counting function is $N(\Lambda_M)=\sum_{m=1}^{M}m^3=\big(\frac{M(M+1)}2\big)^2$, and $\Lambda_M=4(M^2-1)\sim4M^2$, so $N(\Lambda)\sim \Lambda^2/64$, in agreement with Weyl's law $\operatorname{Vol}/(32\pi^2)=\frac{\pi^2/2}{32\pi^2}=\frac1{64}$;
* the Weyl law fixes the volume used in (1.1), so there is no hidden normalization ambiguity.

On a $d$-dimensional Einstein manifold with $\operatorname{Ric}=(d-1)\lambda g$, the GJMS operators factor as ([C1, eq. (1.2)]; see also [G1], [B1], [N3])

$$
P_{2k}=\prod_{j=1}^{k}\left(A+\frac{(d+2j-2)(d-2j)}{4}\,\lambda\right),
\qquad A=-\Delta\ge0.
\tag{1.3}
$$

For $d=4$ and $k=1,2$ this gives, using $R=4(d-1)\lambda=12\lambda$,
$$
P_2=A+2\lambda=A+\frac{R}{6},\qquad
P_4=A(A+2\lambda)=A\left(A+\frac{R}{6}\right)=A\circ P_2.
\tag{1.3'}
$$

Equivalently, the dimension-four Paneitz formula reduces on an Einstein manifold to $P_4=A(A+R/6)$. On $\mathbb{CP}^2$ we have $\operatorname{Ric}=6g$, hence $3\lambda=6$ and $\lambda=2$, so $2\lambda=4$. (The same formula gives $P_4=A(A+2)$ on the unit round $S^4$ where $R=12$, i.e. $\lambda=1$, in agreement with the archived computation [A1].) Substituting $R=24$ gives (0.2). Since $A$ has spectrum (1.2) and $A+4$ has eigenvalue $4m^2$ on the $m$-th eigenspace, (0.3) follows immediately:

$$
P_2\phi_m=4m^2\phi_m,\qquad
P_4\phi_m=16m^2(m^2-1)\phi_m,\qquad d_m=m^3.
\tag{1.4}
$$

In particular $\ker A=\ker P_4=\mathbb R\cdot1$ and $\ker P_2=0$.

---

## 2. Exact zeta representations and meromorphic continuation

Let the primed zeta functions be

$$
\zeta_A(s)=\sum_{m=2}^{\infty}m^3\big[4(m^2-1)\big]^{-s},\qquad
\zeta_{P_4}(s)=\sum_{m=2}^{\infty}m^3\big[16m^2(m^2-1)\big]^{-s},
\tag{2.1}
$$

convergent for $\operatorname{Re}s>2$ and $\operatorname{Re}s>1$, respectively, and

$$
\zeta_{P_2}(s)=\sum_{m=1}^{\infty}m^3(4m^2)^{-s}
=4^{-s}\zeta_R(2s-3),
\tag{2.2}
$$

convergent for $\operatorname{Re}s>2$.

### Lemma 1 (Hurwitz-type expansion)

For $\operatorname{Re}s>2$,

$$
\zeta_A(s)=4^{-s}\sum_{k=0}^{\infty}p_k(s)\big[\zeta_R(2s+2k-3)-1\big],
\qquad p_k(s):=\frac{(s)_k}{k!},
\tag{2.3}
$$

and for $\operatorname{Re}s>1$,

$$
\zeta_{P_4}(s)=16^{-s}\sum_{k=0}^{\infty}p_k(s)\big[\zeta_R(4s+2k-3)-1\big].
\tag{2.4}
$$

The series converge locally uniformly on compact subsets of $\mathbb C$ avoiding the poles of the individual terms and hence analytically continue the zeta functions to meromorphic functions on $\mathbb C$.

**Proof.** For $m\ge2$ and $|u|<1$,

$$
(1-u)^{-s}=\sum_{k=0}^{\infty}\frac{(s)_k}{k!}u^k,
\qquad u=m^{-2},
\tag{2.5}
$$

with absolute convergence. For $\operatorname{Re}s>2$, the sum over $m$ of the absolute values is finite, so we may interchange the sums:

$$
\sum_{m=2}^{\infty}m^{3-2s}(1-m^{-2})^{-s}
=\sum_{k=0}^{\infty}\frac{(s)_k}{k!}\sum_{m=2}^{\infty}m^{3-2s-2k}.
$$

The inner sum is $\zeta_R(2s+2k-3)-1$ (for $k=0,1$ initially at $\operatorname{Re}s$ large, and by analytic continuation in general). This gives (2.3). For (2.4), write

$$
m^3[16m^2(m^2-1)]^{-s}=16^{-s}m^{3-4s}(1-m^{-2})^{-s}
=16^{-s}\sum_{k=0}^{\infty}p_k(s)m^{3-4s-2k},
$$

and sum over $m\ge2$; absolute convergence holds for $\operatorname{Re}s>1$. The local uniform convergence of the resulting $k$-series follows from the standard bound $|p_k(s)|\le C_K k^{\max(\operatorname{Re}s,0)-1}$ on compact $s$-sets $K$ (and decay $p_k(s)=O(1/k)$ for fixed $s$ near a negative integer, with exact vanishing when $s\in\{0,-1,\dots,-k+1\}$) together with $|\zeta_R(w)-1|\le C\,2^{-\operatorname{Re}w}$ for $\operatorname{Re}w\ge2$. Therefore the right-hand sides are meromorphic, with possible poles only at $2s+2k-3=1$ or $4s+2k-3=1$. Analytic continuation is unique. $\square$

### Corollary 2 (poles and residues)

(i) $\zeta_A$ has only the simple poles $s=2,1$, with

$$
\operatorname*{Res}_{s=2}\zeta_A=\frac{1}{4^2}\cdot\frac12=\frac1{32},
\qquad
\operatorname*{Res}_{s=1}\zeta_A=\frac{1}{4}\cdot1\cdot\frac12=\frac18.
\tag{2.6}
$$

(ii) $\zeta_{P_2}$ has only the simple pole $s=2$ with residue $\frac{1}{4^2}\cdot\frac12=\frac1{32}$.

(iii) $\zeta_{P_4}$ has simple poles at $s=1$ with residue $\frac1{16}\cdot\frac14=\frac1{64}$ and at $s=\frac12$ with residue $\frac14\cdot\frac12\cdot\frac14=\frac1{32}$; it has further simple poles at $s=1-\frac k2$ for odd $k\ge3$, i.e. $s=-\frac12,-\frac32,\dots$.

**Proof.** (i) Terms $k=0,1$ give the poles at $s=2,1$. For $k\ge2$ the possible pole is at $s=2-k=-(k-2)$; since $(s)_k$ contains the factor $s+k-2$, $p_k$ vanishes there, cancelling the simple pole of $\zeta_R(2s+2k-3)$. (ii) Immediate from (2.2). (iii) Terms $k=0,1$ give $s=1,\frac12$; the possible pole $s=1-\frac k2$ is cancelled for even $k\ge2$ because $s=0,-1,\dots$ makes $(s)_k=0$, while for odd $k\ge3$ the coefficient $p_k(1-k/2)\ne0$, so the pole survives. $\square$

In particular all three zeta functions are regular at $s=0$.

---

## 3. Values and derivatives at $s=0$

We first evaluate the common tail that appears in both expansions.

### Lemma 2 (tail sum)

Define the convergent series

$$
T:=\sum_{k=3}^{\infty}\frac{\zeta_R(2k-3)-1}{k}.
\tag{3.1}
$$

Then
$$
T=6\zeta_R'(-1)+\log 2+\frac23-\frac{\gamma}{2},
\tag{3.2}
$$
where $\gamma$ is the Euler–Mascheroni constant.

**Proof.** Expanding $\zeta_R(2k-3)-1=\sum_{m=2}^{\infty}m^{3-2k}$ and interchanging the absolutely convergent nonnegative sums,

$$
T=\sum_{m=2}^{\infty}m^3\sum_{k=3}^{\infty}\frac{m^{-2k}}{k}
=-\sum_{m=2}^{\infty}m^3\left[\log\left(1-\frac1{m^2}\right)+\frac1{m^2}+\frac1{2m^4}\right].
\tag{3.3}
$$

Put $S_M=\sum_{m=2}^{M}m^3\log(1-m^{-2})$. Collecting coefficients in
$\log(1-m^{-2})=\log(m-1)+\log(m+1)-2\log m$ gives the exact telescoping identity

$$
S_M=6\sum_{j=1}^{M-1}j\log j-\log2+\big((M-1)^3-2M^3\big)\log M+M^3\log(M+1).
\tag{3.4}
$$

Indeed, the coefficient of $\log j$ is $(j+1)^3+(j-1)^3-2j^3=6j$ for $3\le j\le M-1$, while for $j=2$ the second boundary term is absent and the coefficient is $3^3-2\cdot2^3=11=6\cdot2-1$, producing the single $-\log2$.

Now use the identity $\sum_{j=1}^{M-1}j\log j=\zeta_H'(-1,M)-\zeta_R'(-1)$ (differentiating the standard Hurwitz relation $\sum_{j=1}^{M-1}j^{-s}=\zeta_R(s)-\zeta_H(s,M)$ at $s=-1$) and the Euler–Maclaurin expansion

$$
\zeta_H'(-1,M)=\frac12M^2\log M-\frac14M^2-\frac12M\log M
+\frac1{12}\log M+\frac1{12}+O(M^{-2}).
\tag{3.5}
$$

Moreover $M^3\log(M+1)=M^3\log M+M^2-\frac M2+\frac13+O(M^{-1})$. Substituting into (3.4) yields

$$
S_M=-\frac{M^2}{2}-\frac M2-\frac12\log M
+\left(\frac56-6\zeta_R'(-1)-\log2\right)+O(M^{-1}).
\tag{3.6}
$$

On the other hand, with $H_M=\sum_{m=1}^{M}\frac1m$,

$$
\sum_{m=2}^{M}\left(m+\frac1{2m}\right)
=\frac{M^2}{2}+\frac M2+\frac12\log M+\frac{\gamma}{2}-\frac32+o(1).
\tag{3.7}
$$

Combining (3.3), (3.6) and (3.7) gives the limit of the partial sums of (3.3):

$$
T=\frac23+6\zeta_R'(-1)+\log2-\frac{\gamma}{2},
$$

which is (3.2). $\square$

### Theorem 1 (values and derivatives at zero)

The quantities (0.6)–(0.9) hold.

**Proof.**

**I. Value at $s=0$.** In the expansion (2.3) set $F_k^{(A)}(s):=\zeta_R(2s+2k-3)-1$.

* $k=0$: $F_0^{(A)}(0)=\zeta_R(-3)-1=\frac1{120}-1=-\frac{119}{120}$.
* $k=1$: $p_1(s)=s$, so $p_1(0)=0$.
* $k=2$: $p_2(s)=\frac{s(s+1)}{2}$, and $\zeta_R(1+2s)-1=\frac1{2s}+\gamma-1+O(s)$. Hence
  $$
  p_2(s)F_2^{(A)}(s)=\left(\frac s2+\frac{s^2}{2}\right)\left(\frac1{2s}+\gamma-1+O(s)\right)
  =\frac14+O(s).
  $$
* $k\ge3$: $p_k(0)=0$ and $F_k^{(A)}(0)=\zeta_R(2k-3)-1$ is finite and exponentially small in $k$, so these terms tend to $0$. Uniform convergence permits termwise passage to the limit.

Since $4^0=1$,
$$
\zeta_A(0)=-\frac{119}{120}+\frac14=-\frac{89}{120}.
$$
For (2.4) the same computation gives
$$
\zeta_{P_4}(0)=-\frac{119}{120}+\frac18=-\frac{104}{120}=-\frac{13}{15},
$$
because for $k=2$, $p_2(s)[\zeta_R(1+4s)-1]=\left(\frac s2+\frac{s^2}{2}\right)\left(\frac1{4s}+\gamma-1+O(s)\right)=\frac18+O(s)$. Finally $\zeta_{P_2}(0)=4^0\zeta_R(-3)=\frac1{120}$.

**II. Derivative at $s=0$.** Note that $p_k'(0)=\frac1k$ for $k\ge1$.

For $\zeta_A$ we have $\zeta_A(s)=4^{-s}Z_A(s)$ with
$Z_A(s)=\sum_{k\ge0}p_k(s)F_k^{(A)}(s)$, so

$$
\zeta_A'(0)=Z_A'(0)-(\log4)Z_A(0).
\tag{3.8}
$$

Compute $Z_A'(0)$ termwise:
* $k=0$: derivative $2\zeta_R'(-3)$.
* $k=1$: $p_1'(0)F_1^{(A)}(0)=\zeta_R(-1)-1=-\frac1{12}-1=-\frac{13}{12}$.
* $k=2$: from the expansion above,
  $p_2(s)F_2^{(A)}(s)=\frac14+s\big(\frac14+\frac{\gamma-1}{2}\big)+O(s^2)
  =\frac14+s\big(\frac{\gamma}{2}-\frac14\big)+O(s^2)$, so the derivative is $\frac{\gamma}{2}-\frac14$.
* $k\ge3$: $\sum_{k\ge3}p_k'(0)F_k^{(A)}(0)=T$.

Using Lemma 2,

$$
Z_A'(0)=2\zeta_R'(-3)-\frac{13}{12}+\frac{\gamma}{2}-\frac14
+6\zeta_R'(-1)+\log2+\frac23-\frac{\gamma}{2}.
$$

The Euler constant cancels and the rational terms combine to
$-\frac{13}{12}-\frac14+\frac23=-\frac23$. Thus
$Z_A'(0)=2\zeta_R'(-3)+6\zeta_R'(-1)+\log2-\frac23$. Substituting into (3.8) and using $\log4=2\log2$ and $Z_A(0)=-\frac{89}{120}$ gives

$$
\zeta_A'(0)=2\zeta_R'(-3)+6\zeta_R'(-1)+\log2-\frac23+\frac{89}{60}\log2
=2\zeta_R'(-3)+6\zeta_R'(-1)+\frac{149}{60}\log2-\frac23.
$$

For $\zeta_{P_4}$ write $\zeta_{P_4}(s)=16^{-s}Z_P(s)$. The same term-by-term computation gives:
$k=0$: $4\zeta_R'(-3)$; $k=1$: $-\frac{13}{12}$;
$k=2$: from $p_2(s)[\zeta_R(1+4s)-1]=\frac18+s\big(\frac18+\frac{\gamma-1}{2}\big)+O(s^2)
=\frac18+s\big(\frac{\gamma}{2}-\frac38\big)+O(s^2)$, derivative $\frac{\gamma}{2}-\frac38$;
$k\ge3$: $T$. Hence

$$
Z_P'(0)=4\zeta_R'(-3)-\frac{13}{12}+\frac{\gamma}{2}-\frac38
+6\zeta_R'(-1)+\log2+\frac23-\frac{\gamma}{2}
=4\zeta_R'(-3)+6\zeta_R'(-1)+\log2-\frac{19}{24}.
$$

Since $\log16=4\log2$ and $Z_P(0)=-\frac{13}{15}$,

$$
\zeta_{P_4}'(0)=4\zeta_R'(-3)+6\zeta_R'(-1)+\log2-\frac{19}{24}+\frac{52}{15}\log2
=4\zeta_R'(-3)+6\zeta_R'(-1)+\frac{67}{15}\log2-\frac{19}{24}.
$$

Finally, differentiating (2.2) at $0$ gives (0.8). $\square$

### Proposition 3 (two extra special values)

(a) $\zeta_{P_4}(2)=\dfrac{1}{4096}$.

(b) $\zeta_A(-1)=-\dfrac{241}{630}$.

**Proof.** (a) From (0.3),

$$
\zeta_{P_4}(2)=\sum_{m=2}^{\infty}\frac{m^3}{[16m^2(m^2-1)]^2}
=\frac1{256}\sum_{m=2}^{\infty}\frac{1}{m(m^2-1)^2}.
$$

The partial-fraction identity
$\frac{1}{m(m^2-1)^2}=\frac1m-\frac1{2(m-1)}-\frac1{2(m+1)}
+\frac1{4(m-1)^2}-\frac1{4(m+1)^2}$
telescopes upon summing over $m\ge2$ to $\frac1{16}$. Hence $\zeta_{P_4}(2)=\frac1{256\cdot16}=\frac1{4096}$.

(b) Evaluate (2.3) at $s=-1$: $p_k(-1)=0$ for $k\ge2$, but at $k=3$ the function $p_3(s)$ has a simple zero at $s=-1$ while $\zeta_R(2s+3)-1$ has a simple pole there. Explicitly, with $s=-1+\varepsilon$,
$$
p_3(s)=\frac{s(s+1)(s+2)}6=-\frac{\varepsilon}{6}+O(\varepsilon^2),\qquad
\zeta_R(1+2\varepsilon)-1=\frac1{2\varepsilon}+O(1),
$$
so $p_3(s)[\zeta_R(2s+3)-1]\to-\frac1{12}$. The remaining terms are $k=0$: $\zeta_R(-5)-1=-\frac1{252}-1$; $k=1$: $-[\zeta_R(-3)-1]=-(1/120-1)$; all other terms vanish. Therefore

$$
Z_A(-1)=\zeta_R(-5)-\zeta_R(-3)-\frac1{12}
=-\frac1{252}-\frac1{120}-\frac1{12}=-\frac{241}{2520},
$$

and $\zeta_A(-1)=4^{-(-1)}Z_A(-1)=4\cdot(-\frac{241}{2520})=-\frac{241}{630}$. $\square$

---

## 4. Determinants and numerical values

The zeta-regularized determinants are defined by $\det'L=\exp(-\zeta_L'(0))$. Using $\zeta_R'(-1)=\frac1{12}-\log\mathcal A$ in (0.7)–(0.9) gives (0.10)–(0.12):

$$
\log\det{}'A=-2\zeta_R'(-3)-6\Big(\frac1{12}-\log\mathcal A\Big)-\frac{149}{60}\log2+\frac23
=-2\zeta_R'(-3)+6\log\mathcal A-\frac{149}{60}\log2+\frac16,
$$

$$
\log\det P_2=-2\zeta_R'(-3)+\frac1{60}\log2,
\qquad
\log\det{}'P_4=-4\zeta_R'(-3)+6\log\mathcal A-\frac{67}{15}\log2+\frac7{24}.
$$

The values (0.13) and
$\det{}'A^2=(\det{}'A)^2=0.864366643340430\ldots$ follow by high-precision evaluation of the standard constants (checked in `verify.py`).

---

## 5. Heat-kernel consistency

For a Laplace-type operator on a closed four-manifold the heat coefficients are

$$
a_0=\frac{\operatorname{Vol}}{(4\pi)^2},\qquad
a_2=\frac{1}{(4\pi)^2}\int\frac R6\,dV,
\qquad
a_4=\frac{1}{360(4\pi)^2}\int\big(5R^2-2|\operatorname{Ric}|^2+2|\operatorname{Riem}|^2\big)dV.
\tag{5.1}
$$

For $\mathbb{CP}^2$ we have $R=24$, $|\operatorname{Ric}|^2=4\cdot6^2=144$, and since $\mathbb{CP}^2$ is Einstein ($\operatorname{Ric}^\circ=0$), $|\operatorname{Riem}|^2=|W|^2+R^2/6$. Gauss–Bonnet with $\chi(\mathbb{CP}^2)=3$ gives, using $\int E=32\pi^2\chi$ and $E=|W|^2+R^2/6$ for an Einstein four-manifold,

$$
\int\frac{R^2}{6}\,dV=\frac{24^2}{6}\cdot\frac{\pi^2}{2}=48\pi^2,
\qquad
\int |W|^2\,dV=96\pi^2-48\pi^2=48\pi^2,
$$

so the average of $|W|^2$ is $96$ and the average of $|\operatorname{Riem}|^2$ is $96+96=192$. Thus

$$
a_0=\frac{\pi^2/2}{16\pi^2}=\frac1{32},\qquad
a_2=\frac{\pi^2/2}{16\pi^2}\cdot\frac{24}{6}=\frac18,
$$

$$
a_4=\frac{1}{360\cdot16\pi^2}\cdot\frac{\pi^2}{2}\big(5\cdot24^2-2\cdot144+2\cdot192\big)
=\frac{2976}{360\cdot32}=\frac{31}{120}.
\tag{5.2}
$$

The universal heat-coefficient relation for a Laplace-type operator on a closed four-manifold gives $\zeta_A(0)=a_4-\dim\ker A=\frac{31}{120}-1=-\frac{89}{120}$, in independent agreement with (0.6). The residues (2.6) agree with $\operatorname{Res}_{s=2}\zeta_A=a_0/\Gamma(2)=1/32$ and $\operatorname{Res}_{s=1}\zeta_A=a_2/\Gamma(1)=1/8$.

For the shifted operator $P_2=A+4$ one has $K_{P_2}(t)=e^{-4t}K_A(t)$, so the heat coefficients shift as
$a_0'=a_0$,
$a_2'=a_2-4a_0=0$,
$a_4'=a_4-4a_2+\frac{4^2}{2}a_0=\frac{31}{120}-\frac12+\frac14=\frac1{120}$.
Since $\ker P_2=0$, $\zeta_{P_2}(0)=a_4'=\frac1{120}$, again in agreement with (0.6), and the vanishing of $a_2'$ explains the absence of a pole of $\zeta_{P_2}$ at $s=1$.

The value $a_4=31/120$ also agrees with the explicit scalar heat coefficient computed in [N1, eq. (4.11)] at $\mu=0$.

---

## 6. The multiplicative anomaly of $P_4=A\,P_2$

### Theorem 2

The zeta determinants of $A$ and $P_2$ are not multiplicative for the factorization $P_4=A\,P_2$; the multiplicative anomaly is

$$
\mathcal A_{\rm mult}:=\frac{\det{}'P_4}{\det{}'A\cdot\det P_2}
=\frac{e^{1/8}}{4},
\qquad
\log\mathcal A_{\rm mult}=\frac18-2\log2.
\tag{6.1}
$$

**Proof.** Using (0.10)–(0.12),

$$
\begin{aligned}
\log\det{}'A+\log\det P_2
&=\left(-2\zeta_R'(-3)+6\log\mathcal A-\frac{149}{60}\log2+\frac16\right)
  +\left(-2\zeta_R'(-3)+\frac1{60}\log2\right)\\
&=-4\zeta_R'(-3)+6\log\mathcal A-\frac{148}{60}\log2+\frac16\\
&=-4\zeta_R'(-3)+6\log\mathcal A-\frac{37}{15}\log2+\frac16.
\end{aligned}
$$

Subtracting this from (0.12),

$$
\log\mathcal A_{\rm mult}
=\left(-\frac{67}{15}+\frac{37}{15}\right)\log2+\left(\frac7{24}-\frac16\right)
=-2\log2+\frac18.
$$

Exponentiating gives (6.1). $\square$

---

## 7. Comparison with $A^2$, Weyl scaling, and the fractional spectral Laplacian

### Theorem 3 (ratio to the spectral square)

$$
\frac{\det{}'P_4}{\det{}'A^2}
=\sqrt2\,e^{-1/24}\mathcal A^{-6}.
\tag{7.1}
$$

**Proof.** Since $\det{}'A^2=(\det{}'A)^2$, using (0.10) and (0.12),

$$
\log\frac{\det{}'P_4}{\det{}'A^2}
=\log\det{}'P_4-2\log\det{}'A
$$
$$
=\big[-4\zeta_R'(-3)+6\log\mathcal A-\frac{67}{15}\log2+\frac7{24}\big]
-2\big[-2\zeta_R'(-3)+6\log\mathcal A-\frac{149}{60}\log2+\frac16\big]
$$
$$
=\left(-\frac{67}{15}+\frac{149}{30}\right)\log2-6\log\mathcal A+\left(\frac7{24}-\frac13\right)
=\frac12\log2-6\log\mathcal A-\frac1{24}.
$$

Exponentiating gives (7.1). $\square$

Note that $P_4$ and $A^2$ have the same order and the same principal symbol $|p|^4$, so this nonzero ratio is a genuine multiplicative-anomaly/global-spectral effect; it is not fixed by local leading symbols.

### Theorem 4 (constant-Weyl scaling)

Let $g_c=c^2g$, $c>0$. Then:

* for $A$ (order $2$), $\zeta_{A_c}(s)=c^{2s}\zeta_A(s)$, hence
  $\det{}'A_c=c^{-2\zeta_A(0)}\det{}'A=c^{89/60}\det{}'A$;
* for $P_2$ (order $2$), $\det P_{2,c}=c^{-2\zeta_{P_2}(0)}\det P_2=c^{-1/60}\det P_2$;
* for $P_4$ (order $4$), $\det{}'P_{4,c}=c^{-4\zeta_{P_4}(0)}\det{}'P_4=c^{52/15}\det{}'P_4$;
* for $A^2$ (order $4$), $\det{}'A^2_c=c^{-4\zeta_A(0)}\det{}'A^2=c^{89/30}\det{}'A^2$.

Consequently:
$$
\frac{\det{}'P_{4,c}}{\det{}'A^2_c}=c^{1/2}\frac{\det{}'P_4}{\det{}'A^2},
\qquad
\mathcal A_{\rm mult}(c^2g)=c^{2}\mathcal A_{\rm mult}(g).
\tag{7.2}
$$

**Proof.** Under $g\mapsto c^2g$, a Laplace-type operator of order $2q$ has eigenvalues multiplied by $c^{-2q}$, so its zeta function transforms as $\zeta_{L_c}(s)=c^{2qs}\zeta_L(s)$. Evaluating at $s=0$ and differentiating gives
$\zeta_{L_c}(0)=\zeta_L(0)$ and $\zeta_{L_c}'(0)=\zeta_L'(0)+2q\log c\,\zeta_L(0)$, hence $\det'L_c=c^{-2q\zeta_L(0)}\det'L$. Inserting the values (0.6) gives the four exponents. The two scaling laws in (7.2) follow from the exponent differences
$52/15-89/30=1/2$ and
$\frac{52}{15}-\frac{89}{60}+\frac{1}{60}=2$. $\square$

Equivalently, the zeta-value anomaly mismatches are
$\zeta_{P_4}(0)-\zeta_{A^2}(0)=-\frac18$ and
$\zeta_{P_4}(0)-\zeta_A(0)-\zeta_{P_2}(0)=-\frac{2}{15}$.

### Theorem 5 (fractional spectral Laplacian)

For every real $r>0$, the spectral fractional Laplacian $A^r$ (nonzero eigenvalues $\lambda_m^r$, $m\ge2$) has

$$
\zeta_{A^r}(s)=\zeta_A(rs),
\qquad
\zeta_{A^r}(0)=-\frac{89}{120},
\qquad
\zeta_{A^r}'(0)=r\zeta_A'(0),
\qquad
\det{}'A^r=(\det{}'A)^r.
\tag{7.3}
$$

Its poles are at $s=2/r$ (residue $1/(32r)$) and $s=1/r$ (residue $1/(8r)$). Under a constant Weyl rescaling $g\mapsto c^2g$ it scales as

$$
\det{}'A^r\longmapsto c^{89r/60}\det{}'A^r.
\tag{7.4}
$$

In particular, at $r=\frac12$,

$$
\det{}'A^{1/2}=\mathcal A^3\,2^{-149/120}\,e^{1/12-\zeta_R'(-3)},
\tag{7.5}
$$

with scaling exponent $89/120$.

**Proof.** $A^r$ has eigenvalues $\lambda_m^r$, hence
$\zeta_{A^r}(s)=\sum_{m\ge2}(\lambda_m^r)^{-s}=\zeta_A(rs)$; evaluating at $s=0$ and using the chain rule gives the stated value and derivative, and $\det'=\exp(-\zeta')$ gives the determinant. Poles and residues follow by scaling $s\mapsto rs$. Under $c^2g$, eigenvalues of $A$ scale by $c^{-2}$, so eigenvalues of $A^r$ scale by $c^{-2r}$ and the determinant scales by $c^{-2r\zeta_{A^r}(0)}=c^{89r/60}$. $\square$

---

## 8. Imported inputs, new content, and scope

### Imported classical inputs

* Fubini–Study normalization for $\mathbb{CP}^2$: holomorphic sectional curvature $4$, volume $\pi^2/2$, $\operatorname{Ric}=6g$, $R=24$; see [N1], [N2].
* Spectrum (1.2) of the scalar Laplacian on $\mathbb{CP}^2$: Ikeda–Taniguchi [I1]; quoted in [N1, eq. (3.3)] and [N4].
* GJMS operators on Einstein manifolds: the Case–Malchiodi factorization [C1, eq. (1.2)], which gives $P_2=A+R/6$, $P_4=A P_2$ in dimension four; see also [G1], [B1], [N3]. The same convention gives $P_4=A(A+2)$ on $S^4$ ($R=12$), matching archived [A1].
* Standard heat-kernel theory: definition of the zeta function, $\zeta(0)=a_4-\dim\ker$ on a closed four-manifold, the coefficients (5.1), and the Mellin relation between poles/residues and heat coefficients (see [G2]); the value $a_4=31/120$ independently matches [N1, eq. (4.11)].
* Riemann zeta special values $\zeta_R(-3)=1/120$, $\zeta_R(-1)=-1/12$, $\zeta_R'(-1)=\frac1{12}-\log\mathcal A$; Euler–Maclaurin expansion (3.5) of the Hurwitz zeta function.

### Archived inputs (not re-proved)

The archived report [A1] computed the zeta determinant of the GJMS Paneitz operator $P_4$ and of $(- \Delta_{S^4})^2$ on the round four-sphere, and archived [A2] did the analogous six-sphere computation. Nothing in either archived report treats $\mathbb{CP}^2$, the conformal Laplacian $P_2$ on $\mathbb{CP}^2$, the multiplicative anomaly (6.1), or the spectral fractional Laplacian $A^r$ on $\mathbb{CP}^2$. We use [A1] only as a convention cross-check ($P_4=A(A+2)$ when $R=12$). No archived result is re-proved here.

### New content

All explicit zeta expansions (0.4)–(0.5), the values and derivatives (0.6)–(0.9), the special values of Proposition 3, the determinants (0.10)–(0.12), the multiplicative anomaly (0.14), the ratio (0.15) and the scaling laws (0.16)–(0.17) on $\mathbb{CP}^2$ are proved in this report. The proof is self-contained modulo the imported inputs above.

### What is not claimed

* We do not compute a nonconstant-Weyl (local) anomaly or Polyakov formula on $\mathbb{CP}^2$; that would require the local Q-curvature/Weyl-tensor variation of $P_4$ and is not needed for the constant-Weyl scaling results above.
* We do not make a claim about any interacting QFT on $\mathbb{CP}^2$; the results are exact spectral-geometric statements for free (generalized) scalar operators.
* No literature-priority claim is made. Different normalizations of the Fubini–Study metric appear in the literature; all numerical values here are tied to (1.1)–(1.2) and can be translated by the scaling law (0.16). In particular, the explicit spectrum (1.2) and the heat coefficient $a_4=31/120$ of [N1] are mutually consistent and fix our normalization.

---

## 9. Verification

`verify.py` is deterministic (sympy + mpmath, no network, no randomness) and runs 67 checks, including:

* symbolic verification of the eigenvalue/multiplicity algebra, Weyl law, curvature invariants and heat coefficients;
* symbolic verification of the binomial coefficients $(s)_k/k!$, pole residues and the finite-part values at $s=0$;
* high-precision checks of the expansions against direct spectral sums in the convergence region, of the tail identity (3.2), of the telescoping identity (3.4) and of the Euler–Maclaurin constant (3.5);
* high-precision numerical differentiation of the analytically continued zeta functions at $s=0$ against the closed forms (0.7)–(0.9);
* high-precision checks of all determinant formulas, the multiplicative anomaly (6.1), the ratio (7.1), the scaling exponents, the fractional-determinant formulas and the special values $\zeta_{P_4}(2)=1/4096$, $\zeta_A(-1)=-241/630$.

Its saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## References (short list; full details in `sources.md`)

[I1] A. Ikeda and Y. Taniguchi, *Spectra and eigenforms of the Laplacian on $S^n$ and $P^n(\mathbb C)$*, Osaka J. Math. 15 (1978), 515–546.

[B1] T. Branson, *Sharp inequalities, the functional determinant and the complementary series*, Trans. Amer. Math. Soc. 347 (1995), 3671–3742 (GJMS/Q-curvature background).

[C1] J. S. Case and A. Malchiodi, *A factorization of the GJMS operators of special Einstein products and applications*, arXiv:2310.12013, eq. (1.2) (diagonal Einstein factorization $P_{2k}=\prod_{j=1}^k(A+\frac{(d+2j-2)(d-2j)}4\lambda)$ for $\operatorname{Ric}=(d-1)\lambda g$, $-\Delta\ge0$).

[G1] A. R. Gover and L. J. Peterson, *Laplacian operators and Q-curvature on conformally Einstein manifolds*, arXiv:math/0506037.

[G2] P. B. Gilkey, *Invariance theory, the heat equation and the Atiyah–Singer index theorem*, CRC Press (1995).

[N1] D. Anninos, C. Baracco, S. Brian and F. Denef, *Features of the Partition Function of a $\Lambda>0$ Universe*, arXiv:2505.11330v3 (Fubini–Study normalization, scalar spectrum, scalar heat coefficient $B_4^{\mathbb{CP}^2}$).

[N2] *A proof of the spectral rigidity for complex projective space*, arXiv:2611.03536 (normalization: holomorphic sectional curvature $4$, $V_0=\pi^n/n!$, $s_0=4n(n+1)$).

[N3] P. C. Yang, *The Q-curvature equation in conformal geometry* (lecture notes; Einstein four-manifold factorization $P_4=(-\Delta)\circ L$).

[N4] M. Hajli, *On the zeta functions on the projective complex spaces*, arXiv:1511.04375 (general framework; spectrum reference).

[A1] Archived report `results/fractional_qft_string_findings_iii/swarm_smy50crzj_m1/report.md`, *Zeta determinants, Weyl anomaly and positivity/unitarity obstructions for the GJMS Paneitz operator $P_4$ versus the spectral operator $(-\Delta)^2$ on the round four-sphere*.

[A2] Archived report `results/fractional_qft_string_findings_iv/swarm_smy52f1ow_m1/report.md`, *Exact zeta functions, determinants and Weyl anomaly for the GJMS Paneitz operator $P_4$ versus the spectral square $(-\Delta_{S^6})^2$ on the round six-sphere*.
