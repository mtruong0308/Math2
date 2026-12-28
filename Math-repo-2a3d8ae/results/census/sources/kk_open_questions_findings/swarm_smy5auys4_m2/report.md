# Obstruction to all-place identities for non-binary quadratic Kaluza--Klein dispersions: pole mismatch for local Igusa densities and the archimedean Epstein zeta

**Member:** `m2` — **swarm:** `smy5auys4` — **direction:** `d9` (p-adic/adelic Kaluza--Klein sector).
**Status:** one narrow, self-contained obstruction theorem with complete proofs, explicit constants, and deterministic verification (`verify.py`, saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made. Archived inputs and new material are separated in `sources.md`.

---

## 0. Result in one page

For a positive-definite integral quadratic form $Q$ on $\mathbb Z^d$, the local $p$-adic Kaluza--Klein spectral density is
\[
 Z_{Q,p}(\sigma):=\int_{\mathbb Z_p^d}|Q(x)|_p^\sigma\,dx\qquad(\operatorname{Re}\sigma>0),
 \tag{0.1}
\]
and its archimedean counterpart is the Epstein zeta
\[
 Z_Q^\infty(t):=\sum_{m\in\mathbb Z^d\setminus\{0\}}Q(m)^{-t},
 \qquad \operatorname{Re}t>\frac d2 .
 \tag{0.2}
\]
The accepted all-prime Mertens renormalisation is
\[
 \mathcal Z_Q^{\mathrm{all}}(\sigma)
 :=\lim_{X\to\infty}(\log X)^{r_Q}\prod_{p\le X}Z_{Q,p}(\sigma),
 \tag{0.3}
\]
where $r_Q$ is the Mertens index. For the binary form $Q_2(x,y)=x^2+y^2$ it was proved in the archive (`smxvgo1ze` m6, Corollary 4.3) that
\[
 \mathcal Z_{Q_2}^{\mathrm{all}}(\sigma)
 =Z_{Q_2,2}(\sigma)\,\frac{2e^{-\gamma}}{\pi}\,(1-2^{-1-\sigma})\,Z_{Q_2}^\infty(1+\sigma),
 \qquad \operatorname{Re}\sigma>0 .
 \tag{0.4}
\]
The archive lists the existence of an analogous all-place identity for **non-binary** quadratic forms as an open problem (Remark 4.4 and the open-problem list of the adelic survey). The present report settles this question negatively:

> **Main Theorem (no all-place identity for $d\ge3$).**
> Let $Q$ be any positive-definite integral quadratic form in $d\ge3$ variables and put
> \[
> \sigma_0:=\frac d2-1>0,\qquad
> R_Q:=\frac{\pi^{d/2}}{\Gamma(d/2)\sqrt{\det A}}>0,
> \tag{0.5}
> \]
> where $Q(x)=x^{\mathsf T}Ax$. Then:
> 1. $\mathcal Z_Q^{\mathrm{all}}(\sigma)$ is holomorphic on $\operatorname{Re}\sigma>0$ and is finite, positive and nonzero at every real $\sigma>0$; in particular $\mathcal Z_Q^{\mathrm{all}}(\sigma_0)\in(0,\infty)$.
> 2. $Z_Q^\infty(1+\sigma)$ converges exactly for $\operatorname{Re}\sigma>\sigma_0$, diverges for $0<\operatorname{Re}\sigma\le \sigma_0$, and has a simple pole at $\sigma=\sigma_0$ with residue $R_Q$:
> \[
> Z_Q^\infty(1+\sigma)=\frac{R_Q}{\sigma-\sigma_0}+O(1)\qquad(\sigma\downarrow\sigma_0).
> \tag{0.6}
> \]
> 3. Consequently there is **no** identity
> \[
> \mathcal Z_Q^{\mathrm{all}}(\sigma)=C(\sigma)\,Z_Q^\infty(1+\sigma)
> \tag{0.7}
> \]
> valid on any right-neighbourhood $(\sigma_0,\sigma_0+\delta)$ with a factor $C$ holomorphic at $\sigma_0$ and satisfying $C(\sigma_0)\ne0$. In particular no finite product of nonzero local Euler factors, exponential factors and nonvanishing zeta/$L$-factors can play the role of the explicit factor in the binary identity (0.4).

The obstruction is structural: the p-adic product is holomorphic across $\sigma_0$, whereas the archimedean Epstein zeta has a pole there. The binary case $d=2$ is exceptional precisely because its pole lies at $\sigma_0=0$, on the boundary of the p-adic convergence half-plane and not inside it. For $d\ge3$ the pole lies strictly inside $\operatorname{Re}\sigma>0$.

Two explicit non-binary cases are worked out completely, including the $p=2$ integrals:
\[
 Q_3=x^2+y^2+z^2,\qquad Q_4=x^2+y^2+z^2+w^2.
\]
For these,
\[
 \mathcal Z_{Q_3}^{\mathrm{all}}\!\left(\tfrac12\right)
 =\frac{8+3\sqrt2}{15}\,2e^{-\gamma}\,
 \frac{\zeta_{\{2\}}(\tfrac32)\,\zeta_{\{2\}}(4)}{\zeta_{\{2\}}(\tfrac72)}
 \approx 1.5289649940181746>0,
 \tag{0.8}
\]
\[
 \mathcal Z_{Q_4}^{\mathrm{all}}(1)=\frac54\,e^{-\gamma}\zeta(3)
 \approx 0.8436328100824939>0,
 \tag{0.9}
\]
where $\zeta_{\{2\}}(s):=(1-2^{-s})\zeta(s)$, while
\[
 Z_{Q_3}^\infty(1+\sigma)=\frac{2\pi}{\sigma-\frac12}+O(1),\qquad
 Z_{Q_4}^\infty(1+\sigma)=\frac{\pi^2}{\sigma-1}+O(1).
 \tag{0.10}
\]
Thus in the two cases the left side of any putative (0.7) stays finite and positive while the right side diverges; the ratio $\mathcal Z_Q^{\mathrm{all}}(\sigma)/Z_Q^\infty(1+\sigma)$ tends to $0$ as $\sigma\downarrow\sigma_0$, and cannot equal a nonzero $C(\sigma_0)$.

---

## 1. Setup, conventions, and archived status

### 1.1 The finite-place densities

Let $p$ be a prime and $\mu$ the Haar measure on $\mathbb Q_p$ with $\mu(\mathbb Z_p)=1$. For a nonzero polynomial $Q\in\mathbb Z[x_1,\dots,x_d]$ and $\operatorname{Re}\sigma>0$ the integral (0.1) converges absolutely: since $Q(\mathbb Z_p^d)\subset\mathbb Z_p$, one has $|Q(x)|_p\le1$, so the integrand is bounded by $1$ and holomorphic in $\sigma$ by dominated convergence. For real $\sigma>0$ it is strictly positive.

Away from the finitely many primes dividing $2\det A$, the form $Q$ is non-degenerate over $\mathbb F_p$ and can be diagonalised over $\mathbb Z_p$; the local density is then explicit. The accepted archived formulas (`smxvgo1ze` m6, Theorem 4.1) are, for $p\notin S:=\{2\}\cup\{p:p\mid 2\Delta\}$ (for diagonal $Q=\sum_{i=1}^d a_ix_i^2$, $\Delta=\prod a_i$; the general non-degenerate quadratic case is identical after $\mathbb Z_p$-diagonalisation):
\[
\begin{aligned}
d=2m+1:\quad
 Z_{Q,p}(\sigma)
 &=(1-p^{-1})\,\frac{1-p^{-d-\sigma}}
   {(1-p^{-1-\sigma})(1-p^{-d-2\sigma})},\\[1mm]
d=2m,\quad e_p=\chi_{D}(p):\quad
 Z_{Q,p}(\sigma)
 &=(1-p^{-1})\,\frac{1-e_p p^{-m}}
   {(1-p^{-1-\sigma})(1-e_p p^{-m-\sigma})}.
\end{aligned}
\tag{1.1}
\]
Here $e_p\in\{0,\pm1\}$ is the quadratic character of the relevant determinant squareclass; for the concrete forms $Q_3$ and $Q_4$ (determinant $1$) one has $e_p=1$ for all odd $p$, so
\[
 Z_{Q_3,p}(\sigma)
 =(1-p^{-1})\,\frac{1-p^{-3-\sigma}}
   {(1-p^{-1-\sigma})(1-p^{-3-2\sigma})}
 \quad(p\ \mathrm{odd}),
 \tag{1.2}
\]
\[
 Z_{Q_4,p}(\sigma)
 =(1-p^{-1})\,\frac{1-p^{-2}}
   {(1-p^{-1-\sigma})(1-p^{-2-\sigma})}
 \quad(p\ \mathrm{odd}).
 \tag{1.3}
\]
For $d\ge3$ the exponent of $(1-p^{-1})$ is always $1$ (the exceptional split binary case $d=2$ has exponent $2$), so the Mertens index is $r_Q=1$; see (1.1). For the forms $Q_3,Q_4$ only the prime $p=2$ is bad.

### 1.2 The archimedean Epstein zeta and the open question

For a positive-definite integral quadratic form $Q(x)=x^{\mathsf T}Ax$ the Epstein zeta (0.2) is related to the theta series
\[
 \theta_Q(t):=\sum_{m\in\mathbb Z^d}e^{-t\,Q(m)},\qquad t>0,
\]
by
\[
 Z_Q^\infty(s)=\frac1{\Gamma(s)}\int_0^\infty t^{s-1}\bigl(\theta_Q(t)-1\bigr)\,dt,
 \qquad \operatorname{Re}s>\frac d2 .
 \tag{1.4}
\]
The binary all-place identity (0.4) equates the renormalised product of all finite-place densities to the archimedean Epstein zeta with the shift $t=1+\sigma$, times a factor noticing only the bad prime $p=2$ and universal constants. Remark 4.4 of `smxvgo1ze` m6 observed heuristically that for higher rank the archimedean Epstein zeta and the finite-place Euler product have different shifts; the survey's open-problem list records “all-place identity for non-binary quadratic forms” as open. The theorem of §3 turns this observation into a sharp obstruction.

---

## 2. The concrete ternary and quaternary forms

We first record the local data for $Q_3$ and $Q_4$ in a self-contained way; the odd-$p$ evaluation is proved here by elementary primitive scaling and Hensel lifting (it also follows from the archived formula (1.1)).

### 2.1 Odd primes

**Lemma 2.1 (odd-$p$ density by primitive scaling).**
Let $p$ be an odd prime, $d\ge2$, $Q(x)=\sum_{i=1}^d x_i^2$, and let
$N_0:=\#\{x\in\mathbb F_p^d:Q(x)=0\}$. Then for $\operatorname{Re}\sigma>0$
\[
 Z_{Q,p}(\sigma)=
 \frac{1-p^{-d}}{1-p^{-d-2\sigma}}
 \left(1-\frac{N_0-1}{p^d-1}\,
 \frac{1-p^{-\sigma}}{1-p^{-1-\sigma}}\right).
 \tag{2.1}
\]
For $d$ odd, $N_0=p^{d-1}$; for $d=2m$ even, $N_0=p^{d-1}+\chi((-1)^m)(p-1)p^{m-1}$ where $\chi=\left(\frac{\cdot}{p}\right)$ (for $Q=\sum x_i^2$, $\det A=1$). In particular (2.1) simplifies to (1.2) for $d=3$ and to (1.3) for $d=4$.

*Proof.*
Every nonzero $x\in\mathbb Z_p^d$ is uniquely $x=p^jy$ with $j\ge0$ and $y$ primitive ($p\nmid y$). Since $Q$ is homogeneous of degree $2$,
\[
 Z_{Q,p}(\sigma)=\sum_{j\ge0}p^{-jd}\int_{\{y\ \mathrm{primitive}\}}
 |Q(p^jy)|_p^\sigma\,dy
 =\frac{I_{\rm prim}(\sigma)}{1-p^{-d-2\sigma}},
 \tag{2.2}
\]
where $I_{\rm prim}(\sigma):=\int_{\{p\nmid y\}}|Q(y)|_p^\sigma\,dy$ and we used
$|Q(p^jy)|_p=p^{-2j}|Q(y)|_p$. The set of primitive vectors has measure $1-p^{-d}$.
For $k\ge1$, a primitive solution of $Q(y)\equiv0\pmod{p^k}$ reduces to a nonzero isotropic vector modulo $p$; conversely every nonzero isotropic vector modulo $p$ has a nonzero gradient $\nabla Q=2y$ (because $p$ is odd and $y\ne0$), hence lifts smoothly. Therefore the number of primitive solutions modulo $p^k$ is
$(N_0-1)p^{(k-1)(d-1)}$, while the number of primitive residues modulo $p^k$ is $p^{(k-1)d}(p^d-1)$. Hence, conditionally on primitiveness,
\[
 \Pr\bigl(v_p(Q(y))\ge k\bigr)
 =\frac{N_0-1}{p^d-1}\,p^{-(k-1)}.
 \tag{2.3}
\]
Using $p^{-v\sigma}=1+\sum_{k=1}^{v}(p^{-k\sigma}-p^{-(k-1)\sigma})$ and summing the geometric series gives
\[
 \frac{I_{\rm prim}(\sigma)}{1-p^{-d}}
 =1-\frac{N_0-1}{p^d-1}\,
 \frac{1-p^{-\sigma}}{1-p^{-1-\sigma}},
 \tag{2.4}
\]
which together with (2.2) proves (2.1). The counts $N_0$ are the standard evaluations of the quadratic Gauss sum over $\mathbb F_p$: for odd $d$ one has $N_0=p^{d-1}$, and for $d=2m$ one has $N_0=p^{d-1}+\chi((-1)^m\det A)(p-1)p^{m-1}$. Substituting them and simplifying gives (1.2)--(1.3). $\square$

For $Q_3$ ($d=3$): $N_0=p^2$, $(N_0-1)/(p^3-1)=(p+1)/(p^2+p+1)$, and (2.1) simplifies to
\[
 Z_{Q_3,p}(\sigma)
 =(1-p^{-1})\frac{1-p^{-3-\sigma}}
 {(1-p^{-1-\sigma})(1-p^{-3-2\sigma})}.
 \tag{2.5}
\]
For $Q_4$ ($d=4$): $N_0=p^3+p^2-p$, $(N_0-1)/(p^4-1)=(p+1)/(p^2+1)$, and (2.1) simplifies to
\[
 Z_{Q_4,p}(\sigma)
 =(1-p^{-1})\frac{1-p^{-2}}
 {(1-p^{-1-\sigma})(1-p^{-2-\sigma})}.
 \tag{2.6}
\]
Both identities were also verified symbolically and numerically by deterministic interval sums (see §5).

**Remark 2.3 (general non-degenerate forms).** The same primitive-scaling argument applies to any positive-definite integral quadratic form $Q$ and any odd prime $p\nmid 2\det A$: diagonalise $Q$ over $\mathbb Z_p$ (possible since $2$ is a unit), apply the proof of Lemma 2.1 with $N_0$ the zero count of the resulting non-degenerate quadratic form over $\mathbb F_p$ (odd $d$: $N_0=p^{d-1}$; even $d=2m$: $N_0=p^{d-1}+e_p(p-1)p^{m-1}$ with $e_p\in\{\pm1\}$ the discriminant squareclass), and simplify. This yields (1.1) for every non-degenerate $Q$ at every good prime, so the proof of the Main Theorem below is self-contained given only the definitions (0.1)--(0.3).

### 2.2 The prime $p=2$

**Lemma 2.2 (dyadic densities).** For $\operatorname{Re}\sigma>0$,
\[
 Z_{Q_3,2}(\sigma)
 =\frac{\frac12+\frac38\,2^{-\sigma}}
        {1-\frac18\,2^{-2\sigma}},
 \qquad
 Z_{Q_4,2}(\sigma)
 =\frac{\frac12+\frac38\,2^{-\sigma}+\frac1{16}\,2^{-2\sigma}}
        {1-\frac1{16}\,2^{-2\sigma}}.
 \tag{2.7}
\]

*Proof.*
Split $\mathbb Z_2^d$ into parity classes according to the number $r$ of odd coordinates.

For $Q_3$ ($d=3$):
- $r=0$ (measure $1/8$): $x=2y$, $Q_3(x)=4Q_3(y)$ and $|4Q_3(y)|_2^\sigma=2^{-2\sigma}|Q_3(y)|_2^\sigma$; contribution $\frac18 2^{-2\sigma}Z_{Q_3,2}(\sigma)$.
- $r=1$ (3 classes) and $r=3$ (1 class): $Q_3$ is odd, integrand $1$; total measure $4/8=1/2$.
- $r=2$ (3 classes): an odd square is $1\bmod 8$ and an even square is $0$ or $4\bmod8$, so $Q_3\equiv2\bmod4$ and $v_2(Q_3)=1$; contribution $\frac38 2^{-\sigma}$.

Thus
\[
 Z_{Q_3,2}=\frac12+\frac38 2^{-\sigma}+\frac18 2^{-2\sigma}Z_{Q_3,2},
\]
which solves to the first formula in (2.7).

For $Q_4$ ($d=4$):
- $r=0$ (measure $1/16$): contribution $\frac1{16}2^{-2\sigma}Z_{Q_4,2}$.
- $r=1$ (4 classes) or $r=3$ (4 classes): $Q_4$ odd, total measure $8/16=1/2$.
- $r=2$ (6 classes): $Q_4\equiv2\bmod4$, $v_2=1$; contribution $\frac6{16}2^{-\sigma}=\frac38 2^{-\sigma}$.
- $r=4$ (1 class): the sum of four odd squares is $4\bmod8$, so $v_2(Q_4)=2$; contribution $\frac1{16}2^{-2\sigma}$.

Thus
\[
 Z_{Q_4,2}=\frac12+\frac38 2^{-\sigma}+\frac1{16}2^{-2\sigma}
 +\frac1{16}2^{-2\sigma}Z_{Q_4,2},
\]
which gives the second formula in (2.7). $\square$

At the special values used below,
\[
 Z_{Q_3,2}\!\left(\tfrac12\right)=\frac{8+3\sqrt2}{15},
 \qquad Z_{Q_4,2}(1)=\frac57.
 \tag{2.8}
\]

---

## 3. The obstruction theorem

### 3.1 The all-place Mertens product for $d\ge3$

Let $Q$ be a positive-definite integral quadratic form in $d\ge3$ variables. Let $S$ be a finite set containing $2$ and all primes dividing the discriminant of $Q$. For $p\notin S$ the local factor is given by (1.1) with factor $(1-p^{-1})$ exactly once; hence, uniformly on compact subsets of $\operatorname{Re}\sigma>0$,
\[
 Z_{Q,p}(\sigma)=(1-p^{-1})R_p(\sigma),\qquad
 R_p(\sigma)=1+O\bigl(p^{-1-\delta(\sigma)}\bigr),
 \tag{3.1}
\]
with $\delta(\sigma)>0$. (For odd $d$ the leading correction is $O(p^{-1-\sigma})$; for even $d=2m\ge4$ it is also $O(p^{-1-\sigma})$ or faster.) Thus the Mertens limit (0.3) exists with $r_Q=1$ and equals
\[
 \mathcal Z_Q^{\mathrm{all}}(\sigma)
 =e^{-\gamma}C_S^{-1}
 \left(\prod_{p\in S}Z_{Q,p}(\sigma)\right)\prod_{p\notin S}R_p(\sigma),
 \qquad C_S:=\prod_{p\in S}(1-p^{-1}),
 \tag{3.2}
\]
holomorphically on $\operatorname{Re}\sigma>0$. (For $S=\{2\}$ and the forms $Q_3,Q_4$, where $e^{-\gamma}C_S^{-1}=2e^{-\gamma}$, this gives the formulas below.) Each $Z_{Q,p}(\sigma)$ is holomorphic and strictly positive for real $\sigma>0$, and the Mertens factor is positive, so
\[
 0<\mathcal Z_Q^{\mathrm{all}}(\sigma)<\infty
 \qquad\text{for every real }\sigma>0 .
 \tag{3.3}
\]
For $Q_3$ and $Q_4$ the good-prime products evaluate in closed form:
\[
 \mathcal Z_{Q_3}^{\mathrm{all}}(\sigma)
 =Z_{Q_3,2}(\sigma)\,2e^{-\gamma}\,
 \frac{\zeta_{\{2\}}(1+\sigma)\zeta_{\{2\}}(3+2\sigma)}
      {\zeta_{\{2\}}(3+\sigma)},
 \tag{3.4}
\]
\[
 \mathcal Z_{Q_4}^{\mathrm{all}}(\sigma)
 =Z_{Q_4,2}(\sigma)\,2e^{-\gamma}\,
 \frac{\zeta_{\{2\}}(1+\sigma)\zeta_{\{2\}}(2+\sigma)}
      {\zeta_{\{2\}}(2)},
 \qquad \zeta_{\{2\}}(s)=(1-2^{-s})\zeta(s).
 \tag{3.5}
\]
Indeed, multiplying the $R_p(\sigma)$ from (2.5)--(2.6) over odd $p$ gives Euler products $\zeta_{\{2\}}$, with no bad-prime ambiguity. Both (3.4) and (3.5) are holomorphic and nonvanishing on $\operatorname{Re}\sigma>0$: the possible poles of $\zeta(1+\sigma)$, $\zeta(3+2\sigma)$ etc. lie at $\sigma=0,-1,\dots$, the denominator $\zeta(3+\sigma)$ has no zeros with $\operatorname{Re}(3+\sigma)>1$ (zeros of $\zeta$ have real part $<1$, hence $\operatorname{Re}\sigma<-2$), and the dyadic factors have numerators with positive real part and denominators bounded away from zero. At $\sigma=1/2$ and $\sigma=1$ respectively, using (2.8), one obtains (0.8) and
\[
 \mathcal Z_{Q_4}^{\mathrm{all}}(1)
 =\frac57\cdot 2e^{-\gamma}\,
 \frac{\zeta_{\{2\}}(2)\zeta_{\{2\}}(3)}{\zeta_{\{2\}}(2)}
 =\frac{10}{7}e^{-\gamma}\cdot\frac78\zeta(3)
 =\frac54e^{-\gamma}\zeta(3),
\]
which is (0.9).

### 3.2 The archimedean pole

**Lemma 3.1 (Epstein pole and residue).**
Let $Q(x)=x^{\mathsf T}Ax$ be positive definite with $A$ symmetric and $\det A>0$. Then
\[
 Z_Q^\infty(s)=\sum_{m\in\mathbb Z^d\setminus\{0\}}Q(m)^{-s}
\]
converges absolutely for $\operatorname{Re}s>d/2$, diverges for $0<\operatorname{Re}s\le d/2$, and has a simple pole at $s=d/2$ with residue
\[
 \operatorname*{Res}_{s=d/2}Z_Q^\infty(s)
 =\frac{\pi^{d/2}}{\Gamma(d/2)\sqrt{\det A}}.
 \tag{3.6}
\]

*Proof.*
By the $d$-dimensional Poisson summation formula applied to the Gaussian $x\mapsto e^{-t x^{\mathsf T}Ax}$,
\[
 \theta_Q(t)=\sum_{m\in\mathbb Z^d}e^{-tQ(m)}
 =\frac{\pi^{d/2}}{t^{d/2}\sqrt{\det A}}
 \sum_{\ell\in\mathbb Z^d}e^{-\pi^2\ell^{\mathsf T}A^{-1}\ell/t}
 =\frac{\pi^{d/2}}{t^{d/2}\sqrt{\det A}}\bigl(1+O(e^{-c/t})\bigr)
 \quad(t\downarrow0).
 \tag{3.7}
\]
Inserting this into (1.4), splitting $\int_0^\infty=\int_0^1+\int_1^\infty$ and using $\Gamma(d/2)$ gives a simple pole at $s=d/2$ with residue (3.6); the integral is holomorphic for $\operatorname{Re}s>d/2$ and the same asymptotic shows divergence for $0<\operatorname{Re}s\le d/2$ (equivalently, the positive lattice sum has density $\asymp t^{d/2-1}$ in $Q$-level). $\square$

In particular, for $Q_3$ ($d=3$, $\det A=1$) and $Q_4$ ($d=4$, $\det A=1$),
\[
 \operatorname*{Res}_{s=3/2}Z_{Q_3}^\infty(s)=\frac{\pi^{3/2}}{\Gamma(3/2)}=2\pi,
 \qquad
 \operatorname*{Res}_{s=2}Z_{Q_4}^\infty(s)=\frac{\pi^2}{\Gamma(2)}=\pi^2.
 \tag{3.8}
\]

### 3.3 Proof of the Main Theorem

Fix $d\ge3$ and put $\sigma_0=d/2-1>0$, $R_Q=\pi^{d/2}/(\Gamma(d/2)\sqrt{\det A})>0$. By §3.1, $\mathcal Z_Q^{\mathrm{all}}$ is holomorphic on the half-plane containing $\sigma_0$, and
\[
 \lim_{\sigma\downarrow\sigma_0}\mathcal Z_Q^{\mathrm{all}}(\sigma)
 =\mathcal Z_Q^{\mathrm{all}}(\sigma_0)\in(0,\infty).
 \tag{3.9}
\]
By Lemma 3.1, with $s=1+\sigma$,
\[
 Z_Q^\infty(1+\sigma)=\frac{R_Q}{\sigma-\sigma_0}+O(1)
 \qquad(\sigma\downarrow\sigma_0).
 \tag{3.10}
\]
Suppose that (0.7) holds for all real $\sigma\in(\sigma_0,\sigma_0+\delta)$ and that $C$ is holomorphic at $\sigma_0$ with $C(\sigma_0)\ne0$. Letting $\sigma\downarrow\sigma_0$ in (0.7), the left side tends to the finite positive number (3.9), while the right side tends to $\pm\infty$ times $C(\sigma_0)$ (more precisely $C(\sigma)\,R_Q/(\sigma-\sigma_0)\to\infty$ in modulus). This is impossible. Hence no such identity exists.

The same argument works on any complex domain whose closure contains a real interval ending at $\sigma_0$, and for any factor $C$ holomorphic near $\sigma_0$ with $C(\sigma_0)\ne0$. All normal normalisations built from finitely many local Euler factors, exponential factors $e^{a\sigma}$ and zeta/$L$-factors with no zero at the positive real point $\sigma_0$ satisfy this hypothesis. In the binary case $d=2$, $\sigma_0=0$ lies on the boundary where the p-adic Mertens product itself has its pole, so no contradiction arises; this is the precise structural reason for the exceptional binary coincidence (0.4). $\square$

---

## 4. Explicit contradiction in the two non-binary examples

For $Q_3$: $\sigma_0=1/2$, the left side of any putative identity has the finite positive limit (0.8),
$\mathcal Z_{Q_3}^{\mathrm{all}}(1/2)\approx1.5289649940181746$, whereas
\[
 Z_{Q_3}^\infty(1+\sigma)
 =\frac{2\pi}{\sigma-\frac12}+O(1)
 \xrightarrow[\sigma\downarrow1/2]{}+\infty.
 \tag{4.1}
\]
For $Q_4$: $\sigma_0=1$, the left side has limit (0.9),
$\mathcal Z_{Q_4}^{\mathrm{all}}(1)\approx0.8436328100824939$, whereas
\[
 Z_{Q_4}^\infty(1+\sigma)
 =\frac{\pi^2}{\sigma-1}+O(1)
 \xrightarrow[\sigma\downarrow1]{}+\infty.
 \tag{4.2}
\]
In both cases the ratio $\mathcal Z_Q^{\mathrm{all}}(\sigma)/Z_Q^\infty(1+\sigma)$ tends to $0$; the two sides have incompatible behaviour at the pole. The numerical verification checks (0.8), (0.9), (4.1), (4.2), and the local density formulas to certified precision.

---

## 5. Verification summary (`verify.py`)

The deterministic script `verify.py` performs the following checks and prints `ALL CHECKS PASSED` at the end:

1. **Symbolic local algebra.** With sympy: the primitive-scaling formula (2.1) simplifies to (2.5)--(2.6) for $d=3,4$; the dyadic recursions of Lemma 2.2 solve to (2.7); the values (2.8) and the identities (3.4)--(3.5), (0.9) simplify exactly; the residues (3.8) are verified symbolically.
2. **Certified $p$-adic integration.** For $p\in\{2,3,5,7\}$ and $\sigma=1,2$, the exact finite-residue bounds
   \[
   p^{-Nd}\!\!\sum_{\substack{x\in(\mathbb Z/p^N\mathbb Z)^d\\ v_p(Q(x))<N}}\!\! p^{-v_p(Q(x))\sigma}
   \le Z_{Q,p}(\sigma)\le
   \text{same}+\;p^{-Nd}\,\#\{v_p(Q(x))\ge N\}\,p^{-N\sigma}
   \]
   are computed in exact rational arithmetic for $Q_3,Q_4$ and $N$ chosen so that the interval width is $<0.02$; the closed-form values from (2.5)--(2.7) lie strictly inside every interval. (The bounds are rigorous: on a residue class with $v_p(Q)<N$ the valuation is constant on the whole class, while on the remaining classes the integrand is at most $p^{-N\sigma}$.)
3. **Archimedean pole.** The theta/Mellin formula (1.4) is evaluated numerically for $Q_3$ with the leading singularity subtracted; the identity $\varepsilon Z_{Q_3}^\infty(\tfrac32+\varepsilon)\to2\pi$ and the exact formula $Z_{Q_4}^\infty(t)=8(1-2^{2-2t})\zeta(t)\zeta(t-1)$ check $\varepsilon Z_{Q_4}^\infty(2+\varepsilon)\to\pi^2$. The formula for $Q_4$ is also checked against the theta integral at $t=3$ to high precision.
4. **Mertens products.** Direct products of the good-prime factors (2.5)--(2.6) over primes up to $10^4$ are compared with the Euler products in (3.4)--(3.5); the residuals decrease like $1/(P\log P)$ as predicted by the Mertens theorem (e.g. for $Q_4$ at $\sigma=1$, residual $1.07\times10^{-5}$ at $P=100$ and $5.4\times10^{-10}$ at $P=10^4$).
5. **Boundary values and divergence.** High-precision evaluation of (0.8), (0.9), and of $\varepsilon Z_Q^\infty(1+\sigma_0+\varepsilon)$ for $\varepsilon=10^{-6},10^{-8}$ confirms finite positive left limits and the $1/\varepsilon$ divergence with residues $2\pi$ and $\pi^2$; the ratio left/right decreases linearly in $\varepsilon$.

The saved output is in `verify_output.txt`.

---

## 6. Scope, limitations, and relation to archived work

- **What is proved.** A complete obstruction to all-place identities of the Mertens--Epstein form (0.7) for every positive-definite integral quadratic form in $d\ge3$ variables, with the explicit pole location $\sigma_0=d/2-1$ and residue $R_Q$; plus closed-form local, dyadic and boundary data for the canonical ternary and quaternary sum-of-squares forms.
- **What is not claimed.** The theorem does not exclude identities with a factor $C$ having a zero or pole at $\sigma_0$ (which could be arranged artificially to cancel the pole), nor identities in which the archimedean factor is replaced by a regularised or finite-part Epstein object, nor all-place statements for indefinite forms (where the Epstein series has a different analytic structure). It does not address the first half of the survey open item (Mertens index and global product for general Newton-nondegenerate $P$ beyond quadratics). No physical claim (beyond the p-adic/adelic KK spectral-density interpretation fixed in the archived m6 setup) and no literature-priority claim are made.
- **Relation to the archive.** This report directly addresses the open line “All-place (including archimedean) identity for non-binary $Q$” in the ledger of `smxvgo1ze` m6 and item 6 of the open-problem list of `adelic_unification_survey.tex`. It confirms rigorously the heuristic of m6 Remark 4.4 that only the binary $x^2+y^2$ case can have a direct Mertens--Epstein coincidence, and explains the coincidence by the location of the Epstein pole at the boundary $\sigma=0$. It does not duplicate any of the board's other directions: Cluster D concerns archimedean torus species counting, while the present result is a finite-place/archimedean obstruction in the p-adic/adelic KK programme.

---

## 7. Sources

Archived inputs used (normalisations and the definition of the p-adic KK density):
- `results/adelic_kk_findings/swarm_smxvgo1ze_m6/report.md`: Theorem 4.1 (local quadratic factors), Corollary 4.3 (binary Epstein identity (0.4)), Corollary 4.2 (holomorphy region), Remark 4.4 and ledger line on the open non-binary all-place identity.
- `results/adelic_unification_survey.tex`: §Polynomial dispersion and the open-problem list (item 6).
- `results/padic_adelic_kk_paper.tex`: synthesis and open-problem list for the p-adic/adelic KK programme.

Classical inputs used: $p$-adic Haar measure and Hensel lifting; the standard zero count of a non-degenerate quadratic form over $\mathbb F_p$ (quadratic Gauss sums); Poisson summation for Gaussian theta functions; Euler products and the Mertens theorem. New material: the elementary primitive-scaling proof of (2.1), the dyadic recursions (2.7), the exact boundary constants (0.8)--(0.9), the general Epstein pole/residue lemma in the form (3.6), and the no-all-place theorem of §3, together with all deterministic checks in `verify.py`. A fuller separation is in `sources.md`.

*End of report.*
