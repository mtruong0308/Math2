# Exact zeta determinants of the conformal fractional Laplacian $P_s$ on round spheres $S^d$, with a $Q$-curvature normalization obstruction on $S^4$

**Swarm `smy550znf`, member `m1`, direction `d10` (target QFT4).**

**Status.** Complete analytic proofs of Theorem 1, Corollaries 1--6, and Proposition 7 below, with a deterministic verification script `verify.py` whose saved output `verify_output.txt` ends in `ALL CHECKS PASSED` (22 checks). Imported classical and archived inputs are identified in §1 and separated in `sources.md`; no literature-priority claim is made. The archived `swarm_smy53ro7n_m4` report proved $\zeta_{P_s^{S^d}}(0)$ for all $d$ and the determinant on $S^2$; it explicitly listed a general-$d$ determinant formula and a general-$d$ $Q$-curvature identification as not claimed. This report settles the general-$d$ determinant formula and proves a sharp obstruction to a universal pure-$Q_4$ normalization.

---

## 0. Summary of results

Let $S^d\subset\mathbb R^{d+1}$ be the unit round sphere, $d\ge2$, with nonpositive Laplace--Beltrami operator $\Delta_{S^d}$. Set
$$
a:=\frac{d-1}{2},\qquad x_l:=l+a\quad(l\ge0),\qquad
m_l:=\dim\mathcal H_l(S^d)=\frac{(2l+d-1)(l+d-2)!}{l!(d-1)!},
$$
and write the multiplicity polynomial as
$$
m_d(x):=\frac{2x}{(d-1)!}\prod_{j=1}^{d-2}\Bigl(x-a+j\Bigr)=\sum_{r=0}^{d-1}p_r x^r .
\tag{0.1}
$$
The conformal fractional Laplacian of order $2s$ has spectral multiplier (imported; §1)
$$
P_s^{S^d}Y_l=\lambda_l(s)Y_l,\qquad
\lambda_l(s)=\frac{\Gamma(l+\frac d2+s)}{\Gamma(l+\frac d2-s)}
=\frac{\Gamma(x_l+\frac12+s)}{\Gamma(x_l+\frac12-s)} .
\tag{0.2}
$$
For $0<s<d/2$ it is positive self-adjoint of order $2s$; we write
$$
\zeta_{P_s}(w):=\operatorname{Tr}(P_s^{-w}),\qquad
\log\det\nolimits_\zeta P_s:=-\zeta_{P_s}'(0).
\tag{0.3}
$$

Define, for $m\ge1$,
$$
d_m(s):=-\frac{2B_{2m+1}(\frac12+s)}{2m(2m+1)},
\qquad
\sigma_s(x):=\log\frac{\Gamma(x+\frac12+s)}{\Gamma(x+\frac12-s)}-2s\log x .
\tag{0.4}
$$
Further, for an integer $M>\frac d2$, let $e_m(w)$ ($0\le m\le M-1$) be the polynomials determined by the truncated exponential expansion
$$
\exp\!\left(-w\sum_{k\ge1}d_k(s)x^{-2k}\right)
=\sum_{m=0}^{M-1}e_m(w)x^{-2m}+R_M(x,w).
\tag{0.5}
$$
Thus $e_0(w)=1$, and for $1\le m\le M-1$,
$$
e_m(0)=0,\qquad e_m'(0)=-d_m(s),\qquad
e_m''(0)=\sum_{\substack{k+l=m\\ k,l\ge1}}d_k(s)d_l(s)
\tag{0.6}
$$
(the last sum is empty for $m=1$). Let $\zeta_H(w,a)$ be the Hurwitz zeta function and $\partial_w\zeta_H$ its derivative in the first argument; $\psi=\Gamma'/\Gamma$.

**The new results are:**

1. **General-$d$ determinant formula (Theorem 1).** For every $d\ge2$, every $0<s<d/2$, and every integer $M>\frac d2$,
   $$
   \boxed{
   \begin{aligned}
   \log\det\nolimits_\zeta P_s^{S^d}
   ={}&-2s\sum_{r=0}^{d-1}p_r\,\partial_w\zeta_H(-r,a)\\
   &+\sum_{m=1}^{M-1}\ \sum_{\substack{0\le r\le d-1\\ r\ne 2m-1}}
       p_r\,d_m(s)\,\zeta_H(2m-r,a)\\
   &-\sum_{\substack{1\le m\le M-1\\ 2m-1\le d-1}}
       p_{2m-1}\left(d_m(s)\psi(a)+\frac{e_m''(0)}{4s}\right)\\
   &+\sum_{l=0}^{\infty}m_d(x_l)
       \left(\sigma_s(x_l)-\sum_{m=1}^{M-1}\frac{d_m(s)}{x_l^{2m}}\right).
   \end{aligned}}
   \tag{0.7}
   $$
   The last series converges absolutely, like $\sum_l x_l^{d-1-2M}$, and (0.7) is independent of $M>\frac d2$. This supplies a closed convergent zeta-determinant formula for $P_s$ on $S^d$ for all $d\ge3$ and all $s\in(0,d/2)$; it reduces exactly to the archived $S^2$ formula at $d=2$.

2. **Explicit new dimensions (Corollaries 1--4).** For $d=3$ and $d=4$ we record explicit forms (0.11), (0.13). At $s=\frac12$,
   $$
   \log\det\nolimits_\zeta P_{1/2}^{S^d}
   =-\sum_{r=0}^{d-1}p_r\,\partial_w\zeta_H\!\left(-r,\frac{d-1}{2}\right),
   \tag{0.8}
   $$
   with the new closed values
   $$
   \boxed{\ \log\det\nolimits_\zeta P_{1/2}^{S^3}=\frac{\zeta(3)}{4\pi^2}\ },
   \tag{0.9}
   $$
   $$
   \boxed{\ \log\det\nolimits_\zeta P_{1/2}^{S^5}
   =-\frac{\zeta(3)}{48\pi^2}-\frac{\zeta(5)}{16\pi^4}\ },
   \tag{0.10}
   $$
   and on $S^4$
   $$
   \log\det\nolimits_\zeta P_{1/2}^{S^4}
   =\frac1{12}\partial_w\zeta_H(-1,\tfrac32)-\frac13\partial_w\zeta_H(-3,\tfrac32)
   =0.0058138619438976132164552306353615843456\ldots .
   \tag{0.10'}
   $$

3. **Critical limit and small-$s$ limit (Corollaries 5--6).** As $s\downarrow0$, $\log\det_\zeta P_s^{S^d}\to0$. On $S^4$ as $s\uparrow2$ the full determinant vanishes through the constant mode; subtracting $\log\lambda_0(s)$ gives the archived primed Paneitz determinant:
   $$
   \lim_{s\uparrow2}\Bigl(\log\det\nolimits_\zeta P_s^{S^4}-\log\lambda_0(s)\Bigr)
   =\log\det\nolimits_\zeta' P_4^{S^4}
   =-\frac43\zeta'(-3)-\frac{14}{3}\zeta'(-1)-\log6+\frac{79}{72}
   =0.070256655119239\ldots .
   \tag{0.10''}
   $$

4. **$Q$-curvature normalization test on $S^4$ (Proposition 7).** Let
   $$
   Q_4:=-\frac16\Box R-\frac12|\mathrm{Ric}|^2+\frac16R^2,\qquad
   E_4:=|\mathrm{Riem}|^2-4|\mathrm{Ric}|^2+R^2 ,
   \tag{0.11}
   $$
   with $\Box=\Delta=\operatorname{div}\nabla$. On the unit round $S^4$,
   $Q_4=6$, $E_4=24$, $\int_{S^4}Q_4\,dA=16\pi^2$. For $0<s<2$ let $\rho_s$ be the local residue density of $\log P_s$ (so that $\delta_f\log\det P_s=\int f\rho_s\,dA$). Then
   $$
   \int_{S^4}\rho_s\,dA=-2s\,\zeta_{P_s^{S^4}}(0)
   =-2s\,Z_4(s),\qquad
   Z_4(s)=\frac{s^2(3s^2-5)}{180}.
   \tag{0.12}
   $$
   If $\rho_s$ were a constant multiple of $Q_4$ on conformally flat $4$-metrics, the coefficient would be forced to be
   $$
   C_s=-\frac{s\,\zeta_{P_s^{S^4}}(0)}{8\pi^2}
       =-\frac{s^3(3s^2-5)}{1440\pi^2}.
   \tag{0.13}
   $$
   At $s=1$, $P_1=-\Delta+R/6$ is the conformal Laplacian, and the classical Seeley--Gilkey coefficient gives the exact local density
   $$
   \rho_1=-\frac{1}{1440\pi^2}\bigl(|\mathrm{Riem}|^2-|\mathrm{Ric}|^2+\Box R\bigr)
   =\frac{1}{720\pi^2}Q_4-\frac{1}{2160\pi^2}\Box R
   \quad\text{(conformally flat metrics).}
   \tag{0.14}
   $$
   Its $Q_4$ coefficient equals the forced $C_1=1/(720\pi^2)$, but the nonzero $\Box R$ term remains. Therefore **no universal pure-$Q_4$ normalization holds for $P_s$ at $s=1$**: the spherical normalization fixes the integral but misses the conformally flat invariant direction $\Box R$. The explicit coefficients in (0.14) are sharp.

---

## 1. Setup, imported facts and conventions

### 1.1 Imported archived and classical inputs

**(A1) Definition, spectrum, positivity, conformal covariance of $P_s^{S^d}$.** From archived `swarm_smy45encj_m5`, `swarm_smy50crzj_m2`, `swarm_smy52f1ow_m2` and `swarm_smy53ro7n_m4`: for $d\ge2$ and $0<s<d/2$, the Branson--Graham--Zworski conformal fractional Laplacian $P_s^{S^d}$ is positive self-adjoint of order $2s$ with spectrum (0.2); its multiplicity is $m_l$; and it is conformally covariant of bidegree
$$
P_s^{e^{2\omega}g}=e^{-(d/2+s)\omega}P_s^g e^{(d/2-s)\omega}.
\tag{1.1}
$$
We also use the archived values $\zeta_{P_s^{S^d}}(0)=Q_d(s)$ from `swarm_smy53ro7n_m4` (Theorem 5), in particular
$$
Z_4(s)=\frac{s^2(3s^2-5)}{180}.
\tag{1.2}
$$
The archived $S^2$ determinant formula (`swarm_smy53ro7n_m4`, eq. (0.5)) and the archived primed Paneitz determinant on $S^4$ (`swarm_smy50crzj_m1`, eq. (0.7)) are used only as consistency checks in §3 and §4, not re-proved as new.

**(A2) Classical Stirling expansion with Binet remainder.** For fixed real $a_0,b_0$ and every integer $N\ge1$, as $x\to+\infty$,
$$
\log\Gamma(x+a_0)-\log\Gamma(x+b_0)
=(a_0-b_0)\log x+\sum_{n=1}^{N}\frac{(-1)^{n+1}[B_{n+1}(a_0)-B_{n+1}(b_0)]}{n(n+1)x^n}
+R_N(x;a_0,b_0),
\tag{1.3}
$$
with $|R_N(x;a_0,b_0)|\le C_N(a_0,b_0)x^{-N-1}$ for $x\ge1$, uniformly for $a_0,b_0$ in compact sets (DLMF 5.11.2--5.11.3). With $a_0=\frac12+s$, $b_0=\frac12-s$, Bernoulli's reflection identity $B_n(1-z)=(-1)^nB_n(z)$ gives only even inverse powers:
$$
\log\lambda_l(s)=2s\log x+\sum_{m\ge1}d_m(s)x^{-2m}+O(x^{-2M-2}),
\tag{1.4}
$$
with $d_m(s)$ as in (0.4), for every truncation order. The first coefficients are
$$
d_1(s)=\frac{s(\frac14-s^2)}{3},\quad
d_2(s)=-\frac{s(2s-1)(2s+1)(12s^2-7)}{480},\quad
d_3(s)=-\frac{s(2s-1)(2s+1)(48s^4-72s^2+31)}{4032}.
\tag{1.5}
$$
At $s=\frac12$, $d_m(\frac12)=0$ for all $m\ge1$ because $B_{2m+1}(1)=0$ for odd $2m+1>1$.

**(A3) Hurwitz zeta data.** $\zeta_H(w,a)$ is meromorphic with a single simple pole at $w=1$:
$$
\zeta_H(1+\varepsilon,a)=\frac{1}{\varepsilon}-\psi(a)+O(\varepsilon),
\qquad
\partial_w\zeta_H(0,a)=\log\Gamma(a)-\frac12\log(2\pi).
\tag{1.6}
$$
We use $\zeta_H(-n,a)=-B_{n+1}(a)/(n+1)$, $\zeta_H(w,1)=\zeta_R(w)$, and
$\zeta_R'(-2)=-\zeta(3)/(4\pi^2)$, $\zeta_R'(-4)=3\zeta(5)/(4\pi^4)$, $\zeta_R'(-1)=\frac1{12}-\log A_G$.

**(A4) Canonical trace / Wodzicki residue relation.** For a positive admissible classical pseudodifferential operator $A_g$ of order $\alpha>0$ with conformal bidegree $(a,b)$, the archived canonical-trace lemma (`swarm_smy52f1ow_m2`, Lemma 1; `swarm_smy53ro7n_m4`, (1.2)) gives
$$
\delta_f\log\det\nolimits_\zeta A_g
=(a-b)\operatorname{tr}^{A_g}(f)
=-\frac{a-b}{\alpha}\operatorname{res}(f\log A_g),
\qquad
\operatorname{res}(\log A_g)=-\alpha\,\zeta_{A_g}(0).
\tag{1.7}
$$
For $A_g=P_s^{S^d}$ of order $\alpha=2s$ on a $d$-manifold with $(a,b)=(d/2-s,d/2+s)$, one has $a-b=-2s=-\alpha$, hence
$$
\delta_f\log\det\nolimits_\zeta P_s^g
=\operatorname{res}\bigl(f\log P_s^g\bigr)
=\int_M f(x)\,\rho_s^g(x)\,d\mathrm{vol}_g(x).
\tag{1.8}
$$
This is used only in §5.

---

## 2. Proof of Theorem 1: the general-$d$ determinant formula

Throughout this section fix $d\ge2$, $0<s<d/2$, and an integer $M>\frac d2$. Write $a=\frac{d-1}{2}$, $x_l=l+a$. Since $x_l+\frac12-s=l+\frac d2-s>0$ for all $l\ge0$, all $\lambda_l(s)>0$, as assumed.

### 2.1 Meromorphic continuation

For $\operatorname{Re}w>d/(2s)$ the series
$$
F_s(w):=\zeta_{P_s}(w)
=\sum_{l\ge0}m_d(x_l)\lambda_l(s)^{-w}
=\sum_{l\ge0}m_d(x_l)x_l^{-2sw}e^{-w\sigma_s(x_l)}
\tag{2.1}
$$
converges absolutely. By (1.4), for $x\ge a$ and $|w|$ in a small neighbourhood of $0$,
$$
e^{-w\sigma_s(x)}
=\sum_{m=0}^{M-1}e_m(w)x^{-2m}+R_M(x,w),
\tag{2.2}
$$
where $e_m$ satisfy (0.6) and
$$
|R_M(x,w)|\le C_M(|w|+|w|^2)x^{-2M}
\qquad(x\ge a,\ |w|\le w_0).
\tag{2.3}
$$
Inserting (2.2) into (2.1) and using
$\sum_{l\ge0}x_l^{r-2sw-2m}=\zeta_H(2sw+2m-r,a)$ (initially for large $\operatorname{Re}w$, then by analytic continuation) gives
$$
F_s(w)
=\sum_{m=0}^{M-1}e_m(w)\sum_{r=0}^{d-1}p_r\,\zeta_H(2sw+2m-r,a)
+\sum_{l\ge0}m_d(x_l)x_l^{-2sw}R_M(x_l,w).
\tag{2.4}
$$
The last series is holomorphic in a neighbourhood of $w=0$: by (0.1) and (2.3) its summand is bounded by
$$
C\,m_d(x_l)x_l^{-2s\operatorname{Re}w}(|w|+|w|^2)x_l^{-2M}
=O\bigl((|w|+|w|^2)x_l^{d-1-2M-s\operatorname{Re}w}\bigr),
\tag{2.5}
$$
and $d-1-2M<-1$ because $M>d/2$. Thus (2.4) gives the meromorphic continuation of $F_s$ to a neighbourhood of $w=0$.

### 2.2 Differentiation at $w=0$

At $w=0$ the tail vanishes since $R_M(x,0)=0$. Differentiating (2.4) at $w=0$ term by term:

* **$m=0$.** $e_0=1$, so the derivative is
  $$
  2s\sum_{r=0}^{d-1}p_r\,\partial_w\zeta_H(-r,a).
  \tag{2.6}
  $$
* **$m\ge1$, $r\ne 2m-1$.** Here $\zeta_H(2sw+2m-r,a)$ is regular at $w=0$; using $e_m(0)=0$ and $e_m'(0)=-d_m$, the derivative is
  $$
  -p_r\,d_m(s)\,\zeta_H(2m-r,a).
  \tag{2.7}
  $$
* **$m\ge1$, $r=2m-1$.** This is the pole case. Using (1.6) with $z=2sw$,
  $$
  \zeta_H(1+2sw,a)=\frac{1}{2sw}-\psi(a)+O(w).
  \tag{2.8}
  $$
  Together with $e_m(w)=-w\,d_m+\frac{w^2}{2}e_m''(0)+O(w^3)$,
  $$
  e_m(w)\zeta_H(1+2sw,a)
  =-\frac{d_m(s)}{2s}
   +w\left(d_m(s)\psi(a)+\frac{e_m''(0)}{4s}\right)+O(w^2),
  \tag{2.9}
  $$
  so the derivative at $0$ is
  $$
  p_{2m-1}\left(d_m(s)\psi(a)+\frac{e_m''(0)}{4s}\right).
  \tag{2.10}
  $$
  Only $m$ with $2m-1\le d-1$ and $m\le M-1$ occur.
* **Tail.** Since $R_M(x,0)=0$,
  $$
  \partial_wR_M(x,0)
  =-\sigma_s(x)+\sum_{m=1}^{M-1}d_m(s)x^{-2m},
  \tag{2.11}
  $$
  and the derivative of the tail at $0$ is the convergent series
  $$
  \sum_{l\ge0}m_d(x_l)\left[-\sigma_s(x_l)+\sum_{m=1}^{M-1}d_m(s)x_l^{-2m}\right].
  \tag{2.12}
  $$

Collecting (2.6)--(2.12) gives $-F_s'(0)$, i.e. the boxed formula (0.7). The series in (0.7) has summand
$$
m_d(x_l)\left(\sigma_s(x_l)-\sum_{m=1}^{M-1}d_m(s)x_l^{-2m}\right)
=O(x_l^{d-1-2M})=O(l^{d-1-2M}),
\tag{2.13}
$$
which is absolutely summable since $d-1-2M<-1$. Changing $M$ only transfers finitely many asymptotic terms between the explicit Hurwitz sums and this remainder, so (0.7) is independent of the admissible $M$. This proves Theorem 1. $\square$

---

## 3. Explicit new dimensions, special orders, and consistency checks

### 3.1 Reduction to the archived $S^2$ formula

For $d=2$, $a=\frac12$, $m_2(x)=2x$ ($p_1=2$), and $M\ge2$. Formula (0.7) becomes
$$
\log\det\nolimits_\zeta P_s^{S^2}
=-4s\,\partial_w\zeta_H(-1,\tfrac12)-2d_1(s)\psi(\tfrac12)
+2\sum_{m=2}^{M-1}d_m(s)\zeta_H(2m-1,\tfrac12)
+2\sum_{k\ge0}\left[x_k\sigma_s(x_k)-\sum_{m=1}^{M-1}\frac{d_m(s)}{x_k^{2m-1}}\right],
\tag{3.1}
$$
which is exactly eq. (0.5) of archived `swarm_smy53ro7n_m4`. In particular at $s=\frac12$ it gives $\log\det_\zeta P_{1/2}^{S^2}=\frac{\log2}{12}+\frac1{12}-\log A_G$, matching the archived closed form.

### 3.2 Corollary 1 ($S^3$)

For $d=3$, $a=1$, $m_3(x)=x^2$ ($p_2=1$). No pole terms occur (all odd $p_r$ vanish). Formula (0.7) gives, for every integer $M\ge2$,
$$
\boxed{
\log\det\nolimits_\zeta P_s^{S^3}
=-2s\,\zeta_R'(-2)
+\sum_{m=1}^{M-1}d_m(s)\,\zeta_R(2m-2)
+\sum_{l=0}^{\infty}(l+1)^2\left[\sigma_s(l+1)
-\sum_{m=1}^{M-1}\frac{d_m(s)}{(l+1)^{2m}}\right].
}
\tag{3.2}
$$
Here $\zeta_R'(-2)=-\zeta(3)/(4\pi^2)$ and $\zeta_R(0)=-\frac12$; for $m\ge2$, $\zeta_R(2m-2)$ is a rational multiple of $\pi^{2m-2}$. At $s=\frac12$ all $d_m$ and $\sigma_s$ vanish, giving (0.9):
$$
\log\det\nolimits_\zeta P_{1/2}^{S^3}
=-2\cdot\frac12\,\zeta_R'(-2)
=\frac{\zeta(3)}{4\pi^2}=0.03044845705839327078025153\ldots .
\tag{3.3}
$$

### 3.3 Corollary 2 ($S^4$)

For $d=4$, $a=\frac32$, $m_4(x)=\frac13x^3-\frac1{12}x$, so $p_1=-\frac1{12}$, $p_3=\frac13$. The pole cases are $(m,r)=(1,1)$ and $(2,3)$; $e_1''(0)=0$, $e_2''(0)=d_1(s)^2$. For every $M\ge3$, formula (0.7) is
$$
\boxed{
\begin{aligned}
\log\det\nolimits_\zeta P_s^{S^4}
={}&\frac{s}{6}\,\partial_w\zeta_H(-1,\tfrac32)
-\frac{2s}{3}\,\partial_w\zeta_H(-3,\tfrac32)\\
&+\frac13 d_1(s)\,\zeta_H(-1,\tfrac32)
-\frac1{12}d_2(s)\,\zeta_H(3,\tfrac32)\\
&+\sum_{m=3}^{M-1}d_m(s)\left[-\frac1{12}\zeta_H(2m-1,\tfrac32)
+\frac13\zeta_H(2m-3,\tfrac32)\right]\\
&+\frac1{12}d_1(s)\psi(\tfrac32)
-\frac13 d_2(s)\psi(\tfrac32)
-\frac{d_1(s)^2}{12s}\\
&+\sum_{l=0}^{\infty}m_4(l+\tfrac32)
\left[\sigma_s(l+\tfrac32)-\sum_{m=1}^{M-1}\frac{d_m(s)}{(l+\tfrac32)^{2m}}\right].
\end{aligned}}
\tag{3.4}
$$
At $s=\frac12$, all $d_m$, $\sigma$ and tail vanish, so
$$
\log\det\nolimits_\zeta P_{1/2}^{S^4}
=\frac1{12}\partial_w\zeta_H(-1,\tfrac32)-\frac13\partial_w\zeta_H(-3,\tfrac32)
=0.0058138619438976132164552306353615843456\ldots .
\tag{3.5}
$$
The closed Hurwitz form (3.5) uses only the archived primary Hurwitz zeta and is new for this dimension.

### 3.4 Corollary 3 (all even/odd $d$ at $s=\frac12$; $S^5$ closed value)

At $s=\frac12$, $d_m(\frac12)=0$ and $\sigma_{1/2}(x)=0$ exactly. Hence for every $d\ge2$ and every admissible $M$,
$$
\log\det\nolimits_\zeta P_{1/2}^{S^d}
=-\sum_{r=0}^{d-1}p_r\,\partial_w\zeta_H\!\left(-r,\frac{d-1}{2}\right).
\tag{3.6}
$$
For odd $d=2n+1$, $a=n$ is a positive integer, $m_d$ is even, and derivatives of $\zeta_H(w,n)=\zeta_R(w)-\sum_{k=1}^{n-1}k^{-w}$ reduce (3.6) to Riemann zeta derivatives at nonpositive even integers, which are rational multiples of positive odd zeta values. In particular for $d=5$, $m_5(x)=\frac1{12}(x^4-x^2)$ ($p_4=\frac1{12},p_2=-\frac1{12}$), so
$$
\log\det\nolimits_\zeta P_{1/2}^{S^5}
=-\frac1{12}\bigl(\partial_w\zeta_H(-4,2)-\partial_w\zeta_H(-2,2)\bigr)
=-\frac1{12}\bigl(\zeta_R'(-4)-\zeta_R'(-2)\bigr),
\tag{3.7}
$$
and using $\zeta_R'(-2)=-\zeta(3)/(4\pi^2)$, $\zeta_R'(-4)=3\zeta(5)/(4\pi^4)$ gives (0.10):
$$
\log\det\nolimits_\zeta P_{1/2}^{S^5}
=-\frac{\zeta(3)}{48\pi^2}-\frac{\zeta(5)}{16\pi^4}
=-0.00320268904238849125507901677249534\ldots .
\tag{3.8}
$$

### 3.5 Corollary 4 (small-$s$ and critical limits)

**(i) Small $s$.** In (0.7), $d_m(s)=O(s)$ as $s\to0$, $\sigma_s(x)=O(s)$, and $e_m''(0)=O(s^2)$; hence every term is $O(s)$ and
$$
\log\det\nolimits_\zeta P_s^{S^d}=O(s)\longrightarrow0\qquad(s\downarrow0).
\tag{3.9}
$$
This is the zeta-regularized counterpart of $P_0=1$ formally.

**(ii) Critical limit on $S^4$.** For $d=4$, the constant mode has
$\lambda_0(s)=\Gamma(2+s)/\Gamma(2-s)\sim6(2-s)\to0$ as $s\uparrow2$, while all $l\ge1$ eigenvalues tend to those of the Paneitz operator $P_4^{S^4}$. Since the full zeta determinant factorizes as
$$
\det\nolimits_\zeta P_s^{S^4}=\lambda_0(s)\,\det\nolimits_\zeta' P_s^{S^4}
\qquad(0<s<2),
\tag{3.10}
$$
one has $\log\det_\zeta P_s^{S^4}-\log\lambda_0(s)\to\log\det'_\zeta P_4^{S^4}$. The archived value (`swarm_smy50crzj_m1`, eq. (0.7)) is
$$
\log\det\nolimits_\zeta' P_4^{S^4}
=-\frac43\zeta'(-3)-\frac{14}{3}\zeta'(-1)-\log6+\frac{79}{72}
=0.070256655119239156\ldots ;
\tag{3.11}
$$
the verification script checks that (3.4) reproduces (3.11) by a quadratic Richardson extrapolation at $s=2-\varepsilon$, $\varepsilon=0.01,0.004,0.001$, to $5\times10^{-8}$.

---

## 4. Numerical values from the exact series

The convergent exact formula (0.7) gives the following deterministic samples (values printed by `verify.py`; all digits are from the exact series, not numerical fits):

| $d$ | $s=\frac14$ | $s=\frac13$ | $s=\frac12$ | $s=\frac23$ | $s=\frac34$ |
|---|---|---|---|---|---|
| 3 | $0.00416835379\ldots$ | $0.00966366358\ldots$ | $0.03044845706\ldots$ | $0.06447963233\ldots$ | $0.08467363591\ldots$ |
| 4 | $0.00072098676\ldots$ | $0.00171357927\ldots$ | $0.00581386194\ldots$ | $0.01379768858\ldots$ | $0.01958652388\ldots$ |
| 5 | $-0.00046116558\ldots$ | $-0.00105526465\ldots$ | $-0.00320268904\ldots$ | $-0.00643889654\ldots$ | $-0.00820310513\ldots$ |

The $d=2$ row (archived) is included in the verification by matching at $s=\frac13$ to 25 digits and at $s=\frac12$ to the closed Glaisher formula.

---

## 5. Proposition 7: $Q$-curvature normalization and its sharp failure at $s=1$

### 5.1 The spherical normalization

Let $d=4$. The conformal fractional Laplacian $P_s^{S^4}$ has order $\alpha=2s$ and bidegree $(2-s,2+s)$, so (1.8) applies:
$$
\delta_f\log\det\nolimits_\zeta P_s^{S^4}
=\operatorname{res}\bigl(f\log P_s\bigr)
=\int_{S^4}f\,\rho_s\,dA .
\tag{5.1}
$$
Taking $f\equiv1$ and using $\operatorname{res}(\log P_s)=-2s\zeta_{P_s}(0)$ gives (0.12):
$$
\int_{S^4}\rho_s\,dA=-2s\,\zeta_{P_s^{S^4}}(0)
=-2s\frac{s^2(3s^2-5)}{180}.
\tag{5.2}
$$
Now on $\mathbb R^4$ (and on every conformally flat $4$-manifold) define the Branson $Q$-curvature and the Euler density by (0.11). On the unit round $S^4$,
$$
R=12,\qquad |\mathrm{Ric}|^2=36,\qquad |\mathrm{Riem}|^2=24,\qquad
Q_4=6,\qquad E_4=24,\qquad
\int_{S^4}Q_4\,dA=6\cdot\frac{8\pi^2}{3}=16\pi^2.
\tag{5.3}
$$
If one assumes that the same universal normalization is a pure multiple of $Q_4$, $\rho_s=C_sQ_4$, then (5.2)--(5.3) force
$$
C_s=\frac{-2s\zeta_{P_s}(0)}{16\pi^2}
=-\frac{s\,\zeta_{P_s}(0)}{8\pi^2}
=-\frac{s^3(3s^2-5)}{1440\pi^2},
\tag{5.4}
$$
which is (0.13). This fixes the spherical normalization and is consistent with all constant-conformal rescalings (it is equivalent to the archived Weyl law).

### 5.2 Exact local anomaly at $s=1$ and the obstruction

At $s=1$, $P_1^{S^4}$ is the conformal Laplacian
$$
P_1=-\Delta+\frac{d-2}{4(d-1)}R\Big|_{d=4}=-\Delta+\frac{R}{6}
=-\Bigl(\nabla^2+E\Bigr),\qquad E:=-\frac{R}{6}.
\tag{5.5}
$$
For a Laplace-type operator $L=-(\nabla^2+E)$ in dimension $4$, the classical Seeley--Gilkey heat coefficient is
$$
a_4(x)=\frac{1}{(4\pi)^2}\frac{1}{360}
\Bigl[60E_{;kk}+60RE+180E^2+12R_{;kk}+5R^2-2|\mathrm{Ric}|^2+2|\mathrm{Riem}|^2\Bigr].
\tag{5.6}
$$
Substituting $E=-R/6$ gives the exact simplification
$$
a_4(x)=\frac{1}{16\pi^2}\frac{1}{180}
\Bigl[\Box R+|\mathrm{Riem}|^2-|\mathrm{Ric}|^2\Bigr]
=\frac{1}{2880\pi^2}\Bigl(\Box R+|\mathrm{Riem}|^2-|\mathrm{Ric}|^2\Bigr).
\tag{5.7}
$$
Since $P_1$ is positive on $S^4$ (no zero mode), $\zeta_{P_1}(0)=\int_{S^4}a_4\,dA$; and the local Wodzicki-residue/heat-coefficient identity gives the density of $\operatorname{res}(f\log P_1)$ as $\rho_1=-2a_4$:
$$
\rho_1(x)=-\frac{1}{1440\pi^2}
\Bigl(\Box R+|\mathrm{Riem}|^2-|\mathrm{Ric}|^2\Bigr).
\tag{5.8}
$$
On a conformally flat $4$-metric (in particular on every metric in the conformal class of $S^4$), the Weyl tensor vanishes, so
$$
|\mathrm{Riem}|^2=2|\mathrm{Ric}|^2-\frac{R^2}{3},
\qquad
E_4=-2|\mathrm{Ric}|^2+\frac{2R^2}{3},
\qquad
Q_4=\frac14E_4-\frac16\Box R ,
\tag{5.9}
$$
and equivalently, writing $|\mathrm{Ric}|^2=|\mathrm{Ric}_0|^2+\frac{R^2}{4}$ with $|\mathrm{Ric}_0|$ the traceless Ricci tensor,
$$
Q_4^{\rm cf}=-\frac12|\mathrm{Ric}_0|^2+\frac{R^2}{24}-\frac16\Box R,
\qquad
E_4^{\rm cf}=-2|\mathrm{Ric}_0|^2+\frac{R^2}{6}.
\tag{5.10}
$$
Using (5.9) in (5.8) gives
$$
\rho_1
=\frac{1}{2880\pi^2}E_4-\frac{1}{1440\pi^2}\Box R
=\frac{1}{720\pi^2}Q_4-\frac{1}{2160\pi^2}\Box R .
\tag{5.11}
$$
This is (0.14). The $Q_4$-coefficient $1/(720\pi^2)$ is exactly the value $C_1$ forced by (5.4):
$$
C_1=-\frac{1\cdot(-1/90)}{8\pi^2}=\frac{1}{720\pi^2},
\tag{5.12}
$$
since $\zeta_{P_1^{S^4}}(0)=-1/90$. However, the exact local density (5.11) contains the nonzero multiple $-1/(2160\pi^2)$ of $\Box R$. A pure-$Q_4$ ansatz would set this coefficient to zero. Hence a universal pure-$Q_4$ normalization of the anomaly density of $P_s$ fails at $s=1$; the discrepancy is the conformally flat invariant direction $\Box R$, and the coefficients are explicit and sharp. Note also that on the unit round $S^4$ (where $\Box R=0$), both sides of (5.11) integrate to
$$
\int_{S^4}\rho_1\,dA=\frac{8\pi^2}{3}\cdot\frac{1}{120\pi^2}=\frac{1}{45}
=-2\zeta_{P_1^{S^4}}(0),
\tag{5.13}
$$
confirming the normalization of (5.4). This proves Proposition 7. $\square$

**Remark 5.1.** On a round $4$-sphere the $Q_4$ and $E_4$ values are proportional ($Q_4=E_4/4$), so sphere data alone can never distinguish a pure-$Q_4$ normalization from an $E_4/\Box R$ admixture. The local heat-kernel formula (5.7) resolves this: the coefficient of $\Box R$ in (5.11) is nonzero. This is why Proposition 7 is stated as a sharp obstruction rather than as a spherical fit.

---

## 6. What is proved, what is imported, and what is not claimed

**New results proved here.**

1. The general-$d$ exact convergent determinant formula (0.7) for $P_s^{S^d}$, all $d\ge2$, $0<s<d/2$, every $M>d/2$, with proof of meromorphic continuation and absolute convergence (Theorem 1).
2. Explicit new dimension formulas: $S^3$ (3.2), $S^4$ (3.4), all-$d$ $s=\frac12$ formula (3.6), and the new closed values (0.9), (0.10), (0.10') on $S^3,S^4,S^5$ (Corollaries 1--4).
3. Small-$s$ limit (3.9) and critical-order limit to the archived primed Paneitz determinant (0.10''), with an independent numerical Richardson check.
4. The explicit spherical $Q_4$ normalization $C_s=-s\zeta_{P_s^{S^4}}(0)/(8\pi^2)$ and the exact $s=1$ anomaly density (5.8)--(5.11), proving a sharp obstruction to a universal pure-$Q_4$ normalization (Proposition 7).

**Imported/classical (not new).** The definition, spectrum, positivity and conformal covariance of $P_s^{S^d}$; the archived $\zeta_{P_s^{S^d}}(0)=Q_d(s)$ and $S^2$ determinant; the canonical-trace/Wodzicki residue relation; the Stirling--Binet expansion; Hurwitz/Riemann zeta identities; the classical Seeley--Gilkey $a_4$ coefficient; the standard Branson $Q_4$ and Euler density formulas; and the archived primed $P_4$ determinant on $S^4$ (used as a check).

**Not claimed.** No claim of literature priority. No general-$d$ Polyakov formula for $d\ge3$ is proved here (the finite conformal variation is not computed beyond the spherical normalization and the exact $s=1$ local density). No treatment of orders $s\ge d/2$ beyond the critical zero-mode limit (0.10'') on $S^4$. No non-round metrics beyond the local conformally flat identity (5.9)--(5.11). No claim that pure $Q_4$ normalization holds at $s=2$; Proposition 7 only proves it fails at $s=1$ and gives the spherical normalization for all $0<s<2$.

---

## 7. Deterministic verification (`verify.py`)

`verify.py` uses `mpmath` (50-digit precision) and `sympy`. It runs in about 2 seconds and checks 22 items; its saved output `verify_output.txt` ends in `ALL CHECKS PASSED`. The checks are:

1. symbolic equality of the multiplicity polynomials $m_d(x)$ with closed forms for $d=2,\ldots,6$;
2. $d_m(\frac12)=0$ for $m=1,\ldots,8$ and agreement of the first three Bernoulli coefficients with the archived expansion;
3. reproduction of the archived $\zeta(0)$ formula for $d=2,4,6,8$ at three values of $s$;
4. $d=2,s=\frac13$ against the archived $S^2$ determinant to 25 digits, and $d=2,s=\frac12$ against $\frac{\log2}{12}+\frac1{12}-\log A_G$;
5. exact closed values: $d=3,s=\frac12$ against $\zeta(3)/(4\pi^2)$; $d=4,s=\frac12$ against the Hurwitz closed form; $d=5,s=\frac12$ against $-\zeta(3)/(48\pi^2)-\zeta(5)/(16\pi^4)$;
6. equality of the explicit $S^3$ and $S^4$ formulas (3.2), (3.4) with the general formula (0.7) at $s=0.3,0.7$;
7. $M$-independence ($M=8$ vs $M=10$) on $S^4$ at $s=\frac13$ and on $S^3$ at $s=\frac23$, to $10^{-38}$;
8. the critical limit $s\uparrow2$ on $S^4$ by quadratic Richardson extrapolation against the archived $\log\det' P_4=0.070256655119239\ldots$;
9. the small-$s$ limit;
10. the $Q$-curvature identities: $Q_4=E_4/4-\Box R/6$ on conformally flat metrics, round-sphere values $Q_4=6,E_4=24$, integrals $16\pi^2,64\pi^2$, the exact decomposition (5.11), the integral identity (5.13), the forced coefficient $C_1$, and $C_s\int Q_4=-2s\zeta(0)$ at three values of $s$.
