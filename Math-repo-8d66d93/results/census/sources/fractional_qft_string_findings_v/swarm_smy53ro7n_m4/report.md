# Exact zeta values, determinants and Polyakov data for the conformal fractional Laplacian $P_s$ on round spheres

**Swarm `smy53ro7n`, member `m4`, direction `d1` (target Q7).**

**Status.** Complete proofs of Theorems 1–5 and Corollaries 1–7 below. The deterministic numerical verification is in `verify.py`; its saved output `verify_output.txt` ends with `ALL CHECKS PASSED` (42 checks). All imported classical and archived inputs are identified in §1 and separated in `sources.md`. The report does not re-prove any archived result: the archived $s=\frac12$ determinant/anomaly/Polyakov formulas and the archived $P_4$ values on $S^4,S^6$ are used only as consistency checks. No literature-priority claim is made.

---

## 0. Summary of results

Let $S^d\subset\mathbb R^{d+1}$ be the unit round sphere, $d\ge2$, with nonpositive Laplace–Beltrami operator $\Delta_{S^d}$, and put
$$
\mathcal A:=\sqrt{-\Delta_{S^d}+\Bigl(\frac{d-1}{2}\Bigr)^2},
\qquad
x_l:=l+\frac{d-1}{2}\quad(l\ge0),
\qquad
\mathcal A Y_l=x_lY_l
$$
on spherical harmonics $Y_l$ of degree $l$. The conformal fractional Laplacian of order $2s$ is the Branson–Graham–Zworski spectral multiplier (imported: archived `swarm_smy45encj_m5`, eqs. (1.1)–(1.2); `swarm_smy52f1ow_m2`, (1.1))
$$
P_s^{S^d}:=\frac{\Gamma(\mathcal A+\frac12+s)}{\Gamma(\mathcal A+\frac12-s)},
\qquad
P_s^{S^d}Y_l=\lambda_l(s)Y_l,
\qquad
\lambda_l(s)=\frac{\Gamma(l+\frac d2+s)}{\Gamma(l+\frac d2-s)}
=\frac{\Gamma(x_l+\frac12+s)}{\Gamma(x_l+\frac12-s)} .
\tag{0.1}
$$
For $0<s<d/2$, $P_s^{S^d}$ is positive self-adjoint of order $2s$ with $\lambda_l(s)>0$ for all $l\ge0$. Write
$$
\zeta_{P_s}(w):=\operatorname{Tr}\bigl(P_s^{-w}\bigr)
=\sum_{l\ge0} m_l\,\lambda_l(s)^{-w}
\quad(\operatorname{Re}w>d/(2s)),
\qquad
\log\det\nolimits_\zeta P_s:=-\zeta_{P_s}'(0),
\tag{0.2}
$$
with $m_l=\dim\mathcal H_l(S^d)=\frac{(2l+d-1)(l+d-2)!}{l!(d-1)!}$. All continuations below are the meromorphic continuations of these spectral zeta functions; logs use the principal branch (all $\lambda_l(s)>0$ in the stated ranges).

The new results are:

1. **Exact $\zeta(0)$ on $S^2$ for every $0<s<1$ (Theorem 1).**
   $$
   \boxed{\ \zeta_{P_s^{S^2}}(0)=\frac{s^2}{3}\ }
   \tag{0.3}
   $$
   In particular $\zeta_{P_s}(w)$ is regular at $w=0$.

2. **Exact determinant formula on $S^2$ for every $0<s<1$ (Theorem 2).** With $x_k=k+\frac12$,
   $\sigma_k(s)=\log\lambda_k(s)-2s\log x_k$,
   $$
   d_m(s):=-\frac{2B_{2m+1}(\frac12+s)}{2m(2m+1)}\qquad(m\ge1),
   \tag{0.4}
   $$
   and any integer $M\ge2$,
   $$
   \boxed{\ 
   \begin{aligned}
   \log\det\nolimits_\zeta P_s
   ={}&-4s\,\zeta_H'(-1,\tfrac12)-2d_1(s)\psi(\tfrac12)
     +2\sum_{m=2}^{M-1}d_m(s)\,\zeta_H(2m-1,\tfrac12)\\
   &+2\sum_{k=0}^{\infty}\Bigl[x_k\,\sigma_k(s)-\sum_{m=1}^{M-1}d_m(s)\,x_k^{\,1-2m}\Bigr].
   \end{aligned}\ }
   \tag{0.5}
   $$
   The series converges absolutely, like $\sum_k k^{-(2M-1)}$, and (0.5) is independent of $M\ge2$. At $s=\frac12$ it reduces to the archived $\log\det_\zeta P_{1/2}=\frac{\log2}{12}+\frac1{12}-\log A_G$. Explicit values at rational $s$ are given in §6.

3. **Exact functional equation and symmetric determinant (Theorem 3).** For $0<s<1$,
   $$
   \lambda_k(s)\lambda_k(1-s)=(k+s)(k+1-s)=x_k^2-(s-\tfrac12)^2.
   \tag{0.6}
   $$
   With $C_a$ the operator with eigenvalues $k+a$ (multiplicity $2k+1$),
   $$
   \log\det\nolimits_\zeta C_a=-2\zeta_H'(-1,a)-(1-2a)\bigl(\log\Gamma(a)-\tfrac12\log(2\pi)\bigr),
   \tag{0.7}
   $$
   and
   $$
   \boxed{\ 
   \log\det\nolimits_\zeta P_s+\log\det\nolimits_\zeta P_{1-s}
   =\log\det\nolimits_\zeta C_s+\log\det\nolimits_\zeta C_{1-s}+2\bigl(s-\tfrac12\bigr)^2.
   \ }
   \tag{0.8}
   $$
   In particular the right side of (0.8) is a closed expression in Hurwitz-zeta derivatives and $\log\Gamma$, explicitly
   $$
   \log\det\nolimits_\zeta P_s+\log\det\nolimits_\zeta P_{1-s}
   =-2\zeta_H'(-1,s)-2\zeta_H'(-1,1-s)
   -(1-2s)\log\Gamma(s)-(2s-1)\log\Gamma(1-s)
   +2\bigl(s-\tfrac12\bigr)^2.
   \tag{0.9}
   $$

4. **Full conformal anomaly and Polyakov formula on $S^2$ for every $0<s<1$ (Theorem 4).** For every $f,\omega\in C^\infty(S^2)$,
   $$
   \left.\frac{d}{dt}\right|_{t=0}\log\det\nolimits_\zeta P_s^{e^{2tf}g}
   =-\frac{s^3}{12\pi}\int_{S^2}f\,R_g\,dA_g,
   \qquad
   \rho_s^g=-\frac{s^3}{12\pi}R_g,
   \tag{0.10}
   $$
   and
   $$
   \boxed{\ 
   \log\frac{\det_\zeta P_s^{e^{2\omega}g}}{\det_\zeta P_s^{g}}
   =-\frac{s^3}{12\pi}\int_{S^2}\bigl(2\omega+|\nabla_g\omega|_g^2\bigr)\,dA_g.
   \ }
   \tag{0.11}
   $$
   At $s=\frac12$, (0.10)–(0.11) reduce to the archived full $P_{1/2}$ anomaly/Polyakov results of `swarm_smy52f1ow_m2`. Consequences for general $s$: constant Weyl scaling $\omega=\sigma$ gives exponent $-2s^3/3$; the Möbius factors $\omega_a(x)=\log\frac{1-|a|^2}{1-2a\cdot x+|a|^2}$ leave the determinant invariant; for $\omega=a\cos\theta$,
   $$
   \log\frac{\det_\zeta P_s^{e^{2a\cos\theta}g}}{\det_\zeta P_s^g}=-\frac{2s^3a^2}{9};
   \tag{0.12}
   $$
   for a normalized degree-$l$ spherical harmonic $\omega$,
   $$
   \left.\frac{d^2}{dt^2}\right|_{t=0}\log\det\nolimits_\zeta P_s^{e^{2t\omega}g}
   =-\frac{s^3\,l(l+1)}{6\pi}.
   \tag{0.13}
   $$

5. **Exact $\zeta(0)$ on every round sphere $S^d$ (Theorem 5).** Let $d\ge2$, $0<s<d/2$, and write the multiplicity polynomial as
   $$
   m_d(x):=\frac{2x}{(d-1)!}\prod_{j=1}^{d-2}\Bigl(x-\frac{d-1}{2}+j\Bigr)
   =:\sum_{r=0}^{d-1}p_r x^r .
   \tag{0.14}
   $$
   Then
   $$
   \boxed{\ 
   \zeta_{P_s^{S^d}}(0)
   =\sum_{r=0}^{d-1}p_r\,\zeta_H\!\Bigl(-r,\frac{d-1}{2}\Bigr)
   -\frac{1}{2s}\sum_{\substack{m\ge1\\ 2m-1\le d-1}}p_{2m-1}\,d_m(s).
   \ }
   \tag{0.15}
   $$
   For odd $d$ the right side vanishes identically. For even $d=2n$, $Q_{2n}(s):=\zeta_{P_s^{S^{2n}}}(0)$ is the polynomial in $s^2$ of degree $n$:
   $$
   \begin{aligned}
   Q_2(s)&=\frac{s^2}{3},\\
   Q_4(s)&=\frac{s^2(3s^2-5)}{180},\\
   Q_6(s)&=\frac{s^2(3s^4-21s^2+28)}{7560},\\
   Q_8(s)&=\frac{s^2(5s^6-90s^4+441s^2-540)}{907200}.
   \end{aligned}
   \tag{0.16}
   $$
   At the critical order $s=d/2$ (even $d$) the constant mode has eigenvalue $0$; the primed zeta value is
   $$
   \zeta_{P_{d/2}^{S^d}}^{\mathrm{primed}}(0)=Q_d(d/2)-1.
   \tag{0.17}
   $$
   Consequences: $Q_6(2)=-\frac4{945}$ and $Q_4(2)-1=-\frac{38}{45}$, recovering the archived $P_4$ values on $S^6$ and $S^4$; and under a constant rescaling $g\mapsto R^2g$,
   $$
   \log\det\nolimits_\zeta P_s^{S^d,R^2g}
   =\log\det\nolimits_\zeta P_s^{S^d,g}-2s\,Q_d(s)\log R .
   \tag{0.18}
   $$

The proof of $\zeta(0)$ is local (it uses only finitely many Stirling coefficients), while the determinant formula is a convergent remainder formula. The Polyakov extension (0.11) is obtained by inserting the new value (0.3) into the general-order canonical-trace relation of the archived report `swarm_smy52f1ow_m2`; no re-proof of the $s=\frac12$ archived theorem is involved.

---

## 1. Setup, imported facts, and the Stirling lemma

### 1.1 Imported archived and classical inputs

**(I1) Spectrum, positivity, conformal covariance.** From archived `swarm_smy45encj_m5` (eqs. (1.1)–(1.3)) and `swarm_smy50crzj_m2`: for $d\ge1$ and $0<s<d/2$, $P_s^{S^d}=\Gamma(\mathcal A+\frac12+s)/\Gamma(\mathcal A+\frac12-s)$ is positive self-adjoint of order $2s$ with spectrum (0.1); its multiplicity on degree $l$ is $m_l$; and it is conformally covariant of bidegree $(a,b)=(\frac{d-2s}{2},\frac{d+2s}{2})$:
$$
P_s^{e^{2\omega}g}=e^{-(d/2+s)\omega}P_s^{g}e^{(d/2-s)\omega}.
\tag{1.1}
$$
On $S^2$ this is $P_s^{e^{2\omega}g}=e^{-(1+s)\omega}P_s^g e^{(1-s)\omega}$, as in `swarm_smy52f1ow_m2` (1.3). For $d=2,s=\frac12$, the archived spectrum is $\lambda_k=k+\frac12$, $\zeta_P(0)=\frac1{12}$, and $\det_\zeta P=\frac{2^{1/12}e^{1/12}}{A_G}$ (`swarm_smy50crzj_m2`, Theorem 2).

**(I2) Canonical-trace anomaly lemma and two-dimensional residue classification.** From `swarm_smy52f1ow_m2`, Lemmas 1–2 (after Paycha–Rosenberg, Kontsevich–Vishik, Wodzicki, Okikiolu): if $g\mapsto A_g$ is a smooth family of positive classical pseudodifferential operators of fixed order $\alpha>0$, with $A_{e^{2f}g}=e^{-bf}A_g e^{af}$, then for every $f\in C^\infty(M)$
$$
\delta_f\log\det\nolimits_\zeta A_g
=(a-b)\operatorname{tr}^{A_g}(f)
=-\frac{a-b}{\alpha}\operatorname{res}(f\log A_g).
\tag{1.2}
$$
Moreover, on a closed surface, $\operatorname{res}(f\log A_g)=\int_M f\,\rho_A^g\,dvol_g$, where $\rho_A^g$ is a natural scalar of mass dimension $2$; in the conformal class of the round sphere it must be a constant multiple of $R_g$:
$$
\rho_A^g=C_A\,R_g,\qquad 8\pi C_A=-2\alpha\,\zeta_A(0)\quad(d=2,\ \text{unit }S^2),
\tag{1.3}
$$
because $\int_{S^2}R\,dA=8\pi$ and $\operatorname{res}(\log A)=-\alpha\,\zeta_A(0)$. Equations (1.2)–(1.3) are used in §5 in exactly the form established in `swarm_smy52f1ow_m2`; the only new input there is the explicit general-$s$ value (0.3).

**(I3) Stirling expansion with Binet remainder (classical).** For fixed real $a,b$ and every integer $N\ge1$, as $x\to+\infty$,
$$
\log\Gamma(x+a)-\log\Gamma(x+b)
=(a-b)\log x+\sum_{n=1}^{N}\frac{(-1)^{n+1}\bigl[B_{n+1}(a)-B_{n+1}(b)\bigr]}{n(n+1)\,x^n}
+R_N(x;a,b),
\tag{1.4}
$$
with $|R_N(x;a,b)|\le C_N(a,b)\,x^{-N-1}$ for $x\ge1$, uniformly for $a,b$ in compact sets. This is the standard Stirling series with the Binet integral remainder (DLMF 5.11.2–5.11.3). We shall use (1.4) only with $a=\frac12+s$, $b=\frac12-s$.

**(I4) Hurwitz zeta data (classical).** Hurwitz zeta $\zeta_H(w,a)=\sum_{n\ge0}(n+a)^{-w}$ ($\operatorname{Re}w>1$) is meromorphic with a single simple pole at $w=1$:
$$
\zeta_H(1+\varepsilon,a)=\frac1\varepsilon-\psi(a)+O(\varepsilon),
\qquad
\zeta_H'(0,a)=\log\Gamma(a)-\tfrac12\log(2\pi),
\tag{1.5}
$$
and $\zeta_H(-1,\frac12)=\frac1{24}$, $\zeta_H(s,\frac12)=(2^s-1)\zeta_R(s)$, $\zeta_H(s,\frac32)=(2^s-1)\zeta_R(s)-2^s$, with $\psi(\frac12)=-\gamma-2\log2$. We also use $\zeta_R'(-1)=\frac1{12}-\log A_G$ (Glaisier–Kinkelin), hence
$$
\zeta_H'(-1,\tfrac12)=-\frac{\log2}{24}-\frac1{24}+\frac12\log A_G .
\tag{1.6}
$$

**(I5) Multiplicative anomaly formula (classical).** For positive elliptic classical pseudodifferential operators $A,B$ of positive integer orders $a,b$ (commuting or not, on a closed manifold),
$$
\log\det\nolimits_\zeta(AB)-\log\det\nolimits_\zeta A-\log\det\nolimits_\zeta B
=\frac{1}{2ab(a+b)}\,\operatorname{res}\!\Bigl(\bigl[\log(A^bB^{-a})\bigr]^2\Bigr)
\tag{1.7}
$$
(Wodzicki; Kontsevich–Vishik; see Paycha–Rosenberg and `swarm_smy52f1ow_m1`, eq. (4.12) for the same convention). In dimension $2$ the residue picks out the order $-2$ symbol, so the residue of an operator of order $\le-4$ is zero. Formula (1.7) is used only in Theorem 3; all its consequences used here are also checked numerically in `verify.py`.

### 1.2 Asymptotic coefficients of $\log\lambda_l(s)$

**Lemma 1.** Fix $0<s<d/2$ and put $x=x_l=l+\frac{d-1}{2}$. Then, for every integer $M\ge1$,
$$
\log\lambda_l(s)=2s\log x+\sum_{m=1}^{M}d_m(s)\,x^{-2m}+O_s(x^{-2M-2}),
\qquad x\to\infty,
\tag{1.8}
$$
where
$$
d_m(s)=-\frac{2B_{2m+1}(\frac12+s)}{2m(2m+1)} .
\tag{1.9}
$$
In particular the expansion contains only even inverse powers of $x$. The first coefficients are
$$
\begin{aligned}
d_1(s)&=\frac{s(\frac14-s^2)}{3},\\
d_2(s)&=-\frac{s(2s-1)(2s+1)(12s^2-7)}{480},\\
d_3(s)&=-\frac{s(2s-1)(2s+1)(48s^4-72s^2+31)}{4032},\\
d_4(s)&=-\frac{s(2s-1)(2s+1)(320s^6-880s^4+956s^2-381)}{46080}.
\end{aligned}
\tag{1.10}
$$

**Proof.** Apply (1.4) with $a=\frac12+s$, $b=\frac12-s$ to $\log\lambda_l(s)=\log\Gamma(x+a)-\log\Gamma(x+b)$. Since $a-b=2s$, the leading term is $2s\log x$. By the Bernoulli reflection identity $B_m(1-z)=(-1)^mB_m(z)$, with $z=\frac12+s$ and $1-z=\frac12-s$, one has
$$
B_{n+1}(\tfrac12-s)=(-1)^{n+1}B_{n+1}(\tfrac12+s).
$$
Hence $B_{n+1}(\frac12+s)-B_{n+1}(\frac12-s)=\bigl[1-(-1)^{n+1}\bigr]B_{n+1}(\frac12+s)$, which vanishes for odd $n$ and equals $2B_{n+1}(\frac12+s)$ for even $n=2m$. Thus only $n=2m$ survives, with coefficient
$(-1)^{2m+1}\cdot2B_{2m+1}(\frac12+s)/(2m(2m+1))=-2B_{2m+1}(\frac12+s)/(2m(2m+1))=d_m(s)$. The bound on $R_N$ in (1.4) gives (1.8). $\square$

Note that at $s=\frac12$, $d_m(\frac12)=0$ for all $m\ge1$ because $B_{2m+1}(1)=0$ for odd $2m+1>1$; consistently, $\lambda_k(\frac12)=k+\frac12=x_k$ exactly.

---

## 2. Proof of Theorem 1: $\zeta_{P_s^{S^2}}(0)=s^2/3$

For $d=2$, $x_k=k+\frac12$ and $\lambda_k(s)=\Gamma(k+1+s)/\Gamma(k+1-s)>0$ for $0<s<1$. Define
$$
\sigma(x):=\log\lambda_k(s)-2s\log x_k\quad(x=x_k),
\tag{2.1}
$$
and, for $\operatorname{Re}w>1/s$ (where the series converges since $\lambda_k(s)\asymp k^{2s}$ by (1.8)),
$$
F_s(w):=\zeta_{P_s}(w)=\sum_{k\ge0}(2k+1)\lambda_k(s)^{-w}
=2\sum_{k\ge0}x_k^{1-2sw}e^{-w\sigma(x_k)}.
\tag{2.2}
$$
By Lemma 1 with $M=2$ and Taylor expansion in $w$,
$$
e^{-w\sigma(x)}=1-w\,d_1(s)x^{-2}+R_2(x,w),
\tag{2.3}
$$
where, for $x\ge\frac12$ and $|w|\le w_0$,
$$
|R_2(x,w)|\le C\,(|w|+|w|^2)\,x^{-4}.
\tag{2.4}
$$
Indeed $\sigma(x)=d_1(s)x^{-2}+O(x^{-4})$ by (1.8), and at the single point $x=\frac12$ (i.e. $k=0$) the bound is absorbed into $C$ since $\sigma(\frac12)$ is finite. Inserting (2.3) into (2.2) and using $\sum_{k\ge0}x_k^{1-2sw}=\zeta_H(2sw-1,\frac12)$ and $\sum_{k\ge0}x_k^{-1-2sw}=\zeta_H(2sw+1,\frac12)$ (valid initially for $\operatorname{Re}w>1/s$ and then by analytic continuation) gives
$$
F_s(w)
=2\zeta_H(2sw-1,\tfrac12)
-2w\,d_1(s)\,\zeta_H(2sw+1,\tfrac12)
+2\sum_{k\ge0}x_k^{1-2sw}R_2(x_k,w).
\tag{2.5}
$$
Because $x_k^{1-2sw}R_2(x_k,w)=O((|w|+|w|^2)x_k^{-3-2s\operatorname{Re}w})$, the last series converges absolutely and locally uniformly for $|w|$ small and $\operatorname{Re}w$ in a neighbourhood of $0$. Hence (2.5) gives the meromorphic continuation of $F_s$ to a neighbourhood of $w=0$.

The only term that can have a pole at $w=0$ is the second one, and the pole cancels: by (1.5),
$$
\zeta_H(1+2sw,\tfrac12)=\frac{1}{2sw}-\psi(\tfrac12)+O(w),
$$
so $w\,\zeta_H(1+2sw,\frac12)\to\frac{1}{2s}$. The third sum vanishes at $w=0$ since $R_2(x,0)=0$. Therefore $F_s$ is regular at $w=0$ and
$$
F_s(0)=2\zeta_H(-1,\tfrac12)-\frac{d_1(s)}{s}.
$$
Using $\zeta_H(-1,\frac12)=\frac1{24}$ and $d_1(s)=s(\frac14-s^2)/3$,
$$
\zeta_{P_s}(0)=F_s(0)=\frac1{12}-\frac{\frac14-s^2}{3}=\frac{s^2}{3}.
\tag{2.6}
$$
This proves Theorem 1. $\square$

**Remark 2.1 (consistency at the endpoints).** At $s=\frac12$, (2.6) gives $\frac1{12}$, the archived value. As $s\uparrow1$, (2.6) tends to $\frac13$, the unprimed heat coefficient $a_2$ of $-\Delta_{S^2}$; since $\lambda_0(s)=\Gamma(1+s)/\Gamma(1-s)\to0$ as $s\uparrow1$, the primed zeta value at $s=1$ is $\frac13-1=-\frac23$, the archived primed Laplacian value. As $s\downarrow0$, (2.6) tends to $0$.

---

## 3. Proof of Theorem 2: exact determinant formula on $S^2$

Keep the notation (2.1)–(2.2). Fix an integer $M\ge2$. By Lemma 1, expand
$$
e^{-w\sigma(x)}=\sum_{m=0}^{M-1}e_m(w)\,x^{-2m}+R_M(x,w),
\tag{3.1}
$$
where $e_0(w)=1$ and, for $m\ge1$, $e_m(w)$ is a polynomial in $w$ with
$$
e_m(0)=0,\qquad e_m'(0)=-d_m(s),
\tag{3.2}
$$
and, for $x\ge\frac12$ and $|w|\le w_0$,
$$
|R_M(x,w)|\le C_M\,(|w|+|w|^2)\,x^{-2M}.
\tag{3.3}
$$
(Equation (3.2) follows by expanding $e^{-w\sigma}=1-w\sum_{m\ge1}d_mx^{-2m}+O(w^2)$; (3.3) follows from Lemma 1 with $N=2M$.)

Inserting (3.1) into (2.2) and continuing as in §2,
$$
F_s(w)=2\sum_{m=0}^{M-1}e_m(w)\,\zeta_H(2sw+2m-1,\tfrac12)
+2\sum_{k\ge0}x_k^{1-2sw}R_M(x_k,w).
\tag{3.4}
$$
For $M\ge2$ the last sum converges absolutely and locally uniformly near $w=0$: its summand is bounded by $C(|w|+|w|^2)x_k^{1-2M-2s\operatorname{Re}w}$ with $1-2M\le-3<-1$. Hence we may differentiate (3.4) at $w=0$.

We have already evaluated $F_s(0)$ in §2 (it is independent of $M$). For the derivative:

* $m=0$: derivative of $2\zeta_H(2sw-1,\frac12)$ is $4s\,\zeta_H'(-1,\frac12)$.
* $m=1$: using $e_1(w)=-w\,d_1+O(w^2)$ and (1.5),
  $$
  2e_1(w)\zeta_H(1+2sw,\tfrac12)
  =2(-w\,d_1+O(w^2))\Bigl(\frac{1}{2sw}-\psi(\tfrac12)+O(w)\Bigr)
  =-\frac{d_1}{s}+2w\,d_1\psi(\tfrac12)+O(w^2),
  $$
  so its derivative at $0$ is $2d_1(s)\psi(\frac12)$.
* $m\ge2$: $\zeta_H(2sw+2m-1,\frac12)$ is regular at $w=0$ ($\ge3$), and $e_m(0)=0$, so the derivative is $2e_m'(0)\zeta_H(2m-1,\frac12)=-2d_m(s)\zeta_H(2m-1,\frac12)$.
* The tail: since $R_M(x,0)=0$, differentiating at $w=0$ gives
  $$
  2\sum_{k\ge0}x_k\,\partial_w R_M(x_k,0)
  =2\sum_{k\ge0}\Bigl[-x_k\sigma(x_k)+\sum_{m=1}^{M-1}d_m(s)\,x_k^{1-2m}\Bigr],
  $$
  where we used $\partial_wR_M(x,0)=-\sigma(x)+\sum_{m=1}^{M-1}d_m(s)x^{-2m}$ from (3.1)–(3.2).

Combining these four contributions and using $\log\det_\zeta P_s=-F_s'(0)$ yields exactly (0.5). The summand of the final series behaves as
$$
x_k\sigma_k(s)-\sum_{m=1}^{M-1}d_m(s)x_k^{1-2m}
=\sum_{m=M}^{\infty}d_m(s)x_k^{1-2m}=O(x_k^{1-2M}),
$$
so the series converges absolutely like $\sum_k k^{-(2M-1)}$, and the identity holds for every integer $M\ge2$. $\square$

**Remark 3.1 ($s=\frac12$ check).** At $s=\frac12$, $d_m=0$ for $m\ge1$ and $\sigma_k=0$ (since $\lambda_k=\frac12+k=x_k$), so (0.5) gives $-4(\frac12)\zeta_H'(-1,\frac12)=-2\zeta_H'(-1,\frac12)$. By (1.6) this equals $\frac{\log2}{12}+\frac1{12}-\log A_G$, in exact agreement with the archived determinant. The derivative term $-\gamma$ etc. in the general formula collapses here because $d_1(\frac12)=0$.

**Remark 3.2 (small-$s$ behaviour).** Since $\sigma_k(s)\to0$ and $d_m(s)=O(s)$ as $s\to0$, formula (0.5) gives $\log\det_\zeta P_s\to0$ as $s\downarrow0$, consistent with $P_0=1$ formally. For $s\uparrow1$, the $k=0$ term $\lambda_0(s)\to0$ produces a logarithmic singularity of $\log\det_\zeta P_s$ (the determinant vanishes at the critical order); (0.5) is stated for $0<s<1$, away from $s=1$.

---

## 4. Proof of Theorem 3: functional equation and symmetric determinant

### 4.1 The eigenvalue product

By the functional equation $\Gamma(z+1)=z\Gamma(z)$,
$$
\lambda_k(s)\lambda_k(1-s)
=\frac{\Gamma(k+1+s)}{\Gamma(k+1-s)}\cdot\frac{\Gamma(k+2-s)}{\Gamma(k+s)}
=\frac{(k+s)\Gamma(k+s)\,(k+1-s)\Gamma(k+1-s)}
       {\Gamma(k+1-s)\,\Gamma(k+s)}
=(k+s)(k+1-s).
\tag{4.1}
$$
Since $k+s=x_k+(s-\frac12)$ and $k+1-s=x_k-(s-\frac12)$ with $x_k=k+\frac12$, this is also $x_k^2-(s-\frac12)^2$. This proves (0.6).

Define $C_a:=\mathcal A+(a-\frac12)$ on $S^2$. Its eigenvalues are
$$
x_k+a-\tfrac12=k+a
$$
with multiplicity $2k+1$; for $a\in(0,1)$ it is positive elliptic of order $1$. Then $C_sC_{1-s}$ has eigenvalues $(k+s)(k+1-s)$ with multiplicity $2k+1$, which by (4.1) are the eigenvalues of $P_sP_{1-s}$. Since all operators are functions of $\mathcal A$ (hence commute),
$$
P_sP_{1-s}=C_sC_{1-s}=:B_s,\qquad B_s=\mathcal A^2-(s-\tfrac12)^2.
\tag{4.2}
$$

### 4.2 Determinant of $C_a$

For $a>0$,
$$
\zeta_{C_a}(w)=\sum_{k\ge0}(2k+1)(k+a)^{-w}
=2\sum_{k\ge0}(k+a)^{1-w}+(1-2a)\sum_{k\ge0}(k+a)^{-w}
=2\zeta_H(w-1,a)+(1-2a)\zeta_H(w,a),
\tag{4.3}
$$
first for $\operatorname{Re}w>2$, then by analytic continuation. The right side is regular at $w=0$ (for $0<a<1$), since $\zeta_H(w-1,a)$ has its only pole at $w=2$ and $\zeta_H(w,a)$ at $w=1$. Differentiating at $w=0$ and using (1.5) gives
$$
\log\det\nolimits_\zeta C_a=-\zeta_{C_a}'(0)
=-2\zeta_H'(-1,a)-(1-2a)\zeta_H'(0,a)
=-2\zeta_H'(-1,a)-(1-2a)\bigl(\log\Gamma(a)-\tfrac12\log2\pi\bigr),
\tag{4.4}
$$
which is (0.7).

### 4.3 Multiplicative anomalies

We apply (1.7) twice.

**(a) Zero anomaly for $P_s,P_{1-s}$.** $P_s$ and $P_{1-s}$ have orders $a=2s$ and $b=2(1-s)$. Since $P_s,P_{1-s}$ are functions of $\mathcal A$,
$$
\log P_s=2s\log\mathcal A+\log\Bigl(1+O(\mathcal A^{-2})\Bigr)
=2s\log\mathcal A+c_1(s)\mathcal A^{-2}+O(\mathcal A^{-4}),
\tag{4.5}
$$
by the asymptotic expansion (1.8) (no constant term appears, and only even inverse powers occur). Hence
$$
X:=\log\bigl(P_s^{\,b}P_{1-s}^{\,-a}\bigr)
=b\log P_s-a\log P_{1-s}
$$
has leading $\log\mathcal A$ term $2s\,b-2(1-s)\,a=2s\cdot2(1-s)-2(1-s)\cdot2s=0$, so $X$ is a classical pseudodifferential operator of order at most $-2$ on the surface $S^2$; consequently $X^2$ has order at most $-4$, and its Wodzicki residue vanishes because the residue in dimension $2$ only sees the order $-2$ symbol. By (1.7),
$$
\log\det\nolimits_\zeta B_s=\log\det\nolimits_\zeta P_s+\log\det\nolimits_\zeta P_{1-s}.
\tag{4.6}
$$

**(b) Anomaly for $C_s,C_{1-s}$.** Both have order $1$, so (1.7) gives
$$
\log\det\nolimits_\zeta B_s-\log\det\nolimits_\zeta C_s-\log\det\nolimits_\zeta C_{1-s}
=\frac14\,\operatorname{res}\!\bigl[(\log(C_s/C_{1-s}))^2\bigr].
\tag{4.7}
$$
Put $c:=\frac12-s$, so $C_s=\mathcal A-c$ and $C_{1-s}=\mathcal A+c$. On the symbol level (or by the functional calculus for the first-order operator $\mathcal A$),
$$
\log\frac{C_s}{C_{1-s}}
=\log\bigl(1-c\mathcal A^{-1}\bigr)-\log\bigl(1+c\mathcal A^{-1}\bigr)
=-2c\,\mathcal A^{-1}-\frac23c^3\mathcal A^{-3}+O(\mathcal A^{-5}),
$$
hence
$$
\left(\log\frac{C_s}{C_{1-s}}\right)^2
=4c^2\,\mathcal A^{-2}+O(\mathcal A^{-4}),
$$
and therefore $\operatorname{res}\bigl[(\log(C_s/C_{1-s}))^2\bigr]=4c^2\operatorname{res}(\mathcal A^{-2})$ in dimension $2$.

It remains to compute $\operatorname{res}(\mathcal A^{-2})$. On the unit round $S^2$, the operator $\mathcal A^{-2}$ has order $-2$ and principal symbol $\sigma_{-2}(x,\xi)=|\xi|_{g}^{-2}$. For $|\xi|_g=1$, $\sigma_{-2}=1$, and the Wodzicki residue formula used in `swarm_smy52f1ow_m2` (1.14), normalized consistently with (1.3), gives
$$
\operatorname{res}(\mathcal A^{-2})
=\frac{1}{4\pi^2}\int_{S^2}\Bigl(\int_{|\xi|=1}1\,dS(\xi)\Bigr)dA
=\frac{1}{4\pi^2}\cdot2\pi\cdot4\pi=2.
\tag{4.8}
$$
Equivalently, by (1.3) with $A=\mathcal A$ and $(\operatorname{res}\log\mathcal A)=-1\cdot\zeta_{\mathcal A}(0)$... more directly, $\zeta_{\mathcal A}(w)=2\zeta_H(w-1,\frac12)$ has residue $2$ at its pole $w=2$, which equals $\operatorname{res}(\mathcal A^{-2})$ by the standard zeta–residue relation; this is checked in `verify.py`. Thus
$$
\operatorname{res}\bigl[(\log(C_s/C_{1-s}))^2\bigr]=4c^2\cdot2=8c^2,
\qquad
\log\det\nolimits_\zeta B_s-\log\det\nolimits_\zeta C_s-\log\det\nolimits_\zeta C_{1-s}
=\frac14\cdot8c^2=2c^2=2(s-\tfrac12)^2.
\tag{4.9}
$$
Combining (4.6) and (4.9) proves (0.8). Substituting (0.7) for the two $C$-determinants gives (0.9); the $\log(2\pi)$ terms cancel since $(1-2s)+(1-2(1-s))=0$. $\square$

**Remark 4.1.** Equations (4.6)–(4.9) also explain why the symmetric combination is elementary in Hurwitz zeta while the individual $\log\det P_s$ generally contains an infinite convergent series (0.5): the multiplicative anomaly of $C_s$ and $C_{1-s}$ is the simple rational term $2(s-\frac12)^2$. The formula is checked at $s=\frac14,\frac13,\frac15$ in `verify.py` to 40+ digits.

---

## 5. Proof of Theorem 4: general-$s$ anomaly and Polyakov formula on $S^2$

Let $0<s<1$. On $S^2$, $P_s$ is positive elliptic of order $\alpha=2s$ and conformally covariant with bidegree $(a,b)=(1-s,1+s)$ by (1.1), so $a-b=-2s=-\alpha$. The canonical-trace lemma (1.2) gives, for every $f\in C^\infty(S^2)$,
$$
\delta_f\log\det\nolimits_\zeta P_s
=(a-b)\operatorname{tr}^{P_s}(f)
=-\frac{a-b}{\alpha}\operatorname{res}(f\log P_s)
=\operatorname{res}(f\log P_s).
\tag{5.1}
$$
By the two-dimensional classification (1.3), $\operatorname{res}(f\log P_s)=\int_{S^2} f\,C_sR_g\,dA_g$ for a constant $C_s$ determined by the unit round sphere:
$$
8\pi C_s=-2\alpha\,\zeta_{P_s}(0)=-4s\cdot\frac{s^2}{3}=-\frac{4s^3}{3}
\quad\Longrightarrow\quad
C_s=-\frac{s^3}{12\pi},
\tag{5.2}
$$
where the new input is Theorem 1, $\zeta_{P_s}(0)=s^2/3$. This proves (0.10):
$$
\delta_f\log\det\nolimits_\zeta P_s=-\frac{s^3}{12\pi}\int_{S^2}f(x)\,R_g(x)\,dA_g(x).
\tag{5.3}
$$
For $s=\frac12$, $C_{1/2}=-1/(96\pi)$, recovering the archived local anomaly of `swarm_smy52f1ow_m2`.

To pass from the infinitesimal anomaly to the finite Weyl law, fix $\omega\in C^\infty(S^2)$ and put $g_t=e^{2t\omega}g$, $F(t):=\log\det_\zeta P_s^{g_t}$. Differentiating at $t$ and using (5.3) with base metric $g_t$,
$$
F'(t)=C_s\int_{S^2}\omega\,R_{g_t}\,dA_{g_t}.
$$
In two dimensions, for $g_t=e^{2t\omega}g$,
$$
R_{g_t}\,dA_{g_t}=\bigl(R_g-2t\Delta_g\omega\bigr)\,dA_g
$$
(archived `swarm_smy52f1ow_m2` (1.9)), and $\Delta_g=\operatorname{div}_g\nabla_g$ has nonpositive spectrum, so $\int\omega\,\Delta_g\omega\,dA_g=-\int|\nabla_g\omega|_g^2\,dA_g$. Hence
$$
F'(t)=C_s\int_{S^2}\omega\bigl(R_g-2t\Delta_g\omega\bigr)\,dA_g,
$$
and integrating $t$ from $0$ to $1$ yields
$$
\log\frac{\det_\zeta P_s^{e^{2\omega}g}}{\det_\zeta P_s^g}
=C_s\int_{S^2}\bigl(\omega R_g+|\nabla_g\omega|_g^2\bigr)\,dA_g
=-\frac{s^3}{12\pi}\int_{S^2}\bigl(\omega R_g+|\nabla_g\omega|_g^2\bigr)\,dA_g.
\tag{5.4}
$$
On the unit round sphere $R_g=2$, and (5.4) is (0.11). $\square$

**Corollaries.** (i) Constant $\omega=\sigma$: the integral is $2\sigma\cdot4\pi=8\pi\sigma$, giving
$$
\log\frac{\det_\zeta P_s^{e^{2\sigma}g}}{\det_\zeta P_s^g}=-2s\,\sigma\,\zeta_{P_s}(0)=-\frac{2s^3}{3}\sigma,
\tag{5.5}
$$
which agrees with the direct spectral scaling $P_s^{e^{2\sigma}g}=e^{-s\sigma}P_s^ge^{-s\sigma}$ and $\zeta_{P_s}(0)=s^2/3$. (ii) For the Möbius factors $\omega_a$ the integral in (5.4) vanishes identically (the archived identity `swarm_smy52f1ow_m2` (4.2), independent of $s$), so the determinant is Möbius invariant. (iii) For $\omega(x)=a\cos\theta$, $\int\omega=0$ and $\int|\nabla\omega|^2=\frac{8\pi}{3}a^2$, giving (0.12). At $s=\frac12$ this is $-a^2/36$, the archived value. (iv) Expanding $\omega\mapsto t\omega$ in (5.4) gives second derivative $2C_s\int|\nabla_g\omega|^2dA_g=-s^3/(6\pi)\int|\nabla_g\omega|^2dA_g$; for a normalized degree-$l$ spherical harmonic $\int|\nabla\omega|^2=l(l+1)$ by the eigenvalue equation $-\Delta\omega=l(l+1)\omega$, giving (0.13). At $s=\frac12$ this is $-l(l+1)/(48\pi)$, the archived second variation. (v) All higher derivatives in $t$ vanish along a conformal ray, since (5.4) is exactly quadratic in $\omega$; this is a structural prediction of the theorem.

---

## 6. Proof of Theorem 5: $\zeta(0)$ on general round spheres

### 6.1 The multiplicity polynomial and its parity

The multiplicity of degree-$l$ spherical harmonics on $S^d$ is
$$
m_l=\frac{(2l+d-1)(l+d-2)!}{l!(d-1)!}
=\frac{2l+d-1}{(d-1)!}\prod_{j=1}^{d-2}(l+j).
\tag{6.1}
$$
Put $a:=\frac{d-1}{2}$ and $x=l+a$. Then $l=x-a$, $2l+d-1=2x$, and
$$
m_d(x):=\frac{2x}{(d-1)!}\prod_{j=1}^{d-2}\Bigl(x-a+j\Bigr)
=\sum_{r=0}^{d-1}p_rx^r\in\mathbb Q[x].
\tag{6.2}
$$
It has degree $d-1$ and parity
$$
m_d(-x)=(-1)^{d-1}m_d(x),
\tag{6.3}
$$
because the substitution $x\mapsto-x$ maps the factor $2x$ to $-2x$ and the set of roots $\{a-j:1\le j\le d-2\}=\{-(a-1),\dots,a-1\}$ to itself with a sign; formally, the product is a polynomial in $x^2$ times $x$ when $d$ is even, and a polynomial in $x^2$ when $d$ is odd. Explicitly:
$$
\begin{aligned}
m_2(x)&=2x,\\
m_4(x)&=\frac{x(4x^2-1)}{12},\\
m_6(x)&=\frac{x(4x^2-1)(4x^2-9)}{960},\\
m_8(x)&=\frac{x(4x^2-1)(4x^2-9)(4x^2-25)}{161280}.
\end{aligned}
\tag{6.4}
$$
The odd-power coefficients needed in (6.6) are:
$$
\begin{array}{c|cccc}
d & p_1 & p_3 & p_5 & p_7\\ \hline
2 & 2 & & &\\
4 & -\frac1{12} & \frac13 & &\\
6 & \frac3{320} & -\frac1{24} & \frac1{60} &\\
8 & -\frac5{3584} & \frac{259}{40320} & -\frac1{288} & \frac1{2520}.
\end{array}
\tag{6.4'}
$$

### 6.2 Continuation and evaluation at $w=0$

Fix $d\ge2$, $0<s<d/2$, and put $x_l=l+a$. By (0.1) and Lemma 1 with $x=x_l$,
$$
\lambda_l(s)=\Gamma(x_l+\tfrac12+s)/\Gamma(x_l+\tfrac12-s),\qquad
\log\lambda_l(s)=2s\log x_l+\sigma(x_l),
$$
with $\sigma(x)=\sum_{m\ge1}d_m(s)x^{-2m}+O(x^{-2M-2})$ for every $M$. Let $M\ge\lfloor d/2\rfloor+1$. Expanding $e^{-w\sigma(x)}=\sum_{m=0}^{M-1}e_m(w)x^{-2m}+R_M(x,w)$ as in §3, with $e_0=1$, $e_m(0)=0$, $e_m'(0)=-d_m$ and $|R_M(x,w)|\le C_M(|w|+|w|^2)x^{-2M}$,
$$
\zeta_{P_s^{S^d}}(w)
=\sum_{l\ge0}m_d(x_l)\lambda_l(s)^{-w}
=\sum_{m=0}^{M-1}e_m(w)\sum_{r=0}^{d-1}p_r\,\zeta_H(2sw+2m-r,a)
+\sum_{l\ge0}m_d(x_l)x_l^{-2sw}R_M(x_l,w).
\tag{6.5}
$$
Here we used $\sum_{l\ge0}x_l^{r-2sw-2m}=\zeta_H(2sw+2m-r,a)$; initially this holds for $\operatorname{Re}w>d/(2s)$ and then by analytic continuation. The tail is holomorphic near $w=0$ because $m_d(x_l)=O(x_l^{d-1})$ and
$$
m_d(x_l)x_l^{-2sw}R_M(x_l,w)=O\bigl((|w|+|w|^2)x_l^{d-1-2M-2s\operatorname{Re}w}\bigr),
$$
whose exponent is $<d-1-2M+O(|w|)\le -2$ at $w=0$ since $2M>d$. Thus (6.5) is a meromorphic continuation to a neighbourhood of $w=0$.

Evaluate at $w=0$. For $m=0$ we get $\sum_r p_r\zeta_H(-r,a)$ since $e_0(0)=1$. For $m\ge1$, $e_m(0)=0$; the Hurwitz factor $\zeta_H(2sw+2m-r,a)$ is regular at $w=0$ unless $2m-r=1$, i.e. $r=2m-1$, in which case it has a simple pole with residue $(2s)^{-1}$; using $e_m(w)=-w\,d_m+O(w^2)$ and (1.5),
$$
e_m(w)\zeta_H(1+2sw,a)
=(-w\,d_m+O(w^2))\Bigl(\frac{1}{2sw}-\psi(a)+O(w)\Bigr)
\longrightarrow-\frac{d_m}{2s}.
$$
The tail vanishes at $w=0$ since $R_M(x,0)=0$. This gives (0.15):
$$
\zeta_{P_s^{S^d}}(0)
=\sum_{r=0}^{d-1}p_r\zeta_H(-r,a)-\frac{1}{2s}\sum_{\substack{m\ge1\\2m-1\le d-1}}p_{2m-1}d_m(s).
\tag{6.6}
$$
$\square$

### 6.3 Odd dimensions

Let $d=2n+1$ ($n\ge1$), so $a=n$ is a positive integer. By (6.3) $m_d$ is even, hence $p_r=0$ for odd $r$ (in particular the pole sum in (6.6) is absent), and $m_d(x)$ has a factor $x^2$ (from $2x$ and the factor $j=n$ giving $x-a+n=x$). Moreover, from (6.2),
$$
m_d(x)=C\,x^2\prod_{q=1}^{n-1}(x^2-q^2)
\tag{6.7}
$$
for some constant $C$ (the roots of $\prod_{j=1}^{d-2}(x-n+j)$ are $x=-(n-1),\dots,n-1$, including $0$). In particular $m_d(0)=m_d(1)=\dots=m_d(n-1)=0$, and $p_0=0$. Now use $\zeta_H(s,n)=\zeta_R(s)-\sum_{x=1}^{n-1}x^{-s}$ for integer $n\ge1$:
$$
\sum_{r=0}^{d-1}p_r\zeta_H(-r,n)
=\sum_{r=0}^{d-1}p_r\zeta_R(-r)-\sum_{x=1}^{n-1}\sum_{r=0}^{d-1}p_rx^r
=-\sum_{x=1}^{n-1}m_d(x)=0.
\tag{6.8}
$$
Here the even-$r$ terms use $\zeta_R(-r)=0$ for even $r\ge2$ (the trivial zeros from $B_{r+1}=0$ for odd $r+1>1$) and $p_0=0$; the remaining sum vanishes because $m_d(x)=0$ for $x=1,\dots,n-1$ by (6.7). This proves the odd-dimensional vanishing.

### 6.4 Even dimensions and explicit polynomials

Let $d=2n$, $a=n-\frac12$. By (6.3) $m_d$ is odd, so $p_{2m}=0$ and only odd $r=2j-1$ ($1\le j\le n$) occur. Formula (6.6) becomes
$$
Q_{2n}(s)=\sum_{j=1}^{n}p_{2j-1}\,\zeta_H(-2j+1,n-\tfrac12)
-\frac{1}{2s}\sum_{j=1}^{n}p_{2j-1}\,d_j(s).
\tag{6.9}
$$
Each $p_{2j-1}$ is rational and each $d_j(s)$ has a factor $s$ times a polynomial in $s^2$ (by (1.9) and the Bernoulli parity), so $Q_{2n}(s)$ is a polynomial in $s^2$ of degree at most $n$. Substituting the explicit polynomials (6.4) and the Hurwitz values from (1.5) gives (0.16). For illustration we show the $d=4$ computation in full; the others are the same finite algebra and are checked symbolically in `verify.py`.

For $d=4$, $n=2$, $a=\frac32$, $m_4(x)=\frac13x^3-\frac1{12}x$, so $p_3=\frac13$, $p_1=-\frac1{12}$. The needed exact Hurwitz values are
$$
\zeta_H(-3,\tfrac32)=\frac{(2^{-3}-1)\zeta_R(-3)-2^{-3}}{1}
=-\frac7{960}-\frac18=-\frac{127}{960},
\qquad
\zeta_H(-1,\tfrac32)=\frac{(2^{-1}-1)\zeta_R(-1)-2^{-1}}{1}
=\frac1{24}-\frac12=-\frac{11}{24}.
$$
Hence
$$
p_3\zeta_H(-3,\tfrac32)+p_1\zeta_H(-1,\tfrac32)
=\frac13\Bigl(-\frac{127}{960}\Bigr)+\Bigl(-\frac1{12}\Bigr)\Bigl(-\frac{11}{24}\Bigr)
=-\frac{17}{2880}.
$$
With $d_1(s)=-\frac{s(4s^2-1)}{12}$ and $d_2(s)=-\frac{s(4s^2-1)(12s^2-7)}{480}$,
$$
\frac{1}{2s}\bigl(p_1d_1(s)+p_3d_2(s)\bigr)
=\frac{(4s^2-1)(17-12s^2)}{2880},
$$
and therefore
$$
Q_4(s)=-\frac{17}{2880}-\frac{(4s^2-1)(17-12s^2)}{2880}
=\frac{s^2(3s^2-5)}{180}.
$$
The $d=6$, $d=8$ polynomials in (0.16) follow identically. $\square$

### 6.5 Critical order and scaling

For even $d=2n$, as $s\uparrow d/2=n$, the constant-mode eigenvalue is
$$
\lambda_0(s)=\frac{\Gamma(d/2+s)}{\Gamma(d/2-s)}
=\frac{\Gamma(d-\varepsilon)}{\Gamma(\varepsilon)}\sim\frac1{\varepsilon}\to0
\qquad(\varepsilon=d/2-s\downarrow0),
$$
while for every $l\ge1$,
$$
\lambda_l(d/2)=\frac{\Gamma(l+d)}{\Gamma(l)}>0.
$$
The unprimed zeta function at $0<s<d/2$ has $\zeta_{P_s}(0)=Q_d(s)$ as a polynomial in $s$; the $k=0$ eigenvalue contributes $\lambda_0(s)^{-w}$ to the spectral sum, which equals $1$ at $w=0$ for every $s<d/2$ but tends to $0$ spectrally as $\lambda_0\to0$. Consequently the primed zeta value at $s=d/2$ (where the zero mode is omitted from the spectral sum for $\operatorname{Re}w>0$) is
$$
\zeta_{P_{d/2}}^{\mathrm{primed}}(0)=\lim_{s\uparrow d/2}\bigl(\zeta_{P_s}(0)-1\bigr)=Q_d(d/2)-1,
$$
which is (0.17). In particular $Q_4(2)-1=\frac7{45}-1=-\frac{38}{45}$ (archived $S^4$ value) and $Q_2(1)-1=\frac13-1=-\frac23$ (primed Laplacian on $S^2$); for $d=6,s=2<d/2=3$ there is no zero mode and $Q_6(2)=-\frac4{945}$ (archived $S^6$ value).

Finally, constant rescaling: by conformal covariance (1.1) with constant $\omega=\log R$, $P_s^{S^d,R^2g}=R^{-2s}P_s^{S^d,g}$, so $\zeta_{P_s^{R^2g}}(w)=R^{2sw}\zeta_{P_s}(w)$ and
$$
\log\det\nolimits_\zeta P_s^{R^2g}
=-\Bigl(R^{2sw}\zeta(s)\Bigr)'_{w=0}\Big|_{g\mapsto R^2g}
=\log\det\nolimits_\zeta P_s^g-2s\,Q_d(s)\log R,
$$
which is (0.18). This reproduces the archived scaling exponents: on $S^6$, $-2\cdot2\cdot(-\frac4{945})=\frac{16}{945}$; on $S^4$ at the critical order, $-4\cdot(-\frac{38}{45})=\frac{152}{45}$. $\square$

**Remark 6.1 (sign check of the primed heat coefficient).** The polynomial $Q_d(s)$ is by construction the constant term $a_d$ of the heat trace of $P_s$ in even dimension; at $s=1$, $d=4$, $P_1^{S^4}=-\Delta+\frac{d(d-2)}4=-\Delta+2$ is the conformal Laplacian, and $Q_4(1)=-\frac1{90}$ agrees with the integrated Seeley $a_4$ coefficient on the unit four-sphere (checked explicitly in `verify.py`). This is an independent check of the normalization.

---

## 7. Numerical values and independent checks

All checks are deterministic and saved in `verify_output.txt` (42 checks, ending in `ALL CHECKS PASSED`). The analytic proof does not rely on them; they corroborate it in four independent ways.

1. **Archived limits.** On $S^2$, $s=\frac12$ reproduces $\zeta(0)=\frac1{12}$ and $\log\det_\zeta P=\frac{\log2}{12}+\frac1{12}-\log A_G$ to 55 digits. On $S^6$, $d=6,s=2$ reproduces the archived $\zeta_{P_4}(0)=-\frac4{945}$ and scaling exponent $+\frac{16}{945}$; on $S^4$, $Q_4(2)-1=-\frac{38}{45}$ and $-4(Q_4(2)-1)=\frac{152}{45}$ reproduce archived `swarm_smy50crzj_m1` and `swarm_smy52f1ow_m1`.
2. **Stirling coefficients.** The Bernoulli formulas (1.9) are checked symbolically against (1.10) through $m=6$, and the remainder drop $x^{-2(M+1)}$ is checked numerically at $s=\frac13$.
3. **Determinant formula.** Formula (0.5) is evaluated at fixed precision with $M=12,N=300$ and checked against $M=10$ and $M=6$ (stability to $10^{-40}$ and $10^{-24}$), against the archived closed form at $s=\frac12$, and against the independent closed symmetric formula (0.9) at $s=\frac14,\frac13,\frac15$ (agreement to $10^{-48}$). Values:
   $$
   \begin{array}{c|c|c}
   s & \log\det_\zeta P_s^{S^2} & \det_\zeta P_s^{S^2}\\ \hline
   \frac14 & -0.0117095332214360138553502775107370236602146360\ldots & 0.988358756555666079136397179197791780378191321\ldots\\
   \frac13 & -0.0287245981700338544765570188827459485961363279\ldots & 0.971684031181068412576511410010164230968044727\ldots\\
   \frac12 & -0.1076588786537888200958169834545992620910780358\ldots & 0.897933848596131331123435002082011834891986726\ldots\\
   \frac23 & -0.3026708124313091240127037548139158212995171453\ldots & 0.738842274034590045522544384322601592812803168\ldots\\
   \frac34 & -0.4883718252621804936961982867892970958046586792\ldots & 0.613624669465914226596167125410922486987578633\ldots
   \end{array}
   $$
   These are new exact-data evaluations (via the convergent exact series (0.5)), not numerical fits.
4. **Anomaly and symmetric relation.** The multiplicative-anomaly prediction (4.9) is checked numerically from the independent series for $\log\det_\zeta B_s$ against (0.7); the relation $\log\det P_s+\log\det P_{1-s}=\log\det B_s$ is checked directly; the residue $\operatorname{res}(\mathcal A^{-2})=2$ is checked from the pole of $\zeta_{\mathcal A}$ at $w=2$; and the Polyakov corollaries (constant Weyl, $\omega=a\cos\theta$, second variation, Möbius vanishing) are checked numerically and at $s=\frac12$ against the archived results.

---

## 8. What is new, what is imported, and what is not claimed

**New in this report.**
1. The exact general-order values $\zeta_{P_s^{S^2}}(0)=s^2/3$ for all $0<s<1$ (Theorem 1); the report `swarm_smy52f1ow_m2` explicitly left $\zeta_{P_s}(0)$ and the determinant open for $s\ne\frac12$.
2. The exact convergent determinant formula (0.5) for all $0<s<1$ and arbitrary subtraction order $M\ge2$, with explicit numerical values at $s=\frac14,\frac13,\frac23,\frac34$ (Theorem 2).
3. The exact functional equation (0.6) and the closed symmetric product formula (0.7)–(0.9) for $\det_\zeta P_s\det_\zeta P_{1-s}$ in terms of Hurwitz zeta derivatives and $\log\Gamma$, with the explicit anomaly term $2(s-\frac12)^2$ (Theorem 3).
4. The full general-$s$ conformal anomaly density $\rho_s^g=-\frac{s^3}{12\pi}R_g$ and the explicit Polyakov formula (0.11) with coefficient $-\frac{s^3}{12\pi}$, together with its explicit corollaries (0.12)–(0.13) (Theorem 4). At $s=\frac12$ these reduce to the archived results, as they must.
5. The general round-sphere formula (0.15) for $\zeta_{P_s^{S^d}}(0)$, its vanishing in odd dimensions, the explicit polynomials $Q_2,Q_4,Q_6,Q_8$ in (0.16), the critical-order primed values (0.17), and the scaling law (0.18) (Theorem 5). This includes, as special cases, the archived $P_4$ values on $S^4$ and $S^6$ and the conformal Laplacian value on $S^4$.

**Imported or classical.**
- Definition, spectrum (0.1), positivity for $0<s<d/2$, and conformal covariance (1.1) of $P_s^{S^d}$: archived `swarm_smy45encj_m5` (eqs. (1.1)–(1.3)), `swarm_smy50crzj_m2`, `swarm_smy52f1ow_m2`; Branson (1995), Graham–Zworski (2003), Chang–González (2011).
- Archived $s=\frac12$ zeta/determinant/anomaly/Polyakov data and the canonical-trace Lemma 1–Lemma 2: `swarm_smy50crzj_m2`, `swarm_smy52f1ow_m2`.
- Archived $P_4$ values on $S^4$ and $S^6$: `swarm_smy50crzj_m1`, `swarm_smy52f1ow_m1` (used only as checks).
- Stirling expansion with Binet remainder, Bernoulli polynomials and their reflection identity, Hurwitz/Riemann zeta identities and values, $\zeta_R'(-1)=\frac1{12}-\log A_G$, $\psi(\frac12)=-\gamma-2\log2$: DLMF Chapters 5 and 25; Glaisher (1878).
- Wodzicki–Kontsevich–Vishik multiplicative anomaly formula (1.7) and Wodzicki residue: classical; see Paycha–Rosenberg, *Conformal anomalies via canonical traces*, arXiv:math/0508290; Wodzicki (1987); Kontsevich–Vishik (1994/1995).
- For context on integer-order GJMS determinants on spheres: J. S. Dowker, *Determinants and conformal anomalies of GJMS operators on spheres*, arXiv:1010.0566 (integer $k$ only; not used as an input).

**Not claimed.**
- No claim of literature priority; in particular fractional-order antecedents may exist and are not surveyed exhaustively.
- No general-$d$ determinant formula is claimed here (only $\zeta(0)$, the critical primed values and constant scaling); (0.5) is specific to $S^2$.
- No identification of the general-$d$ anomaly density with a specific Q-curvature normalization is claimed; on $S^d$ we prove the spectral value $\zeta(0)$ and the constant-rescaling law (0.18) only.
- No treatment of orders $s\ge d/2$ beyond the critical zero-mode subtraction (0.17); for $s>d/2$ the operator has negative/zero modes and the determinant requires a different treatment.
- No claim about non-round metrics beyond the conformal class of the round sphere on $S^2$ in (0.10)–(0.11).
- Numerical computations corroborate, and are not substituted for, the analytic proofs.
