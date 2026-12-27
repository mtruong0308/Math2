# Two-loop mass renormalization and continuum identities for the DGR fractional $\Phi^4_3$ lattice family

**Member `m8` (direction `d8`, swarm `smy4re7kw`).**
**Deliverables:** this report, `verify.py`, `verify_output.txt` (every quoted constant and identity is recomputed deterministically there).

---

## 0. Scope and summary

This report addresses direction **A2**: error-bounded renormalized perturbation theory along the DGR scaling. Nothing here proves $O(3)$ invariance, clustering, a mass gap, or an interacting local stress tensor for DGR accumulation points.

**Setting.** Fix $d=3$, $s\in(\tfrac34,1)$ (the endpoint $s=1$ is treated separately), $\lambda>0$, $m>0$, $\delta:=4s-3\in(0,1)$. The finite-volume DGR measure on $\mathbb T^3_{\varepsilon,M}=(\varepsilon\mathbb Z)^3/(M\mathbb Z)^3$ ($N=(M/\varepsilon)^3$ sites) is
$$d\nu_{\varepsilon,M}(\varphi)=\frac{e^{-S_{\varepsilon,M}(\varphi)}}{Z_{\varepsilon,M}}\prod_x d\varphi(x),\qquad
S_{\varepsilon,M}=2\varepsilon^3\sum_x\Big[\frac12\varphi(-\Delta_\varepsilon)^s\varphi+\frac{m^2}2\varphi^2+\frac\lambda4\varphi^4-\frac{r_{\varepsilon,M}}2\varphi^2\Big]. \tag{0.1}$$
Here $(-\Delta_\varepsilon)$ has symbol $\ell_\varepsilon(k)=\varepsilon^{-2}\ell(\varepsilon k)$ with
$$\ell(\theta):=2\sum_{j=1}^3(1-\cos\theta_j)=4\sum_{j=1}^3\sin^2(\theta_j/2),\qquad \theta\in[-\pi,\pi]^3. \tag{0.2}$$
Prior facts used, not reproved: DGR tightness/non-Gaussianity/translation-$B_3$-invariance/coordinate reflection positivity/quartic exponential moments (`smy4920nh/m3,m7`, synthesis of `smy4nezdq`, `smy4pcj4c`); fractional power counting and the one-loop counterterm $r_{\varepsilon,M}\sim\frac{3\lambda}{2}A_{3,s}\varepsilon^{2s-3}$ with $A_{3,1}=W_3/2$ (`smy4920nh/m6,m8`); the one-loop beta function and Wilson–Fisher point in the canonical normalization (`smy4nezdq/m8`); the zero-radius obstruction to bare high-temperature expansions and the convex-APS gap (`smy4nezdq/m5`); the algebraic tail constant $K_{3,s}$ (`smy4pcj4c/m1`); the harmonic Fourier calculus (`smy4pcj4c/m2`).

**New results.** Write $r_{\varepsilon,M}=\lambda r_1+\lambda^2 r_2+\dots$ and define
$$A_{3,s}:=\frac1{(2\pi)^3}\int_{[-\pi,\pi]^3}\ell(\theta)^{-s}\,d^3\theta,\qquad
B_s:=\frac1{(2\pi)^6}\int_{[-\pi,\pi]^6}\frac{d^3\theta\,d^3\eta}{\ell(\theta)^s\,\ell(\eta)^s\,\ell(\theta+\eta)^s}. \tag{0.3}$$

1. **Exact two-loop mass counterterm (Theorem 3.1, Corollary 3.2).** For $s\in(\tfrac34,1)$ the coefficient of $\lambda^2$ of the rescaled two-point function $\mathcal C_\varepsilon(k):=2\varepsilon^3\widehat C_{\varepsilon,M}(k)$ at fixed continuum momentum $k\neq0$ is
   $$\mathcal C^{(2)}_\varepsilon(k)=\frac{\varepsilon^{6s-6}\big(r_2\,\varepsilon^{6-6s}+\frac32 B_s\big)}{(|k|^{2s}+m^2)^2}
   +\frac{\frac32 m^{\alpha_0}\Phi_s(k/m^{1/s})-\frac94\delta_1 c_2\,m^{\alpha_0}}{(|k|^{2s}+m^2)^2}
   +\frac{\frac94\delta_1^2\,m^{2\alpha_0}}{(|k|^{2s}+m^2)^3}+o(1),\qquad \alpha_0:=\frac{3-2s}{s}, \tag{0.4}$$
   with the explicit constants $\delta_1,c_2$ of (2.4)–(2.5) and the convergent scaling integral $\Phi_s$ of (2.12). Consequently boundedness of $\mathcal C^{(2)}_\varepsilon(k)$ as $\varepsilon\downarrow0$ forces
   $$r_2=-\frac32\,B_s\,\varepsilon^{6s-6}+O(1). \tag{0.5}$$
   Together with $r_1=\frac32 A_{3,s}\varepsilon^{2s-3}+O(1)$ (boundedness of $\mathcal C^{(1)}_\varepsilon(k)$), the divergent parts of the mass counterterm are **uniquely determined to two loops**. $B_s>0$ is a convergent 6-dimensional lattice integral with the exact representation $B_s=\sum_{d\in\mathbb Z^3}h(d)^3$ (Lemma 2.3) and the exact pole $B_s\sim\frac{1}{96\pi^2(1-s)}$ as $s\uparrow1$.
2. **Renormalized two-point function through $O(\lambda^2)$** (Corollary 3.2): the limit is an explicit function of $k$ with a non-analytic two-loop term $\propto\Phi_s(k/m^{1/s})$.
3. **Endpoint $s=1$** (Section 4): the two-loop counterterm becomes logarithmic,
   $r_2=-\frac{3\lambda^2}{32\pi^2}\log(1/\varepsilon)+O(1)$, and the intermediate constant is proved exactly: $\displaystyle (2\pi)^{-3}\!\int_{\mathbb R^3}\frac{d^3l}{l^2|l+k|^2}=\frac1{8|k|}$ and $(2\pi)^{-3}\int\frac{d^3l}{l^2+a}=$ log-tail $\frac{1}{32\pi^2}\log(1/a)$.
4. **Renormalized coupling** (Corollary 3.4): no coupling counterterm is needed; the one-loop renormalized coupling is
   $\lambda_{\rm ren}=\lambda-18c_2(s)m^{3/s-4}\lambda^2+O(\lambda^3)$.
5. **All-order structure** (Section 5): exact superficial degrees $D_E(V)=3-\frac{3-2s}{2}E-\delta V$; for $E=2$, $D_2(V)=2s-\delta V$ so the counterterm series **terminates**: $V\le V_{\max}=\lfloor 2s/\delta\rfloor$; for $E=4$, $D_4(V)=-\delta(V-1)<0$ for all $V\ge2$ (no coupling counterterm); for $V>V_{\max}$ all formal coefficients of $\lambda^V$ are uniformly bounded along the DGR scaling (statement and proof sketch, Proposition 5.2).
6. **Schwinger–Dyson identity** (Section 6): exact finite-volume identity (Prop. 1.1) with the renormalized quadratic coefficient $A_\varepsilon=m^2-r_\varepsilon+3\lambda C_\varepsilon(0)$; its distributional content and the precise obstruction to passing to subsequence limits (the diagonal coincidence of the connected four-point function is not a distribution for $s\le9/8$; at $O(\lambda)$ this follows from the archived Wick threshold).

The perturbation theory here is **formal** in $\lambda$ (right-Taylor coefficients at $\lambda=0$); the archived zero-radius theorem (`smy4nezdq/m5`) shows that no convergent Taylor expansion in $\lambda$ exists at any finite volume. All small-$\varepsilon$ statements are rigorous asymptotic expansions of these exact formal coefficients.

---

## 1. Exact finite-volume identities

Throughout, $C_\varepsilon(x,y):=\mathbb E_{\nu_{\varepsilon,M}}[\varphi(x)\varphi(y)]$, $C_\varepsilon(0):=C_\varepsilon(x,x)$ (independent of $x$), and $\kappa_{4,\varepsilon}(x_1,x_2,x_3,x_4)$ is the joint fourth cumulant.

### Proposition 1.1 (exact finite-volume Schwinger–Dyson identity)
For every $x,y\in\mathbb T^3_{\varepsilon,M}$,
$$2\varepsilon^3\Big[((-\Delta_\varepsilon)^s C_\varepsilon)(x,y)+A_\varepsilon\,C_\varepsilon(x,y)\Big]+2\lambda\varepsilon^3\,\kappa_{4,\varepsilon}(x,x,x,y)=\delta_{xy},
\qquad A_\varepsilon:=m^2-r_{\varepsilon,M}+3\lambda\,C_\varepsilon(0). \tag{1.1}$$

**Proof.** The lattice measure has a density with respect to Lebesgue measure and decays as $e^{-\mathrm{const}\sum\varphi^4}$, so integration by parts in $\varphi(x)$ is justified:
$$\mathbb E\Big[\frac{\partial S_{\varepsilon,M}}{\partial\varphi(x)}F(\varphi)\Big]=\mathbb E\Big[\frac{\partial F}{\partial\varphi(x)}\Big],\qquad
\frac{\partial S_{\varepsilon,M}}{\partial\varphi(x)}=2\varepsilon^3\Big[((-\Delta_\varepsilon)^s\varphi)(x)+(m^2-r_{\varepsilon,M})\varphi(x)+\lambda\varphi(x)^3\Big].$$
Take $F=\varphi(y)$. Wick's theorem gives $\mathbb E[\varphi(x)^3\varphi(y)]=3C_\varepsilon(0)C_\varepsilon(x,y)+\kappa_{4,\varepsilon}(x,x,x,y)$. $\square$

*Remark 1.1.1.* In the free case ($\lambda=0$) (1.1) reduces to the exact Fourier identity $C_\varepsilon(x,y)=\frac1{2\varepsilon^3N}\sum_k e^{ik(x-y)}(\ell_\varepsilon(k)^s+m^2-r)^{-1}$. Thus (1.1) is the exact statement that the divergent part of the tadpole $3\lambda C_\varepsilon(0)$ is absorbed into $A_\varepsilon$; it is the identity underlying the choice $r_1=\frac32A_{3,s}\varepsilon^{2s-3}$ (`smy4920nh/m6`, Prop. 4.6).

### 1.2 Exact formal expansion to second order

Let $G$ denote the Gaussian covariance of the *reference* measure with action $S_0=2\varepsilon^3\sum_x[\frac12\varphi A\varphi]$ with $A=(-\Delta_\varepsilon)^s+m^2$ (in the DGR normalization $G=(2\varepsilon^3A)^{-1}$; in the unit-lattice normalization of §3 the same formulas hold with $2\varepsilon^3$ replaced by $1$), and put
$$W:=\lambda V_4+V_2,\qquad V_4:=\frac{\varepsilon^3}{2}\sum_z\varphi(z)^4,\qquad V_2:=-\varepsilon^3r\sum_z\varphi(z)^2 .$$
The right-derivatives at $\lambda=r=0$ of $\mathbb E_\lambda[\varphi(x)\varphi(y)]$ are finite (they are Gaussian moments) and equal the cumulant expansion
$$\mathbb E_\lambda[\varphi(x)\varphi(y)]=G(x,y)+\sum_{n\ge1}\frac{(-1)^n}{n!}\,\kappa(\varphi(x)\varphi(y),\underbrace{W,\dots,W}_{n}). \tag{1.2}$$

### Lemma 1.2 (Wick/cumulant coefficients)
With $g_{xy}:=G(x,y)$ and $g_0:=G(x,x)$ (translation invariant):
$$\kappa(\varphi_x\varphi_y,\varphi_z^4)=12\,G(x,z)G(y,z)\,g_0, \tag{1.3}$$
$$\kappa(\varphi_x\varphi_y,\varphi_z^2,\varphi_w^2)=4\,G_{w,z}\big(G_{w,x}G_{y,z}+G_{w,y}G_{x,z}\big), \tag{1.4}$$
$$\kappa(\varphi_x\varphi_y,\varphi_z^4,\varphi_w^2)=24\Big[G_{w,x}G_{w,z}G_{y,z}G_{z,z}+G_{w,y}G_{w,z}G_{x,z}G_{z,z}+G_{w,z}^2G_{x,z}G_{y,z}\Big], \tag{1.5}$$
$$\begin{aligned}
\kappa(\varphi_x\varphi_y,\varphi_z^4,\varphi_w^4)=144\big[&G_{w,w}G_{w,x}G_{w,z}G_{y,z}G_{z,z}+G_{w,w}G_{w,y}G_{w,z}G_{x,z}G_{z,z}+G_{w,w}G_{w,z}^2G_{x,z}G_{y,z}\\
&+G_{w,x}G_{w,y}G_{w,z}^2G_{z,z}\big]+96\big[G_{w,x}G_{w,z}^3G_{y,z}+G_{w,y}G_{w,z}^3G_{x,z}\big].
\end{aligned} \tag{1.6}$$
Moreover, summing over $z$ (and over $z,w$) with translation invariance,
$$\sum_z\kappa(\varphi_x\varphi_y,\varphi_z^4)=12\,g_0\,(G*G)(x,y), \tag{1.7}$$
$$S_{42}(x,y):=\sum_{z,w}\kappa(\varphi_x\varphi_y,\varphi_z^4,\varphi_w^2)=24\Big[2g_0\,G^{*3}(x,y)+G^{*2}(0)\,G^{*2}(x,y)\Big], \tag{1.8}$$
$$S_{44}(x,y):=\sum_{z,w}\kappa(\varphi_x\varphi_y,\varphi_z^4,\varphi_w^4)=144\big[2g_0^2G^{*3}(x,y)+2g_0G^{*2}(0)G^{*2}(x,y)\big]+96\,T_{56}(x,y), \tag{1.9}$$
where $G^{*n}$ is the $n$-fold torus convolution and $T_{56}(x,y):=\sum_z[G(y,z)q(x,z)+G(x,z)q(y,z)]$ with $q(x,z):=\sum_vG(v,x)G(v,z)^3$.

**Proof.** (1.3)–(1.6) are exact finite Wick pairings (verified symbolically in `verify.py`, where the pairing enumeration is reproduced). (1.7)–(1.9) follow by performing the sums: e.g.
$\sum_{z,w}G_{w,x}G_{w,z}G_{y,z}G_{z,z}=g_0\sum_zG^{*2}(x,z)G(y,z)=g_0G^{*3}(x,y)$, and
$\sum_{z,w}G_{w,z}^2G_{x,z}G_{y,z}=G^{*2}(0)\sum_zG_{x,z}G_{y,z}=G^{*2}(0)G^{*2}(x,y)$; the last term in (1.6) gives $T_{56}$ after relabelling $w\leftrightarrow z$. $\square$

### Proposition 1.3 (exact second-order expansion)
The right-Taylor expansion of $C(x,y)=\mathbb E_\lambda[\varphi(x)\varphi(y)]$ contains the terms
$$\begin{aligned}
C(x,y)=G(x,y)&+\big(2r\varepsilon^3-6\lambda\varepsilon^3 g_0\big)(G*G)(x,y)+\frac{\lambda^2\varepsilon^6}{8}S_{44}(x,y)\\
&-\frac{\lambda r\varepsilon^6}{2}S_{42}(x,y)+4\varepsilon^6r^2\,G^{*3}(x,y)+O_3,
\end{aligned} \tag{1.10}$$
where $O_3$ collects the coefficients of $\lambda^jr^k$ with $j+k=3$.

**Proof.** Expand (1.2) to second order in $W$: $\mathbb E_\lambda[\varphi_x\varphi_y]=G-\kappa(\varphi_x\varphi_y,W)+\frac12\kappa(\varphi_x\varphi_y,W,W)+O(W^3)$. Use $\kappa(\varphi_x\varphi_y,V_2)=2\varepsilon^3r\,(G*G)$, $\kappa(\varphi_x\varphi_y,V_4)=6\lambda\varepsilon^3g_0(G*G)$ (by (1.3),(1.7)), $\frac12\kappa(\varphi_x\varphi_y,V_2,V_2)=\frac12\varepsilon^6r^2\sum_{z,w}\kappa(\varphi_x\varphi_y,\varphi_z^2,\varphi_w^2)=4\varepsilon^6r^2G^{*3}$ (since $\sum_{z,w}\kappa(\varphi_x\varphi_y,\varphi_z^2,\varphi_w^2)=8G^{*3}(x,y)$, a direct consequence of (1.4)), $\kappa(\varphi_x\varphi_y,\lambda V_4,V_2)=-\frac{\lambda r\varepsilon^6}{2}S_{42}$ and $\frac12\kappa(\varphi_x\varphi_y,\lambda V_4,\lambda V_4)=\frac{\lambda^2\varepsilon^6}{8}S_{44}$. $\square$

### Lemma 1.4 (momentum space)
Let $\widehat C(k)=\sum_{z}C(0,z)e^{-ikz}$ on the torus, so that $\widehat G(k)=\frac1{2\varepsilon^3A(k)}$, $A(k)=\ell_\varepsilon(k)^s+m^2$. Put $G(0)=\frac1N\sum_k\widehat G(k)$, $G_2(0)=\frac1N\sum_k\widehat G(k)^2$ and
$$I_{\rm sun}(p):=\frac1{N^2}\sum_{k,l\in\mathrm{BZ}}\hat G(k)\hat G(l)\hat G(p-k-l). \tag{1.11}$$
Then (1.10) in momentum space reads
$$\begin{aligned}
\widehat C(p)=\widehat G(p)&+\big(2r\varepsilon^3-6\lambda\varepsilon^3 G(0)\big)\widehat G(p)^2\\
&+\lambda^2\varepsilon^6\Big[36G(0)^2\widehat G(p)^3+36G(0)G_2(0)\widehat G(p)^2+24\widehat G(p)^2I_{\rm sun}(p)\Big]\\
&-12\lambda r\varepsilon^6\Big[2G(0)\widehat G(p)^3+G_2(0)\widehat G(p)^2\Big]+4r^2\varepsilon^6\widehat G(p)^3+O_3,
\end{aligned} \tag{1.12}$$
with $G(0)=\frac1N\sum_k\widehat G(k)$, $G_2(0)=\frac1N\sum_k\widehat G(k)^2$.

**Proof.** Convolution theorem; the only non-immediate term is the Fourier transform of $T_{56}$: since $q$ has Fourier transform $\hat q(p)=\widehat G(p)\widehat{G^3}(p)$ with $\widehat{G^3}(p)=\frac1{N^2}\sum_{a,b}\widehat G(a)\widehat G(b)\widehat G(p-a-b)=I_{\rm sun}(p)$, one gets $\widehat{T_{56}}(p)=2\widehat G(p)\hat q(p)=2\widehat G(p)^2I_{\rm sun}(p)$. $\square$

*Verification.* (1.3)–(1.12) are checked in `verify.py` by explicit Wick enumeration and by exact numerical evaluation on a $3^3$ torus with covariance $G$ (agreement to $10^{-15}$).

---

## 2. Lattice constants and their asymptotics

### 2.1 The one-loop constant $A_{3,s}$

For $0<s<\frac32$ the integral (0.3) converges at $\theta=0$ since $\ell(\theta)\sim|\theta|^2$ and $2s<3$.

### Lemma 2.1
$A_{3,s}$ is positive and $C^\infty$ on $(0,\tfrac32)$, and
$$A_{3,s}=\frac1{(2\pi)^3}\int_{[-\pi,\pi]^3}\ell(\theta)^{-s}d^3\theta=\frac1{\Gamma(s)}\int_0^\infty t^{s-1}\big[e^{-2t}I_0(2t)\big]^3dt. \tag{2.1}$$
$A_{3,1}=W_3/2$ with $W_3=\frac1{(2\pi)^3}\int_{[-\pi,\pi]^3}(3-\cos p_1-\cos p_2-\cos p_3)^{-1}d^3p=0.5054620197\ldots$, and $A_{3,s}\to1$ as $s\downarrow0$.

**Proof.** Convergence and analyticity are immediate from $\ell(\theta)\asymp|\theta|^2$ near $0$ and $\ell>0$ elsewhere. For (2.1) insert $\ell^{-s}=\Gamma(s)^{-1}\int_0^\infty t^{s-1}e^{-t\ell}dt$ and use $\frac1{2\pi}\int_{-\pi}^{\pi}e^{-2t(1-\cos\theta)}d\theta=e^{-2t}I_0(2t)$ factorwise; the $t$-integral converges since $e^{-2t}I_0(2t)\sim(4\pi t)^{-1/2}$ and $s<\frac32$. At $s=1$, $\ell(\theta)=2(3-\sum\cos\theta_j)$ gives $A_{3,1}=W_3/2$. $\square$

Numerical values (computed from (2.1) with an explicit tail correction; `verify.py`):
$$\begin{array}{c|ccccc}
s&0.80&0.85&0.90&0.95&1\\ \hline
A_{3,s}&0.306824958&0.290212850&0.275656295&0.263144835&0.252731010
\end{array} \tag{2.2}$$

### 2.2 The functions $h(0;a)$ and $h_2(0;a)$ at small $a$

For $a>0$ put
$$h(0;a):=\frac1{(2\pi)^3}\int_{[-\pi,\pi]^3}\frac{d^3\theta}{\ell(\theta)^s+a},\qquad h_2(0;a):=-\frac{\partial}{\partial a}h(0;a)=\frac1{(2\pi)^3}\int_{[-\pi,\pi]^3}\frac{d^3\theta}{(\ell(\theta)^s+a)^2}. \tag{2.3}$$

### Lemma 2.2
Fix $s\in(\tfrac34,1)$. As $a\downarrow0$,
$$h(0;a)=A_{3,s}-\delta_1(s)\,a^{\frac{3-2s}{2s}}\big(1+O(a^{\frac{4s-3}{2s}})\big),\qquad \delta_1(s):=\frac1{4\pi s}\frac1{\sin\!\big(\pi\frac{3-2s}{2s}\big)}=\frac{\Gamma(\frac{3-2s}{2s})\Gamma(\frac{4s-3}{2s})}{4\pi^2s}, \tag{2.4}$$
$$h_2(0;a)=c_2(s)\,a^{-\frac{\delta}{2s}}+C_0(s)+o(1),\qquad c_2(s):=\frac{\Gamma(\frac3{2s})\Gamma(2-\frac3{2s})}{4\pi^2s}, \tag{2.5}$$
with a finite constant $C_0(s)$ (numerically $C_0(0.8)=-0.16034\ldots$).

**Proof.** (2.4): write $A_{3,s}-h(0;a)=\frac1{(2\pi)^3}\int_{[-\pi,\pi]^3}\frac{a\,d^3\theta}{\ell^s(\ell^s+a)}$. The substitution $\theta=a^{1/(2s)}u$ and $\ell(a^{1/(2s)}u)^s\to a|u|^{2s}$ give, by dominated convergence on $|u|\le \pi a^{-1/(2s)}$,
$$A_{3,s}-h(0;a)=a^{\frac{3-2s}{2s}}\frac{4\pi}{(2\pi)^3}\int_0^\infty\frac{u^{2-2s}}{1+u^{2s}}du\,(1+o(1)),$$
and $\int_0^\infty u^{2-2s}(1+u^{2s})^{-1}du=\frac1{2s}B\big(\frac{3-2s}{2s},1-\frac{3-2s}{2s}\big)$ (valid for $\frac{3-2s}{2s}<1$, i.e. $s>\frac34$); the two forms of $\delta_1$ agree by $\Gamma(x)\Gamma(1-x)=\pi/\sin\pi x$. The relative error $O(a^{(4s-3)/(2s)})$ is the cube-cut-off remainder ($R^{3-4s}$ with $R\asymp a^{-1/(2s)}$); the lattice correction $\ell(\theta)=|\theta|^2(1+O(\theta^2))$ contributes $O(a^{1/s})$ relatively, which is smaller since $1/s>1$.
(2.5): substitute $\theta=a^{1/(2s)}u$: $h_2(0;a)=a^{\frac3{2s}-2}\frac{4\pi}{(2\pi)^3}\int_0^{\pi a^{-1/(2s)}}\frac{u^2\,du}{(1+u^{2s})^2}(1+o(1))$. Since $u\mapsto u^2(1+u^{2s})^{-2}\in L^1(0,\infty)$ for $s>\frac34$, the leading term is $c_2a^{-\delta/(2s)}$, and $\int_0^\infty u^2(1+u^{2s})^{-2}du=\frac1{2s}B(\frac3{2s},2-\frac3{2s})$ (valid for $\frac3{2s}<2$, i.e. $s>\frac34$) gives $c_2$. The constant $C_0$ collects the remainder of the outer region. $\square$

*Numerical check (`verify.py`):* at $s=0.8$, $(A_{3,s}-h(0;a))/(\delta_1a^{7/8})=0.740,0.805,0.854,0.890$ for $a=10^{-3},10^{-4},10^{-5},10^{-6}$, consistent with $1-O(a^{1/8})$; $h_2(0;a)-c_2a^{-1/8}=-0.1603$ to four digits on the same range.

### 2.3 The two-loop constant $B_s$

### Lemma 2.3
(a) $B_s$ of (0.3) is finite for $0<s<1$ and positive; (b) with $h(d):=(2\pi)^{-3}\int_{[-\pi,\pi]^3}e^{i\theta\cdot d}\ell(\theta)^{-s}d^3\theta$ ($d\in\mathbb Z^3$),
$$B_s=\sum_{d\in\mathbb Z^3}h(d)^3 \qquad(0<s<1), \tag{2.6}$$
the sum converging absolutely. (c) As $s\uparrow1$,
$$B_s=\frac{1}{96\pi^2(1-s)}+O(1). \tag{2.7}$$
(d) $\displaystyle h(d)=\frac{2^{-2s}\Gamma(\frac{3-2s}{2})}{\pi^{3/2}\Gamma(s)}\,|d|^{-(3-2s)}\big(1+O(|d|^{-2})\big)$ as $|d|\to\infty$.

**Proof.** (a) Near $\theta=\eta=0$ the integrand of (0.3) is $\asymp|\theta|^{-2s}|\eta|^{-2s}|\theta+\eta|^{-2s}$; in polar scaling the measure gives $\int r^{5-6s}dr$, convergent iff $s<1$; the singularities at $\theta=0$ with $\eta$ fixed and at $\eta=0$ are integrable since $2s<3$. (b) By Parseval on the Brillouin torus, $\sum_d h(d)^3=(2\pi)^{-6}\int\!\!\int\ell(\theta)^{-s}\ell(\eta)^{-s}\ell(\theta+\eta)^{-s}=B_s$: indeed $\sum_{d\in\mathbb Z^3}e^{i(\theta+\eta+\zeta)d}=(2\pi)^3\sum_{m}\delta(\theta+\eta+\zeta-2\pi m)$ after which only $m=0$ contributes on $[-\pi,\pi]^6$. Absolute convergence: $|h(d)|\le C|d|^{-(3-2s)}$ for large $d$ (Fourier transform of an $L^1$ symbol with an $|\theta|^{-2s}$ singularity), so $h(d)^3=O(|d|^{6s-9})$ and integrability requires $6s-9<-3\iff s<1$. (c) The divergence as $s\uparrow1$ comes from $\theta,\eta\to0$. Write $B_s=J_\delta(s)+O(1)$ with $J_\delta(s)=(2\pi)^{-6}\int_{|\theta|,|\eta|<\delta}|\theta|^{-2s}|\eta|^{-2s}|\theta+\eta|^{-2s}d^3\theta\,d^3\eta$. By the continuum star–triangle formula (valid for $\frac34<s<1$, cf. `smy4pcj4c/m2`),
$$\int_{\mathbb R^3}\frac{d^3\eta}{|\eta|^{2s}|\theta+\eta|^{2s}}=\frac{\pi^{3/2}\Gamma(\frac32-s)^2\Gamma(2s-\frac32)}{\Gamma(s)^2\Gamma(3-2s)}\,|\theta|^{3-4s}=:c(s)\,|\theta|^{3-4s},\qquad c(1)=\pi^3$$
(the convolution without the $(2\pi)^{-3}$ measure; with the $(2\pi)^{-3}$ measure included one has $\tilde c(s):=(2\pi)^{-3}c(s)$ and $\tilde c(1)=\frac18$, i.e. $(2\pi)^{-3}\int d^3\eta/(\eta^2|\theta+\eta|^2)=1/(8|\theta|)$, Lemma 2.4). Keeping the $(2\pi)^{-6}$ measure of (0.3) explicit,
$$J_\delta(s)=(2\pi)^{-6}c(s)\cdot\frac{4\pi\delta^{6-6s}}{6-6s}=(2\pi)^{-3}\tilde c(s)\cdot\frac{4\pi\delta^{6-6s}}{6-6s}.$$
Hence the residue is $(2\pi)^{-3}\,\tilde c(1)\,\frac{4\pi}{6}\,\frac1{1-s}=(2\pi)^{-6}c(1)\frac{4\pi}{6}\frac1{1-s}=\frac{\pi^3\cdot4\pi}{64\pi^6\cdot6}\frac1{1-s}=\frac{1}{96\pi^2(1-s)}$. (d) The large-$|d|$ asymptotics of $h$ is governed by the singularity $\ell(\theta)^{-s}\approx|\theta|^{-2s}$ at $\theta=0$: $h(d)\approx(2\pi)^{-3}\int_{\mathbb R^3}e^{i\theta d}|\theta|^{-2s}d^3\theta=(2\pi)^{-3}c_3(2s)|d|^{2s-3}$ with the standard Riesz constant $c_3(\alpha)=\pi^{3/2}2^{3-\alpha}\Gamma((3-\alpha)/2)/\Gamma(\alpha/2)$ (`smy4pcj4c/m2`, Lemma 1.2), which simplifies to the displayed coefficient; lattice corrections are $O(|d|^{-2})$ relative since $\ell(\theta)^s-|\theta|^{2s}=O(|\theta|^{2+2s})$. $\square$

*Numerical values (`verify.py`, lattice sum (2.6) truncated at $|d_i|\le16$ with the asymptotic tail (d)):*
$$B_{0.8}=0.03351(2),\qquad B_{0.85}=0.03081(5),\qquad B_{0.9}=0.03085(15),\qquad B_{0.95}=0.0388(2), \tag{2.8}$$
(the truncation error grows as $s\uparrow1$ because the tail decays as $D^{6s-6}$), and $B_s-\frac{1}{96\pi^2(1-s)}=0.028240,\,0.023775,\,0.020291,\,0.017712$ at $s=0.8,0.85,0.9,0.95$, a smooth $O(1)$ function of $s$ (consistency with (2.7)). At $s=1$, directly,

### Lemma 2.4 (exact $s=1$ convolution and logarithm)
$$\frac1{(2\pi)^3}\int_{\mathbb R^3}\frac{d^3l}{l^2\,|l+k|^2}=\frac1{8|k|}\quad(k\ne0),\qquad
J_0(0;a)\Big|_{s=1}:=\frac1{(2\pi)^6}\int\!\!\int\frac{d^3k\,d^3l}{(k^2+a)(l^2+a)((k+l)^2+a)}=\frac{1}{32\pi^2}\log\frac1a+O(1). \tag{2.9}$$

**Proof.** Feynman parametrization: $\int_{\mathbb R^3}\frac{d^3l}{(2\pi)^3}\frac1{(l^2+\Delta)^2}=\frac{1}{8\pi\sqrt\Delta}$ and $\int_0^1\frac{dx}{8\pi|k|\sqrt{x(1-x)}}=\frac1{8|k|}$. Then $\int\frac{d^3k}{(2\pi)^3}\frac1{k^2+a}\frac1{8|k|}=\frac1{16\pi^2}\int_0^\Lambda\frac{k\,dk}{k^2+a}=\frac1{32\pi^2}\log\frac{\Lambda^2}{a}+O(1)$. $\square$

### 2.4 The scaling function $\Phi_s$

For $p\in\mathbb R^3$ and $a>0$ let
$$J(p;a):=\frac1{(2\pi)^6}\int_{[-\pi,\pi]^6}\frac{d^3k\,d^3l}{(\ell(k)^s+a)(\ell(l)^s+a)(\ell(p-k-l)^s+a)}. \tag{2.10}$$

### Lemma 2.5
Fix $s\in(\frac34,1)$ and a compact $K\subset\mathbb R^3$. As $a\downarrow0$,
$$J(p;a)=B_s+a^{\frac{3(1-s)}{s}}\Phi_s\big(p/a^{\frac{1}{2s}}\big)+o\big(a^{\frac{3(1-s)}{s}}\big),\qquad p\in K, \tag{2.11}$$
with the absolutely convergent integral
$$\Phi_s(\kappa):=\frac1{(2\pi)^6}\int_{\mathbb R^6}\!\Big[\frac{1}{(1+|u|^{2s})(1+|v|^{2s})(1+|u+v+\kappa|^{2s})}-\frac{1}{|u|^{2s}|v|^{2s}|u+v+\kappa|^{2s}}\Big]d^3u\,d^3v, \tag{2.12}$$
convergent for $s>\frac34$; $\Phi_s(0)<0$ (strictly) and $\Phi_s(\kappa)\le0$ for all $\kappa$. In particular $J(p;a)\to B_s$ for every fixed $p$ as $a\downarrow0$.

**Proof.** Scale $k=a^{1/(2s)}u$, $l=a^{1/(2s)}v$ in the difference $J(p;a)-B_s$; the difference of the two integrands decays as $|u|^{-4s}|v|^{-2s}|u+v|^{-2s}$ at infinity, which is integrable for $8s>6$, and is integrable at the singular set since $2s<3$; dominated convergence gives (2.11)–(2.12). The sign follows from $\partial_a J(p;a)<0$ pointwise (every $a$-derivative of the three factors is negative) and $J(p;a)\le J(p;0)=B_s$ for $p=0$; strictness from strict monotonicity. $\square$

*Remark.* $\Phi_s$ is a new object: it is the $a^{3(1-s)/s}$ coefficient measuring the crossover between the massless lattice integral $B_s$ and the massive one. It is not expressible in elementary constants; its value enters the renormalized two-point function at order $\lambda^2$ (Theorem 3.1). Numerically, extrapolating the torus computation of §7 gives $\Phi_{0.8}(\kappa)\approx-0.11$ at $\kappa=0.785$.

---

## 3. Two-loop renormalization theorem

Change to unit-lattice variables: put $\psi(n):=\varepsilon^{\frac{3-2s}{2}}\varphi(\varepsilon n)$ on the torus with $L=M/\varepsilon$ sites per direction and unit lattice spacing. Then (0.1) becomes, exactly,
$$S=\sum_{n}\Big[\psi(-\Delta_1)^s\psi+\frac g2\psi^4+(a-\rho)\psi^2\Big],\qquad g:=\lambda\varepsilon^{\delta},\quad a:=m^2\varepsilon^{2s},\quad \rho:=r_{\varepsilon,M}\varepsilon^{2s}. \tag{3.1}$$
The physical two-point function is $\widehat C_\varphi(k)=\varepsilon^{2s}\widehat C_\psi(\varepsilon k)$, so
$$\mathcal C_\varepsilon(k):=2\varepsilon^3\widehat C_\varphi(k)=2\varepsilon^{2s}\,\widehat C_\psi(\varepsilon k). \tag{3.2}$$
Write $\widehat C_\psi(p)=\widehat G(p)+\lambda\mathcal C^{(1)}_\psi(p)+\lambda^2\mathcal C^{(2)}_\psi(p)+\dots$ with the expansion (1.12) evaluated at $G$ = the Gaussian covariance with $a$, i.e. $\widehat G(p)=\frac1{2(\ell(p)^s+a)}$. Let $\rho_1:=r_1\varepsilon^{2s-\delta}=r_1\varepsilon^{3-2s}$, $\rho_2:=r_2\varepsilon^{2s-2\delta}=r_2\varepsilon^{6-6s}$.

### Theorem 3.1 (order-by-order small-$\varepsilon$ asymptotics)
Fix $s\in(\frac34,1)$, $m>0$, $k\in\mathbb R^3\setminus\{0\}$, and let $r_1(\varepsilon),r_2(\varepsilon)\in\mathbb R$ be arbitrary. Put $\mathcal C_\varepsilon(k)=\mathcal C^{(0)}_\varepsilon(k)+\lambda\,\mathcal C^{(1)}_\varepsilon(k)+\lambda^2\mathcal C^{(2)}_\varepsilon(k)+O(\lambda^3)$ for the right-Taylor coefficients of (3.2). Then, as $\varepsilon\downarrow0$ with $k$ fixed,
$$\mathcal C^{(0)}_\varepsilon(k)=\frac{1}{|k|^{2s}+m^2}+O(\varepsilon^2). \tag{3.3}$$
$$\mathcal C^{(1)}_\varepsilon(k)=\frac{\varepsilon^{2s-3}\big(2\rho_1(\varepsilon)-3A_{3,s}\big)}{2(|k|^{2s}+m^2)^2}+\frac{\frac32\,\delta_1\,m^{\alpha_0}}{(|k|^{2s}+m^2)^2}+o(1),\qquad \alpha_0=\frac{3-2s}{s}. \tag{3.4}$$
$$\begin{aligned}
\mathcal C^{(2)}_\varepsilon(k)=&\ \frac{\varepsilon^{6s-6}\big(\rho_2(\varepsilon)+\frac32B_s\big)}{(|k|^{2s}+m^2)^2}
+\frac{\frac32\,m^{\alpha_1}\Phi_s(k/m^{1/s})-\frac94\,\delta_1c_2\,m^{\alpha_1}}{(|k|^{2s}+m^2)^2}
+\frac{\frac94\,\delta_1^2\,m^{2\alpha_0}}{(|k|^{2s}+m^2)^3}+o(1),
\end{aligned} \tag{3.5}$$
where $\alpha_1:=\frac{6(1-s)}{s}$.

**Remark 3.1.1 (all errors).** In (3.3) the $O(\varepsilon^2)$ comes from $\ell(\varepsilon k)^s=(\varepsilon|k|)^{2s}(1+O(\varepsilon^2k^2))$. In (3.4) the error is $O(\varepsilon^2)$ plus the error in Lemma 2.2. In (3.5) the $o(1)$ collects $O(\varepsilon^2)$, $O(a^{(4s-3)/(2s)})$, $O(\varepsilon^{6-6s})$ pieces (from Lemma 2.2's relative errors and the $C_0$ part of $h_2$) and $O(|k|)$-independent lattice corrections.

**Proof.** Unit-lattice form of (1.12), using $r\to\rho$, $\lambda\to g$, $\varepsilon\to1$:
$\widehat C_\psi(p)=\widehat G(p)+(2\rho-6gG(0))\widehat G(p)^2+g^2[36G(0)^2\widehat G^3+36G(0)G_2(0)\widehat G^2+24\widehat G^2I_{\rm sun}]-12g\rho[2G(0)\widehat G^3+G_2(0)\widehat G^2]+4\rho^2\widehat G^3$ (to $O(g^2)$ with $\rho=\rho_1g+\rho_2g^2$). Using $\widehat G(p)=\frac1{2A}$, $A=\ell(p)^s+a$, $G(0)=\frac12h(0;a)$, $G_2(0)=\frac14h_2(0;a)$, $I_{\rm sun}=\frac18J(p;a)$, this is
$$\begin{aligned}
\widehat C_\psi(p)=\frac1{2A}&+\frac{g}{A^2}\Big[\frac{\rho_1}{2}-\frac34h(0;a)\Big]\\
&+\frac{g^2}{A^2}\Big[\frac{\rho_2}{2}+\frac98h(0;a)h_2(0;a)-\frac34\rho_1h_2(0;a)+\frac34J(p;a)\Big]
+\frac{g^2}{A^3}\Big[\frac98h^2-\frac32\rho_1h+\frac12\rho_1^2\Big]+O(g^3),
\end{aligned} \tag{3.6}$$
with $h\equiv h(0;a)$; note $\frac98h^2-\frac32\rho_1h+\frac12\rho_1^2=\frac12\big(\frac32h-\rho_1\big)^2$. Multiplying by $2\varepsilon^{2s}$, using $A(\varepsilon k)=\varepsilon^{2s}(|k|^{2s}+m^2)(1+O(\varepsilon^2))$, $g=\lambda\varepsilon^\delta$, $\rho_i=r_i\varepsilon^{2s-\dots}$, and Lemma 2.2 and Lemma 2.5 gives (3.3)–(3.5). For instance the $g^2/A^2$ terms produce the coefficients: $\rho_2/2\mapsto \varepsilon^{2s}g^2\rho_2/A^2=\varepsilon^{6s-6}\rho_2\cdot 2/(|k|^{2s}+m^2)^2$; $\frac34J\mapsto \frac32\varepsilon^{6s-6}J(p;a)/(|k|^{2s}+m^2)^2$; $-\frac98 h_2(A_{3,s}-h)=-\frac98\delta h_2\mapsto-\frac94\varepsilon^{6s-6}\delta h_2/(|k|^{2s}+m^2)^2\mapsto-\frac94\delta_1c_2m^{\alpha_1}/(|k|^{2s}+m^2)^2$; and the $g^2/A^3$ term gives $\frac94\delta_1^2m^{2\alpha_0}/(|k|^{2s}+m^2)^3$. Splitting $J(p;a)=B_s+(J-B_s)$ yields (3.5) and cancels the $\varepsilon^{6s-6}$ term exactly when $\rho_2=-\frac32B_s$. $\square$

### Corollary 3.2 (two-loop renormalized two-point function)
Let $r_{\varepsilon,M}=\lambda r_1+\lambda^2r_2$ with
$$r_1=\frac32A_{3,s}\varepsilon^{2s-3},\qquad r_2=-\frac32B_s\varepsilon^{6s-6}+c_{\rm fin} \tag{3.7}$$
($c_{\rm fin}\in\mathbb R$ arbitrary finite part). Then for every fixed $k\neq0$
$$\begin{aligned}
\lim_{\varepsilon\downarrow0}\Big\{\mathcal C^{(0)}_\varepsilon(k)+\lambda\mathcal C^{(1)}_\varepsilon(k)+\lambda^2\mathcal C^{(2)}_\varepsilon(k)\Big\}
=&\ \frac1{|k|^{2s}+m^2}+\lambda\,\frac{\frac32\delta_1m^{\alpha_0}}{(|k|^{2s}+m^2)^2}\\
&+\lambda^2\Big\{\frac{c_{\rm fin}+\frac32m^{\alpha_1}\Phi_s(k/m^{1/s})-\frac94\delta_1c_2m^{\alpha_1}}{(|k|^{2s}+m^2)^2}
+\frac{\frac94\delta_1^2m^{2\alpha_0}}{(|k|^{2s}+m^2)^3}\Big\}.
\end{aligned} \tag{3.8}$$

### Theorem 3.3 (uniqueness of the divergent counterterm)
Fix $s\in(\frac34,1)$, $m>0$, $k\neq0$ and a family $r_{1}(\varepsilon),r_2(\varepsilon)$.
(a) $\sup_{\varepsilon}|\mathcal C^{(1)}_\varepsilon(k)|<\infty$ if and only if $r_1(\varepsilon)=\frac32A_{3,s}\varepsilon^{2s-3}+O(1)$ (more precisely $2r_1\varepsilon^{3-2s}-3A_{3,s}=O(\varepsilon^{3-2s})$); under this condition the limit of $\mathcal C^{(1)}_\varepsilon(k)$ is (3.4) shifted by $\lim_{\varepsilon\to0}\varepsilon^{2s-3}\big(r_1\varepsilon^{3-2s}-\frac32A_{3,s}\big)/(|k|^{2s}+m^2)^2$.
(b) If in addition $\sup_\varepsilon|\mathcal C^{(2)}_\varepsilon(k)|<\infty$, then $r_2(\varepsilon)=-\frac32B_s\varepsilon^{6s-6}+O(1)$.
In particular, among all counterterm families represented by bounded functions of $\varepsilon$ times these powers, the divergent parts $\frac32A_{3,s}\varepsilon^{2s-3}$ (one loop) and $-\frac32B_s\varepsilon^{6s-6}$ (two loops) are unique.

**Proof.** Immediate from (3.4), (3.5): $\mathcal C^{(1)}_\varepsilon(k)$ stays bounded iff $2\rho_1(\varepsilon)-3A_{3,s}=O(\varepsilon^{3-2s})$; since $h(0;a)=A_{3,s}-\delta_1a^{(3-2s)/(2s)}(1+o(1))$ the second term of (3.4) is $O(1)$. Similarly (3.5) is bounded iff $\rho_2(\varepsilon)+\frac32B_s=O(\varepsilon^{6-6s})$, i.e. $r_2=-\frac32B_s\varepsilon^{6s-6}+O(1)$. (The other terms of (3.5) are $O(1)$ by Lemmas 2.2, 2.5.) $\square$

### Corollary 3.4 (renormalized coupling)
Define the renormalized quartic coupling $\lambda_{\rm ren}$ as the zero-momentum 1PI four-point vertex of the continuum scaling limit in the normalization of (0.1) (so the tree vertex is $\lambda$). Then no coupling counterterm is needed for $s>\frac34$, and
$$\lambda_{\rm ren}=\lambda-18\,c_2(s)\,m^{\frac3s-4}\,\lambda^2+O(\lambda^3),\qquad s\in(\tfrac34,1]. \tag{3.9}$$

**Proof.** In the canonical normalization $\int[\frac12\varphi K\varphi+\frac u{4!}\varphi^4]$ with $u=12\lambda$ (`smy4nezdq/m8`), the one-loop 1PI four-point vertex at zero momentum is $\Gamma_4(0)=u-\frac32u^2I(0)+O(u^3)$ with the convergent massive fish integral $I(0)=\frac1{(2\pi)^3}\int_{\mathbb R^3}\frac{d^3q}{(|q|^{2s}+m^2)^2}=c_2(s)m^{3/s-4}$ (scale $q=m^{1/s}v$ and use the Beta integral of Lemma 2.2). Dividing by $12$ gives (3.9). (UV convergence of the fish: $\int^\infty q^{2-4s}dq$ converges iff $s>\frac34$; IR convergence: $q^{2-4s}$ integrable at $0$.) $\square$

---

## 4. The endpoint $s=1$: logarithmic two-loop counterterm

At $s=1$ the exponent $6s-6$ vanishes. From (2.7), as $s\uparrow1$,
$$\lambda^2r_2=-\frac{3\lambda^2}{2}B_s\,\varepsilon^{6s-6}=-\frac{\lambda^2}{64\pi^2}\Big(\frac1{1-s}+6\log\frac1\varepsilon+O(1)\Big), \tag{4.1}$$
so after subtracting the analytic pole (a convention) the $\varepsilon$-dependent two-loop mass counterterm at $s=1$ is
$$\lambda^2 r_2\big|_{s=1,\ \log}=-\frac{3\lambda^2}{32\pi^2}\log\frac1\varepsilon. \tag{4.2}$$
Independently, at $s=1$ one has the exact $J_0(0;a)=\frac1{32\pi^2}\log(1/a)+O(1)$ of Lemma 2.4; since $a=m^2\varepsilon^2$, $\log(1/a)=2\log(1/\varepsilon)+O(1)$, and the divergence of $\mathcal C^{(2)}$ is $\frac32 J_0(0;a)/(|k|^2+m^2)^2=\frac{3}{32\pi^2}\log(1/\varepsilon)/(|k|^2+m^2)^2$ (here $\varepsilon^{6s-6}=1$ in (3.5)), which is cancelled exactly by $\rho_2=r_2\varepsilon^{6-6s}=r_2$ with (4.2). Both routes agree. Note that this is a pure logarithm, precisely the standard two-loop logarithmic mass divergence of $\varphi^4_3$, to be compared with the one-loop linear divergence $r_1|_{s=1}=\frac{3\lambda}{2}A_{3,1}\varepsilon^{-1}=\frac{3\lambda}{4}W_3\varepsilon^{-1}$ (`smy4920nh/m6`, Prop. 4.6).

*Numerical check (`verify.py`):* on the $192^3$ torus at $s=1$, the finite differences of $J_0(0;a)$ give slopes $0.00326$ (between $a=3\cdot10^{-3}$ and $10^{-3}$) against the predicted $\frac1{32\pi^2}=0.003166$, consistent to $3\%$ (the discrepancy is the expected finite-volume correction $L/\xi\approx3.3$).

---

## 5. All-order structure and uniform boundedness

### Proposition 5.1 (power counting; recap and consequences)
Let $d=3$, $s\in(\frac34,1)$, $\delta=4s-3$. A connected 1PI graph with $E$ external legs and $V$ quartic vertices has superficial degree
$$D_E(V)=3-\frac{3-2s}{2}E-\delta V. \tag{5.1}$$
Hence:
(i) $D_2(V)=2s-\delta V$; the number of superficially divergent mass graphs is finite, $V\le V_{\max}:=\lfloor2s/\delta\rfloor$ (e.g. $V_{\max}=8$ at $s=0.8$, $V_{\max}=3$ at $s=0.9$, $V_{\max}=2$ at $s=1$).
(ii) $D_4(V)=-\delta(V-1)$, so only the tree $(V=1)$ is non-negative: **no coupling counterterm** at any order.
(iii) $D_2(V)<2$ always: no wavefunction counterterm.
(iv) For every $E\ge2$ and every $V>V_{\max}$, $D_E(V)\le D_2(V)=2s-\delta V<0$. (Vacuum graphs $E=0$ still have $D_0(V)=3-\delta V\ge0$ for $V\le3/\delta$, but they cancel between numerator and denominator in every normalized correlation.)
Consequently the only counterterms needed are the mass counterterms $r_1,\dots,r_{V_{\max}}$, and $\mathcal C_\varepsilon(k)$ has no vacuum-graph contamination beyond the finite volume normalization.

**Proof.** Euler: $4V=2I+E$, $L=I-V+1$, $D=dL-2sI$. Part (i)–(iii): insert $d=3$; $D_2(V)=3-(3-2s)-\delta V=2s-\delta V\le 3-2s<2$ for $s\ge\frac34$; $D_4(V)=3-2(3-2s)-\delta V=\delta(1-V)$. Part (iv): for $E\ge0$, $D_E(V)\le D_0(V)=3-\delta V<3-2s\le0$ once $V>2s/\delta$. $\square$

### Proposition 5.2 (uniform boundedness above $V_{\max}$; statement and proof sketch)
Fix $s\in(\frac34,1)$, $m>0$, $k\ne0$ and $V>V_{\max}$. Let $r_1,\dots,r_V$ be any fixed bounded functions of $\varepsilon$. Then the right-Taylor coefficient $[\lambda^V]\mathcal C_\varepsilon(k)$ of the rescaled two-point function is bounded uniformly along the DGR scaling $\varepsilon\downarrow0$, $M/\varepsilon\to\infty$:
$$\sup_{\varepsilon,M}\big|[\lambda^V]\mathcal C_\varepsilon(k)\big|\le C(V,s,m,k)<\infty. \tag{5.2}$$
Consequently the formal expansion of $\mathcal C_\varepsilon(k)$ is well-defined and termwise uniformly bounded once the finitely many counterterms $r_1,\dots,r_{V_{\max}}$ are chosen with the divergent parts of Theorem 3.3 (their finite parts remaining free).

**Proof sketch.** $[\lambda^V]\mathcal C_\varepsilon(k)$ is a finite sum of connected 1PI diagrams with $V$ vertices, $E=2$, external momentum $k$ (with subtractions from the $r_j$, $j\le V$). By (iv) every such diagram, including every subdivergence-subtracted subdiagram with $V'\ge V_{\max}+1$ vertices, has negative UV degree, hence is UV-convergent. The IR behaviour on the torus with lattice mass $a=m^2\varepsilon^{2s}$ is controlled by the same homogeneity count: after scaling the loop momenta by $a^{1/(2s)}$ each loop contributes $a^{3/(2s)}$ and each propagator $a^{-1}$, so the IR degree of a graph with $L$ loops and $I$ lines is $3L/(2s)-I$, whose sign is that of $D_2(V)$; hence for $V>V_{\max}$ no IR divergence occurs in the scaling region, and the remaining momentum regions are separated by the mass scale $m$ in physical units. Dominated convergence then gives (5.2). We do not enumerate the finite set of subdivergences; the argument is the standard superrenormalizable power-counting theorem (`smy4920nh/m6`, Thm. 4.1) combined with the explicit $a$-scaling. $\square$

---

## 6. Schwinger–Dyson identities and subsequence limits

### 6.1 The exact identity and its renormalized content

Proposition 1.1 is exact for every finite $(\varepsilon,M)$. Divide it by $2\varepsilon^3$, multiply by $\varepsilon^6 h(x,y)$ for a smooth test function $h$ on $\mathbb R^3\times\mathbb R^3$ (supported in a fixed compact set) and sum over $x,y$: with $\sum_x\varepsilon^3f(x)\to\int f$,
$$\begin{aligned}
&\varepsilon^6\!\!\sum_{x,y}\big[((-\Delta_\varepsilon)^sC_\varepsilon)(x,y)+m^2C_\varepsilon(x,y)\big]h(x,y)
+\lambda\varepsilon^6\!\!\sum_{x,y}\kappa_{4,\varepsilon}(x,x,x,y)h(x,y)\\
&\qquad\qquad\to \frac12\int h(x,x)\,dx. \tag{6.1}
\end{aligned}$$
(Here one uses $A_\varepsilon-m^2=3\lambda C_\varepsilon(0)-r_\varepsilon=o(1)$ in the sense of Theorem 3.3: in unit-lattice variables $\rho_1=r_1\varepsilon^{2s-\delta}$ and $\frac32h(0;a)-\rho_1\to0$.) The first sum is the distributional pairing of $C_\varepsilon$ with $\varepsilon^6[(-\Delta_\varepsilon)^s_x+m^2]$; the second is the coincidence functional of $\kappa_{4,\varepsilon}$; the right side is a distribution supported on the diagonal.

**Obstruction to the limit.** The coincidence functional $\varepsilon^6\sum_{x,y}\kappa_{4,\varepsilon}(x,x,x,y)h(x,y)$ is *not* uniformly controlled by the DGR quartic-moment estimates, and it is not a distribution at order $\lambda$ for our range of $s$: by the cumulant expansion at order $\lambda$ (one quartic vertex),
$$\kappa_{4,\varepsilon}(x_1,\dots,x_4)=-\frac{\lambda\varepsilon^3}{2}\sum_z\kappa\big(\varphi_{x_1},\varphi_{x_2},\varphi_{x_3},\varphi_{x_4},\varphi_z^4\big)+O(\lambda^2)
=-12\lambda\varepsilon^3\!\!\sum_z\prod_{i=1}^4G(x_i,z)+O(\lambda^2),$$
because the five-variable cumulant with the quartic vertex equals $\kappa(\varphi_{x_1},\dots,\varphi_{x_4},\varphi_z^4)=4!\prod_{i=1}^4G(x_i,z)=24\prod_iG(x_i,z)$ (exact Wick identity; checked symbolically in `verify.py` §S1 and numerically on a torus in §S2). Hence
$$\kappa_{4,\varepsilon}(x,x,x,y)=-12\lambda\varepsilon^3\sum_zG(x,z)^3G(y,z)+O(\lambda^2),$$
whose short-distance behaviour near $y=x$ is $\int d^3z\,G(x,z)^4\asymp\int d^3z\,|x-z|^{8s-12}$, convergent at $z=x$ iff $8s>9$, i.e. $s>\frac98$. For $\frac34<s\le\frac98$ the cubic composite $\varphi^3$ is not a distribution (the archived $L^2$ Wick threshold is $s_3=1$, `smy4920nh/m6`; our pointwise criterion is even weaker, $s>9/8$). Thus:

### Proposition 6.1 (distributional SD identity for subsequence limits; conditional form)
Let $(\varepsilon_k,M_k)$ be a sequence with $\varepsilon_k\downarrow0$, $M_k\to\infty$, $M_k/\varepsilon_k\to\infty$, along which $\nu_{\varepsilon_k,M_k}\Rightarrow\mu$ and $r_{\varepsilon_k,M_k}$ satisfies the renormalization condition $r_{\varepsilon_k,M_k}=\frac{3\lambda}2A_{3,s}\varepsilon_k^{2s-3}+O(1)$. Then:
(a) for all $f,g\in\mathcal S(\mathbb R^3)$, $\mathbb E_{\nu_{\varepsilon_k}}[\varphi(f)\varphi(g)]\to C_\mu(f,g)$ exists along a further subsequence, and $C_\mu$ is a positive-definite kernel;
(b) if in addition the distributions $K_{\varepsilon}$ defined by $\langle K_\varepsilon,h\rangle:=\lambda\varepsilon^6\sum_{x,y}\kappa_{4,\varepsilon}(x,x,x,y)h(x,y)$ converge in $\mathcal D'(\mathbb R^3\times\mathbb R^3)$ to some $K$, then the limit $C_\mu$ satisfies
$$\langle(-\Delta)^s_xC_\mu,h\rangle+m^2\langle C_\mu,h\rangle+\langle K,h\rangle=\frac12\int h(x,x)\,dx\qquad\forall h\in C_c^\infty(\mathbb R^3\times\mathbb R^3), \tag{6.2}$$
where $(-\Delta)^s_x$ acts distributionally in the first variable; on the open set $\{x\ne y\}$ the right side vanishes.

**Proof.** (a) is the tightness plus uniform quartic-moment control of DGR (`smy4920nh/m3,m7`, `smy4nezdq` synthesis): the moments $\mathbb E[\varphi(f)^{2}]$ are uniformly bounded and converge along subsequences; polarization gives the kernels. (b) In (6.1) the first sum converges to $\langle(-\Delta)^s_xC_\mu,h\rangle+m^2\langle C_\mu,h\rangle$ because $\varepsilon_k^6\sum_{x,y}[(-\Delta_{\varepsilon_k})^s C_{\varepsilon_k}](x,y)h(x,y)=\varepsilon_k^6\sum_{x,y,z}[(-\Delta_{\varepsilon_k})^s]_{xz}C_{\varepsilon_k}(z,y)h(x,y)$ and $[(-\Delta_{\varepsilon_k})^s]_{xz}$ is a symmetric kernel converging distributionally to $(-\Delta)^s\delta$, while $C_{\varepsilon_k}\to C_\mu$ in $\mathcal D'$; the counterterm difference $A_\varepsilon-m^2=o(1)$ contributes $o(1)\cdot\varepsilon^6\sum C_\varepsilon h=o(1)$ since $C_\varepsilon$ stays a bounded distribution test family. $\square$

*Status.* Proposition 6.1(b) is conditional at $s\le9/8$ because the coincidence distribution $K$ is not known to exist: it is exactly the renormalization of the composite field $\varphi^3$, which is not a distribution in the DGR window $s\le1$. At $s>\frac98$ (outside the DGR window) the order-$\lambda$ part of the coincidence kernel is locally integrable by the computation above: $\kappa_{4,\varepsilon}(x,x,x,y)\to-12\lambda\int d^3z\,G(x,z)^3G(y,z)$, so $K(x,y)=-12\lambda^2\int d^3z\,G(x,z)^3G(y,z)+O(\lambda^3)$ and (6.2) holds at order $\lambda^2$; at the next order the same criterion fails again for some graphs, so no unconditional statement is claimed. What *is* unconditional is the exact finite-volume identity (1.1) and the renormalization statement that the coefficient $A_\varepsilon$ appearing in it has a finite limit iff $r_\varepsilon=\frac{3\lambda}2A_{3,s}\varepsilon^{2s-3}+O(1)$.

---

## 7. Numerical verification summary (`verify.py`)

The script is deterministic (numpy/scipy/sympy) and saves its output. It checks:
1. exact Wick/cumulant coefficients (1.3)–(1.6) by pairing enumeration (exact integers), and the five-variable cumulant $\kappa(\varphi_{x_1},\varphi_{x_2},\varphi_{x_3},\varphi_{x_4},\varphi_z^4)=24\prod_iG(x_i,z)$ giving the order-$\lambda$ connected four-point coefficient $\kappa_4=-12\lambda\varepsilon^3\sum_z\prod_iG(x_i,z)+O(\lambda^2)$ (also checked numerically on a torus);
2. the momentum-space formulas (1.8),(1.9),(1.12) on a $3^3$ torus ($10^{-15}$ agreement);
3. $A_{3,s}$ from (2.1) for $s=0.8,0.85,0.9,0.95,1$, $A_{3,1}=W_3/2$ with $W_3=0.505462020$ (agreement with the independent $3$-dimensional Gauss quadrature), and the star-triangle normalization $c(1)=\pi^3$, $(2\pi)^{-3}c(1)=\frac18$, $(2\pi)^{-6}c(1)\frac{4\pi}{6}=\frac{1}{96\pi^2}$;
4. Lemma 2.2 at $s=0.8$: ratio $(A_{3,s}-h(0;a))/(\delta_1a^{7/8})\to1$ and $h_2(0;a)-c_2a^{-1/8}=C_0=-0.16034$ constant over $a\in[10^{-6},10^{-3}]$;
5. Lemma 2.3: $B_s=\sum_d h(d)^3$ (heat-kernel representation) for $s=0.8,0.85,0.9,0.95$ with tail; $B_{0.8}=0.03350(2)$; the residue identity (2.7) reproduced numerically as a smooth difference;
6. Lemma 2.4: the $\frac1{32\pi^2}$ slope at $s=1$ from torus FFT;
7. the torus DGR-scaling test of Theorem 3.1 at $s=0.8,m=1,M=8$ ($L=32,\dots,192$, $k=2\pi/8$):
   - $\mathcal C^{(1)}_\varepsilon(k)/\big(\frac32\delta_1m^{\alpha_0}/(|k|^{2s}+m^2)^2\big)=1-0.619\,\varepsilon^{0.2}+O(\varepsilon^{0.4})$ (the correction exponent is $(4s-3)/(2s)$), with the ratio $1-0.619\varepsilon^{0.2}$ stable to three digits from $L=32$ to $L=192$;
   - with $r_2=-\frac32B_s\varepsilon^{6s-6}$ the coefficient $\mathcal C^{(2)}_\varepsilon(k)$ is bounded and decreasing toward $-0.07\pm0.01$; subtracting the explicit constant part $-\frac94\delta_1c_2m^{\alpha_1}/kk^2+\frac94\delta_1^2m^{2\alpha_0}/kk^3$ leaves $(3/2)\Phi_{0.8}(0.785)/kk^2$ with $\Phi_{0.8}(0.785)\approx-0.11$;
   - with $r_2=0$ it diverges like $\frac32B_s\varepsilon^{6s-6}/(|k|^{2s}+m^2)^2$ (at $L=128$: $+0.49$ against the predicted $0.0178\cdot\varepsilon^{-1.2}=0.49$);
   - the critical $\rho_2$ extracted from the cancellation equals $-\frac32\,0.0335(2)=-\frac32B_{0.8}$.

---

## 8. References to archived results

- `smy4920nh/m6` (Prop. 4.5–4.6, Thm. 4.1): power counting, $A_{3,s}$, $A_{3,1}=W_3/2$, one-loop counterterm $r_{\varepsilon,M}\sim\frac{3\lambda}{2}A_{3,s}\varepsilon^{2s-3}$.
- `smy4920nh/m3,m7`; `smy4920nh/m8`; `smy4nezdq` synthesis: DGR tightness, symmetries, reflection positivity, quartic moments, counterterm normalization, $C_{\rm DGR}=\frac12G_\varepsilon$.
- `smy4nezdq/m8`: one-loop beta function, Wilson–Fisher point, canonical normalization $u=12\lambda$.
- `smy4nezdq/m5`: zero-radius theorem, convex APS gap.
- `smy4pcj4c/m1`: algebraic tail $K_{3,s}$, convex massive clustering.
- `smy4pcj4c/m2`: harmonic Fourier calculus and Riesz constants $c_3(\alpha)$.
- `smy4nezdq/m3`: $B_3$ invariants, harmonic ladder.
