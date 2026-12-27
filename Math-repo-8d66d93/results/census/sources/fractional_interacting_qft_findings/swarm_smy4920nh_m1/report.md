# Källén–Lehmann spectral constraints, mass-gap comparisons, and a quartic-tail counterexample for fractional $\Phi^4_3$

**Author:** member `m1` (direction d3), swarm `smy4920nh`  
**Date:** 26 December 2026  
**Deliverable type:** exact spectral/representation theorems, explicit continuum Gaussian benchmarks, and an exact counterexample. Continuum interacting statements are separated from exact free and finite-model statements.

---

## 0. Summary

This report addresses the spectral/mass-gap/triviality part (D3) of the fractional Euclidean QFT problem. The rigorous results are:

1. **Spectral constraints for any OS scalar two-point function.** For an Osterwalder–Schrader scalar theory with Källén–Lehmann (KL) measure $\rho\ge0$ on mass-squared $\lambda\ge0$:
   - the zero-spatial-mode time correlator is a Laplace transform of a positive energy measure; its exponential decay rate equals the bottom of that measure's support;
   - the total KL mass is recovered from the UV limit
     \[
     \lim_{|p|\to\infty}|p|^2\widehat S_2(p)=\rho([0,\infty))\in[0,\infty]
     \tag{0.1}
     \]
     (whenever the KL integral is represented pointwise), so every fractional UV asymptotic $|p|^{-2s}$ with $0<s<1$ forces **infinite total KL mass** and rules out a finite sum of free-particle atoms;
   - an atom $Z\delta_{m^2}$ at the bottom of the spectrum produces the positive Yukawa tail $Z G_{d,m}(x)$, while a non-atomic threshold can have a mass gap with no one-particle pole.

2. **Exact separation of the two natural massive fractional covariances.** Let $a>0$ and $0<s<1$.
   - **Model A (DGR / inverse-sum kernel):**
     $\widehat C_A(p)=(|p|^{2s}+a)^{-1}$. Its positive KL density is supported on all of $(0,\infty)$; hence its mass gap is $0$ and its position-space correlator decays algebraically,
     \[
     C_A(x)\sim K_{d,s}\,a^{-2}|x|^{-d-2s},\qquad
     K_{d,s}=\frac{4^s s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}>0 .
     \tag{0.2}
     \]
     Its susceptibility $\chi_A=\int C_A\,dx=1/a$ is finite, while its second spatial moment diverges for every $0<s<1$.
   - **Model B (fractional inverse power / shifted fractional kernel):**
     $\widehat C_B(p)=(p^2+a)^{-s}$. Its KL density is
     $\frac{\sin\pi s}{\pi}(\lambda-a)^{-s}\mathbf 1_{\lambda>a}$; its mass gap is $\sqrt a>0$, there is no atom at $a$ for $s<1$, and
     \[
     C_B(x)=\frac{2}{\Gamma(s)(4\pi)^{d/2}}
       \left(\frac{|x|}{2\sqrt a}\right)^{s-d/2}
       K_{d/2-s}(\sqrt a\,|x|)
     \sim \text{const}\cdot e^{-\sqrt a\,|x|}|x|^{s-(d+1)/2}.
     \tag{0.3}
     \]
     All spatial moments are finite. At $s=1$ both models collapse to the local massive free field with atom $\delta_a$.
   Thus the UV exponent, Euclidean invariance, reflection positivity and finiteness of susceptibility do **not** determine whether there is a mass gap; the two kernels have the same UV exponent $|p|^{-2s}$ but opposite gap behaviour.

3. **Interacting mass gap is not a consequence of the DGR listed properties.** An explicit probability measure on $\mathcal S'(\mathbb R^3)$ supported on constant fields $\varphi_\xi(x)\equiv\xi$, with symmetric quartic marginal $p(\xi)\propto e^{-\kappa\xi^4}$, has:
   translation invariance, full $O(3)$ Euclidean invariance, reflection positivity, symmetry, non-Gaussianity, and satisfies the DGR quartic exponential-tail bound
   $\int e^{\theta\|(1+|x|)^{-b}(1-\Delta)^{-a}\varphi\|_{L^2}^4}\nu(d\varphi)<\infty$
   (explicitly for $b=2$, $\kappa=20$, $\theta=1$);
   yet it has **no clustering and no mass gap** (its transfer generator is zero and its two-point function is constant in time). Hence the DGR properties alone, even with full Euclidean invariance, do not force a mass gap; clustering/ergodicity or an explicit interacting argument is indispensable.

4. **Status of fractional $\Phi^4_3$ and of triviality.** The DGR free kernel is Model A: already its Gaussian covariance has no mass gap for $s<1$. The 2026 fractional-$\Phi^4_2$ mass-gap theorem of Duch–Gubinelli (arXiv:2611.17119) uses the **shifted** operator $(1-\Delta)^{\sigma/2}$, i.e. Model B, and therefore does not directly apply to DGR's $\left((-\Delta)^s+m^2\right)^{-1}$ covariance. Combined with the Gaussian reflection-positivity threshold $s\le1$ and the superrenormalizability threshold $s>d/4$, the standard Gaussian/quartic window is empty in $d\ge4$ except the local marginal point $(d,s)=(4,1)$, where the lattice $\phi^4_4$ scaling limit is known to be Gaussian (Aizenman–Duminil-Copin). In $d=3$, DGR's non-Gaussianity theorem rules out a Gaussian (trivial) accumulation point in the whole range $s\in(3/4,1]$.

Sections 1–3 prove the exact statements; Section 4 records what is and is not known for interacting measures; Section 5 lists deterministic verification (`verify.py`, `verify_output.txt`); Section 6 states prior art and exactly what is new.

---

## 1. Conventions and the general spectral theorem

### 1.1 Fourier convention and two fractional models

We use
\[
\widehat f(p)=\int_{\mathbb R^d}e^{-ip\cdot x}f(x)\,dx,\qquad
f(x)=\int_{\mathbb R^d}e^{ip\cdot x}\widehat f(p)\frac{d^dp}{(2\pi)^d}.
\]
Here $p\in\mathbb R^d$ is Euclidean momentum and $p^2=|p|^2=|p_0|^2+|\mathbf p|^2$.

We compare two scalar Gaussian Euclidean covariances with $a>0$, $0<s\le1$:
\[
\widehat C_A(p)=\frac{1}{|p|^{2s}+a}\quad\text{(Model A; DGR)}, \qquad
\widehat C_B(p)=\frac{1}{(p^2+a)^s}\quad\text{(Model B)}.
\tag{1.1}
\]
For $d=3$, DGR's lattice action (1.2) in arXiv:2303.18112v5 has free covariance $(|p|^{2s}+m_{\rm ren}^2)^{-1}$, hence Model A with $a=m_{\rm ren}^2$. Model B is the covariance of $(\alpha-\Delta)^{-s}$ with $\alpha=a$; in particular $(1-\Delta)^{\sigma/2}$ has covariance $(p^2+1)^{-\sigma/2}$, i.e. Model B with $a=1$, $s=\sigma/2$.

### 1.2 KL representation and zero-spatial mode

Let $G_{d,m}$ denote the local massive free Euclidean covariance
\[
G_{d,m}(x):=\int_{\mathbb R^d}\frac{e^{ip\cdot x}}{p^2+m^2}\frac{d^dp}{(2\pi)^d},\qquad x\ne0,
\tag{1.2}
\]
which is positive for all $x\ne0$ by the Schwinger representation below.

**Theorem 1.1 (KL spectral data).** Let $\mu$ be a Euclidean-invariant, reflection-positive probability measure on $\mathcal S'(\mathbb R^d)$ satisfying the standard Osterwalder–Schrader regularity/temperedness assumptions, and let $\varphi$ be a Hermitian scalar Wightman field obtained by OS reconstruction. Then there exists a positive Borel measure $\rho$ on $[0,\infty)$ such that, in the sense of tempered distributions,
\[
S_2(x)=\langle\Omega|\varphi(x)\varphi(0)|\Omega\rangle_E
   =\int_0^\infty G_{d,\sqrt\lambda}(x)\,\rho(d\lambda).
\tag{1.3}
\]
Equivalently, in momentum space (where the integral is defined),
\[
\widehat S_2(p)=\int_0^\infty \frac{\rho(d\lambda)}{p^2+\lambda}.
\tag{1.4}
\]
Let $m_*:=\inf\{\sqrt\lambda:\lambda\in\operatorname{supp}\rho\}$, with $m_*=\infty$ if $\rho=0$. Then:
1. For any real spatial Schwartz test function $h$ with nonzero energy spectral measure, the zero-spatial-momentum correlator
   \[
   F_h(t):=\int_{\mathbb R^{d-1}}\int_{\mathbb R^{d-1}}\!\! S_2(t,\mathbf x-\mathbf y)h(\mathbf x)h(\mathbf y)\,d\mathbf x\,d\mathbf y
   =\int_{[0,\infty)}e^{-Et}\,\nu_h(dE)
   \tag{1.5}
   \]
   is the Laplace transform of a positive measure supported in $[m_*,\infty)$, with
   $\inf\operatorname{supp}\nu_h\ge m_*$. Whenever $\nu_h\ne0$, under the usual tempered growth of the energy spectral measure,
   \[
   \lim_{t\to\infty}-\frac1t\log F_h(t)=\inf\operatorname{supp}\nu_h.
   \tag{1.6}
   \]
   Taking $\inf_h$ recovers $m_*$. Thus $m_*>0$ is equivalent to exponential decay in Euclidean time of all zero-spatial-mode correlators.
2. If $\rho$ has an atom $Z\delta_{a_0}$, $Z>0$, at the bottom of its support ($\sqrt{a_0}=m_*$), then, as positive tempered distributions (and pointwise whenever the KL integral converges),
   \[
   S_2\ge Z\,G_{d,m_*}>0,
   \tag{1.7}
   \]
   because every $G_{d,\sqrt\lambda}$ is a positive kernel. Thus the isolated one-particle contribution is a positive Yukawa term that cannot be cancelled by the continuum. A non-atomic KL threshold can still have $m_*>0$ (Model B below).
3. Assume the right side of (1.4) is finite for all $|p|>0$ (or use a truncated limit). Then by monotone convergence
   \[
   \lim_{R\to\infty} R^2\,\widehat S_2(p)\big|_{|p|=R}
   =\rho([0,\infty))\in[0,\infty].
   \tag{1.8}
   \]
   Consequently, if $\widehat S_2(p)\sim C|p|^{-2s}$ as $|p|\to\infty$ with $C>0$ and $0<s<1$, then $\rho([0,\infty))=\infty$. In particular the KL measure of such a fractional theory cannot be a finite (or absolutely summable) sum of one-particle atoms.

**Proof.** The KL representation (1.3)–(1.4) for a scalar Wightman field is the standard Källén–Lehmann theorem; Euclidean invariance and OS reconstruction identify the Euclidean two-point function with the analytic continuation of the Wightman two-point distribution. For (1.5), writing $\widehat h(\mathbf k)$ for spatial Fourier transform gives
\[
\nu_h(dE)=\int_{\mathbb R^{d-1}}\frac{d^{d-1}k}{(2\pi)^{d-1}}\,|\widehat h(\mathbf k)|^2
 \int_{[m_*^2,\infty)}\frac{\rho(d\lambda)}{2\sqrt{|\mathbf k|^2+\lambda}}\,
 \delta\!\left(E-\sqrt{|\mathbf k|^2+\lambda}\right).
\]
For any finite Borel measure $\nu\ne0$ supported in $[E_0,\infty)$ with $E_0=\inf\operatorname{supp}\nu$ and suitable polynomial energy growth, the Laplace transform $F(t)=\int e^{-Et}\nu(dE)$ satisfies (1.6): for every $\varepsilon>0$, choosing $0<\delta<\varepsilon$ with $\nu([E_0,E_0+\delta])>0$ gives $F(t)\ge e^{-(E_0+\delta)t}\nu([E_0,E_0+\delta])$ and hence $\limsup(-\log F/t)\le E_0+\varepsilon$; splitting the integral at $E_0+\delta$ and using exponential suppression of the tail gives $\liminf(-\log F/t)\ge E_0$. This proves (1.6). Since $\inf\operatorname{supp}\nu_h=\sqrt{m_*^2+|\mathbf k|^2}$ minimized at $\mathbf k=0$, $\inf_h$ is $m_*$. For (1.7), every free Yukawa kernel $G_{d,m}(x)$ is positive for $x\ne0$ by the Schwinger formula
\[
G_{d,m}(x)=\frac{1}{\Gamma(1)(4\pi)^{d/2}}
 \int_0^\infty t^{-d/2}\exp\!\left(-m^2 t-\frac{|x|^2}{4t}\right)dt>0.
\]
Finally, (1.8) follows from (1.4): $R^2/(R^2+\lambda)\uparrow1$ as $R\to\infty$ and monotone convergence gives the extended limit $\rho([0,\infty))$. If $\widehat S_2(R)\sim C R^{-2s}$, then $R^2\widehat S_2(R)\sim C R^{2-2s}\to\infty$ for $s<1$, proving the last assertion. $\square$

**Remarks.** (i) Statement (1.8) is a sharp UV/total-mass sum rule: the fractional UV exponent $s<1$ forces infinite total spectral weight even though the covariance at fixed nonzero momentum may be finite. (ii) The atom statement (1.7) uses positivity of every free Yukawa kernel; no cancellation of an isolated positive-norm pole by the continuum is possible. (iii) Without full Euclidean invariance only the time-direction version of (1.5)–(1.6) is available; this is the version relevant to the presently known DGR axioms.

**Corollary 1.1 (one-direction version without rotation).** Suppose only translation invariance in time and space and reflection positivity in the time coordinate are known (the DGR setting). For a real spatial Schwartz test $h$, put $F_h(t)=\mathbb E[\varphi(t,h)\varphi(0,h)]$ for $t>0$. Reflection positivity gives
\[
\sum_{i,j=1}^n c_i\bar c_j\,F_h(t_i+t_j)\ge0
\]
for all $n$, $t_i>0$, and all coefficients $c_i$; together with time-translation invariance this says that $t\mapsto F_h(t)$ is completely monotone on $(0,\infty)$ (in the distributional sense). By Bernstein's theorem there is a positive Borel measure $\nu_h$ on $[0,\infty)$ with
\[
F_h(t)=\int_{[0,\infty)}e^{-Et}\,\nu_h(dE),\qquad t>0.
\]
Hence the energy spectrum detected by this smeared observable is nonnegative and its bottom equals $\inf\operatorname{supp}\nu_h$; if this infimum is positive for some $h$, the smeared correlator $F_h$ decays exponentially. This one-direction representation does not give a Lorentz-covariant mass-squared measure or rotation invariance; it is all that the presently established DGR hypotheses yield.

**Corollary 1.2 (finite-dimensional Hankel test).** For any $n\ge1$ and any $t_1,\dots,t_n>0$, the matrix
\[
H_{ij}:=F_h(t_i+t_j)=\int_{[m_*,\infty)}e^{-E(t_i+t_j)}\,\nu_h(dE)
\]
is positive semidefinite. If one takes geometric times $t_i=i\tau$ ($\tau>0$), then $H_{ij}=m_{i+j}$ with $m_k=\int_{[0,1]}x^k\,d\nu_\tau(x)$ for the pushforward measure $x=e^{-\tau E}$; by the Hausdorff moment theorem, positivity of all such Hankel (and shifted) moment matrices is equivalent to the existence of a positive representing measure on $[0,1]$. At finite order $n$ this gives a concrete necessary test; it is the finite-dimensional counterpart of the continuum spectral condition and does not by itself control the interacting continuum limit. The finite $3\times3$ examples checked in Section 5 are instances of this statement.

---

## 2. Exact spectral comparison of the two fractional kernels

### 2.1 Model A (DGR inverse-sum covariance)

**Theorem 2.1.** Fix $d\ge1$, $a>0$, and $0<s<1$. Let
\[
\widehat C_A(p)=\frac1{|p|^{2s}+a}.
\tag{2.1}
\]
Then:
1. The unique KL measure is purely continuous with strictly positive density
   \[
   \rho_{s,a}(\lambda)=\frac{\sin(\pi s)}{\pi}\,
   \frac{\lambda^s}{a^2+2a\lambda^s\cos(\pi s)+\lambda^{2s}}\,d\lambda,
   \qquad \lambda>0.
   \tag{2.2}
   \]
   It has support $(0,\infty)$, no atom, and $\rho_{s,a}([0,\infty))=\infty$. Near the endpoints,
   \[
   \rho_{s,a}(\lambda)\sim \frac{\sin(\pi s)}{\pi a^2}\lambda^s
   \quad(\lambda\downarrow0),\qquad
   \rho_{s,a}(\lambda)\sim \frac{\sin(\pi s)}{\pi}\lambda^{-s}
   \quad(\lambda\to\infty).
   \tag{2.3}
   \]
2. Its mass gap is $m_*=0$ for every $0<s<1$ even though $a>0$; at $s=1$, $\rho$ collapses to $\delta_a$ and $m_*=\sqrt a$.
3. For $x\ne0$,
   \[
   C_A(x)=\int_0^\infty G_{d,\sqrt\lambda}(x)\,\rho_{s,a}(d\lambda)
   \quad\Longrightarrow\quad
   C_A(x)\sim K_{d,s}\,a^{-2}|x|^{-d-2s}\quad(|x|\to\infty),
   \tag{2.4}
   \]
   with
   \[
   K_{d,s}=\frac{4^s s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}>0.
   \tag{2.5}
   \]
   In particular, for the DGR dimension $d=3$,
   \[
   C_A(x)\sim \frac{4^s s\,\Gamma(3/2+s)}{\pi^{3/2}\Gamma(1-s)}\,a^{-2}|x|^{-3-2s}.
   \tag{2.6}
   \]
4. The zero-spatial-mode time covariance behaves as
   \[
   F_A(t):=\int_{\mathbb R^{d-1}}C_A(t,\mathbf x)\,d\mathbf x
   =\frac{1}{2\pi}\int_{\mathbb R}\frac{e^{ip_0t}}{|p_0|^{2s}+a}\,dp_0
   \sim \frac{\sin(\pi s)}{\pi}\,\Gamma(2s+1)\,a^{-2}|t|^{-1-2s}.
   \tag{2.7}
   \]
5. The susceptibility is finite,
   \[
   \chi_A:=\int_{\mathbb R^d}C_A(x)\,dx=\widehat C_A(0)=\frac1a,
   \tag{2.8}
   \]
   while the second spatial moment diverges:
   \[
   \int_{|x|\le R}|x|^2 C_A(x)\,dx\asymp \int^R r^{1-2s}\,dr\longrightarrow\infty
   \qquad(0<s<1).
   \tag{2.9}
   \]

**Proof.** For $z\in\mathbb C\setminus(-\infty,0]$, set $h(z)=(z^s+a)^{-1}$. On the upper side of the negative real axis, $h(-\lambda+i0)=1/(a+\lambda^s e^{i\pi s})$. Stieltjes inversion gives
\[
-\frac1\pi\Im h(-\lambda+i0)
=\frac{\sin(\pi s)}{\pi}\frac{\lambda^s}{a^2+2a\lambda^s\cos(\pi s)+\lambda^{2s}}
=\rho_{s,a}(\lambda).
\]
The denominator is $|a+\lambda^s e^{i\pi s}|^2>0$ for $\lambda>0$, because $\sin(\pi s)>0$; hence $\rho>0$ on $(0,\infty)$. The endpoint asymptotics (2.3) are immediate. The representation $h(z)=\int_0^\infty\rho_{s,a}(\lambda)/(z+\lambda)\,d\lambda$ follows from the Stieltjes inversion theorem (and can be checked directly by the standard identity $(x^{s}+a)^{-1}$ with $x$ on the cut; see also prior m1). Since $\rho_{s,a}$ is supported arbitrarily close to $0$ and has no atom at $0$, $m_*=0$; near infinity $\rho\sim\lambda^{-s}$ gives infinite total mass.

For (2.4), the standard Riesz Fourier transform
\[
\mathcal F^{-1}\big[|p|^{2s}\big](x)
 =\frac{4^s\Gamma(d/2+s)}{\pi^{d/2}\Gamma(-s)}|x|^{-d-2s}
 =-\frac{4^s s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}|x|^{-d-2s}
\tag{2.10}
\]
follows by analytic continuation in the exponent from the locally integrable Riesz kernel. Expanding (2.1) at small $p$,
\[
\frac1{|p|^{2s}+a}=\frac1a-\frac{1}{a^2}|p|^{2s}
 +\frac{1}{a^3}|p|^{4s}-\cdots,
\]
and inverting term by term as distributions gives a contact term at $x=0$ plus the leading nonlocal term $+K_{d,s}a^{-2}|x|^{-d-2s}$; subsequent terms are $O(|x|^{-d-4s})$ and for $s>0$ are lower order at infinity (in $d=3$ and $s\in(3/4,1)$, $4s>3$). This proves (2.4) away from $x=0$. An independent proof in $d=3$ uses $G_{3,m}(r)=e^{-mr}/(4\pi r)$ and (2.3) by scaling: with $\lambda=y^2/r^2$,
\[
C_A(r)=\frac1{4\pi r}\int_0^\infty \rho_{s,a}(\lambda)e^{-\sqrt\lambda r}\,d\lambda
 \sim \frac1{4\pi r}\frac{\sin\pi s}{\pi a^2}r^{-2s-2}\int_0^\infty 2y^{2s+1}e^{-y}dy
 =\frac{\sin\pi s}{\pi a^2}\frac{\Gamma(2s+2)}{2\pi}\,r^{-3-2s},
\]
which equals the $d=3$ coefficient in (2.5) (checked numerically in `verify.py` to $<10^{-51}$).

For (2.7), setting spatial momentum $\mathbf k=0$ in (1.4) (or integrating the KL representation against $\mathbf x$) gives
\[
F_A(t)=\int_0^\infty\frac{\rho_{s,a}(\lambda)}{2\sqrt\lambda}e^{-\sqrt\lambda|t|}\,d\lambda.
\]
Writing $q=\sqrt\lambda$ and using $\rho_{s,a}(q^2)\sim c_0q^{2s}$ as $q\downarrow0$ ($c_0=\sin\pi s/(\pi a^2)$) gives
\[
F_A(t)\sim \frac{c_0}{2}\int_0^\infty q^{2s-1}e^{-q|t|}\,2q\,dq
 =c_0\Gamma(2s+1)|t|^{-1-2s},
\]
which is (2.7). (A direct change of variables and dominated convergence justifies the asymptotic; the tail $q\ge\varepsilon$ is exponentially small.) Equation (2.8) is $\widehat C_A(0)=a^{-1}$; (2.9) follows immediately from (2.4), because the radial integrand for the second moment behaves as
$r^{d-1}\cdot r^2\cdot r^{-d-2s}=r^{1-2s}$, whose integral on $[1,R]$ diverges for every $s<1$ (for $s=1$ the asymptotic is absent and the local massive kernel has all moments finite). $\square$

### 2.2 Model B (fractional inverse-power covariance)

**Theorem 2.2.** Fix $d\ge1$, $a>0$, and $0<s<1$. Let
\[
\widehat C_B(p)=\frac{1}{(p^2+a)^s}.
\tag{2.11}
\]
Then:
1. The KL measure is purely continuous with density
   \[
   \rho_{s,a}^{B}(\mu)=\frac{\sin(\pi s)}{\pi}(\mu-a)^{-s}\mathbf 1_{\{\mu>a\}}\,d\mu,
   \qquad \mu\in[a,\infty).
   \tag{2.12}
   \]
   It has no atom at $a$ for $s<1$, total mass $\infty$, and at $s=1$ tends to $\delta_a$.
2. In the reflection-positive range $0<s\le1$ its mass gap is $m_*=\sqrt a>0$ (and at $s=1$ the KL measure is the atom $\delta_a$).
3. For $x\ne0$,
   \[
   C_B(x)=\frac{2}{\Gamma(s)(4\pi)^{d/2}}
   \left(\frac{|x|}{2\sqrt a}\right)^{s-d/2}
   K_{d/2-s}(\sqrt a\,|x|)>0,
   \tag{2.13}
   \]
   and as $|x|\to\infty$,
   \[
   C_B(x)\sim
   \frac{2}{\Gamma(s)(4\pi)^{d/2}}\frac{\sqrt\pi}{\sqrt{2\sqrt a}}
   (2\sqrt a)^{d/2-s}|x|^{s-(d+1)/2}e^{-\sqrt a|x|}.
   \tag{2.14}
   \]
   In particular, in $d=1$ the zero-spatial time correlator satisfies
   \[
   F_B(t)=\int_{\mathbb R}\frac{e^{ip_0t}}{(p_0^2+a)^s}\frac{dp_0}{2\pi}
   \sim \frac{(2\sqrt a)^{-s}}{\Gamma(s)}\,|t|^{s-1}e^{-\sqrt a|t|}
   \qquad (s<1).
   \tag{2.15}
   \]
4. The susceptibility is $\chi_B=a^{-s}$ and all spatial moments are finite.

**Proof.** The identity
\[
(p^2+a)^{-s}=\frac{\sin\pi s}{\pi}\int_a^\infty\frac{(\mu-a)^{-s}}{p^2+\mu}\,d\mu
\tag{2.16}
\]
is the elementary Stieltjes transform $x^{-s}=\frac{\sin\pi s}{\pi}\int_0^\infty t^{-s}(x+t)^{-1}dt$ with $x=p^2+a$, $\mu=a+t$. The density is positive; its integral near $\mu=a$ is $\int_0^\varepsilon t^{-s}dt<\infty$ for $s<1$, but its integral at infinity diverges like $\int^\infty t^{-s}dt$, so total mass is infinite and there is no atom at $a$. As $s\uparrow1$, the density tends to $\delta_a$ distributionally, and at $s=1$ one gets the local massive field.

For (2.13), use the Schwinger representation
\[
(p^2+a)^{-s}=\frac{1}{\Gamma(s)}\int_0^\infty t^{s-1}e^{-t(p^2+a)}\,dt
\]
and the Gaussian Fourier transform
$\mathcal F^{-1}[e^{-t p^2}](x)=(4\pi t)^{-d/2}e^{-|x|^2/(4t)}$:
\[
C_B(x)=\frac{1}{\Gamma(s)(4\pi)^{d/2}}\int_0^\infty
t^{s-1-d/2}\exp\!\left(-a t-\frac{|x|^2}{4t}\right)dt.
\]
The standard integral $\int_0^\infty t^{\nu-1}e^{-\beta t-\gamma/t}dt=2(\gamma/\beta)^{\nu/2}K_\nu(2\sqrt{\beta\gamma})$ with $\nu=s-d/2$, $\beta=a$, $\gamma=|x|^2/4$ gives (2.13) using $K_{-\nu}=K_\nu$. The asymptotic (2.14) is the Bessel expansion $K_\nu(z)\sim\sqrt{\pi/(2z)}e^{-z}$. Setting $d=1$ gives (2.15) with the stated constant (equivalently $m=\sqrt a$). Since (2.14) decays exponentially, every spatial moment converges, and $\chi_B=\widehat C_B(0)=a^{-s}$. $\square$

### 2.3 Comparison and consequences

The following table summarizes the exact distinction; the last column shows that $s=1$ is a discontinuous endpoint for several properties.

| Property | Model A $(|p|^{2s}+a)^{-1}$ | Model B $(p^2+a)^{-s}$ | $s=1$ both |
|---|---|---|---|
| KL support | $(0,\infty)$, dense positive | $[a,\infty)$, positive on $(a,\infty)$ | $\{a\}$ atom |
| Mass gap | $0$ for all $s<1$ | $\sqrt a>0$ | $\sqrt a$ |
| Bottom atom | none for $s<1$ | none for $s<1$ | atom $Z=1$ |
| Total KL mass | $\infty$ | $\infty$ | $1$ |
| Position tail | $K_{d,s}a^{-2}|x|^{-d-2s}$ | const $e^{-\sqrt a|x|}|x|^{s-(d+1)/2}$ | $e^{-\sqrt a|x|}|x|^{-(d-1)/2}$ |
| Susceptibility | $1/a$ finite | $a^{-s}$ finite | $1/a$ finite |
| Second spatial moment | $\infty$ | finite | finite |
| zero-mode time tail | const $t^{-1-2s}$ | const $t^{s-1}e^{-\sqrt a t}$ | $e^{-\sqrt a t}$ |

**Corollary 2.3.** For every $0<s<1$, Model A and Model B have the same short-distance UV scaling $|p|^{-2s}$ and the same reflection-positivity domain $0<s\le1$, and both have finite susceptibility, but Model A has zero mass gap and infinite second moment while Model B has positive mass gap and finite all moments. Therefore:
- UV exponent alone does not determine the presence of a mass gap;
- finite susceptibility does not imply a mass gap in reflection-positive Euclidean models;
- a positive KL continuum threshold can be at $m_*>0$ while no isolated one-particle pole exists (Model B); and
- the free part of the DGR fractional $\Phi^4_3$ construction already has mass gap $0$ for every $s<1$.

---

## 3. A quartic-tail counterexample to mass-gap inference

DGR's Theorem 1.1 gives, for every accumulation point $\nu$ in $d=3$, $s\in(3/4,1]$:
translation invariance, reflection positivity, non-Gaussianity, and the quartic exponential bound
\[
\int_{\mathcal S'(\mathbb R^3)}
 e^{\theta\|(1+|x|)^{-b}(1-\Delta)^{-a}\varphi\|_{L^2(\mathbb R^3)}^4}
 \,\nu(d\varphi)<\infty
\tag{3.1}
\]
for sufficiently large $a,b>0$ and sufficiently small $\theta>0$.
The next theorem shows that (3.1), together with translation, full Euclidean symmetry, symmetry $\varphi\mapsto-\varphi$, and non-Gaussianity, still does not force a mass gap or clustering.

**Theorem 3.1 (constant-field quartic-tail counterexample).** Let $\kappa=20$ and let $p_\kappa(\xi)=Z_\kappa^{-1}e^{-\kappa\xi^4}$ be a symmetric probability density on $\mathbb R$. Let $\nu_\kappa$ be the pushforward of $p_\kappa(\xi)d\xi$ under the map
\[
\xi\longmapsto \varphi_\xi,\qquad \varphi_\xi(x)\equiv\xi\quad(x\in\mathbb R^3).
\tag{3.2}
\]
Then $\nu_\kappa$ is a Borel probability measure on $\mathcal S'(\mathbb R^3)$ with all of the following properties:
1. it is invariant under all translations and all rotations of $\mathbb R^3$;
2. it is invariant under reflection in every hyperplane and is reflection positive in the OS sense;
3. it is symmetric ($\varphi\mapsto-\varphi$), centered, non-Gaussian, and all odd moments vanish;
4. with $b=2$ (hence also for every $b\ge2$) and any $a>0$,
   \[
   \|(1+|x|)^{-2}(1-\Delta)^{-a}\varphi_\xi\|_{L^2(\mathbb R^3)}^2
   =\frac{4\pi}{3}\,|\xi|^2,
   \tag{3.3}
   \]
   so
   \[
   \int_{\mathcal S'(\mathbb R^3)}
   e^{\theta\|(1+|x|)^{-2}(1-\Delta)^{-a}\varphi\|_{L^2}^4}\nu_\kappa(d\varphi)
   <\infty
   \qquad\text{for every }0<\theta<\frac{\kappa}{(4\pi/3)^2}=\frac{45}{4\pi^2},
   \tag{3.4}
   \]
   in particular for $\theta=1$ (since $16\pi^2/9\approx17.546<20$);
5. it has no clustering and no mass gap: for any real Schwartz $f,g\in\mathcal S(\mathbb R^3)$ with nonzero integrals,
   \[
   \mathbb E_{\nu_\kappa}[\varphi(f)\varphi(g)]
   =\mathbb E[\xi^2]\left(\int f\right)\left(\int g\right),
   \tag{3.5}
   \]
   which is independent of the separation between $f$ and a translate of $g$, and the OS time-translation operator is the identity on the subspace generated by $\xi$.

**Proof.**
Constant functions belong to $\mathcal S'(\mathbb R^3)$, and $\xi\mapsto\varphi_\xi$ is continuous for the weak topology because $\varphi_\xi(f)=\xi\int f$. Thus $\nu_\kappa$ is a Borel probability measure on $\mathcal S'$. Translation and rotation send $\varphi_\xi$ to itself, so invariance (1) is trivial. Reflection in a hyperplane also fixes every constant function.

For OS reflection positivity, let $\Theta$ be time reflection and let $F$ be a cylinder function supported in the half-space $\{x_0\ge0\}$ (so $F$ depends on finitely many $\varphi(f_i)$ with $\operatorname{supp}f_i\subset\{x_0\ge0\}$). Define $(\theta F)(\varphi)=\overline{F(\Theta\varphi)}$. On $\varphi\equiv\xi$, $\Theta\varphi_\xi=\varphi_\xi$, and therefore
\[
\int_{\mathcal S'}(\theta F)(\varphi)F(\varphi)\,\nu_\kappa(d\varphi)
=\int_{\mathbb R}\overline{F(\varphi_\xi)}F(\varphi_\xi)\,p_\kappa(\xi)d\xi
=\int_{\mathbb R}|F(\varphi_\xi)|^2p_\kappa(\xi)d\xi\ge0.
\tag{3.6}
\]
This proves reflection positivity (and the same argument for any hyperplane).

Symmetry and zero mean follow from evenness of $p_\kappa$. For non-Gaussianity, take any real $f$ with $c=\int f\ne0$; then the fourth cumulant of the real random variable $\varphi_\xi(f)=\xi c$ is
\[
\kappa_4(\varphi(f))
=c^4\left(\mathbb E[\xi^4]-3(\mathbb E[\xi^2])^2\right)
=c^4\kappa^{-1}\left[\frac14-3\left(\frac{\Gamma(3/4)}{\Gamma(1/4)}\right)^2\right]
\ne0.
\tag{3.7}
\]
Numerically the bracket is $-0.0927099\ldots$, hence a centered Gaussian measure cannot have this fourth cumulant. This proves (3).

For (3.3), $(1-\Delta)^{-a}$ is the Fourier multiplier $(1+|p|^2)^{-a}$; on the constant distribution $\widehat\varphi_\xi=\xi(2\pi)^3\delta_0$, the multiplier equals $1$ at $p=0$, so $(1-\Delta)^{-a}\varphi_\xi=\varphi_\xi$. Then
\[
\|(1+|x|)^{-2}\varphi_\xi\|_{L^2}^2
=|\xi|^2\int_{\mathbb R^3}(1+|x|)^{-4}dx
=|\xi|^2\cdot4\pi\int_0^\infty\frac{r^2}{(1+r)^4}\,dr
=|\xi|^2\frac{4\pi}{3}.
\]
Thus the fourth power of the norm is $(4\pi/3)^2|\xi|^4=16\pi^2|\xi|^4/9$. For $0<\theta<20\cdot9/(16\pi^2)=45/(4\pi^2)\approx1.139$, the integrand at $\xi$ is proportional to
$\exp\big((\theta(4\pi/3)^2-\kappa)\xi^4\big)$, whose exponent has negative coefficient, so it is integrable against $d\xi$. This proves (3.4); note that $a$ is arbitrary because the constant field is an eigenfunction of $(1-\Delta)^{-a}$ with eigenvalue $1$.

Finally, (3.5) follows immediately from $\varphi_\xi(f)=\xi\int f$ and symmetry:
$\mathbb E[\varphi_\xi(f)\varphi_\xi(g)]=\mathbb E[\xi^2](\int f)(\int g)$.
Translating $g$ in space leaves $\int g$ unchanged, so the covariance does not tend to zero; clustering fails. The time-translation action fixes $\xi$, so its infinitesimal generator is zero on the cyclic subspace generated by constants, giving spectral gap $0$ (and no unique vacuum). This proves (5). $\square$

**Remark 3.2.** The counterexample does not contradict DGR, who did not claim clustering or a mass gap. It shows that any proof of those properties must use more than the statements of their Theorem 1.1: in particular it must control absence of a zero-momentum mode / uniqueness of the vacuum (or some equivalent locality/ergodicity input). It also shows that quartic exponential tails do not imply finite susceptibility (here $\chi=\infty$).

**Remark 3.3.** Even without quartic tails, Model A (a Gaussian, hence not covered by the non-Gaussian DGR conclusion) has finite susceptibility and zero mass gap by Theorem 2.1. Thus neither non-Gaussianity plus tails (Theorem 3.1) nor finite susceptibility (Model A) alone suffices; the two known counterexamples attack different parts of the implication.

---

## 4. Interacting fractional measures: what is and is not known

### 4.1 DGR and the 2026 fractional $\Phi^4_2$ mass-gap paper

The DGR construction (Duch–Gubinelli–Rinaldi, JEMS 2026, arXiv:2303.18112v5) uses the lattice action
\[
S_{\varepsilon,M}(\varphi)=\sum_x\left[
 \frac12\varphi(x)(-\Delta_\varepsilon)^s\varphi(x)
 +\frac{m^2}{2}\varphi(x)^2
 +\frac{\lambda}{4}\varphi(x)^4
 -\frac{r_{\varepsilon,M}}{2}\varphi(x)^2\right]
\tag{4.1}
\]
in $d=3$, with Gaussian covariance $((-\Delta_\varepsilon)^s+m^2)^{-1}$ (and after mass renormalization $(( -\Delta_\varepsilon)^s+m_{\rm eff}^2)^{-1}$ whenever $m_{\rm eff}^2>0$). In the continuum this is Model A with $a=m_{\rm eff}^2>0$. By Theorem 2.1, the free covariance has mass gap $0$ for every $0<s<1$, even when $a>0$. The DGR theorem proves tightness, translation invariance, reflection positivity, non-Gaussianity, and quartic tails, but not clustering or a mass gap. The two-point function of an interacting accumulation point is not explicitly known.

A recent paper of Duch–Gubinelli (arXiv:2611.17119, 12 November 2026), *Mass gap for the fractional $\Phi^4_2$ model*, proves exponential decay of spatial correlations at small coupling for the model with fractional operator
\[
\mathcal A_\varepsilon=(1-\Delta_\varepsilon)^{\sigma/2},\qquad \sigma\in(4/3,2].
\tag{4.2}
\]
Its free covariance is $(1+p^2)^{-\sigma/2}$, i.e. Model B with $a=1$, $s=\sigma/2$ (note $\sigma/2\in(2/3,1]$), which has a positive mass gap by Theorem 2.2. The same paper explicitly points out that the alternative natural choice $1+(-\Delta_\varepsilon)^{\sigma/2}$ (the $d=2$ analogue of DGR's Model A) gives a Gaussian covariance decaying only polynomially. Thus the 2026 mass-gap theorem does not transfer automatically to DGR's covariance; it uses the other mass ordering. This is a key literature distinction for fractional $\Phi^4$.

### 4.2 Triviality and dimensions

Let us state the exact consequences of the reflection-positivity threshold and the upper-critical-dimension counting, separating what is theorem from what is open.

1. **Gaussian reflection positivity.** For the massive kernels of Models A and B (and for massless kernels in $d\ge2$) in the isotropic Euclidean setting, reflection positivity holds iff $0<s\le1$ (prior m1/m8; Albeverio–Gottschalk; Gubinelli–Hofmanová); in $d=1,m=0$ the tempered threshold is $s\le1/2$ (m8). For $s>1$, the free two-point function is not OS-positive.
2. **Superrenormalizable/wick-ordering regime in $d=3$.** Power counting of $\lambda\varphi^4$ with kinetic $|p|^{2s}$ gives quartic coupling dimension $4s-d$, so the interaction is superrenormalizable/subcritical when $s>d/4$. In $d=3$ this is $s>3/4$; combined with $s\le1$ this is precisely DGR's window $(3/4,1]$. Their theorem proves that any accumulation point is non-Gaussian for $\lambda>0$. Hence in this window the standard construction is **not trivial/Gaussian**.
3. **No non-empty fractional window in $d\ge4$.** For $d\ge4$, the two necessary conditions $s>d/4$ and $s\le1$ are incompatible: $d/4\ge1$, and strict inequality leaves no $s\le1$ (the only boundary is $d=4,s=1$). Thus the standard Gaussian/quartic fractional construction cannot produce a reflection-positive subcritical model in $d\ge4$ (prior repository observation; here rederived from the two sharp inequalities).
4. **Boundary $d=4,s=1$.** This is the ordinary local $\phi^4_4$ lattice model. Aizenman–Duminil-Copin (Ann. of Math. 194 (2021) 163–235, arXiv:1912.07973) proved that its scaling limit (and that of 4D critical Ising-type models) is Gaussian, so this boundary is trivial. Dimensions $d\ge5$ with $s=1$ are also trivial by the classical Fröhlich/Aizenman results.
5. **What is open / not claimed.** For fractional $s<1$ in $d\ge4$ one has $s<d/4$ (quartic irrelevant / supercritical); DGR's Wick-ordered construction does not apply and we make no theorem about Gaussianity or non-Gaussianity there. For the DGR interacting accumulation points in $d=3$ ($s\in(3/4,1]$), uniqueness, clustering, mass gap and (in the absence of full rotation invariance) full OS reconstruction remain open. The constant-field counterexample and Model A show that neither the free gap nor the listed DGR tail bounds settle the mass gap; a genuine interacting argument is needed.

---

## 5. Deterministic verification

All numerical checks are in `verify.py` and the saved output in `verify_output.txt` (mpmath, 50 decimal digits; no randomness). They verify:

1. the Stieltjes/KL identities for Model A and Model B at several $(s,z)$ (errors $\lesssim 10^{-11}$, limited only by quadrature near integrable singularities);
2. the exact Bessel formula (2.13) against radial Fourier inversion in $d=3$ (difference $<10^{-50}$);
3. the equality of the Riesz coefficient $K_{d,s}$ (2.5) with the independent $d=3$ Yukawa scaling coefficient and the $d=1$ zero-mode coefficient (differences $<10^{-50}$);
4. susceptibility and the divergence exponent $1-2s$ of the second moment;
5. explicit $3\times3$ Hankel matrices of the zero-spatial time correlator for both models at $s=0.8$, all eigenvalues positive (minimum eigenvalues $3.49\times10^{-4}$ for A and $6.21\times10^{-5}$ for B);
6. the constant-field counterexample: $16\pi^2/9=17.54596\ldots<20$, the finite exponential moment at $\theta=1$, and the nonzero fourth cumulant $-4.6355\times10^{-3}\ne0$;
7. the Model B large-$r$ ratio to the Bessel asymptotic, approaching $1$, and the exponential rate $-\log(C_B(r)/r^{s-2})/r\to\sqrt a$.

---

## 6. Prior art and precise novelty

### 6.1 Prior results used, not claimed

- **KL representation and Wightman reconstruction:** Osterwalder–Schrader (1973, 1975); Källén (1952), Lehmann (1954); standard Stieltjes inversion (Widder).
- **Model A KL density, reflection-positivity threshold $0<s\le1$, qualitative no-mass-gap, and exact large-distance tail for $(|p|^{2s}+\mu^{2s})^{-1}$:** prior swarm report `results/fractional_qft_string_findings/swarm_smy45encj_m1/report.tex` already proves (i) the density (2.2), its positivity and support $(0,\infty)$; (ii) no mass gap for $s<1$; and (iii) its equation `eq. (long)` (lines 140–143) states
  \[
  C_{s,\mu}(x)\sim\frac{2^{2s}\Gamma((d+2s)/2)}{\pi^{d/2}|\Gamma(-s)|\mu^{4s}}|x|^{-d-2s}\qquad(|x|\to\infty,\ 0<s<1).
  \]
  With $a=\mu^{2s}$ this is exactly the coefficient $K_{d,s}a^{-2}|x|^{-d-2s}$ of (2.4)–(2.5), since $2^{2s}=4^s$ and $|\Gamma(-s)|=\Gamma(1-s)/s$. **The Model A large-distance coefficient and asymptotics are therefore prior art and are not claimed as new in this report.** Model B density and threshold: prior `swarm_smy45encj_m8` and Albeverio–Gottschalk; Gubinelli–Hofmanová; Calcagni etc.
- **DGR fractional $\Phi^4_3$:** existence/tightness, translation invariance, reflection positivity, non-Gaussianity, quartic exponential tails; arXiv:2303.18112v5, J. Eur. Math. Soc. (2026), DOI 10.4171/JEMS/1816. Their restrictions $s\in(3/4,1]$ and the absence of rotation invariance/uniqueness are explicitly stated there.
- **Fractional $\Phi^4_2$ mass gap:** Duch–Gubinelli, arXiv:2611.17119 (2026) for $(1-\Delta)^{\sigma/2}$, not for Model A.
- **Local $\Phi^4$ triviality:** Aizenman–Duminil-Copin, Ann. of Math. 194 (2021) 163–235 (4D Ising/$\varphi^4_4$); Fröhlich and Aizenman for $d\ge5$.
- **Latest local $\Phi^4_3$ ergodicity/clustering/mass gap:** Duch–Hairer–Yi–Zhao, arXiv:2508.07776 (2025), high temperature; Peroni–Weber, arXiv:2612.37339 (2026), up to the critical temperature. Both are local ($s=1$), not fractional.

### 6.2 What this report adds

1. **Spectral sum rule (1.8) and its consequences:** the exact identification $\lim_{|p|\to\infty}|p|^2\widehat S_2(p)=\rho([0,\infty))$, hence the conclusion that any fractional UV tail $|p|^{-2s}$ with $0<s<1$ forces infinite total KL mass and excludes a finite sum of free particles; and the atom-tail implication (1.7). These are useful constraints for any future interacting fractional $\Phi^4_3$ two-point function, but are not claimed as a new general KL theorem.
2. **Additional exact spectral/asymptotic consequences beyond the archived reports (Theorems 2.1–2.2, Corollary 2.3).** The Model A KL density, its support $(0,\infty)$/no-gap conclusion, and its leading large-distance coefficient $K_{d,s}a^{-2}|x|^{-d-2s}$ are prior results of archived `swarm_smy45encj_m1` (cited in Section 6.1). The genuinely additional parts here are: the zero-spatial-mode time law $F_A(t)\sim\frac{\sin\pi s}{\pi}\Gamma(2s+1)a^{-2}|t|^{-1-2s}$ in (2.7); the divergence of the second spatial moment for every $0<s<1$ in (2.9); the full exact Bessel and large-distance comparison for Model B in (2.13)–(2.15) and the table of Corollary 2.3; and the sharp $s=1$ discontinuity where the total KL mass becomes finite, the second moment becomes finite, and the bottom atom appears.
3. **Constant-field quartic-tail counterexample (Theorem 3.1):** an explicit Borel probability measure on $\mathcal S'(\mathbb R^3)$ satisfying translation, full rotation, reflection positivity, symmetry, non-Gaussianity, and DGR's quartic exponential-moment bound, but with no clustering and no mass gap. This isolates the missing hypothesis in any mass-gap deduction from the DGR list.
4. **Primary-source separation for 2026:** explicit identification that the fractional $\Phi^4_2$ mass-gap theorem uses Model B ($(1-\Delta)^{\sigma/2}$), whereas DGR's fractional $\Phi^4_3$ Gaussian part is Model A ($(-\Delta)^s+m^2$), and comparison of their exact long-distance/mass-gap behaviour (using the archived Model A tail together with the Model B Bessel formula and the zero-mode/second-moment results obtained here).
5. **Triviality bookkeeping:** combination of the reflection-positivity threshold $s\le1$ with the superrenormalizability threshold $s>d/4$ and the 4D local triviality theorem, making precise that the standard fractional Gaussian/quartic construction has no nontrivial reflection-positive window for $d\ge4$; the $d=4,s=1$ boundary is trivial, while the $d=3$ DGR accumulation points are non-Gaussian.

### 6.3 Open problems left

- Prove or disprove uniqueness of the DGR accumulation points, full Euclidean invariance, clustering, and a mass gap for the interacting Model A fractional $\Phi^4_3$ in $s\in(3/4,1]$.
- Determine the KL measure and the large-distance two-point function of an interacting DGR accumulation point (Theorem 2.1 only controls the free Gaussian part; interactions could in principle change the KL threshold and create a gap, as local 1D anharmonic fractional Schrödinger operators show in the zero-dimensional analogy).
- Prove or disprove Gaussianity/triviality for fractional $\Phi^4_d$ with $s<d/4$ in $d\ge4$, which is outside the DGR regime and not covered by the present results.
- Extend the constant-field counterexample to a non-Gaussian, translation-invariant, reflection-positive measure with quartic tails **and** clustering but without exponential clustering, if one seeks to show that clustering alone still does not imply a mass gap in this fractional class.

---

## References (primary sources)

1. K. Osterwalder and R. Schrader, *Axioms for Euclidean Green's functions*, Comm. Math. Phys. **31** (1973), 83–112; II, **42** (1975), 281–305.
2. G. Källén, *On the definition of the renormalization constants in quantum electrodynamics*, Helv. Phys. Acta **25** (1952), 417–434; H. Lehmann, *Über Eigenschaften von Ausbreitungsfunktionen und Renormierungskonstanten quantisierter Felder*, Nuovo Cimento **11** (1954), 342–357.
3. P. Duch, M. Gubinelli, and P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, arXiv:2303.18112v5 (2023–2026); J. Eur. Math. Soc. (2026), DOI 10.4171/JEMS/1816.
4. P. Duch and M. Gubinelli, *Mass gap for the fractional $\Phi^4_2$ model*, arXiv:2611.17119 (2026).
5. M. Gubinelli and M. Hofmanová, *A PDE construction of the Euclidean $\Phi^4_3$ quantum field theory*, Comm. Math. Phys. **384** (2021), 1–75.
6. S. Albeverio and H. Gottschalk, *Quantum fields obtained from convoluted generalized white noise never have positive metric*, Lett. Math. Phys. **106** (2016), 575–581; arXiv:1506.01329.
7. M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising and $\phi_4^4$ models*, Ann. of Math. **194** (2021), 163–235; arXiv:1912.07973.
8. J. Peroni and H. Weber, *Ergodicity of the infinite-volume $\Phi^4_3$ dynamics up to the critical temperature*, arXiv:2612.37339 (2026) (local $s=1$); P. Duch, M. Hairer, J. Yi, and W. Zhao, arXiv:2508.07776 (2025) (local $s=1$, high temperature).
9. Prior swarm reports: `results/fractional_qft_string_findings/swarm_smy45encj_m1/report.tex` (Model A KL density and no-gap); `swarm_smy45encj_m8/report.md` (sharp RP threshold and primary-source audit); `swarm_smy45encj_m2/report.tex` (fractional Lorentzian comparisons).
10. D. Widder, *The Laplace Transform*, Princeton Univ. Press, 1941 (Stieltjes inversion/Bernstein theory).

---

*All exact statements above are for explicitly defined Euclidean Gaussian kernels or for abstract OS measures satisfying the stated hypotheses. No claim is made that fractional calculus replaces local QFT; the continuum interacting DGR accumulation points remain only partially characterized.*
