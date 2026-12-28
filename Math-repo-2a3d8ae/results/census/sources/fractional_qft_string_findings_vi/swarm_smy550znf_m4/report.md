# Radial reflection-positive Gaussian fields: a sharp $d\ge 2$ obstruction, an explicit cusp counterexample, and the sharp $d=1$ construction

**Member `m4`, swarm `smy550znf`, direction `d9` (target QFT10: interacting OS/constructive, reflection-positivity threshold in a tractable sub-sector).**

**Status.** Complete proofs of Theorems 1–2, Propositions 3–4 and Examples 1–2 are given below; all numerical statements are verified deterministically by `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). Imported classical and archived results are separated in §6 and `sources.md`. No literature-priority claim is made.

---

## 0. Summary

Consider a centered $O(d)$-invariant Gaussian random field on $\mathbb R^d$ with covariance
$$C(x)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ip\cdot x}g(p)\,dp,\qquad g(p)=h(|p|^2)\ge 0,$$
where $h:(0,\infty)\to[0,\infty)$ is continuous and $g\in L^1(\mathbb R^d)$ (so the field has a continuous modification and finite pointwise variance $C(0)=(2\pi)^{-d}\int g<\infty$).

1. **Slice–Stieltjes criterion (Theorem 1).** Reflection positivity in the coordinate hyperplane $x_1=0$ is equivalent to: for every (a.e.) transverse momentum $k\in\mathbb R^{d-1}$,
   $$z\longmapsto h(z+|k|^2)\quad\text{is a Stieltjes function on }(0,\infty).$$
   Equivalently, $h(|p|^2)=\int_{[0,\infty)}\frac{\mu(d\lambda)}{|p|^2+\lambda}$ for a positive measure $\mu$.
2. **Sharp $d\ge2$ no-go (Theorem 2, Corollary 2.1).** In $d\ge2$ there is **no** nonzero radial continuous $h$ with $|p|\mapsto h(|p|^2)\in L^1(\mathbb R^d)$ for which the associated Gaussian measure is reflection positive. Indeed, any nonzero Stieltjes $h$ obeys $h(s)\ge c/(s+R)$ for large $s$, hence
   $$\int_{|p|\le\Lambda}h(|p|^2)\,dp\ge c_{d,\mu,R}\begin{cases}\log\Lambda,&d=2,\\ \Lambda^{d-2},&d>2,\end{cases}\longrightarrow\infty .$$
   Moreover (Corollary 2.1), the same conclusion holds for **every** centered $O(d)$-invariant Gaussian measure with finite continuous covariance $C(0)<\infty$ and clustering $C(x)\to0$: such a measure is never reflection positive in every hyperplane for $d\ge2$. Thus every $O(d)$-invariant clustering reflection-positive Gaussian field in $d\ge2$ is necessarily distribution-valued with infinite coincidence variance $C(0)=\infty$.
3. **Sharp $d=1$ classification (Theorem 2(c)).** For $d=1$ and a Stieltjes $h$ represented by $\mu$, finite variance holds iff
   $$\int_{[0,\infty)}\lambda^{-1/2}\,\mu(d\lambda)<\infty,\qquad\text{and then}\qquad C(0)=\frac12\int_{[0,\infty)}\lambda^{-1/2}\,\mu(d\lambda).$$
4. **Explicit natural isotropic cusp covariance fails RP (Example 1).** The $O(3)$-invariant finite-variance covariance
   $$C_m(x)=\int_{S^2}e^{-m|\omega\cdot x|}\,d\sigma(\omega)=\frac{1-e^{-m|x|}}{m|x|},\qquad C_m(0)=1,$$
   has the nonnegative $L^1$ radial spectral density $g_m(p)=4\pi m/(|p|^2(|p|^2+m^2))$, is continuous with power-law decay $C_m(x)\sim1/(m|x|)$, and is **not** reflection positive. An explicit transverse slice gives $H_k''(0^+)=\frac{2\pi}{m}(|k|-\sqrt{|k|^2+m^2})<0$, and for $m=|k|=1$, $\delta=0.02$, $\varepsilon=0.001$,
   $$H_k(2\delta)-2H_k(2\delta+\varepsilon)+H_k(2\delta+2\varepsilon)=-2.354413703010\ldots\times10^{-6}<0.$$
5. **Sharp positive $d=1$ counterexample (Example 2).** For $d=1$, the choice $\mu(d\lambda)=e^{-\lambda}d\lambda$ gives a continuous finite-variance reflection-positive Gaussian field with covariance
   $$C_1(t)=\int_0^\infty e^{-u^2-u|t|}\,du=\frac{\sqrt\pi}{2}e^{t^2/4}\operatorname{erfc}\!\Bigl(\frac{|t|}{2}\Bigr)\sim\frac1{|t|}, \qquad C_1(0)=\frac{\sqrt\pi}{2}.$$
   The bounded pushforward $\phi=\sin G$ is translation invariant, $O(1)$-invariant, reflection positive, non-Gaussian ($\kappa_4(\sin G(0))=-0.226633741995\ldots<0$), clustering, satisfies the weighted quartic exponential bound for every $\theta>0$ and every $b>\frac12$, and has two-point function $e^{-C_1(0)}\sinh C_1(t)\sim e^{-C_1(0)}/|t|$. Hence it has clustering but no exponential clustering and no OS spectral gap. This shows that the dimension threshold in Theorem 2 is sharp and gives an explicit fully rotation-invariant (in $d=1$, where $O(1)=B_1$) example with all abstract DGR-list properties plus clustering and no mass gap.
6. **On-site interactions cannot repair the obstruction (Proposition 3).** If a measure has positive density $Z^{-1}e^{-V_+-V_+\circ\theta}$ relative to a Gaussian measure $\gamma_C$ (reflection-factorized on-site density), then reflection positivity of the interacting measure is equivalent to that of $\gamma_C$ (positive congruence). Consequently the $d\ge2$ obstruction also excludes repair of a finite-variance isotropic Gaussian reference measure by such on-site Boltzmann factors.
7. **Scope.** The no-go is for $O(d)$-invariant Gaussian fields; Theorem 2 treats the radial $L^1$ spectral-density class (the class in which the finite-variance Gaussian-pushforward construction of bounded fields lives), and Corollary 2.1 extends the $d\ge2$ obstruction to every continuous finite-variance clustering $O(d)$-invariant Gaussian covariance. It does not classify arbitrary non-Gaussian measures and does not prove rotation invariance, clustering, or a mass gap for the DGR fractional $\Phi^4_3$ accumulation points.

---

## 1. Fourier conventions, Gaussian measures and reflection positivity

We use
$$\widehat f(p)=\int_{\mathbb R^d}e^{-ip\cdot x}f(x)\,dx,\qquad
f(x)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ip\cdot x}\widehat f(p)\,dp .$$
An $O(d)$-invariant centered Gaussian covariance is a bounded continuous radial positive-definite function $C(x)=C(-x)$; in the class treated here
$$C(x)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ip\cdot x}g(p)\,dp,\qquad g(p)=h(|p|^2)\ge0,\quad g\in L^1(\mathbb R^d). \tag{1.1}$$
Then $C(0)=(2\pi)^{-d}\int g<\infty$. Let $\theta$ denote reflection in the coordinate hyperplane $x_1=0$, $\theta(t,x')=(-t,x')$ with $t=x_1$, $x'\in\mathbb R^{d-1}$.

**Reflection positivity (Gaussian covariance form).** For a centered Gaussian measure $\gamma_C$ on the cylinder $\sigma$-algebra of the field, reflection positivity with respect to $\theta$ is equivalent to
$$Q_C(f):=\int_{\mathbb R^d}\!\!\int_{\mathbb R^d}\overline{f(x)}\,C(x-\theta y)\,f(y)\,dx\,dy\ge0 \tag{1.2}$$
for every complex $f\in C_c^\infty(\{x_1\ge0\})$ (equivalently for the real half-space field algebra). Equivalently, for all such $f$,
$$Q_C(f)=\int_0^\infty\!\!\int_0^\infty\!\!\int_{(\mathbb R^{d-1})^2}
\overline{f(t,x')}\,C((t+s,x'-y'))\,f(s,y')\,dx'\,dy'\,dt\,ds\ge0. \tag{1.3}$$
For a Gaussian measure the OS condition reduces to this covariance positivity because Gaussian moments are Wick pairings; this is the standard Gaussian reflection-positivity criterion (see, e.g., the archived reports cited in §6).

**Stieltjes class.** A function $F:(0,\infty)\to[0,\infty)$ is a Stieltjes function if
$$F(z)=a+\int_{[0,\infty)}\frac{\mu(d\lambda)}{z+\lambda},\qquad z>0, \tag{1.4}$$
for some $a\ge0$ and positive measure $\mu$. Equivalent classical characterizations are: the analytic continuation to $\mathbb C\setminus(-\infty,0]$ has nonnegative values on $(0,\infty)$ and nonpositive imaginary part in the upper half-plane; or $F$ is a positive mixture of the elementary Stieltjes functions $1/(z+\lambda)$. The class is closed under pointwise limits on $(0,\infty)$ (Widder's Stieltjes-class theorem).

---

## 2. Slice criterion and the sharp dimension obstruction

### Lemma 1 (one-dimensional slice)
Let $d\ge1$, let $h:(0,\infty)\to[0,\infty)$ be continuous, and let $g(p)=h(|p|^2)\in L^1(\mathbb R^d)$. For $k\in\mathbb R^{d-1}$ write
$$g_k(p_1):=h(p_1^2+|k|^2).$$
For Lebesgue-a.e. $k$, $g_k\in L^1(\mathbb R)$. Define
$$H_k(u):=\frac1{2\pi}\int_{\mathbb R}e^{ip_1u}g_k(p_1)\,dp_1,\qquad u\in\mathbb R. \tag{2.1}$$
Then $\gamma_C$ is reflection positive with respect to $\theta$ if and only if, for a.e. $k$, the Hankel kernel $(t,s)\mapsto H_k(t+s)$ is positive semidefinite on $(0,\infty)\times(0,\infty)$.

*Proof.*
Insert the Fourier representation (1.1) into (1.3). With $f(t,x')=\alpha(t)\beta(x')$, $\alpha\in C_c^\infty((0,\infty))$, $\beta\in C_c^\infty(\mathbb R^{d-1})$, and $\widehat\beta(k)=\int e^{-ik\cdot x'}\beta(x')dx'$, one obtains
$$Q_C(f)=\frac1{(2\pi)^{d-1}}\int_{\mathbb R^{d-1}}|\widehat\beta(k)|^2
\left(\int_0^\infty\!\!\int_0^\infty\overline{\alpha(t)}\,\alpha(s)\,H_k(t+s)\,dt\,ds\right)dk. \tag{2.2}$$
Indeed, the $x',y'$ integration yields $|\widehat\beta(k)|^2$, and the $p_1$ integration yields exactly the bracket defining $H_k(t+s)$. By Fubini, $g_k\in L^1(\mathbb R)$ for a.e. $k$, so $H_k$ is continuous and bounded.

If $Q_C(f)\ge0$ for all $\alpha,\beta$, then for every fixed $\alpha$ the measurable function
$$k\longmapsto \int_0^\infty\!\!\int_0^\infty\overline{\alpha(t)}\alpha(s)H_k(t+s)\,dt\,ds$$
is nonnegative for a.e. $k$, since otherwise a nonnegative $|\widehat\beta|^2$ concentrated near a set where this function is negative would make (2.2) negative. By a countable dense family of $\alpha$'s this holds simultaneously for all $\alpha$, hence $H_k(t+s)$ is positive semidefinite for a.e. $k$. The converse follows immediately from (2.2). $\square$

### Theorem 1 (slice–Stieltjes criterion)
Under the hypotheses of Lemma 1, the following are equivalent:
1. $\gamma_C$ is reflection positive in the hyperplane $x_1=0$;
2. for a.e. $k\in\mathbb R^{d-1}$, the function $z\mapsto h(z+|k|^2)$ is a Stieltjes function on $(0,\infty)$;
3. $h$ itself is a Stieltjes function on $(0,\infty)$.

*Proof.* (2)$\Rightarrow$(3): Since the set of $k$ in (2) has full measure and $0$ is in its closure, choose a sequence $k_n\to0$ with $z\mapsto h(z+|k_n|^2)$ Stieltjes for every $n$. By continuity of $h$ on $(0,\infty)$,
$$h(z+|k_n|^2)\longrightarrow h(z)\qquad(n\to\infty,\ z>0).$$
The Stieltjes class is closed under pointwise convergence on $(0,\infty)$ (Widder's theorem), so $h$ is Stieltjes.

(1)$\Rightarrow$(2): Fix $k$ for which $g_k\in L^1(\mathbb R)$. By Lemma 1, $H_k(t+s)$ is positive semidefinite on $(0,\infty)^2$. Since $H_k$ is continuous and even, the classical Bernstein–Widder theorem on completely monotone functions gives a positive measure $\nu_k$ on $[0,\infty)$ such that
$$H_k(u)=\int_0^\infty e^{-u\lambda}\,\nu_k(d\lambda),\qquad u\ge0. \tag{2.3}$$
Fourier inversion then gives, for $p_1\in\mathbb R$,
$$h(p_1^2+|k|^2)=g_k(p_1)=\int_{\mathbb R}e^{-ip_1u}H_k(u)\,du
=\int_0^\infty\int_{\mathbb R}e^{-ip_1u}e^{-|u|\lambda}\,du\,\nu_k(d\lambda)
=\int_0^\infty\frac{2\lambda}{p_1^2+\lambda^2}\,\nu_k(d\lambda). \tag{2.4}$$
Writing $z=p_1^2$ and $a=\lambda^2$, this is
$$h(z+|k|^2)=\int_{[0,\infty)}\frac{d\mu_k(a)}{z+a},\qquad
\int f(a)\,d\mu_k(a):=\int_{[0,\infty)} f(\lambda^2)\,2\lambda\,\nu_k(d\lambda), \tag{2.5}$$
which is a Stieltjes representation in $z$. (At $z>0$ the integral is finite because $h(z+|k|^2)<\infty$.)

(3)$\Rightarrow$(1): Let $h(s)=a+\int\mu(d\lambda)/(s+\lambda)$. Since $g\in L^1(\mathbb R^d)$ and $h$ is continuous, the constant term must vanish: if $a>0$ then $\int_{\mathbb R^d}h(|p|^2)dp=\infty$ at $|p|\to\infty$. Integrability also forces $\mu(\{0\})=0$: an atom at $\lambda=0$ contributes $\mu(\{0\})/s$, which is nonintegrable near $p=0$ in $d=1$ and nonintegrable at $|p|\to\infty$ in every $d\ge2$. Thus $a=0$ and $\mu(\{0\})=0$. For fixed $k$,
$$h(p_1^2+|k|^2)=\int_{[0,\infty)}\frac{\mu(d\lambda)}{p_1^2+|k|^2+\lambda}.$$
Taking the one-dimensional inverse Fourier transform (the elementary identity
$\frac1{2\pi}\int_{\mathbb R}e^{ip_1u}/(p_1^2+b^2)\,dp_1=e^{-b|u|}/(2b)$, $b>0$) gives
$$H_k(u)=\int_{[0,\infty)}\frac{e^{-\sqrt{|k|^2+\lambda}\,|u|}}{2\sqrt{|k|^2+\lambda}}\,\mu(d\lambda), \tag{2.6}$$
which is a positive mixture of the completely monotone kernels $e^{-b|u|}$. Hence $H_k(t+s)$ is positive semidefinite: for any complex $\alpha$,
$$\int_0^\infty\!\!\int_0^\infty\overline{\alpha(t)}\,\alpha(s)H_k(t+s)\,dt\,ds
=\int_{[0,\infty)}\frac{\mu(d\lambda)}{2\sqrt{|k|^2+\lambda}}
\left|\int_0^\infty\alpha(t)e^{-t\sqrt{|k|^2+\lambda}}\,dt\right|^2\ge0. \tag{2.7}$$
Integrating with $|\widehat\beta(k)|^2$ gives (1.2). $\square$

### Theorem 2 (sharp dimension dichotomy)
Let $d\ge1$, let $h:(0,\infty)\to[0,\infty)$ be continuous and nonzero with $g(p)=h(|p|^2)\in L^1(\mathbb R^d)$. Let $\gamma_C$ be the centered $O(d)$-invariant Gaussian measure with covariance (1.1).

(a) If $d\ge2$, then $\gamma_C$ is **not** reflection positive in any coordinate hyperplane (equivalently, by $O(d)$-invariance, in no hyperplane through the origin).

(b) More quantitatively, suppose $h$ is a nonzero Stieltjes function with representation $h(s)=a+\int_{[0,\infty)}\mu(d\lambda)/(s+\lambda)$. If $a>0$ or $\mu=0$ then $\int_{|p|\le\Lambda}h(|p|^2)\,dp\ge c\Lambda^d$ (in particular diverges). If $\mu\ne0$ and $R>0$ is such that $\mu([0,R])>0$, then for every $\Lambda>\sqrt{2R}$,
$$\int_{|p|\le\Lambda}h(|p|^2)\,dp
\ge \frac{\sigma_{d-1}\,\mu([0,R])}{2}
\begin{cases}
\dfrac12\log\dfrac{\Lambda^2}{2R}+O(1),&d=2,\\[1.2ex]
\dfrac{\Lambda^{d-2}-(2R)^{(d-2)/2}}{d-2},&d>2,
\end{cases} \tag{2.8}$$
where $\sigma_{d-1}=|\mathbb S^{d-1}|$. In particular the integral diverges; hence no such $h\in L^1(\mathbb R^d)$ exists for $d\ge2$.

(c) For $d=1$, a nonzero Stieltjes $h$ with $g=h(p^2)\in L^1(\mathbb R)$ necessarily has $a=0$ and
$$\int_{\mathbb R}h(p^2)\,dp=\pi\int_{[0,\infty)}\lambda^{-1/2}\,\mu(d\lambda),\qquad
C(0)=\frac12\int_{[0,\infty)}\lambda^{-1/2}\,\mu(d\lambda). \tag{2.9}$$
Thus in $d=1$ the Gaussian measure is reflection positive and has finite variance if and only if
$\int\lambda^{-1/2}\mu(d\lambda)<\infty$.

*Proof.*
(a) Assume $\gamma_C$ is reflection positive. By Theorem 1, $h$ is Stieltjes. Since $h\in L^1$ with the radial measure, the constant term $a$ must vanish (otherwise $\int_{|p|\le\Lambda}h\ge a\,\sigma_{d-1}\Lambda^d/d\to\infty$). Also $\mu\ne0$ because $h\not\equiv0$. Choose $R>0$ with $\mu([0,R])=:\eta>0$. For $s\ge R$,
$$h(s)\ge\int_{[0,R]}\frac{\mu(d\lambda)}{s+\lambda}\ge\frac{\eta}{s+R}\ge\frac{\eta}{2s}. \tag{2.10}$$
Using polar coordinates and $s=r^2$,
$$\int_{\mathbb R^d}h(|p|^2)\,dp=\sigma_{d-1}\int_0^\infty r^{d-1}h(r^2)\,dr
\ge \frac{\sigma_{d-1}\eta}{2}\int_{\sqrt{2R}}^{\Lambda}r^{d-3}\,dr. \tag{2.11}$$
For $d=2$ the last integral is $\log\Lambda+O(1)$; for $d>2$ it is $\frac{\Lambda^{d-2}-(2R)^{(d-2)/2}}{d-2}$, which tends to $+\infty$. This contradicts $h(|p|^2)\in L^1(\mathbb R^d)$. The statement in an arbitrary hyperplane follows from $O(d)$-invariance: a rotation carries any hyperplane through the origin to $x_1=0$ and leaves $\gamma_C$ invariant.

(b) Equation (2.8) is the just-proved estimate (2.11).

(c) For $d=1$, Tonelli's theorem (all terms nonnegative) gives, for $a\ge0$ (which must be $0$ if the integral is finite),
$$\int_{\mathbb R}h(p^2)\,dp
=\int_{[0,\infty)}\mu(d\lambda)\int_{\mathbb R}\frac{dp}{p^2+\lambda}
=\int_{[0,\infty)}\mu(d\lambda)\,\frac{\pi}{\sqrt\lambda}. \tag{2.12}$$
Since $C(0)=(2\pi)^{-1}\int_{\mathbb R}h(p^2)\,dp$, (2.9) follows. Reflection positivity is the converse part of Theorem 1. $\square$

**Remarks.**
1. In $d\ge2$, Theorem 2 says that every $O(d)$-invariant reflection-positive Gaussian field with a radial spectral density is necessarily UV-singular: $C(0)=\infty$, so it is only a distribution, not a continuous finite-variance field. This is exactly why the standard fractional covariances $(|p|^{2s}+m^2)^{-1}$ ($0<s\le1$) and $(|p|^2+m^2)^{-\beta}$ ($0<\beta\le1$) are reflection positive and distribution-valued rather than finite-variance in $d\ge2$; see §5.
2. In $d=1$ there is no contradiction: for example $h(p^2)=(p^2+m^2)^{-\beta}$ is Stieltjes for $0<\beta\le1$ and $\int_{\mathbb R}h(p^2)dp<\infty$ precisely when $2\beta>1$, giving the sharp finite-variance window $1/2<\beta\le1$.

### Corollary 2.1 (all continuous finite-variance isotropic Gaussian fields with clustering)
Let $d\ge2$ and let $\gamma$ be a centered $O(d)$-invariant Gaussian measure on $\mathcal S'(\mathbb R^d)$ whose covariance $C(x)=C(-x)$ is finite and continuous at the origin, $C(0)<\infty$, and clusters: $C(x)\to0$ as $|x|\to\infty$. Then $\gamma$ cannot be reflection positive in every hyperplane through the origin (equivalently, by $O(d)$-invariance, in the coordinate hyperplane $x_1=0$).

*Proof.* Assume that $\gamma$ is reflection positive in every hyperplane through the origin. Fix a unit vector $e\in S^{d-1}$ and choose coordinates $(t,x')\in\mathbb R\times\mathbb R^{d-1}$ with $t=e\cdot x$ and $x'\perp e$. For $\alpha\in C_c^\infty((0,\infty))$ and a nonnegative smooth approximate identity $\eta_\varepsilon(x')=\varepsilon^{-(d-1)}\eta(x'/\varepsilon)$ in $\mathbb R^{d-1}$ (with $\int\eta=1$), consider the half-space test function $f_\varepsilon(t,x')=\alpha(t)\eta_\varepsilon(x')$. Reflection in the hyperplane $x'\in\mathbb R^{d-1}$ (i.e. $t\mapsto-t$) gives
$$Q_C(f_\varepsilon)=\int_0^\infty\!\!\int_0^\infty\overline{\alpha(t)}\,\alpha(s)\,
\int_{(\mathbb R^{d-1})^2}\eta_\varepsilon(x')\eta_\varepsilon(y')\,
C\bigl(\sqrt{(t+s)^2+|x'-y'|^2}\bigr)\,dx'\,dy'\,dt\,ds\ge0. \tag{2.13}$$
Since $\alpha$ is supported in a compact interval $[\delta,M]\subset(0,\infty)$, $t+s\ge2\delta>0$, and $C$ is uniformly continuous on the compact range of $\sqrt{(t+s)^2+|x'-y'|^2}$ as $\varepsilon\downarrow0$ (the transverse difference is $O(\varepsilon)$ after convolution), dominated convergence gives
$$\int_0^\infty\!\!\int_0^\infty\overline{\alpha(t)}\,\alpha(s)\,C(t+s)\,dt\,ds\ge0
\qquad\text{for all }\alpha\in C_c^\infty((0,\infty)). \tag{2.14}$$
Here $C(t):=C(t e)$ depends only on $|t|$ by $O(d)$-invariance. Thus the Hankel kernel $C(t+s)$ is positive semidefinite on $(0,\infty)^2$. By Bernstein–Widder,
$$C(t)=\int_0^\infty e^{-t\lambda}\,\nu(d\lambda),\qquad t>0, \tag{2.15}$$
for a positive measure $\nu$ on $[0,\infty)$. Since $C$ is continuous at $0$ with finite $C(0)$, monotone convergence gives $\nu([0,\infty))=\lim_{t\downarrow0}C(t)=C(0)<\infty$. Since $C(t)\to0$ as $t\to\infty$, the atom at $\lambda=0$ vanishes: $\nu(\{0\})=0$.

For $\lambda>0$ put $K_\lambda(x):=e^{-\lambda|x|}$. Its Fourier transform is the positive function
$$\widehat K_\lambda(p)=\frac{c_d\,\lambda}{(\lambda^2+|p|^2)^{(d+1)/2}},\qquad
c_d:=2^d\pi^{(d-1)/2}\Gamma\!\Bigl(\frac{d+1}{2}\Bigr), \tag{2.16}$$
with $\int_{\mathbb R^d}\widehat K_\lambda(p)\,dp=(2\pi)^d K_\lambda(0)=(2\pi)^d$. Hence the spectral transform of (2.15) is the nonnegative radial function
$$g(p)=\int_{(0,\infty)}\widehat K_\lambda(p)\,\nu(d\lambda)
=c_d\int_{(0,\infty)}\frac{\lambda}{(\lambda^2+|p|^2)^{(d+1)/2}}\,\nu(d\lambda),\qquad p\ne0. \tag{2.17}$$
By Tonelli,
$$\int_{\mathbb R^d}g(p)\,dp=\int_{(0,\infty)}\nu(d\lambda)\int_{\mathbb R^d}\widehat K_\lambda(p)\,dp=(2\pi)^d\nu((0,\infty))=(2\pi)^d C(0)<\infty, \tag{2.18}$$
so $g\in L^1(\mathbb R^d)$ and, by Fourier inversion for the $L^1$ function $g$, it is the spectral density of $C$. For $d\ge2$, $g(p)=h(|p|^2)$ with $h(s)=c_d\int\lambda/(\lambda^2+s)^{(d+1)/2}\nu(d\lambda)$ continuous on $(0,\infty)$ (dominated convergence: near $\lambda=0$ the integrand is $O(\lambda)$ and at $\lambda\to\infty$ it is $O(\lambda^{-d})$ with $\int\nu<\infty$, for $d\ge2$). Thus $h$ and $g$ satisfy the hypotheses of Theorem 2, which says that reflection positivity forces $h$ to be Stieltjes and then contradicts $g\in L^1(\mathbb R^d)$ for $d\ge2$. $\square$

**Remark 2.2.** Corollary 2.1 explains the role of the clustering hypothesis: a pure random constant field has covariance $C(x)\equiv c>0$ (atom of $\nu$ at $\lambda=0$), is reflection positive and has finite variance in every $d$. The corollary says that once the zero-momentum atom is absent, no continuous finite-variance $O(d)$-invariant Gaussian field can be reflection positive in $d\ge2$.

---

## 3. The natural isotropic cusp covariance: finite variance and explicit RP failure

For $m>0$ define
$$C_m(x):=\int_{S^2}e^{-m|\omega\cdot x|}\,d\sigma(\omega), \qquad x\in\mathbb R^3, \tag{3.1}$$
where $\sigma$ is normalized uniform surface measure on $S^2$.

**Proposition 4 (properties of $C_m$).**
1. $C_m$ is well defined, continuous, bounded, $O(3)$-invariant, and
   $$C_m(x)=\frac{1-e^{-m|x|}}{m|x|},\qquad C_m(0)=1,\qquad C_m(x)=\frac{1}{m|x|}+O(|x|^{-2})\quad(|x|\to\infty). \tag{3.2}$$
2. $C_m$ is positive definite; hence it is the covariance of a centered stationary isotropic Gaussian distribution. Moreover $1-C_m(x)=\frac m2|x|+O(|x|^2)$ near $0$, so a continuous modification exists by Kolmogorov–Chentsov (any Gaussian moment of order $p>6$ gives $O(|x-y|^{p/2})$).
3. Its Fourier transform is the nonnegative radial $L^1$ density
   $$\widehat C_m(p)=g_m(p)=\frac{4\pi m}{|p|^2(|p|^2+m^2)},\qquad p\ne0, \tag{3.3}$$
   with $\int_{\mathbb R^3}g_m(p)\,dp=(2\pi)^3$.
4. Consequently, by Theorem 2, the Gaussian measure with covariance $C_m$ is **not** reflection positive in any hyperplane.

*Proof.*
(1) Taking $u=\cos\angle(\omega,x)\in[-1,1]$ uniform,
$$C_m(x)=\frac12\int_{-1}^1e^{-mr|u|}du=\int_0^1e^{-mru}du=\frac{1-e^{-mr}}{mr},\qquad r=|x|, \tag{3.4}$$
with $C_m(0)=1$ by continuity. The large-$r$ expansion is immediate, and $O(3)$-invariance and continuity are clear.

(2) For every fixed $\omega\in S^2$, the function $x\mapsto e^{-m|\omega\cdot x|}$ is of the form $t\mapsto e^{-m|t|}$ pulled back under the linear map $x\mapsto\omega\cdot x$. Since the one-dimensional Fourier transform of $e^{-m|t|}$ is $2m/(m^2+\xi^2)>0$, the function $e^{-m|t|}$ is positive definite on $\mathbb R$, and its pullback is positive definite on $\mathbb R^3$. An average of positive-definite functions is positive definite, so $C_m$ is positive definite. Bochner's theorem yields the Gaussian distribution. The expansion near $0$ follows from $e^{-z}=1-z+\frac12z^2+O(z^3)$.

(3) Using the radial Fourier formula in $\mathbb R^3$,
$$\widehat C_m(p)=4\pi\int_0^\infty r^2C_m(r)\frac{\sin(|p|r)}{|p|r}\,dr
=\frac{4\pi}{m|p|}\int_0^\infty(1-e^{-mr})\sin(|p|r)\,dr. \tag{3.5}$$
The Dirichlet/Laplace evaluations give
$$\int_0^\infty\sin(|p|r)\,dr=\frac1{|p|},\qquad
\int_0^\infty e^{-mr}\sin(|p|r)\,dr=\frac{|p|}{m^2+|p|^2}. \tag{3.6}$$
Hence
$$\widehat C_m(p)=\frac{4\pi}{m|p|}\left(\frac1{|p|}-\frac{|p|}{m^2+|p|^2}\right)
=\frac{4\pi m}{|p|^2(|p|^2+m^2)}. \tag{3.7}$$
The integral is positive and
$$\int_{\mathbb R^3}g_m(p)\,dp=4\pi\int_0^\infty r^2\frac{4\pi m}{r^2(r^2+m^2)}dr
=16\pi^2m\,\frac{\pi}{2m}=8\pi^3=(2\pi)^3, \tag{3.8}$$
which agrees with $C_m(0)=1$.

(4) Here $g_m(p)=h_m(|p|^2)$ with $h_m(s)=4\pi m/[s(s+m^2)]$, continuous on $(0,\infty)$, nonnegative and in $L^1(\mathbb R^3)$. Theorem 2 excludes reflection positivity. $\square$

### Explicit transverse-slice violation with constants
For completeness, we also exhibit the failure directly. For a transverse momentum $k\in\mathbb R^2$ with $|k|=\alpha>0$, put $\beta:=\sqrt{\alpha^2+m^2}$. Then
$$g_k(p_1)=\frac{4\pi m}{(p_1^2+\alpha^2)(p_1^2+\beta^2)}
=\frac{4\pi}{m}\left(\frac1{p_1^2+\alpha^2}-\frac1{p_1^2+\beta^2}\right), \tag{3.9}$$
so the inverse Fourier transform (2.1) is
$$H_k(u)=\frac{2\pi}{m}\left(\frac{e^{-\alpha|u|}}{\alpha}-\frac{e^{-\beta|u|}}{\beta}\right),\qquad u\in\mathbb R. \tag{3.10}$$
Its one-sided derivatives at $0$ are
$$H_k(0)=\frac{2\pi}{m}\left(\frac1\alpha-\frac1\beta\right)>0,\qquad
H_k'(0^+)=0,\qquad
H_k''(0^+)=\frac{2\pi}{m}(\alpha-\beta)<0. \tag{3.11}$$
A completely monotone function on $[0,\infty)$ must satisfy $(-1)^nH^{(n)}\ge0$, in particular $H_k''(0^+)\ge0$. Thus $H_k$ is not completely monotone and the Hankel kernel $H_k(t+s)$ is not positive semidefinite.

More explicitly, for $0<\delta$ and $0<\varepsilon$ small enough that $H_k''<0$ on $(0,2\delta+2\varepsilon)$ (possible since $H_k''(0^+)<0$ and $H_k''$ is continuous for $u>0$ with finite right limit), Taylor's formula gives
$$H_k(2\delta)-2H_k(2\delta+\varepsilon)+H_k(2\delta+2\varepsilon)
=\varepsilon^2H_k''(2\delta+\xi\varepsilon)<0 \tag{3.12}$$
for some $\xi\in(0,2)$. This is the quadratic form of the signed boundary measure $\delta_\delta-\delta_{\delta+\varepsilon}$; smoothing the two deltas gives compactly supported complex $\alpha$ with $\int_0^\infty\int_0^\infty\overline{\alpha(t)}\alpha(s)H_k(t+s)\,dtds<0$, and then choosing $\beta\in C_c^\infty(\mathbb R^2)$ with $\widehat\beta$ concentrated near $k$ yields $Q_C(f)<0$ in (2.2), violating reflection positivity.

For $m=\alpha=1$, $\beta=\sqrt2$, $\delta=0.02$, $\varepsilon=0.001$, the left side of (3.12) equals
$$-2.3544137030101535504\ldots\times10^{-6}, \tag{3.13}$$
and the corresponding $2\times2$ Hankel determinant is $-4.3381614387908318776\ldots\times10^{-6}$; both are verified in `verify.py`.

**Interpretation.** $C_m$ is the most natural isotropic finite-variance cusp covariance one might try in order to lift the archived $B_3$-symmetric $\sin(G)$ clustering-without-gap construction to full $O(3)$ invariance: it is positive definite, continuous, finite at the origin, isotropic, and clustering with a $1/|x|$ tail. The explicit calculation shows that the isotropic Gaussian-pushforward route fails already at reflection positivity, and Theorem 2 shows that no radial $L^1$ spectral density can avoid this failure in $d\ge2$.

---

## 4. The sharp $d=1$ positive construction and a clustering-without-gap counterexample

In $d=1$ the obstruction of Theorem 2 disappears. We record an explicit analytic construction.

Take
$$\mu(d\lambda)=e^{-\lambda}d\lambda\quad(\lambda\ge0),\qquad
h(p^2)=\int_0^\infty\frac{e^{-\lambda}}{p^2+\lambda}\,d\lambda=e^{p^2}E_1(p^2), \tag{4.1}$$
where $E_1(z)=\int_z^\infty e^{-t}t^{-1}dt$ is the exponential integral. Then:

1. $h$ is Stieltjes with measure $\mu$, and
   $$\int_0^\infty\lambda^{-1/2}e^{-\lambda}\,d\lambda=\Gamma(1/2)=\sqrt\pi<\infty. \tag{4.2}$$
   By Theorem 2(c) the Gaussian field $G$ with covariance $C_1$ is reflection positive and has finite variance
   $$C_1(0)=\frac{\sqrt\pi}{2}. \tag{4.3}$$
2. The covariance can be computed in closed form. From (2.6) with $k=0$ and $\mu(d\lambda)=e^{-\lambda}d\lambda$,
   $$C_1(t)=\frac12\int_0^\infty\frac{e^{-\lambda}}{\sqrt\lambda}e^{-|t|\sqrt\lambda}\,d\lambda
   =\int_0^\infty e^{-u^2-u|t|}\,du
   =\frac{\sqrt\pi}{2}e^{t^2/4}\operatorname{erfc}\!\Bigl(\frac{|t|}{2}\Bigr). \tag{4.4}$$
   Indeed, with $u=\sqrt\lambda$, $d\lambda=2u\,du$ and $\lambda^{-1/2}d\lambda=2du$; completing the square gives the last identity. As $|t|\to\infty$,
   $$C_1(t)=\frac{1}{|t|}-\frac{2}{|t|^3}+\frac{12}{|t|^5}-\cdots\longrightarrow0, \tag{4.5}$$
   and $C_1(0)=\sqrt\pi/2$; $C_1$ is continuous and $C_1(0)-C_1(t)=O(|t|)$ near $0$, so $G$ has a continuous modification by Kolmogorov–Chentsov.
3. Define $\phi(x):=\sin G(x)$. Then $|\phi|\le1$, so $\phi$ is a bounded continuous random field (a tempered distribution). Its law $\mu_\phi$ is:
   * translation invariant and invariant under $O(1)=\{\pm1\}$ (since $C_1$ is even);
   * reflection positive: if $F$ is a bounded measurable function of $\{\phi(x):x\ge0\}$, then $H:=F\circ\sin$ is a half-space function of $G$ and $\Theta H=(\Theta F)\circ\sin$; by reflection positivity of $G$,
     $$\int F\,\Theta F\,d\mu_\phi=\int H\,\Theta H\,d\gamma\ge0; \tag{4.6}$$
   * non-Gaussian: with $v=C_1(0)=\sqrt\pi/2$, for $X\sim N(0,v)$,
     $$\mathbb E\sin^2X=\frac{1-e^{-2v}}2,\qquad
     \kappa_4(\sin X)=\frac{(e^{-2v}-1)^3(e^{-2v}+3)}8
     =-0.22663374199540336721\ldots<0; \tag{4.7}$$
   * clustering, with two-point function
     $$\mathbb E[\phi(0)\phi(t)]=e^{-v}\sinh C_1(t)\sim e^{-v}\frac1{|t|}\qquad(|t|\to\infty). \tag{4.8}$$
     Since $C_1(t)\to0$, $(G(0),G(t))$ becomes asymptotically independent (the joint covariance matrix tends to $\operatorname{diag}(v,v)$) and the bounded local map $\sin$ preserves mixing; (4.8) shows the decay is only $O(1/|t|)$.
   * weighted quartic exponential moments: for every $a>0$ the operator $(1-\Delta)^{-a}$ is convolution with a positive probability kernel, hence is an $L^\infty$ contraction; thus for $|\phi|\le1$,
     $$\|(1+|\cdot|)^{-b}(1-\Delta)^{-a}\phi\|_2^2
     \le\int_{\mathbb R}(1+|x|)^{-2b}\,dx=\frac{2}{2b-1}=:W_b,\qquad b>\frac12, \tag{4.9}$$
     and therefore
     $$\int\exp\!\Bigl(\theta\|(1+|\cdot|)^{-b}(1-\Delta)^{-a}\phi\|_2^4\Bigr)\,d\mu_\phi
     \le e^{\theta W_b^2}<\infty \qquad(\theta>0). \tag{4.10}$$
4. Because the two-point function decays only as $1/|t|$, there is no exponential clustering and no OS spectral gap: if the OS Hamiltonian had a gap $m>0$, the archived OS spectral criterion would force exponential decay of all half-space field correlations, contradicting (4.8). Thus $\mu_\phi$ satisfies every property proved for the abstract DGR list in $d=1$ (including full Euclidean invariance $O(1)$, reflection positivity, quartic weighted exponential moments, and clustering) yet has no mass gap.

**Remark 4.1.** In $d=1$ one has $O(1)=B_1$, so this also shows that the one-dimensional analogue of the "rotation invariance plus clustering implies gap" question has a negative answer in the bounded Gaussian-pushforward class, with an explicit analytic covariance. Theorem 2 shows that this construction cannot be transplanted to $d\ge2$ using any radial $L^1$ spectral density.

---

## 5. Consequences for interacting on-site constructions and for the archived DGR setting

We record the positive-congruence consequence explicitly.

**Proposition 3 (on-site invariance of the obstruction).** Let $\gamma$ be a Gaussian measure on a real vector space (finite-dimensional, or a cylindrical approximation of the field) which is invariant under a reflection $\theta$, and let
$$d\nu(\varphi)=\frac1Z e^{-V_+(\varphi)-V_+(\theta\varphi)}\,d\gamma(\varphi) \tag{5.1}$$
with $V_+$ measurable on the positive half-space algebra and $0<Z<\infty$ (for example $V_+$ is an on-site potential $\sum_{x_1>0}v(\varphi(x))$ in a finite-volume/cylindrical cutoff). Then
$$\nu\ \text{is reflection positive w.r.t. }\theta
\quad\Longleftrightarrow\quad
\gamma\ \text{is reflection positive w.r.t. }\theta. \tag{5.2}$$

*Proof.* (The equivalence is the positive-congruence lemma of the archived interacting-QFT reports; we give the short argument.) If $\gamma$ is RP, then for a half-space test function $F$,
$$\int F\,\theta F\,d\nu=\frac1Z\int (F e^{-V_+})\,\theta(F e^{-V_+})\,d\gamma\ge0. \tag{5.3}$$
Conversely, if $\gamma$ is not RP, choose a half-space $H$ with $\int H\,\theta H\,d\gamma<0$; taking $F=H e^{V_+}$ (for bounded $H$ and under the integrability ensured by the definition of $\nu$; otherwise approximate by bounded cylinder functions) gives $\int F\theta F\,d\nu=Z^{-1}\int H\theta H\,d\gamma<0$, so $\nu$ is not RP. $\square$

**Corollary 3.1.** Let $d\ge2$ and let $\gamma_C$ be an $O(d)$-invariant centered Gaussian measure with radial $L^1$ spectral density $g=h(|p|^2)$ as in (1.1). Then no measure $\nu$ of the form (5.1) with reflection-factorized on-site density can be reflection positive in a coordinate hyperplane. In particular, an $O(d)$-invariant finite-variance Gaussian reference measure in $d\ge2$ cannot be turned into an RP measure by multiplying by a positive reflection-factorized on-site Boltzmann factor.

This is why the finite-spacing DGR/GH fractional $\Phi^4_3$ lattice measures can be RP for $0<s\le1$ while their continuum covariance is strongly UV-singular: the lattice breaks $O(3)$ to $B_3$ (so Theorem 2 does not apply to the anisotropic lattice Gaussian covariance), while the continuum isotropic Model A covariance $((-\Delta)^s+m^2)^{-1}$ is Stieltjes in $|p|^2$ and has $C(0)=\infty$ in $d=3$, exactly as Theorem 2 requires. The obstruction above isolates the structural price of restoring continuous rotation invariance at finite variance: on a radial $L^1$ spectral density it is incompatible with Gaussian reflection positivity in $d\ge2$, and on-site interactions of the standard factorized form cannot repair it.

---

## 6. What is new, what is imported, and what is not claimed

### Imported classical material
* Fourier inversion, Bochner's theorem, positive-definite functions, and the elementary one-dimensional Fourier transform of $1/(p^2+b^2)$ and $e^{-m|t|}$ (standard).
* Bernstein–Widder theorem: a continuous function $H$ on $[0,\infty)$ with $H(t+s)$ positive semidefinite is the Laplace transform of a positive measure; and the closure of Stieltjes functions under pointwise convergence (Widder, *The Laplace Transform*, 1941).
* Kolmogorov–Chentsov continuity criterion for Gaussian processes (standard).
* The Gaussian reflection-positivity criterion in covariance form (standard OS/Gaussian-measure theory).

### Imported archived material (not re-proved)
* Reflection positivity of the fractional covariances $(|p|^{2s}+m^2)^{-1}$ for $0<s\le1$ and $(|p|^2+m^2)^{-\beta}$ for $0<\beta\le1$: archived `smy45encj/m1` and `smy45encj/m8` (see `results/fractional_qft_string_findings/`).
* The positive-congruence/factorization lemma for on-site Boltzmann factors, in finite volume: archived `smy4920nh/m8` (Lemma 1) and `smy4920nh/m5` (Theorem 2.1); see `results/fractional_interacting_qft_findings/`.
* The $\sin(G)$ bounded pushforward construction for a Gaussian field, the $B_3$-symmetric clustering-without-mass-gap counterexample, and the OS spectral criterion equating exponential clustering with a mass gap: archived `smy4920nh/m7` (Lemma 7.1 / Example 7.2) and `smy4nezdq/m4` (Theorem 2.2 and Proposition 3.2); see `results/fractional_interacting_qft_findings/` and `results/fractional_open_qft_findings/`.
* The DGR/GH fractional $\Phi^4_3$ setting, its lattice $B_3$ symmetry, and the role of the Model A covariance $((-\Delta)^s+m^2)^{-1}$: archived interacting-QFT synthesis and `smy4920nh/m3,m8`.

### New results of this report
1. **The slice–Stieltjes criterion (Theorem 1)** relating reflection positivity of an isotropic radial Gaussian field to the Stieltjes property of the radial spectral density via transverse slices.
2. **The sharp $d\ge2$ obstruction (Theorem 2)** with the quantitative divergence estimate (2.8) and the exact $d=1$ finite-variance criterion (2.9), together with **Corollary 2.1** extending the obstruction to all continuous finite-variance clustering $O(d)$-invariant Gaussian covariances.
3. **The explicit cusp covariance $C_m$** and the closed-form transverse-slice witness (3.10)–(3.13) showing its reflection-positivity failure with explicit constants.
4. **The explicit $d=1$ analytic construction** (4.1)–(4.10): covariance $C_1(t)$ in terms of $\operatorname{erfc}$, the bounded field $\phi=\sin G$ with exact $C_1(0)=\sqrt\pi/2$, exact fourth cumulant, $1/t$ clustering, weighted quartic bounds, and no OS gap.
5. **Proposition 3/Corollary 3.1** packaging the positive-congruence consequence for on-site interactions.

### Not claimed / limitations
* The no-go theorem is for **$O(d)$-invariant Gaussian measures** (Theorem 2 for radial $L^1$ spectral densities; Corollary 2.1 for all continuous finite-variance clustering covariances). It does not classify arbitrary non-Gaussian $O(d)$-invariant reflection-positive measures; in particular it does not prove that no $O(3)$-invariant bounded non-Gaussian counterexample with clustering but no gap exists.
* The $d=1$ pushforward counterexample is a measure on bounded continuous functions in one dimension; it is not an interacting DGR accumulation point and makes no claim about the three-dimensional DGR measure.
* No claim is made about rotation invariance, uniqueness, clustering, or a mass gap for DGR fractional $\Phi^4_3$ accumulation points.
* No literature-priority claim is made; the classical tools are standard and the exact package above was assembled for this report.

---

## 7. Deterministic verification

`verify.py` uses SymPy and mpmath at 60-digit precision and runs deterministically (no randomness, no network). It checks:

1. the series $C_m(r)=1-\frac m2r+O(r^2)$, the limit $rC_m(r)\to1/m$, the angular-average identity, and the Fourier-kernel normalization $\int_{\mathbb R^d}\widehat K_\lambda=(2\pi)^d$ for $d=1,2,3,4$;
2. the exact Fourier transform $g_m(p)=4\pi m/(p^2(p^2+m^2))$, the normalization $\int_{\mathbb R^3}g_m=(2\pi)^3$, the partial-fraction decomposition of the transverse slice, and the sign of $H_k''(0^+)$;
3. numerical angular averages, oscillatory Fourier quadrature for $g_m$, direct Fourier integrals for $H_k(u)$ at several $u$, and the explicit negative second difference and $2\times2$ Hankel determinant (3.13);
4. the obstruction $s\,h_m(s)\to0$ for $h_m(s)=4\pi m/[s(s+m^2)]$;
5. the Stieltjes integral identity for $h(p^2)=e^{p^2}E_1(p^2)$, the $\operatorname{erfc}$ formula for $C_1(t)$ at several $t$, $C_1(0)=\sqrt\pi/2$, the $1/t$ tail, the $\Gamma(1/2)$ integral, and the exact cumulant formulas (4.7)–(4.8);
6. the weight integral $W_b=2/(2b-1)$;
7. the Model B Stieltjes representation $(p^2+m^2)^{-\beta}$ for $\beta=0.6,0.8$;
8. the explicit $d=2$ and $d=3$ partial integrals for the Stieltjes model $h(s)=1/(s+1)$ and their divergence;
9. positivity of sample Bessel potential kernels $(1+p^2)^{-a}$.

All assertions pass; the script prints `ALL CHECKS PASSED` at the end.

---

## References
1. D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941 (Bernstein–Widder theorem, Stieltjes functions, closure under pointwise limits).
2. S. Bochner, *Lectures on Fourier Integrals*, Princeton University Press, 1959 (positive-definite functions and Fourier transforms).
3. K. Osterwalder and R. Schrader, *Axioms for Euclidean Green's functions*, Comm. Math. Phys. **31** (1973), 83–112; II, **42** (1975), 281–305.
4. Archived repository reports (imported facts): `results/fractional_qft_string_findings/swarm_smy45encj_m1/`, `swarm_smy45encj_m8/`; `results/fractional_interacting_qft_findings/swarm_smy4920nh_m5/`, `swarm_smy4920nh_m7/`, `swarm_smy4920nh_m8/`; `results/fractional_open_qft_findings/swarm_smy4nezdq_m4/`.
5. D. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, J. Eur. Math. Soc. (2026), arXiv:2303.18112 (context for the DGR lattice measure; not used in the proofs of Theorem 1–2).
