# Sharp dichotomy for $O(d)$-invariant reflection-positive measures in $d\ge 2$: no finite-variance nonconstant field, and an explicit non-Gaussian gapless mass-mixture field

**Member `m4`, swarm `smy570aac`, direction `d5` (target QFT10: non-Gaussian $O(d)$-invariant reflection-positive measures in $d\ge2$).**

**Status.** Complete proofs of Theorems 1–2, Lemmas 1–3 and Proposition 4 are given below. All numerical statements are checked deterministically by `verify.py`; the saved output in `verify_output.txt` ends in `ALL CHECKS PASSED`. Imported classical and archived material is separated in §5 and `sources.md`. No literature-priority claim is made.

---

## 0. Summary

Let $d\ge 2$. We consider probability measures $\mu$ on the cylinder $\sigma$-algebra of $\mathcal S'(\mathbb R^d)$ which are invariant under translations and under the full orthogonal group $O(d)$, and reflection positive in the coordinate hyperplane $x_1=0$ (by $O(d)$- and translation invariance this is equivalent to reflection positivity in every affine hyperplane).

1. **Finite-variance rigidity for arbitrary (not necessarily Gaussian) measures (Theorem 1).** Suppose $\mu$ has a finite continuous second moment, i.e.
   $$
   \int \varphi(f)\varphi(g)\,d\mu(\varphi)
   =\iint_{\mathbb R^d\times\mathbb R^d} f(x)g(y)\,M(x-y)\,dx\,dy
   \qquad(f,g\in\mathcal S(\mathbb R^d))
   \tag{0.1}
   $$
   for some continuous bounded function $M$ on $\mathbb R^d$ with $M(0)<\infty$, and suppose the two-point cluster property holds. Then there is $m\in\mathbb R$ such that
   $$
   \varphi(f)=m\int_{\mathbb R^d}f(x)\,dx\qquad\mu\text{-a.s. for every }f\in\mathcal S(\mathbb R^d).
   \tag{0.2}
   $$
   Thus $\mu=\delta_{\varphi\equiv m}$ is a deterministic constant field. In particular, in $d\ge2$ there is **no** nonconstant $O(d)$-invariant reflection-positive measure with finite continuous covariance and clustering, Gaussian or non-Gaussian. This covers arbitrary interacting/bounded/non-Gaussian fields with continuous covariance. The centered case is the synthesis of the archived Gaussian covariance-consequence lemma and the archived radial Gaussian obstruction (see §5); the non-centered reduction and the formulation for all measures are given here.

2. **An explicit non-Gaussian $O(d)$-invariant reflection-positive measure with clustering and no mass gap (Theorem 2).** The finite-variance obstruction is sharp: in $d\ge2$ non-Gaussian examples necessarily have infinite coincidence variance. Let $\nu$ be the uniform probability measure on $(0,1)$ and, for $\lambda>0$, let $\gamma_\lambda$ be the centered Gaussian measure on $\mathcal S'(\mathbb R^d)$ with covariance Fourier symbol $(|p|^2+\lambda)^{-1}$. Let
   $$
   \mu_\nu:=\int_0^1\gamma_\lambda\,d\lambda
   \tag{0.3}
   $$
   (the Kolmogorov cylinder measure whose characteristic functional on finite linear combinations is the integral of the Gaussian ones). Then:
   * (a) $\mu_\nu$ is translation- and $O(d)$-invariant;
   * (b) $\mu_\nu$ is reflection positive in every affine hyperplane;
   * (c) all truncated Schwinger functions of $\mu_\nu$ cluster in every direction, and hence the moments satisfy the OS cluster property;
   * (d) $\mu_\nu$ is non-Gaussian: for every nonzero real $f\in\mathcal S(\mathbb R^d)$,
     $$
     \kappa_4^{\mu_\nu}\bigl(\varphi(f),\varphi(f),\varphi(f),\varphi(f)\bigr)
     =3\,\mathrm{Var}_{[0,1]}\!\bigl(V_\lambda(f)\bigr)>0,
     \qquad
     V_\lambda(f):=\int_{\mathbb R^d}\frac{|\widehat f(p)|^2}{|p|^2+\lambda}\,\frac{dp}{(2\pi)^d};
     \tag{0.4}
     $$
   * (e) its two-point function equals that of the Gaussian generalized free field with Källén–Lehmann density $\mathbf 1_{(0,1)}(\lambda)d\lambda$, and its spatial-smearing covariance decays slower than every exponential: the OS Hamiltonian has **no mass gap**;
   * (f) in $d=3$ and $d=2$ the covariance has the explicit closed forms
     $$
     C_\nu^{(3)}(r)=\frac{1-(1+r)e^{-r}}{2\pi r^3},\qquad
     C_\nu^{(2)}(r)=\frac{1-rK_1(r)}{\pi r^2},
     \tag{0.5}
     $$
     with Fourier symbol $g(p)=\int_0^1\frac{d\lambda}{|p|^2+\lambda}
     =\log\!\bigl(1+|p|^{-2}\bigr)$. Both are UV-singular at $r=0$ (infinite coincidence variance): $C_\nu^{(3)}(r)=\frac1{4\pi r}+O(1)$ and $C_\nu^{(2)}(r)=-\frac1{2\pi}\log r+O(1)$.

3. **Interpretation for QFT10.** In $d\ge2$, an $O(d)$-invariant reflection-positive clustering measure is either the trivial constant field (if its second moment is finite and continuous) or necessarily distribution-valued with infinite coincidence variance (if nonconstant). The measure (0.3) shows that in the infinite-variance class non-Gaussian examples exist in every $d\ge2$, with full continuous $O(d)$ invariance, clustering and no mass gap. Thus the remaining QFT10 question has a complete dichotomy: non-Gaussianity is possible, but only at the price of infinite coincidence variance; it is impossible in the finite-variance/bounded covariance class, where no interacting or non-Gaussian completion can evade the archived radial obstruction.

---

## 1. Setting, conventions and basic definitions

### 1.1 Fields, covariance and Fourier transform

For $f\in\mathcal S(\mathbb R^d)$ write $\varphi(f)=\langle\varphi,f\rangle$ for the evaluation of a distribution $\varphi\in\mathcal S'(\mathbb R^d)$, and use the Fourier convention
$$
\widehat f(p)=\int_{\mathbb R^d}e^{-ip\cdot x}f(x)\,dx,\qquad
f(x)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ip\cdot x}\widehat f(p)\,dp .
\tag{1.1}
$$
A measure $\mu$ on the cylinder $\sigma$-algebra of $\mathcal S'(\mathbb R^d)$ is **translation invariant** if $\varphi(f(\cdot-a))\stackrel{d}{=}\varphi(f)$ for all $a\in\mathbb R^d$, and **$O(d)$-invariant** if $\varphi(f\circ R)\stackrel{d}{=}\varphi(f)$ for all $R\in O(d)$. Let $\theta$ be the reflection $\theta(t,x')=(-t,x')$ in the coordinate hyperplane $x_1=0$, $x=(t,x')\in\mathbb R\times\mathbb R^{d-1}$.

### 1.2 Reflection positivity and the covariance form

For real $f$ supported in the half-space $\{x_1>0\}$ we have $\theta f(x)=f(\theta x)$ supported in $\{x_1<0\}$. Reflection positivity in the hyperplane $x_1=0$ means
$$
\int \bigl(\Theta F\bigr)\,F\,d\mu\ge0
\tag{1.2}
$$
for every bounded cylinder function $F$ of fields smeared with test functions supported in $\{x_1\ge0\}$, where $\Theta F(\varphi)=F(\theta_*\varphi)$ and $(\theta_*\varphi)(f)=\varphi(f\circ\theta)$; equivalently $(\Theta F)(\varphi)$ is obtained by replacing every half-space field by its reflected field. Applying (1.2) to the linear function $F(\varphi)=\varphi(f)$ gives, for all real $f\in C_c^\infty(\{x_1>0\})$,
$$
0\le \int \varphi(\theta f)\varphi(f)\,d\mu(\varphi)
=\iint f(x)f(y)\,
\mathbb E_\mu[\varphi(\theta x)\varphi(y)]\,dx\,dy .
\tag{1.3}
$$
If the second moment is described by a continuous covariance function, (1.3) becomes the covariance positivity condition used below; no Gaussian assumption is made anywhere in this implication.

### 1.3 Finite moments, covariance and clustering

We say $\mu$ has a **finite continuous covariance** if there exists a bounded continuous function $M:\mathbb R^d\to\mathbb R$ with $M(0)<\infty$ such that (0.1) holds for all $f,g\in\mathcal S(\mathbb R^d)$. By translation and $O(d)$ invariance, $M(x-y)=M(|x-y|)$ is radial and even. The one-point function is translation invariant; since a translation-invariant distribution is a constant multiple of Lebesgue measure,
$$
\int\varphi(f)\,d\mu(\varphi)=m\int_{\mathbb R^d}f(x)\,dx
\qquad (f\in\mathcal S(\mathbb R^d))
\tag{1.4}
$$
for a unique $m\in\mathbb R$. The centered covariance is
$$
C(z):=M(z)-m^2,\qquad z\in\mathbb R^d .
\tag{1.5}
$$
The **two-point cluster property** is
$$
\iint f(x)g(y)\,M(x-y-a)\,dx\,dy\ \longrightarrow\
\Bigl(m\int f\Bigr)\Bigl(m\int g\Bigr)
\qquad(|a|\to\infty)
\tag{1.6}
$$
for all $f,g\in\mathcal S(\mathbb R^d)$; equivalently $C(z)\to0$ as $|z|\to\infty$ (proved below). The full OS cluster property for all Schwinger functions is stronger and is verified separately for the example of §3.

### 1.4 Stieltjes functions

A nonnegative function $h:(0,\infty)\to[0,\infty)$ is a **Stieltjes function** if
$$
h(s)=a+\int_{[0,\infty)}\frac{\mu(d\lambda)}{s+\lambda},
\qquad s>0,
\tag{1.7}
$$
for some $a\ge0$ and a positive Borel measure $\mu$ on $[0,\infty)$. The class is closed under pointwise convergence on $(0,\infty)$ (Widder). In particular, if $h$ is Stieltjes and nonzero, then for every $R>0$ with $\mu([0,R])>0$ one has $h(s)\ge c_R/s$ for all sufficiently large $s$.

---

## 2. Finite-variance rigidity in $d\ge2$

### Lemma 1 (ray representation from reflection positivity)

Let $d\ge1$ and let $\mu$ be as in §1.3 with finite continuous covariance $M(z)$, and suppose $\mu$ is reflection positive in $x_1=0$. Write $M_{\rm ray}(u):=M(u e_1)$ for $u\ge0$. Then there exists a finite positive Borel measure $\nu_M$ on $[0,\infty)$ such that
$$
M_{\rm ray}(u)=\int_{[0,\infty)}e^{-u\lambda}\,\nu_M(d\lambda)
\qquad(u\ge0),
\qquad
\nu_M([0,\infty))=M(0).
\tag{2.1}
$$
Moreover, if (1.6) holds and $m$ is given by (1.4), then
$$
\nu_M(\{0\})=m^2,\qquad
C(z)=\int_{(0,\infty)}e^{-\lambda|z|}\,\nu(d\lambda)
\quad\text{for all }z\in\mathbb R^d,
\tag{2.2}
$$
where $\nu:=\nu_M|_{(0,\infty)}$ is finite with total mass $\nu((0,\infty))=C(0)$.

*Proof.* Let $\alpha\in C_c^\infty((0,\infty))$ be real and let $\eta_\varepsilon\in C_c^\infty(\mathbb R^{d-1})$ be a nonnegative approximate identity with $\int\eta_\varepsilon=1$ and support of diameter $O(\varepsilon)$. Put
$$
f_\varepsilon(t,x'):=\alpha(t)\eta_\varepsilon(x'),\qquad t=x_1,\ x'\in\mathbb R^{d-1}.
$$
Then $f_\varepsilon$ is supported in $\{t>0\}$. By reflection positivity applied to $F(\varphi)=\varphi(f_\varepsilon)$ and (1.3),
$$
0\le \iint_{\mathbb R^{d}\times\mathbb R^d} f_\varepsilon(x)f_\varepsilon(y)\,M(x-\theta y)\,dx\,dy
=\iint_0^\infty\!\!\int_0^\infty \alpha(t)\alpha(s)
\Bigl[\iint \eta_\varepsilon(x')\eta_\varepsilon(y')\,M(t+s,x'-y')\,dx'dy'\Bigr]\,dt\,ds.
$$
On the support of $\alpha$ we have $t+s\ge2\delta>0$ for some $\delta>0$. Since $M$ is continuous (indeed uniformly continuous: $M(z)$ is a continuous positive-definite function because $M(z)=\mathbb E[\varphi(0)\varphi(z)]$, so $|M(z)-M(z')|\le\sqrt{2M(0)(M(0)-M(z-z'))}$), dominated convergence as $\varepsilon\downarrow0$ gives
$$
\iint_{(0,\infty)^2}\alpha(t)\alpha(s)\,M_{\rm ray}(t+s)\,dt\,ds\ge0
\qquad\text{for all }\alpha\in C_c^\infty((0,\infty)).
\tag{2.3}
$$
Thus the Hankel kernel $(t,s)\mapsto M_{\rm ray}(t+s)$ is positive semidefinite on $(0,\infty)^2$. Since $M_{\rm ray}$ is continuous on $[0,\infty)$ with finite $M_{\rm ray}(0)=M(0)$, Bernstein–Widder gives a finite positive measure $\nu_M$ on $[0,\infty)$ with (2.1). Continuity of $M$ at $0$ and monotone convergence give $\nu_M([0,\infty))=\lim_{u\downarrow0}M_{\rm ray}(u)=M(0)$.

Because $M$ is radial, $M(z)=M_{\rm ray}(|z|)$ for all $z\in\mathbb R^d$, so
$$
M(z)=\int_{[0,\infty)}e^{-\lambda|z|}\,\nu_M(d\lambda)
\qquad(z\in\mathbb R^d).
\tag{2.4}
$$
We now identify the atom at $\lambda=0$. Uniform continuity of $M$ and (1.6) imply $M(a e_1)\to m^2$ as $a\to\infty$: indeed, choosing $\psi_\varepsilon\ge0$ with $\int\psi_\varepsilon=1$ supported in a ball of radius $\varepsilon$, two-point clustering gives for every fixed $\varepsilon$
$$
\iint\psi_\varepsilon(x)\psi_\varepsilon(y)M(x-y-ae_1)\,dx\,dy\longrightarrow
m^2\Bigl(\int\psi_\varepsilon\Bigr)^2=m^2 ,
$$
while the left side differs from $M(ae_1)$ by at most $\sup_{|h|\le2\varepsilon}|M(h)-M(0)|$ uniformly in $a$. Letting $\varepsilon\downarrow0$ yields $M(ae_1)\to m^2$. On the other hand (2.1) and dominated convergence give $M_{\rm ray}(u)\to\nu_M(\{0\})$ as $u\to\infty$. Hence $\nu_M(\{0\})=m^2$. Subtracting $m^2$ from (2.4) gives (2.2). $\square$

**Remark 2.1.** In (2.2) the measure $\nu$ is supported on $(0,\infty)$; in particular it contains no zero-mass atom because of clustering. For $C\equiv0$ one has $\nu=0$; this is the deterministic constant case.

### Lemma 2 (slice–Stieltjes criterion for general reflection-positive measures)

Let $d\ge2$ and let $\mu$ satisfy the hypotheses of Lemma 1. Assume that the centered covariance $C$ has a radial $L^1$ Fourier transform:
$$
C(z)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ip\cdot z}g(p)\,dp,\qquad
g(p)=h(|p|^2)\ge0,\quad g\in L^1(\mathbb R^d),
\tag{2.5}
$$
where $h$ is continuous on $(0,\infty)$. Suppose that $\mu$ is reflection positive in $x_1=0$. Then $h$ is a Stieltjes function on $(0,\infty)$.

*Proof.* Since $\mu$ is reflection positive, for every real $f\in C_c^\infty(\{x_1>0\})$ we have from (1.3)
$$
0\le\int\varphi(\theta f)\varphi(f)\,d\mu
=Q_M(f):=\iint f(x)f(y)\,M(x-\theta y)\,dx\,dy .
\tag{2.6}
$$
If we choose $f$ with $\int_{\mathbb R^d}f=0$, then the constant part $m^2$ of $M$ contributes $m^2(\int f)^2=0$ and hence
$$
Q_C(f):=\iint f(x)f(y)\,C(x-\theta y)\,dx\,dy\ge0
\qquad\text{whenever }f\text{ is real, supported in }\{x_1>0\},\ \int f=0.
\tag{2.7}
$$
Take $f(t,x')=\alpha(t)\beta(x')$ with real $\alpha\in C_c^\infty((0,\infty))$, real $\beta\in C_c^\infty(\mathbb R^{d-1})$ satisfying $\int\beta=0$, and write $\widehat\beta(k)=\int e^{-ik\cdot x'}\beta(x')dx'$. Inserting (2.5) into $Q_C$ and integrating in $t,s,x',y'$ gives
$$
Q_C(f)=\int_{\mathbb R^{d-1}}\frac{dk}{(2\pi)^{d-1}}\,|\widehat\beta(k)|^2
\int_0^\infty\!\!\int_0^\infty \alpha(t)\alpha(s)\,H_k(t+s)\,dt\,ds,
\tag{2.8}
$$
where, for $k\in\mathbb R^{d-1}$,
$$
g_k(p_1):=h(p_1^2+|k|^2),\qquad
H_k(u):=\frac1{2\pi}\int_{\mathbb R}e^{ip_1u}g_k(p_1)\,dp_1 .
\tag{2.9}
$$
Here $g_k\in L^1(\mathbb R)$ for a.e. $k$ by Fubini, so $H_k$ is bounded, continuous and even. Because $\beta$ is arbitrary real with $\widehat\beta(0)=\int\beta=0$, we may concentrate $|\widehat\beta(k)|^2$ in an arbitrarily small neighbourhood of any prescribed $k_0\ne0$ while keeping $\widehat\beta(0)=0$ (take a real even Schwartz function $B(k)$ vanishing at $k=0$ and concentrated near $\pm k_0$, and let $\beta$ be the inverse Fourier transform of $B$). From (2.7)–(2.8) it follows that for a.e. $k\in\mathbb R^{d-1}\setminus\{0\}$,
$$
\int_0^\infty\!\!\int_0^\infty \alpha(t)\alpha(s)\,H_k(t+s)\,dt\,ds\ge0
\qquad\text{for all }\alpha\in C_c^\infty((0,\infty)).
\tag{2.10}
$$
For such $k$, $H_k$ is even, continuous and bounded with $H_k(t+s)$ positive semidefinite on $(0,\infty)^2$. By Bernstein–Widder, $H_k(u)=\int_0^\infty e^{-u\lambda}\nu_k(d\lambda)$ for a finite positive measure $\nu_k$ on $[0,\infty)$. Fourier inversion gives
$$
h(p_1^2+|k|^2)=\int_{\mathbb R}e^{-ip_1u}H_k(u)\,du
=\int_{[0,\infty)}\frac{2\lambda}{p_1^2+\lambda^2}\,\nu_k(d\lambda)
=\int_{[0,\infty)}\frac{\mu_k(da)}{p_1^2+a},
\tag{2.11}
$$
where $\mu_k$ is the image of $2\lambda\,\nu_k(d\lambda)$ under $\lambda\mapsto\lambda^2$. Thus
$$
z\longmapsto h(z+|k|^2)\quad\text{is a Stieltjes function on }(0,\infty)
\quad\text{for a.e. }k\ne0.
\tag{2.12}
$$
Choose a sequence $k_n\to0$ with $k_n\ne0$ outside the null set of (2.12). For every $z>0$, continuity of $h$ on $(0,\infty)$ gives $h(z+|k_n|^2)\to h(z)$. Since the Stieltjes class is closed under pointwise convergence on $(0,\infty)$ (Widder), $h$ is Stieltjes. $\square$

### Theorem 1 (finite-variance rigidity in $d\ge2$)

Let $d\ge2$ and let $\mu$ be a probability measure on the cylinder $\sigma$-algebra of $\mathcal S'(\mathbb R^d)$ which is translation- and $O(d)$-invariant, reflection positive in the coordinate hyperplane $x_1=0$, has a finite continuous covariance in the sense of (0.1) with $M(0)<\infty$, and satisfies the two-point cluster property (1.6). Then there is $m\in\mathbb R$ such that
$$
\mu=\delta_{\varphi\equiv m},\qquad\text{equivalently}\qquad
\varphi(f)=m\int_{\mathbb R^d}f(x)\,dx\quad\mu\text{-a.s. for all }f\in\mathcal S(\mathbb R^d).
\tag{2.13}
$$
In particular, if $\mu$ is centered (or field-parity invariant), then $\mu=\delta_0$; there is no nonzero centered $O(d)$-invariant reflection-positive measure with finite continuous covariance and clustering in $d\ge2$.

*Proof.* By Lemma 1 and (1.6), the centered covariance has the representation
$$
C(z)=\int_{(0,\infty)}e^{-\lambda|z|}\,\nu(d\lambda),\qquad
\nu((0,\infty))=C(0)<\infty .
\tag{2.14}
$$
For each $\lambda>0$, the function $e^{-\lambda|x|}$ is in $L^1(\mathbb R^d)$ with Fourier transform
$$
\widehat{e^{-\lambda|\cdot|}}(p)
=c_d\,\frac{\lambda}{(\lambda^2+|p|^2)^{(d+1)/2}},
\qquad
c_d:=2^d\pi^{(d-1)/2}\Gamma\!\Bigl(\frac{d+1}{2}\Bigr),
\tag{2.15}
$$
which satisfies $\int_{\mathbb R^d}\widehat{e^{-\lambda|\cdot|}}(p)\,dp=(2\pi)^d$. Therefore, by Tonelli,
$$
g(p):=c_d\int_{(0,\infty)}\frac{\lambda}{(\lambda^2+|p|^2)^{(d+1)/2}}\,\nu(d\lambda)\ge0,
\qquad
\int_{\mathbb R^d}g(p)\,dp=(2\pi)^d\nu((0,\infty))=(2\pi)^d C(0)<\infty .
\tag{2.16}
$$
Moreover $g\in L^\infty$ away from $p=0$ and $g$ is the Fourier transform of $C$; Fourier inversion gives (2.5) with $h(s):=g(\sqrt s)$ continuous on $(0,\infty)$ (for fixed $s>0$, dominated convergence applies: the integrand is $O(\lambda)$ as $\lambda\downarrow0$ and $O(\lambda^{-d})$ as $\lambda\to\infty$ with $\nu$ finite and $d\ge2$).

If $C\equiv0$ (equivalently $g\equiv0$), then $\int\varphi(f)^2\,d\mu=(\int f\,d\mu)^2$ for every $f\in\mathcal S$, so $\varphi(f)=m\int f$ $\mu$-a.s. for every $f\in\mathcal S$ and by a countable dense set $\mu=\delta_{\varphi\equiv m}$.

Assume now $C\not\equiv0$, so $h\not\equiv0$. By Lemma 2, $h$ is a Stieltjes function: $h(s)=a+\int_{[0,\infty)}(s+\lambda)^{-1}\mu_1(d\lambda)$ with $a\ge0$.
* If $a>0$, then $h(s)\ge a$ on $(0,\infty)$, so $\int_{|p|\le\Lambda}g(p)\,dp\ge a\,|\{|p|\le\Lambda\}|\to\infty$, contradicting $g\in L^1(\mathbb R^d)$. Hence $a=0$.
* If $\mu_1(\{0\})>0$, then $h(s)\ge\mu_1(\{0\})/s$, so for $\Lambda>1$
  $$
  \int_{1\le|p|\le\Lambda}g(p)\,dp
  \ge \mu_1(\{0\})\,\sigma_{d-1}\int_1^\Lambda r^{d-3}\,dr\longrightarrow\infty
  \qquad(d\ge2),
  $$
  again contradicting $g\in L^1$. Hence $\mu_1(\{0\})=0$.
* Since $h\not\equiv0$, choose $R>0$ with $\mu_1([0,R])=:\eta>0$. Then for $s\ge R$,
  $$
  h(s)\ge\int_{[0,R]}\frac{\mu_1(d\lambda)}{s+\lambda}\ge\frac{\eta}{s+R}\ge\frac{\eta}{2s}.
  $$
  Therefore
  $$
  \int_{\sqrt{2R}\le|p|\le\Lambda}g(p)\,dp
  \ge \frac{\eta\,\sigma_{d-1}}2\int_{\sqrt{2R}}^\Lambda r^{d-3}\,dr .
  $$
  For $d=2$ this is $\frac{\eta}{2}\cdot 2\pi\log(\Lambda/\sqrt{2R})+O(1)$, and for $d>2$ it is $\frac{\eta\sigma_{d-1}}{2(d-2)}(\Lambda^{d-2}-(2R)^{(d-2)/2})$, which diverges as $\Lambda\to\infty$. This contradicts $g\in L^1(\mathbb R^d)$ and proves $C\equiv0$.

Hence $\mu=\delta_{\varphi\equiv m}$ as claimed. $\square$

**Corollary 1.1 (bounded/non-Gaussian/interacting fields).** Let $\varphi(x)$ be a bounded continuous stationary $O(d)$-invariant random field, in $d\ge2$, with continuous covariance $M(x-y)=\mathbb E[\varphi(x)\varphi(y)]$, and suppose its law is reflection positive in $x_1=0$ and clusters. Then $\varphi$ is deterministic. In particular, there is no bounded non-Gaussian $O(d)$-invariant reflection-positive counterexample with clustering and infinite correlation length; the archived $B_3$-symmetric bounded counterexample (`smy4nezdq/m4`) cannot be promoted to full continuous $O(d)$ invariance.

*Proof.* A bounded continuous field has $M(0)=\mathbb E|\varphi(0)|^2<\infty$; its covariance is continuous by dominated convergence and translation invariance. Apply Theorem 1. $\square$

---

## 3. Explicit non-Gaussian $O(d)$-invariant measure: mass mixture

### 3.1 Construction

Let $d\ge2$ and let $\nu$ be the uniform probability measure on $(0,1)$. For $\lambda>0$ let $\gamma_\lambda$ be the centered Gaussian cylinder measure on $\mathcal S'(\mathbb R^d)$ with covariance
$$
C_\lambda(f,g):=\int_{\mathbb R^d}\frac{\widehat f(p)\overline{\widehat g(p)}}{|p|^2+\lambda}\,\frac{dp}{(2\pi)^d},
\qquad f,g\in\mathcal S(\mathbb R^d),
\tag{3.1}
$$
i.e. the massive Euclidean free field of mass $\sqrt\lambda$ with Fourier symbol $(|p|^2+\lambda)^{-1}$. For $n\ge1$ and $f_1,\ldots,f_n\in\mathcal S(\mathbb R^d)$ define
$$
Z_{f_1,\ldots,f_n}(t_1,\ldots,t_n)
:=\int_0^1\exp\!\Bigl(-\frac12\sum_{j,k=1}^n t_jt_k\,C_\lambda(f_j,f_k)\Bigr)\,d\lambda,
\qquad t\in\mathbb R^n.
\tag{3.2}
$$
Each integrand is the characteristic function of the centered Gaussian vector $(\varphi(f_1),\ldots,\varphi(f_n))$ under $\gamma_\lambda$, hence $Z$ is continuous and positive definite in $t$ (a mixture of positive-definite functions). The finite-dimensional distributions defined by (3.2) are consistent (they come from the probability mixture $\int_0^1\gamma_\lambda\,d\lambda$ at the finite-dimensional level), so Kolmogorov's theorem yields a probability measure $\mu_\nu$ on the cylinder $\sigma$-algebra of $\mathcal S'(\mathbb R^d)$ with these finite-dimensional characteristic functions. We call $\mu_\nu$ the **uniform mass mixture** of massive free fields.

### 3.2 The massive Gaussian factors are reflection positive

**Lemma 3.** For every $\lambda>0$, the Gaussian measure $\gamma_\lambda$ is reflection positive in $x_1=0$ (and, by $O(d)$ invariance, in every hyperplane through the origin).

*Proof.* Since $\gamma_\lambda$ is centered Gaussian, reflection positivity is equivalent to positivity of the covariance reflection form on half-space test functions (the Gaussian OS criterion; for completeness, one proves it by expanding $F$ in Gaussian chaoses: if the operator $A$ with kernel $C_\lambda(x-\theta y)$ on half-space test functions is positive, then each $n$-th chaos contributes a positive $n$-fold tensor pairing). Let us compute this form. For real $f(t,x')=\alpha(t)\beta(x')$ with $\alpha\in C_c^\infty((0,\infty))$, $\beta\in C_c^\infty(\mathbb R^{d-1})$, Fourier transformation in $x'$ gives
$$
Q_{C_\lambda}(f)
=\int_{\mathbb R^{d-1}}\frac{dk}{(2\pi)^{d-1}}|\widehat\beta(k)|^2
\int_0^\infty\!\!\int_0^\infty \alpha(t)\alpha(s)\,H^{(\lambda)}_k(t+s)\,dt\,ds,
\tag{3.3}
$$
where
$$
H^{(\lambda)}_k(u)=\frac1{2\pi}\int_{\mathbb R}\frac{e^{ip_1u}}{p_1^2+|k|^2+\lambda}\,dp_1
=\frac{e^{-\sqrt{|k|^2+\lambda}\,|u|}}{2\sqrt{|k|^2+\lambda}} .
\tag{3.4}
$$
Consequently
$$
\int_0^\infty\!\!\int_0^\infty\alpha(t)\alpha(s)H^{(\lambda)}_k(t+s)\,dt\,ds
=\frac{1}{2\sqrt{|k|^2+\lambda}}
\left|\int_0^\infty\alpha(t)e^{-t\sqrt{|k|^2+\lambda}}\,dt\right|^2\ge0 .
\tag{3.5}
$$
Thus $Q_{C_\lambda}(f)\ge0$ on products; since finite sums of products are dense in $C_c^\infty(\{x_1>0\})$ in the topology relevant for the smooth kernel on compact supports (on a compact subset of $\{t\ge\delta\}$ the kernel $C_\lambda(x-\theta y)$ is smooth and bounded because $t+s\ge2\delta>0$), $Q_{C_\lambda}\ge0$ for all real half-space test functions. The Gaussian OS criterion gives reflection positivity of $\gamma_\lambda$. $\square$

### 3.3 Properties of the mixture

**Proposition 4 (basic properties of $\mu_\nu$).**
1. **Euclidean invariance.** $\mu_\nu$ is translation- and $O(d)$-invariant.
2. **Reflection positivity.** $\mu_\nu$ is reflection positive in every affine hyperplane.
3. **Moments and cumulants.** For all $n$ and $f_1,\ldots,f_n\in\mathcal S(\mathbb R^d)$ all moments are finite. For every nonzero real $f\in\mathcal S(\mathbb R^d)$,
   $$
   \int\varphi(f)^2\,d\mu_\nu=\int_0^1 V_\lambda(f)\,d\lambda,\qquad
   \int\varphi(f)^4\,d\mu_\nu=3\int_0^1 V_\lambda(f)^2\,d\lambda,
   \tag{3.6}
   $$
   and
   $$
   \kappa_4^{\mu_\nu}(\varphi(f),\varphi(f),\varphi(f),\varphi(f))
   =3\left(\int_0^1 V_\lambda(f)^2\,d\lambda-\Bigl(\int_0^1 V_\lambda(f)\,d\lambda\Bigr)^2\right)>0 .
   \tag{3.7}
   $$
   Hence $\mu_\nu$ is non-Gaussian.
4. **Clustering.** For all $n,m\ge0$ and $f_i,g_j\in\mathcal S(\mathbb R^d)$, with $\tau_a g(x):=g(x-a)$,
   $$
   S^{\mu_\nu}_{n+m}(f_1,\ldots,f_n,\tau_a g_1,\ldots,\tau_a g_m)
   \longrightarrow S^{\mu_\nu}_n(f_1,\ldots,f_n)\,S^{\mu_\nu}_m(g_1,\ldots,g_m)
   \qquad(|a|\to\infty).
   \tag{3.8}
   $$
   Equivalently, every truncated Schwinger function tends to $0$ when one argument is translated to infinity.
5. **Two-point function.** For $f,g\in\mathcal S(\mathbb R^d)$,
   $$
   \int\varphi(f)\varphi(g)\,d\mu_\nu
   =\int_0^1 C_\lambda(f,g)\,d\lambda
   =\int_{\mathbb R^d}\frac{\widehat f(p)\overline{\widehat g(p)}}{(2\pi)^d}
     \left(\int_0^1\frac{d\lambda}{|p|^2+\lambda}\right)dp
   =\int_{\mathbb R^d}\frac{\widehat f(p)\overline{\widehat g(p)}}{(2\pi)^d}
     \log\!\Bigl(1+\frac1{|p|^2}\Bigr)\,dp ,
   \tag{3.9}
   $$
   i.e. the same two-point function as the Gaussian generalized free field with Källén–Lehmann density $\mathbf 1_{(0,1)}(\lambda)d\lambda$.

*Proof.*
(1) For every Euclidean isometry $U$ (translation or rotation), $\widehat{f\circ U}(p)=e^{-ip\cdot a}\widehat f(R^{-1}p)$ and changing variables in (3.1) shows $C_\lambda(f\circ U,g\circ U)=C_\lambda(f,g)$. Hence every finite-dimensional law (3.2) is invariant, so the cylinder measure is invariant.

(2) For each $\lambda>0$, $\gamma_\lambda$ is reflection positive in the coordinate hyperplane by Lemma 3. Reflection positivity (1.2) is a linear inequality in the measure, so it passes to the mixture $\mu_\nu=\int_0^1\gamma_\lambda d\lambda$:
$$
\int (\Theta F)F\,d\mu_\nu=\int_0^1\left(\int(\Theta F)F\,d\gamma_\lambda\right)d\lambda\ge0 .
$$
Translation invariance upgrades reflection positivity in $x_1=0$ to every affine hyperplane $x_1=c$ (conjugate by translation), and $O(d)$-invariance to every orientation.

(3) Conditionally on $\lambda$, $\varphi(f)$ is $N(0,V_\lambda(f))$. Hence the second and fourth moments are the integrals in (3.6). The determinant of the $2\times2$ covariance matrix is positive; the inequality in (3.7) is the strict decrease of $\lambda\mapsto V_\lambda(f)$: for $f\not\equiv0$,
$$
\frac{d}{d\lambda}V_\lambda(f)=-\int_{\mathbb R^d}\frac{|\widehat f(p)|^2}{(|p|^2+\lambda)^2}\,\frac{dp}{(2\pi)^d}<0,
\qquad \lambda>0 .
\tag{3.10}
$$
Thus $V_\lambda(f)$ is not $\nu$-a.e. constant and the variance in (3.7) is strictly positive. A Gaussian variable would have $\kappa_4=0$, so $\mu_\nu$ is not Gaussian.

(4) We first record uniform bounds. For every $f\in\mathcal S(\mathbb R^d)$ there is $B_f<\infty$ such that for all $0<\lambda\le1$,
$$
V_\lambda(f)=\int_{\mathbb R^d}\frac{|\widehat f(p)|^2}{|p|^2+\lambda}\,\frac{dp}{(2\pi)^d}
\le B_f\,\Bigl(1+\log\frac1\lambda\Bigr).
\tag{3.11}
$$
Indeed, split the $p$-integral into $|p|\le1$ and $|p|\ge1$. The region $|p|\ge1$ is bounded uniformly by $\int_{|p|\ge1}|\widehat f|^2/|p|^2<\infty$. On $|p|\le1$, use $|\widehat f(p)|^2\le C_f$ and, in polar coordinates,
$$
\int_{|p|\le1}\frac{dp}{|p|^2+\lambda}
=\sigma_{d-1}\int_0^1\frac{r^{d-1}}{r^2+\lambda}\,dr
\le C_d\Bigl(1+\log\frac1\lambda\Bigr)
\qquad(d\ge2),
$$
with the log term only for $d=2$ (for $d\ge3$ the integral stays bounded). Similarly, for all $f,g\in\mathcal S$,
$$
|C_\lambda(f,g)|\le \sqrt{V_\lambda(f)V_\lambda(g)}
\le B_{f,g}\Bigl(1+\log\frac1\lambda\Bigr).
\tag{3.12}
$$
The function $t\mapsto\log(1/t)$ is integrable on $(0,1)$ together with all its powers: $\int_0^1(-\log\lambda)^k d\lambda=k!<\infty$.

Write $V_{ij}(\lambda):=C_\lambda(f_i,f_j)$. The joint cumulant of order $n$ of $(\varphi(f_1),\ldots,\varphi(f_n))$ is a derivative at $t=0$ of
$$
K(t):=\log\int_0^1 \exp\!\Bigl(-\frac12\sum_{j,k}t_jt_k V_{jk}(\lambda)\Bigr)\,d\lambda .
\tag{3.13}
$$
By the chain rule (Faà di Bruno) it is a finite sum of products of derivatives of the analytic function $\log$ composed with derivatives of the integral; every resulting monomial contains at least one factor
$$
\int_0^1 V_{1j}(a,\lambda)\,P(\lambda)\,d\lambda
\quad\text{or}\quad
\int_0^1 V_{1j}(a,\lambda)\,d\lambda,
\tag{3.14}
$$
where $a$ denotes the translation of $f_1$, $j\ge2$, and $P(\lambda)$ is a finite product of factors bounded by $C(1+\log1/\lambda)$. All terms without a factor involving index $1$ stay bounded as $|a|\to\infty$. Now for fixed $\lambda>0$,
$$
V_{1j}(a,\lambda)
=\int_{\mathbb R^d}\frac{\widehat f_1(p)\overline{\widehat f_j(p)}}{|p|^2+\lambda}e^{iap_1}\,\frac{dp}{(2\pi)^d}
\longrightarrow0\qquad(|a|\to\infty)
\tag{3.15}
$$
by the Riemann–Lebesgue lemma, because $p\mapsto\widehat f_1(p)\overline{\widehat f_j(p)}/(|p|^2+\lambda)$ is in $L^1(\mathbb R^d)$. Together with the uniform majorant (3.12) and the integrability of powers of $\log(1/\lambda)$, dominated convergence shows that every term in (3.14) tends to $0$ as $|a|\to\infty$. Hence every truncated Schwinger function tends to $0$ when one argument is translated to infinity. Expanding moments in terms of cumulants gives (3.8).

(5) This is immediate from (3.2): differentiating once at $t=0$ in two directions gives $\int_0^1 C_\lambda(f,g)\,d\lambda$, and $\int_0^1(|p|^2+\lambda)^{-1}d\lambda=\log((|p|^2+1)/|p|^2)$. $\square$

### 3.4 Explicit covariances in $d=3$ and $d=2$

For $\lambda>0$ the massive Green function of $-\Delta+\lambda$ in $\mathbb R^3$ is
$$
C_\lambda^{(3)}(r)=\frac{e^{-\sqrt\lambda\,r}}{4\pi r},
\qquad r=|x|>0,
\tag{3.16}
$$
whose Fourier transform is $(|p|^2+\lambda)^{-1}$. Integrating $\lambda$ over $(0,1)$ and substituting $\lambda=u^2$,
$$
C_\nu^{(3)}(r)=\int_0^1\frac{e^{-\sqrt\lambda\,r}}{4\pi r}\,d\lambda
=\frac1{4\pi r}\int_0^1 2u\,e^{-ur}\,du
=\frac{1-(1+r)e^{-r}}{2\pi r^3}.
\tag{3.17}
$$
In $d=2$, $C_\lambda^{(2)}(r)=K_0(\sqrt\lambda\,r)/(2\pi)$ for $r>0$, where $K_0$ is the modified Bessel function of the second kind. With $t=\sqrt\lambda\,r$ and the identity $\frac{d}{dr}[1-rK_1(r)]=rK_0(r)$ one gets
$$
C_\nu^{(2)}(r)=\frac1{2\pi}\int_0^1K_0(\sqrt\lambda\,r)\,d\lambda
=\frac1{\pi r^2}\int_0^r tK_0(t)\,dt
=\frac{1-rK_1(r)}{\pi r^2}.
\tag{3.18}
$$
As $r\downarrow0$:
$$
C_\nu^{(3)}(r)=\frac1{4\pi r}-\frac1{6\pi}+O(r),\qquad
C_\nu^{(2)}(r)=-\frac1{2\pi}\log r+O(1),
\tag{3.19}
$$
so in both dimensions $C_\nu(0)=+\infty$: the field has infinite coincidence variance and is a genuine distribution (not a continuous finite-variance field). As $r\to\infty$:
$$
C_\nu^{(3)}(r)=\frac1{2\pi r^3}+O\!\Bigl(\frac{e^{-r}}{r^2}\Bigr),\qquad
C_\nu^{(2)}(r)=\frac1{\pi r^2}+O\!\Bigl(\frac{e^{-r}}{r^{3/2}}\Bigr),
\tag{3.20}
$$
so the two-point function clusters polynomially.

### 3.5 No mass gap

We use the standard Osterwalder–Schrader reconstruction for a measure satisfying OS0–OS4. For the present mixture, OS1 (Euclidean invariance), OS2 (reflection positivity), OS3 (permutation symmetry of moments) hold by Proposition 4. OS4 (clustering) holds by Proposition 4(4). OS0 (regularity/growth) follows from the uniform moment bounds (3.11) and the Gaussian moment formula: every $n$-point function is a finite sum of products of quantities $V_\lambda(f_i,f_j)$ integrated over $\lambda\in(0,1)$, each bounded by $C\prod(1+\log(1/\lambda))$, and the integrals of all powers of $\log(1/\lambda)$ are finite. More explicitly, for real $f$ the one-variable moment generating function $\int_0^1\exp(\tfrac12 t^2V_\lambda(f))\,d\lambda$ is finite for all sufficiently small $|t|$ (for $d\ge3$ it is entire of order $2$; for $d=2$ it is finite for $|t|^2B_f<2$), and the same bound applied to finite linear combinations gives joint analyticity in a polydisc around the real Schwartz space together with the Gaussian moment growth. Hence the standard analyticity/growth estimates of OS0 hold (for $d\ge3$ the bounds are even uniform without logs; for $d=2$ the logarithmic factor is integrable). We denote by $H_{\rm OS}\ge0$ the OS Hamiltonian and by $\Omega$ its vacuum.

**Theorem 2 (no mass gap for the mixture).** Let $d\ge2$, let $\mu_\nu$ be the uniform mass mixture (3.2), and let $H_{\rm OS}$ be its OS Hamiltonian. Then $\inf\bigl(\operatorname{spec}(H_{\rm OS})\setminus\{0\}\bigr)=0$; in particular $H_{\rm OS}$ has no positive mass gap. Explicitly, for every $m>0$ there exists a half-space field vector $F$ such that the Euclidean-time matrix element $\langle [F],e^{-tH_{\rm OS}}[F]\rangle_{\rm OS}$, after subtracting its vacuum part, does not decay as $O(e^{-mt})$ as $t\to\infty$.

*Proof.* Choose a nonzero real $h\in C_c^\infty(\mathbb R^{d-1})$ with $h\ge0$ (or any nonzero Schwartz $h$ with $\widehat h(0)\ne0$; for definiteness take $h\ge0$) and $\rho\in C_c^\infty([0,1])$ with $\rho\ge0$, $\int_0^1\rho=1$. Put
$$
f_\rho(t,x'):=\rho(t)h(x'),\qquad F:=\varphi(f_\rho).
\tag{3.21}
$$
Then $f_\rho$ is supported in the half-space $\{t\ge0\}$, so $[F]$ is a half-space field vector in the OS Hilbert space. Let $T(t)=e^{-tH_{\rm OS}}$ be the Euclidean time-translation semigroup. For $t\ge0$, by OS reconstruction and translation invariance,
$$
\langle [F],T(t)[F]\rangle_{\rm OS}
=m^2\Bigl(\int_{\mathbb R^d}f_\rho\Bigr)^2
+\int_0^1\!\!\int_0^1 \rho(s)\rho(u)\,C_h(t+s+u)\,ds\,du ,
\tag{3.22}
$$
where $m=0$ for the centered mixture and
$$
C_h(w):=\int_{\mathbb R^{d-1}}\!\!\int_{\mathbb R^{d-1}}h(x')h(y')\,
C_\nu\bigl((w,x'-y')\bigr)\,dx'\,dy' .
\tag{3.23}
$$
(Indeed, the connected part of $\mathbb E[\varphi(\theta f_\rho)\varphi(\tau_t f_\rho)]$ is exactly the double integral in (3.22).) Inserting the Fourier representation of $C_\nu=\int_0^1 C_\lambda\,d\lambda$ and using (3.4) gives
$$
C_h(w)=\int_0^1 d\lambda\int_{\mathbb R^{d-1}}\frac{dk}{(2\pi)^{d-1}}\,
|\widehat h(k)|^2\,\frac{e^{-\sqrt{|k|^2+\lambda}\,|w|}}{2\sqrt{|k|^2+\lambda}} .
\tag{3.24}
$$
In particular $C_h(w)>0$ is nonincreasing in $|w|$, and $C_h(w)\to0$ as $|w|\to\infty$.

**Subexponential decay.** Fix any $\varepsilon\in(0,1)$ with $\varepsilon<1$. Since $h\ge0$ is nonzero, $\widehat h$ is continuous and $\widehat h(0)=\int h>0$; hence there exists $c_h>0$ such that $|\widehat h(k)|^2\ge c_h$ for $|k|\le\varepsilon$. Restrict (3.24) to $\lambda\in(0,\varepsilon)$ and $|k|\le\varepsilon$. Then, since $\varepsilon<1$, $\sqrt{|k|^2+\lambda}\le\sqrt{\varepsilon^2+\varepsilon}\le\sqrt{2\varepsilon}$, so $e^{-\sqrt{|k|^2+\lambda}|w|}\ge e^{-\sqrt{2\varepsilon}|w|}$ and $(2\sqrt{|k|^2+\lambda})^{-1}\ge(2\sqrt{2\varepsilon})^{-1}$. Therefore
$$
C_h(w)\ge \varepsilon\cdot c_h\cdot \frac{\operatorname{vol}\{k\in\mathbb R^{d-1}:|k|\le\varepsilon\}}{(2\pi)^{d-1}\cdot2\sqrt{2\varepsilon}}
\,e^{-\sqrt{2\varepsilon}|w|}
=K_\varepsilon\,e^{-\sqrt{2\varepsilon}|w|},
\tag{3.25}
$$
with
$$
K_\varepsilon:=\frac{c_h\,\alpha_{d-1}\,\varepsilon^{d-1}\sqrt{\varepsilon}}{2\sqrt2\,(2\pi)^{d-1}}>0,
\qquad \alpha_{d-1}:=\operatorname{vol}\{k\in\mathbb R^{d-1}:|k|\le1\}.
$$
with $K_\varepsilon>0$ independent of $w$. Since for every $m>0$ we may choose $\varepsilon<m^2/2$, so that $\sqrt{2\varepsilon}<m$, the covariance $C_h(w)$ decays slower than $e^{-m|w|}$ for every $m>0$:
$$
\limsup_{|w|\to\infty}e^{m|w|}C_h(w)=+\infty\qquad\text{for every }m>0.
\tag{3.26}
$$
For $t\ge0$ and $s,u\in[0,1]$ we have $t+s+u\in[t,t+2]$; monotonicity of $C_h$ gives
$$
\int_0^1\!\!\int_0^1\rho(s)\rho(u)C_h(t+s+u)\,ds\,du\ge C_h(t+2).
\tag{3.27}
$$
Thus the connected part of (3.22) is at least $C_h(t+2)$, which fails to decay exponentially at any rate.

**Spectral consequence.** If $H_{\rm OS}$ had a mass gap $m_*>0$ above the vacuum, then by the archived OS spectral criterion (`smy4920nh/m7`, Proposition 5.1(2); `smy4nezdq/m4`, Proposition 4.1), for every half-space field vector $F$ the connected OS matrix element would satisfy
$$
\bigl|\langle [F],T(t)[F]\rangle_{\rm OS}-\langle [F],\Omega\rangle^2\bigr|
\le C_F e^{-m_* t}\qquad(t\ge0).
\tag{3.28}
$$
Applying this to the vector (3.21), the right side is $O(e^{-m_*t})$, whereas (3.27) and (3.25) show the left side is at least $C_h(t+2)\ge K_\varepsilon e^{-\sqrt{2\varepsilon}(t+2)}$ with $\sqrt{2\varepsilon}<m_*$, a contradiction as $t\to\infty$. Hence there is no positive mass gap. $\square$

**Remark 3.1 (two-point function and generalized free field).** The two-point covariance of $\mu_\nu$ is the same as that of the centered Gaussian generalized free field with Källén–Lehmann spectral density $\mathbf 1_{(0,1)}(\lambda)d\lambda$ (with Fourier symbol $\int_0^1(|p|^2+\lambda)^{-1}d\lambda=\log(1+|p|^{-2})$). That Gaussian field is reflection positive and has no gap, but it is Gaussian. The measure $\mu_\nu$ has the same two-point function and remains reflection positive and gapless, while its connected four-point function is nonzero and positive:
$$
\kappa_4^{\mu_\nu}(\varphi(f),\ldots,\varphi(f))=3\,\mathrm{Var}(V_\lambda(f))>0 .
\tag{3.29}
$$
This is the explicit non-Gaussian $O(d)$-invariant example in $d\ge2$; it does not contradict Theorem 1 because its coincidence variance is infinite.

**Remark 3.2 (why rotation averaging of the archived bounded example fails, while this mixture works).** The archived bounded non-Gaussian example is $B_3$-invariant and reflection positive only in coordinate hyperplanes; averaging it over $O(3)$ may destroy reflection positivity because reflection positivity is not preserved by rotation averaging (archived `smy4pcj4c/m7`, Theorems 2.4 and 2.6). Here each massive Gaussian factor $\gamma_\lambda$ is already fully $O(d)$-invariant, so the mixture is fully $O(d)$-invariant and reflection positive in every hyperplane by convexity.

---

## 4. Deterministic verification

`verify.py` uses SymPy/mpmath at 60-digit precision, is deterministic (no randomness, no network) and checks:

1. the Fourier normalization $\int_{\mathbb R^d}\widehat{e^{-\lambda|\cdot|}}(p)\,dp=(2\pi)^d$ from formula (2.15) for $d=1,2,3,4$;
2. the closed forms (3.17)–(3.18) against direct quadrature of $\int_0^1C_\lambda(r)\,d\lambda$ at several $r$, and the small-/large-$r$ asymptotics (3.19)–(3.20);
3. the Fourier symbol identity $\int_0^1(|p|^2+\lambda)^{-1}d\lambda=\log(1+|p|^{-2})$;
4. the non-Gaussianity formula (3.7): exact one-dimensional integral evaluation of $V_\lambda(f)$ (formula
   $$
   V_\lambda(f)=\frac{\sqrt\pi-\pi\sqrt\lambda\,e^\lambda\operatorname{erfc}(\sqrt\lambda)}{4\pi^2}
   \quad(d=3,\ \widehat f(p)=e^{-|p|^2/2}),
   \qquad
   V_\lambda(f)=\frac{e^\lambda E_1(\lambda)}{4\pi}
   \quad(d=2,\ \widehat f(p)=e^{-|p|^2/2}),
   $$
   checked against quadrature), strict decrease in $\lambda$, and
   $$
   \kappa_4^{(d=3)}=1.1800127440788820\ldots\times10^{-4}>0,\qquad
   \kappa_4^{(d=2)}=9.93144010731434\ldots\times10^{-3}>0;
   $$
5. clustering/gaplessness: explicit quadrature of $C_h(t)$ in (3.24) for a Gaussian spatial smearing in $d=3$, its polynomial tail $t^3C_h(t)\to$ constant, and the rigorous lower bound (3.25) at several $t$;
6. the finite-variance obstruction witness: $C(x)=\int_0^1e^{-\lambda|x|}d\lambda=(1-e^{-|x|})/|x|$ in $d=3$ has finite $C(0)=1$, Fourier density $h(s)=4\pi/[s(1+s)]$, and $h(z)$ at $z=-0.6+0.1i$ has positive imaginary part, violating the Stieltjes/Pick sign $\operatorname{Im}h\le0$ in the upper half-plane (illustrating Lemma 2/Theorem 1).

All assertions pass; the script prints `ALL CHECKS PASSED`.

---

## 5. What is classical, what is archived, what is new, and what is not claimed

### Classical tools (not new)
* Bochner's theorem, positive-definite functions, Fourier inversion, and the Fourier transform (2.15) of $e^{-\lambda|x|}$ (standard; e.g. Stein–Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*).
* Bernstein–Widder theorem, Widder's closure theorem for Stieltjes functions, and the Stieltjes/Pick sign (Widder, *The Laplace Transform*).
* Elementary Gaussian moment formulas and the Wick theorem; the standard Gaussian OS reflection-positivity criterion.
* Standard Osterwalder–Schrader reconstruction and the spectral theorem for $H_{\rm OS}$; Bessel function formulas for the massive Green functions in $d=2,3$.

### Archived results used (not re-proved)
* `smy550znf/m4` (Volume VI, member m4): radial Gaussian slice–Stieltjes criterion, the sharp $d\ge2$ obstruction and Corollary 2.1 for centered finite-variance Gaussian fields, the explicit cusp covariance $C(x)=(1-e^{-|x|})/|x|$ in $d=3$ (its Example 1), and the $d=1$ sharp construction showing the dimension threshold is sharp.
* `smy4pcj4c/m7`, Lemma 2.1 (Gaussian Stieltjes criterion) and Lemma 2.2 (reflection positivity of an arbitrary centered measure forces the same-covariance Gaussian to be reflection positive).
* `smy4pcj4c/m5`, Proposition 1.1 (Stieltjes criterion) and `smy4re7kw_m2`, Lemma 1.1 (necessary Stieltjes condition for arbitrary measures).
* `smy4920nh/m7`, Proposition 5.1, and `smy4nezdq/m4`, Proposition 4.1 (spectral clustering/gap criterion); `smy4nezdq/m4` also provides the bounded $B_3$-symmetric clustering-without-gap example whose rotation-invariance failure motivates QFT10.
* `smy45encj/m1` and the Volume I/II generalized-free-field construction: positivity of $(|p|^2+\lambda)^{-1}$ and of the Källén–Lehmann density on $(0,\infty)$.

### New material of this report
1. **Lemma 1 and Theorem 1 for arbitrary measures and possibly nonzero mean.** The centered Gaussian case is a direct consequence of the two archived results `smy4pcj4c/m7` Lemma 2.2 and `smy550znf/m4` Corollary 2.1; here the result is extended to all (not necessarily Gaussian) finite-variance measures and to nonzero mean. The new ingredient for nonzero mean is the zero-integral transverse test in Lemma 2, which recovers the Stieltjes property of the centered symbol for a.e. transverse momentum $k\ne0$ and then lets $k\to0$. The conclusion excludes every bounded or finite-covariance non-Gaussian/interacting $O(d)$-invariant reflection-positive clustering field in $d\ge2$.
2. **The explicit uniform mass mixture (0.3) and Theorem 2.** This is a non-Gaussian, fully $O(d)$-invariant, reflection-positive measure with clustering and no OS mass gap in every $d\ge2$; its covariance coincides with that of the Gaussian generalized free field with Källén–Lehmann density $\mathbf 1_{(0,1)}$, its fourth cumulant is explicit and strictly positive, its $d=2,3$ covariances have the closed forms (0.5), and its no-gap property is proved directly through the subexponential lower bound (3.25) and the archived spectral criterion.
3. **The explicit numerical constants and deterministic checks** listed in §4.

### Not claimed / limitations
* We do not claim that every non-Gaussian $O(d)$-invariant reflection-positive measure in $d\ge2$ is a mixture of free massive Gaussian fields; only that the explicit mixture (0.3) has all the stated properties.
* The measure $\mu_\nu$ is distribution-valued and has infinite coincidence variance; it is not a bounded random field and not a DGR/GH fractional $\Phi^4_3$ accumulation point.
* We do not prove or disprove rotation invariance, clustering or mass gap of DGR fractional $\Phi^4_3$ accumulation points; Proposition 4 concerns only the explicit free massive mixture.
* No claim is made about uniqueness of the vacuum beyond what follows from clustering and the standard OS spectral criterion for this explicit measure; no claim about local stress tensors or Wightman locality beyond OS reconstruction.
* No literature-priority claim is made; the construction is elementary (convex mixture of free massive Gaussian fields) and is presented as a sharp explicit counterexample to the remaining finite-variance QFT10 expectation.

---

## 6. References

1. D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941 (Bernstein–Widder, Stieltjes functions, closure under pointwise limits).
2. E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton University Press, 1971 (Fourier transform of $e^{-\lambda|x|}$, Bessel functions).
3. K. Osterwalder and R. Schrader, *Axioms for Euclidean Green's functions*, Comm. Math. Phys. **31** (1973), 83–112; II, **42** (1975), 281–305 (OS axioms and reconstruction).
4. M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic Press, 1980 (spectral theorem).
5. Archived repository reports: `results/fractional_qft_string_findings_vi/swarm_smy550znf_m4/`; `results/fractional_open_qft_ii_findings/swarm_smy4pcj4c_m5/`, `swarm_smy4pcj4c_m7/`; `results/fractional_open_qft_iii_findings/swarm_smy4re7kw_m2/`; `results/fractional_interacting_qft_findings/swarm_smy4920nh_m7/`; `results/fractional_open_qft_findings/swarm_smy4nezdq_m4/`; `results/fractional_qft_string_findings/swarm_smy45encj_m1/`.
