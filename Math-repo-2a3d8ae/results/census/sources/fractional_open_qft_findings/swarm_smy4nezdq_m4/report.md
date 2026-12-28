# Clustering without a mass gap, and exact transfer-matrix obstructions for fractional $\Phi^4_3$

**Swarm `smy4nezdq`, member `m4` (direction `d4`).**

This report studies clustering and the OS mass gap as spectral/ergodic properties of translation-invariant reflection-positive (RP) measures. It does **not** prove clustering, rotation invariance, or a mass gap for the Duch–Gubinelli–Rinaldi (DGR) fractional $\Phi^4_3$ accumulation points. Instead it proves sharp separations and gives the precise spectral criterion that a DGR proof would have to satisfy.

The new results are:

1. **Clustering does not imply a mass gap, even with all the abstract DGR properties used below.** In $d=3$ we construct an explicit bounded non-Gaussian probability measure $\mu$ on $\mathcal S'(\mathbb R^3)$ which is translation invariant, $B_3$-invariant, field-parity invariant, reflection positive in all coordinate hyperplanes, satisfies the DGR quartic exponential moment (with every $\theta>0$) and clustering in every direction, but whose two-point function decays only as $|x_1|^{-2}+o(|x_1|^{-2})$ along a coordinate axis. Hence it has clustering but no exponential clustering and no OS mass gap. Within that abstract property list it fails only continuous $O(3)$ rotation invariance.
2. **An exact finite-state transfer family separating clustering, mass gap and uniqueness of the weak limit.** For the one-dimensional ferromagnetic Ising Gibbs measures $\mu_J$ ($0<J<\infty$), the transfer matrix has eigenvalues $2\cosh J$ and $2\sinh J$, the connected two-point function is $(\tanh J)^{|n|}$, and the OS gap is $-\log\tanh J>0$. As $J\to\infty$ every sequence $\mu_{J_k}$ has the same weak limit $\mu_\infty=\frac12(\delta_{\sigma\equiv+}+\delta_{\sigma\equiv-})$, which is translation/reflection/parity invariant, bounded (hence all quartic exponential moments hold), and fails clustering. Thus a unique weak limit, and even a sequence of unique Gibbs measures with positive gaps, does not force clustering in the limit.
3. **Spectral and Dirichlet-form criterion.** We record the exact equivalence between clustering and simplicity of the zero eigenvalue of $H_{\rm OS}$, between the mass gap and exponential clustering, and (for a self-adjoint Markov realization) the Poincaré/Dirichlet-form characterization. We explain why the known DGR estimates do not supply either the uniform Poincaré bound or a nonzero-mode-to-zero-mode mass mechanism, and why the constant-mode witnesses show that no argument using only the mean-zero infrared bound can work.

The transfer criterion between clustering and the kernel of $H_{\rm OS}$ was already proved in `smy4920nh/m7`; here it is recalled and specialized, not claimed as new. The explicit fractional-type bounded counterexample with clustering and no mass gap, the exact transfer family, and the new finite-state spectral comparison are the additions of this report.

---

## 1. Setup and hypotheses

Let $d\ge1$. A measure means a Borel probability measure on $\mathcal S'(\mathbb R^d)$. For $f\in\mathcal S(\mathbb R^d)$ write $\phi(f)=\langle\phi,f\rangle$ and $S_n^\mu(f_1\otimes\cdots\otimes f_n)=\int\prod_i\phi(f_i)\,d\mu$. Let $\tau_a$ denote spatial translation and $\theta_j$ reflection of the $j$-th coordinate, and let $B_d$ be the hyperoctahedral group of signed coordinate permutations.

We use the following properties from prior work (`smy4920nh/m7` and the repository synthesis):

* **(EM)** There exist $a,b\ge0$ and $\theta_0>0$ such that
  \[
  \int_{\mathcal S'(\mathbb R^d)}\exp\!\Big(\theta_0\big\|M_{(1+|\cdot|)^{-b}}(1-\Delta)^{-a}\phi\big\|_{L^2}^4\Big)\,d\mu(\phi)<\infty.
  \tag{1.1}
  \]
* **(T)** $\tau_a\mu=\mu$ for all $a\in\mathbb R^d$.
* **(RP)** $\theta_1\mu=\mu$ (and the coordinate analogues when required), and
  \[
  \int_{\mathcal S'}(\Theta_1 F)\,F\,d\mu\ge 0
  \tag{1.2}
  \]
  for finite exponential cylinders $F$ supported in the half-space $\{x_1>0\}$; by the prior extension lemma this extends to all polynomial half-space functions.
* **(CL)** For all $n,m\ge0$ and $f_i,g_j\in\mathcal S$,
  \[
  S_{n+m}^\mu(f_1,\ldots,f_n,\tau_a g_1,\ldots,\tau_a g_m)
  \longrightarrow S_n^\mu(f_1,\ldots,f_n)\,S_m^\mu(g_1,\ldots,g_m)
  \quad (|a|\to\infty).
  \tag{1.3}
  \]

By `smy4920nh/m7` Theorem 2.2, (EM) implies the Eckmann–Epstein OS0 bound with exponent $(n!)^{1/4}$, all moments, and $e^{c|\phi(f)|^{4/3}}$ integrability. Thus for the counterexample below, OS0, OS2, OS3, translation invariance and $B_3$ symmetry all follow automatically.

The standard OS Hilbert space construction gives a nonnegative self-adjoint **OS Hamiltonian** $H_{\rm OS}$ on $\mathcal H_{\rm OS}$ with cyclic vacuum vector $\Omega=[1]$, such that time translation (say the coordinate $x_1$) acts as $T(t)=e^{-tH_{\rm OS}}$ and $T(t)\Omega=\Omega$. The **mass gap** is
\[
m_{\rm gap}:=\inf\big(\operatorname{spec}(H_{\rm OS})\setminus\{0\}\big)
\tag{1.4}
\]
whenever $0$ is an isolated simple eigenvalue; if $0$ is an accumulation point of spectrum away from $\Omega$, set $m_{\rm gap}=0$ or say no gap.

---

## 2. A bounded reflection-positive measure with clustering and no mass gap

### 2.1 The covariance

Let
\[
c(t):=(1+|t|)^{-2},\qquad t\in\mathbb R,
\tag{2.1}
\]
and define on $\mathbb R^3$
\[
C(x_1,x_2,x_3):=c(x_1)c(x_2)c(x_3)
=\prod_{j=1}^3(1+|x_j|)^{-2}.
\tag{2.2}
\]
Clearly $C(0)=1$, $C$ is continuous, $C\in L^1(\mathbb R^3)$, and $C(x)\to0$ as $|x|\to\infty$.

**Lemma 2.1 (positive definiteness and reflection positivity of $C$).**

1. $c$ is positive definite on $\mathbb R$, and $C$ is positive definite on $\mathbb R^3$.
2. For every $j\in\{1,2,3\}$ and every real $f\in C_c^\infty(\{x_j>0\})$,
   \[
   \iint_{\mathbb R^3\times\mathbb R^3} f(x)f(y)\,C(\theta_jx-y)\,dx\,dy\ge0.
   \tag{2.3}
   \]
3. $C$ is Lipschitz: $|C(x)-C(y)|\le6\max_k|x_k-y_k|\le6|x-y|$.

*Proof.*

(1) For $t\ge0$,
\[
(1+t)^{-2}=\int_0^\infty \lambda e^{-\lambda(1+t)}\,d\lambda
=\int_0^\infty e^{-\lambda t}\,\mu(d\lambda),
\qquad \mu(d\lambda):=\lambda e^{-\lambda}\,d\lambda.
\tag{2.4}
\]
For every $\lambda>0$, the function $t\mapsto e^{-\lambda|t|}$ is positive definite on $\mathbb R$ because its Fourier transform is $2\lambda/(\lambda^2+\xi^2)>0$. Hence $c(t)$ is a mixture of positive-definite functions and is positive definite. A product of positive-definite kernels on the coordinate lines is positive definite on the product $\mathbb R^3$.

(2) By symmetry of $C$ in the coordinates it is enough to prove the claim for $j=1$. For $x_1,y_1>0$,
\[
C(\theta_1x-y)=c(-x_1-y_1)\,c(x_2-y_2)c(x_3-y_3)
=c(x_1+y_1)\,c(x_2-y_2)c(x_3-y_3).
\]
Using (2.4),
\[
c(x_1+y_1)=\int_0^\infty e^{-\lambda x_1}e^{-\lambda y_1}\,\mu(d\lambda).
\]
For fixed $\lambda>0$, the function $(x_1,y_1)\mapsto e^{-\lambda(x_1+y_1)}$ is a rank-one positive kernel on $(0,\infty)^2$, and the product $c(x_2-y_2)c(x_3-y_3)$ is positive definite on $\mathbb R^2$. Their tensor product is therefore positive definite on $\{x_1>0\}\times\mathbb R^2$. Integrating against $\mu\ge0$ gives (2.3).

(3) For $t\ne0$, $|c'(t)|=2(1+|t|)^{-3}\le2$, and $c$ is Lipschitz at the origin with constant $2$. The product rule gives
$|C(x)-C(y)|\le2\sum_k|x_k-y_k|\le6|x-y|$. ∎

Let $\gamma$ denote the centered Gaussian probability measure on $\mathcal S'(\mathbb R^3)$ with covariance $C$ (Bochner–Minlos; $C$ is continuous positive definite). Its covariance kernel is
\[
\mathbb E_\gamma[G(x)G(y)]=C(x-y).
\tag{2.5}
\]
Since $C(0)-C(h)\le6|h|$, the increments of the Gaussian process satisfy
\[
\mathbb E_\gamma|G(x)-G(y)|^2=2(C(0)-C(x-y))\le12|x-y|.
\tag{2.6}
\]
For a centered real Gaussian variable $X$, $\mathbb E X^8=105(\mathbb E X^2)^4$; hence
\[
\mathbb E_\gamma|G(x)-G(y)|^8\le105\cdot12^4|x-y|^4.
\tag{2.7}
\]
Because $4>3$, Kolmogorov–Chentsov gives a modification of $G$ with continuous sample paths (indeed Hölder of any order $<1/8$). We work with this continuous modification. Define
\[
\phi(x):=\sin G(x),\qquad x\in\mathbb R^3,
\tag{2.8}
\]
and let
\[
\mu:=\sin(G(\cdot))_*\gamma
\tag{2.9}
\]
be the law on $\mathcal S'(\mathbb R^3)$ of the bounded continuous function $\phi$.

### 2.2 Properties of $\mu$

**Theorem 2.2 (clustering but no mass gap).** The measure $\mu$ defined by (2.9) has all of the following properties:

(a) It is translation invariant and $B_3$-invariant, and invariant under field parity $\phi\mapsto-\phi$.
(b) It is reflection positive in every coordinate hyperplane.
(c) It is non-Gaussian.
(d) Put
\[
W(b):=\int_{\mathbb R^3}(1+|x|)^{-2b}\,dx
=4\pi\,\mathrm B(3,2b-3)
=\frac{8\pi\,\Gamma(2b-3)}{\Gamma(2b)},\qquad b>\frac32.
\tag{2.10a}
\]
For every $a>0$, $b>3/2$ and every $\theta>0$,
\[
\int \exp\!\Big(\theta\big\|M_{(1+|\cdot|)^{-b}}(1-\Delta)^{-a}\phi\big\|_{L^2}^4\Big)\,d\mu(\phi)
\le \exp\!\big(\theta\, W(b)^2\big)<\infty.
\tag{2.10}
\]
In particular, since $W$ is decreasing and $W(2)=4\pi/3$, for every $b\ge2$ one has the uniform numerical bound
\[
\int \exp\!\Big(\theta\big\|M_{(1+|\cdot|)^{-b}}(1-\Delta)^{-a}\phi\big\|_{L^2}^4\Big)\,d\mu(\phi)
\le \exp\!\left(\theta\left(\frac{4\pi}{3}\right)^2\right)<\infty.
\tag{2.10b}
\]
Thus (EM) holds with every $\theta>0$ for every $b>3/2$, and OS0–OS3 hold in the sense of the prior reduction.
(e) It clusters in all directions: (1.3) holds for all $n,m$ and all Schwartz test functions.
(f) Its two-point kernel is
\[
\mathbb E_\mu[\phi(x)\phi(y)]=e^{-1}\sinh C(x-y),
\tag{2.11}
\]
and along the first coordinate axis
\[
\mathbb E_\mu[\phi(Re_1)\phi(0)]
=e^{-1}\sinh\!\big((1+R)^{-2}\big)
=e^{-1}(1+R)^{-2}+O(R^{-6}).
\tag{2.12}
\]
Consequently $\mu$ has no exponential clustering in the first coordinate direction and **no OS mass gap**.
(g) It is not $O(3)$-invariant.

*Proof.*

(a) $C$ depends only on coordinate absolute values and is invariant under signed coordinate permutations; hence $\gamma$ and its local pushforward are $B_3$-invariant. It is stationary because $C(x-y)$ is translation invariant. Since $\gamma$ is centered, $G\overset d=-G$, and $\sin$ is odd, so field parity holds.

(b) For a centered Gaussian measure, reflection positivity with respect to $\theta_j$ is equivalent to positivity of the one-particle form (2.3) on half-space test functions: for any finite linear combination $F=\sum_k c_k\langle G,f_k\rangle$ one has
\[
\int (\Theta_j F)F\,d\gamma
=\sum_{k,\ell}\overline{c_k}c_\ell\iint \overline{f_k(x)}f_\ell(y)C(\theta_jx-y)\,dx\,dy\ge0.
\]
Thus $\gamma$ is RP. The map $G\mapsto\sin G$ is local (the field on an open set depends only on $G$ there), commutes with translations and coordinate reflections, and preserves $L^2$ half-space generation because $\sin$ is bounded and continuous. The prior pushforward lemma (`smy4920nh/m7`, Lemma 7.1) therefore gives RP of $\mu$ in all coordinate hyperplanes. (One can also approximate $\sin$ pointwise by bounded cylinder functions using the continuous modification (2.7).)

(c) Set $Z:=G(0)\sim N(0,1)$. Then $\phi(0)=\sin Z$. For $Y=\sin(\sqrt v\,Z)$ with $v>0$, direct Gaussian integration gives
\[
\mathbb E Y^2=\frac{1-e^{-2v}}2,\qquad
\mathbb E Y^4=\frac{3-4e^{-2v}+e^{-8v}}8,
\]
and hence
\[
\kappa_4(Y)=\mathbb E Y^4-3(\mathbb E Y^2)^2
=\frac{(e^{-2v}-1)^3(e^{-2v}+3)}8.
\tag{2.13}
\]
At $v=1$ this is non-zero (numerically $-0.253360\ldots$, see `verify.py`). Since $\phi$ is continuous, $\phi(0)$ is the almost-sure limit of the linear evaluations $\phi(f_\varepsilon)$ for an approximate identity $f_\varepsilon$; if $\mu$ were Gaussian, each $\phi(f_\varepsilon)$ would be Gaussian and so would their limit. Therefore $\mu$ is not Gaussian.

(d) Since $|\phi(x)|\le1$ everywhere,
\[
\|(1-\Delta)^{-a}\phi\|_{L^\infty}\le\|\phi\|_{L^\infty}\le1.
\tag{2.14}
\]
Indeed, the convolution kernel of $(1-\Delta)^{-a}$ is a probability density for every $a>0$: in Fourier terms $(1+|\xi|^2)^{-a}=\frac1{\Gamma(a)}\int_0^\infty t^{a-1}e^{-t}e^{-t|\xi|^2}\,dt$, a positive mixture of heat kernels. Hence
\[
\|M_{(1+|\cdot|)^{-b}}(1-\Delta)^{-a}\phi\|_{L^2}
\le\|(1+|\cdot|)^{-b}\|_{L^2}
=\left(4\pi\int_0^\infty \frac{r^2}{(1+r)^{2b}}\,dr\right)^{1/2}
=W(b)^{1/2}
\]
for $b>3/2$, where the radial integral is $\mathrm B(3,2b-3)$ as in (2.10a). Thus the fourth power is at most $W(b)^2$, giving (2.10) for all $a>0$, $b>3/2$ and $\theta>0$. At $b=2$, $W(2)=4\pi\,\mathrm B(3,1)=4\pi/3$; and $W(b)$ is decreasing in $b$, so $W(b)\le4\pi/3$ for every $b\ge2$. This gives the uniform numerical bound (2.10b). For $3/2<b<2$ the constant $W(b)$ is strictly larger than $4\pi/3$ and diverges as $b\downarrow3/2$; the bound (2.10) remains finite for each such fixed $b$.

(e) Since $C\in L^1$, $C(a)\to0$ as $|a|\to\infty$. A stationary centered Gaussian field with covariance tending to $0$ at infinity is mixing in the sense of finite-dimensional cylinder functions: the finite covariance matrices of $(G(x_1),\dots,G(x_n))$ and shifted points tend block-diagonally to the product matrices, so bounded continuous functions of the two finite vectors become asymptotically independent. The random variables $\phi(f)=\int\sin G(x)\,f(x)\,dx$ are bounded by $\int|f(x)|\,dx$ and can be approximated in $L^p(\gamma)$ by Riemann sums of point evaluations $\sin G(x_\ell)$ on a compact support region (using the continuous modification; dominated convergence). It follows that every finite collection $\phi(f_i)$ is asymptotically independent of every shifted collection $\tau_a\phi(g_j)$. This gives (1.3) for all polynomials, and in particular clustering for all Schwinger functions. Equivalently, the pushforward mixing lemma (`smy4920nh/m7`, Lemma 7.1) applies to the bounded local map $\sin$.

(f) Let $X=G(x)$, $Y=G(y)$ with $\operatorname{Var}X=\operatorname{Var}Y=C(0)=1$ and $\mathbb E[XY]=C(x-y)$. Since
\[
\sin X\sin Y=\frac{\cos(X-Y)-\cos(X+Y)}2
\]
and $\mathbb E\cos Z=e^{-\operatorname{Var}(Z)/2}$, we obtain
\[
\mathbb E[\sin X\sin Y]
=\frac{e^{-(1-C(x-y))}-e^{-(1+C(x-y))}}2
=e^{-1}\sinh C(x-y).
\]
This is (2.11). At $x=Re_1$, $C(Re_1)=c(R)=(1+R)^{-2}$ and (2.12) follows from $\sinh u=u+u^3/6+\cdots$.

Let now $f,g\in C_c^\infty(\{x_1>0\})$ be nonnegative with integrals $1$ and choose $f$ supported near $e_1$ and $g$ in a fixed compact set. Then
\[
S_2^\mu(f\otimes\tau_{Re_1}g)
=\iint f(x)g(y)\,e^{-1}\sinh C(x-y-Re_1)\,dx\,dy.
\]
For $x,y$ in the bounded supports and $R\to\infty$, $|(x-y-Re_1)_1|\sim R$ and the other two coordinates remain bounded, so
\[
C(x-y-Re_1)\asymp R^{-2}.
\]
Dominating $\sinh C\le \sinh(1)\,C$ and using dominated convergence gives
\[
S_2^\mu(f\otimes\tau_{Re_1}g)\asymp R^{-2}.
\tag{2.15}
\]
In particular the two-point Schwinger function does not decay exponentially in the first coordinate direction. If $H_{\rm OS}$ had a spectral gap $m>0$, then exponential clustering in that direction would hold for every pair of half-space field vectors by the prior spectral criterion. Hence no mass gap exists.

(g) If $\mu$ were $O(3)$-invariant, its two-point kernel $e^{-1}\sinh C(x)$ would be radial, hence $C$ itself would be radial because $\sinh$ is injective and $e^{-1}\neq0$. But
\[
C(1,0,0)=c(1)=\frac14,\qquad
C\Big(\frac1{\sqrt3},\frac1{\sqrt3},\frac1{\sqrt3}\Big)
=\left(1+\frac1{\sqrt3}\right)^{-6},
\]
which is strictly smaller than $1/4$. (Numerically the second value is about $0.06493$.) Thus $C$ is not radial. ∎

**Remark 2.3.** The exponent $2$ in (2.1) is not special: for any $\beta>1$, replacing $c(t)$ by $(1+|t|)^{-\beta}$ gives the same construction (the mixture measure is $\lambda^{\beta-1}e^{-\lambda}/\Gamma(\beta)\,d\lambda$), all the listed properties, and a two-point tail $\asymp R^{-\beta}$. Thus any polynomial cluster-decay rate can occur while a mass gap is absent. Theorem 2.2 is deliberately a statement about the abstract DGR property list, not about an accumulation point of the DGR lattice family. The measure $\mu$ satisfies every property proved for DGR accumulation points except continuous $O(3)$ rotation invariance; in particular it satisfies (EM) with all $\theta>0$ and clustering, yet has no mass gap. Therefore no argument based only on those estimates plus clustering can prove a mass gap. In contrast, the prior random-constant measure (`smy4920nh/m7`, Example 7.3) fails clustering; Theorem 2.2 shows that adding clustering does not repair the implication to a mass gap.

**Remark 2.4 (why this does not contradict OS reconstruction).** The counterexample satisfies OS0, OS2, OS3, translation invariance and clustering but lacks rotation invariance; the reconstructed theory therefore has unitary translations and positive energy but is not asserted to have Lorentz invariance. The failure is precisely the absence of a uniform positive lower bound on the spectrum of the time-translation generator above $0$: the spectral support of the field approaches zero and the two-point correlation has a polynomial tail.

---

## 3. Exact two-state transfer family: clustering and gaps are not closed under singular limits

The finite-state model in this section is not a fractional continuum measure. It is an exactly solvable witness showing which logical implications are false even in the presence of reflection positivity and uniform quartic exponential moments, and it realizes the general spectral criterion in finite dimension.

Let $J\in(0,\infty)$ and let $\mu_J$ be the unique Gibbs measure on $\{\pm1\}^{\mathbb Z}$ for the nearest-neighbor Ising interaction with bond weights $e^{J\sigma_i\sigma_{i+1}}$:
\[
\mu_{J,N}(\sigma)\propto \prod_{i=1}^N e^{J\sigma_i\sigma_{i+1}}
\tag{3.1}
\]
on the periodic cycle, followed by $N\to\infty$. Because $\dim=1$ and $J$ is finite, the limit is unique and translation invariant.

The transfer matrix is
\[
T_J=\begin{pmatrix}e^J&e^{-J}\\ e^{-J}&e^J\end{pmatrix}.
\tag{3.2}
\]
Its eigenvalues are
\[
\lambda_+=e^J+e^{-J}=2\cosh J,\qquad
\lambda_-=e^J-e^{-J}=2\sinh J>0,
\tag{3.3}
\]
so $T_J$ is positive definite for $J>0$. The normalized transfer operator $Q_J=\lambda_+^{-1}T_J$ is a two-state Markov kernel with spectral ratio
\[
\rho_J:=\frac{\lambda_-}{\lambda_+}=\tanh J\in[0,1).
\tag{3.4}
\]
A direct transfer-matrix calculation gives
\[
\mathbb E_{\mu_J}[\sigma_0]=\mathbb E_{\mu_J}[\sigma_0^2]-1=0,\qquad
\mathbb E_{\mu_J}[\sigma_0\sigma_n]=(\tanh J)^{|n|}\quad(n\in\mathbb Z).
\tag{3.5}
\]
Thus for every finite $J>0$, correlations decay exponentially with rate
\[
r_J:=-\log\tanh J>0,
\tag{3.6}
\]
and the corresponding OS Hamiltonian $H_J=-\log Q_J$ has eigenvalues $0$ and $r_J$; in particular it has a strictly positive mass gap $r_J$.

Reflection positivity at a bond-centred reflection follows from the standard transfer-matrix construction together with positivity of the kernel $T_J$ (equivalently, the pair weight is ferromagnetic; the fixed-point-free bond reflection avoids fixed slices, as in the prior congruence lemma). Since $|\sigma_i|=1$, every quartic exponential moment holds uniformly for all $\theta>0$.

Now consider the coupling limit $J\to\infty$.

**Theorem 3.1 (unique weak limit without clustering).** As $J\to\infty$, $\mu_J$ converges weakly on cylinder events to
\[
\mu_\infty=\frac12\Big(\delta_{\sigma\equiv+1}+\delta_{\sigma\equiv-1}\Big).
\tag{3.7}
\]
The limit $\mu_\infty$ is translation invariant, reflection invariant and reflection positive at every bond, and satisfies every quartic exponential moment (all fields are bounded). Nevertheless
\[
\mathbb E_{\mu_\infty}[\sigma_0\sigma_n]=1\neq0
=\mathbb E_{\mu_\infty}[\sigma_0]\mathbb E_{\mu_\infty}[\sigma_n]
\qquad\text{for every }n\in\mathbb Z,
\tag{3.8}
\]
so clustering fails. Moreover
\[
r_J=-\log\tanh J\downarrow0\qquad(J\to\infty),
\tag{3.9}
\]
so the positive finite-$J$ gaps converge to $0$.

*Proof.* From (3.5), for every fixed finite cylinder set, the probability of a sign change across any fixed bond is $\asymp e^{-2J}\to0$; hence the spins in the cylinder become equal with probability tending to $1$, with sign asymptotically fair by the global $\sigma\mapsto-\sigma$ symmetry. This is convergence on every cylinder event to (3.7), which determines a probability measure via Kolmogorov's extension theorem. Each of the two constant configurations is fixed by translations and every reflection, so the mixture is invariant and RP: for a half-space function $F$, $\Theta F=F$ on a constant configuration and the expectation of $F\,\Theta F=|F|^2$ is nonnegative. Since $|\sigma_i|\le1$, any bounded functional of the field is bounded uniformly, so all quartic exponential moments hold for all $\theta$. Formula (3.8) follows from the two point masses, and (3.9) from $\tanh J\to1$. ∎

**Corollary 3.2 (logical separations).**

1. Reflection positivity + boundedness/quartic exponential moments do not force clustering (already the constant mixture above).
2. Uniqueness of the weak limit of a family does not force clustering of the limit: every sequence $J_k\to\infty$ has the same weak limit $\mu_\infty$, which fails clustering.
3. A sequence of measures can have unique finite-volume Gibbs specification, reflection positivity, bounded tails and a strictly positive mass gap for every finite parameter, yet converge to a nonclustering measure; hence no argument using only a fixed-parameter cluster expansion without uniformity as the parameter degenerates can control the singular limit.
4. Clustering and a positive gap coexist for every finite $J>0$; the gap can tend to zero while clustering holds at every finite $J$.

**Remark 3.3.** In the 2-state Markov kernel $Q_J$, the associated continuous-time two-state chain has generator with off-diagonal rate $c_J>0$ for $J<\infty$ and Dirichlet form
\[
\mathcal E_J(f,f)=\frac{1}{2}\sum_{x,y\in\{\pm1\}}\pi_x\,q_J(x,y)\,(f(x)-f(y))^2,
\tag{3.10}
\]
with stationary weights $\pi_x=1/2$ and symmetric off-diagonal rates $q_J(x,y)=q_J(y,x)>0$ for $J<\infty$ and $q_J\to0$ as $J\to\infty$; the Poincaré constant equals $r_J$ (up to the harmless constant-time normalization of the kernel). This is the finite-dimensional realization of the Dirichlet-form criterion in §4.

---

## 4. Spectral and Dirichlet-form criteria, and what the DGR bounds do not provide

### 4.1 General spectral criterion

Let $\mu$ satisfy (EM), (T) and (RP), and let $(\mathcal H_{\rm OS},\Omega,H_{\rm OS})$ be its OS data.

**Proposition 4.1.** The following hold.

1. $\mu$ has the cluster property (1.3) iff $\ker H_{\rm OS}=\mathbb C\Omega$.
2. $\mu$ has exponential clustering in the first coordinate direction for all half-space field vectors with a uniform rate $m>0$ iff $H_{\rm OS}$ has a spectral gap $m>0$ above $0$.
3. If a linear symmetric Markov semigroup $T(t)=e^{-tA}$ with invariant measure $\mu$ is used to realize the Euclidean time transfer and has a self-adjoint generator $A$, then its spectral gap equals the Poincaré constant
   \[
   \lambda_{\rm P}
   =\inf_{\substack{f\in\mathcal F,\ \int f^2d\mu>0\\ \int f\,d\mu=0}}
   \frac{\mathcal E(f,f)}{\int f^2\,d\mu},
   \tag{4.1}
   \]
   where $\mathcal E(f,g)=-\langle f,Ag\rangle_{L^2(\mu)}$. In this Markov realization, clustering is ergodicity/triviality of the harmonic space, while a mass gap is the strict Poincaré inequality.

*Proof.* Part 1 and 2 are the spectral theorem as in `smy4920nh/m7`, Proposition 5.1: $T(t)=e^{-tH_{\rm OS}}$ converges strongly as $t\to\infty$ to the orthogonal projection onto $\ker H_{\rm OS}$; absence of extra zero-energy vectors gives clustering; a positive lower edge gives exponential decay by Cauchy–Schwarz. Part 3 is the standard variational characterization of the spectral gap of a nonnegative self-adjoint Markov generator. ∎

### 4.2 Why the known fractional estimates are insufficient

The DGR/GH estimates provide:

* tightness and translation invariance;
* reflection positivity in all coordinate hyperplanes for $0<s\le1$;
* the weighted quartic exponential moment (1.1), hence OS0, non-degeneracy of moments, and distributional regularity;
* $B_3$ symmetry and parity;
* finite-volume FKG/GKS inequalities and the mean-zero fractional infrared bound
  \[
  \log\mathbb E_{\nu}\exp\Big(\sum_xh_x\phi_x\Big)\le\frac{1}{4M^3}\sum_{k\neq0}\frac{|\hat h(k)|^2}{q_\varepsilon(k)^{2s}},
  \qquad \sum_xh_x=0,
  \tag{4.2}
  \]
  in the DGR normalization (`smy4920nh/m4`), together with energy/covariance bounds for mean-zero test functions and the Green-function threshold $2s<d$.

All the mean-zero estimates are blind to the $k=0$ mode. The random-constant measure (prior Example 7.3) and the Ising limit (3.7) saturate this blindness: for mean-zero $h$, $\sum h_x\phi_x=0$ identically, so the infrared bound is trivially true for any amplitude, while clustering fails. Thus:

* No proof using only (EM), (T), (RP), $B_3$, and mean-zero infrared/energy bounds can imply clustering or a mass gap. Theorem 2.2 and Theorem 3.1 give stronger independent examples.
* At finite lattice volume the DGR quartic onsite term does penalize a constant mode by a factor growing like the volume, so the zero mode is not literally free; but the known bounds do not yield a uniform-in-volume positive lower bound on the time-transfer generator, nor a uniform Poincaré/Dirichlet inequality for the fractional Gibbs measure. Obtaining such a bound is exactly the missing analytic step.
* The sharp Green-function condition $2s<d$ controls finiteness of $G_s(0)$ and gives the algebraic kernel $|x|^{2s-d}$ as an upper comparison, not a lower bound for the interacting two-point function and not an exponential decay statement. Our measure shows that algebraic tails are fully compatible with clustering and all the listed estimates.
* The fractional $\Phi^4_2$ mass-gap theorem discussed in the prior synthesis uses the covariance class $(|p|^2+a)^{-s}$, which has a Bessel/exponentially decaying kernel and a genuine positive lower spectral edge; the DGR free covariance $(|p|^{2s}+m^2)^{-1}$ is different and has no finite-mass atom in its Källén–Lehmann measure for $0<s<1$ (`smy4920nh/m1`). Thus that $d=2$ mass-gap theorem does not transfer to the DGR covariance without a new interacting argument.

### 4.3 Where the local $s=1$ proofs use extra structure

For local $\Phi^4_3$ ($s=1$), the 2025–2026 high-temperature results prove far more:

* Duch–Hairer–Yi–Zhao (arXiv:2508.07776) prove global well-posedness of the infinite-volume dynamics in a weighted Besov space and, at high temperature/small coupling, exponential convergence of any two solutions driven by the same noise. This yields a unique invariant measure, all OS axioms including rotation and reflection, and exponential decay of correlations (hence a mass gap).
* Peroni–Weber (arXiv:2612.37339) prove, for every fixed local coupling $\lambda>0$ and every mass above the lattice critical mass, ergodicity with unique invariant measure, exponential convergence uniformly in the initial condition, OS invariance and clustering, and a mass gap. The proof combines a log-Sobolev inequality, a relative-entropy bound at time one and propagation-speed estimates, uniformly in lattice mesh and volume.

These proofs are local: they use the local Gibbs structure on the lattice, local log-Sobolev inequalities and local propagation speed estimates. The fractional spectral Laplacian $(-\Delta_\varepsilon)^s$ is a nonlocal long-range interaction with kernel $\asymp|x-y|^{-(d+2s)}$; no analogue of the required uniform log-Sobolev/relative-entropy estimates or of the propagation speed bound is known in the DGR window. The present counterexamples show that no soft argument from reflection positivity, quartic tails and mean-zero infrared bounds alone can substitute.

---

## 5. Conditional statements and open status for DGR accumulation points

The following are the precise implications that remain.

**Open.** Let $\nu$ be any accumulation point of the DGR lattice measures in $d=3$, $s\in(3/4,1]$ (or the $d=1,2$ analogues). It is not known whether $\nu$ clusters or has a mass gap.

**Conditional implications.**

1. If one proves a uniform-in-mesh-and-volume Poincaré/log-Sobolev inequality for the DGR transfer semigroup, then the Poincaré constant gives a positive OS mass gap and exponential clustering.
2. If one proves uniqueness of the infinite-volume Gibbs measure and a strong spatial mixing/decay estimate for cylinder functions, then clustering follows by the standard mixing-to-cluster implication; uniqueness alone is not enough without a mixing argument (and the limit example shows that even uniqueness of a weak limit does not imply clustering).
3. If one proves the full OS cluster property but not exponential decay, that already gives a vacuum-unique Wightman theory (once rotation invariance is also proved); our Theorem 2.2 shows that no mass gap should be expected to follow from clustering plus the DGR bounds alone.

No claim is made that the DGR accumulation points actually fail clustering or have zero mass gap. The counterexamples are logically consistent with the DGR bounds and are not asserted to be DGR prescriptions.

---

## 6. Verification, primary sources and novelty

**Deterministic verification.** `verify.py` uses Python 3 with SymPy and mpmath only and checks:

* the mixture identity (2.4) and positivity of the Fourier density of $e^{-\lambda|t|}$;
* $C(0)=1$, coordinate $B_3$ invariance, Lipschitz constant $6$, and anisotropy $C(1,0,0)=1/4$ versus $C(3^{-1/2},3^{-1/2},3^{-1/2})$;
* the general weight integral $W(b)=\int_{\mathbb R^3}(1+|x|)^{-2b}dx=4\pi\,\mathrm B(3,2b-3)$ for $b>3/2$, its value $W(2)=4\pi/3$, and the behavior $W(b)>4\pi/3$ for $3/2<b<2$ (with a symbolic or high-precision check at a sample point such as $b=8/5$);
* the fourth cumulant (2.13) at $v=1$ and its non-vanishing;
* the asymptotic coefficient and exponent in (2.12);
* the transfer-matrix eigenvalues, ratio $\tanh J$, positive gap $-\log\tanh J$ for sample $J>0$, and its limit $0$ as $J\to\infty$;
* the limiting two-point value $(\tanh J)^n\to1$ for fixed $n$ as $J\to\infty$.

The saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED.`

**Primary sources checked.**

* P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, JEMS 2026, arXiv:2303.18112v5. Abstract and statements of the constructed measure (translation invariant, reflection positive, quartic exponential tails) checked at arXiv.
* P. Duch, M. Hairer, J. Yi, W. Zhao, *Ergodicity of infinite volume $\Phi^4_3$ at high temperature*, arXiv:2508.07776 (2025). Abstract checked: global well-posedness, high-temperature exponential convergence of solutions, unique invariant measure, all OS axioms including rotations/reflections, exponential decay of correlations.
* J. Peroni, H. Weber, *Ergodicity of the infinite-volume $\Phi^4_3$ dynamics up to the critical temperature*, arXiv:2612.37339 (2026). Abstract checked: ergodicity and unique invariant measure above critical mass for every local coupling, exponential convergence, OS clustering and mass gap; proof uses Holley–Stroock/log-Sobolev/relative entropy/propagation speed.
* Prior repository syntheses: `results/fractional_qft_string_findings/README.md` and `results/fractional_interacting_qft_findings/README.md`, especially `smy4920nh/m7` (OS reduction/transfer criterion), `smy4920nh/m1` (KL/mass-gap cautions), `smy4920nh/m4` (infrared bounds and $2s<d$), and `smy4920nh/m5` (RP obstruction above $s=1$).

**Novelty relative to prior volumes.** The prior volume already contains the spectral criterion, the random-constant nonclustering example and an anisotropic mixing example. New here are: (i) the explicit bounded fractional-type Gaussian pushforward with clustering but a polynomial two-point tail, satisfying the DGR quartic exponential moment for all $\theta>0$ and every coordinate reflection positivity; (ii) the exact finite-state transfer family with gap $-\log\tanh J$ and unique nonclustering singular limit; (iii) the resulting sharp conclusion that clustering plus the entire DGR property/moment package used here still does not imply a mass gap. No novelty is claimed for the classical OS spectral criterion or for the cited local high-temperature theorems.

---

## References

[DGR] P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, J. Eur. Math. Soc. (2026), arXiv:2303.18112v5.

[DHYZ25] P. Duch, M. Hairer, J. Yi, W. Zhao, *Ergodicity of infinite volume $\Phi^4_3$ at high temperature*, arXiv:2508.07776 (2025).

[PW26] J. Peroni, H. Weber, *Ergodicity of the infinite-volume $\Phi^4_3$ dynamics up to the critical temperature*, arXiv:2612.37339 (2026).

[GH21] M. Gubinelli, M. Hofmanová, *A PDE construction of the Euclidean $\Phi^4_3$ quantum field theory*, Comm. Math. Phys. 384 (2021), 1–75, arXiv:1810.01700.

[OS73/75] K. Osterwalder, R. Schrader, *Axioms for Euclidean Green's functions I, II*, Comm. Math. Phys. 31 (1973), 83–112; 42 (1975), 281–305.

[EE79] J.-P. Eckmann, H. Epstein, *Time-ordered products and Schwinger functions*, Comm. Math. Phys. 64 (1979), 95–130.

[Prior m7] Repository report `results/fractional_interacting_qft_findings/swarm_smy4920nh_m7/report.md`.

[Prior m4] Repository report `results/fractional_interacting_qft_findings/swarm_smy4920nh_m4/report.md`.
