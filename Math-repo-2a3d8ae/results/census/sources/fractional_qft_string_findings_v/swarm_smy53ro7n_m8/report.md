# Lorentz-covariant fractional Dirac field in 3+1 dimensions: sharp positive-energy window, matrix Källén–Lehmann density, and canonical-CAR obstruction

**Swarm `smy53ro7n`, member `m8`, direction `d9` (target Q3).**

**Status.** This report contains complete proofs of Lemma 1, Theorems 1–3 and Corollary 4 below, together with a deterministic numerical verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). Imported classical and archived inputs are identified in §1, §8 and `sources.md`; the new content is listed there as well. No literature-priority claim is made.

---

## 0. Summary of results

Let Minkowski space be $\mathbb R^{1,3}$ with metric $\eta=\operatorname{diag}(1,-1,-1,-1)$ and Dirac matrices $\gamma^0,\gamma^1,\gamma^2,\gamma^3$ satisfying
$$\{\gamma^\mu,\gamma^\nu\}=2\eta^{\mu\nu}I_4,\qquad (\gamma^0)^\dagger=\gamma^0,\qquad (\gamma^j)^\dagger=-\gamma^j,$$
and write $\bar\psi=\psi^\dagger\gamma^0$, $p=(p^0,\mathbf p)$, $p^2=(p^0)^2-|\mathbf p|^2$, $p\!\!/=p^0\gamma^0-\sum_{j=1}^3p^j\gamma^j$. The Fourier convention is
$$f(x)=\int_{\mathbb R^4}\frac{d^4p}{(2\pi)^4}\,e^{-ip\cdot x}\,\widetilde f(p),\qquad \widetilde f(p)=\int_{\mathbb R^4}d^4x\,e^{ip\cdot x}f(x).$$

For $0<\alpha<2$ put
$$\Delta_\alpha:=2-\alpha,\qquad c_\alpha:=\frac{2^{-2\alpha}\Gamma(2-\alpha)}{\pi^2\Gamma(\alpha)}>0,\qquad
W_\alpha(t,\mathbf x):=c_\alpha\bigl(|\mathbf x|^2-(t-i0)^2\bigr)^{-\Delta_\alpha}. \tag{0.1}$$
The scalar distribution $W_\alpha$ is the archived Lorentz-covariant fractional scalar two-point function (Volume I, Part II, Theorem `p2:thm:KL` and Theorem `p2:thm:gff`); for $0<\alpha<1$ it has the exact Fourier transform and Källén–Lehmann representation
$$\widetilde W_\alpha(p)=2\sin(\pi\alpha)\,\theta(p^0)\theta(p^2)(p^2)^{-\alpha},\qquad
W_\alpha(x)=\int_0^\infty dm^2\,\rho_\alpha(m^2)\,W_m(x),\qquad
\rho_\alpha(m^2)=\frac{\sin(\pi\alpha)}{\pi}(m^2)^{-\alpha}. \tag{0.2}$$
We import (0.2) and the positivity/ghost classification of the scalar field from the archive; they are not re-proved here.

We associate with $W_\alpha$ the $4\times4$ spinor matrix distribution
$$S_\alpha(x):=i\gamma^\mu\partial_\mu W_\alpha(x). \tag{0.3}$$
Equivalently, directly in momentum space,
$$\widetilde S_\alpha(p)=i\gamma^\mu(-ip_\mu)\widetilde W_\alpha(p)
   =2\sin(\pi\alpha)\,\theta(p^0)\theta(p^2)(p^2)^{-\alpha}\,p\!\!/, \tag{0.4}$$
so that on the position-space side
$$S_\alpha(t,\mathbf x)
 =2i(2-\alpha)c_\alpha\bigl(|\mathbf x|^2-(t-i0)^2\bigr)^{-(3-\alpha)}
  \bigl((t-i0)\gamma^0-\gamma^1x^1-\gamma^2x^2-\gamma^3x^3\bigr). \tag{0.5}$$
At $\alpha=1$ one has $c_1=1/(4\pi^2)$ and
$S_1(x)=\frac{i}{2\pi^2}\bigl((t-i0)\gamma^0-\boldsymbol\gamma\cdot\mathbf x\bigr)\bigl(|\mathbf x|^2-(t-i0)^2\bigr)^{-2}$,
the standard free massless Dirac Wightman matrix function; in momentum space $2\sin(\pi\alpha)(p^2)^{-\alpha}\to2\pi\delta(p^2)$ distributionally as $\alpha\uparrow1$, so $\widetilde S_1(p)=2\pi\theta(p^0)\delta(p^2)p\!\!/$.

On the Euclidean side, let $\gamma_E^j$ be Hermitian matrices with $\{\gamma_E^j,\gamma_E^k\}=2\delta^{jk}I_4$, put $\mathscr D:=i\gamma_E^j\partial_j$ (so $\mathscr D^2=-\Delta_E=:A\ge0$), and define the fractional Dirac operator of order $2\alpha-1$
$$\mathscr D_\alpha:=\mathscr D\,A^{\alpha-1}=i\gamma_E^j\partial_j(-\Delta_E)^{\alpha-1}. \tag{0.6}$$
Its inverse covariance symbol is $(\gamma_E\cdot p)(p^2)^{-\alpha}$, whose boundary value is (0.4); at $\alpha=1$ one has $\mathscr D_1=\mathscr D$. (For $0<\alpha\le\frac12$ the operator $A^{2\alpha-1}$ has an infrared singularity at $p=0$; the Wightman statements below concern the covariance distribution on nonzero momentum, or equivalently a massive/infrared-regularized version followed by the massless limit.)

The main results are:

**Theorem 1 (positive-energy fractional Dirac generalized free field; $0<\alpha<1$).**
For every $0<\alpha<1$, the matrix distribution $S_\alpha$ in (0.3)–(0.5) is the two-point Wightman function of a Poincaré-covariant generalized free Dirac field $\psi_\alpha$ on a positive-definite Fock space. More precisely:
1. *Wightman positivity.* $\operatorname{supp}\widetilde S_\alpha\subset\overline{V_+}$ and, for every $p$ in the closed future cone,
   $$\gamma^0\widetilde S_\alpha(p)
   =2\sin(\pi\alpha)\,\theta(p^0)\theta(p^2)(p^2)^{-\alpha}\,\gamma^0p\!\!/ \tag{0.7}$$
   is Hermitian positive semidefinite. With $\alpha^j=\gamma^0\gamma^j$ (Hermitian, $(\alpha^j p^j)^2=|\mathbf p|^2I_4$) one has
   $$\gamma^0p\!\!/=p^0I_4-\sum_{j=1}^3p^j\alpha^j, \tag{0.8}$$
   whose eigenvalues are $p^0+|\mathbf p|$ and $p^0-|\mathbf p|$, each of multiplicity two. Both are $\ge0$ on the future cone; the massless boundary $p^0=|\mathbf p|$ has a two-dimensional null space.
2. *Hermiticity.* $S_\alpha(x)^\dagger=\gamma^0S_\alpha(-x)\gamma^0$.
3. *Poincaré covariance.* With the standard spinor lift $\Sigma(\Lambda)$ satisfying $\Sigma(\Lambda)\gamma^\mu\Sigma(\Lambda)^{-1}=\Lambda^\mu{}_\nu\gamma^\nu$, one has $S_\alpha(\Lambda x)=\Sigma(\Lambda)S_\alpha(x)\Sigma(\Lambda)^{-1}$ for every proper orthochronous $\Lambda$.
4. *Exact matrix Källén–Lehmann representation.*
   $$S_\alpha(x)=\int_0^\infty dm^2\,\rho_\alpha(m^2)\,S_m^{(0)}(x),
   \qquad S_m^{(0)}(x):=i\gamma^\mu\partial_\mu W_m(x), \tag{0.9}$$
   with the positive measure $\rho_\alpha(m^2)\,dm^2$ of (0.2). For each $m>0$, $S_m^{(0)}$ is itself a positive-energy spinor Wightman function ($\widetilde S_m^{(0)}(p)=2\pi\theta(p^0)\delta(p^2-m^2)p\!\!/$, and on shell $p^0=\sqrt{|\mathbf p|^2+m^2}$ gives $\gamma^0p\!\!/>0$). The measure has no atoms on $(0,\infty)$.
5. *Microcausality.*
   $$\bigl\{\psi_\alpha(x),\bar\psi_\alpha(y)\bigr\}
     =i\gamma^\mu\partial_\mu\bigl[W_\alpha(x-y)-W_\alpha(y-x)\bigr], \tag{0.10}$$
   which vanishes for spacelike $x-y$ because $W_\alpha(x-y)=W_\alpha(y-x)$ there. Thus the field is local in the Wightman/Bose–Fermi sense although its Euclidean kinetic operator is nonlocal.
6. *No sharp mass shell.* For $0<\alpha<1$ the spectral measure is absolutely continuous on $(0,\infty)$; hence the field is a continuum superposition of spinor generalized free fields, has no isolated mass hyperboloid, and cannot satisfy a nontrivial finite-order local free Dirac or Klein–Gordon equation.
7. *Massless Dirac limit.* $S_\alpha\to S_1$ distributionally as $\alpha\uparrow1$.

**Theorem 2 (ghost no-go; $1<\alpha<2$).**
For $1<\alpha<2$ the analytic continuation of the same fractional Dirac covariance has
$$\gamma^0\widetilde S_\alpha(p)
 =2\sin(\pi\alpha)\,\theta(p^0)\theta(p^2)(p^2)^{-\alpha}\,\gamma^0p\!\!/,$$
and on every future timelike momentum $p^0>|\mathbf p|>0$ both eigenvalues of $\gamma^0p\!\!/$ are strictly positive while $\sin(\pi\alpha)<0$. Hence $\gamma^0\widetilde S_\alpha(p)$ is strictly negative definite on the interior of the future cone; Wightman positivity fails. Consequently:
1. there is no positive-metric Poincaré-covariant Hilbert-space realization of a free spinor field with this two-point function;
2. the Euclidean covariance with symbol $(\gamma_E\cdot p)(p^2)^{-\alpha}$ is not reflection positive (otherwise Osterwalder–Schrader reconstruction would give a positive Wightman function);
3. the fractional Dirac covariance for $1<\alpha<2$ is a spinorial ghost, extending the archived scalar ghost theorem (`p2:thm:ghost`) to the spin-$1/2$ operator (0.6).

**Theorem 3 (equal-time/canonical-CAR obstruction; $0<\alpha<1$).**
Let $0<\alpha<1$ and let $\psi_\alpha$ be the field of Theorem 1.
1. For each fixed $m\ge0$, with the normalization $\widetilde W_m(p)=2\pi\theta(p^0)\delta(p^2-m^2)$,
   $$W_m(0,\mathbf x)-W_m(0,-\mathbf x)=0,\qquad
     \partial_t\bigl[W_m(t,\mathbf x)-W_m(-t,-\mathbf x)\bigr]_{t=0}=-i\,\delta^3(\mathbf x). \tag{0.11}$$
   Therefore, with a mass cutoff $m^2\le\Lambda^2$, the equal-time anticommutator obtained from (0.9)–(0.10) is
   $$\bigl\{\psi_\alpha(0,\mathbf x),\bar\psi_\alpha(0,\mathbf y)\bigr\}_{\Lambda}
     =C_\alpha(\Lambda)\,\gamma^0\,\delta^3(\mathbf x-\mathbf y), \tag{0.12}$$
   with
   $$C_\alpha(\Lambda)=\int_0^{\Lambda^2}dm^2\,\rho_\alpha(m^2)
     =\frac{\sin(\pi\alpha)}{\pi}\frac{\Lambda^{2(1-\alpha)}}{1-\alpha}
     \xrightarrow[\Lambda\to\infty]{}\infty. \tag{0.13}$$
   Thus there is no finite canonical equal-time anticommutator coefficient for any noninteger $0<\alpha<1$; the field has an ultraviolet-divergent canonical normalization. (At $\alpha\uparrow1$ with $\Lambda$ fixed, $C_\alpha(\Lambda)\to1$, consistent with the massless Dirac field.)
2. Equivalently, directly from (0.5), the equal-time matrix $S_\alpha(0,\mathbf x)$ behaves as
   $$S_\alpha(0,\mathbf x)=O\bigl(|\mathbf x|^{-5+2\alpha}\bigr),\qquad 0<\alpha<1, \tag{0.14}$$
   whose exponent satisfies $5-2\alpha>3$; it is more singular than a locally integrable vector-valued distribution on a fixed-time $\mathbb R^3$ slice. Only spacetime-smeared fields are distributions.
3. There is no nontrivial finite-order local differential operator $P(i\partial)\psi_\alpha=0$ compatible with the positive-energy support $p^2>0$: a local free equation would force $\operatorname{supp}\widetilde S_\alpha$ into the algebraic zero set of $\det P(p)$, whereas $\widetilde S_\alpha$ is a nonzero distribution on the open set $\{p^0>|\mathbf p|\}$.

**Corollary 4 (sharpness).**
Within the one-parameter family (0.3)–(0.6), $\alpha=1$ is the unique value in $(0,2)$ for which all of the following hold simultaneously: Wightman positivity, a sharp mass hyperboloid, a nontrivial finite-order local Dirac equation, and a finite canonical equal-time anticommutator with coefficient one. For $0<\alpha<1$ positivity and microcausality hold but the field is necessarily a generalized free field with continuous spectrum and a UV-divergent canonical equal-time normalization; for $1<\alpha<2$ positivity already fails.

---

## 1. Conventions, imported scalar input, and the spinor positivity criterion

### 1.1 The archived scalar input

We use the scalar Lorentz-covariant fractional field of Volume I, Part II (`results/fractional_qft_string_findings.tex`, §`p2:sec:gff`; `.ultramath/smy45encj/m2/report.tex`), in $n=4$ spacetime dimensions. For $0<\alpha<1$:
* $W_\alpha(t,\mathbf x)=c_\alpha(|\mathbf x|^2-(t-i0)^2)^{-(2-\alpha)}$ with $c_\alpha=2^{-2\alpha}\Gamma(2-\alpha)/(\pi^2\Gamma(\alpha))$;
* its exact Källén–Lehmann representation is (0.2) with $\rho_\alpha(m^2)=\frac{\sin\pi\alpha}{\pi}(m^2)^{-\alpha}>0$;
* its Fourier transform is $\widetilde W_\alpha(p)=2\sin(\pi\alpha)\theta(p^0)\theta(p^2)(p^2)^{-\alpha}$;
* it reconstructs a positive-energy, microcausal, Poincaré-covariant generalized free scalar field on a Fock space;
* for $1<\alpha<2$ the same analytic formula has $\sin\pi\alpha<0$, so the Källén–Lehmann weight is strictly negative and no positive spectral representation exists.

These facts are imported. In particular, we do not re-derive the scalar Riesz/Fourier transform or the scalar OS reconstruction. What is new here is the spinor matrix construction (0.3), its positivity criterion and exact matrix spectral representation, the Lorentz-covariant spinor reconstruction, the equal-time divergence, and the sharpness statement.

### 1.2 Spinor Wightman positivity

For a translation-invariant free Dirac field $\psi$ on $\mathbb R^{1,3}$ with two-point function
$S_{\alpha\beta}(x-y)=\langle0|\psi_\alpha(x)\bar\psi_\beta(y)|0\rangle$,
the general Wightman positivity condition for the free field is that for all smooth compactly supported spinor test functions $f$,
$$\int_{\mathbb R^4}\frac{d^4p}{(2\pi)^4}\,
  \widehat f(p)^\dagger\,\gamma^0\,\widetilde S(p)\,\widehat f(p)\ \ge0 . \tag{1.1}$$
Indeed, with the Dirac-conjugate test spinor $\bar f=f^\dagger\gamma^0$ and the smeared field $\Psi(f)^\dagger=\int d^4y\,f_\beta(y)\bar\psi_\beta(y)$, the squared norm $\|\Psi(f)^\dagger\Omega\|^2$ is exactly the left side of (1.1) (after translating $x-y$ to $x$). Consequently a necessary—and for free fields sufficient when combined with the Hermiticity and spectrum conditions—positivity requirement is that $\gamma^0\widetilde S(p)$ be a positive semidefinite Hermitian matrix distribution on the future cone. We use this criterion in the form of the following standard lemma.

**Lemma 1 (positive-energy spinor two-point functions).**
Let $S=(S_{\alpha\beta})$ be a tempered $4\times4$ matrix distribution on $\mathbb R^{1,3}$ satisfying:
1. $S(x)^\dagger=\gamma^0 S(-x)\gamma^0$;
2. $\operatorname{supp}\widetilde S\subset\overline{V_+}$;
3. $\gamma^0\widetilde S(p)\ge0$ as a positive semidefinite Hermitian matrix distribution on $\overline{V_+}$.

Then $S$ is the particle two-point function of a Poincaré-covariant generalized free Dirac field on a positive-metric Fock space with positive-energy spectrum. If in addition the antiparticle spectral matrix is chosen positive (for our $S_\alpha$ below, equal to the particle one) and the resulting fermionic anticommutator vanishes for spacelike separations, the reconstructed free field is microcausal.

*Proof.* This is the Wightman reconstruction theorem for free spinor fields (Streater–Wightman; see `sources.md`), applied to the family of truncated positive measures and their closure; equivalently, the matrix-valued Källén–Lehmann representation constructed explicitly in Theorem 1 below produces the Fock space directly as a direct integral of positive-energy spinor one-particle spaces. The Hermiticity relation gives $\bar\psi=\psi^\dagger\gamma^0$ and the correct adjoint; the support condition gives the spectrum condition; positivity of $\gamma^0\widetilde S$ gives positive norm for smeared fields. The antiparticle spectral matrix is an independent positive datum for a general complex Dirac field; choosing it positive and verifying spacelike vanishing of the anticommutator gives microcausality (done explicitly in §3.4 for (0.3)). $\square$

In our application, conditions 1–3 are checked in §2 and microcausality in §3.4 by an explicit distribution identity.

---

## 2. The fractional Dirac covariance and its positivity eigenvalues

Define $S_\alpha$ by (0.3) for $0<\alpha<1$ (and by analytic continuation for $1<\alpha<2$). For $0<\alpha<1$, $W_\alpha$ is a tempered distribution and $\partial_\mu W_\alpha$ is well-defined; the explicit form (0.5) follows by differentiating (0.1):
$$\partial_t W_\alpha=2\Delta_\alpha c_\alpha\,(t-i0)\bigl(|\mathbf x|^2-(t-i0)^2\bigr)^{-\Delta_\alpha-1},$$
$$\partial_{x^j}W_\alpha=-2\Delta_\alpha c_\alpha\,x^j\bigl(|\mathbf x|^2-(t-i0)^2\bigr)^{-\Delta_\alpha-1}. \tag{2.1}$$
Multiplying by $i\gamma^\mu$ with $\mu=0,1,2,3$ gives (0.5), and the Fourier transform gives (0.4) using the imported scalar formula (0.2). (The identity $\widetilde{\partial_\mu f}(p)=-ip_\mu\widetilde f(p)$ in our Fourier convention gives $i\gamma^\mu(-ip_\mu)=p\!\!/$.)

### 2.1 Eigenvalues of $\gamma^0 p\!\!/$ and positivity

Write $p=(p^0,\mathbf p)\in\mathbb R^{1,3}$. Since $\gamma^0p\!\!/=p^0I_4-\sum_jp^j\gamma^0\gamma^j$, define $\alpha^j:=\gamma^0\gamma^j$. The matrices $\alpha^j$ are Hermitian (because $\gamma^0$ is Hermitian and $\gamma^j$ is anti-Hermitian, and they anticommute) and satisfy
$$(\alpha^j p^j)^2=\frac12\{\alpha^j,\alpha^k\}p^jp^k=|\mathbf p|^2I_4. \tag{2.2}$$
Thus the eigenvalues of $\alpha\cdot\mathbf p$ are $\pm|\mathbf p|$, each with multiplicity two, and the eigenvalues of $\gamma^0p\!\!/$ are
$$p^0\pm|\mathbf p|,\qquad\text{each of multiplicity two.} \tag{2.3}$$
For $p$ in the closed future cone ($p^0\ge|\mathbf p|$), both are nonnegative. For $p$ in the open future timelike cone ($p^0>|\mathbf p|$), both are strictly positive. This is the crucial difference between the spinor and scalar cases: in the scalar case positivity requires only $\sin(\pi\alpha)>0$; here it also requires the matrix $\gamma^0p\!\!/$ to be positive semidefinite, which is precisely (2.3).

Combining (2.3) with (0.4) gives, for every $p$ in the future cone,
$$\gamma^0\widetilde S_\alpha(p)
=2\sin(\pi\alpha)\,\theta(p^0)\theta(p^2)(p^2)^{-\alpha}\,\gamma^0p\!\!/, \tag{2.4}$$
whose eigenvalues are $2\sin(\pi\alpha)(p^2)^{-\alpha}(p^0\pm|\mathbf p|)$, each of multiplicity two. The overall scalar $2\sin(\pi\alpha)(p^2)^{-\alpha}$ is positive when $0<\alpha<1$ (the singularity at $p^2=0$ is locally integrable for $0<\alpha<1$, so (2.4) defines a positive matrix measure on the closed cone). Hence condition 3 of Lemma 1 holds. When $1<\alpha<2$, $\sin(\pi\alpha)<0$, and on the open timelike cone both eigenvalues $p^0\pm|\mathbf p|$ are strictly positive, so both eigenvalues of $\gamma^0\widetilde S_\alpha(p)$ are strictly negative; positivity fails. This proves the spectral part of Theorem 2.

### 2.2 Hermiticity

For $0<\alpha<1$, $W_\alpha(x)^*=W_\alpha(-x)$ because the boundary value $t-i0$ is replaced by $t+i0$ under complex conjugation, which is the value at $(-t,-\mathbf x)$. Since $(\gamma^\mu)^\dagger=\gamma^0\gamma^\mu\gamma^0$ and $\partial_\mu$ is real,
$$S_\alpha(x)^\dagger
=\bigl(i\gamma^\mu\partial_\mu W_\alpha(x)\bigr)^\dagger
=-i\,\gamma^0\gamma^\mu\gamma^0\,\partial_\mu W_\alpha(-x).
$$
On the other hand, by the chain rule applied to $y=-x$,
$$S_\alpha(-x)=i\gamma^\mu\partial_\mu^{y}W_\alpha(y)\big|_{y=-x}
=-i\gamma^\mu\partial_\mu^{x}W_\alpha(-x),$$
so
$$\gamma^0S_\alpha(-x)\gamma^0
=-i\gamma^0\gamma^\mu\gamma^0\partial_\mu^x W_\alpha(-x)=S_\alpha(x)^\dagger. \tag{2.5}$$
This proves condition 1 of Lemma 1 and Theorem 1(2).

### 2.3 Lorentz covariance

The scalar $W_\alpha$ is Lorentz invariant: $W_\alpha(\Lambda x)=W_\alpha(x)$ for every proper orthochronous $\Lambda$, since $|\mathbf x|^2-(t-i0)^2$ is invariant away from the cut with the proper boundary prescription. Let $\Sigma(\Lambda)$ be the standard spinor lift satisfying
$\Sigma(\Lambda)\gamma^\mu\Sigma(\Lambda)^{-1}=\Lambda^\mu{}_\nu\gamma^\nu$ in the convention where the matrix acts on covariant components. By the chain rule
$$S_\alpha(\Lambda x)
=i\gamma^\mu\frac{\partial}{\partial(\Lambda x)^\mu}W_\alpha(\Lambda x)
=i(\Lambda^\mu{}_\nu\gamma^\nu)\partial_\nu W_\alpha(x)
=\Sigma(\Lambda)S_\alpha(x)\Sigma(\Lambda)^{-1}. \tag{2.6}$$
This proves Theorem 1(3). (For a boost of rapidity $\eta$ along the $z$-axis, $\Sigma=\exp[-\frac{\eta}{2}\gamma^0\gamma^3]$; this is checked numerically in `verify.py`.)

---

## 3. Proof of Theorem 1 (the positive window $0<\alpha<1$)

### 3.1 Spectrum and positivity

By (0.4), $\widetilde S_\alpha$ is supported on
$\{p^0\ge0,\ p^2\ge0\}=\overline{V_+}$. By §2.1, $\gamma^0\widetilde S_\alpha(p)\ge0$. Together with the Hermiticity relation (2.5), this gives conditions 1–3 of Lemma 1. $\square$

### 3.2 Exact matrix Källén–Lehmann representation

Using the imported scalar representation (0.2) for $0<\alpha<1$,
$$S_\alpha(x)=i\gamma^\mu\partial_\mu W_\alpha(x)
=\int_0^\infty dm^2\,\rho_\alpha(m^2)\,i\gamma^\mu\partial_\mu W_m(x). \tag{3.1}$$
This is (0.9); the interchange of derivative and the positive integral is justified distributionally because the scalar identity holds in $\mathcal S'$ for $0<\alpha<1$ and $W_m$ depends smoothly on $m$ in the sense of distributions. Set $S_m^{(0)}(x):=i\gamma^\mu\partial_\mu W_m(x)$. Its Fourier transform is
$$\widetilde S_m^{(0)}(p)=2\pi\theta(p^0)\delta(p^2-m^2)p\!\!/. \tag{3.2}$$
For $m>0$ the support is the mass hyperboloid $p^0=\sqrt{|\mathbf p|^2+m^2}$, on which $p^0>|\mathbf p|$; hence $\gamma^0p\!\!/$ has strictly positive eigenvalues $p^0\pm|\mathbf p|$. At $m=0$ the eigenvalues are $2|\mathbf p|$ and $0$, giving the usual two-dimensional massless physical subspace. Thus every $S_m^{(0)}$ is a positive-energy spinor Wightman function, and the superposition (3.1) is a positive matrix-valued Källén–Lehmann representation.

### 3.3 Direct Fock construction and no sharp mass shell

One may construct the field explicitly as a direct integral. The one-particle space is the completion of compactly supported spinor test functions with inner product
$$\langle f,g\rangle
=\int_0^\infty dm^2\,\rho_\alpha(m^2)\!
 \int_{\mathbb R^4}\frac{d^4p}{(2\pi)^4}\,
 2\pi\theta(p^0)\delta(p^2-m^2)\,
 \widehat f(p)^\dagger\gamma^0p\!\!/\widehat g(p) \ge0. \tag{3.3}$$
The integrand is positive semidefinite by (2.3), and it is strictly positive for $m>0$ on the timelike hyperboloid. The fermionic Fock space is the antisymmetric Fock space over the direct sum of this particle one-particle space and the identical antiparticle one-particle space (the antiparticle spectral matrix is chosen equal to the particle one, as in §3.4); the field is the standard free field with matrix spectral density $\rho_\alpha(m^2)p\!\!/(2\pi)$ (the usual fermionic KL formula). Positivity of (3.3) gives a positive-metric Hilbert space; the spectral support in $\overline{V_+}$ and the Poincaré action give positive energy and covariance. This also proves positivity directly, without invoking abstract reconstruction. Since (0.5) decays as $|x|^{-(5-2\alpha)}$ at large spacelike separation (in particular tends to zero), the reconstructed vacuum is unique and clustering holds.

Since $\rho_\alpha(m^2)=\frac{\sin\pi\alpha}{\pi}(m^2)^{-\alpha}$ is absolutely continuous on $(0,\infty)$ with no atoms, the spectral measure has no isolated mass shell. A finite-order local free equation $P(i\partial)\psi_\alpha=0$ with a nonzero matrix polynomial $P$ would force every Fourier mode of $\widetilde S_\alpha$ into the algebraic zero set $\{\det P(p)=0\}$. But (0.4) is nonzero on the open set $\{p^0>|\mathbf p|\}$ (as a distribution it has support on the whole closed cone, with smooth density on the timelike interior); this is impossible for a nontrivial polynomial whose zero set has empty interior. Thus no such local equation exists. This proves Theorem 1(4)–(6).

### 3.4 Microcausality

For $0<\alpha<1$, the scalar Pauli–Jordan distribution
$$\Delta_\alpha(z):=W_\alpha(z)-W_\alpha(-z)
  =\int_0^\infty dm^2\,\rho_\alpha(m^2)\Delta_m(z),\qquad
\Delta_m(z):=W_m(z)-W_m(-z), \tag{3.4}$$
is well-defined and each $\Delta_m$ is supported in the closed causal cone (the standard free scalar microcausality for mass $m$). Since $\rho_\alpha(m^2)\,dm^2$ is a positive measure, the superposition is also supported in the causal cone; equivalently, $W_\alpha(z)=W_\alpha(-z)$ for spacelike $z$ directly from (0.1), because then $|\mathbf z|^2-(z^0-i0)^2>0$ is real and unchanged under $z\mapsto-z$.

For our derivative spinor field we choose, for each mass $m$, the antiparticle spectral matrix equal to the particle one,
$\widetilde R_m(p)=2\pi\theta(p^0)\delta(p^2-m^2)p\!\!/$; it is positive by (2.3), and the corresponding antiparticle Wightman function is $S_m^{(0)}(-x)$. (For a general complex Dirac field the antiparticle spectral matrix is an independent positive datum; here this symmetric choice is the one compatible with the scalar derivative representation.) Since $\gamma^0p\!\!/$ is positive semidefinite on the mass shell, it has a positive square-root factorization $\gamma^0p\!\!/=\sum_\sigma u_\sigma(p)u_\sigma(p)^\dagger$ (four polarizations for $m>0$, two at $m=0$); the same holds for the identical antiparticle matrix, so the standard free fermionic oscillator algebra exists. Then the fermionic anticommutator is obtained from the KL representation (3.1) and the standard free-field identity for each pair $S_m^{(0)},R_m$:
$$\bigl\{\psi_\alpha(x),\bar\psi_\alpha(y)\bigr\}
=\int_0^\infty dm^2\,\rho_\alpha(m^2)\,
  i\gamma^\mu\partial_\mu\bigl[W_m(x-y)-W_m(y-x)\bigr]
=i\gamma^\mu\partial_\mu\Delta_\alpha(x-y). \tag{3.5}$$
The sign is fixed by the canonical equal-time normalization (checked from (5.3) below: at $m=0$ it gives $+\gamma^0\delta^3$). Because $\Delta_\alpha$ is supported in the closed causal cone, so is its derivative; hence (3.5) vanishes for spacelike $x-y$. This proves Theorem 1(5) and microcausality in Lemma 1.

*Remark (spin-statistics).* The anticommutator is causal and the commutator is nonzero; the field is fermionic. The standard spin-statistics relation is satisfied in the sense that the antisymmetric Wightman function is built from the positive-energy spinor KL measure; no negative-norm ghost appears for $0<\alpha<1$. What fails to be canonical is not positivity or causality, but locality of the equation of motion and the ultraviolet finiteness of the equal-time anticommutator (Theorem 3).

### 3.5 Normalization and $\alpha\to1$ limit

At $\alpha=1$, $c_1=1/(4\pi^2)$, and (0.4) as a distribution is obtained from the scalar limit $2\sin(\pi\alpha)(p^2)^{-\alpha}\to2\pi\delta(p^2)$ as $\alpha\uparrow1$: for any test function $h$ in $u=p^2$,
$$\int_0^\infty 2\sin(\pi\alpha)u^{-\alpha}h(u)\,du
\longrightarrow 2\pi h(0) \qquad(\alpha\uparrow1), \tag{3.6}$$
because writing $\alpha=1-\varepsilon$, $2\sin(\pi\varepsilon)u^{-1+\varepsilon}$ is an approximate delta at $0$ (its integral against $1$ over $(0,\infty)$ equals $2\pi$ for every $\varepsilon>0$). Then $\widetilde S_1(p)=2\pi\theta(p^0)\delta(p^2)p\!\!/$ and $S_1$ is the standard free massless Dirac Wightman function. This proves Theorem 1(7).

---

## 4. Proof of Theorem 2 (ghost no-go for $1<\alpha<2$)

For $1<\alpha<2$, the formula (0.4) is the analytic continuation of the Euclidean covariance, understood distributionally by the same boundary-value prescription; on test functions supported in the open timelike cone $p^0>|\mathbf p|>0$ it is an ordinary smooth function of $p$, since $p^2>0$. On this set, by (2.3),
$$\gamma^0\widetilde S_\alpha(p)
=2\sin(\pi\alpha)\,(p^2)^{-\alpha}\bigl(p^0I_4-\alpha\cdot\mathbf p\bigr),$$
whose eigenvalues are $2\sin(\pi\alpha)(p^2)^{-\alpha}(p^0\pm|\mathbf p|)$. Because $\sin(\pi\alpha)<0$ for $1<\alpha<2$ and $p^0\pm|\mathbf p|>0$, both eigenvalues are strictly negative for every $p$ in the open future timelike cone. Therefore for any spinor test function $f$ with $\widehat f$ supported in a small ball inside $\{p^0>|\mathbf p|\}$,
$$\int \widehat f(p)^\dagger\gamma^0\widetilde S_\alpha(p)\widehat f(p)\,dp<0
\qquad\text{(unless $f=0$).}$$
This violates (1.1); no positive-metric Wightman field can have this two-point function. If the Euclidean covariance were reflection positive, Osterwalder–Schrader reconstruction would provide a positive Wightman function whose analytic continuation is $\widetilde S_\alpha$, a contradiction; hence the Euclidean fractional Dirac covariance is not reflection positive for $1<\alpha<2$.

Equivalently, the discontinuity of the spinor Feynman propagator on the timelike cut has the opposite sign from a positive spectral density, exactly as in the archived scalar theorem `p2:thm:ghost`; the spinor $\gamma^0p\!\!/$ factor is positive rather than sign-changing on the future cone, so it cannot repair the negative scalar weight $\sin(\pi\alpha)<0$. This proves Theorem 2. $\square$

---

## 5. Proof of Theorem 3 (canonical-CAR obstruction for $0<\alpha<1$)

### 5.1 Equal-time anticommutator from the KL representation

Fix $m\ge0$ and use the normalized scalar Wightman function
$$W_m(t,\mathbf x)=\int\frac{d^3p}{(2\pi)^3\,2\omega_m(p)}\,e^{-i\omega_m(p)t+i\mathbf p\cdot\mathbf x},\qquad \omega_m(p)=\sqrt{|\mathbf p|^2+m^2}. \tag{5.1}$$
Then
$$\Delta_m(t,\mathbf x)=W_m(t,\mathbf x)-W_m(-t,-\mathbf x)
=\int\frac{d^3p}{(2\pi)^3\,2\omega_m(p)}
  \bigl(e^{-i\omega_m t+i\mathbf p\cdot\mathbf x}-e^{i\omega_m t-i\mathbf p\cdot\mathbf x}\bigr). \tag{5.2}$$
At $t=0$ the integrand is $e^{i\mathbf p\cdot\mathbf x}-e^{-i\mathbf p\cdot\mathbf x}$, which is odd in $\mathbf p$ and integrates to zero; hence $\Delta_m(0,\mathbf x)=0$ as a distribution in $\mathbf x$, and all spatial derivatives vanish at $t=0$. The time derivative at $t=0$ is
$$\partial_t\Delta_m(0,\mathbf x)
=\int\frac{d^3p}{(2\pi)^3\,2\omega_m(p)}
  (-i\omega_m-i\omega_m)e^{i\mathbf p\cdot\mathbf x}
=-i\int\frac{d^3p}{(2\pi)^3}e^{i\mathbf p\cdot\mathbf x}
=-i\,\delta^3(\mathbf x). \tag{5.3}$$
Note that (5.3) is independent of $m$: the factor $\omega_m$ cancels against the measure $2\omega_m$. Using (3.5),
$$\bigl\{\psi_\alpha(0,\mathbf x),\bar\psi_\alpha(0,\mathbf y)\bigr\}
=\int_0^\infty dm^2\,\rho_\alpha(m^2)\,
  i\gamma^0\partial_t\Delta_m(0,\mathbf x-\mathbf y)
=\left(\int_0^\infty dm^2\,\rho_\alpha(m^2)\right)\gamma^0\delta^3(\mathbf x-\mathbf y). \tag{5.4}$$
The integral diverges at large mass for every $0<\alpha<1$. With a mass cutoff $m^2\le\Lambda^2$,
$$\int_0^{\Lambda^2}\frac{\sin(\pi\alpha)}{\pi}(m^2)^{-\alpha}\,dm^2
=\frac{\sin(\pi\alpha)}{\pi}\frac{(\Lambda^2)^{1-\alpha}}{1-\alpha}
=\frac{\sin(\pi\alpha)}{\pi}\frac{\Lambda^{2(1-\alpha)}}{1-\alpha}. \tag{5.5}$$
Since $1-\alpha>0$, this grows like $\Lambda^{2(1-\alpha)}\to\infty$. This proves (0.12)–(0.13). At $\alpha\uparrow1$ with $\Lambda$ fixed, writing $\alpha=1-\varepsilon$ gives
$\frac{\sin(\pi\varepsilon)}{\pi}\frac{\Lambda^{2\varepsilon}}{\varepsilon}\to1$, matching the canonical coefficient of the massless Dirac field. $\square$

### 5.2 Short-distance form

From (0.5), at $t=0$,
$$S_\alpha(0,\mathbf x)
=2i(2-\alpha)c_\alpha|\mathbf x|^{-2(3-\alpha)}
 \bigl(-\gamma^1x^1-\gamma^2x^2-\gamma^3x^3\bigr)
=O\bigl(|\mathbf x|^{-5+2\alpha}\bigr). \tag{5.6}$$
For $0<\alpha<1$ the exponent satisfies $5-2\alpha>3$, so the singularity at $\mathbf x=0$ is stronger than that of a locally integrable vector-valued function on $\mathbb R^3$ (whose homogeneous degree must exceed $-3$). In particular, the fixed-time two-point function is not a distribution on the equal-time slice; only its spacetime smearing is. This is the position-space counterpart of the divergence (5.5). At $\alpha=1$, the exponent is $3$ and the standard distributional massless Dirac structure appears.

### 5.3 No local finite-order equation and sharpness

For $0<\alpha<1$, the KL measure $\rho_\alpha(m^2)\,dm^2$ is continuous on $(0,\infty)$. Thus the support of $\widetilde S_\alpha$ is not contained in a finite union of mass hyperboloids $p^2=m_j^2$. If a local finite-order equation $P(i\partial)\psi_\alpha=0$ with matrix polynomial $P$ held, then $\widetilde S_\alpha(p)$ would be supported in $\{\det P(p)=0\}$. But $\widetilde S_\alpha(p)=2\sin(\pi\alpha)(p^2)^{-\alpha}p\!\!/$ is a nonzero smooth matrix-valued density on the open set $p^2>0$, an open subset of $\mathbb R^4$; it cannot be supported in the algebraic hypersurface $\{\det P=0\}$ unless $\det P\equiv0$ and $P\equiv0$. Hence no nontrivial local finite-order equation exists.

Finally, at $\alpha=1$ all properties hold simultaneously: $S_1$ is the standard massless Dirac two-point function, supported on the sharp cone $p^2=0$ (in the sense of the delta distribution $\delta(p^2)$), satisfies the local massless Dirac equation $i\gamma^\mu\partial_\mu\psi=0$, has the canonical equal-time anticommutator $\gamma^0\delta^3$ with coefficient one (which is the $\alpha\uparrow1$ limit of (5.5) and also the direct massless calculation), and is positive semidefinite with the standard two-dimensional physical subspace. For $0<\alpha<1$ positivity holds but (5.5)–(5.6) and the continuity of the spectral measure exclude finite canonical CAR, sharp mass and local equation; for $1<\alpha<2$ Theorem 2 excludes positivity. This proves Corollary 4. $\square$

---

## 6. Relation to the archived Lorentzian fractional Dirac model and to other archive results

The archived Volume I, Part II (`p2:sec:dirac`) studies a **preferred-frame** space-fractional Dirac Hamiltonian $H_s=\operatorname{sgn}(D)|D|^s+\mu\beta$. It has positive energy and canonical CAR, but its spectrum leaves the forward light cone for every $0<s<1$, so it is neither Poincaré covariant nor microcausal; only $s=1$ is Lorentzian local. The present report treats the complementary **Lorentz-covariant** construction: the covariant fractional Dirac covariance (0.3)–(0.6) is positive and microcausal for $0<\alpha<1$, but is necessarily a generalized free field with continuous mass spectrum, no sharp mass shell and a UV-divergent equal-time anticommutator. For $1<\alpha<2$ it inherits the scalar Källén–Lehmann ghost obstruction.

This is different from the archived Euclidean fractional Dirac spectral geometry on round spheres and flat tori (Volume III `m7`, Volume IV `m7`), which computes zeta functions, eta invariants and determinants of Euclidean spectral fractional Dirac operators; no Lorentzian Wightman positivity, spinor KL density or causal commutator is asserted there. It is also different from the archived preferred-frame Fock quantization and from the scalar Lorentz-covariant field of Volume I, whose KL representation we import but whose spinor matrix positivity, Hermiticity relation, microcausality identity and canonical-CAR divergence are new.

---

## 7. Deterministic verification

`verify.py` uses `sympy` for exact symbolic matrix algebra and `mpmath` at fixed precision (`mp.mp.dps = 50`), with fixed finite grids and no randomness. It checks:

1. the Clifford algebra $\{\gamma^\mu,\gamma^\nu\}=2\eta^{\mu\nu}I_4$, Hermiticity/anti-Hermiticity of $\gamma^0,\gamma^j$, and $\gamma^0\gamma^j$ Hermiticity;
2. the eigenvalues of $\gamma^0p\!\!/$ equal $p^0\pm|\mathbf p|$ (each twice) symbolically for a general spatial direction and numerically on a fixed grid;
3. positivity of $\gamma^0\widetilde S_\alpha$ for $0<\alpha<1$ on a grid of future timelike momenta (the massless null cone is checked separately through the eigenvalues of $\gamma^0p\!\!/$) and strict negativity for $1<\alpha<2$;
4. the exact Fourier/position formulas (0.4)–(0.5) (differentiation identity (2.1) symbolically, and numerical evaluation at sample points);
5. Hermiticity $S_\alpha(x)^\dagger=\gamma^0S_\alpha(-x)\gamma^0$ numerically for several $\alpha$ and points; Lorentz covariance under a boost with $\Sigma=\exp[-\frac{\eta}{2}\gamma^0\gamma^3]$; and spacelike vanishing of (0.10);
6. the $\alpha\uparrow1$ distribution limit (3.6) against test functions $h(u)=e^{-u}$ and $h(u)=e^{-2u}(1+u)$, and the exact massless $\alpha=1$ position formula;
7. the cutoff integral (5.5) symbolically and numerically, its divergence and its $\alpha\uparrow1$ limit;
8. the exact per-mass equal-time identity (5.3) (the $m$-independent integrand calculation $\partial_t\Delta_m(0,\mathbf x)=-i\delta^3$) and the short-distance exponent (5.6);
9. the KL density positivity/negativity signs for rational values $\alpha=\frac15,\frac14,\frac13,\frac12,\frac23,\frac34,\frac45,\frac65,\frac43,\frac32,\frac74$.

The saved output `verify_output.txt` records each pass line and ends in `ALL CHECKS PASSED`. Numerical checks corroborate the analytic proofs and do not replace them.

---

## 8. What is proved here, what is imported, and what is not claimed

**New results of this report.**
1. The Lorentz-covariant spinor distribution $S_\alpha=i\gamma^\mu\partial_\mu W_\alpha$ associated with the fractional Dirac operator $\mathscr D_\alpha=\mathscr D(-\Delta_E)^{\alpha-1}$, its momentum and position forms, and the matrix positivity criterion.
2. The exact spinor Källén–Lehmann representation (0.9) with positive continuous matrix measure for $0<\alpha<1$, and the direct positive-metric Fock construction (3.3).
3. The proof that $S_\alpha$ satisfies the spinor Wightman axioms (positivity, Hermiticity, Poincaré covariance, spectrum condition, microcausality via (0.10)) for $0<\alpha<1$, including the exact eigenvalues (2.3)–(2.4).
4. The spinor ghost no-go for $1<\alpha<2$, including the strict negative definiteness of $\gamma^0\widetilde S_\alpha$ on the interior timelike cone and the resulting non-reflection-positivity of the Euclidean covariance.
5. The equal-time/canonical-CAR obstruction: the exact cutoff coefficient (5.5), the short-distance exponent (5.6), the absence of a finite canonical equal-time anticommutator, and the no-local-equation result; the sharpness statement Corollary 4.
6. The explicit $\alpha\uparrow1$ massless Dirac limit and all deterministic numerical checks in `verify.py`.

**Imported / archived / classical.**
* Scalar Lorentz-covariant fractional field $W_\alpha$, its Fourier transform, KL weight, positivity for $0<\alpha<1$ and ghost sign for $1<\alpha<2$: archived Volume I, Part II (`p2:sec:gff`, Theorem `p2:thm:KL`, `p2:thm:gff`, `p2:thm:ghost`; `.ultramath/smy45encj/m2/report.tex`), with the scalar Riesz/Fourier identity from Gel'fand–Shilov.
* Free spinor Wightman axioms, Wightman reconstruction, spin-statistics and matrix positivity criterion: Streater–Wightman, Bogoliubov–Logunov–Oksak–Todorov, and standard textbooks (see `sources.md`).
* Explicit $4\times4$ Dirac matrices, Clifford algebra, Fourier transform conventions, elementary distribution theory, Gamma function identities and the standard free field Pauli–Jordan formulas: classical.
* The archived preferred-frame fractional Dirac Hamiltonian and Euclidean fractional Dirac spectral geometry (Volume I Part II; Volume III/IV `m7`) are cited only for comparison; no result of this report uses their spectral formulas, and none of their results is re-proved.

**Not claimed.**
* No claim of literature priority; the construction is a self-contained consequence of the archived scalar KL formula and standard free-field theory.
* Only the natural one-parameter fractional Dirac covariance (0.3)–(0.6) is treated. Other definitions of "fractional Dirac" (Caputo/Riemann–Liouville component derivatives, higher-order roots, matrix-valued symbols with identity structure, preferred-frame operators) are not covered.
* No interacting fractional Dirac theory, no gauge coupling, no local stress tensor, and no claim about string worldsheets or curved spacetimes.
* For $\alpha\ge2$ or $\alpha\le0$ no claim is made; the boundary cases $\alpha=1$ (massless Dirac) and $\alpha=0$ (not treated; non-tempered) require separate treatment. The statements are infrared-regularized/mean-zero where the operator $A^{2\alpha-1}$ has a low-momentum singularity.
* Numerical verification is corroborating only; the proofs in §§1–5 are analytic.

### Files
* `report.md` (this file)
* `sources.md`
* `verify.py`
* `verify_output.txt`
