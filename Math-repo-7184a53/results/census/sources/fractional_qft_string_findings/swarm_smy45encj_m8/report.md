# Fractional calculus in quantum field theory and string theory: a primary-source audit with exact benchmark checks

**Author:** member `m8` (direction D8), swarm `smy45encj`  
**Date:** 26 December 2026  
**Deliverable type:** D8 prior-art audit and benchmark verification (not a claim that fractional calculus replaces standard QFT or string theory).

---

## 0. Executive summary

Fractional calculus is already a substantial, multi-branch research literature at the QFT/string interface. The most important conclusions of this audit are:

1. **Exact positivity threshold for isotropic fractional scalar fields.** For the Euclidean Gaussian covariance
   \[
   C_\gamma(x)=\mathcal F^{-1}\big[(p_E^2+m^2)^{-\gamma}\big](x),\qquad m>0,\ \gamma>0,
   \]
   in any dimension \(d\ge1\), Osterwalder--Schrader reflection positivity in a Euclidean time direction holds **if and only if** \(0<\gamma\le1\). For \(0<\gamma<1\) the Källén--Lehmann density is explicitly positive; for every \(\gamma>1\) there is an explicit negative test direction for the Euclidean two-point Hankel form. This is consistent with, and generalizes, the rigorous no-positive-metric theorem of Albeverio--Gottschalk [1] (their parameter is \(\alpha=\gamma/2\)) and with the rational-propagator no-go of Arici et al.\ [2]. For \(m=0\), the threshold is \(0<\gamma\le 1\) in \(d\ge2\) and \(0<\gamma\le 1/2\) in \(d=1\) (with the usual IR caveats). Details and explicit numbers are in Section 2 and `verify_output.txt`.
2. **Spatial fractional Laplacians with standard time are not killed by positivity.** The operator \(\partial_t^2+(-\Delta_x)^s+m^2\) has a positive conserved energy, a unitary flow, and a positive Källén--Lehmann representation in the time direction for every \(s>0\). What fails is finite propagation and Lorentz invariance. This was already proved classically in the repository (`fractional_quantum_mechanics_findings.tex`, Part IV, and `fractional_pde_findings.tex`, Part V); it must not be conflated with the isotropic fractional d'Alembertian \((\Box)^\gamma\).
3. **Rigorous interacting fractional Euclidean QFT already exists and can be reflection positive.** Duch--Gubinelli--Rinaldi [3] construct the fractional \(\Phi^4_3\) measure with the discrete spectral fractional Laplacian \((-\Delta_\varepsilon)^s\) for the full subcritical range \(s\in(3/4,1]\); every accumulation point is translation invariant, reflection positive, non-Gaussian and has quartic exponential tails. They explicitly note that for \(s>1\) the fractional Laplacian loses the maximum principle and the Gaussian part itself is not reflection positive. Combining their subcriticality condition \(s>d/4\) with the Gaussian positivity threshold \(s\le1\) shows that the standard Gaussian/quartic construction cannot be both subcritical and Gaussian-reflection-positive in \(d\ge4\); their theorem stops at \(d=3\). Whether a genuinely nonperturbative quartic interaction could restore reflection positivity when the Gaussian covariance itself fails is an open question, not a theorem. The full set of Osterwalder--Schrader axioms, in particular rotation invariance, is still open even for the \(d=3\) fractional model.
4. **Fractional gauge theories have a sharp Euclidean positivity threshold \(0<\sigma\le1\)** for the transverse kernel \((p_E^2)^{-\sigma}\), equivalently the action \(F_{\mu\nu}(-\Delta)^{\sigma-1}F^{\mu\nu}\) (La Nave--Phillips fractional 1-form action [4]); reflection positivity fails for every \(\sigma>1\). The fractional gauge action \(F(b_0+b_{\gamma-1}\Box^{\gamma-1})F\) has also been studied perturbatively by Calcagni--Rachwał [5] and Calcagni--Briscese [6], with renormalizability ranges and fakeon/splitting prescriptions; it is not an established UV completion of QED.
5. **A widely cited “unitarity only at \(\alpha=0,1/2\)” claim is not supported by its own derivation.** Marino et al.\ [7] claim that the generalized Maxwell/PQED family in \(2+1\) dimensions is unitary only for \(\alpha=0\) and \(\alpha=1/2\). Their optical-theorem condition requires \(2\,\mathrm{Im}[(\lambda+i\varepsilon)^{1-\alpha}]\) to be independent of \(\lambda=\omega^2-k^2\); this fails for every \(0<\alpha<1\), and their displayed solution \(\theta=2\pi-\varepsilon\) for \(\alpha=1/2\) is not a solution of their Eq. (27) on \(0<\theta<\pi\). Independently, the spectral density of the propagator \((p^2)^{-\gamma}\) is positive for **all** \(0<\gamma<1\). The negative spectral statement in Calcagni--Briscese [6] concerns \(\gamma>1\); it does not support excluding \(1/2<\gamma<1\). A full Hilbert-space/gauge-BRST analysis of PQED and its \(\alpha\)-family is still required (Section 4).
6. **Fractional worldsheet/string literature exists and directly overlaps the swarm's D1 direction.** Diaz--Giusti [8] introduced a “fractional bosonic string” by replacing the worldsheet time integration with a Riemann--Liouville fractional measure; Diaz [9] computed the classical fractional Virasoro/Witt algebra. Neither paper quantizes the model or derives a critical dimension. Wu--La Nave [10] (August 2026) place the **spectral** fractional Laplacian on a dynamical closed worldsheet, obtain the zeta Jacobian \(c_{\det}=sD\), and conclude \(D_*=26/s\). Their result has two essential qualifications that are easy to miss: (i) ordinary worldsheet scalars of Weyl weight zero do **not** make the fractional action Weyl invariant for \(s\ne1\); invariance is achieved only for a metric-dependent nonlocal transformation \(X'=I_{h'}^{-1}I_hX\); (ii) a finite local CFT completion with \(N=26-D\) spectator bosons exists only on the integer branch \(D\in\{1,\dots,26\}\), \(s=26/D\ge1\). For \(s>1\) the free fractional covariance itself fails ordinary reflection positivity; for \(0<s<1\) one has \(D_*=26/s>26\) and no spectator completion. The construction is an exact Gaussian determinant identity and a formal Polyakov/BRST model, not a nonperturbative definition of a new string theory.
7. **“Fractional superstring”, “fractional supersymmetry”, “p-adic string” and “nonlocal string theory” are different things.** The fractional superstring of Argyres--Dienes--Tye [11] is a worldsheet algebra with fractional-spin currents/parafermions, not a fractional derivative. Fractional supersymmetry [12] is a \(Q^F=1\) parafermionic/\(q\)-calculus algebraic structure, not a nonlocal Caputo derivative. The p-adic string [13] has the exact target-space entire form factor \(p^{-\Box/2}=e^{-(\ln p/2)\Box}\), not a fractional power; its p-adic worldsheet is non-Archimedean/lattice-like [14]. “Nonlocal string theories” in the Aharony--Berkooz--Silverstein sense [15] are multiple-trace deformations in AdS/CFT, not fractional calculus. These distinctions are documented in Section 7.
8. **The repository already contains substantial results that must not be duplicated.** These include: space-fractional Klein--Gordon unitary energy-space evolution, failure of finite propagation and superluminal thresholds (fractional QM volume Part IV); space-fractional wave/KG tails and moment thresholds (fractional PDE volume Part V); time-fractional Schrödinger unitary/CPTP no-go theorems (fractional QM Part I); positivity range \(0<s\le1\) and Leibniz no-go for fractional Hodge complexes (fractional differential geometry Part I); anchored Caputo KMS-periodicity failure on the Euclidean thermal circle (fractional GR Part V, Sec. 6); fractional Maxwell hydrodynamics as a viscoelastic constitutive law (relativistic mechanics findings, REL-4); and the p-adic string kinetic operator \(T=p^{-D^2/2}\) with atomic spectrum on \(\mathbb Q_p^D\) (p-adic/adelic KK monograph). The audit does not claim any of these.

Section 8 contains the itemized novelty/correction register; Section 9 lists open obstructions. The exact benchmark calculations are reproducible with `verify.py`; its full output is `verify_output.txt`. A separate annotated source file is `sources.md`.

---

## 1. Scope, assumptions, and operator taxonomy

### 1.1 What is being audited

This report audits mathematical models that use fractional/nonlocal operators in QFT or string theory. It distinguishes three levels throughout:

* **Exact** statements: theorems, constructive measures, exact spectra/determinants, rigorous no-go/counterexamples.
* **Formal continuum actions:** actions with nonlocal operators for which renormalization, positivity, unitarity, BRST, or a measure has not been established.
* **Heuristic physics:** motivated effective models or terminology, not theorems.

Fractional Schrödinger/Lévy-path quantum mechanics is a nonrelativistic model whose physical status remains contested [62]; the repository survey [63] treats it separately from QFT. No claim is made that any fractional construction is a physical replacement for standard QFT/string theory. In particular, “fractional” in the sense of fractional calculus (noninteger integral/differential order) is kept separate from fractional statistics/anyons, fractional dimension, fractional powers of spacetime dimension, fractional Fourier transforms, fractional quantum Hall effect, and fractional power potentials.

### 1.2 Operator families that are often conflated

| # | Operator/model | Definition / symbol | Where it is natural | Key status / representative sources |
|---|---|---|---|---|
| 1 | Riesz/spectral fractional Laplacian on \(\mathbb R^d\) | \(\widehat{(-\Delta)^s f}(p)=|p|^{2s}\hat f(p)\), \(s>0\) | Euclidean scalar fields, Lévy processes | Ten equivalent definitions on \(\mathbb R^d\) for \(0<s<1\) [16]; on domains/tori spectral, restricted, regional variants differ [17,18] |
| 2 | Fractional Gaussian field (FGF) | \((-\Delta)^{-s/2}W\), covariance exponent \(s\) | Probability, statistical field theory | Survey [19]; for \(0<s<1\) long-range GFF; not a Markov field for noninteger \(s\) |
| 3 | Isotropic Euclidean fractional scalar | covariance \(\mathcal F^{-1}[(p_E^2+m^2)^{-\gamma}]\) | Euclidean QFT, OS analysis | Reflection positive iff \(0<\gamma\le1\) for \(m>0\) (Theorem 1 below); \(\gamma\ge d/2\) needs care at \(m=0\) |
| 4 | Spatial fractional Laplacian with standard time | \(\partial_t^2+(-\Delta_x)^s+m^2\) | nonrelativistic/Lorentz-breaking QFT, fractional KG | Positive energy and unitary flow for all \(s>0\); finite propagation only \(s=1\) [repo QM Part IV; 20] |
| 5 | Fractional d'Alembertian / fractional KG | symbol \((p_M^2)^\gamma\) or self-adjoint \((\Box^2)^{\gamma/2}\) | Lorentz-invariant nonlocal QFT, fractional gravity | KL positivity \(0<\gamma<1\) [1,6,21]; \(\gamma>1\) needs splitting/fakeons or fails; causality issues [6,22] |
| 6 | Temporal Caputo/RL/Weyl derivatives | \({}^C D_{0+}^\alpha\), \(D_{0+}^\alpha\), Fourier \((i\omega_n)^\alpha\) | anomalous dynamics, fractional-time QM/thermal QFT | Anchored Caputo breaks periodicity/KMS [repo GR Part V; 23]; periodic Weyl symbol complex, Hermitian part sign \(\cos(\pi\alpha/2)\); no Lorentz-covariant local QFT |
| 7 | Conformal fractional Laplacian (GJMS/scattering) | \(P_{2\gamma}\); on \(S^d\), eigenvalues \(\Gamma(k+d/2+\gamma)/\Gamma(k+d/2-\gamma)\) | conformal geometry, AdS/CFT, long-range CFT | Exists/covariant for \(0<\gamma<d/2\); strictly positive iff \(0<\gamma<d/2\), and positive semidefinite with kernel at \(\gamma=d/2+m\), \(m\ge0\); not equal to the naive spectral power \((-\Delta_{S^d})^\gamma\) [24--27] |
| 8 | p-adic fractional derivative / p-adic string | Vladimirov/Taibleson \(D^\alpha\), \(|\xi|_p^\alpha\); \(p^{-\Box/2}\) | p-adic/adelic models, p-adic string | Atomic/non-Archimedean spectra; p-adic string action is a well-defined tree-level toy model, not fractional-Laplacian string [13,14, repo p-adic KK] |
| 9 | Entire form factors | \(e^{a\Box}\), asymptotically polynomial/exponential entire functions | nonlocal QFT, SFT tachyon models, nonlocal gravity | Different from fractional powers; nonlocal QFT literature [28--31] |
| 10 | Conformable/local “fractional” derivative | \(D^\alpha f=t^{1-\alpha}f'(t)\) etc. | applied modeling | Local; is not a nonlocal fractional derivative [survey; 32] |

A short terminology table is worth making explicit:

* **Fractional superstring** = a superstring-like worldsheet chiral algebra with fractional-spin currents (e.g. spin \(4/3\)) and parafermionic sectors, central-charge reduction and critical dimensions different from 26; it is **not** a worldsheet fractional Laplacian [11].
* **Fractional supersymmetry** = \(Q^F=1\) (or \(Q^N=0\)) generalized Grassmann/parafermionic algebra, \(q\)-calculus at roots of unity, anyonic line; it is **not** a Caputo or Riesz derivative [12].
* **Fractional statistics/spin** = anyons/pletons/braid group; unrelated to nonlocality of a fractional derivative.
* **Fractional dimension** = noninteger effective dimension of a space/fractal; unrelated to fractional-order operators (the repository survey’s snowflake geometry is a metric reformulation, not a QFT dimension; multi-fractional/variable-dimension QFT is reviewed in [68,69]).
* **Fractional power potential** \(|\phi|^\alpha\) in a nonlocal QFT [33] is not a fractional kinetic operator.
* **Fractional Maxwell hydrodynamics** = viscoelastic constitutive law with Scott--Blair/springpot kernel (repository REL-4); not gauge-invariant nonlocal Maxwell theory.
* **Fractional Fourier transform** = rotation in phase space generated by a quadratic differential operator; not RL/Caputo fractional differentiation.

---

## 2. Exact benchmark 1: Källén--Lehmann and reflection positivity for the isotropic fractional scalar

### 2.1 Definitions

Let \(C(x)\) be a real, Euclidean-invariant, reflection-invariant covariance on \(\mathbb R^d\). The Osterwalder--Schrader axioms [60] require, among other conditions, reflection positivity (OS RP) in the time direction: for every real test function \(f\) supported in \(\{\tau>0\}\),
\[
\int\!\!\int f(x)f(y)\,C(x-\Theta y)\,\mathrm dx\,\mathrm dy\ \ge\ 0,
\qquad \Theta(\tau,\mathbf x)=(-\tau,\mathbf x).
\tag{2.1}
\]
For a Gaussian measure of mean zero, this is the full RP condition (all higher moments follow from Wick’s theorem if the covariance form is positive). For a scalar field this is equivalent to positivity of the Hankel kernel \(C_{\mathbf k}(t+s)\) for each spatial Fourier mode \(\mathbf k\):
\[
C_{\mathbf k}(\tau)=\int_{\mathbb R^{d-1}}\frac{d^{d-1}k}{(2\pi)^{d-1}}\,e^{i\mathbf k\cdot\mathbf x}C(\tau,\mathbf x)
=\frac{1}{2\pi}\int_{\mathbb R}dp_0\,e^{ip_0\tau}(\omega^2+p_0^2)^{-\gamma},
\tag{2.2}
\]
with \(\omega=\sqrt{\mathbf k^2+m^2}\) for \(m\ge0\), and the massless zero-spatial mode treated separately. A function \(h\) on \((0,\infty)\) is completely monotone (CM) if \((-1)^n h^{(n)}\ge0\); by Bernstein’s theorem \(h(\tau)=\int_0^\infty e^{-\tau E}\,d\mu(E)\) with \(\mu\ge0\). Such \(h\) gives a positive Hankel kernel \(h(t+s)\). Conversely, failure of CM gives a negative test direction.

### 2.2 Theorem (sharp threshold)

**Theorem 1.** Let \(d\ge1\), \(m>0\), and \(\gamma>0\). The Gaussian covariance
\[
C_\gamma(x)=\mathcal F^{-1}\big[(p_E^2+m^2)^{-\gamma}\big](x)
\]
defines a tempered Euclidean generalized field and is reflection positive in a Euclidean time direction if and only if
\[
\boxed{0<\gamma\le 1.}
\tag{2.3}
\]
For \(m=0\), in the tempered non-logarithmic range \(0<\gamma<d/2\):
* in \(d\ge2\), reflection positivity holds iff \(0<\gamma\le1\) (strictly \(\gamma<1\) at \(d=2\); the \(\gamma=1\) log field is recovered after the usual IR subtraction);
* in \(d=1\), reflection positivity holds iff \(0<\gamma\le1/2\) (strictly \(\gamma<1/2\) for the tempered power; the \(\gamma=1/2\) log-correlated boundary is again an IR-subtracted object).
If \(\gamma>1\) the Euclidean Gaussian measure may still exist (for \(m>0\), all \(\gamma>0\)), but it is not reflection positive and cannot define a unitary Lorentzian theory by OS reconstruction.

#### Proof: the positive range

For \(0<\gamma<1\) and \(\omega>0\), the Stieltjes identity
\[
(\omega^2+p_0^2)^{-\gamma}
=\frac{\sin(\pi\gamma)}{\pi}\int_0^\infty \frac{t^{-\gamma}}{\omega^2+p_0^2+t}\,dt
=\frac{\sin(\pi\gamma)}{\pi}\int_{\omega^2}^\infty\frac{(u-\omega^2)^{-\gamma}}{p_0^2+u}\,du
\tag{2.4}
\]
has a positive weight. Using
\[
\int_{\mathbb R}\frac{dp_0}{2\pi}\,e^{ip_0\tau}\frac{1}{p_0^2+u}
=\frac{e^{-\sqrt u\,|\tau|}}{2\sqrt u},
\tag{2.5}
\]
we obtain, with \(E=\sqrt u\), \(du=2E\,dE\), and the \(1/(2E)\) factor in (2.5) cancelling \(2E\),
\[
C_{\mathbf k}(\tau)=\frac{\sin(\pi\gamma)}{\pi}\int_\omega^\infty
(E^2-\omega^2)^{-\gamma}\,e^{-E|\tau|}\,dE.
\tag{2.6}
\]
(up to the positive normalization fixed by (2.5); the exact constant is irrelevant to positivity). Indeed (2.6) follows directly by inserting (2.5) into the \(u\)-integral and changing variables \(u=E^2\). It is a positive mixture of exponentials \(e^{-E|\tau|}\), hence \(C_{\mathbf k}\) is completely monotone. At \(\gamma=1\), \(C_{\mathbf k}(\tau)=e^{-\omega|\tau|}/(2\omega)\) (the local free field). Thus (2.1) holds for all test functions and all spatial modes.

For \(m=0\), \(d\ge2\): at every \(\mathbf k\ne0\), \(\omega=|\mathbf k|>0\), so the same argument applies; UV integrability of \(C(x)\sim |x|^{2\gamma-d}\) requires \(\gamma>0\) and decay/integrability at infinity requires \(\gamma<d/2\). For \(d=1,m=0\), (2.6) has lower limit \(\omega=0\); the integral \(\int_0^\infty E^{-2\gamma}e^{-E|\tau|}dE\) converges at \(E=0\) only for \(2\gamma<1\), and the direct kernel is
\[
C(\tau)=c_\gamma|\tau|^{2\gamma-1},\qquad 0<\gamma<1/2,
\tag{2.7}
\]
which is completely monotone iff \(2\gamma-1\le0\), i.e. \(\gamma\le1/2\).

#### Proof: failure for \(\gamma>1\)

Fix \(\mathbf k\ne0\) (or use the single time direction when \(d=1,m>0\), with \(\omega=m\)). The Bessel form of (2.2) is
\[
C_{\mathbf k}(\tau)=c_{\gamma}\,\omega^{-2\nu}\,f_\nu(\omega|\tau|),
\qquad \nu=\gamma-\tfrac12,\quad
f_\nu(x)=x^\nu K_\nu(x),\quad c_\gamma>0.
\tag{2.8}
\]
For small \(x>0\),
\[
K_\nu(x)=\frac12\Gamma(\nu)\left(\frac{x}{2}\right)^{-\nu}
\left[1+\frac{x^2}{4(1-\nu)}+\cdots\right]
+\frac12\Gamma(-\nu)\left(\frac{x}{2}\right)^{\nu}
\left[1+\frac{x^2}{4(1+\nu)}+\cdots\right].
\tag{2.9}
\]
Multiplying by \(x^\nu\),
\[
f_\nu(x)=A\left[1+\frac{x^2}{4(1-\nu)}+\cdots\right]+B\,x^{2\nu}\left[1+\cdots\right],
\qquad A=2^{\nu-1}\Gamma(\nu),\quad B=2^{-\nu-1}\Gamma(-\nu).
\tag{2.10}
\]
Now:

* \(1<\gamma<3/2\) (\(\frac12<\nu<1\)): \(B<0\) since \(\Gamma(-\nu)<0\) on \((0,1)\), and \(2\nu<2\). Therefore
  \[
  f_\nu''(x)=B(2\nu)(2\nu-1)x^{2\nu-2}+\frac{A}{2(1-\nu)}+\cdots\longrightarrow-\infty\quad(x\downarrow0).
  \]
* \(\gamma>3/2\) (\(\nu>1\), noninteger): the \(x^2\) coefficient \(D=A/[4(1-\nu)]<0\) and \(2\nu>2\), so \(f_\nu''(x)\to2D<0\) as \(x\downarrow0\).
* \(\gamma=3/2\) (\(\nu=1\)): \(xK_1(x)=1+\frac{x^2}{2}\big(\ln(x/2)+\gamma_E-\frac12\big)+O(x^4\ln x)\), so \(f_1''(x)=\ln(x/2)+\gamma_E+1+O(x^2\ln x)\to-\infty\).
* Integer \(\nu\ge2\): the \(x^2\) coefficient \(D<0\) is present, so \(f_\nu''(0)=2D<0\).

Thus for every \(\gamma>1\), \(f_\nu\) is not completely monotone (in fact \(f_\nu''<0\) on a right neighborhood of \(0\), except at \(\nu=3/2\) where \(f_{3/2}(x)=\sqrt{\pi/2}(1+x)e^{-x}\) and \(f_{3/2}''(x)=\sqrt{\pi/2}(x-1)e^{-x}<0\) for \(x<1\)).

To obtain an explicit RP counterexample with a smooth test function, choose \(\varepsilon>0\) and
\[
\phi(t)=t(\varepsilon-t)\,\mathbf 1_{(0,\varepsilon)}(t),\qquad g(t)=\phi'(t).
\]
Then \(g\) is supported in \((0,\varepsilon)\) and integration by parts (zero boundary values of \(\phi\)) gives
\[
Q_\varepsilon:=\int_0^\varepsilon\!\!\int_0^\varepsilon g(t)g(s)\,C_{\mathbf k}(t+s)\,dt\,ds
=\int_0^\varepsilon\!\!\int_0^\varepsilon \phi(t)\phi(s)\,C_{\mathbf k}''(t+s)\,dt\,ds<0
\tag{2.11}
\]
for sufficiently small \(\varepsilon\), since \(C_{\mathbf k}''<0\) near \(0\). Scaling \(t=\varepsilon u\), \(s=\varepsilon v\), so that \(g(\varepsilon u)=\varepsilon(1-2u)\) and \(dt\,ds=\varepsilon^2\,du\,dv\), gives
\[
Q_\varepsilon=\varepsilon^4 c_\gamma\omega^{-2\nu}I_\varepsilon,
\qquad
I_\varepsilon:=\int_0^1\!\!\int_0^1 (1-2u)(1-2v)\,f_\nu(\varepsilon(u+v))\,du\,dv
\tag{2.12}
\]
(with \(\omega=1\); for general \(\omega\), replace \(\varepsilon(u+v)\) by \(\varepsilon\omega(u+v)\)). Thus \(I_\varepsilon\) is the dimensionless quantity that carries the sign: \(I_\varepsilon<0\) exactly when \(Q_\varepsilon<0\). For \(d\ge2\), multiply \(g(t)\) by a real even spatial wave packet \(\psi(\mathbf x)\) whose Fourier transform is supported in a small ball around a fixed nonzero \(\mathbf k\); continuity of the Fourier transform of \(C_\gamma\) in \(\mathbf k\) preserves the strict negativity. In \(d=1,m>0\), take the time-only test function \(g\). For \(d=1,m=0\) and \(\gamma>1/2\), the kernel \(|\tau|^\beta\) with \(\beta=2\gamma-1>0\) fails positivity already on the two-point matrix at \(t_1<t_2\):
\[
C(2t_1)C(2t_2)-C(t_1+t_2)^2
\propto (4t_1t_2)^\beta-(t_1+t_2)^{2\beta}<0
\tag{2.13}
\]
because \(4t_1t_2<(t_1+t_2)^2\). This proves the claimed sharp threshold. \(\square\)

### 2.3 Numerical verification

`verify.py` checks (2.4) numerically at high precision, the small-\(x\) sign of \(f_\nu''\), the exact expansion coefficients \(A,B,D\), the positive mixture (2.6), and the dimensionless negative test form \(I_\varepsilon\) of (2.12). Representative values at \(\varepsilon=10^{-3}\) (with \(\omega=1\)):

| \(\gamma\) | \(\nu=\gamma-1/2\) | \(f_\nu''(10^{-3})\) | \(I_\varepsilon\) |
|---:|---:|---:|---:|
| 0.75 | 0.25 | \(+1.63\times10^4\) | \(+5.98\times10^{-4}\) |
| 1.10 | 0.60 | \(-7.21\times10^{1}\) | \(-2.21\times10^{-6}\) |
| 1.25 | 0.75 | \(-3.20\times10^{1}\) | \(-9.35\times10^{-7}\) |
| 1.50 | 1.00 | \(-6.02\times10^{0}\) | \(-1.69\times10^{-7}\) |
| 2.00 | 1.50 | \(-1.25\times10^{0}\) | \(-3.47\times10^{-8}\) |

The sign changes exactly at \(\gamma=1\). A minimal finite-dimensional counterexample is the \(2\times2\) Hankel matrix \(H_{ij}=f_\nu(\omega(t_i+t_j))\), evaluated at \(\omega=1\), \(t_1=0.01\), \(t_2=0.31\): its determinant is \(+0.2038616\) at \(\gamma=0.75\), but \(-0.0245798,-0.0422923,-0.0536540,-0.0745442\) at \(\gamma=1.10,1.25,1.50,2.00\), respectively. Smoothing the two point evaluations gives two smooth half-space test functions with negative RP form. The positive-mixture identity was checked for \(\gamma=0.25,0.5,0.75\): the ratio of the integral in (2.6) to \(f_\nu(\omega\tau)/\omega^{2\nu}\) is independent of \(\tau\) (at \(\tau=0.5,1.0\) it equals \(0.8221789587,1.0000000000,1.7200799746\) respectively).

### 2.4 Relation to the primary literature and the non-Gaussian no-go

Albeverio and Gottschalk [1] prove a stronger statement for the convoluted generalized white-noise models solving
\[
(-\Delta+m_0^2)^\alpha\phi=\eta,\qquad d\ge3,\quad 0<\alpha<1,
\tag{2.14}
\]
where \(\eta\) is a Lévy noise with characteristic function containing drift, Gaussian variance \(\sigma^2\), and a compound Poisson part of intensity \(\lambda\ge0\). Their parameter \(\alpha\) is half our covariance exponent (\(\gamma=2\alpha\)), because the covariance of \(\phi=(-\Delta+m^2)^{-\alpha}\eta\) for Gaussian white noise is \((-\Delta+m^2)^{-2\alpha}\). Theorem 1 of [1]:

> None of these models has an analytic continuation to a relativistic quantum field in positive metric, unless \(\lambda=0\) and \(0<\alpha\le 1/2\). In particular, the Poisson part must be trivial. For \(\alpha=1/2\) one obtains the free field; for \(0<\alpha<1/2\) a generalized free field.

They also note explicitly that for \(\alpha>1/2\) the two-point function is no longer reflection positive. For the non-Gaussian models (\(\lambda>0\)) they still satisfy all Wightman axioms except possibly positivity, and can be represented on Krein spaces; positivity fails for every \(\lambda>0\), even when \(0<\alpha\le1/2\). Earlier work [34] gave partial negative reflection-positivity results and the analytic continuation to Wightman functions. Thus Theorem 1 above is a scalar Gaussian sharpening/consistency check; the non-Gaussian no-go is strictly stronger and is due to [1].

Arici, Becker, Ripken, Saueressig and van Suijlekom [2] prove violation of reflection positivity for a large class of free scalar fields with rational propagators (partial fractions, higher derivatives, \(p^4\)-type). Theorem 1 covers the non-rational family \((p^2+m^2)^{-\gamma}\), \(\gamma\in\mathbb R\), and in particular \(\gamma\ge2\); its proof via (2.5)--(2.11) is elementary and independent. The same real-\(\gamma\) statement for the transverse sector of fractional Maxwell has been proved independently in the present swarm (D3, m7); the scalar version above is consistent with it.

---

## 3. Exact benchmark 2: which fractionalizations preserve Hilbert-space positivity?

### 3.1 Spatial fractional Laplacian with standard time

Consider
\[
S_s=\frac12\int dt\,d^{d-1}x\left[(\partial_t\phi)^2+\phi(-\Delta_x)^s\phi+m^2\phi^2\right],
\qquad s>0,
\tag{3.1}
\]
with spatial Fourier frequency \(\omega(\mathbf p)=\sqrt{|\mathbf p|^{2s}+m^2}\) (in units where the coefficient of the fractional term is one; restoring dimensions introduces a scale \(\kappa_*^{2-2s}\) as in the repository’s fractional Klein--Gordon equation). The Euclidean covariance is
\[
C_s(\tau,\mathbf x)=\int\frac{d^{d-1}p}{(2\pi)^{d-1}}e^{i\mathbf p\cdot\mathbf x}
\frac{e^{-\omega(\mathbf p)|\tau|}}{2\omega(\mathbf p)}.
\tag{3.2}
\]
For each fixed \(\mathbf p\), \(e^{-\omega|\tau|}/(2\omega)\) is a positive exponential and hence completely monotone; equivalently the propagator in \(p_0\) is the Stieltjes transform of the positive measure \(\delta(E^2-\omega^2)/(2E)\):
\[
\frac{1}{p_0^2+\omega^2}=\int_0^\infty \frac{dE}{2E}\frac{\delta(E-\omega)}{p_0^2+E^2}.
\tag{3.3}
\]
Thus **reflection positivity in time holds for every \(s>0\)**, with no \(s\le1\) ceiling. What fails is locality and Lorentz invariance: the repository’s Part IV proves a positive conserved energy and a strongly continuous unitary flow in the energy space for every \(0<\alpha\le2\), finite propagation only at \(\alpha=2\), and exact group-velocity thresholds for superluminal propagation; Part V of the fractional PDE volume proves algebraic tails and moment thresholds for the same spatial-fractional wave/KG family. The dimensionful scale \(\kappa_*\) or \(\ell_*\) cannot be removed for \(s\ne1\), and Lorentz invariance is broken. This is a viable nonlocal, Lorentz-breaking, unitary free model—not a fractional replacement for relativistic QFT.

### 3.2 Isotropic fractional d'Alembertian and its Källén--Lehmann density

For the purely fractional propagator \((p^2)^{-\gamma}\) in \(D\) spacetime dimensions, the analytic continuation of (2.4) gives the Källén--Lehmann spectral representation
\[
\frac{1}{(p^2)^\gamma}
=\frac{\sin(\pi\gamma)}{\pi}\int_0^\infty dm^2\,m^{-2\gamma}\frac{1}{p^2+m^2}
\tag{3.4}
\]
in Euclidean conventions (with the usual Feynman \(i0\) continuation in Minkowski signature). The spectral weight \(\sin(\pi\gamma)m^{-2\gamma}\) is positive **iff** \(0<\gamma<1\); for \(1<\gamma<2\) it is negative (e.g. \(\gamma=3/2\) gives \(\sin(3\pi/2)=-1\)), and for integer \(\gamma\) the representation requires contact terms/derivatives of delta functions and is ghost-like. This is precisely the KL sign statement of Calcagni [20], Calcagni--Rachwał [5], and Calcagni--Briscese [6].

Calcagni and collaborators have developed the Lorentz-invariant fractional QFT program in detail:

* Calcagni [20] studies scalar theories with fractional derivatives and fractional d'Alembertians, renormalizability, one-loop finiteness and unitarity; the purely fractional scalar with a single \(\Box^\gamma\) can be made unitary and one-loop finite in the range \(\gamma<1\), but cannot simultaneously be a standard renormalizable four-dimensional QFT with \(\gamma>2\).
* Calcagni--Rachwał [5] and Calcagni--Briscese [6] analyze fractional gauge and gravity sectors, fakeon/Anselmi--Piva prescriptions, branch-cut spectral representations, and super-renormalizability for \(1<\gamma\le2\) (gauge) etc.
* Calcagni--Briscese [6] proves perturbative unitarity statements: for the non-hermitian purely fractional propagator, tree-level positivity for \(0<\gamma<1\), extended to \(0<\gamma<2\) by mass splitting; for the self-adjoint “hermitian polynomial” operator \((\Box^2)^{\gamma/2}\), the physical spectrum for \(\gamma>1\) contains the standard mass singularity plus purely virtual complex-mass modes removed by a fakeon prescription. They also discuss macro-causality violations in the massless fractional sector.

These are perturbative QFT statements with prescriptions; they are not a constructive measure or a proof of nonperturbative unitarity. In particular, the Euclidean reflection-positivity analysis of Section 2 applies directly to the free Gaussian part, and for \(\gamma>1\) the Euclidean measure is not RP even before interactions.

### 3.3 Temporal fractional operators

For an anchored Caputo derivative \({}^C D_{0+}^\alpha\) on a circle of circumference \(\beta\), the repository’s fractional GR volume (Part V, Sec. 6) proves the seam defect
\[
{}^C D_{0+}^\alpha f(\beta)-{}^C D_{0+}^\alpha f(0)
=\frac{1}{\Gamma(1-\alpha)}\int_0^\beta(\beta-s)^{-\alpha}f'(s)\,ds
\tag{3.5}
\]
which is nonzero for generic periodic modes (for \(\beta=1\), \(f=\cos2\pi\tau\), \(\alpha=1/2\) it equals \(2\sqrt\pi\,S_F(2)\approx1.217376883154134\), independently reproduced in `verify.py`). Hence an anchored Caputo derivative cannot preserve KMS periodicity. The only translation-invariant fractional derivative on the thermal circle is the Fourier multiplier with eigenvalues \((i\omega_n)^\alpha\); its Hermitian quadratic form is proportional to
\[
\cos\!\left(\frac{\pi\alpha}{2}\right)|\omega_n|^\alpha,
\tag{3.6}
\]
positive for \(0<\alpha<1\) and negative for \(1<\alpha<2\); the eigenvalues are complex for noninteger order. The concurrent swarm D6 (m3) proved exact finite-mode covariance violations for the \(L^1\)-Caputo measure at \(N=2,3\), and gave the positive benchmark that Gibbs states of \(H^\alpha\) on \(S^1_\beta\) are KMS and OS reflection positive. Atman and Şirin [35] propose a Caputo-based nonlocal field quantization with fractional equal-time commutators; their proposal is formal, does not establish Lorentz covariance or OS positivity, and should not be read as a completed fractional QFT. The periodic Weyl derivative with \(0<\alpha<1\) remains an open model (the repository's Part V and the Fourier-multiplier classification are [23]): its symbol has the right sign for a positive kinetic term, but reflection positivity/KMS of the corresponding nonlocal Gaussian measure must be analyzed mode by mode.

### 3.4 Conformal fractional Laplacian (GJMS) versus naive spectral fractional Laplacian

On the round sphere \(S^d\), the conformally covariant fractional Laplacian (GJMS/intertwining operator, Dirichlet-to-Neumann for hyperbolic space; scattering formulation [24]) has the exact formula [25,26]
\[
P_{2\gamma}^{S^d}=\frac{\Gamma\!\left(B+\frac12+\gamma\right)}
{\Gamma\!\left(B+\frac12-\gamma\right)},\qquad
B=\sqrt{-\Delta_{S^d}+\frac{(d-1)^2}{4}},
\tag{3.7}
\]
with eigenvalues on spherical harmonics of degree \(k\ge0\)
\[
\lambda_k(d,\gamma)=\frac{\Gamma(k+d/2+\gamma)}{\Gamma(k+d/2-\gamma)}.
\tag{3.8}
\]
For \(d=1\) this is the fractional conformal operator on \(S^1\); for \(\gamma=1\) it is the conformal Laplacian \(-\Delta_{S^d}+d(d-2)/4\).

**Exact positivity.** The numerator is positive for all \(k\ge0\), \(\gamma>0\), \(d\ge1\); only the denominator \(\Gamma(k+d/2-\gamma)\) can vanish or change sign.

* For \(0<\gamma<d/2\), every denominator argument is positive, so \(\lambda_k>0\) for all \(k\ge0\) and \(P_{2\gamma}^{S^d}\) is strictly positive definite.
* At the discrete points \(\gamma=d/2+m\), \(m=0,1,2,\dots\), the denominator arguments for \(k=0,\dots,m\) are the nonpositive integers \(-m,-(m-1),\dots,0\), so \(1/\Gamma=0\) and \(\lambda_0=\cdots=\lambda_m=0\), while \(\lambda_k>0\) for \(k>m\). Thus \(P_{2\gamma}^{S^d}\) is positive semidefinite with a nontrivial kernel, not strictly positive.
* In each open interval \(\gamma\in(d/2+m,d/2+m+1)\), write \(\gamma=d/2+m+\delta\) with \(0<\delta<1\). For \(k=m\) the denominator is \(\Gamma(-\delta)<0\), so \(\lambda_m<0\). In fact the negative eigenvalues are exactly those with \(k=m,m-2,m-4,\dots\ge0\) (for \(k=m-2j\) the denominator is \(\Gamma(-2j-\delta)\) with \(-2j-\delta\in(-2j-1,-2j)\), where \(\Gamma<0\)); all remaining eigenvalues are positive. Hence \(P_{2\gamma}^{S^d}\) is indefinite.

Consequently,
\[
P_{2\gamma}^{S^d}>0\ \text{(strictly)}\quad\Longleftrightarrow\quad 0<\gamma<d/2.
\tag{3.9}
\]

**Different from the naive spectral fractional Laplacian.** The naive spectral power \((-\Delta_{S^d})^\gamma\) has eigenvalues \([k(k+d-1)]^\gamma\), whereas (3.8) is a gamma ratio. For \(S^2\), \(\gamma=1/2\):
\[
P_1:\ \lambda_0=0.5,\ \lambda_1=1.5,\ \lambda_2=2.5,\ldots,
\qquad
(-\Delta_{S^2})^{1/2}:\ 0,\sqrt2,\sqrt6,\ldots
\tag{3.10}
\]
(see `verify_output.txt`). They coincide only on flat \(\mathbb R^d\) (where \(P_{2\gamma}=(-\Delta)^\gamma\) up to normalization) and at integer orders appropriately shifted by curvature; off flat space the naive spectral power is not conformally covariant for noninteger \(\gamma\). This is the main point of D5 and of [25--27].

**Positivity does not equal unitarity.** The operator \(P_{2\gamma}^{S^d}\) is the inverse covariance of a boundary generalized free field of shadow dimension
\[
\Delta=\frac d2-\gamma,
\tag{3.11}
\]
whose two-point function is proportional to \(|x-y|^{-2\Delta}\). The scalar CFT unitarity bound is \(\Delta\ge(d-2)/2\) for \(d\ge2\), and \(\Delta\ge0\) for \(d=1\). In terms of \(\gamma\):
\[
\text{unitarity/OS reflection positivity:}\quad
\begin{cases}
0<\gamma\le1, & d\ge2,\\
0<\gamma\le1/2, & d=1.
\end{cases}
\tag{3.12}
\]
Therefore:
* \(d=1\): positivity of \(P_{2\gamma}\) (\(\gamma<1/2\)) and unitarity coincide (up to the \(\gamma=1/2\) zero mode).
* \(d=2\): positivity (\(\gamma<1\)) and unitarity (\(\gamma\le1\)) coincide up to the logarithmic \(\gamma=1\) boundary.
* \(d\ge3\): there is a **strict gap** \(1<\gamma<d/2\) in which \(P_{2\gamma}^{S^d}\) is a positive operator (hence a positive Euclidean Gaussian measure) but the boundary generalized free field violates the CFT unitarity bound and fails reflection positivity. For example, \(d=3,\gamma=5/4\) gives \(\Delta=1/4<1/2\), while all eigenvalues of \(P_{5/2}^{S^3}\) are positive (checked in `verify.py`). This is a clean operator-theoretic separation between “positive operator” and “unitary QFT”.

Conformal fractional geometry also connects to AdS/CFT: \(P_{2\gamma}\) is the Dirichlet-to-Neumann/scattering operator for a bulk field in \(AdS_{d+1}\); the shadow relation exchanges \(\Delta\leftrightarrow d-\Delta\); La Nave--Phillips [36,37] and Paulos--Rychkov--van Rees--Zan [38] discuss boundary fractional operators and the long-range Ising CFT, where the absence of a local stress tensor invalidates the standard scale-to-conformal argument (conformal invariance is instead proved via an auxiliary defect/Caffarelli--Silvestre description). Basa--La Nave--Phillips [39] and La Nave--Phillips [40] give the nonlocal CFT/fractional Virasoro and boundary-current versions. Calcagni--Salvador-García [41] generalize the Caffarelli--Silvestre extension to multi-scale fractional field theories and give a local bulk dual and a spectral-localization representation with a continuum of masses; their construction includes nonlocal interactions and is explicitly a dual reformulation, not a proof of a new interacting fractional CFT.

Basteiro, Elfert, Erdmenger and Hinrichsen [42] propose a Bochner-based fractional Klein--Gordon equation on \(AdS_{2+1}\) and compute a kernel representation and Green function series; they conjecture that massive fractional scalar Green functions exist only in negative curvature, but this is a definition-dependent claim inside their Bochner framework (they call it a conjecture), not a general no-go. Their paper explicitly leaves the action, boundary correlators and conformal behavior open.

---

## 4. Fractional gauge/Maxwell audit

### 4.1 The gauge-invariant fractional action and its Euclidean positivity

Consider in flat \(D\) dimensions
\[
S_\sigma=\frac14\int d^D x\,F_{\mu\nu}(-\Delta)^{\sigma-1}F^{\mu\nu},
\qquad \sigma>0,
\tag{4.1}
\]
with the Euclidean or Lorentzian d'Alembertian as appropriate. In momentum space the transverse quadratic action is proportional to \((p^2)^\sigma A_\mu P^{\mu\nu}A_\nu\); the transverse propagator is \(P_{\mu\nu}/(p^2)^\sigma\). This action is exactly the La Nave--Phillips fractional 1-form action \(|d_\sigma A|^2\) with \(d_\sigma=d(-\Delta)^{(\sigma-1)/2}\), as noted in [4] and independently in the D3 swarm finding. On flat space at fixed nonzero spatial momentum \(\mathbf k\), the Euclidean-time covariance is again (2.8) with \(\gamma=\sigma\). Therefore Theorem 1 applies directly:

* for \(0<\sigma\le1\), the transverse time covariance is completely monotone/reflection positive (Stieltjes positive mixture or \(e^{-|\mathbf k|\tau}/(2|\mathbf k|)\) at \(\sigma=1\));
* for every \(\sigma>1\), it is not completely monotone and there is an explicit transverse conserved-current RP counterexample;
* the Lorentzian discontinuity/spectral density behaves as \(\sin(\pi\sigma)u^{-\sigma}\): positive for \(0<\sigma<1\), negative for \(1<\sigma<2\) (the latter is a ghost-like branch).

The rational-propagator RP violation result of Arici et al.\ [2] covers higher-derivative rational partial fractions; the general real-\(\sigma\) statement for (4.1) is the D3 result and is consistent with the scalar proof above. The scaling dimension of \(A_\mu\) is \([A]=D/2-\sigma\); in \(D=4\) the ordinary gauge coupling has dimension \([e]=\sigma-1\), negative (nonrenormalizable) for \(\sigma<1\), zero only at the local point \(\sigma=1\), and positive (but positivity already fails) for \(\sigma>1\). These are obstruction diagnostics, not a construction of fractional QED.

### 4.2 Perturbative fractional gauge QFT and fractionality versus hydrodynamics

Calcagni--Rachwał [5] study a non-Abelian gauge-invariant action of the form
\[
S=\int d^4x\,F_{\mu\nu}\big(b_0+b_{\gamma-1}\Box^{\gamma-1}\big)F^{\mu\nu},
\tag{4.2}
\]
with fractional powers of the gauge-covariant d'Alembertian. They reduce the UV quadratic gauge problem to a scalar fractional kinetic term \(\phi\Box^\gamma\phi\) and analyze power-counting renormalizability, beta functions and unitarity via splitting massive fractional operators and fakeons. In their classification, fractional gauge theory is super-renormalizable for \(1<\gamma\le2\), one-loop super-renormalizable for \(\gamma>2\), and requires the fakeon prescription; the purely fractional \(0<\gamma<1\) gauge theory is nonrenormalizable. This is a formal perturbative framework; no nonperturbative gauge-invariant fractional QED or lattice construction with a continuum limit is given.

La Nave--Phillips [4,36] connect fractional boundary Maxwell equations to bulk dilaton/p-form holographic models and to Nöther’s second theorem: multiplying a conserved current by an operator commuting with the total exterior derivative changes its scaling dimension and extends the allowable gauge transformations; this is an obstruction to canonical charge quantization, not a consistency proof. Phillips--La Nave [37] review the fractional electromagnetism/charge-quantization issue.

Tarasov’s fractional QFT/lattice papers [43] use coordinate-directed fractional differences/Riesz-type derivatives on a lattice and take a formal continuum limit; they do not prove Lorentz invariance, reflection positivity, or a unitary Hilbert space. They are mathematically interesting as discretizations but should not be cited as a consistent four-dimensional fractional QFT.

Finally, “fractional Maxwell hydrodynamics” in the repository and in viscoelasticity (Scott--Blair/springpot kernel \(G_\alpha(s)=\eta/(1+\tau^\alpha s^\alpha)\)) is a constitutive law for a dissipative medium; it is neither a gauge theory nor a fractional Laplacian on spacetime.

### 4.3 Audit of the Marino et al.\ “unitarity only at \(\alpha=0,1/2\)” claim

Marino, Nascimento, Alves and Morais Smith [7] consider in \(2+1\) dimensions
\[
\mathcal L=-\frac14F_{\mu\nu}\frac{4}{(-\Box)^\alpha}F^{\mu\nu}-e\,j^\mu A_\mu+\mathcal L_m,
\qquad 0\le\alpha<1,
\tag{4.3}
\]
so that \(\beta:=1-\alpha\in(0,1]\), and the scalar Feynman propagator is
\[
D_F(\omega,\mathbf k)=\frac{1}{(\omega^2-\mathbf k^2+i\varepsilon)^{1-\alpha}}
=\frac{1}{(\lambda+i\varepsilon)^\beta},\qquad \lambda:=\omega^2-\mathbf k^2.
\tag{4.4}
\]
They impose the generalized optical theorem in the form (their Eq. (25))
\[
2\,\mathrm{Im}(\lambda+i\varepsilon)^\beta \stackrel{?}{=} T^{-2\beta}
\quad\text{for all }\lambda,
\tag{4.5}
\]
and conclude that only \(\alpha=0\) (\(\beta=1\)) and \(\alpha=1/2\) (\(\beta=1/2\)) solve it.

There are two independent problems with this argument.

1. **Direct evaluation.** For \(\beta=1\) (\(\alpha=0\)), \(\mathrm{Im}(\lambda+i\varepsilon)=\varepsilon\) is constant. For every \(0<\beta<1\),
   \[
   \lim_{\varepsilon\downarrow0}\mathrm{Im}(\lambda+i\varepsilon)^\beta=
   \begin{cases}
   \sin(\pi\beta)|\lambda|^\beta, & \lambda<0,\\
   0, & \lambda>0,
   \end{cases}
   \tag{4.6}
   \]
   which is not constant in \(\lambda\); in particular \(\beta=1/2\) (\(\alpha=1/2\)) gives \(\sqrt{|\lambda|}\) for \(\lambda<0\) and zero for \(\lambda>0\). The numerical values in `verify_output.txt` at \(\varepsilon=10^{-8}\) are, for \(\alpha=1/2\): \(1.000,0.316,1.58\times10^{-8},5.0\times10^{-9}\) at \(\lambda=-1,-0.1,0.1,1\). Thus Eq. (4.5) fails for \(\alpha=1/2\) (and for every \(0<\alpha<1\)); only \(\alpha=0\) solves it.
2. **Their Eq. (26)--(27).** Writing \(\lambda+i\varepsilon=\rho e^{i\theta}\) with \(0<\theta<\pi\), the correct imaginary part is \(\rho^\beta\sin(\beta\theta)=\rho^{1-\alpha}\sin((1-\alpha)\theta)\), not \(\rho\sin((1-\alpha)\theta)\) as displayed in their Eq. (26). Its \(\lambda\)-derivative is proportional to \(-\alpha\rho^{-\alpha}\sin(\alpha\theta)\), which vanishes for all \(\lambda\) only at \(\alpha=0\). Their claimed second solution \(\theta=2\pi-\varepsilon\) lies outside the range \(0<\theta<\pi\), and their Eq. (27) \(\tan((1-\alpha)\theta)=\tan\theta\) at \(\alpha=1/2\) has no interior solution on \((0,\pi)\) (checked numerically: minimum difference \(5\times10^{-3}\) away from endpoints).
3. **Independent spectral check.** The discontinuity of \((\lambda+i0)^{-\beta}\) for \(0<\beta<1\) gives the positive Källén--Lehmann weight \(\rho(\lambda)=\sin(\pi\beta)\lambda^{-\beta}/\pi>0\). The Euclidean Stieltjes identity (2.4) is equivalent. Thus there is no two-point spectral obstruction for any \(0<\beta<1\), including \(\alpha\in(1/2,1)\). Whatever the status of the interacting gauge theory or PQED, the claim “only \(\alpha=0,1/2\) are unitary” is not established by [7].

This correction does not assert that every \(\alpha\in(0,1)\) gauge theory is unitary: gauge-fixing/BRST, longitudinal modes, renormalizability and the dimensionful scale \(\ell_*\) remain to be analyzed. It only removes an unsupported exclusion and identifies the algebraic error in the optical-theorem argument. The gauge-invariant action (4.1) with \(\sigma=1-\alpha=:\beta\) has positive transverse KL density for all \(0<\beta<1\), in agreement with Theorem 1.

---

## 5. Fractional worldsheet and string actions

### 5.1 Time-fractional Polyakov action: Diaz--Giusti and Diaz

Diaz and Giusti [8] propose a “fractional bosonic string” by modifying the Polyakov action with a Riemann--Liouville fractional measure in the worldsheet time coordinate:
\[
S_\alpha=-\frac{1}{4\pi\alpha'}\int_0^\ell d\sigma\int_{-\infty}^{t}d\tau\,
\frac{(t-\tau)^{\alpha-1}}{\Gamma(\alpha)}
\sqrt{-h}\,h^{ab}\partial_aX\cdot\partial_bX,
\qquad 0<\alpha<1.
\tag{5.1}
\]
They derive equations of motion, a generalized Nambu--Goto action, and discuss symmetries: target Poincaré invariance, \(\sigma\)-reparametrization and Weyl invariance (the measure is independent of \(h\) and \(\sqrt h h^{ab}\) is Weyl invariant in two dimensions) are preserved, while \(\tau\)-reparametrization is broken. They solve a simplified fractional conformal gauge and give a classical Hamiltonian/light-cone discussion. They explicitly leave quantization, residual symmetries and mass spectrum for future work. Diaz [9] further computes fractional Virasoro operators for this model and shows that they satisfy the **classical Witt algebra**, that the boundary recovers the lost \(\tau\)-reparametrization, and that the model is not the ordinary Polyakov string at finite \(\alpha\ne1\). Neither [8] nor [9] derives a central charge, a conformal anomaly, a critical dimension or a BRST cohomology; their status is classical/modified-gravity-inspired.

Chaturvedi and Nath [44] apply this fractional-action-like framework to circular cosmic string loops in FLRW, finding classical expanding/chaotic solutions; that is a classical cosmological model, not a quantum string theory.

### 5.2 Spectral fractional Polyakov action: Wu--La Nave (2026)

Wu and La Nave [10] define the spectral fractional bosonic string on a closed Riemann surface \(\Sigma\) with metric \(h\). Let \(-\Delta_h\) have nonzero eigenvalues \(\lambda_n>0\), \(A_h=P_\perp(-\Delta_h)P_\perp\), and \(A_h^s\) be the spectral power. Their Euclidean action for \(D\) embedding fields \(X^\mu\) is
\[
S_s[X;h]=\frac{\ell^{2s-2}}{4\pi\alpha'}\sum_{\mu=1}^D\sum_{n\ge1}\lambda_n^s (X_n^\mu)^2
=\frac{\ell^{2s-2}}{4\pi\alpha'}g^E_{\mu\nu}\langle A_h^{s/2}\tilde X^\mu,A_h^{s/2}\tilde X^\nu\rangle,
\tag{5.2}
\]
where \(\ell\) is a reference length needed for \(s\ne1\), and the zero mode \(x_0^\mu\) is separated. The Gaussian integral gives
\[
Z^{(s)}_{m,\perp}[h]\propto \det{}'(\ell^{2s}A_h^s)^{-D/2}
=\det{}'(\ell^2 A_h)^{-sD/2},
\tag{5.3}
\]
because \(\zeta_{A^s}(z)=\zeta_A(sz)\) implies \(\det{}'(A^s)=\det{}'(A)^s\) in zeta regularization. This identity is exact and has been checked numerically in `verify_output.txt` on the spectrum \(\lambda_n=n^2\) (as well as directly in the paper).

Their central claims are:
\[
c_{\det}=sD,\qquad sD=26\quad\Longrightarrow\quad D_*=\frac{26}{s},
\tag{5.4}
\]
with a finite local CFT completion for integer \(D\in\{1,\dots,26\}\), \(s=26/D\), \(N=26-D\) decoupled spectator bosons, total matter central charge \(D+N=26\), nilpotent BRST, modular-invariant torus determinant and ordinary one-loop beta functions with dilaton deficit \(sD-26\).

The determinant scaling (5.4) is algebraically correct for the Gaussian measure. There are, however, three qualifications that a reader must not drop:

1. **Classical Weyl invariance uses a nonlocal, metric-dependent transformation.** For a constant Weyl rescaling \(h'=e^{2c}h\), the eigenvalues scale as \(\lambda_n'=e^{-2c}\lambda_n\). If \(X\) is an ordinary worldsheet scalar of Weyl weight zero (\(X'_n=e^c X_n\) in normalized mode coordinates), then
   \[
   S_s[X;h']=e^{2(1-s)c}S_s[X;h],
   \tag{5.5}
   \]
   so the fractional action is **not** classically Weyl invariant for \(s\ne1\). The paper’s action of the Weyl group is instead (their Eq. (5.2))
   \[
   X'=I_{h'}^{-1}I_hX,\qquad
   I_h=P_0(h)+\ell^{s-1}A_h^{(s-1)/2}P_\perp(h),
   \tag{5.6}
   \]
   which for constant \(c\) multiplies the nonzero modes by \(e^{(s-1)c}\) (and for varying \(c\) is nonlocal). This is a legitimate way to define a generalized symmetry of the nonlocal model, and it reduces to ordinary Weyl invariance at \(s=1\), but it is not the standard transformation of embedding coordinates; it must be part of the definition of the model. The verification in `verify.py` confirms (5.5) and the invariance under (5.6).
2. **Finite local completion is restricted to \(s\ge1\).** The parameter \(s=26/D\) with \(D\le26\) always satisfies \(s\ge1\); the integer branch is \(D=1,2,\dots,26\) with \(s=26,13,\dots,1\), and \(N=26-D\ge0\) spectators. For \(0<s<1\), which is the actual Caffarelli--Silvestre fractional-Laplacian range, \(D_*=26/s>26\) and \(N<0\); the paper retains only the spectral determinant measure, with no finite local spectator-boson realization. For example, \(s=1/2\) would require \(D=52\), far outside the integer completion; whether a nonlocal BRST complex or OS-positive CFT exists there is left open.
3. **Reflection positivity of the \(X\) sector for \(s>1\).** By Theorem 1 applied in flat 2D, the free covariance \(A_h^{-s}\) is reflection positive in a Euclidean direction only for \(0<s\le1\). For every \(s>1\) (i.e. every nontrivial integer completion \(D<26\) in (5.4)), the fractional \(X\) sector itself fails ordinary reflection positivity; the “unitary factorizing CFT” in [10] refers to the local \(Y+\chi\) completion with \(Y=I_hX\), not to the original nonlocal \(X\) variables. The spectral composites \(X\) remain nonlocal in \(Y\); whether they can be treated as OS-local fields or whether the total nonlocal theory satisfies OS reconstruction is not established. At \(s=1,D=26\), the model reduces to the ordinary 26-boson string.

Thus [10] is a significant, careful Gaussian/determinant calculation that directly addresses the D1 question, but it is a **formal Polyakov/BRST model with an explicit nonlocal Weyl action and a conditional integer branch**, not a proof of a new nonperturbative fractional string theory or of the physical critical dimension \(D_*=26/s\) for arbitrary real \(s\). Any D1 submission must compare with it and state its assumptions.

### 5.3 Fractional Virasoro, free fractional bosons and entanglement

La Nave and Phillips [40] introduce a fractional Virasoro algebra based on fractional holomorphic derivatives \(\partial_z^\gamma\); Basa, La Nave and Phillips [39] study nonlocal CFT, find that the fractional \(TT\) OPE encodes a state-dependent central charge, and prove that a free Gaussian fixed point with a fractional Laplacian kinetic term does not realize the state-dependent central-charge structure (it has a constant central charge after a localizing field redefinition). They also show that massless B-type fractional Gaussian theories are equivalent to local Gaussian theories under a nonlocal field redefinition, while the massive deformation obstructs the localizing integration by parts. Earlier Basa--La Nave--Phillips [45] classify nonlocal Gaussian actions: B-type \(\int\phi(-\Delta)^\gamma\phi\) vs C-type \(\int\phi e^{(-\Delta)^\gamma}\phi\); massless B-type has an area law, C-type can have volume-law entanglement. The present audit adds the caveat that for \(\gamma>1\) the B-type Gaussian covariance fails reflection positivity in time (Theorem 1), so the area-law/Euclidean replica statement does not by itself define a unitary Lorentzian QFT for \(\gamma>1\).

Paulos, Rychkov, van Rees and Zan [38] show that the long-range Ising model, whose continuum description is the fractional Laplacian scalar theory, is conformally invariant at criticality despite the absence of a local stress tensor; the proof uses the auxiliary defect/Caffarelli--Silvestre description. Rajabpour [27] earlier showed conformal symmetry of the free fractional Laplacian action \(\frac12\int\Phi(-\Delta)^{\alpha/2}\Phi\) in arbitrary dimension and stressed that in two dimensions it has only global conformal symmetry, not the full local conformal algebra. These are exact CFT-level statements, not a worldsheet string construction.

### 5.4 p-adic string, nonlocal string field theory, and “fractional superstring”

**p-adic string.** The p-adic string is defined by replacing the worldsheet integrals over \(\mathbb R\) with integrals over \(\mathbb Q_p\). Its exact tree-level tachyon action in \(d\) spacetime dimensions is [13]
\[
S=\frac{p^2}{g^2(p-1)}\int d^d x\left[-\frac12\phi\,p^{-\Box/2}\phi+\frac{1}{p+1}\phi^{p+1}\right],
\qquad p^{-\Box/2}=e^{-(\ln p/2)\Box}.
\tag{5.7}
\]
The kinetic operator is an **entire exponential form factor**, not a fractional power; \(p\) enters the potential and the exponential scale \(\ln p\). The p-adic worldsheet is the Bruhat--Tits tree/non-Archimedean boundary; Ghoshal [14] argues that p-adic string theories provide a lattice/RG discretization of the ordinary string worldsheet in the \(p\to1\) limit. Brekke--Freund--Olson--Witten [46] and Volovich [47] are early primary sources; Frampton--Okada [48] gave the effective scalar field theory. Ghoshal--Sen [49] found exact solitonic lump solutions and tachyon condensation in this model. The repository’s p-adic/adelic KK monograph already treats the p-adic string kinetic operator \(T=p^{-D^2/2}\) on \(\mathbb Q_p^D\) (atomic spectrum \(\{p^{-p^{2n}/2}:n\in\mathbb Z\}\) with infinite multiplicities accumulating at 0 and 1, positive ultrametric convolution kernel, linearization of \(T\phi=\phi^p\)) and p-adic AdS/CFT; it is not fractional calculus. A critical dimension for p-adic string theory is not derived (the adelic product formula suggests \(d=26\), but that is a consistency observation, not a theorem [49, footnote]).

**Nonlocal string field theory and “nonlocal string theories.”** Witten’s cubic open string field theory [50] is noncommutative (star product) and the tachyon effective actions of string field theory typically contain entire exponential form factors \(e^{-a\Box}\); this is the “nonlocal string/nonlocal QFT” literature of Aref’eva [28], Hata [30], Tanaka [29] and Biswas--Kapusta--Reddy [31], not fractional powers. The phrase “nonlocal string theories” in Aharony--Berkooz--Silverstein [15] refers to multiple-trace deformations whose dual gravity description requires nonlocal interactions on the string worldsheet/6D bulk; it is not a fractional Laplacian. These models have their own unitarity/causality issues (e.g., Tanaka [29] on the unitarity problem in nonlocal field theories/SFT) and should not be conflated with fractional worldsheet actions.

**Fractional superstring.** The fractional superstring [11] is a genuine string worldsheet construction whose chiral algebra includes a fractional-spin current (e.g. spin \(4/3\)); it has parafermionic sectors, internal projections, reduced effective central charges, and possible critical dimensions different from 26. “Fractional” refers to worldsheet spin/parafermion statistics and algebra, not to a fractional derivative or fractional Laplacian. It is therefore not overlap for D1's spectral fractional Laplacian, but it is a terminology trap.

---

## 6. Rigorous interacting Euclidean fractional QFT and thermal fractional time

### 6.1 Fractional \(\Phi^4_3\): a constructive reflection-positive model

Duch, Gubinelli and Rinaldi [3] study on a lattice \(\varepsilon\mathbb Z^3\) the measure
\[
\nu_{\varepsilon,M}(d\varphi)=\frac{1}{Z_{\varepsilon,M}}
\exp\left\{-2\varepsilon^3\sum_{x\in(\varepsilon\mathbb Z)^3/M}
\left[\frac12\varphi(x)(-\Delta_\varepsilon)^s\varphi(x)+\frac{m^2}{2}\varphi^2+\frac{\lambda}{4}\varphi^4-\frac{r_{\varepsilon,M}}{2}\varphi^2\right]\right\}\prod_x d\varphi(x),
\tag{6.1}
\]
where \((-\Delta_\varepsilon)^s\) is the discrete **spectral** fractional Laplacian (the \(s\)-th power of the nearest-neighbor discrete Laplacian). Their main theorem:

* \(d=3\), \(s\in(3/4,1]\), \(m>0,\lambda>0\); there is a choice of mass renormalization \(r_{\varepsilon,M}\) and a tight family of measures on \(\mathcal S'(\mathbb R^3)\);
* every accumulation point \(\nu\) is non-Gaussian, translation invariant, **reflection positive**, and has quartic exponential tails \(\int e^{\theta\|(1+|\bullet|)^{-b}(1-\Delta)^{-a}\varphi\|_4^2}\nu(d\varphi)<\infty\);
* the exponential integrability is exactly what is required for Osterwalder--Schrader reconstruction [60,61]; the paper explicitly says that a full verification of all OS axioms, especially rotation invariance, is still open, and that the accumulation point is not yet directly characterized.

They also explain the threshold: the model is subcritical (superrenormalizable) when \(s>d/4\) (\(s>3/4\) for \(d=3\)); for \(s>1\) the fractional Laplacian loses the maximum principle, and the Gaussian part itself fails reflection positivity. They state that reflection positivity is expected only for \(s\le1\), and restrict for this reason to \(s\in(3/4,1]\). This is fully consistent with Theorem 1 and with Albeverio--Gottschalk [1]. Combining the two thresholds gives the corollary:

**Corollary (obstruction for the Gaussian/quartic construction in \(d\ge4\)).** For the family (6.1) in dimension \(d\), subcriticality requires \(s>d/4\), while the Gaussian part is reflection positive only for \(s\le1\). For \(d\ge4\), \(d/4\ge1\), so the open interval \((d/4,1]\) is empty: the Duch--Gubinelli--Rinaldi theorem (which relies on inheriting reflection positivity from the lattice Gaussian measures) has no parameter window in \(d\ge4\) (at \(d=4,s=1\) the theory is marginal, not subcritical). For \(d=1,2,3\) the windows are \(s\in(1/4,1]\), \((1/2,1]\), \((3/4,1]\) respectively. This is an obstruction for the standard Gaussian/quartic construction, not a proof that no other interacting nonlocal measure with non-RP Gaussian factor could ever be RP.

Prior rigorous work on this family includes Brydges--Mitter--Scoppola [51], who introduced the fractional \((\Phi^4)_3\) model as a rigorous foundation for an infrared fixed point in an \(\epsilon=s-3/4\) expansion, and the stochastic-quantization/flow-equation literature (Duch [52], Duch--Dybalski--Jahandideh [53] for the local \(P(\Phi)_2\) OS axioms). The fractional \(\Phi^4_3\) measure is thus the strongest existing example of a rigorous interacting fractional Euclidean QFT with reflection positivity; its full OS/Wightman reconstruction is the natural next theorem, not yet available.

### 6.2 Non-Gaussian noise and positivity

Albeverio--Gottschalk [1] and Albeverio--Gottschalk--Wu [34] show that replacing the Gaussian white noise in (2.14) by any Lévy noise with nonzero Poisson part destroys positive metric, even in the range where the Gaussian fractional field is a generalized free field. This is a no-go for a natural class of “interacting fractional KG” constructions via stochastic PDEs. It does not rule out the fractional \(\Phi^4_3\) measure of [3], which is a different (interacting, reflection-positive) construction; it does show that non-Gaussian convoluted white noise is not a route to a positive-metric relativistic QFT.

### 6.3 Fractional time and KMS: what is rigorous

The repository’s fractional GR Part V proves the anchored Caputo seam defect (3.5) and the Fourier-multiplier classification on the thermal circle. The concurrent D6 calculation (m3) proves exact finite \(N=2,3\) covariance failures for the \(L^1\)-Caputo Euclidean measure, and verifies the positive benchmark that Gibbs states of \(H^\alpha\) on \(S^1_\beta\) are KMS and OS reflection positive mode-by-mode. The inverse-stable subordinator representation \(S_\alpha(t)=E[e^{-E_tL}]\) with \(E[E_t^k]=k!t^{\alpha k}/\Gamma(\alpha k+1)\) is nonstationary and should not be confused with a time-translation-invariant KMS dynamics. Atman--Şirin [35] is a formal Caputo nonlocal-field proposal; it does not prove the KMS or OS axioms. The periodic Weyl derivative with \(0<\alpha<1\) has positive Hermitian symbol but its reflection positivity on the circle remains an open finite-mode/infinite-mode problem.

---

## 7. Fractional Dirac, fractional supersymmetry, and statistics: source status

### 7.1 Fractional Dirac

There is no comparably developed rigorous Lorentzian fractional Dirac QFT literature. What exists falls into several distinct classes:

* **Spectral fractional powers of a Dirac operator.** Quan and Uhlmann [54] define \(D\!\!\!/^{\,\alpha}\) on a closed Riemannian manifold for \(0<\alpha<1\) by spectral functional calculus and solve a fractional Calderón inverse problem. This is elliptic/Riemannian geometry, not a Lorentzian QFT or a unitary Hamiltonian.
* **Coordinate/Caputo fractional Dirac equations.** Raspini [55] writes a fractional Dirac equation of order \(2/3\); Zavada [56] discusses relativistic wave equations with fractional derivatives/pseudodifferential operators; Baleanu and Muslih [57] formulate classical fields with Riemann--Liouville fractional derivatives; Atman--Şirin [35] propose Caputo equal-time commutators. These are formal wave equations/proposals. Conformable “fractional Dirac” papers use a local derivative \(t^{1-\alpha}\partial_t\) (e.g. [58]) and are not nonlocal fractional calculus.
* **Algebraic roots of the Klein--Gordon/Dirac operator.** Plyushchay and Rausch de Traubenberg [59] construct a “cubic root of the Klein--Gordon equation” using a Clifford algebra of a cubic polynomial; this produces anyon-like fields in \(1+1\), not a fractional derivative. It belongs to fractional-spin/parafermion algebra, not fractional calculus.

The repository’s fractional QM volume explicitly leaves fractional Dirac and fractional Maxwell systems open. A rigorous construction of a Lorentzian fractional Dirac field with a positive energy Hilbert space, causal propagation and a consistent spin-statistics structure is an open problem; the isotropic fractional d'Alembertian KL obstruction (Section 3.2) applies to its scalar square, and naive spatial/temporal fractionalizations face the same Lorentz/unitarily issues as scalar fields.

### 7.2 Fractional supersymmetry and fractional statistics

The literature on “fractional supersymmetry” [12] is an algebraic/parafermionic subject: \(Q^F=1\) or \(Q^N=P\), generalized Grassmann variables with arbitrary phase, \(q\)-deformed bosons at roots of unity, anyonic lines, fractional superalgebras. It is not the continuous fractional derivative of Caputo/RL. The concurrent D7 swarm (m6) constructs a different, explicitly \(\mathbb Z_2\)-graded Fourier-multiplier model on \(S^1\): \(Q_s=\mathrm{sgn}(D)|D|^s\), \(H_s=Q_s^2=(-\Delta)^s\), with reflection grading; it reports the supertrace/index is 1, tests odd deformations \(D_s+W'\), and shows \(D_s\) is differential iff \(s\) is an odd positive integer. That construction is a finite-mode exact fractional operator model and also stresses that anyonic phases require twisted bundles, not fractional \(s\). No physical identification of fractional-derivative nonlocality with anyonic fractional statistics is justified.

---

## 8. Prior-art map, novelty flags, and corrections

### 8.1 What is already known (selected map)

| Area | Primary sources (verified) | Status |
|---|---|---|
| Fractional Laplacian definitions/analysis | [16--19] | Exact on \(\mathbb R^d\); bounded-domain variants differ |
| Fractional Gaussian fields | [19] | Exact probability theory; survey of \((-\Delta)^{-s/2}W\); Markov property fails noninteger |
| Fractional KG/white-noise Wightman theory | [1,34] | Exact no-positive-metric theorem; threshold \(\alpha\le1/2\) (covariance exponent \(\gamma=2\alpha\le1\)); analytic continuation except positivity |
| Rational higher-derivative RP no-go | [2] | Exact RP violation for rational propagators |
| Fractional \(\Phi^4_3\) construction | [3,51] | Rigorous reflection-positive measure for \(3/4<s\le1\); full OS/rotation invariance open |
| Fractional d'Alembertian scalar/gauge/gravity QFT | [5,6,20,22] | Perturbative renormalizability and unitarity prescriptions; KL positivity \(0<\gamma<1\); fakeons/splitting; not constructive |
| Fractional Maxwell/PQED in 2+1 | [4,7,36,37] | Exact action/fractional forms; Marino optical-theorem claim flawed; full gauge Hilbert-space analysis open |
| Fractional KG Casimir/thermal free energies | [64,65,66] | Gaussian free-energy/Casimir calculations for fractional KG types I--III; no Wightman/OS theorem for interacting finite-T |
| Fractional KG on AdS | [42] | Definition-dependent Bochner kernel/Green series; action, boundary correlators open |
| Fractional conformal geometry/AdS | [24--27,38,39,41] | Exact GJMS/scattering, long-range Ising conformal invariance, nonlocal CFT/fractional Virasoro; no local stress tensor |
| Fractional worldsheet | [8,9,10] | Classical time-fractional Polyakov; spectral fractional Polyakov determinant and conditional \(D_*=26/s\); no nonperturbative OS/BRST string |
| p-adic string | [13,14,46--49] | Exact tree action \(e^{-(\ln p/2)\Box}\), tachyon lumps, worldsheet lattice/RG; no critical-dimension theorem |
| Nonlocal string/SFT | [15,28--31,50] | Entire form factors/multitrace deformations/star product; not fractional calculus |
| Fractional superstring/SUSY/statistics | [11,12,59] | Different notions (fractional spin currents, \(Q^F=1\), anyons) |
| Caputo/RL field quantization | [35, repo] | Formal proposals; anchored Caputo breaks KMS; finite-mode no-gos |

### 8.2 Explicit novelty/correction register

1. **“First fractional QFT” is false.** Basa’s 2024 thesis and papers [39,45], Calcagni’s series [5,6,20,22], Tarasov [43], Frassino--Panella [21], Albeverio--Gottschalk [1], Duch et al.\ [3], Lim--Teo [64--66], and Atman--Şirin [35] already cover many models. A submission claiming first fractional QFT or first fractional KG quantization is contradicted by [1,21,34,64].
2. **Claims of first derivation of a fractional worldsheet action or of the spectral fractional critical dimension are false.** Diaz--Giusti [8] and Diaz [9] already formulated fractional Polyakov strings and fractional Virasoro/Witt algebras; Wu--La Nave [10] already derived \(c_{\det}=sD\), \(D_*=26/s\), and the conditional integer completion with spectators. What remains genuinely open is the nonlocal OS/BRST construction (especially \(0<s<1\)), the interpretation of the transported Weyl action, and the \(s>1\) nonunitarity of the \(X\) sector.
3. **The Marino et al.\ “only \(\alpha=0,1/2\)” claim is not established.** See Section 4.3: their Eq. (25) fails for every \(0<\beta<1\), including \(\alpha=1/2\); their Eq. (27) has no interior solution; the KL density is positive for all \(0<\gamma<1\). This is a concrete correction to a published claim and should be checked independently by anyone citing [7].
4. **Basa et al.'s B-type massless equivalence does not make it unitary for all \(\gamma\).** The Gaussian field redefinition \(Y=I_hX\) localizes the action for massless B-type at fixed metric, but for \(\gamma>1\) the original fractional covariance is not reflection positive in time (Theorem 1); their EE area-law computation must be read as Euclidean replica/entanglement in a spatial slicing, not as a Lorentzian QFT theorem for \(\gamma>1\).
5. **The conformal fractional Laplacian is not the naive spectral fractional Laplacian off flat space.** Eq. (3.10) exhibits the difference on \(S^2\); strict positivity of \(P_{2\gamma}\) iff \(0<\gamma<d/2\) is weaker than the unitary/OS condition \(\gamma\le1\) for \(d\ge3\). Claiming “\(P_{2\gamma}>0\)” implies “unitary boundary CFT” in \(d\ge3\) is wrong.
6. **“Fractional superstring”, “fractional supersymmetry”, “p-adic string”, “nonlocal string theory” and “fractional Maxwell” have distinct meanings.** See Section 1.2 and 5.4; any use of these terms must define the operator and cite the corresponding literature, not conflate with fractional calculus.
7. **Anchored Caputo QFT is not a Lorentz-invariant/KMS construction.** The repository and D6 finite-mode results show exact failures; Atman--Şirin [35] is formal. Conversely, the periodic Weyl derivative is translation invariant but nonlocal in all Matsubara modes and its 0<α<1 positivity/OS status is open.
8. **“No massive fractional KG in flat space” is not a theorem.** Basteiro et al.\ [42] state this as a conjecture inside a Bochner Lorentzian definition; standard spectral/KL constructions [1,6,20,21] exist in flat space (in various dimensions and definitions). Treat [42] as a definition-dependent AdS calculation, not a general no-go.
9. **Ignatyuk--Ogarkov--Skliannyi [33] is not a fractional-derivative QFT.** Its action has a generic nonlocal quadratic form plus a fractional-power potential \(|\phi|^\alpha\), \(\alpha\in(1,2)\); the “fractional” refers to the potential exponent. Kleinert [67] is a heuristic Lévy-path effective action for strongly interacting systems, not a rigorous QFT. Tarasov [43] gives formal lattice/regularization schemes, not a proof of unitarity or Lorentz invariance.
10. **Full interacting fractional QFT is not equivalent to free generalized free fields.** Albeverio--Gottschalk’s no-go applies to non-Gaussian convoluted white noise, whereas fractional \(\Phi^4_3\) [3] is a different interacting measure that passes the reflection positivity test but still lacks a full OS proof. The distinction between free generalized fields (KL positive 0<γ≤1) and interacting constructions must be kept explicit.

### 8.3 What is new in this audit (relative to the repository and the checked literature)

This report does not claim a new physical replacement theory. Its additions are:

* a **verified map** of the external fractional-QFT/string literature not collected in the repository (especially [1,3,5,6,8,9,10,19,21,34,38,39,41,42]);
* the **sharp scalar theorem** (Theorem 1) with a complete elementary proof and explicit negative test function, and its comparison with the Albeverio--Gottschalk \(\alpha=\gamma/2\) convention and Arici et al.'s rational-propagator result; no priority is claimed for the threshold itself, which is already implicit/explicit in [1,6,21];
* the **obstruction corollary for the standard subcritical fractional \(\Phi^4_d\) construction in \(d\ge4\)** obtained by combining [3] with the \(s\le1\) Gaussian RP threshold;
* the **algebraic critique of Marino et al.** (Section 4.3) and the explicit KL positivity check for all \(0<\gamma<1\);
* the **audit of Wu--La Nave** (Section 5.2): exact verification of \(\det(A^s)=\det(A)^s\), the nonlocal character of their Weyl action, the restriction of finite spectator completion to \(s=26/D\ge1\), and the \(s>1\) reflection-positivity caveat for the \(X\) sector;
* the **GJMS positivity versus unitarity window** comparison (Section 3.4) and the \(S^1/S^2\) explicit examples;
* the collection of **terminology traps** and source classification (Sections 1, 5, 7).

---

## 9. Open obstructions and recommended directions

1. **Full OS reconstruction for fractional \(\Phi^4_3\).** Prove rotation invariance (and all remaining OS axioms/Wightman axioms) for the measure of [3] in \(3/4<s\le1\); check uniqueness, mass gap, and the \(s\downarrow3/4\) critical limit. The obstruction for the standard Gaussian/quartic construction in \(d\ge4\) means this constructive route is intrinsically low-dimensional (unless interactions can restore positivity).
2. **Interacting fractional QFT in four dimensions.** Within the spectral-Laplacian family, \(s>1\) is needed for subcriticality but fails Gaussian reflection positivity; \(s\le1\) is nonrenormalizable/UV irrelevant or requires new counterterms. A different nonlocal structure (entire form factor, Lorentz-invariant self-adjoint fractional \(\Box\), or gauge constraints) is needed; Calcagni--Briscese’s fakeon/splitting prescriptions remain perturbative and should be tested for OS positivity/constructive measure.
3. **Fractional gauge theory.** Establish a positive-metric/BRST Hilbert space for the transverse action (4.1) with \(0<\sigma<1\), including longitudinal/ghost sectors and the dimensionful scale; or prove a no-go beyond the free transverse two-point function. Re-examine [7] with a proper KL/BRST analysis. The relation to PQED (a projection of 4D QED) should be made precise; the optical-theorem argument of [7] is not enough.
4. **Fractional worldsheet.** Define an OS-positive nonlocal worldsheet theory for \(0<s<1\), or prove that the transported Weyl symmetry/nonlocal BRST complex cannot yield a positive-metric string Hilbert space. Clarify whether the integer branch \(s=26/D\ge1\) is only a formal field-redefined local 26-boson string, and analyze gauge-fixing/ghost/BRST cohomology and background beta functions for noninteger \(s\). Compare with Diaz--Giusti and with p-adic/entire-form-factor strings.
5. **Fractional Dirac and spin-statistics.** Construct a Lorentz-covariant fractional Dirac operator with a positive energy Hilbert space and causal commutator, or prove a no-go from the scalar KL/RP obstruction and the absence of a local stress tensor. Clarify the relation between spectral fractional powers of \(D\!\!\!/\), coordinate Caputo equations, and parafermionic/fractional-spin algebras.
6. **Temporal fractional KMS.** Determine whether the periodic Weyl fractional derivative with \(0<\alpha<1\) gives a positive transfer matrix/OS measure on the thermal circle, and characterize the Bernstein/subordination class of memory kernels that preserve complete positivity and KMS. Anchored Caputo and finite-mode no-gos are settled; the subcritical periodic range is open.
7. **Conformal fractional geometry/AdS.** Analyze the boundary shadow/generalized free field unitarity windows for GJMS operators on \(S^d\) in \(d\ge3\), the absence/presence of a local stress tensor and OPE data for the long-range Ising CFT, and the interacting Caffarelli--Silvestre bulk dual [41]. The distinction between positive \(P_{2\gamma}\) and unitary boundary CFT must be built into any AdS/CFT claim.
8. **Non-Gaussian fractional fields.** Extend the Albeverio--Gottschalk no-positive-metric theorem beyond convoluted white noise and beyond scalar fields, and compare with the reflection-positive fractional \(\Phi^4_3\) measure; identify the precise boundary between positive-metric and Krein-space models.
9. **p-adic/fractional/entire unification.** Clarify the precise relation between p-adic string discretizations, entire-form-factor nonlocal SFT, and spectral fractional Laplacians; check whether any continuum limit of p-adic data yields a reflection-positive nonlocal string worldsheet, and whether a critical dimension exists.
10. **Lattice/torus reflection-positivity thresholds.** The continuum theorem (Theorem 1) and the interacting lattice construction [3] suggest checking exact finite-lattice/torus thresholds for spectral fractional Laplacians \((-\Delta_\varepsilon)^s\) and \(m>0\), including the \(s>1\) failure and the \(s\to1\) local limit; this is the finite-mode counterpart of the D2 question.

---

## 10. Reproducibility and source access

* `verify.py` runs all symbolic/numerical checks described above; it requires only standard `numpy`, `scipy`, `mpmath` (no network).
* `verify_output.txt` is the full captured output; it ends with `ALL BENCHMARK CHECKS PASSED.`
* `sources.md` lists every primary source used, with journal/DOI/arXiv identifiers and whether it was read in full, abstract-only, or metadata-only.
* All external sources were accessed on 26 December 2026. Several 2026 preprints (notably [10,41,6]) are recent; their claims are summarized with their stated assumptions and caveats, not treated as settled nonperturbative results. Some older journal articles (e.g. [64,65]) were read through arXiv/review versions; exact page/volume data were cross-checked with INSPIRE/Crossref where available.

---

## References

[1] S. Albeverio and H. Gottschalk, *Quantum fields obtained from convoluted generalized white noise never have positive metric*, Lett. Math. Phys. **106** (2016) 575–581; DOI:10.1007/s11005-016-0817-y; arXiv:1506.01329.  
[2] F. Arici, D. Becker, C. Ripken, F. Saueressig and W. D. van Suijlekom, *Reflection positivity in higher derivative scalar theories*, J. Math. Phys. **59** (2018) 082302; DOI:10.1063/1.5027231; arXiv:1712.04308.  
[3] P. Duch, M. Gubinelli and P. Rinaldi, *Parabolic stochastic quantisation of the fractional \(\Phi^4_3\) model in the full subcritical regime*, J. Eur. Math. Soc. (2026); DOI:10.4171/JEMS/1816; arXiv:2303.18112.  
[4] G. La Nave and P. W. Phillips, *Anomalous dimensions for boundary conserved currents in holography via the Caffarelli–Silvestre mechanism for p-forms*, Commun. Math. Phys. **366** (2019) 119–137; DOI:10.1007/s00220-019-03292-z; arXiv:1708.00863.  
[5] G. Calcagni and L. Rachwał, *Ultraviolet-complete quantum field theories with fractional operators*, JCAP **09** (2023) 003; DOI:10.1088/1475-7516/2023/09/003; arXiv:2210.04914.  
[6] G. Calcagni and F. Briscese, *Perturbative unitarity of fractional field theories and gravity*, JHEP **09** (2026) 206; DOI:10.1007/JHEP09(2026)206; arXiv:2603.25709.  
[7] E. C. Marino, L. O. Nascimento, V. S. Alves and C. Morais Smith, *Unitarity of theories containing fractional powers of the d’Alembertian operator*, Phys. Rev. D **90** (2014) 105003; DOI:10.1103/PhysRevD.90.105003; arXiv:1408.1637.  
[8] V. A. Diaz and A. Giusti, *Fractional Bosonic Strings*, J. Math. Phys. **59** (2018) 033509; DOI:10.1063/1.5021776; arXiv:1710.09370.  
[9] V. A. Diaz, *Virasoro Algebra and Asymptotic Symmetries from Fractional Bosonic Strings*, arXiv:2009.11316.  
[10] T. Wu and G. La Nave, *Spectral Fractional Bosonic Strings: Exact Polyakov Measure and the Critical Dimension*, arXiv:2609.27873 (21 Aug 2026).  
[11] P. C. Argyres and K. R. Dienes, *Central charge reduction and space-time statistics in the fractional superstring*, Phys. Rev. Lett. **71** (1993) 819–822, DOI:10.1103/PhysRevLett.71.819, arXiv:hep-th/9305093; K. R. Dienes, *The world sheet conformal field theory of the fractional superstring*, Nucl. Phys. B **413** (1994) 103–161, DOI:10.1016/0550-3213(94)90616-5, arXiv:hep-th/9305094; P. C. Argyres, E. Lyman and S.-H. H. Tye, Phys. Rev. D **46** (1992) 4533, arXiv:hep-th/9205113.  
[12] N. Mohammedi, *Fractional supersymmetry*, Mod. Phys. Lett. A **10** (1995) 1287–1292, DOI:10.1142/S021773239500140X, arXiv:hep-th/9412133; R. S. Dunne, A. J. Macfarlane, J. A. de Azcárraga and J. C. Pérez Bueno, *Geometrical foundations of fractional supersymmetry*, Int. J. Mod. Phys. A **12** (1997) 3275–3306, DOI:10.1142/S0217751X97001729, arXiv:hep-th/9610087.  
[13] D. Ghoshal and A. Sen, *Tachyon condensation and brane descent relations in p-adic string theory*, Nucl. Phys. B **584** (2000) 300–312; DOI:10.1016/S0550-3213(00)00377-1; arXiv:hep-th/0003278.  
[14] D. Ghoshal, *p-adic string theories provide lattice discretization to the ordinary string worldsheet*, Phys. Rev. Lett. **97** (2006) 151601; DOI:10.1103/PhysRevLett.97.151601; arXiv:hep-th/0606082.  
[15] O. Aharony, M. Berkooz and E. Silverstein, *Multiple trace operators and nonlocal string theories*, JHEP **08** (2001) 006, DOI:10.1088/1126-6708/2001/08/006, arXiv:hep-th/0105309; *Nonlocal string theories on AdS(3)×S^3 and stable nonsupersymmetric backgrounds*, Phys. Rev. D **65** (2002) 106007, DOI:10.1103/PhysRevD.65.106007, arXiv:hep-th/0112178.  
[16] M. Kwaśnicki, *Ten equivalent definitions of the fractional Laplace operator*, Fract. Calc. Appl. Anal. **20** (2017) 7–51; DOI:10.1515/fca-2017-0002.  
[17] E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker’s guide to the fractional Sobolev spaces*, Bull. Sci. Math. **136** (2012) 521–573; DOI:10.1016/j.bulsci.2011.12.004.  
[18] L. Caffarelli and L. Silvestre, *An extension problem related to the fractional Laplacian*, Commun. Partial Differ. Equ. **32** (2007) 1245–1260; DOI:10.1080/03605300600987306.  
[19] A. Lodhia, S. Sheffield, X. Sun and S. S. Watson, *Fractional Gaussian fields: a survey*, Probab. Surveys **13** (2016) 1–56; DOI:10.1214/14-PS243; arXiv:1407.5598.  
[20] G. Calcagni, *Quantum scalar field theories with fractional operators*, Class. Quantum Grav. **38** (2021) 165006; DOI:10.1088/1361-6382/ac103c; arXiv:2102.03363.  
[21] A. M. Frassino and O. Panella, *Quantization of nonlocal fractional field theories via the extension problem*, Phys. Rev. D **100** (2019) 116008; DOI:10.1103/PhysRevD.100.116008; arXiv:1907.00733.  
[22] G. Calcagni and G. Nardelli, *Representations of the fractional d’Alembertian and initial conditions in fractional dynamics*, Chaos Solitons Fractals **201** (2025) 117401; DOI:10.1016/j.chaos.2025.117401; arXiv:2505.21485.  
[23] Repository, `fractional_general_relativity_findings.tex`, Part V, Sec. 6 (anchored Caputo KMS seam defect; periodic Fourier multiplier).  
[24] C. R. Graham and M. Zworski, *Scattering matrix in conformal geometry*, Invent. Math. **152** (2003) 89–118; DOI:10.1007/s00222-002-0268-1.  
[25] S.-Y. A. Chang and M. del Mar González, *Fractional Laplacian in conformal geometry*, Adv. Math. **226** (2011) 1410–1432; DOI:10.1016/j.aim.2010.07.016.  
[26] M. del Mar González, *Recent progress on the fractional Laplacian in conformal geometry*, in *Recent Developments in Nonlocal Theory* (2017) 236–273; DOI:10.1515/9783110571561-008; arXiv:1609.08988.  
[27] M. A. Rajabpour, *Conformal symmetry in non-local field theories*, JHEP **06** (2011) 076; DOI:10.1007/JHEP06(2011)076; arXiv:1103.3625.  
[28] I. Ya. Aref’eva, *Nonlocal string tachyon as a model for cosmological dark energy*, AIP Conf. Proc. **826** (2006) 301–311; DOI:10.1063/1.2193132; arXiv:astro-ph/0410443.  
[29] S. Tanaka, *Unitarity problem in nonlocal field theories: some remarks on string field theory*, Prog. Theor. Phys. **80** (1988) 566; DOI:10.1143/PTP.80.566.  
[30] H. Hata, *Quantization of nonlocal field theory and string field theory. 1,2*, Phys. Lett. B **217** (1989) 438, 445; DOI:10.1016/0370-2693(89)90075-0, 10.1016/0370-2693(89)90076-2.  
[31] T. Biswas, J. Kapusta and A. Reddy, *Thermodynamics of string field theory motivated nonlocal models*, JHEP **12** (2012) 008; DOI:10.1007/JHEP12(2012)008; arXiv:1201.1580.  
[32] R. Khalil, M. Al Horani, A. Yousef and M. Sababheh, *A new definition of fractional derivative*, J. Comput. Appl. Math. **264** (2014) 65–70; DOI:10.1016/j.cam.2014.01.002; and the repository survey `fractional_calculus_survey.tex` on the local/conformable critique.  
[33] N. A. Ignatyuk, S. L. Ogarkov and D. V. Skliannyi, *Nonlocal Fractional Quantum Field Theory and Converging Perturbation Series*, Symmetry **15** (2023) 1823; DOI:10.3390/sym15101823; arXiv:2303.16011.  
[34] S. Albeverio, H. Gottschalk and J.-L. Wu, *Convoluted generalized white noise, Schwinger functions and their analytic continuation to Wightman functions*, Rev. Math. Phys. **8** (1996) 763–817; DOI:10.1142/S0129055X96000287; arXiv:math-ph/0409056.  
[35] K. G. Atman and H. Şirin, *Quantization of nonlocal fields via fractional calculus*, Phys. Scr. **97** (2022) 065203; DOI:10.1088/1402-4896/ac6b60.  
[36] G. La Nave and P. W. Phillips, *Geodesically complete metrics and boundary non-locality in holography: consequences for the entanglement entropy*, Phys. Rev. D **94** (2016) 126018; DOI:10.1103/PhysRevD.94.126018; arXiv:1605.07525.  
[37] P. W. Phillips and G. La Nave, *Nöther’s second theorem as an obstruction to charge quantization*, Springer Proc. Math. Stat. **335** (2019) 135–150; DOI:10.1007/978-981-15-7775-8_9; arXiv:1911.05750.  
[38] M. F. Paulos, S. Rychkov, B. C. van Rees and B. Zan, *Conformal invariance in the long-range Ising model*, Nucl. Phys. B **902** (2016) 246–291; DOI:10.1016/j.nuclphysb.2015.10.018; arXiv:1509.00008.  
[39] B. Basa, G. La Nave and P. W. Phillips, *Nonlocal conformal field theory* / *Nonlocal conformal theories have state-dependent central charges*, arXiv:2011.04662; and B. Basa, *Fractional quantum field theory*, PhD thesis, University of Illinois Urbana-Champaign (2024).  
[40] G. La Nave and P. W. Phillips, *Fractional Virasoro algebras*, Adv. Theor. Math. Phys. **23** (2019) 1631–1655; DOI:10.4310/ATMP.2019.v23.n6.a5; arXiv:1704.05065.  
[41] G. Calcagni and I. Salvador-García, *Holography and localization in fractional field theory*, arXiv:2610.38806 (28 Oct 2026).  
[42] P. Basteiro, J. Elfert, J. Erdmenger and H. Hinrichsen, *Fractional Klein–Gordon equation on AdS_{2+1}*, J. Phys. A **55** (2022) 364002; DOI:10.1088/1751-8121/ac82d5; arXiv:2201.10870.  
[43] V. E. Tarasov, *Fractional Quantum Field Theory: From Lattice to Continuum*, Adv. High Energy Phys. **2014** 957863, DOI:10.1155/2014/957863; *Lattice fractional quantum field theory: Exact differences approach*, Mod. Phys. Lett. A **36** (2021) 2140001, DOI:10.1142/S0217732321400010; *Fractional Derivative Regularization in QFT*, Adv. High Energy Phys. **2018** 7612490, DOI:10.1155/2018/7612490; arXiv:1805.08566.  
[44] P. Chaturvedi and B. Nath, *Fractional Cosmic String Loops in Expanding Universe*, arXiv:2604.26538.  
[45] B. Basa, G. La Nave and P. W. Phillips, *Classification of nonlocal actions: area versus volume entanglement entropy*, Phys. Rev. D **101** (2020) 106006; DOI:10.1103/PhysRevD.101.106006; arXiv:1907.09494.  
[46] L. Brekke, P. G. O. Freund, M. Olson and E. Witten, *Nonarchimedean string dynamics*, Nucl. Phys. B **302** (1988) 365–402; DOI:10.1016/0550-3213(88)90207-6.  
[47] I. V. Volovich, *p-adic string*, Class. Quantum Grav. **4** (1987) L83; DOI:10.1088/0264-9381/4/4/003.  
[48] P. H. Frampton and Y. Okada, *Effective scalar field theory of p-adic string*, Phys. Rev. D **37** (1988) 3077; DOI:10.1103/PhysRevD.37.3077.  
[49] D. Ghoshal and A. Sen, [13]; D. Ghoshal and T. Kawano, *Towards p-adic string in constant B-field*, Nucl. Phys. B **710** (2005) 577–598, DOI:10.1016/j.nuclphysb.2004.12.025, arXiv:hep-th/0409311.  
[50] E. Witten, *Noncommutative geometry and string field theory*, Nucl. Phys. B **268** (1986) 253; DOI:10.1016/0550-3213(86)90155-0.  
[51] D. Brydges, P. K. Mitter and B. Scoppola, *Critical \((\Phi^4)_3,\epsilon\)*, Commun. Math. Phys. **240** (2003) 281–327; DOI:10.1007/s00220-003-0895-4.  
[52] P. Duch, *Flow equation approach to singular stochastic PDEs*, Probab. Math. Phys. **6** (2025) 327–437; DOI:10.2140/pmp.2025.6.327; arXiv:2109.11380.  
[53] P. Duch, W. Dybalski and A. Jahandideh, *Stochastic quantization of two-dimensional \(P(\Phi)\) quantum field theory*, Ann. Henri Poincaré **26** (2025) 1055–1086; DOI:10.1007/s00023-024-01447-w; arXiv:2311.04137.  
[54] H. Quan and G. Uhlmann, *The Calderón problem for the fractional Dirac operator*, arXiv:2204.00965.  
[55] A. Raspini, *Simple solutions of the fractional Dirac equation of order 2/3*, Phys. Scr. **64** (2001) 20; DOI:10.1238/Physica.Regular.064a00020.  
[56] P. Zavada, *Relativistic wave equations with fractional derivatives and pseudodifferential operators*, J. Appl. Math. **2** (2002) 163–197; DOI:10.1155/S1110757X02110102; arXiv:hep-th/0003126.  
[57] D. Baleanu and S. I. Muslih, *Lagrangian formulation of classical fields within Riemann–Liouville fractional derivatives*, arXiv:hep-th/0510071.  
[58] F. S. Mozaffari, H. Hassanabadi, H. Sobhani and W. S. Chung, *Investigation of the Dirac equation by using the conformable fractional derivative*, J. Korean Phys. Soc. **72** (2018) 987–990; DOI:10.3938/jkps.72.987 — conformable/local derivative, not nonlocal fractional calculus.  
[59] M. S. Plyushchay and M. Rausch de Traubenberg, *Cubic root of Klein–Gordon equation*, Phys. Lett. B **477** (2000) 276–284; DOI:10.1016/S0370-2693(00)00190-8; arXiv:hep-th/0001067.  
[60] T. K. Osterwalder and R. Schrader, *Axioms for Euclidean Green’s functions*, Commun. Math. Phys. **31** (1973) 83–112, DOI:10.1007/BF01645738; *Axioms for Euclidean Green’s functions II*, Commun. Math. Phys. **42** (1975) 281–305, DOI:10.1007/BF01608978.  
[61] J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, Springer (1987).  
[62] N. Laskin, *Fractional quantum mechanics*, Phys. Rev. E **62** (2000) 3135–3145, DOI:10.1103/PhysRevE.62.3135; *Fractional Schrödinger equation*, Phys. Rev. E **66** (2002) 056108, DOI:10.1103/PhysRevE.66.056108; Y. Wei, *Comment on “Fractional quantum mechanics” and “Fractional Schrödinger equation”*, Phys. Rev. E **93** (2016) 066103, DOI:10.1103/PhysRevE.93.066103; N. Laskin, *Reply*, Phys. Rev. E **93** (2016) 066104, DOI:10.1103/PhysRevE.93.066104.  
[63] Repository, `fractional_calculus_survey.tex`, `fractional_quantum_mechanics_findings.tex`, `fractional_pde_findings.tex`, `fractional_general_relativity_findings.tex`, `fractional_differential_geometry_findings.tex`, `padic_adelic_kk_paper.tex`.  
[64] S. C. Lim and L. P. Teo, *Casimir effect associated with fractional Klein–Gordon field*, arXiv:1103.1673; C. H. Eab, S. C. Lim and L. P. Teo, *Finite temperature Casimir effect for a massless fractional Klein–Gordon field with fractional Neumann conditions*, J. Math. Phys. **48** (2007) 6035–6060, DOI:10.1063/1.2760374, arXiv:0804.3915.  
[65] S. C. Lim, *Fractional derivative quantum fields at positive temperature*, Physica A **363** (2006) 269–281; DOI:10.1016/j.physa.2005.08.005; S. C. Lim and L. P. Teo, *Topological symmetry breaking of self-interacting fractional Klein–Gordon field theories on toroidal spacetime*, J. Phys. A **41** (2008) 145403, DOI:10.1088/1751-8113/41/14/145403, arXiv:0804.3910.  
[66] S. C. Lim and C. H. Eab, *Fractional quantum fields*, in *Applications in Physics, Part B* (2019) 237–256; DOI:10.1515/9783110571721-010.  
[67] H. Kleinert, *Fractional quantum field theory, path integral, and stochastic differential equation for strongly interacting many-particle systems*, EPL **100** (2012) 10001; DOI:10.1209/0295-5075/100/10001; arXiv:1210.2630.  
[68] G. Calcagni, *Multi-fractional theories: an updated review*, Mod. Phys. Lett. A **36** (2021) 2140006; DOI:10.1142/S021773232140006X; arXiv:2103.06557.  
[69] G. Calcagni, *Classical and quantum gravity with fractional operators*, Class. Quantum Grav. **38** (2021) 169601; *Fractal universe and quantum gravity*, Phys. Rev. Lett. **104** (2010) 251301; used only for terminology distinction between multi-fractional/varying-dimension theories and constant-order fractional operators.

---

