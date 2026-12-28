# Fractional gauge theory in the spectral-Maxwell family: exact transverse reduction, reflection-positivity threshold, and no-go for UV-smoothing powers

**Scope.** This note studies one explicit, free, flat-space nonlocal Abelian gauge model. It establishes exact algebraic identities and a sharp positivity threshold. It does **not** propose a replacement for QED or string theory, and it makes no claim about an interacting continuum renormalization beyond dimensional power counting. Euclidean and Lorentzian statements are kept separate.

Throughout, spacetime is either flat Euclidean \(\mathbb R^D\) (\(D\ge 2\)) or a flat \(D\)-torus, \(\Delta=-\sum_{\mu=0}^{D-1}\partial_\mu^2\), and \((-\Delta)^\alpha\) is the spectral fractional power (Fourier multiplier \(|\mathbf p|^{2\alpha}\) on \(\mathbb R^D\), and the corresponding function of the positive torus Laplacian for nonzero modes). We write \(p_E^2=p_0^2+|\mathbf p|^2\). For continuum infrared finiteness of a propagator \(p_E^{-2\sigma}\) we require \(2\sigma<D\), or else use the nonzero torus modes or an IR regulator; the local threshold failure at \(k>0\) is already present whenever such a spatial mode exists.

## 1. The model and its exact equivalence to a known fractional 1-form action

For \(\sigma>0\) define
\[
 S_\sigma[A]=\frac14\int d^D x\;F_{\mu\nu}(x)\,(-\Delta)^{\sigma-1}F^{\mu\nu}(x),
 \qquad F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu ,
 \tag{1.1}
\]
with the zero mode omitted on a torus. At \(\sigma=1\), (1.1) is ordinary Maxwell. The action is invariant under the usual Abelian gauge transformation \(A\to A+d\lambda\) because \(F\) is unchanged.

Let \(d\) be the exterior derivative and let \(d_\sigma=d(-\Delta)^{(\sigma-1)/2}\), following La Nave and Phillips [1,2]. Because the flat Laplacian commutes with \(d\), for every smooth compactly supported 1-form \(A\),
\[
 \|d_\sigma A\|_{L^2}^2
 =\|d(-\Delta)^{(\sigma-1)/2}A\|^2
 =\langle dA,(-\Delta)^{\sigma-1}dA\rangle .
 \tag{1.2}
\]
Consequently, up to the conventional \(1/4\),
\[
 \boxed{\ S_\sigma[A]=\frac14\,\|d_\sigma A\|^2\ } .
 \tag{1.3}
\]
Thus the naive gauge-invariant tensor action (1.1) **is exactly** the fractional 1-form action of La Nave and Phillips [1,2] on flat space. Their fractional differential obeys \(d_\sigma^2=0\) and \(d_\sigma\) is adjoint-compatible with the spectral fractional Laplacian on forms. The action is also invariant under the enlarged fractional gauge shifts \(A\to A+d_\sigma\Lambda\); in Fourier space at nonzero momentum both the ordinary and fractional longitudinal spaces are the same one-dimensional line parallel to \(p\). Equation (1.3) is therefore an exact reduction of (1.1) to a construction already present in the holographic/fractional-electromagnetism literature. **The action itself is not claimed as new.**

The new content below concerns its Euclidean positivity, its Lorentzian spectral weight, and the resulting sharp division of the parameter \(\sigma\).

## 2. Exact transverse kernel, torus model, partition function and correlators

In Fourier space on \(\mathbb R^D\),
\[
 \sum_{\mu,\nu}F_{\mu\nu}(p)^*F_{\mu\nu}(p)
 =2\bigl(p_E^2\,|A(p)|^2-|p\cdot A(p)|^2\bigr).
 \tag{2.1}
\]
After quotienting the longitudinal gauge direction (or imposing \(p\cdot A=0\)), the nonlocal quadratic kernel is
\[
 S_\sigma=\frac12\int\frac{d^D p}{(2\pi)^D}\;|p|^{2\sigma}\,|\widetilde A_T(p)|^2 .
 \tag{2.2}
\]
Equivalently, in the transverse gauge the Euclidean propagator is
\[
 \widetilde C^{\mu\nu}_\sigma(p)
 =\frac{\delta^{\mu\nu}-p^\mu p^\nu/p_E^2}{|p|^{2\sigma}},
 \tag{2.3}
\]
and the field-strength two-point function has scalar factor \(|p|^{2-2\sigma}\) times the standard transverse 2-form projector.

For a conserved external current \(J_\mu\) (\(\partial_\mu J^\mu=0\)), the gauge-invariant source effective action is exact:
\[
 W_\sigma[J]
 =\frac12\int\frac{d^D p}{(2\pi)^D}\,
 \frac{|\widetilde J_T(p)|^2}{|p|^{2\sigma}},
 \qquad
 \widetilde J_T^{\,\mu}
 =\Bigl(\delta^{\mu\nu}-\frac{p^\mu p^\nu}{p^2}\Bigr)\widetilde J_\nu .
 \tag{2.4}
\]
On a flat \(D\)-torus with periodic lengths \(L_0,\ldots,L_{D-1}\), the nonzero eigenvalues are
\[
 \lambda_n=4\pi^2\sum_{j=0}^{D-1}\left(\frac{n_j}{L_j}\right)^2,
 \qquad n\in\mathbb Z^D\setminus\{0\},
 \tag{2.5}
\]
and
\[
 S_\sigma=\frac12\sum_{n\ne0}\lambda_n^{\sigma}
 \sum_{a=1}^{D-2}|\widehat A_{T,a}(n)|^2 .
 \tag{2.6}
\]
Hence all Gaussian transverse correlators are changed from the local Maxwell ones by the single scalar multiplier \(\lambda^{1-\sigma}\).

A standard Abelian BRST gauge-fixing can be chosen for every \(\sigma>0\): with \(sA=dc\), \(sc=0\), and a Nakanishi--Lautrup field, the BRST-exact gauge-fixing \(s(\bar c\,(-\Delta)^{\sigma-1}d^*A)\) yields ghost and vector kernels proportional to \(\Delta^\sigma\). On the torus, after removing zero modes, the zeta-regularized free partition function is therefore
\[
 \log Z_\sigma
 =-\frac{D-2}{2}\sigma\,\log\det{}'\Delta
 \quad+\quad(\text{normalization independent of }\sigma),
 \qquad
 Z_\sigma\propto (Z_1)^\sigma .
 \tag{2.7}
\]
The factor \(D-2\) is the number of physical polarizations of a massless Abelian gauge field in \(D\) dimensions; for \(D=2\) the model has no propagating transverse mode. On a finite periodic lattice the same determinant identity is a finite-dimensional algebraic identity because \(\log(\lambda^\sigma)=\sigma\log\lambda\). The numerical script accompanying this note checks this exact linearity.

**Important qualification:** (2.7) is an exact statement about the Euclidean Gaussian path integral. It does not by itself establish Lorentzian unitarity or a positive transfer matrix; those are resolved in Sections 3--4.

## 3. Sharp Euclidean time-reflection-positivity threshold

Take Euclidean time \(t\), spatial momentum \(\mathbf k\) with \(k=|\mathbf k|>0\), and a conserved transverse external current with \(J_0=0\), \(\mathbf k\cdot \mathbf J(t,\mathbf k)=0\), and time profile \(f(t)\) supported in \(t\ge0\). Then \(\partial\cdot J=0\) and the source correlation is, for each transverse spatial direction,
\[
 \langle (J\cdot A)(\theta J\cdot A)\rangle
 = \mathrm{const}\cdot I_\sigma[f;k],
 \qquad
 I_\sigma[f;k]
 =\int_0^\infty\!\!\int_0^\infty
 f(t)f(t')\,G_\sigma(t+t',k)\,dt\,dt' ,
 \tag{3.1}
\]
where \(\theta\) is time reflection and \(G_\sigma\) is the scalar transverse Euclidean-time covariance. Replacing the fixed plane-wave momentum \(\mathbf k\) by a narrow smooth spatial wavepacket, with polarization perpendicular to every momentum in its support, gives a Schwartz test current; strict negativity persists on an open neighborhood whenever it holds at one \(k>0\).
\[
 G_\sigma(t,k)
 =\int_{-\infty}^{\infty}\frac{dp_0}{2\pi}
 \frac{e^{ip_0 t}}{(p_0^2+k^2)^\sigma}.
 \tag{3.2}
\]
The standard Bessel integral gives, for \(t>0\),
\[
 \boxed{
 G_\sigma(t,k)=
 \frac{2^{1/2-\sigma}}{\sqrt{\pi}\,\Gamma(\sigma)}
 k^{\,1/2-\sigma}\,t^{\,\sigma-1/2}
 K_{\sigma-1/2}(kt).
 }
 \tag{3.3}
\]

### Theorem 3.1 (sharp threshold in the physical transverse-current sector)
For every \(k>0\):

1. If \(0<\sigma<1\),
\[
 G_\sigma(t,k)
 =\frac{\sin\pi\sigma}{\pi}
 \int_k^\infty \frac{e^{-Et}}{(E^2-k^2)^\sigma}\,dE .
 \tag{3.4}
\]
The weight is nonnegative; hence \(G_\sigma(\cdot,k)\) is completely monotone (a positive Laplace transform), and \(I_\sigma[f;k]\ge0\) for all real test functions supported in \(t\ge0\).
2. If \(\sigma=1\),
\[
 G_1(t,k)=\frac{e^{-kt}}{2k},
 \tag{3.5}
\]
a positive point-mass Laplace measure, and reflection positivity holds in this physical sector.
3. If \(\sigma>1\), \(G_\sigma\) is **not** completely monotone. Consequently there exists a smooth test function supported in \(t\ge0\) for which \(I_\sigma[f;k]<0\). This is a reflection-positivity counterexample in the gauge-invariant conserved-current sector.

### Proof

For \(0<\sigma<1\), identity (3.4) follows from the Stieltjes representation
\[
 x^{-\sigma}=\frac{\sin\pi\sigma}{\pi}\int_0^\infty \frac{u^{-\sigma}}{x+u}\,du
\tag{3.6}
\]
and the elementary Fourier integral in \(p_0\). Positivity of the integrand in (3.4) gives, for any real or complex \(f\) supported on \(t\ge0\),
\[
 I_\sigma[f;k]
 =\frac{\sin\pi\sigma}{\pi}
 \int_k^\infty\!\!
 \frac{1}{(E^2-k^2)^\sigma}
 \left|\int_0^\infty f(t)e^{-Et}dt\right|^2 dE\ge0 .
 \tag{3.7}
\]
The endpoint \(E=k\) is integrable precisely because \(\sigma<1\), and the exponential makes the \(E\to\infty\) integral converge. At \(\sigma=1\), (3.5) gives
\[
 I_1[f;k]=\frac1{2k}\left|\int_0^\infty f(t)e^{-kt}dt\right|^2\ge0 .
\tag{3.8}
\]

Now let \(\sigma>1\), put \(\nu=\sigma-\tfrac12>0\), and set
\[
 f_\nu(z)=z^\nu K_\nu(z),\qquad z=kt>0,
 \tag{3.9}
\]
so that \(G_\sigma(t,k)=C_{\sigma,k}\,f_\nu(kt)\) with a positive prefactor. A completely monotone function must satisfy
\[
 (-1)^n\frac{d^n}{dt^n}G_\sigma(t,k)\ge0
 \quad(t>0,\;n=0,1,2,\ldots).
 \tag{3.10}
\]
Use the standard small-\(z\) expansion
\[
 z^\nu K_\nu(z)
 =A_0\left(1+\frac{z^2}{4(1-\nu)}+\cdots\right)
  +A_1 z^{2\nu}(1+\cdots),
 \qquad A_0>0,\quad A_1\ne0
 \tag{3.11}
\]
for noninteger \(\nu\).

* For \(\tfrac12<\nu<1\) (i.e. \(1<\sigma<\tfrac32\)), the leading nonconstant term is \(A_1z^{2\nu}\). If \(A_1>0\), then \(f_\nu'(z)>0\) for small \(z>0\), violating (3.10) at \(n=1\). If \(A_1<0\), then \(f_\nu''(z)<0\) for small \(z>0\) because \(2\nu(2\nu-1)>0\), violating (3.10) at \(n=2\).
* For \(\nu>1\) (i.e. \(\sigma>\tfrac32\)), the \(z^2\) term dominates \(z^{2\nu}\). Its coefficient is \(A_0/[4(1-\nu)]<0\), so
  \[
  f_\nu''(z)\longrightarrow \frac{A_0}{2(1-\nu)}<0
  \quad(z\to0^+),
  \tag{3.12}
  \]
  violating complete monotonicity at \(n=2\).
* At \(\nu=1\) (\(\sigma=\tfrac32\)), the logarithmic expansion
  \[
  zK_1(z)=1+\frac{z^2}{2}\Bigl(\log\frac z2+\gamma_E-\frac12\Bigr)+\cdots
  \tag{3.13}
  \]
  gives \(f_1''(z)\sim\log z\to-\infty\) as \(z\to0^+\), again violating (3.10).

Thus \(G_\sigma\) is not completely monotone for every \(\sigma>1\). By the one-sided Bernstein--Widder criterion, there is a test function supported in \(t\ge0\) with negative one-sided quadratic form \(I_\sigma[f;k]\). \(\square\)

### Explicit numerical counterexample at \(\sigma=2\)

For \(\sigma=2\) and \(k=1\),
\[
 G_2(t,1)=\frac{(1+t)e^{-t}}{4}.
 \tag{3.14}
\]
For \(f(t)=t(e^{-a t}-5e^{-c t})\) with \(a=0.05,c=1.0\), let \(F(s)=\int_0^\infty f(t)e^{-st}dt\). Then
\[
 F(s)=\frac{1}{(s+a)^2}-\frac{5}{(s+c)^2},
 \qquad
 I_2[f;1]=\frac14\bigl(F(1)^2-2F(1)F'(1)\bigr).
 \tag{3.15}
\]
Numerically \(F(1)=-0.342970522\), \(F'(1)=-0.477675197\), giving
\[
 I_2[f;1]=-0.0525070611<0 .
 \tag{3.16}
\]
The displayed \(f\) has a derivative jump at \(t=0\); convolving it with a compactly supported even mollifier and shifting slightly into \(t>0\) preserves the strict negativity while making it smooth and supported in \(t\ge0\). Direct quadrature of the double integral agrees with (3.16) to machine precision (see `verification_output.txt`).

This extends the rational-propagator theorem of Arici et al. [3], which covers integer higher-derivative poles such as \(p^{-4}\) but explicitly leaves non-rational/nonlocal propagators outside its hypotheses, to the full non-rational family \(p_E^{-2\sigma}\) with real \(\sigma>1\). It also gives the gauge-invariant transverse-current version of the scalar criterion.

For \(0<\sigma\le1\), the same calculation proves positivity for every conserved transverse current; in particular, no BRST-ghost cancellation can repair \(\sigma>1\), because the negative norm already occurs in the physical \(D-2\) transverse current sector.

**Finite-dimensional/torus qualification.** On a finite torus the operator itself is positive definite for every \(\sigma>0\) modulo zero modes; failure at \(\sigma>1\) is specifically **time-reflection positivity/transfer-matrix positivity**, not positivity of the Euclidean quadratic form. This is why the free Euclidean Gaussian integral (2.7) exists even when no positive Lorentzian Hilbert space can be reconstructed.

## 4. Lorentzian Källén--Lehmann sign and unitarity

For noninteger \(\sigma>0\), the Lorentzian boundary value of \((p_E^2)^{-\sigma}\) has a branch point at the light cone. Up to the overall real normalization fixed to make the \(\sigma=1\) massless pole positive, its discontinuity for \(u>0\) (where \(u\) denotes invariant mass squared) is
\[
 \rho_\sigma(u)=\frac{\sin\pi\sigma}{\pi}\,u^{-\sigma}.
 \tag{4.1}
\]
This can be read directly from the Stieltjes representation (3.6) when \(0<\sigma<1\); analytic continuation preserves the discontinuity across \(u>0\) in intervals \(1<\sigma<2\), where a subtraction at infinity affects only a real polynomial.

Consequently:

* **\(0<\sigma<1\):** \(\rho_\sigma(u)>0\) for all \(u>0\). The physical transverse current sector has a positive Källén--Lehmann spectral measure with a branch cut starting at \(u=0\). There is **no isolated massless pole**: the spectral weight is continuous and accumulates at the light cone. This is a nonlocal generalized-free-field sector, not a sharp photon. The reflection positivity of Section 3 is consistent with a positive Euclidean/OS reconstruction on this sector.
* **\(\sigma=1\):** the distribution tends to the positive massless pole \(\delta(u)\); this is ordinary local Maxwell.
* **\(1<\sigma<2\):** \(\sin\pi\sigma<0\), so \(\rho_\sigma(u)<0\) for every \(u>0\). No positive spectral representation, and hence no positive-norm Wightman quantization of the transverse theory, is possible. This independently confirms the reflection-positivity failure of Theorem 3.1.
* **\(\sigma\ge2\):** at integer \(\sigma\) the propagator has a higher-order pole at \(p^2=0\) (Ostrogradsky/dipole ghost structure); for noninteger \(\sigma>2\) the sign of \(\sin\pi\sigma\) may alternate in windows, but Theorem 3.1 proves that complete monotonicity and OS reflection positivity already fail for **all** \(\sigma>1\). Higher subtraction polynomials cannot change a derivative-sign failure of the Euclidean covariance.

Thus the free Lorentzian interpretation has the following sharp trichotomy:
\[
 \boxed{
 \begin{array}{ll}
 0<\sigma<1: & \text{positive continuum spectral weight; nonlocal generalized field,}\\
             & \text{no sharp photon pole, not standard renormalizable QED;}\\[2mm]
 \sigma=1:   & \text{ordinary local Maxwell, positive simple pole;}\\[1mm]
 \sigma>1:   & \text{no positive spectral/OS reconstruction (ghost/instability).}
 \end{array}}
 \tag{4.2}
\]

At \(\sigma=1\), the isolated pole and positive residue are what make the standard photon interpretation possible. No theorem here claims that an interacting \(\sigma\ne1\) theory is impossible as an effective low-energy nonlocal model; it rules out treating the free transverse propagator as a standard positive-norm local/massless photon for \(\sigma>1\), and shows that \(0<\sigma<1\) is a genuinely different generalized-field phase.

## 5. Gauge coupling dimensions, scale obstruction, and BRST status

From (1.1), with no dimensionful coefficient, scaling gives
\[
 [A]=\frac D2-\sigma,\qquad [F]=\frac D2+1-\sigma .
 \tag{5.1}
\]
At \(\sigma=1\), these are the canonical Maxwell dimensions \(D/2-1\) and \(D/2\). For a local minimal coupling \(D_\mu=\partial_\mu-i eA_\mu\) with covariant derivative of dimension \(1\),
\[
 [e]=1-[A]=1+\sigma-\frac D2 .
 \tag{5.2}
\]
In the physically familiar \(D=4\) case,
\[
 [e]=\sigma-1 .
 \tag{5.3}
\]
Thus:

* \(\sigma=1\): \([e]=0\), the only case with a dimensionless local gauge coupling.
* \(0<\sigma<1\): \([e]<0\); the local coupling is nonrenormalizable by power counting (an EFT/UV-completion issue), even though the free transverse two-point sector can be reflection positive.
* \(\sigma>1\): \([e]>0\) (power-counting superrenormalizable in principle), but the free theory already fails reflection positivity/unitarity, so renormalizability cannot cure the positivity obstruction.

Equivalently, if one insists on keeping the canonical dimension \([A]=(D-2)/2\) and a dimensionless coupling, one must insert an explicit scale \(\mu\):
\[
 S_\sigma^{(\mu)}[A_{\rm can}]
 =\frac14\int d^D x\;
 F_{\rm can}\,(-\Delta/\mu^2)^{\sigma-1}F_{\rm can}.
 \tag{5.4}
\]
The scale \(\mu\) is unavoidable for \(\sigma\ne1\); only at \(\sigma=1\) does the scale disappear. This is a purely dimensional/classical obstruction, not a claim about anomalies.

The standard Abelian BRST differential \(sA=dc\), \(sc=0\) is nilpotent independently of \(\sigma\), and the action \(S_\sigma\) is BRST invariant for every \(\sigma\). Hence there is **no separate algebraic BRST anomaly or ghost-number obstruction** in the free model. With the BRST-exact gauge-fixing indicated in Section 2 both the vector kernel and the ghost kernel are powers of the same scalar Laplacian, giving (2.7). The obstruction for \(\sigma>1\) is positivity of the physical transverse spectral weight (Sections 3--4), not failure of nilpotent gauge-fixing.

This also clarifies the status of gauge-invariant operators. The field strength \(F_{\mu\nu}\) has scaling dimension \(D/2+1-\sigma\). On a curved manifold one must replace the flat spectral Laplacian by a chosen conformal fractional operator (GJMS/Paneitz-type) to even pose Weyl covariance; that is a different model already studied in the conformal-fractional-geometry literature. We make no claim here about a local stress tensor or Weyl anomaly for (1.1) on curved space; the flat-space action alone does not determine that choice.

## 6. Causal support versus sharp propagation

For \(0<\sigma\le1\), the positive Källén--Lehmann measure in (4.1) is supported on \(u\ge0\). A free generalized field reconstructed from a superposition of positive-mass (including the massless threshold) Pauli--Jordan commutators has a commutator supported in the causal cone and vanishing at spacelike separation. Thus the spectral construction does **not** produce tachyonic outside-light-cone propagation.

What fails for \(0<\sigma<1\) is the sharper Huygens/finite-support property: the retarded kernel is a continuous superposition of massive retarded Green functions, and the continuous spectral density fills the interior of the forward light cone. At \(\sigma=1\), ordinary four-dimensional Maxwell theory has the sharp light-cone support. For \(\sigma>1\), the would-be spectral weight is negative (for \(1<\sigma<2\)) or OS reconstruction fails (for all \(\sigma>1\)); statements about a classical retarded kernel alone cannot restore a unitary positive-norm quantum theory.

This qualifies the causality discussion in [2]: one must separate (i) absence of spacelike commutator/outside-light-cone support in the positive \(\sigma\in(0,1]\) phase, (ii) loss of sharp massless/Huygens propagation for \(\sigma<1\), and (iii) failure of positivity/unitarity for \(\sigma>1\). Plane-wave eigenvalue statements by themselves do not establish all three.

## 7. What is new, what is already known, and limitations

### Already in the literature / repository

* The action (1.1), its equivalence to the fractional differential \(d_\sigma=d(-\Delta)^{(\sigma-1)/2}\), the fractional Maxwell equations \(\Delta^\sigma A=0\), and the anomalous scaling of \(A\) appear in La Nave--Phillips [1,2]. In particular, (1.3) is an exact equivalence/reduction, not a new action.
* Fractional vector calculus and separate fractional time/space Maxwell equations go back to Tarasov [4] and are reviewed in fractional-electrodynamics literature; those are not the same covariant quadratic action.
* Lévy-path fractional QFT and fractional vector-field propagators were considered by Cheng, Wang and Wan [5], with different constitutive fractional derivatives and nonlocal gauge transformations.
* Reflection positivity violation for rational higher-derivative propagators, including \(p^{-4}\), is proved in Arici et al. [3].
* The repository's `fractional_quantum_mechanics_findings.tex` explicitly listed fractional Dirac and Maxwell systems as not covered (open point 3); the present note does not duplicate its scalar Klein--Gordon, time-fractional Schrödinger, or discrete graph results.

### New in this note (to the best of the cited search)

1. **Sharp reflection-positivity classification** for the spectral fractional Maxwell transverse covariance: positive for \(0<\sigma\le1\), failing for every real \(\sigma>1\), with explicit Bessel/Stieltjes proof and a physical conserved-current counterexample. This extends the rational-propagator result [3] to the non-rational family \(p_E^{-2\sigma}\) and to the gauge-invariant current sector.
2. **Explicit gauge-invariant counterexample** at \(\sigma=2\) with numerical value \(I_2=-0.0525070611\), plus general derivative obstruction for all \(\sigma>1\).
3. **Källén--Lehmann trichotomy**: positive continuous branch for \(0<\sigma<1\), positive massless pole only at \(\sigma=1\), negative weight for \(1<\sigma<2\) and failure for all \(\sigma>1\); together with the distinction between microcausality and loss of Huygens propagation for \(0<\sigma<1\).
4. **Gauge/BRST and coupling status**: nilpotent Abelian BRST exists for every \(\sigma\), the Euclidean BRST partition function obeys the exact proportionality \(Z_\sigma\propto Z_1^\sigma\), and the local gauge coupling has dimension \([e]=\sigma-1\) in \(D=4\). Thus no separate ghost/BRST no-go is hidden; the positivity obstruction and the dimensionful-coupling/scale obstruction are the exact findings.

### Limitations

* The statements are for the free quadratic Gaussian theory on flat space. Interacting renormalization, bound states, confinement and nonperturbative issues are not solved here.
* Curved-space Weyl covariance/local stress-tensor anomalies require choosing a conformal fractional operator; they are outside the flat action (1.1) and are not claimed.
* The \(0<\sigma<1\) phase has positive transverse-current OS matrix elements and positive Källén weight, but we have not constructed a complete nonperturbatively interacting QFT; it should be read as an exactly solvable nonlocal generalized-free sector plus no-go constraints on interpreting it as local QED.
* Literature search was necessarily limited to the sources cited and accessible indexes; priority classifications are statements about the closest sources actually checked, not a proof of worldwide novelty.

## References

1. G. La Nave and P. W. Phillips, *Anomalous dimensions for boundary conserved currents in holography via the Caffarelli--Silvestre mechanism for \(p\)-forms*, Commun. Math. Phys. **366** (2019) 119--137, doi:10.1007/s00220-019-03292-z, arXiv:1708.00863.
2. G. La Nave, K. Limtragool and P. W. Phillips, *Fractional electromagnetism in quantum matter and high-energy physics*, Rev. Mod. Phys. **91** (2019) 021003, doi:10.1103/RevModPhys.91.021003, arXiv:1904.01023.
3. F. Arici, D. Becker, C. Ripken, F. Saueressig and W. D. van Suijlekom, *Reflection positivity in higher derivative scalar theories*, J. Math. Phys. **59** (2018) 082302, doi:10.1063/1.5027231, arXiv:1712.04308.
4. V. E. Tarasov, *Fractional vector calculus and fractional Maxwell's equations*, Ann. Phys. **323** (2008) 2756--2778, doi:10.1016/j.aop.2008.04.005, arXiv:0907.2363.
5. Z.-W. Cheng, Y.-K. Wang and X. Wan, *Fractional quantum fields with Lévy paths*, arXiv:2212.03609 (2022/2024).
6. L. Caffarelli and L. Silvestre, *An extension problem related to the fractional Laplacian*, Commun. Partial Differ. Equ. **32** (2007) 1245--1260, doi:10.1080/03605300600987306.
7. K. Osterwalder and R. Schrader, *Axioms for Euclidean Green's functions*, Helv. Phys. Acta **46** (1973) 277--289; II, Commun. Math. Phys. **42** (1975) 281--305.
8. P. Duch, M. Gubinelli and P. Rinaldi, *Parabolic stochastic quantisation of the fractional \(\Phi^4_3\) model in the full subcritical regime*, J. Eur. Math. Soc. (2026), doi:10.4171/JEMS/1816, arXiv:2303.18112 (an example where a different, spatially fractional Euclidean model is reflection positive; not the isotropic temporal fractional power used here).
9. P. Jorgensen, K.-H. Neeb and G. Olafsson, *Reflection negative kernels and fractional Brownian motion*, arXiv:1805.02593 (related reflection-positivity criterion for fractional kernels).
10. G. Calcagni, *Multi-fractional theories*, arXiv:0910.6003 and later reviews, for the distinct literature on multi-fractional QFT (not used as a theorem here).

## Verification

All symbolic/numerical checks quoted above were reproduced by `verify.py`; deterministic output is saved in `verification_output.txt`. The checks cover: (i) Fourier/Bessel identity at seven \(\sigma\) values to about \(10^{-17}\); (ii) the positive Stieltjes integral for \(0<\sigma<1\); (iii) signs of the Källén discontinuity; (iv) complete-monotonicity derivative signs; (v) the explicit \(\sigma=2\) reflection-positivity counterexample; and (vi) exact linearity of the finite-lattice determinant in \(\sigma\).
