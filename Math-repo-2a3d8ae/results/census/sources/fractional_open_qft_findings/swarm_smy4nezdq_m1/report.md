# Continuous symmetry breaking and Goldstone modes in fractional $O(N)$ models: nonlocal counterexamples, a thermodynamic Goldstone theorem, and the sharp $2s=d$ threshold

**Swarm `smy4nezdq`, member `m1`, direction `d8`.**
**Deliverable:** self-contained report (`report.md`), primary-source notes (`sources.md`), deterministic verification script (`verify.py`) and saved output (`verification_output.txt`).

---

## 0. Summary

This report studies continuous internal $O(N)$ symmetry ($N\ge 2$) in fractional Euclidean models with kinetic operator $(-\Delta)^s$ or its lattice spectral discretization, and separates three questions that are often conflated:

1. whether a broken continuous $O(N)$ symmetry is compatible with reflection positivity, translation invariance, clustering and quartic exponential tails;
2. whether spontaneous symmetry breaking (SSB) in a genuine $O(N)$-symmetric Gibbs family forces a divergent transverse susceptibility (the thermodynamic Goldstone theorem);
3. whether it forces a massless *particle* or a local Goldstone boson in the fractional (nonlocal) setting.

The main results are the following.

* **Exact counterexamples to a purely OS/axiomatic Goldstone inference (Section 2).**
  - A shifted massive free Gaussian in $\mathbb R^3$ has full spatial $O(3)$ invariance, translation invariance, reflection positivity (RP), clustering, a nonzero internal $O(N)$ order parameter, massive connected propagator and finite susceptibility, and **no Goldstone mode**. It fails the DGR quartic exponential moment (it is Gaussian) and violates the source-free $O(N)$-symmetric Schwinger–Dyson equation by an explicit constant source.
  - A bounded, non-Gaussian, clustering measure $\mu_{\mathrm{pure}}^{(m_0)}$ on $\mathcal S'(\mathbb R^3;\mathbb R^N)$ built from the reflection-positive product-exponential Gaussian covariance of prior member `smy4920nh/m7` and the local map $\phi_a(x)=m_0\delta_{a1}+\sin G_a(x)$ satisfies: translation invariance, $B_3$ symmetry, RP in all coordinate hyperplanes, non-Gaussianity, the DGR quartic exponential moment for every $a>0,b>3/2,\theta>0$ with an explicit bound, mixing/clustering, a broken $O(N)$ order parameter $\langle\phi\rangle=m_0 e_1$, exponentially decaying connected two-point function
    $$\operatorname{Cov}(\phi_a(x),\phi_b(y))
      =\delta_{ab}\,e^{-\sigma^2}\sinh\!\big(C(x-y)\big),\qquad \sigma^2=C(0)=\frac{3}{32},$$
    with finite susceptibility $0<\chi_{\mathrm{conn}}\le e^{-\sigma^2}\cosh(\sigma^2)\frac{3}{16}\approx0.17148$ (numerically $0.170729\ldots$), and a spectral gap in the transverse two-point channel. Thus RP + translation + $B_3$ + quartic tails + clustering + SSB do not imply a gapless mode. The corresponding Haar $O(N)$-average is $O(N)$-invariant, RP and quartic-tailed, but fails clustering.
  - These measures are not constructed as phases of a fixed source-free $O(N)$-symmetric Gibbs family: the Gaussian one explicitly violates the symmetric Schwinger–Dyson equation, and the bounded one carries an explicit constant shift; the standard Goldstone theorem (Goldstone 1961; Kastler–Robinson–Swieca 1966; Symanzik 1967) uses a local conserved current/Ward identity plus clustering, which is absent.

* **Thermodynamic Goldstone theorem for $O(N)$-symmetric Gibbs families (Section 3).**
  For any finite-volume $O(N)$-invariant Hamiltonian family $H_\Lambda^{(0)}\mapsto H_\Lambda^{(0)}-\sum_x h\cdot\phi_x$ with pressure $p_\Lambda(h)$, magnetization $m_\Lambda(h)=\nabla p_\Lambda(h)$ and susceptibility $\chi_\Lambda(h)=\nabla^2 p_\Lambda(h)$, $O(N)$ symmetry gives exactly
  $$p_\Lambda(h)=\tilde p_\Lambda(|h|),\qquad
    \chi_{\Lambda}(r e_1)\big|_{e_1^\perp}
      =\frac{\tilde p_\Lambda'(r)}{r}
      =\frac{1}{|\Lambda|}\sum_{x,y}\operatorname{Cov}_{\Lambda,r e_1}(\phi_x^a,\phi_y^a),
    \qquad a\ge2.$$
  Consequently, if the spontaneous magnetization $v=\lim_{r\downarrow0}\liminf_{\Lambda\uparrow\infty}m_{\Lambda,1}(r e_1)$ is positive, then the transverse susceptibility of the $h$-states obeys
  $$\liminf_{\Lambda\uparrow\infty}\chi_{\Lambda,\perp}(r e_1)\ge \frac{v}{r}
    \quad(0<r<r_0),\qquad
    \lim_{r\downarrow0}\liminf_{\Lambda\uparrow\infty}\chi_{\Lambda,\perp}(r e_1)=+\infty.$$
  In particular, the transverse connected correlations cannot satisfy a uniform exponential bound $|\operatorname{Cov}|\le A e^{-\gamma|x-y|}$ along $r\downarrow0$ with $A,\gamma$ independent of $r,\Lambda$. Combined with the Euclidean Källén–Lehmann representation (prior `smy4920nh/m1`) and zero-momentum continuity of the h-state two-point function, divergence of susceptibility becomes divergence of the weighted spectral moment $\int \rho_{\perp,h}(d\lambda)/\lambda$; it does not by itself force an atom at $\lambda=0$ (a massless particle pole). The theorem is purely algebraic in the pressure and uses **no locality and no current**.

* **Exact finite-dimensional/lattice witnesses and the order-of-limits obstruction (Section 5).**
  An exactly solvable random-orientation + i.i.d. Gaussian $O(2)/O(3)$ model on $V$ sites is reflection positive and $O(N)$-symmetric. For $N=2$,
  $$p_V(h)=p_V(0)+\frac1V\log I_0(Vv|h|)+\frac{\sigma^2}{2}|h|^2,\qquad
    \chi_{\perp,V}(r e_1)=\frac{v}{r}\frac{I_1(Vvr)}{I_0(Vvr)}+\sigma^2.$$
  It realizes the pressure identity exactly, has long-range order in the symmetric state ($\langle|\bar\phi|^2\rangle=v^2+N\sigma^2/V$), has $\lim_{V\to\infty}\chi_{\perp,V}(r e_1)=v/r+\sigma^2\to\infty$ as $r\downarrow0$, while a fixed-orientation component (orientation conditioned to $e_1$) has connected transverse covariance $\sigma^2\delta_{xy}$ and **finite** susceptibility $\sigma^2$. Thus the thermodynamic divergence does not automatically pass to a fixed pure phase: it can be carried entirely by a global orientation (zero-momentum) mode. Passing to a pure phase requires uniform integrability of the transverse correlations, which is equivalent to a uniform mass-gap/decay estimate and is not supplied by the DGR bounds.

* **Sharp fractional threshold $2s=d$ (Subsection 3.5).**
  For the fractional $O(N)$ spin model on $\mathbb Z^d$ with spectral interaction symbol $\lambda_s(k)=[\sum_{j=1}^d(2-2\cos k_j)]^s\asymp|k|^{2s}$ near $k=0$:
  - prior `smy4920nh/m4` gives SSB (non-uniqueness and long-range order) for $2s<d$ and large inverse temperature $\beta>N G_s(0)$;
  - the Mermin–Wagner–Bruno long-range criterion (Mermin–Wagner 1966; Mermin 1967; Bruno 2001) applies because $\int_{BZ} d^dk/\lambda_s(k)=\infty$ iff $2s\ge d$, and rules out continuous $O(N)$ SSB at $T>0$ when $2s\ge d$ in $d=1,2$.
  Thus $2s=d$ is the sharp threshold for continuous symmetry breaking in fractional long-range $O(N)$ spin models. The analogous existence statement for *unbounded* fractional $O(N)\,\Phi^4$ remains open because the constant mode is uncontrolled (prior `smy4920nh/m4`).

* **No local Noether current for fractional kinetic terms (Section 4.1).**
  For the fractional kinetic action $S_K=\frac12\sum_a\langle\phi^a,K\phi^a\rangle$ with $K=(-\Delta)^s$, the first variation under a spacetime-dependent internal rotation $\delta\phi^a=\varepsilon(x)T^{ab}\phi^b$ is
  $$\delta S_K=\int \varepsilon(x)\,T^{ab}\phi^b(x)(K\phi)^a(x)\,dx.$$
  The coefficient $T^{ab}\phi^b(x)(K\phi)^a(x)$ is a nonlocal function of $\phi$ for $0<s<1$; a finite-dimensional support argument shows it cannot be written as a local divergence $\partial_\mu\varepsilon\,J^\mu$ with a current depending on finitely many derivatives at $x$. This is the exact obstruction to the standard local-current Goldstone proof in fractional models; it does not obstruct the thermodynamic theorem above.

All quantitative claims are checked in `verify.py` (78/78 checks, output in `verification_output.txt`). The report separates exact self-contained theorems, exact finite-dimensional/lattice witnesses, cited theorems, and open/conditional statements. Primary sources are recorded in `sources.md`.

---

## 1. Setting and conventions

### 1.1 Fractional operators and lattice symbols

On $\mathbb R^d$ we write $K_s=(-\Delta)^s$, $0<s\le1$, with Fourier symbol $|p|^{2s}$:
$$K_s f(x)=\mathcal F^{-1}\big[|p|^{2s}\widehat f(p)\big](x).$$
On $\mathbb Z^d$ the **spectral** fractional Laplacian $L_s=(-\Delta_{\mathbb Z^d})^s$ is defined by functional calculus from the nearest-neighbour Laplacian:
$$\lambda_s(k)=\Big(\sum_{j=1}^d(2-2\cos k_j)\Big)^s,\qquad
  L_s f(x)=\int_{(-\pi,\pi]^d}\lambda_s(k)\widehat f(k)e^{ik\cdot x}\frac{d^dk}{(2\pi)^d}.$$
For $0<s\le1$ and even tori, prior `smy4920nh/m4` (Lemma 1.2) and `smy4920nh/m8` (Lemma 1) give a positive symmetric jump kernel $H_s^{(L)}(z)\ge0$,
$$\langle f,L_s f\rangle=\frac12\sum_{x,y}H_s^{(L)}(x-y)\big(f(x)-f(y)\big)^2,
  \qquad H_s^{(L)}(z)\asymp |z|^{-d-2s}\quad(|z|\gg1).$$
Moreover $\lambda_s(k)=\sum_{z}H_s(z)(1-\cos(k\cdot z))$ on the infinite lattice, and near $k=0$
$$\lambda_s(k)=|k|^{2s}\big(1+O(|k|^2)\big),\qquad
  \lambda_s(k)>0\ \text{for }k\in(-\pi,\pi]^d\setminus\{0\}. \tag{1.1}$$
The DGR lattice family uses exactly this spectral discretization: $q_\varepsilon(k)^2=\varepsilon^{-2}\sum_j(2-2\cos(\varepsilon k_j))$ and $(-\Delta_\varepsilon)^s$ is defined by functional calculus from $-\Delta_\varepsilon$ (DGR, eq. (1.11); prior `smy4920nh/m8` sources).

### 1.2 Measures, symmetry and reflection positivity

For $N\ge2$ let $\phi=(\phi_1,\dots,\phi_N)$ be an $O(N)$-vector field on $\mathbb R^d$ or a lattice. We write $\phi(f)=\sum_a\int \phi_a(x)f_a(x)\,dx$. A Borel probability measure $\mu$ on $\mathcal S'(\mathbb R^d;\mathbb R^N)$ is:

* **translation invariant** if $\tau_a\mu=\mu$ for all $a\in\mathbb R^d$;
* **$G$-invariant** for a subgroup $G\subset O(N)$ if $(R\cdot\phi)(x)=R\phi(x)$ satisfies $R_*\mu=\mu$ for all $R\in G$; we write $O(N)$-invariant when $G=O(N)$;
* **reflection positive (RP)** in the hyperplane $x_1=0$ if $\theta_1\mu=\mu$ for $(\theta_1 x)_1=-x_1$, $(\theta_1 x)_j=x_j$ ($j\ge2$), and for all finite exponential cylinders $F(\phi)=\sum_k c_k e^{i\phi(g_k)}$ with $g_k\in C_c^\infty(\{x_1>0\})$,
  $$\int \overline{(\Theta_1 F)(\phi)}\,F(\phi)\,d\mu(\phi)\ge0,\qquad
    (\Theta_1 F)(\phi):=F(\theta_1\phi); \tag{1.2}$$
  reflection positivity in other hyperplanes is defined after permuting coordinates. If the measure is supported on continuous fields, (1.2) extends to all bounded half-space cylinder functions by density (prior `smy4920nh/m7`, Lemma 4.1).
* **satisfying the DGR quartic exponential moment (EM)** if there are $a,b\ge0$, $\theta>0$ such that
  $$\int e^{\theta\|A_{a,b}\phi\|_{L^2(\mathbb R^3)}^4}\,d\mu(\phi)<\infty,\qquad
    A_{a,b}=M_{(1+|\cdot|)^{-b}}(1-\Delta)^{-a}. \tag{1.3}$$
  In this report we use the stronger explicit sufficient condition $\|\phi\|_\infty\le M<\infty$, which gives (1.3) for every $a>0,b>3/2,\theta>0$ (see Theorem 2.5(2)).
* **mixing/clustering** if cylinder functions factorize under large translations; for Gaussian fields with covariance $C\in L^1$ and $C(x)\to0$ this holds, and it is preserved by local pushes (prior `smy4920nh/m7`, Lemma 7.1). Mixing implies the OS clustering property (CL) for all bounded local observables, and all polynomial Schwinger functions cluster.

For a finite-volume lattice model with $|\Lambda|$ sites and $O(N)$-invariant Hamiltonian $H_\Lambda^{(0)}$ we write
$$Z_\Lambda(h)=\int e^{-H_\Lambda^{(0)}(\phi)+\sum_{x\in\Lambda} h\cdot\phi_x}\,d\mu_0(\phi)
  \quad\text{(where $\mu_0$ is $O(N)$-invariant)},$$
$$p_\Lambda(h)=\frac{1}{|\Lambda|}\log Z_\Lambda(h),\qquad
  m_\Lambda(h)=\nabla p_\Lambda(h),\qquad
  \chi_\Lambda(h)=\nabla^2 p_\Lambda(h). \tag{1.4}$$
The **h-state** $\mu_{\Lambda,h}$ is the corresponding Gibbs measure. The spontaneous magnetization is defined with the order of limits
$$v:=\lim_{r\downarrow0}\lim_{\Lambda\uparrow\infty}
  \big(m_{\Lambda}(r e_1)\cdot e_1\big), \tag{1.5}$$
where the thermodynamic limit at fixed $h\ne0$ is taken first. A **pure phase** with broken $O(N)$ symmetry is an $h\downarrow0$ limit of h-states (after conditioning on a direction in models with a global orientation variable); the order of limits matters and is discussed in Subsection 3.4.

### 1.3 What is taken from prior swarms

We use without re-proving:

* Duch–Gubinelli–Rinaldi (DGR) fractional $\Phi^4_3$ lattice measure and its accumulation-point properties (tightness, non-Gaussianity, translation invariance, reflection positivity, quartic exponential tails, $B_3$ symmetry); see prior `fractional_interacting_qft_findings/README.md` and `smy4920nh/m7` §6.
* The sharp reflection-positivity threshold $0<s\le1$ for $((-\Delta)^s+\mu^{2s})^{-1}$ and the Källén–Lehmann (KL) representation with positive density for $0<s<1$ (`smy45encj/m1`, `smy4920nh/m1`).
* The exact KL representation theorem for any Euclidean-invariant reflection-positive OS measure, and the comparison of Model A $\widehat C_A(p)=(|p|^{2s}+a)^{-1}$ and Model B $\widehat C_B(p)=(p^2+a)^{-s}$ (`smy4920nh/m1`, Theorem 1.1 and Section 2).
* The OS reduction for DGR accumulation points, the pushforward lemma for RP/mixing, and the explicit product-exponential covariance $C$ with continuous Gaussian paths (`smy4920nh/m7` §§4,6,7).
* Fractional FKG/GKS, fractional infrared bound (Gaussian domination), the $O(N)$ spin-wave bound, the sharp Green-function threshold $2s<d$, and massive Dobrushin uniqueness (`smy4920nh/m4` §§1–6).
* The no-go results: the spectral fractional Laplacian is not a local differential operator for noninteger $s$ (`smy45encj/m6`), and there is no local symmetric conserved stress tensor for $0<s<1$ (`smy45encj/m4`); these are used only as context for Section 4.

We do **not** claim a full OS reconstruction, rotation invariance of DGR accumulation points, clustering of DGR accumulation points, a phase transition for DGR fractional $\Phi^4_3$, or a phase transition for fractional $\Phi^4$ beyond the compact-spin statements quoted.

---

## 2. Counterexamples: reflection positivity, clustering and quartic tails do not force a Goldstone mode

The purpose of this section is to isolate exactly which hypotheses are missing from a purely axiomatic Goldstone inference. The standard Goldstone theorem in Euclidean QFT (Goldstone 1961; Kastler–Robinson–Swieca 1966; Symanzik 1967) uses a local conserved current/ Ward identity and clustering. The examples below satisfy RP, translation invariance, clustering and (in the non-Gaussian case) the DGR quartic exponential moment, and have a broken continuous internal $O(N)$ symmetry with no gapless transverse mode; the Gaussian example explicitly fails the linear source-free symmetric Schwinger–Dyson equation, and the bounded example is a shifted local pushforward carrying a fixed symmetry-breaking mean; neither is constructed as a source-free symmetric DLR phase.

### 2.1 A shifted massive free Gaussian: full spatial $O(3)$, clustering, broken $O(N)$, no Goldstone

**Example 2.1.**
Let $N\ge2$, $m>0$, and let $\psi=(\psi_1,\dots,\psi_N)$ be $N$ independent copies of the centered massive free Euclidean field on $\mathbb R^3$ with covariance
$$G_m(x-y)=\int_{\mathbb R^3}\frac{e^{ip\cdot(x-y)}}{|p|^2+m^2}\frac{d^3p}{(2\pi)^3}
  =\frac{e^{-m|x-y|}}{4\pi|x-y|},\qquad x\ne y, \tag{2.1}$$
(or the fractional Model B covariance $\widehat C_B(p)=(p^2+a)^{-s}$ with positive KL density $ \frac{\sin\pi s}{\pi}(\lambda-a)^{-s}\mathbf 1_{\lambda>a}$, which is also Euclidean invariant, RP and has exponential decay for $0<s<1$; see `smy4920nh/m1` §2.2). Let $m_0>0$ and define
$$\phi(x):=m_0 e_1+\psi(x),\qquad e_1=(1,0,\dots,0). \tag{2.2}$$
Let $\mu_{\mathrm{shift}}$ be the law of $\phi$ on $\mathcal S'(\mathbb R^3;\mathbb R^N)$.

**Proposition 2.1.** $\mu_{\mathrm{shift}}$ has the following properties:
1. translation and full spatial $O(3)$ invariance, and RP in every hyperplane;
2. mixing/clustering: all connected Schwinger functions decay (the connected two-point function is $G_m(x-y)\delta_{ab}$, exponentially decaying and in $L^1$);
3. nonzero internal order parameter: $\langle\phi_a(x)\rangle=m_0\delta_{a1}$; the measure is not $O(N)$-invariant;
4. the connected two-point function has mass gap $m$ (KL atom at $\lambda=m^2$) and finite susceptibility $\int G_m=1/m^2$;
5. **no Goldstone mode**: the transverse connected two-point function $\operatorname{Cov}(\phi_a(x),\phi_b(y))$ for $a,b\ge2$ is $G_m(x-y)\delta_{ab}$, exponentially decaying with finite susceptibility; there is no massless transverse pole or divergent zero-momentum susceptibility;
6. it fails the DGR quartic exponential moment (1.3) for every $\theta>0$ because it is a non-degenerate Gaussian (prior `smy4920nh/m7`, Theorem 3.1: any Gaussian satisfying (1.3) is $\delta_0$);
7. it is **not** a phase of the source-free $O(N)$-symmetric massive free action: the symmetric Gaussian Schwinger–Dyson equation $C^{-1}\langle\phi\rangle=0$ (for covariance $C=G_m$) fails by the explicit constant source
   $$C^{-1}(m_0 e_1)=m^2 m_0 e_1\ne0. \tag{2.3}$$

*Proof.* Items 1,2,4,5 are standard properties of the massive free field; spatial $O(3)$ and RP follow from the positive KL atom $\delta_{m^2}$ and the standard OS construction (equivalently from prior `smy45encj/m1` at $s=1$). A constant shift commutes with translations, rotations and reflections, so it preserves invariance and RP: for any half-space cylinder $F$, $F(\phi)=F(\psi+m_0e_1)$ is still a half-space function of $\psi$, hence $\int F(\phi)\overline{\Theta F(\phi)}\,d\mu_{\mathrm{shift}}=\int F(\psi+m_0e_1)\overline{F(\theta\psi+m_0e_1)}\,d\mu_{\psi}\ge0$. Mixing follows from $G_m\in L^1$ and $G_m(x)\to0$, with all higher cumulants vanishing for a Gaussian; the constant shift does not affect connected cumulants. Item 3 is immediate. Item 6 is prior `smy4920nh/m7` Theorem 3.1. Item 7: in finite volume with covariance $C=(-\Delta+m^2)^{-1}$ and constant vector $\mu=m_0e_1$, $C^{-1}\mu=m^2\mu\ne0$; the Gaussian integration-by-parts identity for a source-free quadratic action would require $C^{-1}\langle\phi\rangle=0$. $\square$

**Remark 2.2.** The shifted Gaussian is a legitimate Euclidean-invariant, RP, clustering OS measure with a broken internal $O(N)$ symmetry and no Goldstone mode. The reason there is no contradiction with Goldstone's theorem is (2.3): the measure carries an explicit $O(N)$-breaking source, so it is not a state of the source-free $O(N)$-symmetric dynamics; the Noether current of the free action is not conserved in the shifted state (its divergence is proportional to the constant source times the field). It shows that RP + Euclidean invariance + clustering + a broken order parameter do not by themselves imply a gapless mode, and that the missing hypothesis is the symmetric DLR/Ward structure. It also shows that a broken phase is **not** incompatible with reflection positivity or OS reconstruction.

### 2.2 A bounded non-Gaussian witness satisfying the full DGR moment bound

The shifted Gaussian fails (1.3). The following bounded non-Gaussian construction satisfies (1.3) for all $\theta>0$, is RP in all coordinate hyperplanes, translation and $B_3$ invariant, mixing/clustering, non-Gaussian, has a broken $O(N)$ order parameter, and still has no gapless transverse mode. It uses the explicit product-exponential Gaussian covariance of prior `smy4920nh/m7` Example A.

**Definition 2.3 (m7 covariance).** On $\mathbb R^3$ set
$$C(x):=\frac{1}{32}\Big(
  e^{-|x_1|-2|x_2|-2|x_3|}
 +e^{-2|x_1|-|x_2|-2|x_3|}
 +e^{-2|x_1|-2|x_2|-|x_3|}
 \Big). \tag{2.4}$$
Its Fourier transform is (prior `smy4920nh/m7`, eq. (7.2))
$$\widehat C(\xi)=\frac{1}{(\xi_1^2+1)(\xi_2^2+4)(\xi_3^2+4)}
 +\frac{1}{(\xi_1^2+4)(\xi_2^2+1)(\xi_3^2+4)}
 +\frac{1}{(\xi_1^2+4)(\xi_2^2+4)(\xi_3^2+1)}>0. \tag{2.5}$$
Consequently:
$$C(0)=\frac{3}{32}=:\sigma^2,\qquad
  \int_{\mathbb R^3}C(x)\,dx=\widehat C(0)=\frac{3}{16}, \tag{2.6}$$
$$0<C(x)\le \sigma^2 e^{-|x|}\quad(x\in\mathbb R^3). \tag{2.7}$$
The centered Gaussian measure $\gamma_C$ on $\mathcal S'(\mathbb R^3)$ with covariance $C$ has continuous sample paths (Kolmogorov–Chentsov), is translation invariant, $B_3$-invariant, RP in all coordinate hyperplanes, and mixing (prior `smy4920nh/m7`, Claim 7.2 and proof). Let $G=(G_1,\dots,G_N)$ be $N$ independent copies of $\gamma_C$.

**Definition 2.4 (bounded symmetry-breaking witness).** Fix $N\ge2$ and $m_0>0$, and set
$$\phi_a(x):=m_0\delta_{a1}+\sin\big(G_a(x)\big),\qquad a=1,\dots,N,\quad x\in\mathbb R^3. \tag{2.8}$$
Since the $G_a$ are continuous, $\phi$ is a continuous $\mathbb R^N$-valued function on $\mathbb R^3$, hence defines an element of $\mathcal S'(\mathbb R^3;\mathbb R^N)$; let
$$\mu_{\mathrm{pure}}^{(m_0)}:=(\Psi_{m_0})_*\gamma_C^{\otimes N},\qquad
  (\Psi_{m_0}(u))_a=m_0\delta_{a1}+\sin(u_a). \tag{2.9}$$
The subscript “pure” refers to the fixed internal orientation (the explicit constant shift), not to a claim that $\mu_{\mathrm{pure}}^{(m_0)}$ is an extremal DLR Gibbs measure.

**Theorem 2.5 (properties of $\mu_{\mathrm{pure}}^{(m_0)}$).** For every $N\ge2$ and $m_0>0$:
1. **Symmetries and RP.** $\mu_{\mathrm{pure}}^{(m_0)}$ is translation invariant, $B_3$-invariant in space, and reflection positive in all coordinate hyperplanes. It is not $O(N)$-invariant and not spatially $O(3)$-invariant (the latter already fails at the level of $C$, prior `smy4920nh/m7` eq. (7.7)).
2. **Boundedness and (EM).** $|\phi_a(x)|\le m_0+1$ for all $a,x$. Consequently for every $a_0>0$, $b>3/2$ and every $\theta>0$,
   $$\int_{\mathcal S'(\mathbb R^3;\mathbb R^N)}
     e^{\theta\|A_{a_0,b}\phi\|_{L^2}^4}\,d\mu_{\mathrm{pure}}^{(m_0)}(\phi)
     \le \exp\!\Big(\theta\, N^2 (m_0+1)^4 I_b^4\Big)<\infty, \tag{2.10}$$
   where
   $$I_b^2:=\int_{\mathbb R^3}(1+|x|)^{-2b}\,dx
     =4\pi B(3,2b-3)=\frac{8\pi\,\Gamma(2b-3)}{\Gamma(2b)}<\infty. \tag{2.11}$$
3. **Non-Gaussianity.** The marginal of $\phi_2(0)$ is $\sin(\sigma Z)$, $Z\sim N(0,1)$, which is bounded and non-degenerate; its fourth cumulant is
   $$\kappa_4\big(\sin(\sigma Z)\big)
     =\frac{(e^{-2\sigma^2}-1)^3(e^{-2\sigma^2}+3)}{8}<0 \tag{2.12}$$
   ($=-0.00239202\ldots$ at $\sigma^2=3/32$). Hence $\mu_{\mathrm{pure}}^{(m_0)}$ is non-Gaussian.
4. **Order parameter.** $\langle\phi_a(x)\rangle=m_0\delta_{a1}$; the measure is invariant under the unbroken subgroup $O(N-1)$ fixing $e_1$, and breaks $O(N)$.
5. **Connected two-point function and clustering.** For all $a,b\in\{1,\dots,N\}$ and $x,y\in\mathbb R^3$,
   $$\operatorname{Cov}_{\mu_{\mathrm{pure}}^{(m_0)}}\big(\phi_a(x),\phi_b(y)\big)
     =\delta_{ab}\,e^{-\sigma^2}\sinh\!\big(C(x-y)\big). \tag{2.13}$$
   In particular,
   $$\big|\operatorname{Cov}(\phi_a(x),\phi_b(y))\big|
     \le \delta_{ab}\,e^{-\sigma^2}\cosh(\sigma^2)\,\sigma^2 e^{-|x-y|}, \tag{2.14}$$
   so the connected covariance decays exponentially. Since $G$ is mixing and $\Psi_{m_0}$ is a local map commuting with translations and reflections, $\mu_{\mathrm{pure}}^{(m_0)}$ is mixing (prior `smy4920nh/m7`, Lemma 7.1 and Claim 7.2(f)); hence all connected Schwinger functions cluster.
6. **Finite susceptibility and no Goldstone mode.** The connected susceptibility is
   $$\chi_{\mathrm{conn}}^{ab}
     :=\int_{\mathbb R^3}\operatorname{Cov}\big(\phi_a(x),\phi_b(0)\big)\,dx
     =\delta_{ab}\,e^{-\sigma^2}\int_{\mathbb R^3}\sinh\!\big(C(x)\big)\,dx, \tag{2.15}$$
   and
   $$0<\chi_{\mathrm{conn}}^{ab}
     \le \delta_{ab}\,\frac{3}{16}e^{-\sigma^2}\cosh(\sigma^2)<0.172. \tag{2.16}$$
   Numerically $\chi_{\mathrm{conn}}^{11}=0.1707290580\ldots$ (see `verification_output.txt`). Moreover, for any real spatial Schwartz test function $h$ on $\mathbb R^2$, the transverse two-point Schwinger function
   $$F_h(t):=\int_{\mathbb R^2}\int_{\mathbb R^2}h(x')h(y')
     \operatorname{Cov}\big(\phi_2(t,x'),\phi_2(0,y')\big)\,dx'dy' \tag{2.17}$$
   is a Laplace transform of a positive measure supported in $[1,\infty)$; thus the transverse two-point channel has a spectral gap $\ge1$.
7. **Not a source-free symmetric DLR phase; explicit shift.** The measure is a local nonlinear pushforward of a massive Gaussian field with a constant shift. In the Gaussian benchmark (2.1) the linear symmetric Schwinger–Dyson equation fails by the constant source (2.3); in the bounded construction the mean $m_0e_1$ is inserted by hand. No claim is made that $\mu_{\mathrm{pure}}^{(m_0)}$ is a Gibbs phase of a source-free $O(N)$-symmetric local Hamiltonian or an accumulation point of DGR's lattice family.

*Proof.* Items 1, 4, 7: $C$ is $B_3$-invariant and RP in all coordinate hyperplanes; $\Psi_{m_0}$ commutes with translations and coordinate reflections and is local; prior `smy4920nh/m7` Lemma 7.1 gives RP and mixing of the pushforward. The constant shift is fixed by spacetime symmetries and gives the nonzero mean. Non-$O(3)$ of $C$ follows from prior `smy4920nh/m7` eq. (7.7): $32C(1,0,0)=e^{-1}+2e^{-2}\approx0.63855$, $32C(1/\sqrt3,1/\sqrt3,1/\sqrt3)=3e^{-5/\sqrt3}\approx0.16727$, and $\sinh$ is strictly increasing on $(0,\sigma^2)$.

Item 2: $(1-\Delta)^{-a_0}$ is a probability convolution kernel, so $\|(1-\Delta)^{-a_0}\phi\|_\infty\le\|\phi\|_\infty\le m_0+1$; then
$$\|A_{a_0,b}\phi\|_{L^2}^2
 =\sum_{a=1}^N\int_{\mathbb R^3}(1+|x|)^{-2b}\big|(1-\Delta)^{-a_0}\phi_a(x)\big|^2\,dx
 \le N(m_0+1)^2 I_b^2,$$
and taking fourth powers and exponentials gives (2.10). The beta-integral identity (2.11) is direct; note $I_b^2=4\pi/3$ at $b=2$, and $I_b^2>4\pi/3$ for $3/2<b<2$, so keeping the exact $I_b$ is necessary.

Item 3: for $X,Y$ jointly centered Gaussian with variances $\sigma^2=C(0)$ and covariance $c=C(x-y)$,
$$\mathbb E[\sin X\sin Y]
 =\frac12\mathbb E[\cos(X-Y)-\cos(X+Y)]
 =\frac12\big(e^{-(\sigma^2-c)}-e^{-(\sigma^2+c)}\big)
 =e^{-\sigma^2}\sinh(c).$$
Setting $c=\sigma^2$ gives $\operatorname{Var}(\sin G)=\frac12(1-e^{-2\sigma^2})$ and the fourth-cumulant formula (2.12) is prior `smy4920nh/m7` eq. (7.4). Since $|\sin|\le1$ and the variance is positive, the marginal is bounded and non-degenerate, so it is not Gaussian; this also excludes a non-degenerate Gaussian law for the vector field.

Item 5: (2.13) is the centered Gaussian computation above, with the deterministic shift cancelling in covariance; for $a\ne b$ the independent copies give zero. For (2.14) use $0<C\le\sigma^2$ and $\sinh u\le u\cosh u$ for $0\le u\le\sigma^2$. Mixing follows from prior `smy4920nh/m7`.

Item 6: (2.15) follows from $C\in L^1$ and dominated convergence; the bound uses $\sinh C\le C\cosh\sigma^2$ and $\int C=3/16$. The numerical value is from `verify.py`. For (2.17), reflection positivity and translation invariance in the time coordinate $x_1$ give, by prior `smy4920nh/m1` Corollary 1.1, a positive measure $\nu_h$ on $[0,\infty)$ with $F_h(t)=\int_{[0,\infty)}e^{-Et}\nu_h(dE)$ for $t>0$. On the other hand, by (2.13)–(2.14),
$$F_h(t)\le e^{-\sigma^2}\cosh(\sigma^2)\sigma^2 e^{-|t|}\Big(\int_{\mathbb R^2}|h|\Big)^2.$$
If $E_0<1$, then $\nu_h([0,E_0])e^{-E_0 t}\le F_h(t)\le K e^{-t}$ for all $t>0$, hence $\nu_h([0,E_0])=0$; letting $E_0\uparrow1$ gives $\operatorname{supp}\nu_h\subset[1,\infty)$. $\square$

**Corollary 2.6 (Haar $O(N)$-average).** Let
$$\bar\mu^{(m_0)}:=\int_{O(N)}(R\cdot)_*\mu_{\mathrm{pure}}^{(m_0)}\,dR$$
with normalized Haar measure. Then $\bar\mu^{(m_0)}$ is $O(N)$-invariant, translation invariant, $B_3$-invariant, RP in all coordinate hyperplanes, bounded (hence satisfies (1.3) for all $\theta>0$), non-Gaussian; but it fails clustering:
$$\langle\phi_a(x)\rangle_{\bar\mu}=0,\qquad
  \langle\phi_a(x)\phi_b(y)\rangle_{\bar\mu}
   \longrightarrow \frac{m_0^2}{N}\delta_{ab}\ne0
   \quad(|x-y|\to\infty). \tag{2.18}$$
Its conditional components (conditioning the Haar variable to a direction $Re_1$) are the mixing measures $R_*\mu_{\mathrm{pure}}^{(m_0)}$ with broken $O(N)$ order parameter and no Goldstone mode.

*Proof.* Invariance and RP are immediate from convexity of RP measures and invariance of the construction under simultaneous internal rotations. For the two-point function, condition on the rotation $R$: $R\phi$ has mean $m_0Re_1$ and covariance $\delta_{ab}e^{-\sigma^2}\sinh(C(x-y))$. Averaging $m_0^2(Re_1)_a(Re_1)_b$ over Haar gives $\frac{m_0^2}{N}\delta_{ab}$, while the covariance is rotation invariant. Thus (2.18) holds and clustering fails because the limit is nonzero. $\square$

**Remark 2.7 (what Theorem 2.5 does and does not show).**
* It shows that **RP + translation + $B_3$ + quartic exponential tails + mixing/clustering + non-Gaussianity + a broken continuous $O(N)$ order parameter do not imply a gapless mode**. In particular, no proof of Goldstone's theorem can rely only on those properties; the symmetric DLR/Ward structure is essential.
* The measure $\mu_{\mathrm{pure}}^{(m_0)}$ is not spatially $O(3)$-invariant because $C$ is not radial; this is the same spatial-rotation gap as for DGR accumulation points. It is however RP in all coordinate hyperplanes and $B_3$-invariant, which is enough for the internal-symmetry argument.
* It is not a counterexample to the thermodynamic Goldstone theorem of Section 3: that theorem concerns h-states of a fixed $O(N)$-symmetric finite-volume Gibbs family, whereas $\mu_{\mathrm{pure}}^{(m_0)}$ is an explicitly shifted, source-carrying measure.
* The Haar average $\bar\mu^{(m_0)}$ shows that even $O(N)$-invariance of the symmetric mixture does not force a Goldstone mode in its conditional components if the model has a global orientation superselection variable and is not a local DLR Gibbs state.

---

## 3. Thermodynamic Goldstone theorem for $O(N)$-symmetric Gibbs families

In this section we prove the exact finite-volume identities and the thermodynamic divergence of the transverse susceptibility. The result is independent of locality, of the form of the kinetic operator, and of the spatial dimension; it applies equally to local, fractional and mean-field interactions as long as the h-states are Gibbs states of a fixed $O(N)$-symmetric finite-volume Hamiltonian family.

### 3.1 Finite-volume pressure identities

**Theorem 3.1 (finite-volume identities).** Let $\Lambda$ be a finite set of cardinality $|\Lambda|<\infty$, let $(\mathcal X,\mu_0)$ be a probability space with a measurable action of $O(N)$ preserving $\mu_0$, and let $H_\Lambda^{(0)}:\mathcal X\to\mathbb R$ be measurable and $O(N)$-invariant (meaning $H_\Lambda^{(0)}(R\phi)=H_\Lambda^{(0)}(\phi)$ for all $R\in O(N)$). Assume that for all $h$ in a neighbourhood of $0$,
$$Z_\Lambda(h):=\int_{\mathcal X}e^{-H_\Lambda^{(0)}(\phi)+\sum_{x\in\Lambda}h\cdot\phi_x}\,d\mu_0(\phi)
  \in(0,\infty)$$
and that $Z_\Lambda$ is $C^2$, with finite first and second moments of $\sum_x\phi_x$. Define $p_\Lambda,m_\Lambda,\chi_\Lambda$ by (1.4). Then:
1. $p_\Lambda(h)=\tilde p_\Lambda(|h|)$ for a $C^2$ function $\tilde p_\Lambda:[0,\infty)\to\mathbb R$.
2. $m_\Lambda(h)=\tilde p_\Lambda'(|h|)\hat h$ for $h\ne0$, $m_\Lambda(0)=0$.
3. For $h\ne0$,
   $$\chi_\Lambda(h)
     =\frac{\tilde p_\Lambda'(|h|)}{|h|}\big(I-\hat h\hat h^T\big)
      +\tilde p_\Lambda''(|h|)\hat h\hat h^T. \tag{3.1}$$
4. For $h=r e_1$ ($r>0$) and $2\le a\le N$,
   $$\frac{\tilde p_\Lambda'(r)}{r}
     =\partial_{h_a}m_{\Lambda,a}(r e_1)
     =\frac1{|\Lambda|}\sum_{x,y\in\Lambda}
       \operatorname{Cov}_{\mu_{\Lambda,r e_1}}(\phi_x^a,\phi_y^a). \tag{3.2}$$
   The left side is the eigenvalue of $\chi_\Lambda(r e_1)$ on the transverse space $e_1^\perp$; the eigenvalue on $\mathbb R e_1$ is $\tilde p_\Lambda''(r)$.

*Proof.* Since $\mu_0$ and $H_\Lambda^{(0)}$ are $O(N)$-invariant, for every $R\in O(N)$
$$Z_\Lambda(Rh)=\int e^{-H_\Lambda^{(0)}(\phi)+\sum_x (Rh)\cdot\phi_x}d\mu_0(\phi)
 =\int e^{-H_\Lambda^{(0)}(R^{-1}\phi)+\sum_x (Rh)\cdot R^{-1}\phi}\,d\mu_0(\phi)
 =Z_\Lambda(h),$$
using the change of variables $\phi\mapsto R^{-1}\phi$ and $\mu_0$ invariance. Thus $Z_\Lambda$, hence $p_\Lambda$, is a function only of $|h|$; write $p_\Lambda(h)=\tilde p_\Lambda(|h|)$. Then $m_{\Lambda,a}(h)=\partial_{h_a}p_\Lambda(h)=\tilde p_\Lambda'(|h|)h_a/|h|$ and (3.1) is the Hessian of a radial function. Differentiating $m_{\Lambda,a}=\partial_{h_a}p_\Lambda$ again gives
$$\partial_{h_a}m_{\Lambda,a}(h)
 =\partial_{h_a}^2 p_\Lambda(h)
 =\frac{1}{|\Lambda|}\sum_{x,y}\operatorname{Cov}_{\mu_{\Lambda,h}}(\phi_x^a,\phi_y^a),$$
because $\partial_{h_a}\langle\phi_x^b\rangle_{\Lambda,h}=\sum_y \operatorname{Cov}(\phi_x^b,\phi_y^a)$ (differentiating the Gibbs density; the derivative of $Z$ cancels the mean). At $h=r e_1$ and $a\ge2$, (3.1) gives $\partial_{h_a}m_{\Lambda,a}(r e_1)=\tilde p_\Lambda'(r)/r$, proving (3.2). $\square$

**Remark 3.2 (finite-volume smoothness).** For the DGR lattice action, $\mu_0$ is product Lebesgue measure, $H_\Lambda^{(0)}$ is a confining polynomial (fractional quadratic plus quartic), and $Z_\Lambda(h)$ is entire in $h$; the hypotheses are immediate. For compact spin models, $\mu_0$ is product surface measure on $(S^{N-1})^{|\Lambda|}$, and $Z_\Lambda(h)$ is entire. For unbounded continuous spins with quartic confinement, all moments are finite.

### 3.2 The thermodynamic divergence

**Theorem 3.3 (thermodynamic Goldstone divergence).** In the setting of Theorem 3.1, suppose there exists $v>0$ and $r_0>0$ such that
$$\liminf_{\Lambda\uparrow\infty}m_{\Lambda,1}(r e_1)\ge v
  \quad\text{for all }0<r<r_0. \tag{3.3}$$
Then for every $0<r<r_0$ and every $2\le a\le N$,
$$\liminf_{\Lambda\uparrow\infty}\chi_{\Lambda,\perp}(r e_1)
 :=\liminf_{\Lambda\uparrow\infty}
   \frac{1}{|\Lambda|}\sum_{x,y\in\Lambda}
   \operatorname{Cov}_{\mu_{\Lambda,r e_1}}(\phi_x^a,\phi_y^a)
 \ge \frac{v}{r}, \tag{3.4}$$
and therefore
$$\lim_{r\downarrow0}\liminf_{\Lambda\uparrow\infty}\chi_{\Lambda,\perp}(r e_1)=+\infty. \tag{3.5}$$
Equivalently, the transverse susceptibility of the $h$-states diverges as $|h|\downarrow0$.

**Corollary 3.4 (no uniform transverse exponential decay).** Assume (3.3). Then there do **not** exist constants $A<\infty$, $\gamma>0$ such that for all sufficiently small $r>0$ and all sufficiently large $\Lambda$,
$$\big|\operatorname{Cov}_{\mu_{\Lambda,r e_1}}(\phi_x^a,\phi_y^a)\big|
  \le A e^{-\gamma|x-y|}
  \quad\text{for all }x,y\in\Lambda,\ 2\le a\le N. \tag{3.6}$$
More generally, no bound of the form $|\operatorname{Cov}_{\mu_{\Lambda,r e_1}}(\phi_x^a,\phi_y^a)|\le g(x-y)$ with $g$ independent of $r,\Lambda$ and $\sum_z g(z)<\infty$ can hold along a sequence $r\downarrow0$.

*Proof of Theorem 3.3.* By Theorem 3.1(4), for every $r>0$ and every $\Lambda$,
$$\chi_{\Lambda,\perp}(r e_1)=\frac{\tilde p_\Lambda'(r)}{r}
  =\frac{m_{\Lambda,1}(r e_1)}{r}. \tag{3.7}$$
Taking $\liminf_{\Lambda\uparrow\infty}$ and using (3.3) gives
$\liminf_\Lambda \chi_{\Lambda,\perp}(r e_1)\ge \liminf_\Lambda m_{\Lambda,1}(r e_1)/r\ge v/r$ for $0<r<r_0$, which is (3.4); letting $r\downarrow0$ gives (3.5). $\square$

*Proof of Corollary 3.4.* If (3.6) holds, then for every $\Lambda$ and every sufficiently small $r$,
$$\chi_{\Lambda,\perp}(r e_1)
 =\frac{1}{|\Lambda|}\sum_{x,y\in\Lambda}\operatorname{Cov}(\phi_x^a,\phi_y^a)
 \le \frac{A}{|\Lambda|}\sum_{x,y\in\Lambda}e^{-\gamma|x-y|}
 \le A\sup_{x\in\Lambda}\sum_{y\in\Lambda}e^{-\gamma|x-y|}
 \le A K_d(\gamma)<\infty, \tag{3.8}$$
where $K_d(\gamma)=\sup_x\sum_{y\in\mathbb Z^d}e^{-\gamma|x-y|}<\infty$. This contradicts (3.4) for $r<v/(AK_d(\gamma))$. The general $g$ statement is identical. $\square$

**Remark 3.5 (order of limits and the role of SSB).** The assumption (3.3) is the standard statement of spontaneous magnetization in the direction $e_1$: take the thermodynamic limit at fixed small field $r>0$, then $r\downarrow0$. At finite $\Lambda$, $m_{\Lambda,1}(0)=0$ by $O(N)$-invariance, so the non-uniformity in $r$ is essential. The theorem uses no locality, no reflection positivity, no Euclidean invariance, and no information about the kinetic term. It applies to local, fractional and mean-field $O(N)$ models alike.

### 3.3 Källén–Lehmann form of the divergence

Prior `smy4920nh/m1` Theorem 1.1 proves that for any Euclidean-invariant, reflection-positive probability measure on $\mathcal S'(\mathbb R^d)$ satisfying the standard OS regularity/temperedness assumptions, the two-point function of an OS scalar field has a Källén–Lehmann representation with a positive Borel measure $\rho$ on $[0,\infty)$:
$$\widehat S_2(p)=\int_{[0,\infty)}\frac{\rho(d\lambda)}{p^2+\lambda}. \tag{3.9}$$
In particular, at zero momentum,
$$\widehat S_2(0)=\int_{[0,\infty)}\frac{\rho(d\lambda)}{\lambda}\in[0,\infty], \tag{3.10}$$
where the value is $+\infty$ if $\rho(\{0\})>0$ or if the integral diverges near $\lambda=0$.

**Corollary 3.6 (KL spectral form; conditional on zero-momentum continuity).** Suppose in the setting of Theorem 3.3 that each thermodynamic-limit h-state $\mu_{h}$ (or each finite-volume h-state if the finite-volume model has the required Euclidean invariance) is Euclidean invariant and reflection positive, and let $\rho_{\perp,h}$ be the KL measure of the transverse two-point function $\operatorname{Cov}_{\mu_h}(\phi_2(x),\phi_2(y))$ from prior `smy4920nh/m1` Theorem 1.1. Assume moreover that the h-state transverse two-point function is integrable (or, more generally, that its Fourier transform is continuous at $p=0$), so that $\chi_{\perp}(h)=\widehat S_{2,\perp}^h(0)$. Then
$$\int_{[0,\infty)}\frac{\rho_{\perp,h}(d\lambda)}{\lambda}
 =\chi_{\perp}(h), \tag{3.11}$$
and therefore
$$\lim_{h\downarrow0}\int_{[0,\infty)}\frac{\rho_{\perp,h}(d\lambda)}{\lambda}=+\infty. \tag{3.12}$$
Without the continuity hypothesis, the KL representation still gives the extended limit
$\lim_{p\to0}\widehat S_{2,\perp}^h(p)=\int_{[0,\infty)}\rho_{\perp,h}(d\lambda)/\lambda\in[0,\infty]$; if this limit is finite it equals the finite susceptibility, so under the divergence of Theorem 3.3 it must be infinite (or the susceptibility and the $p\to0$ Fourier limit differ because of non-integrable long-range correlations).
More quantitatively, for every $\varepsilon>0$,
$$\int_{(0,\varepsilon]}\frac{\rho_{\perp,h}(d\lambda)}{\lambda}
  +\frac{\rho_{\perp,h}([\varepsilon,\infty))}{\varepsilon}
  \ge \chi_{\perp}(h) \ge \frac{v}{h}
  \quad\text{for $0<h<r_0$}, \tag{3.13}$$
so at least one of the two terms on the left is unbounded as $h\downarrow0$. In particular, if the high-mass weighted tail $\int_{[\varepsilon,\infty)}\rho_{\perp,h}(d\lambda)/\lambda$ is uniformly bounded for some $\varepsilon>0$, then $\int_{(0,\varepsilon]}\rho_{\perp,h}(d\lambda)/\lambda\to\infty$. The divergence does **not** force an atom at $\lambda=0$: a continuous positive density near zero can also have divergent weighted moment.

*Proof.* Equation (3.11) is (3.9)–(3.10) at $p=0$; $\chi_{\perp}(h)=\widehat S_{2,\perp}^h(0)$ because the zero-momentum Fourier transform is the full spacetime integral of the connected two-point function. Equation (3.12) follows from Theorem 3.3. For (3.13) split the integral at $\varepsilon$, use $1/\lambda\le1/\varepsilon$ on $[\varepsilon,\infty)$ to bound the tail contribution by $\rho([\varepsilon,\infty))/\varepsilon$, and use $1/\lambda\ge1/\varepsilon$ on $(0,\varepsilon]$. $\square$

**Example 3.7 (gapless without a particle pole).** The positive measure
$$\rho(d\lambda)=\lambda^{-1/2}\mathbf 1_{(0,1)}(\lambda)\,d\lambda \tag{3.14}$$
on $[0,1]$ has no atom at $0$, but
$$\int_0^1\frac{\rho(d\lambda)}{\lambda}=\int_0^1\lambda^{-3/2}\,d\lambda=+\infty,$$
and the corresponding Euclidean-invariant Gaussian covariance is
$$\widehat C(p)=\int_0^1\frac{\lambda^{-1/2}}{p^2+\lambda}\,d\lambda
 =\frac{2}{|p|}\arctan\!\frac{1}{|p|}, \tag{3.15}$$
which is positive, radial, reflection positive by the KL representation, and satisfies $\widehat C(0)=+\infty$ while having no massless pole. This shows that even for a full Euclidean-invariant OS measure, a divergent susceptibility forces gapless spectral weight but not a sharp one-particle pole. For fractional theories the distinction is even sharper because the free Model A covariance $(|p|^{2s}+a)^{-1}$ already has a positive local KL density supported on all of $(0,\infty)$ with a continuous threshold (prior `smy4920nh/m1` §2.1), yet finite susceptibility $1/a$ and no atom.

### 3.4 The h-state versus pure-phase distinction: mass escape to the zero-momentum mode

Theorem 3.3 concerns the h-states at $h\ne0$, then $h\downarrow0$. It does **not** automatically imply divergence of the transverse susceptibility in a fixed h=0 pure phase. Indeed, the susceptibility is a sum over all sites; the divergence can be carried by a global zero-momentum orientation mode whose covariance is spread over the whole volume, so that every local covariance tends to a finite value.

We record a rigorous conditional passage to a pure phase.

**Proposition 3.8 (uniform integrability passes the divergence).** Let $h_n\downarrow0$ and suppose the finite-volume h-states $\mu_{\Lambda_n,h_n}$ converge locally (on finitely many local observables) to a state $\mu_0$. Let $C_n(y):=\operatorname{Cov}_{\mu_{\Lambda_n,h_n}}(\phi_0^a,\phi_y^a)$. Suppose there exists $g:\mathbb Z^d\to[0,\infty)$ with $\sum_y g(y)<\infty$ such that $|C_n(y)|\le g(y)$ for all $n,y$. Then
$$\sum_{y\in\mathbb Z^d}\big|\operatorname{Cov}_{\mu_0}(\phi_0^a,\phi_y^a)\big|<\infty. \tag{3.16}$$
Consequently, if $\chi_{\perp}(h_n)\to+\infty$ (or $|\Lambda_n|$-normalized finite-volume susceptibilities diverge) then such a uniform integrable domination cannot exist: either the pure-phase transverse susceptibility diverges or mass escapes to infinity (non-uniform integrability). In particular, a uniform exponential bound with $r$- and $\Lambda$-independent prefactor as in Corollary 3.4 is impossible.

*Proof.* If $|C_n(y)|\le g(y)$ with $g\in\ell^1$ and $C_n(y)\to C_\infty(y)$ for every fixed $y$, then by dominated convergence
$$\sum_y |C_\infty(y)|
 =\sum_y \lim_n |C_n(y)|
 =\lim_n\sum_y |C_n(y)|
 \le \sum_y g(y)<\infty,$$
which contradicts the divergence of the signed sum $\sum_y C_n(y)=\chi_{\perp}(h_n)$ (since $|\sum_y C_n(y)|\le\sum_y|C_n(y)|$). $\square$

The following exactly solvable model shows that the failure of uniform integrability is not merely a technical possibility: the pure-phase local susceptibility can be finite while the h-state susceptibility diverges.

### 3.5 Sharp threshold for fractional $O(N)$ spin models

For compact $O(N)$ spins $S_x\in S^{N-1}$ on a finite even torus, with Gibbs measure
$$d\mu_{\beta,L}^{(N)}(S)=\frac{1}{Z_{\beta,L}^{(N)}}
  \exp\!\Big(-\frac{\beta}{2}\langle S,L_s S\rangle\Big)
  \prod_{x\in\mathbb T_L^d}\delta(|S_x|-1)\,dS_x, \tag{3.17}$$
prior `smy4920nh/m4` Theorem 5.1 proves the spin-wave bound
$$0\le \widehat c_L(k)\le\frac{N}{\beta\,\lambda_s(k)}\quad(k\ne0),\qquad
  \frac{1}{|\mathbb T_L^d|^2}\mathbb E\Big|\sum_{x\in\mathbb T_L^d}S_x\Big|^2
  =\frac{\widehat c_L(0)}{|\mathbb T_L^d|}
  \ge 1-\frac{N}{\beta}G_{s,L}(0), \tag{3.18}$$
where
$$G_{s,L}(0)=\frac{1}{|\mathbb T_L^d|}\sum_{k\ne0}\frac{1}{\lambda_s(k)},\qquad
  G_s(0):=\lim_{L\to\infty}G_{s,L}(0). \tag{3.19}$$
By prior `smy4920nh/m4` Theorem 4.1, $G_s(0)<\infty$ iff $2s<d$. Hence for $2s<d$ and $\beta>N G_s(0)$ the symmetric state has long-range order:
$$\liminf_{L\to\infty}\frac{1}{|\mathbb T_L^d|^2}\mathbb E\Big|\sum_x S_x\Big|^2
  \ge 1-\frac{N}{\beta}G_s(0)>0. \tag{3.20}$$
By the standard FSS/Yor consequences of (3.20) (as recorded in prior `smy4920nh/m4` Remark 5.2), the $O(N)$-invariant Gibbs state is non-unique and there are pure phases with nonzero spontaneous magnetization. Theorem 3.3 then gives:

**Corollary 3.9 (Goldstone susceptibility divergence in fractional $O(N)$ spins).** In the fractional $O(N)$ spin model (3.17), if $0<s\le1$, $N\ge2$, $2s<d$, and $\beta>N G_s(0)$, then there are pure phases with nonzero spontaneous magnetization $v>0$; the transverse susceptibility of the small-field states obeys (3.4)–(3.5), and the transverse connected correlations cannot satisfy a uniform exponential bound as in Corollary 3.4.

**Cited theorem (Mermin–Wagner–Bruno long-range criterion).** We now state the complementary no-go. Let
$$\widetilde E(k):=\sum_{z\in\mathbb Z^d}|J(z)|\big(1-\cos(k\cdot z)\big) \tag{3.21}$$
be the interaction symbol. Bruno (2001), Theorem 2, proves for quantum Heisenberg/XY spins with pair couplings $J$ that if
$$\frac{1}{A_d}\int_{BZ}\frac{d^dk}{\widetilde E(k)}=+\infty \tag{3.22}$$
(where $A_d$ is the Brillouin-zone volume), then no ferromagnetic or antiferromagnetic long-range order exists at any $T>0$. The classical $O(N)$ version follows by Mermin's classical Bogoliubov inequality (Mermin 1967) together with the same majorization; equivalently, it is the $S\to\infty$ limit of the quantum inequality with the scaling $\lambda(S)=\sqrt{S(S+1)}$, $S_x=\lambda n_x$, $J^{cl}=\lambda^2 J$, $h^{cl}=\lambda h$ (Mermin 1967; Wagner–Schollwoeck, Scholarpedia 2010), which replaces $S(S+1)$ by $1$ in Bruno's denominator bound.

**Proposition 3.10 (fractional Mermin–Wagner criterion).** For the fractional spin interaction (3.17), the effective pair coupling is $J(z)=\frac{\beta}{2}H_s(z)$ (up to the constant shift in the energy), where $H_s$ is the positive jump kernel of $L_s$; hence
$$\widetilde E(k)=\frac{\beta}{2}\sum_{z\in\mathbb Z^d}H_s(z)\big(1-\cos(k\cdot z)\big)
  =\frac{\beta}{2}\lambda_s(k). \tag{3.23}$$
By (1.1), $\widetilde E(k)\asymp |k|^{2s}$ near $k=0$ and $\widetilde E(k)>0$ on the rest of the Brillouin zone. Therefore
$$\frac{1}{A_d}\int_{BZ}\frac{d^dk}{\widetilde E(k)}<\infty
  \iff 2s<d,\qquad
  \frac{1}{A_d}\int_{BZ}\frac{d^dk}{\widetilde E(k)}=+\infty
  \iff 2s\ge d. \tag{3.24}$$
Consequently, for the fractional $O(N)$ spin model in $d=1$ or $d=2$ there is no continuous $O(N)$ long-range order at any finite temperature when $2s\ge d$ (i.e., $s\ge\frac12$ in $d=1$, $s\ge1$ in $d=2$). For $d\ge3$, $2s\le2<3$ for all $s\le1$, so the criterion imposes no restriction.

*Proof.* Using $|S_x|=1$ and $\int \lambda_s(k)\,dk=0$, the Gibbs exponent is a constant plus $\frac{\beta}{2}\sum_{x,z}H_s(z)S_x\cdot S_{x+z}$, so (3.23) follows from the definition of the jump kernel and $\lambda_s(k)=\sum_z H_s(z)(1-\cos(k\cdot z))$. The asymptotics (1.1) give radial power counting:
$$\int_{|k|<1}\frac{d^dk}{|k|^{2s}}\asymp\int_0^1 r^{d-1-2s}\,dr, \tag{3.25}$$
which is finite iff $2s<d$ and logarithmically divergent at $2s=d$. Applying Bruno's criterion (3.22) gives the assertion. $\square$

**Corollary 3.11 (sharp threshold for fractional continuous symmetry breaking).** For the fractional $O(N)$ spin model (3.17) on $\mathbb Z^d$ with $N=2$ (XY) or $N=3$ (Heisenberg), continuous $O(N)$ symmetry breaking at finite temperature is equivalent to $2s<d$ in the following precise sense:
* if $2s<d$ and $\beta>N G_s(0)$, SSB/non-uniqueness holds (Corollary 3.9; prior `smy4920nh/m4`);
* if $2s\ge d$ (which occurs only for $d=1,2$ in the range $0<s\le1$), no continuous SSB occurs at any $T>0$ (Proposition 3.10).
At the marginal value $2s=d$, the Mermin–Wagner integral diverges logarithmically and SSB is excluded. The same conclusion for general $N\ge4$ follows from the standard $O(N)$ generalization of the Mermin–Wagner/Bruno Bogoliubov bound; it is not reproduced here.

**Remark 3.12 (what is open for fractional $\Phi^4$).** For unbounded $O(N)$ fields with a quartic confining potential, the existence side $2s<d$ is not proved by the spin-wave bound because the constant mode is uncontrolled (prior `smy4920nh/m4`, Remark 5.2); the no-go side $2s\ge d$ is expected to extend from compact spins to finite-moment confining fields by the same Bogoliubov inequality, but this is not proved in the present report. The DGR fractional $\Phi^4_3$ model has $d=3$ and $s\in(3/4,1]$, so $2s<3$ automatically and the Mermin–Wagner obstruction is vacuous there.

---

## 4. The fractional Noether-current obstruction

### 4.1 First variation and nonlocality

Consider the $O(N)$-vector fractional kinetic action
$$S_K[\phi]:=\frac12\sum_{a=1}^N\langle\phi^a,K\phi^a\rangle, \tag{4.1}$$
where $K$ is a symmetric real operator with kernel $K(x,y)=K(y,x)$ (on a lattice or on $\mathcal S(\mathbb R^d)$), and let $T=(T^{ab})$ be an antisymmetric $N\times N$ matrix generating an internal rotation ($T^{T}=-T$). For a smooth compactly supported function $\varepsilon$, the infinitesimal field variation is
$$\delta\phi^a(x):=\varepsilon(x)\sum_{b=1}^N T^{ab}\phi^b(x). \tag{4.2}$$

**Proposition 4.1 (exact first variation).** Whenever the pairings are defined,
$$\delta S_K[\phi]
 =\sum_{a=1}^N\langle\delta\phi^a,K\phi^a\rangle
 =\int \varepsilon(x)\sum_{a,b=1}^N T^{ab}\phi^b(x)(K\phi^a)(x)\,dx. \tag{4.3}$$
If $K$ is a local differential operator (for instance $K=-\Delta+m^2$ on a lattice or $\mathbb R^d$), then integration by parts gives
$$\delta S_K[\phi]=\int \partial_\mu\varepsilon(x)\,J^\mu(x)\,dx,\qquad
  J^\mu(x)=\sum_{a,b}T^{ab}\phi^b(x)\partial_\mu\phi^a(x) \tag{4.4}$$
(the mass term vanishes because $T^{ab}\phi^b\phi^a=0$; the local potential $V(|\phi|)$ is pointwise $O(N)$-invariant and contributes zero even for $x$-dependent $\varepsilon$). For $K=(-\Delta)^s$ with $0<s<1$, the kernel is nonlocal and the coefficient
$$F(x):=\sum_{a,b}T^{ab}\phi^b(x)(K\phi^a)(x) \tag{4.5}$$
depends on $\phi(y)$ at arbitrarily distant points; there is no local current $J^\mu(x)$ depending on finitely many derivatives of $\phi$ at $x$ such that (4.4) holds.

*Proof.* Since $K$ is symmetric, $\frac12[\langle\delta\phi,K\phi\rangle+\langle\phi,K\delta\phi\rangle]=\langle\delta\phi,K\phi\rangle$, giving (4.3). For $K=-\Delta+m^2$, the mass term vanishes and the gradient term gives $\int\varepsilon T^{ab}\nabla\phi^b\cdot\nabla\phi^a+\int(\nabla\varepsilon)\cdot T^{ab}\phi^b\nabla\phi^a$; the first term vanishes by antisymmetry of $T$ and symmetry of $\nabla\phi^b\cdot\nabla\phi^a$, leaving (4.4). For $K=(-\Delta)^s$,
$$(K\phi^a)(x)=\int_{\mathbb R^d}K_s(x-y)\phi^a(y)\,dy \tag{4.6}$$
in the distributional sense (with the usual principal-value diagonal subtraction), and the kernel $K_s(x-y)=c_{d,s}|x-y|^{-d-2s}$ ($c_{d,s}\ne0$) has unbounded support in $y$. The coefficient of $\varepsilon(x)$ in (4.3) is therefore a function of all $\phi(y)$ with $y\ne x$. A local divergence $\partial_\mu\varepsilon(x)J^\mu(x)$ has, after integration by parts, the coefficient $-\partial_\mu J^\mu(x)$ depending only on finitely many derivatives of $\phi$ at $x$. Equality for all smooth $\varepsilon$ would force the coefficient distributions to agree, which is impossible. $\square$

**Lemma 4.2 (finite-dimensional locality obstruction).** Let $\Lambda$ be a finite lattice, $K=(K_{xy})_{x,y\in\Lambda}$ a symmetric matrix, and $T$ antisymmetric. Define
$$F_x(\phi):=\sum_{a,b}T^{ab}\phi_x^b\sum_{y\in\Lambda}K_{xy}\phi_y^a. \tag{4.7}$$
If $F_x$ can be written as a finite-range divergence
$$F_x(\phi)=\sum_{\mu=1}^d\Big(J_{x,\mu}(\phi_{x+e_\mu})-J_{x-e_\mu,\mu}(\phi_{x-e_\mu})\Big) \tag{4.8}$$
with each $J_{x,\mu}$ depending only on the finitely many fields in a fixed neighbourhood of $x$, then $K_{xy}=0$ for all sufficiently distant $x,y$.

*Proof.* The right side of (4.8) depends only on fields in a fixed finite neighbourhood of $x$; the left side has partial derivative $\partial F_x/\partial\phi_y^a=\sum_b T^{ab}K_{xy}\phi_x^b$, which is not identically zero as a function of $\phi_x$ when $K_{xy}\ne0$ and $T\ne0$. Since the right side depends only on fields in the fixed neighbourhood, all entries $K_{xy}$ with $y$ outside it must vanish. $\square$

Prior `smy45encj/m6` Proposition 10 proves that $(-\Delta)^s$ is a differential operator iff $s$ is a positive integer; prior `smy45encj/m4` proves the analogous no-go for a local symmetric conserved stress tensor for $0<s<1$. Proposition 4.1 and Lemma 4.2 are the internal-symmetry counterpart.

### 4.2 What this means for Goldstone theorems

The standard local Goldstone theorem (Goldstone 1961; Goldstone–Salam–Weinberg 1962; Kastler–Robinson–Swieca 1966; Symanzik 1967) requires:
* a local conserved current $J_\mu$ (or local equal-time commutators with the charge density),
* the Ward identity relating its divergence to the order parameter,
* spectral positivity/reflection positivity and clustering.

For fractional kinetic terms $0<s<1$, Proposition 4.1 shows that the canonical internal Noether current is nonlocal; there is no local conserved current of the standard form. Therefore a proof of a *massless particle* Goldstone theorem of the local-QFT type is not available. This does not contradict the thermodynamic theorem (Theorem 3.3), which only uses the exact Gibbs identity (3.2) and yields divergence of the transverse susceptibility. It also explains why the counterexamples of Section 2 are compatible with all the OS axioms they satisfy: they are not states with a conserved local current implementing the broken symmetry.

---

## 5. Exact finite-dimensional and lattice witnesses

This section records deterministic algebraic witnesses that complement the continuum constructions. They are also the basis of several checks in `verify.py`.

### 5.1 Lattice product witness

Let $\Lambda$ be a finite lattice and let $Z_x$ be i.i.d. standard Gaussians. Fix $m_0>0$, $\sigma>0$, $N\ge2$, and set
$$Y_{x,a}:=m_0\delta_{a1}+\sin(\sigma Z_{x,a}), \tag{5.1}$$
where $Z_{x,a}$ are i.i.d. $N(0,1)$. Then:
* $Y$ is a product measure on $\Lambda$, hence RP and mixing, translation invariant and $B_3$-invariant if $\Lambda$ is a torus and the shifts are the same;
* $\langle Y_{x,a}\rangle=m_0\delta_{a1}$;
* $\operatorname{Cov}(Y_{x,a},Y_{y,b})=\delta_{ab}\delta_{xy}\frac{1-e^{-2\sigma^2}}{2}$; transverse connected susceptibility $=\frac{1-e^{-2\sigma^2}}{2}<\infty$;
* $|Y_{x,a}|\le m_0+1$, so (1.3) holds;
* $\kappa_4(\sin(\sigma Z))<0$ for $\sigma>0$, so the measure is non-Gaussian.
Thus even a product RP measure can break $O(N)$ with no gapless transverse mode. It is a Gibbs measure for the non-$O(N)$-symmetric single-site potential $-\log p_{\mathrm{shift}}$; the $O(N)$-symmetrized mixture is $O(N)$-invariant, RP and non-Gaussian but not a product and fails clustering. This is the discrete version of Theorem 2.5.

### 5.2 Exactly solvable random-orientation + i.i.d. Gaussian model

Fix $V\in\mathbb N$, $N\ge2$, $v>0$, $\sigma>0$. Let $u$ be uniform on $S^{N-1}$, let $\psi=(\psi_x)_{x=1}^V$ be i.i.d. centered Gaussian $\mathbb R^N$-vectors with covariance $\sigma^2 I_N$, independent of $u$, and set
$$\phi_x:=v u+\psi_x,\qquad x=1,\dots,V. \tag{5.2}$$
Let $\mu_V$ be the law of $\phi=(\phi_x)_{x=1}^V$ on $(\mathbb R^N)^V$. This is the simplest finite-dimensional model with a global $O(N)$ orientation and local massive fluctuations.

**Proposition 5.1 (properties of $\mu_V$).**
1. $\mu_V$ is $O(N)$-invariant, translation invariant on a torus, and reflection positive with respect to any bond-centred reflection of the sites (no fixed slice). (It is a mixture over $u$ of product Gaussian measures shifted by the constant vector $vu$; each shifted product Gaussian is RP, and the mixture preserves RP.)
2. Its symmetric covariance is
   $$\langle\phi_x^a\phi_y^b\rangle_{\mu_V}
     =\frac{v^2}{N}\delta^{ab}+\sigma^2\delta_{xy}\delta^{ab}, \tag{5.3}$$
   and the symmetric-state susceptibility per site is
   $$\chi_{\mathrm{sym},V}=\frac{1}{V}\sum_{x,y}\langle\phi_x^a\phi_y^a\rangle_{\mu_V}
     =V\frac{v^2}{N}+\sigma^2. \tag{5.4}$$
   In particular $\langle|\bar\phi|^2\rangle=v^2+N\sigma^2/V\to v^2>0$; the symmetric state has long-range order.
3. The conditional component obtained by conditioning on $u=e_1$ (a pure orientation phase in the global-orientation sense) has $\langle\phi_x\rangle=v e_1$, connected covariance $\sigma^2\delta_{xy}\delta^{ab}$, and transverse susceptibility
   $$\chi_{\perp,\mathrm{pure}}=\sigma^2<\infty. \tag{5.5}$$
4. With a constant external field $h\in\mathbb R^N$, the pressure is
   $$p_V(h)=p_V(0)+\frac{1}{V}\log\mathbb E_u\!\big[e^{V v\,h\cdot u}\big]+\frac{\sigma^2}{2}|h|^2. \tag{5.6}$$
   For $N=2$,
   $$p_V(h)=p_V(0)+\frac{1}{V}\log I_0(Vv|h|)+\frac{\sigma^2}{2}|h|^2, \tag{5.7}$$
   $$m_V(h)=v\frac{I_1(Vv|h|)}{I_0(Vv|h|)}\hat h+\sigma^2 h, \tag{5.8}$$
   $$\chi_{\perp,V}(r e_1)
     =\frac{\tilde p_V'(r)}{r}
     =\frac{v}{r}\frac{I_1(Vvr)}{I_0(Vvr)}+\sigma^2. \tag{5.9}$$
   For $N=3$, with $a=Vv|h|$,
   $$m_V(h)=v\Big(\coth a-\frac1a\Big)\hat h+\sigma^2 h,\qquad
     \chi_{\perp,V}(r e_1)
     =\frac{v}{r}\Big(\coth(Vvr)-\frac{1}{Vvr}\Big)+\sigma^2. \tag{5.10}$$
5. Limits:
   $$\lim_{r\downarrow0}\chi_{\perp,V}(r e_1)=V\frac{v^2}{N}+\sigma^2, \qquad
     \lim_{V\to\infty}\chi_{\perp,V}(r e_1)=\frac{v}{r}+\sigma^2\quad(r>0). \tag{5.11}$$
   Thus for fixed $r>0$, $\chi_{\perp,V}(r e_1)\to v/r+\sigma^2\to\infty$ as $r\downarrow0$, in agreement with Theorem 3.3; while the fixed-orientation component susceptibility (5.5) is finite.

*Proof.* Item 1: for fixed $u$, the product Gaussian $\psi_x+vu$ has independent plus- and minus-half variables with the same marginal $N(vu,\sigma^2I_N)$ on every site. Hence for any exponential cylinder $F$ supported on the plus half, $\int\overline{\Theta F}\,F\,d\mu_{vu}=|\mathbb E_{\mu_{Vu}}F|^2\ge0$ (and by density for bounded half-space functions), so each translate is RP; averaging over $u$ preserves RP. Translation invariance holds because the law is invariant under all permutations of the sites. Item 2: $\mathbb E[u_au_b]=\delta_{ab}/N$; $\mathbb E[\psi_x^a\psi_y^b]=\sigma^2\delta_{xy}\delta^{ab}$ and cross terms vanish. Item 3: conditioning on $u=e_1$ leaves $\psi_x$ i.i.d. Gaussian. Item 4: since $\sum_x\phi_x=Vvu+\sum_x\psi_x$ and $\mathbb E e^{h\cdot\psi_x}=e^{\sigma^2|h|^2/2}$, $Z_V(h)/Z_V(0)=\mathbb E_u[e^{Vv h\cdot u}]e^{V\sigma^2|h|^2/2}$. For $N=2$, $\mathbb E_u[e^{a\cos\theta}]=I_0(a)$; for $N=3$, $\mathbb E_u[e^{au_1}]=\sinh(a)/a$. Differentiating gives (5.8)–(5.10). Item 5: use $I_1(a)/I_0(a)=a/2+O(a^3)$ and $I_1(a)/I_0(a)\to1$ as $a\to\infty$; for $N=3$ use $\coth a-1/a=a/3+O(a^3)$ and $\coth a-1/a\to1$. $\square$

**Remark 5.2 (what Proposition 5.1 demonstrates).**
* It gives an exact finite-dimensional verification of the pressure identity (3.2) and of the divergence (3.4)–(3.5).
* It shows that the divergence of the transverse susceptibility in the h-states can be carried entirely by the global orientation $u$: the fixed-orientation component at $u=e_1$ has finite transverse susceptibility $\sigma^2$.
* It is a mean-field/global-orientation model; its finite-volume Hamiltonian $H_V=-\log p_V^{(0)}$ is $O(N)$-invariant but volume-dependent and nonlocal (the orientation variable is global). It is therefore not a counterexample to the thermodynamic theorem for fixed local/fractional Gibbs families, but it shows exactly why an additional uniform-integrability input is needed to pass from h-states to a pure phase.
* The model is reflection positive (for bond-centred reflections) and translation invariant on a finite torus, so it also shows that a broken continuous symmetry and a finite pure-phase transverse susceptibility are compatible with RP and clustering of the pure phase.

### 5.3 Single-site Bessel checks

For a single $O(2)$ spin $S\in S^1$ in a field $h$, $p(h)=\log(2\pi I_0(|h|))$, $m(h)=I_1(|h|)/I_0(|h|)$ and
$$\chi_\perp(h)=\frac{m(h)}{|h|}
  =\frac12-\frac{|h|^2}{16}+\frac{|h|^4}{96}+O(|h|^6), \tag{5.12}$$
finite at $h=0$. For a single $O(3)$ spin, $p(h)=\log(4\pi\sinh|h|/|h|)$, $m(h)=\coth|h|-1/|h|$ and
$$\chi_\perp(h)=\frac13-\frac{|h|^2}{45}+\frac{2|h|^4}{945}+O(|h|^6), \tag{5.13}$$
finite at $h=0$. These are the no-SSB baselines: the Curie constants are $1/N$ at $h=0$, and there is no divergence. They also verify the Hessian decomposition (3.1) in the simplest $N=2,3$ cases.

### 5.4 Fractional kernel and Green-function threshold checks

In $d=1,2,3$, for $s\in(0,1]$,
$$\lambda_s(k)=\Big(\sum_{j=1}^d(2-2\cos k_j)\Big)^s
  =\Big(|k|^2-\frac{1}{12}\sum_j k_j^4+O(|k|^6)\Big)^s
  =|k|^{2s}\Big(1+O(|k|^2)\Big). \tag{5.14}$$
The Gaussian $G_s(0)=\int_{BZ} dk/(2\pi)^d\,1/\lambda_s(k)$ (with the $k=0$ singularity) is finite iff $2s<d$ (prior `smy4920nh/m4` Theorem 4.1), and the Bruno integral (3.24) diverges iff $2s\ge d$; both are the same power counting (3.25). In particular:
* $d=1$: threshold $s=\frac12$;
* $d=2$: threshold $s=1$;
* $d=3$: no restriction in $0<s\le1$ since $2s\le2<3$.
The verification script checks $\int_{\varepsilon<|k|<1}|k|^{-2s}dk$ for sample values and the finite-torus behavior of $G_{s,L}(0)$.

### 5.5 Källén–Lehmann moment checks

For Model A $\widehat C_A(p)=(|p|^{2s}+a)^{-1}$ ($0<s<1$, $a>0$), prior `smy4920nh/m1` eq. (2.2) gives the positive KL density
$$\rho_{s,a}(\lambda)=\frac{\sin(\pi s)}{\pi}
  \frac{\lambda^s}{a^2+2a\lambda^s\cos(\pi s)+\lambda^{2s}},\qquad \lambda>0. \tag{5.15}$$
Although $\rho_{s,a}$ has support all of $(0,\infty)$ and infinite total mass, the weighted moment is
$$\int_0^\infty\frac{\rho_{s,a}(\lambda)}{\lambda}\,d\lambda
 =\frac{1}{a}=\chi_A, \tag{5.16}$$
finite. For Model B $\widehat C_B(p)=(p^2+a)^{-s}$, the KL density is $\frac{\sin\pi s}{\pi}(\lambda-a)^{-s}\mathbf 1_{\lambda>a}$ and
$$\int_a^\infty\frac{\rho_B(\lambda)}{\lambda}\,d\lambda=a^{-s}=\chi_B. \tag{5.17}$$
These identities show that neither infinite total KL mass nor a continuous threshold at $\lambda=0$ implies divergent susceptibility; the Goldstone divergence is specifically the divergence of the weighted moment $\int\rho(d\lambda)/\lambda$.

---

## 6. Conditional and open statements

We collect the precise logical status of the implications relevant to clusters (B), (C) and (D) of the problem.

### 6.1 What is proved

1. **RP/OS compatibility of broken phases.** A broken continuous internal $O(N)$ symmetry is not incompatible with reflection positivity, translation invariance, clustering, or OS reconstruction: Example 2.1 gives a fully Euclidean-invariant, RP, clustering OS measure with broken $O(N)$ and no Goldstone (Gaussian, no (EM)); Theorem 2.5 gives a bounded non-Gaussian clustering measure with the full DGR quartic moment, $B_3$ and coordinate RP, broken $O(N)$, and no Goldstone (missing only spatial $O(3)$, the same gap as DGR). Corollary 2.6 gives an $O(N)$-invariant RP quartic-tailed mixture that fails clustering.
2. **Thermodynamic Goldstone theorem.** For any $O(N)$-symmetric finite-volume Gibbs family with spontaneous magnetization $v>0$, the h-state transverse susceptibility diverges as $h\downarrow0$ (Theorem 3.3), and no uniform exponential decay of transverse connected correlations can hold (Corollary 3.4). In KL language, the weighted spectral moment diverges (Corollary 3.6). This is a rigorous nonlocal Goldstone theorem at the level of susceptibility/spectral weight.
3. **Sharp $2s=d$ threshold for fractional $O(N)$ spins.** Existence of SSB for $2s<d$ at large $\beta$ (prior m4 + FSS/Yor) and absence for $2s\ge d$ in $d=1,2$ (Mermin–Wagner–Bruno applied to $\lambda_s(k)\asymp|k|^{2s}$) give a sharp threshold for continuous SSB in the compact-spin fractional model (Corollaries 3.9–3.11).
4. **No local Noether current for $0<s<1$.** Proposition 4.1 and Lemma 4.2 show that the canonical internal current is nonlocal, obstructing a local-QFT Goldstone particle proof.
5. **Order-of-limits obstruction.** Proposition 5.1 gives an exact RP finite-dimensional model where the h-state susceptibility diverges as $v/r+\sigma^2\to\infty$ while the fixed-orientation component has finite transverse susceptibility $\sigma^2$; Proposition 3.8 states the exact uniform-integrability condition needed to pass the divergence to a pure phase.

### 6.2 What is conditional or open

1. **DGR fractional $\Phi^4_3$ accumulation points.** The DGR construction is for the scalar field ($N=1$) and has $m>0$, $\lambda>0$, $d=3$, $s\in(3/4,1]$. No SSB is known or claimed for these measures (they are expected to be massive/high-temperature). For a natural $O(N)$-symmetric version of the DGR lattice family, if the infinite-volume lattice Gibbs measure at fixed spacing had SSB, Theorem 3.3 would apply; passing to the $\varepsilon\downarrow0$ continuum limit requires uniform-in-$\varepsilon$ control of the spontaneous magnetization and susceptibility, which is not available.
2. **Pure-phase Goldstone mode in fractional $\Phi^4$.** Even if the h-state susceptibility diverges, the pure-phase transverse susceptibility need not diverge without uniform integrability (Proposition 5.1). A proof of a pure-phase gapless transverse mode requires an additional uniform decay/integrability estimate (for example a uniform infrared bound on the nonzero modes with control of the zero mode), which is precisely the missing constant-mode control in DGR/fractional $\Phi^4_3$.
3. **Existence of SSB for fractional $O(N)\,\Phi^4$ when $2s<d$.** For unbounded spins with quartic confinement, the spin-wave bound (3.18) does not control the constant mode (prior `smy4920nh/m4` Remark 5.2); existence of a low-temperature phase transition for fractional $\Phi^4$ in $d=1,2,3$ is open in general. For compact $O(N)$ spins it is proved at large $\beta$ (prior m4).
4. **No-go for $2s\ge d$ in fractional $O(N)\,\Phi^4$.** The classical/quantum Mermin–Wagner–Bruno criterion is stated for compact spins. Its extension to unbounded fields with a confining single-site potential requires a bound on the relevant single-site second moments in the Bogoliubov inequality; this is standard in spirit but is not proved here.
5. **Massless particle versus gapless spectral weight.** The thermodynamic theorem and the KL corollary give divergent weighted spectral moment, not an atom at $\lambda=0$; Example 3.7 shows that a continuous density near zero can give $\widehat C(0)=\infty$ with no particle pole. A proof of a Goldstone *particle* in a fractional model would need additional analyticity/locality structure not available for $0<s<1$ (and Proposition 4.1 shows the local current is absent).
6. **Double-well transverse Hessian (heuristic, open).** For the classical $O(N)$ fractional $\Phi^4$ action
   $$S[\phi]=\frac12\sum_{a=1}^N\langle\phi^a,((-\Delta)^s+\mu^{2s})\phi^a\rangle
     +\frac{\lambda}{4}\int(|\phi(x)|^2-v^2)^2\,dx,$$
   a constant vacuum $\phi_0=r e_1$ with $\mu^{2s}+\lambda(r^2-v^2)=0$ has local-potential radial curvature $V''(r)=2\lambda r^2>0$ and transverse curvature $V'(r)/r=0$. Thus the quadratic fluctuation operator is $(-\Delta)^s+2\lambda r^2$ in the radial direction and $(-\Delta)^s$ in the $N-1$ transverse directions: the mass term cancels against the quartic curvature in the transverse channel. At the quadratic level this gives a massless transverse mode with fractional dispersion/covariance determined by $((-\Delta)^s)^{-1}$ (a fractional Goldstone branch $\omega(k)\sim|k|^s$ at the free fluctuation level). Making this rigorous for the full interacting Gibbs measure requires a DLR/pure-phase construction and uniform control of the zero mode; it is not proved here and is consistent with the open status of fractional $\Phi^4$ phase transitions.
7. **Relation to cluster (A) $O(3)$ rotation invariance.** This report does not prove or disprove $O(3)$ invariance of DGR accumulation points. The internal $O(N)$ symmetry studied here is independent of spatial $O(3)$; the counterexamples are not spatial $O(3)$-invariant in the bounded case and are Gaussian (failing (EM)) in the spatial $O(3)$ case. If a DGR-type limit had both O(3) spatial invariance and internal SSB, the thermodynamic theorem would still force h-state transverse susceptibility divergence; clustering/exponential decay in the symmetric state would rule out SSB in the h-state sector.

**Note on complementary current-swarm results.** The parallel member `m2` (direction `d3`, file `.ultramath/smy4nezdq/m2/report.md`) proves an exact zero-mode criterion for fractional lattice $\Phi^4$: with $M_\Lambda=\mathbb E[\phi_0^2]$, the infrared bound gives $\mathbb E[\bar\phi^2]\ge M_\Lambda-G_s^\Lambda(0)/c$, and if this persists along large tori together with local covariance convergence to a clustering limit, Wiener's lemma gives a contradiction. That criterion is a possible route to supplying the uniform-integrability input of Proposition 3.8 at fixed unit-lattice scaling; it neither proves DGR clustering nor supplies our $O(N)$ Goldstone divergence, but the two statements are complementary. The parallel member `m4` (direction `d4`, `.ultramath/smy4nezdq/m4/report.md`) constructs reflection-positive $B_3$ measures with quartic tails failing clustering, which is a scalar counterpart to our $O(N)$ Haar-average observation (Corollary 2.6).

---

## 7. Deterministic verification

`verify.py` checks all quantitative formulas and identities symbolically or with fixed deterministic quadrature. The saved output is `verification_output.txt`. The checks include:

* **A. m7 covariance and bounded witness:** $C(0)=3/32$, the Fourier transform (2.5), $\int C=3/16$, the bound $C(x)\le\sigma^2e^{-|x|}$ on a grid, the Gaussian formula $\mathbb E[\sin X\sin Y]=e^{-s}\sinh c$, $\operatorname{Var}(\sin G)$, $\kappa_4<0$, the beta-integral values of $I_b^2$ (including the correction $I_b^2>4\pi/3$ for $3/2<b<2$), the numerical susceptibility $\chi_{\mathrm{conn}}=0.1707290580\ldots$ and its rigorous bound, the anisotropic points of m7, the vector (EM) bound, and the source-free Schwinger–Dyson violation $C^{-1}\mu=m^2\mu$.
* **B. Pressure identities and finite-dimensional models:** the $O(N)$ Hessian identity, $O(2)$ and $O(3)$ Bessel/Langevin series ($\chi_\perp(0)=1/2,1/3$), the random-orientation model covariance and susceptibility formulas for $N=2,3$, finite-$V$ pure/symmetric susceptibilities, the two limits in (5.11), and numerical convergence/divergence in $V$ and $r$.
* **C. KL moments, fractional kernel, Noether locality:** numerical verification of (5.16)–(5.17) for several $s$, the lattice symbol Taylor expansion, power-counting partial integrals in $d=1,2,3$, finite-torus $G_{s,L}(0)$ convergence/divergence, and the local versus dense-kernel Noether locality check.
* **D. Threshold:** the power-counting equivalence $2s<d$ in $d=1,2,3$.

All 78 checks pass deterministically.

---

## 8. Prior art and novelty statement

### 8.1 Prior results used, not claimed

* **DGR fractional $\Phi^4_3$ lattice measure, its symmetries, RP, quartic tails, non-Gaussianity** — Duch–Gubinelli–Rinaldi (arXiv:2303.18112; JEMS 2026) and prior swarm `smy4920nh` (`m7`, `m8`).
* **Sharp RP threshold $0<s\le1$, KL representation and Model A/Model B densities, KL mass-gap comparisons, random-constant counterexample** — prior swarms `smy45encj/m1` and `smy4920nh/m1`.
* **OS reduction of DGR accumulation points, pushforward lemma for RP/mixing, explicit product-exponential covariance $C$, $B_3$ symmetry, independence examples** — prior `smy4920nh/m7`.
* **Fractional FKG/GKS, fractional infrared bound, $O(N)$ spin-wave bound, Green-function threshold $2s<d$, massive Dobrushin uniqueness, 1D decay** — prior `smy4920nh/m4` and its sources (Fröhlich–Simon–Spencer 1976; Fröhlich–Israel–Lieb–Simon 1978; Menz–Nittka 2014; Dorlas–Savoie 2025; etc.).
* **Fractional Laplacian is not a differential operator for noninteger $s$ and no local stress tensor for $0<s<1$** — prior `smy45encj/m6`, `smy45encj/m4`.
* **Goldstone's theorem in local QFT and Euclidean QFT** — Goldstone (1961), Goldstone–Salam–Weinberg (1962), Kastler–Robinson–Swieca (1966), Symanzik (1967).
* **Mermin–Wagner theorem, classical extension, long-range extension** — Mermin–Wagner (1966), Mermin (1967), Hohenberg (1967), Bruno (2001).

### 8.2 What is new in this report

* The **exact bounded non-Gaussian symmetry-breaking witness** (Theorem 2.5) built from the m7 covariance and the local map $\phi=m_0e_1+\sin G$, with exact covariance, finite susceptibility, quartic exponential bound with the correct $I_b$, mixing/clustering, non-Gaussianity, and transverse spectral gap; together with the shifted Gaussian benchmark and the $O(N)$-average mixture.
* The **thermodynamic Goldstone theorem** (Theorems 3.1–3.3, Corollaries 3.4 and 3.6) for arbitrary (including nonlocal/fractional) $O(N)$-symmetric Gibbs families, its exact finite-volume identities, its KL spectral form, and the explicit **order-of-limits/pure-phase obstruction** (Proposition 3.8 and the exact random-orientation + Gaussian model of Proposition 5.1).
* The **application of the Mermin–Wagner–Bruno criterion** to the spectral fractional kernel $\lambda_s(k)\asymp|k|^{2s}$, yielding the sharp threshold $2s=d$ for continuous SSB in fractional $O(N)$ spin models, complementing the prior `smy4920nh/m4` existence side.
* The **fractional Noether-current locality obstruction** (Proposition 4.1, Lemma 4.2) showing why the local-current Goldstone proof is unavailable for $0<s<1$.
* The explicit **gapless-without-particle-pole KL example** (Example 3.7) and the exact KL moment checks (5.16)–(5.17).

### 8.3 What is not claimed

No claim is made that the DGR fractional $\Phi^4_3$ accumulation points are $O(3)$-invariant, clustering, massive, unique, or phase-transitioning; no claim is made that fractional $\Phi^4$ has a phase transition for $2s<d$; no claim is made that the Mermin–Wagner no-go for compact spins extends unconditionally to unbounded fractional $\Phi^4$; no claim is made that a thermodynamic susceptibility divergence produces a sharp Goldstone particle pole in the fractional nonlocal theory.

---

## References (selected; details in `sources.md`)

[1] P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, arXiv:2303.18112; J. Eur. Math. Soc. (2026), DOI 10.4171/JEMS/1816.

[2] J. Goldstone, *Field theories with superconductor solutions*, Nuovo Cimento **19** (1961) 154–164.

[3] J. Goldstone, A. Salam, S. Weinberg, *Broken symmetries*, Phys. Rev. **127** (1962) 965–970.

[4] D. Kastler, D. W. Robinson, A. Swieca, *Conserved currents and associated symmetries; Goldstone's theorem*, Comm. Math. Phys. **2** (1966) 108–120.

[5] K. Symanzik, *Euclidean proof of the Goldstone theorem*, Comm. Math. Phys. **6** (1967) 228–232.

[6] N. D. Mermin, H. Wagner, *Absence of ferromagnetism or antiferromagnetism in one- or two-dimensional Heisenberg models*, Phys. Rev. Lett. **17** (1966) 1133–1136; erratum **17** (1966) 1307.

[7] N. D. Mermin, *Absence of ordering in certain classical systems*, J. Math. Phys. **8** (1967) 1061–1064.

[8] P. C. Hohenberg, *Existence of long-range order in one and two dimensions*, Phys. Rev. **158** (1967) 383–386.

[9] J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry breaking*, Comm. Math. Phys. **50** (1976) 79–95.

[10] J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, *Phase transitions and reflection positivity. I. General theory and long range lattice models*, Comm. Math. Phys. **62** (1978) 1–34.

[11] P. Bruno, *Absence of spontaneous magnetic order at non-zero temperature in one- and two-dimensional Heisenberg and XY systems with long-range interactions*, Phys. Rev. Lett. **87** (2001) 137203; arXiv:cond-mat/0105129.

[12] H. Wagner, U. Schollwoeck, *Mermin–Wagner Theorem*, Scholarpedia **5**(10) (2010) 9927.

[13] F. J. Dyson, *Existence of a phase-transition in a one-dimensional Ising ferromagnet*, Comm. Math. Phys. **12** (1969) 91–107.

[14] J. Fröhlich, T. Spencer, *The phase transition in the one-dimensional Ising model with $1/r^2$ interaction*, Comm. Math. Phys. **84** (1982) 87–101.

[15] Prior repository volumes: `results/fractional_qft_string_findings/README.md` (swarm `smy45encj`), `results/fractional_interacting_qft_findings/README.md` (swarm `smy4920nh`), and the member archives cited in the text.
