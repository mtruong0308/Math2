# Sources: separation of archived, classical and new material

All references to the archive use paths relative to the repository root
(`results/...`).  The archived statements are quoted exactly and used as
black boxes; nothing archived is re-proved or claimed as new.

## A. Archived inputs (used as black boxes, not claimed)

All from `results/fractional_pde_findings.tex`, **Part VI** ("Bessel-tempered
fractional heat equations", member `m2` of swarm `smy3j7b6h`):

| label in `report.md` | archived statement | location in `results/fractional_pde_findings.tex` | used for |
|---|---|---|---|
| definitions of $L_{\lambda,s}$, $\psi_{\lambda,s}$, $p_{\lambda,t}$, $L_{0,s}$, $p_{0,t}$ | $\widehat{L_{\lambda,s}u}=[(\lambda^2+|\xi|^2)^s-\lambda^{2s}]\hat u$, $\widehat{p_{\lambda,t}}=e^{-t\psi_{\lambda,s}}$ | Part VI, §"Definitions, normalizations ..." (eqs. defining $\psi_{\lambda,s}$ and $p_{\lambda,t}$) | setting of (0.1) |
| **(F1)** | Bernstein representation $(\lambda^2+|\xi|^2)^s-\lambda^{2s}=\frac{s}{\Gamma(1-s)}\int_0^\infty(1-e^{-u|\xi|^2})e^{-\lambda^2u}u^{-1-s}du$ | Part VI, Lemma 2.1 (eq. (2.1)) | context for $c_s$ (not needed in the proofs) |
| **(F2)** | Gaussian mixture $p_{\lambda,t}(x)=\int_0^\infty g_u(x)\mu_{\lambda,t}(du)=e^{t\lambda^{2s}}\int_0^\infty g_u(x)e^{-\lambda^2u}q_t(u)du$ ($\lambda>0$), $p_{\lambda,t}$ a smooth strictly positive probability density; positivity preserving; $\|p_{\lambda,t}*f\|_\infty\le\|f\|_\infty$ for $f\in L^\infty\cap L^1$ | Part VI, Theorem 2.3(a),(b) (eq. (2.5), (2.6)) | positivity/probability density, $L^\infty$ contraction, strict positivity of $p_{\lambda,t}$ |
| **(F3)** | exact scaling $p_{\lambda,t}(x)=\lambda^dp_{1,\lambda^{2s}t}(\lambda x)$ ($\lambda>0$); $p_{0,t}(x)=t^{-d/(2s)}p_{0,1}(x\,t^{-1/(2s)})$ | Part VI, Theorem 2.3(c), eq. (2.7) | reduction of general $\lambda>0$ to $\lambda=1$ (Corollary C) |
| **(F4)** | exponential tilt $\mu_{\lambda,t}(du)=e^{t\lambda^{2s}}e^{-\lambda^2u}q_t(u)du$ | Part VI, Lemma 2.2, eq. (2.4) | recorded (used only in `verify.py`, check 3) |
| consistency data | sharp tail $p_{\lambda,t}(x)\sim C_{d,s}(\lambda,t)e^{-\lambda|x|}|x|^{-(d+1)/2-s}$; second moment $\int|x|^2p_{\lambda,t}=2dst\lambda^{2s-2}$ | Part VI, Theorem 4.2, eq. (4.4)/(4.5); Theorem 5.1, eq. (5.2) | context (§Remark 2.1), check 3 |
| closed forms used by `verify.py` | $p_{\lambda,t}(x)=\frac{e^{t\lambda}\lambda t}{\pi\sqrt{x^2+t^2}}K_1(\lambda\sqrt{x^2+t^2})$ ($d=1$, $s=\frac12$); $p_{0,t}(x)=\frac{t}{\pi(x^2+t^2)}$ ($d=1$, $s=\frac12$, $\lambda=0$) | Part VI, Theorem 6.1; Corollary 4.4(2) | numerical corroboration only (checks 2, 3) |
| **target open point** | "Nonlinear and time-fractional extensions. Existence/nonexistence, blow-up or comparison thresholds for tempered fractional nonlinear equations---and the interaction with Caputo time-fractional derivatives---are not addressed." | Part VI, §"Open points", item 5 | **the open point settled here** (first part) |

Checked and **not** used as an input (no result of these reports is
re-proved): follow-up volumes `results/fractional_pde_findings_ii/`, `_iii/`,
`_iv/`, `_v/`, `_vi/`, and the adjacent archives named in the task
statement.  In particular none of the accepted follow-up reports addresses
nonlinear equations with the tempered operator, so Part VI Open Point 5 was
still open before this report.

## B. Classical tools (standard, not claimed)

* Young's convolution inequality; $L^p$ interpolation; Hölder's inequality.
* Jensen's inequality for a probability density.
* Tonelli/Fubini, monotone convergence, dominated convergence,
  Bochner measurability of pointwise limits.
* $\int_0^\infty(1+s)^{-\gamma}ds=(\gamma-1)^{-1}$ for $\gamma>1$;
  polar coordinates; the elementary concavity/chord inequality for
  $z\mapsto(1+z)^s$.
* The classical Fujita dichotomy for $\partial_tu-\Delta u=u^p$ on $\mathbb
  R^d$ (with threshold $1+2/d$) and the classical fractional Fujita exponent
  $1+2s/d$ for $\partial_tu+(-\Delta)^su=u^p$ are mentioned **only** as
  consistency checks in §5.1 and §5.2, never as inputs.  No
  literature-priority claim is made anywhere.

## C. New material of this report

* **Lemma 1** (pointwise lower bound $\psi_{\lambda,s}(\xi)\ge c_s\times$
  ($\lambda^{2s-2}|\xi|^2$ for $|\xi|\le\lambda$; $|\xi|^{2s}$ for
  $|\xi|\ge\lambda$) with the sharp constant $c_s=2^s-1$).
* **Lemma 2** (uniform $L^\infty$ kernel bound (2.2), diffusive $t^{-d/2}$
  decay for $\lambda>0$ and $m=0$).
* **Theorem A** (blow-up for $1<p<1+2/d$; the inequality (0.3) and the
  explicit existence-time bound $T\le T_*(u_0)$ (0.5)); proof by the
  backward-kernel test function $\varphi_T(t)=p_{1,T+1-t}$ and Jensen.
* **Theorem B** (small-data global existence for $p>1+2/d$, explicit
  constants $A_{d,s},B_{d,s},C_{d,s},D_{d,s},a_0$ and condition (0.9), a.e.
  bounds (0.10)); proof by monotone iteration.
* **Corollary C** (the same threshold for every $\lambda>0$ via the archived
  scaling (F3), with explicit rescaled data conditions (0.11),(0.12)).
* **§5.2** (the untempered threshold $p_c(0)=1+2s/d$ by the same two proofs,
  and the resulting discontinuity of $\lambda\mapsto p_c(\lambda)$ at
  $\lambda=0$), **§5.3** (conditional blow-up at the endpoint $p=1+2/d$).
* Everything in `verify.py` is corroborative numerical/symbolic checking of
  the above; the proofs of §§2--4 are the substance.
