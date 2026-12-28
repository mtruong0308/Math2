# References and provenance

No claim of literature priority is made.  The report is self-contained;
the items below separate standard tools, prior accepted project inputs,
and results proved in this member directory.

## 1. Classical relativity, variational mechanics, and fractional analysis tools

- Minkowski spacetime, proper time, and the free relativistic point
  particle: standard special-relativity and classical-mechanics
  treatments (e.g. Landau--Lifshitz, *The Classical Theory of Fields*;
  Goldstein--Poole--Safko, *Classical Mechanics*).  Only the elementary
  identities $u^2=c^2$, $p^\mu=mu^\mu$, and the Nambu--Goto square-root
  worldline action are used.
- Ostrogradsky instability for higher-derivative Lagrangians:
  Ostrogradsky's classical theorem; the Hamiltonian calculation is
  reproduced explicitly in Proposition 3.1 rather than cited as a black
  box.
- Riemann--Liouville and Caputo fractional integrals and derivatives,
  fractional integration by parts, and kernel identities:
  I. Podlubny, *Fractional Differential Equations* (Academic Press,
  1999); S. G. Samko, A. A. Kilbas, and O. I. Marichev, *Fractional
  Integrals and Derivatives: Theory and Applications* (1993);
  A. A. Kilbas, H. M. Srivastava, and J. J. Trujillo, *Theory and
  Applications of Fractional Differential Equations* (2006);
  K. Diethelm, *The Analysis of Fractional Differential Equations*
  (2010).
- The beta integral and the identities
  $I^\beta t^{\mu-1}=\Gamma(\mu)/\Gamma(\mu+\beta)t^{\mu+\beta-1}$
  used throughout are elementary; the report gives the substitution
  proofs or direct evaluations where needed.

## 2. Prior accepted project inputs consulted

- `results/fractional_calculus_survey.tex`: warnings on coordinate-
  directed Riemann--Liouville/Caputo vector operators and formal
  fractional Maxwell systems not being a unique Lorentz-invariant
  replacement; the Caputo/RL initial-data distinction; dimensional and
  scaling bookkeeping.  None of the committed survey or result files
  were modified.
- `results/open_problem_7_2_findings.md` and
  `results/open_problem_7_3_findings.md`: background on Sonine kernels,
  Caputo/RL fundamental identities, function spaces, and the separation
  between memory kernels, spatial kernels, and dilation operators.
- `results/friction_findings.pdf`: background on fractional oscillator
  calculations, complete monotonicity, and passive/dissipative memory.
  Dissipative four-forces are deliberately outside the scope of this
  report; the present work concerns variational and kinematic
  obstructions for relativistic point particles.

These inputs were used as background and as a source of notation and
admissibility cautions; all statements claimed as results below are
proved in `report.md`.

## 3. Results proved here

The following are established in [`report.md`](report.md):

1. **Proper-time covariance versus coordinate-time noncovariance**
   (Propositions 1.1--1.2): proper-time Caputo derivatives of a
   worldline are Poincaré four-vectors; the lab-time Caputo derivative
   is not, with an exact boosted-inertial counterexample.
2. **Reparametrization rigidity and parameter weight**
   (Remark 1.3, Proposition 1.4): only the ordinary power $\gamma=1$
   in a local Nambu--Goto worldline action is reparametrization
   invariant, and Caputo derivatives have operator dilation weight
   $\lambda^\alpha$ rather than the tangent weight $\lambda$.
3. **Right RL kernel lemma** (Lemma 2.1): for $0<\alpha<1$,
   $D_{b-}^{\alpha}g=0$ on $L^1$ iff
   $g(t)=C(b-t)^{\alpha-1}/\Gamma(\alpha)$ a.e.
4. **Quadratic proper-time action, $0<\alpha<1$** (Theorem 2.2):
   weak Euler--Lagrange equation
   $D_{b-}^{\alpha}p_\mu=0$; no nonconstant $C^1$ unconstrained
   extremal; every weak extremal with nonzero $C_\mu$ has
   $u^\mu\sim C^\mu(b-a)^{\alpha-1}K^{-1}\Gamma(\alpha)^{-2}(\tau-a)^{\alpha-1}$ at the initial endpoint and momentum norm
   blowing up at the terminal endpoint.  The unit-speed constrained
   case (Remark 2.3) admits inertial stationary lines, but their
   canonical momentum norm varies as $(\tau-a)^{2(1-\alpha)}$.
5. **Quadratic proper-time action, $1<\alpha<2$** (Theorem 2.5):
   every $C^2$ stationary curve is affine with zero canonical momentum;
   any nonzero bounded-at-the-initial-end Euler--Lagrange mode has the
   terminal acceleration singularity
   $x''^\nu\sim (C^\nu/K)(b-a)\Gamma(2\gamma)/\Gamma(\gamma)(b-t)^{-2\gamma}$,
   $\gamma=2-\alpha$.
6. **Local $\alpha=2$ ghost** (Proposition 3.1): the acceleration
   action has an Ostrogradsky Hamiltonian whose linear momentum term
   makes it unbounded below for either sign of the higher-derivative
   coefficient.
7. **Order threshold for fractional velocity** (Proposition 4.1):
   for $0<\alpha<1$, $q=I^{1-\alpha}u$ of a future timelike
   unit-speed worldline is future timelike; for $1<\alpha<2$, the
   constant-proper-acceleration worldline has $q^2\sim
   -k^2\tau^{2(2-\alpha)}/\Gamma(3-\alpha)^2<0$.
8. **No linear Caputo momentum with constant mass shell**
   (Proposition 4.2), and an exact free normalized-momentum model
   (Corollary 4.3) whose only unit-speed solutions are inertial.
9. **RL boundary singularity** (Proposition 5.1): when $x(a)\neq0$, the
   RL square action is nonintegrable near $a$ for $\alpha\ge\frac12$.
10. **Square-root proper-time action** (Proposition 6.1 and Remark 6.2):
    $S_\alpha^{(\sqrt{})}$ has fixed positive canonical norm
    $p^2=A^2$ on every admissible curve; it has no nonconstant
    unconstrained extremal, but inertial lines are stationary under
    unit-speed tangent variations.  Its constrained dynamics and
    initial-value formulation remain open.

## 4. Files in this directory

- [`report.md`](report.md): definitions, proofs, counterexamples,
  summary table, and open problems.
- [`verify.py`](verify.py): executable numerical/symbolic checks.
- [`verify_output.txt`](verify_output.txt): saved output of
  `python3 verify.py`.
- `references.md`: this file.
