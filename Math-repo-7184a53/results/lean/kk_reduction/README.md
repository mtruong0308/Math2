# Kaluza–Klein reduction and one-loop sums — swarm `smxvng0hs`

Folded 20 December 2026 from `.ultramath/smxvng0hs/` (six accepted directions:
m1, m2, m3, m5, m6, m7; two directions — m8 Weyl rescaling, m4 L² Fourier — ended
without a solution and are not folded).  Every file compiles with `lean File.lean`
(exit 0), contains no `sorry`, `admit`, `native_decide` or `axiom`, and every
`#print axioms` line is contained in `[propext, Classical.choice, Quot.sound]`.
The member directories are self-contained (`import Mathlib` only) and carry their
own `REPORT.md`.

| dir | direction | files |
|---|---|---|
| `smxvng0hs/m1/` | Poisson summation on the torus (Prop. 2.7), Mellin integral | `PoissonKK.lean` (namespace `KKPoisson`), `KKGaussianIntegral.lean` (namespace `KKGaussianIntegral`) |
| `smxvng0hs/m2/` | exact rational jet certificate for Lemma 2.1 / Theorem 2.2 | `KKRicciCertificates.lean` (namespaces `KK`, `KKCert`), `MetricInvLemmas.lean` (namespaces `KK`, `KKJet`, `KKFormula`) |
| `smxvng0hs/m3/` | Casimir energy and zeta-regularised spectral zeta (Thm 2.8) | `KKCasimir.lean` (namespace `KK`) |
| `smxvng0hs/m5/` | U(1) gauge symmetry and invariance of the ansatz | `KKAll.lean` (complete), `KKMetric.lean` (matrix part) (namespace `KK`) |
| `smxvng0hs/m6/` | thermal circle, Dedekind eta, T-duality, timelike circle (Props 2.9–2.12) | `TowerPartition.lean`, `Tdual.lean`, `Timelike.lean`, `ThermalCircle.lean`, concatenated in `KKsection2OneLoop.lean` (namespace `KK`) |
| `smxvng0hs/m7/` | spectrum, charge quantisation, frame rescaling, BPS (Props 2.4–2.6) | `KKSpectrum.lean` (namespace `KKSpectrum`) |

## What is proved

* **m1 — Poisson summation.** `KKPoisson.poisson_gaussian_fin : ∀ n s, 0 < s →
  ∀ L : Fin n → ℝ, (∀ a, 0 < L a) → ∑' k : Fin n → ℤ, exp(−s Σ_a (2π k_a/L_a)^2)
  = (∏ a, L a)/(4πs)^(n/2) · ∑' w, exp(−Σ_a w_a² L_a²/(4s))` (all n including 0),
  with `poisson_gaussian_one`, `poisson_gaussian_one_sqrt`, `poisson_gaussian_two`,
  `poisson_gaussian_uniform`, `theta_transform_fin`, `one_loop_poisson_step`; and
  `KKGaussianIntegral.integral_mellin_gaussian : ∫_{s>0} s^{−D/2−1} exp(−w²L²/(4s))
  = Γ(D/2)(4/(w²L²))^{D/2}`.
* **m2 — jet certificates.** Truncated degree-≤2 jets over `ℤ` (`Jet`, `Jet.christoffel2`
  = 2Γ, `Jet.ricci4` = 4R, `Jet.ricciScalar4` = 4R), `metricN1` / `residualN1_4` and
  `metricGen` / `residualGen_4` (with `traceTerm0` and `gaugeTerm0`), normal-form seed
  lemmas `normalFormN1_seed`, `normalFormN2_seed`, `normalFormN3_seed`, and 42 `by decide`
  certificates `KKCert.n1_*` (d = 2,3,4; ε = ±1; 3 seeds), `KKCert.n2_*` (d = 2,4),
  `KKCert.n3_*` (d = 2,3) with residual 0.  The universal Propositions
  `KK.Lemma21JetIdentity` and `KK.Theorem22JetIdentity` are stated but **not** proved.
  `KKFormula.metricInv_c` / `metricInv_l` prove the `.c` and `.l` coefficients of the
  inverse jet matrix symbolically over a general `CommRing` (d = 2, N = 3).
* **m3 — Casimir.** `KK.casimirEnergyDensity_eq : 1 < D → 0 < L →
  casimirEnergyDensity D L = casimirCoeff D * L ^ (-(D - 1))` with
  `KK.casimirCoeff D = -Real.Gamma (D/2) * zetaR D / Real.pi ^ (D/2)` and
  `zetaR s = (riemannZeta (s : ℂ)).re`; `KK.casimirEnergy_eq`; the Poisson-resummed
  proper-time definition and `KK.poisson_circle`; `casimirCoeff_two`, `_four`, `_six`,
  `_eight` = −π/6, −π²/90, −2π³/945, −π⁴/1575;
  `KK.casimirEnergyDensity_eq_half_kkSpectralZeta`,
  `KK.thermalFreeEnergyDensity_eq : 1 < D → 0 < T → thermalFreeEnergyDensity D T
  = casimirCoeff D * T^D`.
* **m6 — thermal circle.** `KK.Ztower_eq_etaI : Ztower β R = exp(−β/(12R)) /
  etaI(β/(2πR))²` with `etaI y = ModularForm.eta (i y)` (`ofReal_etaI`),
  `etaI_modular : etaI y = √(1/y) etaI (1/y)`, `Ztower_eq_high_temp`,
  `Ztower_log_asymptotic`, `Ztower_eq_int_prod`; T-duality `m2Winding_tdual`,
  `sl2_mass_invariant`, `sl2Z_mass_invariant`; `gammaBar_param_of_posdef`,
  `gammaBar_injective`, `trace_metric_gammaBar : ¼Tr = (dτ₁²+dτ₂²)/(2τ₂²)`,
  `tauMetric_moebius_invariant`, `gammaBar_SL2_action`; `kkMassSq_timelike`,
  `kkMassSq_timelike_neg`, `circleMode_periodic`, `deriv2_circleMode`,
  `wickRotation_massSq`, `wickRotation_fibre_sign`; `thermal_freeEnergy`,
  `thermal_logZ`, `epstein2_swap`, `thermal_spatial_symmetry : βF(β,L) = LF(L,β)`.
* **m5 — gauge symmetry.** `det_kkMetric`, `kkMetric_mul_inv`, `kkMetric_inv_mul`,
  `qform_kkMetric`, `qform_kkMetricInv`, `sqrt_abs_det_kkMetric`,
  `lineElem_gauge_invariant`, `fieldStrength_gauge_invariant`, `mode_periodic_iff`,
  `large_gauge_holonomy`, `covDeriv_gauge`, `normSq_covDeriv_gauge`, `kkCurrent_gauge`,
  `inverse_metric_mode_mass`, `divJ_eq` and `divJ_eq_zero` (∂_μ j^μ = i k (φ̄ □_D φ −
  φ conj(□_D φ))).
* **m7 — spectrum and frame.** `KKSpectrum.charge_quantisation`, `momentumOp_mode`,
  `gauge_covariant`, `G4_relation`, `gauge_coupling_characterisation`, `boxKK_mode`,
  `boxKK_mode_R`, `boxKK_mode_eigenvalue`, `mode_mass_relation`, `tower_mass_formula`,
  `einstein_frame_mass`, `einsteinMass_zero_mass`, `null_bound`, `bps_mass`,
  `bps_mass_eq_charge`, `bps_null_bound_saturated`.

## Caveats recorded with the acceptances

* The jet certificates are **concrete instances**, not universal theorems: the universal
  `Lemma21JetIdentity` / `Theorem22JetIdentity` are stated only.  A universal proof would
  need the normal-coordinate argument or a formalised Schwartz–Zippel step.
* **Paper discrepancy (m2).**  Equation (2.4) of the paper (`eq:riccin`, Theorem 2.2)
  prints `R̂ = R[g] − 2n□σ − n(n+1)(∂σ)² − (ε/4)e^{2σ}γ̄_ab F^a F^b` and omits the
  internal-metric trace term `−¼ Tr(γ̄⁻¹∂γ̄ γ̄⁻¹∂^μγ̄)`; the companion note Theorem 1.2
  and `results/kk_classical.py` include it (it vanishes for n = 1), and `residualGen_4`
  includes it.  The paper's own Einstein-frame Theorem 2.3 also contains the trace term.
* m6: `Ztower` is defined as `(qPochInv e^{−β/R})²` and proved equal to the integer
  product over k ≠ 0 (the paper's k = 0 factor is dropped); `ThermalCircle` takes the
  Poisson-resummed two-circle action as its definition; `Timelike` does not reprove the
  curvature identity (4.1); the quotient `SL(2,ℤ)\SL(2,ℝ)/SO(2)` is replaced by the
  γ̄-parametrisation and action.
* m5: `KKMetric.lean` is matrix algebra of the ansatz, not a Ricci computation; the
  Noether identity is the coordinate form with constant symmetric `gInv`.
