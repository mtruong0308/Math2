# Weil's converse — swarm `smxvn3519` (folded under `converse/`)

Folded 20 December 2026 from `.ultramath/smxvn3519/`: five accepted directions
(m8 d2, m7 d3, m4 d4, m6 d5, m3 d8); three directions ended without a solution
(m2 d1, m1 d6, m5 d7) and are not folded.  Every file compiles with `lean File.lean`
(exit 0), contains no `sorry`, `admit`, `native_decide` or `axiom`, and every
`#print axioms` line is contained in `[propext, Classical.choice, Quot.sound]`.

**`WeilEF.WeilConverse` is not proved.**  Every accepted submission is a reduction: the
positivity hypothesis `WeilEF.WeilPositivity` is shown to imply RH *given* an explicit
analytic input, and the input is the classical Paley–Wiener peak statement of Weil
(1952).  The submissions differ in how the input is packaged.

| dir | direction | files (namespace) |
|---|---|---|
| `smxvn3519/m8/` | d2 formal-definition audit and reduction | `WeilAudit.lean`, `Isolation.lean`, `Gaussian.lean`, `Axioms.lean` (`WeilEF`, `WeilIsolation`) + verbatim copies of the canonical contour base files |
| `smxvn3519/m7/` | d3 zero-side reduction with explicit operators | `WeilConverseReduction.lean`, `WeilExplicitFormula.lean` (`WeilConverseReduction`) |
| `smxvn3519/m4/` | d4 positive-definite / Bochner–Schwartz route | `work/{TestFunction,Negative,Main,Orbit,Converse,PositiveDefinite,BochnerSchwartz}.lean` + print files (`WeilCV`), `work/build_all.sh`, and `m5tree/` (a copy of the canonical `contour/smxvckdmw/m5` tree plus the adapted `ArchUnconditional.lean`) |
| `smxvn3519/m6/` | d5 sharpness and models | `Detection.lean`, `Reduction.lean`, `Homogeneity.lean`, `Tail.lean`, `Model.lean`, `Axioms.lean`, `WeilEFBase.lean` (`WeilEF`) |
| `smxvn3519/m3/` | d8 Taylor / moment (Li-criterion style) | `WeilMoment.lean`, `Axioms.lean`, `axioms.out` (`WeilMoment`) + copies of the contour base files |

## What is proved

* **m8 (audit + isolation–tail reduction).**  `WeilEF.Qfull f = ∑' ρ, if NontrivialZero ρ
  then (Phi f ρ)^2 else 0` is summable for every even real test (`summable_Qfull`),
  `weilConvergence_unconditional : WeilConvergence`, `weilPositivity_iff_forall_Qfull`;
  the four-point orbit `{ρ, conj ρ, 1−ρ, 1−conj ρ}` contributes `−4` when `Φ_f(ρ) = i`
  (`sum_orbit_sq`, `zeroOrbit_card_four`); `WeilConverseInputs := EvenIsolationTail ∧
  NoRealNontrivialZero` and `weilConverse_of_inputs : WeilConverseInputs → WeilConverse`;
  finite even-real interpolation `WeilIsolation.exists_evenRealTest_interp_finite`;
  Gaussian transform identities `psi_gaussC`, `gaussCut_contDiff`,
  `gaussCut_hasCompactSupport`, `tendsto_psi_gaussCut`.
* **m7 (reduction to three analytic inputs).**  `WeilConverseHyp` = `finite_right`
  (zeros with `Re ≥ σ > 1/2` finite) ∧ `no_real` ∧ `abs_summable` (summability of
  `‖Φ_f(ρ)‖²`), with `weilConverse_of_hyp : WeilConverseHyp → WeilConverse` proved via
  explicit orbit-killing differential operators `Phi_factorOperator` (P_z(D) with
  `P_z(w) = w⁴ − 2Re(z²)w² + ‖z‖⁴`), `localizedTest_Phi_ne_zero` / `localizedTest_Phi_eq_zero`,
  symmetrised translates `Phi_translateSymm`, the gap lemma `exists_gap_of_zeros`, the tail
  bound `tsum_compl_zeroTerm_translateSymm_le` and `exists_neg_tsum_translateSymm`.
* **m4 (positive-definite route).**  Polarised Weil form `B f g = (WeilQ(f+g) − WeilQ(f−g))/4`
  with `B_eq_tendsto`, `B_self`, `B_nonneg : WeilPositivity → 0 ≤ B f f`,
  `B_cauchy_schwarz : B f g^2 ≤ B f f · B g g`, `B_quadratic`,
  `B_eq_zero_of_self_eq_zero`, seminorm `sqrt_B_triangle`, `sqrt_B_const_mul`,
  `B_convSelf_nonneg`; the geometric functional `Lambda h = 2 Re Φ_h(1) − primeSum h +
  archIntegral h` with `Lambda_eq_tendsto_mult`, `Lambda_convSelf_geometric`,
  `Lambda_convSelf_eq_WeilQ_of_simple`, `Phi_convSelf_half_line_nonneg`; the
  Bochner–Schwartz hypothesis
  `HBS` (positive measure `μ` on `ℝ` with `Λ h = ∫ Re Φ_h(1/2+it) dμ`; zero-sum
  identification; separation of an off-line zero by a nonnegative-transform test `g`
  with `Λ g < 0`) and `weilConverse_of_HBS : HBS → WeilConverse`,
  `separation_of_negative_convSelf`, `weilPositivity_of_HBS`.  The earlier round of the
  same member adds `tendsto_re_QmultTrunc_geometric` (multiplicity-weighted explicit
  formula, unconditional), `geometricPositivity_of_RH`, the `twoBump` family with
  `Phi_twoBump` and `exists_twoBump_negative_contribution`, the orbit decomposition
  `re_Qtrunc_eq_orbit_add`, and the reductions `weilConverse_of_eventually_negative`,
  `weilConverse_of_orbit_domination`, `weilConverse_of_twoBump_domination`,
  `weilConverse_of_simple_of_geometricSide_neg`.
* **m6 (sharpness).**  `continuousLine_model : ∫ t, (Phi f (σ + i t))^2 = 2π ∫ f²`
  and `continuousLineModel_positivity` — a continuous off-line vertical line satisfies
  the positivity inequality, so symmetry and convergence alone cannot force RH;
  single-zero detector `exists_test_Phi_eq_I`, `sum_four_Phi_sq`, `exists_orbit_sum_neg`;
  `weilConverse_iff_detection : NoRealNontrivialZero → (WeilConverse ↔ DetectionHypothesis)`;
  `weilConverse_iff_geometricDetection` (given `ExplicitFormula`, `ArchimedeanIdentity`);
  `normalizedGeometricDetection_iff`, `weilConverse_of_tailDomination`,
  `isWeilLimit_geometricSide`.
* **m3 (Taylor / moment).**  `Phi_deriv_eq : Phi (deriv f) s = −(s−1/2)·Phi f s`,
  `Phi_iteratedDeriv`, `Phi_iteratedDeriv_two_mul : Phi (f^{(2k)}) s = (s−1/2)^{2k} Φ_f(s)`,
  `Qtrunc_iteratedDeriv_two_mul`; moment sums `momentSum`, `weilMoment`, `tendsto_momentSum`,
  `Qtrunc_linComb`, `weilQ_linComb`; `hankel_posSemidef` and
  `hankelPositivity_iff_weilPositivity_unconditional`; equivalences
  `MomentSeparation ↔ PeakSeparation ↔ TruncationNegativity` and
  `weilConverse_of_momentSeparation_unconditional : NoRealNontrivialZeros →
  MomentSeparation → WeilConverse`.

## Caveats recorded with the acceptances

* Every reduction leaves the same classical input unproved: the Paley–Wiener peak /
  orbit-domination / separation statement (m8's `EvenIsolationTail`; m7's `finite_right ∧
  abs_summable`; m4's clause (3) of `HBS`, equivalently `∃ g, Λ(convSelf g) < 0`; m6's
  `DetectionHypothesis`; m3's `MomentSeparation`).  `NoRealNontrivialZero` (ζ(s) < 0 on
  (0,1) via the alternating eta series) is also kept as a hypothesis throughout.
* m8 and m3 contain verbatim copies of canonical `contour/` files (`WeilEFBase.lean` etc.)
  so that each member directory is self-contained; m4's `m5tree/` is a copy of the
  canonical `contour/smxvckdmw/m5` tree plus the adapted `ArchUnconditional.lean`.  These
  copies are not new results.
* m4's `HBS` clause (1) is Bochner–Schwartz itself (not proved); clause (2) is already a
  theorem (`Lambda_eq_tendsto_mult`).
* m3 is a Taylor/moment analogue, not Li's criterion: the Li coefficients
  `λ_n = Σ_ρ (1 − (1−1/ρ)^n)`, the Hadamard product and the completed ξ Taylor
  expansion are not formalised.
* m7's `WeilConverseHyp` and m8's `WeilConverseInputs` are not discharged.

## Build

Each member directory is standalone.  m4's `work/` needs its sibling `m5tree/` on the
path: `cd smxvn3519/m4/work && LEAN_PATH="$PWD:$PWD/../m5tree:$LEAN_PATH" lean -o
Converse.olean Converse.lean` (or `bash build_all.sh`, which rebuilds `m5tree` from the
repository sources first).  The sweep script `results/sweep_lean_nested.py` handles this
staging automatically.
