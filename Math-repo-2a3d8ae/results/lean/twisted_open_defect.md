# T3 — Theorem 4.1 (`thm:defect`), §4 symmetry defect at φ

## Deliverable

* `ThmDefect.lean` — self-contained Lean 4 file, begins with `import Mathlib`.
  It contains the complete definitions and proofs (the round-1 `DefectCore.lean` base
  extended with the numerical evaluation and the assembled Theorem 4.1 wrappers).
* Compilation: `lean ThmDefect.lean` exits **0** (≈15 s warm).
* No `sorry`, `admit`, or new `axiom`.
* Axiom audit: every `#print axioms` in the file reports only
  `[propext, Classical.choice, Quot.sound]` (some purely algebraic lemmas use only
  `[propext]` or `[propext, Quot.sound]`).

## What is formalised (paper notation → Lean names)

The φ-ladder data: `MphiZ` = multiplication by φ² on `(n₄,n₀)`,
`sigmaZ(n₄,n₀)=(n₄,−n₀)`, reduced directions `RedPhi = {0<d₀≤d₄, gcd=1}`,
`wPhi d = N_R(d)^{-3}`, `WPhi = ∑ wPhi`, `rayAverage`/`ladderMeanSeq`/`muPhi`,
`TId`, `Tsigma`, `rhoFun`, `defect`.

### (i) Defect as one ladder-mean functional

* `thm_defect_i` and `thm_defect_i_bounded`:
  if `HasDefectMeans f` (the three families of Cesàro ladder means of `f`, `f∘σ`,
  `f∘Mσ` exist — this is exactly the domain on which `T_id` and `T_σ` are defined by
  the paper's limits) and `|f n| ≤ C`, then
  `defect f = (1/2) * TId (fun n => f (MphiZ (sigmaZ n)) - f (sigmaZ n))`
  and the inner twist has pointwise bound `≤ 2*C`.
* `abs_defect_twist_le` gives the `2‖ε‖∞` norm bound.
* `TId_comp_M_of_means`, `muPhi_comp_Mphi_eq_of_tendsto` supply the one-step
  shift invariance of the Cesàro ladder means.

### (ii) Sign change, exact value, no positive multiple, norm/distance

* `defect_A_formula`, `defect_B_formula`,
  `D_A_pos`, `D_B_neg`, `D_A_eq_neg_D_B`.
* `defect_Aind_numeric` proves
  `0.244891 < defect Aind < 0.244892`, where `Aind = 1_{3|n₄}`; combined with
  `thm_defect_ii_value`: `defect Aind = − defect Bind`, `0 < defect Aind`,
  `defect Bind < 0`, and the decimal interval.
  The numerical proof is rigorous: a finite sum over the first 40 reduced directions
  is bounded by a fixed-point floor certificate (`scaleD = 10^10`, checked by kernel
  `decide`), and the tail is bounded by `1/(4·40⁴)` from `wPhi d ≤ d₄^{-6}` and
  counting at most `d₄` pairs per `d₄`.
* `no_nonnegative_functional_eq_defect_domain`: no non-negative `Φ` can satisfy
  `D = c·Φ` on the domain for any `c ≠ 0` (contradiction from `D(A)>0>D(B)`).
  `no_nonnegative_functional_eq_defect` is the earlier total version.
* `opNormDefect_le_one`, `one_le_distDefectState`,
  `defect_norm_and_distance_state`, and
  `thm_defect_ii_norm_distance_of_unital`: `‖D‖ ≤ 1` on the unit ball of its
  domain and the distance from any state (indeed any unital `Φ`) is ≥ 1.

### (iii) Conjugation identity, inverse criterion, √D vanishing, φ non-vanishing

* `sigma_comp_iter_conj` and `sigmaZ_comp_Mphi_iter`: `σ M^k = P^k σ` with
  `P = σMσ = PphiZ`.
* `Pquad_eq_MquadInv_iff` and `Pquad_comp_Mquad_eq_id_iff`: for the quadratic
  multiplication matrix `Mquad T N e f` (trace `T = r+r'`, `f ≠ 0`, determinant 1),
  `P = M^{-1}` (equivalently `P M = id`) iff `T = 0` (i.e. `r+r'=0`).
* `phi_Pquad_ne_inv` / `PphiZ_ne_MphiInvZ`: at φ, `P ≠ M^{-1}`.
* `Psqrt_comp_Msqrt_id`: at `r=√D`, `P∘M = id` when `u²−Dv²=1`.
* `weighted_defect_twist_tsum_zero`, `defectWeighted_zero_sqrt`,
  `thm_defect_iii_zero_sqrt`: abstract weighted-ladder vanishing of the defect for
  any family of linear shift-invariant ladder means along `MsqrtZ` and `σ`.
* `defect_nonzero_at_phi` / `thm_defect_iii_nonzero_phi` (witness `Aind`,
  value `≈0.244891…`) and `D_A_pos`.

## What remains unproved / caveat

* The √D vanishing is proved in the **abstract weighted-ladder form**
  (`defectWeighted_zero_sqrt`): for every index type, weights `w`, and ladder means
  `μ` satisfying linearity, shift invariance along `MsqrtZ`, and summability of
  `w·μ(g)`. Instantiating this to the companion's concrete √D reduced-direction
  decomposition/weights is not carried out in this file (that decomposition is the
  subject of the shell/radial targets); the identity `P∘M = id` at √D is proved
  explicitly (`Psqrt_comp_Msqrt_id`).
* As in the paper, `T_Θ(ε)` is only defined where the relevant ladder limits
  `μ_O` exist; the Lean statements therefore carry `HasDefectMeans` (or the
  corresponding individual `Tendsto` hypotheses). This is the natural domain of
  definition, not an additional unproved analytic hypothesis.
* All other clauses are unconditional at `r=φ`.
