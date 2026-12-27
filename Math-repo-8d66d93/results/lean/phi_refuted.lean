import Mathlib

/-!
# Paper R (rapidity), Corollary 14.6: the exact instance in `Z[φ]`

Corollary 14.6 refutes density-zero invariance of the amplitude by the pair `r = φ`,
`r' = 3 - φ`, whose continued fractions differ in one digit, and asserts

  `a_η(3 - φ) = ((20 + 9√5)/25) · a_η(φ)`.

The constant `(20 + 9√5)/25` is pure arithmetic in `Z[φ]`: it is `(φ/(3-φ))³`.  This file
proves that arithmetic exactly, together with

* `3 - φ = √5/φ = 1 + φ⁻²`, `φ - (3-φ) = √5 - 2 = φ⁻³`, `φ³ = 2 + √5`;
* the two conjugate prefactors `((r-r')/(2r))³` of `eq:allquad`, at `r = φ` (conjugate
  `ψ = -1/φ`) and at `r = 3-φ` (conjugate `(5+√5)/2`), and the fact that their ratio is
  `-(20+9√5)/25` and *not* `1`;
* `3 - φ - φ = √5 - 2 ∉ ℤ`, so 14.6 is *not* an instance of the shift law 14.5(i): the
  printed remark that `(φ/(3-φ))³ = (20+9√5)/25` is an arithmetic identity, but the step
  from it to a ratio of amplitudes is the analytic common-tail/prefactor input, which is
  not formalised here;
* the conclusion stated conditionally on the two amplitudes satisfying the printed ratio
  law, and its equivalent `κ`-form `κ(3-φ) = κ(φ)` (Corollary 14.7);
* the numerical values of 14.6.
-/

namespace PhiRefuted

open Real
open scoped goldenRatio

attribute [local instance] Classical.propDecidable

/-! ## 1. Elementary identities in `Z[φ]` -/

theorem sqrt5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)

theorem sqrt5_cube : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
  have h : (Real.sqrt 5) ^ 3 = (Real.sqrt 5) ^ 2 * Real.sqrt 5 := by ring
  rw [h, sqrt5_sq]

theorem five_sub_sqrt5_cube : (5 - Real.sqrt 5) ^ 3 = 200 - 80 * Real.sqrt 5 := by
  have ht := sqrt5_sq
  have hsq : (5 - Real.sqrt 5) ^ 2 = 30 - 10 * Real.sqrt 5 := by nlinarith [ht]
  have h : (5 - Real.sqrt 5) ^ 3 = (5 - Real.sqrt 5) ^ 2 * (5 - Real.sqrt 5) := by ring
  rw [h, hsq]
  nlinarith [ht]

/-- `√5 = 2φ - 1`. -/
theorem sqrt5_eq : Real.sqrt 5 = 2 * φ - 1 := by
  have h : φ - ψ = Real.sqrt 5 := goldenRatio_sub_goldenConj
  have h2 : ψ = 1 - φ := by
    have := goldenRatio_add_goldenConj
    linarith
  rw [h2] at h
  linarith

/-- `φ⁻¹ = φ - 1`. -/
theorem inv_phi : φ⁻¹ = φ - 1 := by
  rw [inv_goldenRatio]
  have h2 : ψ = 1 - φ := by
    have := goldenRatio_add_goldenConj
    linarith
  linarith

/-- `φ³ = 2 + √5`. -/
theorem phi_cube : φ ^ 3 = 2 + Real.sqrt 5 := by
  have h3 := sqrt5_eq
  have h2 : φ ^ 2 = φ + 1 := goldenRatio_sq
  nlinarith

/-- `φ⁶ = 9 + 4√5`. -/
theorem phi_six : φ ^ 6 = 9 + 4 * Real.sqrt 5 := by
  have h : φ ^ 6 = (φ ^ 3) ^ 2 := by ring
  rw [h, phi_cube]
  nlinarith [sqrt5_sq]

/-- `3 - φ = √5/φ`, equivalently `(3-φ)·φ = √5`. -/
theorem three_sub_phi_mul_phi : (3 - φ) * φ = Real.sqrt 5 := by
  have h2 : φ ^ 2 = φ + 1 := goldenRatio_sq
  have h3 : Real.sqrt 5 = 2 * φ - 1 := sqrt5_eq
  rw [h3]
  linarith

/-- `3 - φ = √5/φ`. -/
theorem three_sub_phi_eq_sqrt5_div_phi : 3 - φ = Real.sqrt 5 / φ := by
  have hφ : φ ≠ 0 := ne_of_gt goldenRatio_pos
  rw [eq_div_iff hφ]
  exact three_sub_phi_mul_phi

/-- `3 - φ = 1 + φ⁻²`, the `φ⁻²`-form of the identity (`φ⁻² = 2 - φ`). -/
theorem three_sub_phi_eq_one_add_inv_sq : 3 - φ = 1 + (φ⁻¹) ^ 2 := by
  rw [inv_phi]
  have h2 : φ ^ 2 = φ + 1 := goldenRatio_sq
  nlinarith

/-- `1 < 3 - φ`. -/
theorem one_lt_three_sub_phi : 1 < 3 - φ := by
  have := goldenRatio_lt_two
  linarith

/-- `0 < 3 - φ`. -/
theorem three_sub_phi_pos : 0 < 3 - φ := by linarith [one_lt_three_sub_phi]

/-- `3 - φ = (5 - √5)/2`. -/
theorem three_sub_phi_eq : 3 - φ = (5 - Real.sqrt 5) / 2 := by
  have h3 := sqrt5_eq
  linarith

/-- `(3 - φ)³ = 35 - 20φ`. -/
theorem three_sub_phi_cube : (3 - φ) ^ 3 = 35 - 20 * φ := by
  have h2 : φ ^ 2 = φ + 1 := goldenRatio_sq
  have h3 := sqrt5_eq
  nlinarith

/-- `φ - (3-φ) = √5 - 2`: the gap between the two ratios of Corollary 14.6. -/
theorem gap_eq : φ - (3 - φ) = Real.sqrt 5 - 2 := by
  have h3 : Real.sqrt 5 = 2 * φ - 1 := sqrt5_eq
  rw [h3]; ring

/-- `√5 - 2 = φ⁻³`: the gap is (the inverse of) a power of the fundamental unit. -/
theorem gap_mul_phi_cube : (φ - (3 - φ)) * φ ^ 3 = 1 := by
  rw [gap_eq, phi_cube]
  nlinarith [sqrt5_sq]

/-! ## 2. The constant `(20 + 9√5)/25 = (φ/(3-φ))³` -/

/-- **Corollary 14.6, arithmetic core**: `(φ/(3-φ))³ = (20 + 9√5)/25`. -/
theorem ratio_cube : (φ / (3 - φ)) ^ 3 = (20 + 9 * Real.sqrt 5) / 25 := by
  have ht := sqrt5_sq
  have hφ3 := phi_cube
  have h3 := three_sub_phi_mul_phi
  have hne : (3 - φ) ≠ 0 := ne_of_gt three_sub_phi_pos
  have hρ3 : (3 - φ) ^ 3 = 25 - 10 * Real.sqrt 5 := by
    rw [three_sub_phi_eq]
    rw [div_pow, five_sub_sqrt5_cube]
    rw [show ((2 : ℝ)) ^ 3 = 8 by norm_num]
    rw [div_eq_iff (by norm_num : (8 : ℝ) ≠ 0)]
    ring
  rw [div_pow, div_eq_div_iff (pow_ne_zero 3 hne) (by norm_num), hφ3, hρ3]
  nlinarith [ht]

/-- The same constant as an element of `Z[φ]`: `(20+9√5)/25 = (11 + 18φ)/25`. -/
theorem ratio_cube_Zphi : (20 + 9 * Real.sqrt 5) / 25 = (11 + 18 * φ) / 25 := by
  have h3 : Real.sqrt 5 = 2 * φ - 1 := sqrt5_eq
  rw [h3]; ring

/-- The factor exceeds `1`: the amplitude at `3-φ` is larger than the one at `φ`. -/
theorem one_lt_ratio_cube : 1 < (20 + 9 * Real.sqrt 5) / 25 := by
  have h3 : Real.sqrt 5 = 2 * φ - 1 := sqrt5_eq
  have h1 : 1 < φ := one_lt_goldenRatio
  rw [h3]
  nlinarith

/-- The excess over `1` is `(9√5 - 5)/25`. -/
theorem ratio_excess : (20 + 9 * Real.sqrt 5) / 25 - 1 = (9 * Real.sqrt 5 - 5) / 25 := by
  ring

/-- **"60.5% above"**: the excess over `1` lies between `0.6049` and `0.605`. -/
theorem ratio_excess_bounds :
    0.6049 < (20 + 9 * Real.sqrt 5) / 25 - 1 ∧ (20 + 9 * Real.sqrt 5) / 25 - 1 < 0.605 := by
  have ht := sqrt5_sq
  have hlo : (2.2360679 : ℝ) < Real.sqrt 5 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < (2.2360680 : ℝ) := by
    rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  constructor <;> rw [ratio_excess] <;> linarith

/-! ## 3. The two conjugate prefactors `((r - r')/(2r))³` of `eq:allquad` -/

/-- At `r = φ` the conjugate is `ψ = -1/φ`, and `((φ-ψ)/(2φ))³ = 5√5/(8φ³)`, the paper's
`0.3299150…`. -/
theorem prefactor_phi : ((φ - ψ) / (2 * φ)) ^ 3 = 5 * Real.sqrt 5 / (8 * φ ^ 3) := by
  have h : φ - ψ = Real.sqrt 5 := goldenRatio_sub_goldenConj
  have ht3 := sqrt5_cube
  rw [h, div_pow, ht3, mul_pow]
  norm_num

/-- The reciprocal constant `(2φ/√5)³ = (40 + 16√5)/25 = 3.0310835…`, the paper's "without
it the middle expression would be `a_η` multiplied by `3.031084`". -/
theorem prefactor_recip_phi :
    (2 * φ / Real.sqrt 5) ^ 3 = (40 + 16 * Real.sqrt 5) / 25 := by
  have ht := sqrt5_sq
  have htpos := sqrt5_pos
  have hφ3 := phi_cube
  have ht3 := sqrt5_cube
  rw [div_pow, mul_pow, ht3, hφ3, div_eq_div_iff (by positivity) (by norm_num)]
  nlinarith [ht]

/-- The two constants are reciprocal. -/
theorem prefactor_mul_recip :
    (2 * φ / Real.sqrt 5) ^ 3 * (5 * Real.sqrt 5 / (8 * φ ^ 3)) = 1 := by
  have ht := sqrt5_sq
  have htpos : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
  rw [prefactor_recip_phi, phi_cube]
  have h2 : (2 + Real.sqrt 5) ≠ 0 := by positivity
  field_simp
  nlinarith [ht]

/-- At `r = 3 - φ` the conjugate in `Q(√5)` is `(5 + √5)/2`, and
`((r-r')/(2r))³ = -φ³/8`. -/
theorem prefactor_three_sub_phi :
    (((3 - φ) - (5 + Real.sqrt 5) / 2) / (2 * (3 - φ))) ^ 3 = -(φ ^ 3 / 8) := by
  have ht := sqrt5_sq
  have ht3 := sqrt5_cube
  have hφ3 := phi_cube
  have htpos := sqrt5_pos
  have h5 : (5 - Real.sqrt 5) ≠ 0 := by
    intro h
    have h5' : Real.sqrt 5 = 5 := by linarith
    rw [h5'] at ht
    norm_num at ht
  have hcube := five_sub_sqrt5_cube
  rw [three_sub_phi_eq]
  rw [show (5 - Real.sqrt 5) / 2 - (5 + Real.sqrt 5) / 2 = -Real.sqrt 5 by ring]
  rw [show 2 * ((5 - Real.sqrt 5) / 2) = 5 - Real.sqrt 5 by ring]
  rw [show (-Real.sqrt 5) / (5 - Real.sqrt 5) = -(Real.sqrt 5 / (5 - Real.sqrt 5)) by ring]
  rw [neg_pow, div_pow, hcube, ht3, hφ3]
  have hne2 : (200 - 80 * Real.sqrt 5) ≠ 0 := by
    intro h
    have h' : Real.sqrt 5 = 5 / 2 := by linarith
    rw [h'] at ht
    norm_num at ht
  rw [show ((-1 : ℝ)) ^ 3 = -1 by norm_num, neg_one_mul]
  congr 1
  rw [div_eq_div_iff hne2 (by norm_num)]
  nlinarith [ht]

/-- The ratio of the two prefactors is `-(20+9√5)/25`, not `1`: the two evaluations of
`eq:allquad` do not produce the same conjugate factor, so the printed sentence "produce the
same algebraic factor" cannot be read as an identity of prefactors alone. -/
theorem prefactor_ratio :
    ((((3 - φ) - (5 + Real.sqrt 5) / 2) / (2 * (3 - φ))) ^ 3)
        / (((φ - ψ) / (2 * φ)) ^ 3) = -((20 + 9 * Real.sqrt 5) / 25) := by
  have ht := sqrt5_sq
  have hφ6 := phi_six
  have ht3 := sqrt5_cube
  have hφpos : φ ≠ 0 := ne_of_gt goldenRatio_pos
  have htpos : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
  rw [prefactor_three_sub_phi, prefactor_phi]
  have hkey : φ ^ 3 / 8 / (5 * Real.sqrt 5 / (8 * φ ^ 3)) = (20 + 9 * Real.sqrt 5) / 25 := by
    rw [div_div_eq_mul_div]
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [ht, hφ6]
  have hneg : -(φ ^ 3 / 8) / (5 * Real.sqrt 5 / (8 * φ ^ 3))
      = -(φ ^ 3 / 8 / (5 * Real.sqrt 5 / (8 * φ ^ 3))) := by ring
  rw [hneg, hkey]

/-- `((r - r')/(2r))³` at `r = φ`, `r' = 3 - φ` (the literal reading of the task's formula):
`= 233/8 - 18φ = 1/(8φ¹²)`.  Note `φ¹² = 144φ + 89` and `233 - 144φ` is its inverse. -/
theorem prefactor_gap_phi : ((φ - (3 - φ)) / (2 * φ)) ^ 3 = 233 / 8 - 18 * φ := by
  have ht := sqrt5_sq
  have hφ : φ = (1 + Real.sqrt 5) / 2 := rfl
  have hkey : φ - (3 - φ) = Real.sqrt 5 - 2 := gap_eq
  have hcube1 : (Real.sqrt 5 - 2) ^ 3 = 17 * Real.sqrt 5 - 38 := by
    have h : (Real.sqrt 5 - 2) ^ 3 = (Real.sqrt 5 - 2) ^ 2 * (Real.sqrt 5 - 2) := by ring
    have h2 : (Real.sqrt 5 - 2) ^ 2 = 9 - 4 * Real.sqrt 5 := by nlinarith [ht]
    rw [h, h2]
    nlinarith [ht]
  have hcube2 : (1 + Real.sqrt 5) ^ 3 = 16 + 8 * Real.sqrt 5 := by
    have h : (1 + Real.sqrt 5) ^ 3 = (1 + Real.sqrt 5) ^ 2 * (1 + Real.sqrt 5) := by ring
    have h2 : (1 + Real.sqrt 5) ^ 2 = 6 + 2 * Real.sqrt 5 := by nlinarith [ht]
    rw [h, h2]
    nlinarith [ht]
  rw [hkey, show 2 * φ = 1 + Real.sqrt 5 by rw [hφ]; ring]
  rw [div_pow, hcube1, hcube2]
  rw [div_eq_iff (by positivity : (16 + 8 * Real.sqrt 5) ≠ 0)]
  rw [hφ]
  field_simp
  nlinarith [ht]

/-- The norm of `3 - φ` in `Q(√5)` is `5`: `(3-φ)(3-ψ) = 5`. -/
theorem norm_three_sub_phi : (3 - φ) * (3 - ψ) = 5 := by
  have hsum : φ + ψ = 1 := goldenRatio_add_goldenConj
  have hprod : φ * ψ = -1 := goldenRatio_mul_goldenConj
  nlinarith

/-! ## 4. The pair is not an integer shift -/

/-- `3 - φ = φ + k` has no integer solution: `3-φ-φ = √5-2` is irrational.  So Corollary
14.6 is *not* an instance of the shift law 14.5(i). -/
theorem not_int_shift : ¬ ∃ k : ℤ, 3 - φ = φ + k := by
  rintro ⟨k, hk⟩
  have h5 : Irrational (Real.sqrt 5) := by
    have := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
    simpa using this
  have hk' : Real.sqrt 5 = ((2 - k : ℤ) : ℝ) := by
    have h3 : Real.sqrt 5 = 2 * φ - 1 := sqrt5_eq
    have hφ : φ = (3 - (k : ℝ)) / 2 := by linarith
    push_cast
    rw [h3, hφ]
    ring
  push_cast at hk'
  refine h5 ⟨(2 - k : ℚ), ?_⟩
  push_cast
  linarith [hk']

/-! ## 5. The conclusion, conditionally on the two amplitudes -/

/-- The printed ratio law is equivalent to the invariance of `κ(r) = r³a_η(r)` (Corollary
14.7) at the pair. -/
theorem ratio_iff_kappa {r r' A A' : ℝ} (hr' : r' ≠ 0) :
    (A' = (r / r') ^ 3 * A) ↔ (r' ^ 3 * A' = r ^ 3 * A) := by
  have hr'3 : r' ^ 3 ≠ 0 := pow_ne_zero 3 hr'
  constructor
  · intro h
    rw [h]
    field_simp
  · intro h
    field_simp at h ⊢
    linarith [h]

/-- **Corollary 14.6, conditional form**: if the two amplitudes satisfy the printed
common-tail ratio law `A' = (φ/(3-φ))³ A`, then `A' = ((20+9√5)/25) A`. -/
theorem refuted_of_ratio (A A' : ℝ) (h : A' = (φ / (3 - φ)) ^ 3 * A) :
    A' = ((20 + 9 * Real.sqrt 5) / 25) * A := by
  rw [h, ratio_cube]

/-- The same conclusion in `κ`-form: `κ(3-φ) = κ(φ)`, with both cubes explicit,
`(3-φ)³ = 35 - 20φ` and `φ³ = 1 + 2φ`. -/
theorem kappa_form (A A' : ℝ) :
    (A' = ((20 + 9 * Real.sqrt 5) / 25) * A) ↔ ((35 - 20 * φ) * A' = (1 + 2 * φ) * A) := by
  have hρ := three_sub_phi_cube
  have hφ : φ ^ 3 = 1 + 2 * φ := by
    have h2 : φ ^ 2 = φ + 1 := goldenRatio_sq
    nlinarith
  rw [← ratio_cube, ← hρ, ← hφ]
  exact ratio_iff_kappa (ne_of_gt three_sub_phi_pos)

/-- **Corollary 14.6, first instance (`eq:refutation`), derived from the laws of 14.5**:
if the reciprocity law holds in its strong form at `s = φ` and at `s = φ²` (available because
`Z[√5]` has the unit `φ` of norm `-1`, so `a_η⁻ = a_η`), and the shift law holds at `r = φ`
with `k = 1` (where `φ + 1 = φ²`), then the two amplitudes are in the ratio `φ³`, exactly as
printed.  Conditional on all four amplitudes existing. -/
theorem ratio_phi_cube {A1 A2 B1 B2 : ℝ}
    (h1 : A1 = φ ^ 6 * B1) (h2 : A2 = (φ ^ 2) ^ 6 * B2)
    (h3 : B2 = (φ / (φ + 1)) ^ 3 * B1) (hB : B1 ≠ 0) :
    A2 / A1 = φ ^ 3 := by
  have hφ : φ ≠ 0 := ne_of_gt goldenRatio_pos
  have hs : φ + 1 = φ ^ 2 := by
    have h2 : φ ^ 2 = φ + 1 := goldenRatio_sq
    linarith
  rw [hs] at h3
  rw [h1, h2, h3]
  have hφ2 : φ ^ 2 ≠ 0 := pow_ne_zero 2 hφ
  field_simp

/-- The numerical value `φ³ = 2 + √5 = 4.23606…` of `eq:refutation` (the paper's `4.2360`). -/
theorem numeric_phi_cube : 4.2360 < φ ^ 3 ∧ φ ^ 3 < 4.2361 := by
  have ht := sqrt5_sq
  have h3 := phi_cube
  have hlo : (2.2360679 : ℝ) < Real.sqrt 5 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < (2.2360680 : ℝ) := by
    rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  rw [h3]
  constructor <;> linarith

/-! ## 6. Numerical values -/

/-- `(20+9√5)/25 = 1.6049844718999…`, the paper's `1.6049844719`. -/
theorem numeric_ratio :
    1.6049844718 < (20 + 9 * Real.sqrt 5) / 25 ∧
      (20 + 9 * Real.sqrt 5) / 25 < 1.60498447195 := by
  have ht := sqrt5_sq
  have hlo : (2.2360679774 : ℝ) < Real.sqrt 5 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < (2.2360679775 : ℝ) := by
    rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  constructor <;> linarith

/-- `(20+9√5)/25 · 0.7044788044263496 = 1.1306775418…`, the number of Corollary 14.6
(`a_η(φ) = 0.7044788044263496…` is Theorem 14.3 at `φ`). -/
theorem numeric_value :
    1.1306775418 < (20 + 9 * Real.sqrt 5) / 25 * 0.7044788044263496 ∧
      (20 + 9 * Real.sqrt 5) / 25 * 0.7044788044263496 < 1.1306775419 := by
  have ht := sqrt5_sq
  have hlo : (2.2360679774 : ℝ) < Real.sqrt 5 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < (2.2360679775 : ℝ) := by
    rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  constructor <;> linarith

end PhiRefuted

/-! ## Axiom audit -/

#print axioms PhiRefuted.sqrt5_cube
#print axioms PhiRefuted.sqrt5_eq
#print axioms PhiRefuted.inv_phi
#print axioms PhiRefuted.phi_cube
#print axioms PhiRefuted.phi_six
#print axioms PhiRefuted.three_sub_phi_mul_phi
#print axioms PhiRefuted.three_sub_phi_eq_sqrt5_div_phi
#print axioms PhiRefuted.three_sub_phi_eq_one_add_inv_sq
#print axioms PhiRefuted.three_sub_phi_cube
#print axioms PhiRefuted.gap_mul_phi_cube
#print axioms PhiRefuted.ratio_cube
#print axioms PhiRefuted.ratio_cube_Zphi
#print axioms PhiRefuted.one_lt_ratio_cube
#print axioms PhiRefuted.ratio_excess_bounds
#print axioms PhiRefuted.prefactor_phi
#print axioms PhiRefuted.prefactor_recip_phi
#print axioms PhiRefuted.prefactor_mul_recip
#print axioms PhiRefuted.prefactor_three_sub_phi
#print axioms PhiRefuted.prefactor_ratio
#print axioms PhiRefuted.prefactor_gap_phi
#print axioms PhiRefuted.norm_three_sub_phi
#print axioms PhiRefuted.not_int_shift
#print axioms PhiRefuted.ratio_phi_cube
#print axioms PhiRefuted.numeric_phi_cube
#print axioms PhiRefuted.ratio_iff_kappa
#print axioms PhiRefuted.refuted_of_ratio
#print axioms PhiRefuted.kappa_form
#print axioms PhiRefuted.numeric_ratio
#print axioms PhiRefuted.numeric_value
