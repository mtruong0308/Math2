/-
  The rapidity-envelope coefficient at the golden ratio: the formalised part.

  This file is deliberately thin.  Every fact about the Fibonacci numbers and the
  golden ratio that Mathlib already has is quoted, not reproved:

  * `Mathlib/NumberTheory/Real/GoldenRatio.lean` supplies the golden ratio `φ`,
    its conjugate `ψ = goldenConj`, and
    `goldenRatio_sq` (`φ^2 = φ + 1`), `goldenRatio_mul_goldenConj` (`φ * ψ = -1`),
    `goldenRatio_add_goldenConj` (`φ + ψ = 1`), `goldenRatio_sub_goldenConj`
    (`φ - ψ = √5`), `inv_goldenRatio` (`φ⁻¹ = -ψ`), Binet's formula `coe_fib_eq`,
    and the two linear identities `fib_succ_sub_goldenRatio_mul_fib`
    (`F_{n+1} - φ F_n = ψ^n`) and `fib_succ_sub_goldenConj_mul_fib`
    (`F_{n+1} - ψ F_n = φ^n`).
  * `Mathlib/Analysis/SpecificLimits/Fibonacci.lean` (S. Broshi, 2025) supplies
    `tendsto_fib_succ_div_fib_atTop`, the ratio limit `F_{k+1}/F_k → φ`.

  What is added here, and is not in Mathlib, are four groups of statements (eleven
  named theorems) about the indefinite form `q(n₀,n₄) = n₄² - φ² n₀²` and its near-null Fibonacci points
  `(n₀,n₄) = (F_{2m}, F_{2m+1})`:

  1. `sub_G`, `abs_sub_G`: the error of `F_k/φ^k` about `1/√5` is *exactly*
     `(-1)^k/(φ^{2k}√5)`, so it decays like `φ^{-2k}` with a known sign.
  2. `qFib_closed`, `qFib_exact`, `qFib_bound`: the mass squared has the closed form
     `q_{2m} = 2φ/√5 - ψ^{4m}/√5`, hence the exact error
     `|q_{2m} - 2φ/√5| = φ^{-4m}/√5`, and a fortiori `≤ φ^{-4m}`.
  3. `E_eq`, `E_closed`: `e^{2η_m} = (F_{2m+1} + φF_{2m})φ^{2m} = (2φ^{4m+1}-1)/√5`.
  4. `Etwo_ratio`, `rapidity_spacing`, `eta_spacing`: `E_{m+1}/E_m → φ^4`, i.e.
     consecutive chamber points are `2 log φ` apart in rapidity.

  What is *not* formalised here: the *upper* bound on the total amplitude `a_η`,
  which needs the equidistribution of `{nφ}` (Weyl) and is the closing remark of
  the note `results/tex/phi_rapidity.tex`; and the odd-`k` half of the rapidity
  identity (the note proves it for all `k`, `E_eq` here covers the even `k` that
  lie in the chamber).
-/
import Mathlib.Analysis.SpecificLimits.Fibonacci
import Mathlib.Tactic

open Real Filter Topology
open scoped goldenRatio

namespace GoldenRapidity

/-! ### 1. The exact error of `F k / φ^k` about `1/√5` -/

/-- `G k = F k / φ^k`. -/
noncomputable def G (k : ℕ) : ℝ := (Nat.fib k : ℝ) / φ ^ k

/-- Binet's formula makes the error about `1/√5` exact, with alternating sign. -/
theorem sub_G (k : ℕ) :
    1 / Real.sqrt 5 - G k = (-1 : ℝ) ^ k / (φ ^ (2 * k) * Real.sqrt 5) := by
  have hφ : (φ : ℝ) ≠ 0 := goldenRatio_ne_zero
  have hs : (Real.sqrt 5 : ℝ) ≠ 0 := by positivity
  have hψ : goldenConj = -φ⁻¹ := by linarith [inv_goldenRatio]
  have h1 : 1 / Real.sqrt 5 - G k = goldenConj ^ k / (φ ^ k * Real.sqrt 5) := by
    unfold G
    rw [coe_fib_eq]
    field_simp
    ring
  have h2 : goldenConj ^ k / (φ ^ k * Real.sqrt 5)
      = (-1 : ℝ) ^ k / (φ ^ (2 * k) * Real.sqrt 5) := by
    rw [hψ, neg_pow, inv_pow]
    have h2k : (2 : ℕ) * k = k + k := by ring
    rw [h2k, pow_add]
    field_simp
  rw [h1, h2]

/-- The same, in absolute value. -/
theorem abs_sub_G (k : ℕ) :
    |1 / Real.sqrt 5 - G k| = 1 / (φ ^ (2 * k) * Real.sqrt 5) := by
  rw [sub_G k, abs_div]
  have h : |(φ : ℝ) ^ (2 * k) * Real.sqrt 5| = φ ^ (2 * k) * Real.sqrt 5 :=
    abs_of_pos (by positivity)
  rw [h]
  simp

/-! ### 2. The mass squared of the even Fibonacci points -/

/-- `q_{2m} = F_{2m+1}² - φ² F_{2m}²`. -/
noncomputable def qFib (m : ℕ) : ℝ :=
  (Nat.fib (2 * m + 1) : ℝ) ^ 2 - φ ^ 2 * (Nat.fib (2 * m) : ℝ) ^ 2

/-- Closed form: `q_{2m} = 2φ/√5 - ψ^{4m}/√5`. -/
theorem qFib_closed (m : ℕ) :
    qFib m = 2 * φ / Real.sqrt 5 - goldenConj ^ (4 * m) / Real.sqrt 5 := by
  have hsum : φ + goldenConj = 1 := goldenRatio_add_goldenConj
  have hprod : φ * goldenConj = -1 := goldenRatio_mul_goldenConj
  have hpow : (φ * goldenConj) ^ (2 * m) = 1 := by
    rw [hprod, pow_mul]
    norm_num
  have hA : (Nat.fib (2 * m + 1) : ℝ) - φ * (Nat.fib (2 * m) : ℝ) = goldenConj ^ (2 * m) :=
    fib_succ_sub_goldenRatio_mul_fib (2 * m)
  have hB : (Nat.fib (2 * m + 1) : ℝ) + φ * (Nat.fib (2 * m) : ℝ)
      = φ ^ (2 * m) + (Nat.fib (2 * m) : ℝ) := by
    have h : (Nat.fib (2 * m + 1) : ℝ) - goldenConj * (Nat.fib (2 * m) : ℝ) = φ ^ (2 * m) :=
      fib_succ_sub_goldenConj_mul_fib (2 * m)
    rw [← h]
    linear_combination (Nat.fib (2 * m) : ℝ) * hsum
  have hfac : qFib m = goldenConj ^ (2 * m) * (φ ^ (2 * m) + (Nat.fib (2 * m) : ℝ)) := by
    unfold qFib
    rw [show (Nat.fib (2 * m + 1) : ℝ) ^ 2 - φ ^ 2 * (Nat.fib (2 * m) : ℝ) ^ 2
        = ((Nat.fib (2 * m + 1) : ℝ) - φ * (Nat.fib (2 * m) : ℝ)) *
          ((Nat.fib (2 * m + 1) : ℝ) + φ * (Nat.fib (2 * m) : ℝ)) by ring]
    rw [hA, hB]
  have hstep1 : goldenConj ^ (2 * m) * (φ ^ (2 * m) + (Nat.fib (2 * m) : ℝ))
      = 1 + goldenConj ^ (2 * m) * (Nat.fib (2 * m) : ℝ) := by
    rw [mul_add, mul_comm (goldenConj ^ (2 * m)) (φ ^ (2 * m)), ← mul_pow, hpow]
  have hstep2 : goldenConj ^ (2 * m) * (Nat.fib (2 * m) : ℝ)
      = (1 - goldenConj ^ (4 * m)) / Real.sqrt 5 := by
    rw [coe_fib_eq (2 * m), mul_div]
    have h : goldenConj ^ (2 * m) * φ ^ (2 * m) = 1 := by
      rw [← mul_pow, mul_comm goldenConj φ]
      exact hpow
    rw [mul_sub, h,
      show goldenConj ^ (2 * m) * goldenConj ^ (2 * m) = goldenConj ^ (4 * m) by
        rw [← pow_add]; ring_nf]
  have hstep3 : 1 + (1 - goldenConj ^ (4 * m)) / Real.sqrt 5
      = 2 * φ / Real.sqrt 5 - goldenConj ^ (4 * m) / Real.sqrt 5 := by
    have hφ5 : 2 * φ = 1 + Real.sqrt 5 := by
      simp only [Real.goldenRatio]; ring
    field_simp
    linarith
  rw [hfac, hstep1, hstep2, hstep3]

/-- **The exact error**: `|q_{2m} - 2φ/√5| = φ^{-4m}/√5`. -/
theorem qFib_exact (m : ℕ) :
    |qFib m - 2 * φ / Real.sqrt 5| = 1 / (φ ^ (4 * m) * Real.sqrt 5) := by
  have hψ : |goldenConj| = φ⁻¹ := by
    rw [abs_of_neg goldenConj_neg, ← inv_goldenRatio]
  rw [qFib_closed, sub_sub_cancel_left, abs_neg, abs_div, abs_pow, hψ,
    abs_of_pos (Real.sqrt_pos.2 (by norm_num)), inv_pow]
  rw [one_div, div_eq_mul_inv, mul_inv_rev]
  ring

/-- **The two-sided bound**, sharp in rate: `|q_{2m} - 2φ/√5| ≤ φ^{-4m}`
    (the true error is `φ^{-4m}/√5`, so the constant is off by exactly `√5`). -/
theorem qFib_bound (m : ℕ) :
    |qFib m - 2 * φ / Real.sqrt 5| ≤ 1 / φ ^ (4 * m) := by
  have hψ : |goldenConj| = φ⁻¹ := by
    rw [abs_of_neg goldenConj_neg, ← inv_goldenRatio]
  rw [qFib_closed, sub_sub_cancel_left, abs_neg, abs_div, abs_pow, hψ,
    abs_of_pos (Real.sqrt_pos.2 (by norm_num)), inv_pow]
  have hp : (0 : ℝ) < φ ^ (4 * m) := pow_pos goldenRatio_pos _
  have hs : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hinv : (0 : ℝ) < (φ ^ (4 * m))⁻¹ := inv_pos.2 hp
  rw [div_le_iff₀ hs, one_div, le_mul_iff_one_le_right hinv]
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (by norm_num)

/-! ### 3. The rapidity of the Fibonacci points, and the spacing -/

/-- `E m = e^{2 η_m}` for the `2m`-th point, in the form produced by the gap identity. -/
noncomputable def E (m : ℕ) : ℝ := 2 * φ ^ (2 * m + 1) * (Nat.fib (2 * m) : ℝ) + 1

/-- `E m` is the exponential of twice the rapidity.  Since `F_{2m+1} - φF_{2m} = ψ^{2m}`
    and `ψ^{2m} = φ^{-2m}`,
    `(F_{2m+1}+φF_{2m})/(F_{2m+1}-φF_{2m}) = (F_{2m+1}+φF_{2m})φ^{2m} = 2φ^{2m+1}F_{2m} + 1`. -/
theorem E_eq (m : ℕ) :
    E m = ((Nat.fib (2 * m + 1) : ℝ) + φ * (Nat.fib (2 * m) : ℝ)) * φ ^ (2 * m) := by
  have hprod : φ * goldenConj = -1 := goldenRatio_mul_goldenConj
  have hF : (Nat.fib (2 * m + 1) : ℝ)
      = φ * (Nat.fib (2 * m) : ℝ) + goldenConj ^ (2 * m) := by
    have h := fib_succ_sub_goldenRatio_mul_fib (2 * m)
    linarith
  have h2 : φ ^ (2 * m) * goldenConj ^ (2 * m) = 1 := by
    rw [← mul_pow, hprod, pow_mul]; norm_num
  unfold E
  rw [hF, pow_succ']
  calc 2 * (φ * φ ^ (2 * m)) * (Nat.fib (2 * m) : ℝ) + 1
      = 2 * φ * (Nat.fib (2 * m) : ℝ) * φ ^ (2 * m) + φ ^ (2 * m) * goldenConj ^ (2 * m) := by
        rw [h2]; ring
    _ = ((φ * (Nat.fib (2 * m) : ℝ) + goldenConj ^ (2 * m))
          + φ * (Nat.fib (2 * m) : ℝ)) * φ ^ (2 * m) := by ring

/-- Closed form of the exponential of twice the rapidity, free of Fibonacci numbers. -/
theorem E_closed (m : ℕ) : E m = (2 * φ ^ (4 * m + 1) - 1) / Real.sqrt 5 := by
  have hs : (Real.sqrt 5 : ℝ) ≠ 0 := by positivity
  have hφ : (φ : ℝ) ≠ 0 := goldenRatio_ne_zero
  have hsub := sub_G (2 * m)
  have h2m : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  rw [h2m, show 2 * (2 * m) = 4 * m by ring] at hsub
  have hG : G (2 * m) = 1 / Real.sqrt 5 - 1 / (φ ^ (4 * m) * Real.sqrt 5) := by linarith
  have hfib : (Nat.fib (2 * m) : ℝ) = φ ^ (2 * m) * G (2 * m) := by
    unfold G; field_simp
  unfold E
  rw [hfib]
  have hφ5 : 2 * φ = 1 + Real.sqrt 5 := by simp only [Real.goldenRatio]; ring
  have hp : (0 : ℝ) < φ ^ (4 * m) := pow_pos goldenRatio_pos _
  have h4 : φ ^ (2 * m + 1) * φ ^ (2 * m) = φ ^ (4 * m + 1) := by
    rw [← pow_add]; ring_nf
  have hA : 2 * φ ^ (2 * m + 1) * (φ ^ (2 * m) * G (2 * m))
      = 2 * φ ^ (4 * m + 1) * G (2 * m) := by
    rw [← h4]; ring
  rw [hA, hG]
  have h5' : Real.sqrt 5 = 2 * φ - 1 := by linarith [hφ5]
  field_simp
  rw [h5']
  ring

/-- `E m` is positive, so its logarithm — twice the rapidity — is real. -/
theorem E_pos (m : ℕ) : 0 < E m := by
  rw [E_closed]
  have h1 : 1 < φ ^ (4 * m + 1) := one_lt_pow₀ one_lt_goldenRatio (by omega)
  have hs : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  apply div_pos _ hs
  linarith

/-- **The exponential ratio tends to `φ^4`**. -/
theorem Etwo_ratio : Tendsto (fun m : ℕ => E (m + 1) / E m) atTop (𝓝 (φ ^ 4)) := by
  have hstep : ∀ m : ℕ, E (m + 1) / E m
      = (2 * φ ^ 5 - (φ ^ (4 * m))⁻¹) / (2 * φ - (φ ^ (4 * m))⁻¹) := by
    intro m
    rw [E_closed, E_closed, show 4 * (m + 1) + 1 = 4 * m + 5 by ring]
    have hp : (0 : ℝ) < φ ^ (4 * m) := pow_pos goldenRatio_pos _
    have hs : (Real.sqrt 5 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp only [hstep]
  have hbase : Tendsto (fun m : ℕ => (φ ^ 4) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ one_lt_goldenRatio (by norm_num))
  have hu : Tendsto (fun m : ℕ => (φ ^ (4 * m))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, ← pow_mul] using tendsto_inv_atTop_zero.comp hbase
  have hnum : Tendsto (fun m : ℕ => 2 * φ ^ 5 - (φ ^ (4 * m))⁻¹) atTop (𝓝 (2 * φ ^ 5)) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * φ ^ 5) atTop (𝓝 (2 * φ ^ 5))).sub hu
    simpa using h
  have hden : Tendsto (fun m : ℕ => 2 * φ - (φ ^ (4 * m))⁻¹) atTop (𝓝 (2 * φ)) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * φ) atTop (𝓝 (2 * φ))).sub hu
    simpa using h
  have hne : (2 * φ : ℝ) ≠ 0 := by positivity
  have hlim := hnum.div hden hne
  have hval : 2 * φ ^ 5 / (2 * φ) = φ ^ 4 := by
    have hφ : (φ : ℝ) ≠ 0 := goldenRatio_ne_zero
    field_simp
  rw [hval] at hlim
  exact hlim

/-- Twice the rapidity difference tends to `4 log φ`. -/
theorem rapidity_spacing :
    Tendsto (fun m : ℕ => Real.log (E (m + 1)) - Real.log (E m)) atTop
      (𝓝 (4 * Real.log φ)) := by
  have hlog : ∀ m : ℕ, Real.log (E (m + 1)) - Real.log (E m) = Real.log (E (m + 1) / E m) := by
    intro m
    rw [Real.log_div (ne_of_gt (E_pos _)) (ne_of_gt (E_pos _))]
  simp only [hlog]
  have h := Etwo_ratio.log (by positivity : (φ ^ 4 : ℝ) ≠ 0)
  convert h using 2
  rw [Real.log_pow]
  push_cast
  ring

/-- The rapidity of the `2m`-th Fibonacci near-null point, `η_m = (1/2) log (E m)`. -/
noncomputable def eta (m : ℕ) : ℝ := Real.log (E m) / 2

/-- **The rapidity spacing**: consecutive chamber points are `2 log φ` apart in rapidity. -/
theorem eta_spacing : Tendsto (fun m : ℕ => eta (m + 1) - eta m) atTop (𝓝 (2 * Real.log φ)) := by
  have h : Tendsto (fun m : ℕ => (Real.log (E (m + 1)) - Real.log (E m)) / 2) atTop
      (𝓝 ((4 * Real.log φ) / 2)) := rapidity_spacing.div_const 2
  have h2 : (4 * Real.log φ) / 2 = 2 * Real.log φ := by ring
  rw [h2] at h
  simpa [eta, sub_div] using h

end GoldenRapidity

/-! ## Axiom checks -/
#print axioms GoldenRapidity.sub_G
#print axioms GoldenRapidity.abs_sub_G
#print axioms GoldenRapidity.qFib_closed
#print axioms GoldenRapidity.qFib_exact
#print axioms GoldenRapidity.qFib_bound
#print axioms GoldenRapidity.E_eq
#print axioms GoldenRapidity.E_closed
#print axioms GoldenRapidity.E_pos
#print axioms GoldenRapidity.Etwo_ratio
#print axioms GoldenRapidity.rapidity_spacing
#print axioms GoldenRapidity.eta_spacing
