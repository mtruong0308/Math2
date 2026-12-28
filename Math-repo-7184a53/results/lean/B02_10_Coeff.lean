/-
  ==============================================================================
  B02_10_Coeff.lean

  Swarm smy6knuxp, member m1 (direction d3).

  Self-contained Lean 4 formalization (import Mathlib only) of the elementary
  coefficient identity displayed in paper B02-10 Theorem 3.3:

    For Re s > 1/α,  ζ_D(s) = (p-1)/(p^{α s} - p),  and for m ≥ 1
      (-1)^m/m! · ζ_D(-m)
        = (1 - p^{-1}) · (-1)^{m-1}/(m! (1 - p^{-1-α m})).

  This is the algebraic equality of the two series coefficients in the theorem
  (proved here for p > 0, p ≠ 1, α > 0, m ≥ 1).  The Mellin inversion, the
  residue computation of R, and the log-periodicity / positivity analysis of P
  are analytic and are not formalized here.
  ==============================================================================
-/
import Mathlib
set_option maxHeartbeats 800000

namespace B0210

open Real

/-- The spectral zeta function `ζ_D(s) = (p-1)/(p^{α s}-p)` evaluated at `s = -m`. -/
noncomputable def zetaD (p α : ℝ) (m : ℕ) : ℝ :=
  (p - 1) / (p ^ (α * (-(m : ℝ))) - p)

lemma rpow_eq_one_iff_of_pos_ne_one (p : ℝ) (hp : 0 < p) (hp1 : p ≠ 1) (x : ℝ) :
    p ^ x = 1 ↔ x = 0 := by
  rw [Real.rpow_def_of_pos hp, Real.exp_eq_one_iff, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (Real.log_ne_zero_of_pos_of_ne_one hp hp1)
    · exact h
  · intro h
    exact Or.inr h

lemma coeff_identity (p α : ℝ) (hp : 0 < p) (hp1 : p ≠ 1) (hα : 0 < α)
    (m : ℕ) (hm : 1 ≤ m) :
    ((-1 : ℝ) ^ m / (Nat.factorial m : ℝ)) * zetaD p α m
      = (1 - p⁻¹) * ((-1 : ℝ) ^ (m - 1) / (Nat.factorial m : ℝ) /
          (1 - p ^ (-(1 + α * (m : ℝ))))) := by
  unfold zetaD
  have hpne : p ≠ 0 := ne_of_gt hp
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < 1 + α * (m : ℝ) := by nlinarith
  have hαm_ne : α * (m : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hα) (ne_of_gt hmpos)
  have h1 : p ^ (α * (-(m : ℝ))) = (p ^ (α * (m : ℝ)))⁻¹ := by
    rw [← Real.rpow_neg (le_of_lt hp) (α * (m : ℝ))]
    ring_nf
  have h2 : p ^ (-(1 + α * (m : ℝ))) = (p * p ^ (α * (m : ℝ)))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hp) (1 + α * (m : ℝ))]
    rw [Real.rpow_add hp 1 (α * (m : ℝ)), Real.rpow_one]
  have hPpos : 0 < p ^ (α * (m : ℝ)) := Real.rpow_pos_of_pos hp _
  have hPne : p ^ (α * (m : ℝ)) ≠ 0 := ne_of_gt hPpos
  have hden1 : (p ^ (α * (m : ℝ)))⁻¹ - p ≠ 0 := by
    intro hzero
    have heq : (p ^ (α * (m : ℝ)))⁻¹ = p := by linarith
    have hpm : p * p ^ (α * (m : ℝ)) = 1 := by
      have := congrArg (fun t => t * p ^ (α * (m : ℝ))) heq
      rw [inv_mul_cancel₀ hPne] at this
      exact this.symm
    have hp1m : p ^ (1 + α * (m : ℝ)) = 1 := by
      rw [Real.rpow_add hp 1 (α * (m : ℝ)), Real.rpow_one]
      exact hpm
    have := (rpow_eq_one_iff_of_pos_ne_one p hp hp1 (1 + α * (m : ℝ))).mp hp1m
    linarith
  have hden2 : 1 - (p * p ^ (α * (m : ℝ)))⁻¹ ≠ 0 := by
    intro hzero
    have heq : (p * p ^ (α * (m : ℝ)))⁻¹ = 1 := by linarith
    have hpm : p * p ^ (α * (m : ℝ)) = 1 := by
      have := congrArg (fun t => t⁻¹) heq
      simpa using this
    have hp1m : p ^ (1 + α * (m : ℝ)) = 1 := by
      rw [Real.rpow_add hp 1 (α * (m : ℝ)), Real.rpow_one]
      exact hpm
    have := (rpow_eq_one_iff_of_pos_ne_one p hp hp1 (1 + α * (m : ℝ))).mp hp1m
    linarith
  have hsign : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
    have hpow := pow_succ (-1 : ℝ) (m - 1)
    rw [show m - 1 + 1 = m by omega] at hpow
    rw [hpow]
    ring
  have hfact : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  rw [h1, h2, hsign]
  field_simp [hpne, hfact, hPne, hden1, hden2]
  rw [show p * p ^ (α * (m : ℝ)) - 1 = -(1 - p * p ^ (α * (m : ℝ))) by ring]
  rw [one_div_neg_eq_neg_one_div]

end B0210

/-! ## Axiom audit -/
#print axioms B0210.coeff_identity
