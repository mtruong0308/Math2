/-
# The Hurwitz ladder `2πik/log 2` is disjoint from the zeros of `ζ`

At `a = 1/2` the Hurwitz zeta factorises as
`ζ(s, 1/2) = (2^s - 1) * ζ(s)`  (`HurwitzReflection.hurwitzZeta_half_of_ne_one` in
`results/hurwitz_zeros_stability.lean`), so the zero set of `ζ(·,1/2)` in the window is the
union of the zeros of `ζ` with the *ladder* `{2πik/log 2}`.  Counting requires the two parts to
be disjoint, i.e. that `ζ` does not vanish at a ladder point.

The ladder points are purely imaginary, so the key lemma is:

  `riemannZeta_ne_zero_of_re_eq_zero : s.re = 0 → s ≠ 0 → riemannZeta s ≠ 0`

(and in particular `ζ(it) ≠ 0` for real `t ≠ 0`, `ζ(0) = -1/2` being the missing point).

Proof.  Put `y = 1 - s`, so `y.re = 1`.  The functional equation
`riemannZeta_one_sub` gives

  `ζ(s) = 2 * (2π)^(-y) * Γ(y) * cos(π y / 2) * ζ(y)`.

Here `2 * (2π)^(-y) ≠ 0`, `Γ(y) ≠ 0` because `y.re = 1 > 0`
(`Complex.Gamma_ne_zero_of_re_pos`) and `ζ(y) ≠ 0` because `y.re = 1 ≥ 1`
(Mathlib's `riemannZeta_ne_zero_of_one_le_re`, proved from the `3-4-1` inequality and the
Euler product — this is the *closed* half-plane statement, not just `re > 1`).  Hence
`ζ(s) = 0` forces `cos (π y / 2) = 0`, so `π y / 2 = (2k+1)π/2`, i.e. `y = 2k+1` and
`s = -2k`.  If `s.re = 0` then `k = 0` and `s = 0`, excluded.

No `sorry`, no `axiom`.  `#print axioms` at the end.
-/
import Mathlib

open Complex

namespace ZetaImaginaryAxis

/-! ## The imaginary axis is zero-free -/

/-- If `s` is purely imaginary and nonzero, then `ζ s ≠ 0`.
(`ζ(0) = -1/2 ≠ 0` covers the missing point `s = 0`.) -/
theorem riemannZeta_ne_zero_of_re_eq_zero {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) :
    riemannZeta s ≠ 0 := by
  -- `y = 1 - s` has real part `1`.
  set y : ℂ := 1 - s with hy
  have hyre : y.re = 1 := by rw [hy]; simp [hs]
  have h1y : (1 : ℂ) - y = s := by rw [hy]; ring
  -- the two side conditions of the functional equation
  have hs1 : ∀ n : ℕ, y ≠ -(n : ℂ) := by
    intro n h
    have h' : y.re = (-(n : ℂ)).re := by rw [h]
    rw [hyre] at h'
    simp only [Complex.neg_re, Complex.natCast_re] at h'
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hs1' : y ≠ 1 := by
    intro h
    apply hs0
    have h2 : (1 : ℂ) - s = 1 := by rw [← hy]; exact h
    have h3 : (1 : ℂ) - s = 1 - 0 := by simpa using h2
    exact sub_right_inj.mp h3
  intro hz
  have hfe := riemannZeta_one_sub (s := y) hs1 hs1'
  rw [h1y, hz] at hfe
  -- `hfe : 0 = 2 * (2π)^(-y) * Γ y * cos (π y / 2) * ζ y`
  have hπ0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hπ0
  have hpow : (2 * (Real.pi : ℂ)) ^ (-y) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2π]
    exact Complex.exp_ne_zero _
  have hΓ : Complex.Gamma y ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [hyre]; norm_num)
  have hζ : riemannZeta y ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hyre])
  have hA : (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-y) * Complex.Gamma y ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpow) hΓ
  have hcos : Complex.cos ((Real.pi : ℂ) * y / 2) = 0 := by
    have h := hfe.symm
    rcases mul_eq_zero.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hA
      · exact h2
    · exact absurd h1 hζ
  -- hence `y = 2k+1` and `s = -2k` is real
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hyk : y = 2 * (k : ℂ) + 1 := by
    have h4 : (Real.pi : ℂ) * y = (2 * (k : ℂ) + 1) * (Real.pi : ℂ) := by
      have h5 := congrArg (fun z : ℂ => 2 * z) hk
      rw [show (2:ℂ) * ((Real.pi : ℂ) * y / 2) = (Real.pi : ℂ) * y by ring] at h5
      rw [show (2:ℂ) * ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2)
        = (2 * (k : ℂ) + 1) * (Real.pi : ℂ) by ring] at h5
      exact h5
    rw [mul_comm (2 * (k : ℂ) + 1) (Real.pi : ℂ)] at h4
    exact mul_left_cancel₀ hπ0 h4
  have hs_eq : s = -(2 * (k : ℂ)) := by
    have h4 : s = 1 - (2 * (k : ℂ) + 1) := by rw [← h1y, hyk]
    rw [h4]; ring
  have hk0 : k = 0 := by
    have h6 := congrArg Complex.re hs_eq
    rw [hs] at h6
    have h5 : (0:ℝ) = -(2 * (k : ℝ)) := by simpa using h6
    have h7 : (k : ℝ) = 0 := by linarith
    exact_mod_cast h7
  rw [hk0] at hs_eq
  simp at hs_eq
  exact hs0 hs_eq

/-- **The whole imaginary axis is zero-free**, the origin included: `s.re = 0 → ζ s ≠ 0`.
(`ζ(0) = -1/2`.) -/
theorem riemannZeta_ne_zero_of_re_eq_zero' {s : ℂ} (hs : s.re = 0) : riemannZeta s ≠ 0 := by
  rcases eq_or_ne s 0 with rfl | h
  · rw [riemannZeta_zero]; norm_num
  · exact riemannZeta_ne_zero_of_re_eq_zero hs h

/-- **The imaginary axis is zero-free**: `ζ(t·I) ≠ 0` for every real `t ≠ 0`. -/
theorem riemannZeta_mul_I_ne_zero (t : ℝ) (ht : t ≠ 0) : riemannZeta (t * I) ≠ 0 := by
  refine riemannZeta_ne_zero_of_re_eq_zero ?_ ?_
  · simp
  · simpa using ht

/-! ## The Hurwitz ladder `2πik/log 2` -/

/-- The ladder points of the Hurwitz zeta at `a = 1/2`: `2πik/log 2`, `k ∈ ℤ`. -/
noncomputable def ladderPoint (k : ℤ) : ℂ := 2 * (Real.pi : ℂ) * (k : ℂ) * I / (Real.log 2 : ℂ)

lemma ladderPoint_eq_mul_I (k : ℤ) :
    ladderPoint k = ((2 * Real.pi * (k : ℝ) / Real.log 2 : ℝ) : ℂ) * I := by
  simp only [ladderPoint]
  push_cast
  ring

lemma ladderPoint_ne_zero {k : ℤ} (hk : k ≠ 0) : ladderPoint k ≠ 0 := by
  rw [ladderPoint_eq_mul_I]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have ht : 2 * Real.pi * (k : ℝ) / Real.log 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) hk') hlog
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero

/-- **The ladder points are not zeros of `ζ`**: `ζ(2πik/log 2) ≠ 0` for `k ≠ 0`.
This is what makes the ladder disjoint from the zeros of `ζ`, i.e. what makes the two parts of
the zero set of `ζ(·,1/2)` in the window separately countable. -/
theorem riemannZeta_ladderPoint_ne_zero (k : ℤ) (hk : k ≠ 0) :
    riemannZeta (ladderPoint k) ≠ 0 := by
  rw [ladderPoint_eq_mul_I]
  refine riemannZeta_mul_I_ne_zero _ ?_
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) hk') hlog

#print axioms riemannZeta_ne_zero_of_re_eq_zero
#print axioms riemannZeta_ne_zero_of_re_eq_zero'
#print axioms riemannZeta_mul_I_ne_zero
#print axioms riemannZeta_ladderPoint_ne_zero

end ZetaImaginaryAxis
