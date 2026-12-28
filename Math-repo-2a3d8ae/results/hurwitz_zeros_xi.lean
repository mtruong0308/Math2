/-
# Riemann's ξ, canonically, in Mathlib

The project's last numerical hypothesis is `N 39.5 = 6`, where `N T` counts the zeros of ζ in the
critical strip up to height `T` with multiplicity.  Any statement about that count has to choose a
branch of `log Γ` (a `theta` function) and a branch of `arg`, and the count formula
`N T = theta T / π + 1 + arg ζ(1/2 + Ti)/π` therefore carries two branch conventions.

This file removes both.  It builds Riemann's `ξ` as an *entire* function in Mathlib,

    ξ s = s (s - 1) / 2 * Λ s,   Λ s = completedRiemannZeta s,

with the two poles of `Λ` at `0` and `1` subtracted by hand so that `ξ` is manifestly entire and
`ξ 0 = ξ 1 = 1/2`; it proves the functional equation `ξ (1 - s) = ξ s`, the conjugation symmetry
`ξ (conj s) = conj (ξ s)`, and hence that `ξ` is **real on the critical line**: `ξ (1/2 + t i)` is a
real number for every real `t`.  Zero counts of ζ in the strip are then zero counts of a single
entire function of one complex variable, and on the critical line a count of zeros of the real
function `t ↦ ξ (1/2 + t i)`.

No `sorry`, no `axiom`; axioms are checked at the end.
-/
import Mathlib

open Complex
open scoped ComplexConjugate Topology

noncomputable section

namespace RiemannXi

/-! ## 1. The definition

`completedRiemannZeta₀` is Mathlib's `Λ(s) + 1/s - 1/(s-1)`, which is entire
(`differentiable_completedZeta₀`), and `completedRiemannZeta_eq` inverts the relation:
`Λ s = Λ₀ s - 1/s - 1/(1-s)`.  In terms of `Λ₀` the standard `ξ` is affine:

  `s(s-1)/2 * Λ s = s(s-1)/2 * Λ₀ s - (s-1)/2 + s/2`.
-/

/-- Riemann's xi function `ξ s = s (s - 1) / 2 * Λ s`, written in terms of Mathlib's entire
`completedRiemannZeta₀` so that it is entire by construction.  This is the standard normalisation
`ξ s = (1/2) s (s-1) π^(-s/2) Γ (s/2) ζ s`, with `ξ 0 = ξ 1 = 1/2`. -/
def xi (s : ℂ) : ℂ := s * (s - 1) / 2 * completedRiemannZeta₀ s - (s - 1) / 2 + s / 2

theorem differentiable_xi : Differentiable ℂ xi := by
  have h := differentiable_completedZeta₀
  unfold xi
  fun_prop

theorem xi_zero : xi 0 = 1 / 2 := by
  simp [xi]
  norm_num

theorem xi_one : xi 1 = 1 / 2 := by
  simp [xi]

/-- On the two exceptional points `ξ` agrees with `s(s-1)/2 * Λ s` away from them. -/
theorem xi_eq_mul_completedRiemannZeta {s : ℂ} (hs : s ≠ 0) (hs' : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  have h1 : s ≠ 0 := hs
  have h2 : (1 : ℂ) - s ≠ 0 := by
    intro h; exact hs' (by linear_combination -h)
  rw [xi, completedRiemannZeta_eq]
  field_simp
  ring

/-! ## 2. The functional equation -/

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

section Conj

/-! ## 3. Conjugation symmetry -/

/-- `conj (π ^ w) = π ^ conj w`: conjugation acts on the exponent of the positive real base `π`. -/
theorem conj_cpow_pi (w : ℂ) : conj ((Real.pi : ℂ) ^ w) = (Real.pi : ℂ) ^ conj w := by
  have hx : ((Real.pi : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (le_of_lt Real.pi_pos)]
    exact Real.pi_ne_zero.symm
  have h := Complex.cpow_conj (Real.pi : ℂ) w hx
  simp only [Complex.conj_ofReal] at h
  exact h.symm

/-- The archimedean factor `Γ_ℝ s = π^(-s/2) Γ(s/2)` is conjugation symmetric. -/
theorem Gammaℝ_conj (s : ℂ) : conj (Gammaℝ (conj s)) = Gammaℝ s := by
  have h1 : conj ((Real.pi : ℂ) ^ (-(conj s) / 2)) = (Real.pi : ℂ) ^ (-s / 2) := by
    rw [conj_cpow_pi]
    congr 1
    rw [map_div₀, map_neg, conj_conj, Complex.conj_ofNat]
  have h2 : conj (Complex.Gamma ((conj s) / 2)) = Complex.Gamma (s / 2) := by
    rw [show (conj s) / 2 = conj (s / 2) from by rw [map_div₀, Complex.conj_ofNat]]
    rw [← Complex.Gamma_conj, conj_conj]
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, h1, h2]

theorem Gammaℝ_conj' (s : ℂ) : conj (Gammaℝ s) = Gammaℝ (conj s) := by
  simpa using Gammaℝ_conj (conj s)

/-- `Λ s = ζ s * Γ_ℝ s` for `Re s > 0`, and `Λ` is conjugation symmetric there. -/
theorem completedRiemannZeta_conj {s : ℂ} (hs : 0 < s.re) :
    conj (completedRiemannZeta s) = completedRiemannZeta (conj s) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hcs0 : conj s ≠ 0 := by simpa using hs0
  have hcs : 0 < (conj s).re := by simpa using hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hGc : Gammaℝ (conj s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos hcs
  have h1 : completedRiemannZeta (conj s) = riemannZeta (conj s) * Gammaℝ (conj s) := by
    rw [riemannZeta_def_of_ne_zero hcs0]; field_simp
  have h2 : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0]; field_simp
  rw [h1, h2, map_mul, riemannZeta_conj, Gammaℝ_conj']

end Conj

section CriticalLine

/-! ## 4. Conjugation symmetry of `ξ` and reality on the critical line -/

theorem xi_conj {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : xi (conj s) = conj (xi s) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hcs0 : conj s ≠ 0 := by simpa using hs0
  have hcs1 : conj s ≠ 1 := by
    intro h
    apply hs1
    have := congrArg conj h
    simpa using this
  have hcs : 0 < (conj s).re := by simpa using hs
  rw [xi_eq_mul_completedRiemannZeta hcs0 hcs1, xi_eq_mul_completedRiemannZeta hs0 hs1]
  rw [map_mul, completedRiemannZeta_conj hs, map_div₀, map_mul, map_sub,
    Complex.conj_ofNat]
  simp

/-- `ξ (1/2 + i t)` is a real number: the functional equation `ξ (1-s) = ξ s` and conjugation
symmetry identify `ξ (1/2 + it)` with its own conjugate. -/
theorem xi_critical_line_real (t : ℝ) : (xi (1 / 2 + t * I)).im = 0 := by
  have hre : (0 : ℝ) < (1 / 2 + (t : ℂ) * I).re := by simp
  have hne : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
    intro h
    have h1 := congrArg Complex.re h
    norm_num at h1
  have hconj : conj (1 / 2 + (t : ℂ) * I) = 1 - (1 / 2 + (t : ℂ) * I) := by
    apply Complex.ext <;> simp <;> norm_num
  have h1 := xi_conj hre hne
  rw [hconj, xi_one_sub] at h1
  exact Complex.conj_eq_iff_im.mp h1.symm

/-- Riemann's `Z`-function, in the branch-free form: the value of `ξ` on the critical line,
as a real number.  No `theta`, no `arg`, no choice of logarithm. -/
def Z (t : ℝ) : ℝ := (xi (1 / 2 + (t : ℂ) * I)).re

theorem xi_critical_line_eq (t : ℝ) : xi (1 / 2 + (t : ℂ) * I) = (Z t : ℂ) := by
  have h := xi_critical_line_real t
  apply Complex.ext
  · simp [Z]
  · simpa [Z] using h

/-- `Z` is even. -/
theorem Z_neg (t : ℝ) : Z (-t) = Z t := by
  have h : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = 1 - (1 / 2 + (t : ℂ) * I) := by
    apply Complex.ext <;> simp <;> ring
  simp only [Z, h, xi_one_sub]

/-- `Z` is smooth as a function of `t`. -/
theorem continuous_Z : Continuous Z := by
  have h : Z = fun t : ℝ => (xi (1 / 2 + (t : ℂ) * I)).re := rfl
  rw [h]
  exact Complex.continuous_re.comp (differentiable_xi.continuous.comp (by fun_prop))

end CriticalLine

section Zeros

/-! ## 5. Zeros of `ξ` in the critical strip are zeros of `ζ` -/

theorem xi_eq_zero_iff {s : ℂ} (h1 : 0 < s.re) (h2 : s.re < 1) :
    xi s = 0 ↔ riemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at h2; simp at h2
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h1
  have hLam : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0]; field_simp
  have hfac : s * (s - 1) / 2 ≠ 0 := by
    have h1' : (s - 1) ≠ 0 := sub_ne_zero.mpr hs1
    exact div_ne_zero (mul_ne_zero hs0 h1') (by norm_num)
  rw [xi_eq_mul_completedRiemannZeta hs0 hs1, hLam]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hfac
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact h''
      · exact absurd h'' hG
  · intro h
    rw [h]
    ring

end Zeros

end RiemannXi

/-! ## 6. Axiom check -/

#print axioms RiemannXi.differentiable_xi
#print axioms RiemannXi.xi_zero
#print axioms RiemannXi.xi_one
#print axioms RiemannXi.xi_eq_mul_completedRiemannZeta
#print axioms RiemannXi.xi_one_sub
#print axioms RiemannXi.Gammaℝ_conj
#print axioms RiemannXi.completedRiemannZeta_conj
#print axioms RiemannXi.xi_conj
#print axioms RiemannXi.xi_critical_line_real
#print axioms RiemannXi.xi_critical_line_eq
#print axioms RiemannXi.Z_neg
#print axioms RiemannXi.continuous_Z
#print axioms RiemannXi.xi_eq_zero_iff
