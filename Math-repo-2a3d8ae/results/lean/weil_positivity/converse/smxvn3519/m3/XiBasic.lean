import Mathlib
import ZeroStructure

open Real MeasureTheory Filter Complex
open scoped Topology

open Classical

namespace XiBasic

/-! ## The entire xi function -/

/-- The completed xi function, written with `completedRiemannZeta₀` so that it is entire
without junk values at `0` and `1`:
`ξ(s) = (1/2) * (s * (s - 1) * Λ₀(s) + 1)` where `Λ₀ = completedRiemannZeta₀`. -/
noncomputable def xi (s : ℂ) : ℂ :=
  (1 / 2) * (s * (s - 1) * completedRiemannZeta₀ s + 1)

lemma xi_zero : xi 0 = 1 / 2 := by
  simp [xi]

lemma xi_one : xi 1 = 1 / 2 := by
  simp [xi]

lemma differentiable_xi : Differentiable ℂ xi := by
  unfold xi
  have h := differentiable_completedZeta₀
  fun_prop

lemma analyticOnNhd_xi : AnalyticOnNhd ℂ xi univ :=
  fun z _ => differentiable_xi.analyticAt z

/-- Away from `0` and `1`, `ξ(s) = (1/2) s (s-1) Λ(s)` with `Λ = completedRiemannZeta`. -/
lemma xi_eq_mul_completedRiemannZeta {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = (1 / 2) * (s * (s - 1) * completedRiemannZeta s) := by
  unfold xi
  rw [completedRiemannZeta_eq s]
  field_simp [h0, h1]
  ring

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub s]
  ring_nf

/-- Away from `0` and `1`, `ξ(s) = (1/2) s (s-1) Γℝ(s) ζ(s)`. -/
lemma xi_eq_mul_GammaR_zeta {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hpos : 0 < s.re) :
    xi s = (1 / 2) * (s * (s - 1) * (Gammaℝ s * riemannZeta s)) := by
  rw [xi_eq_mul_completedRiemannZeta h0 h1]
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
  have hζ : riemannZeta s = completedRiemannZeta s / Gammaℝ s := riemannZeta_def_of_ne_zero h0
  rw [hζ]
  field_simp [hG]

/-- `ξ` vanishes exactly at the zeros of `ζ` in the open critical strip. -/
theorem xi_eq_zero_iff {ρ : ℂ} :
    xi ρ = 0 ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · intro hxi
    have hρ0 : ρ ≠ 0 := by
      rintro rfl; simp [xi_zero] at hxi
    have hρ1 : ρ ≠ 1 := by
      rintro rfl; simp [xi_one] at hxi
    have hcomp : completedRiemannZeta ρ = 0 := by
      rw [xi_eq_mul_completedRiemannZeta hρ0 hρ1] at hxi
      have h3 : (ρ * (ρ - 1)) * completedRiemannZeta ρ = 0 := by
        rcases mul_eq_zero.mp hxi with h | h
        · norm_num at h
        · exact h
      rcases mul_eq_zero.mp h3 with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hρ0
        · exact absurd (sub_eq_zero.mp h') hρ1
      · exact h
    have hzeta : riemannZeta ρ = 0 := by
      rw [riemannZeta_def_of_ne_zero hρ0, hcomp, zero_div]
    rcases ZetaZeroStructure.zeta_eq_zero_imp_trivial_or_strip ρ hzeta with hn | hstrip
    · exfalso
      obtain ⟨n, rfl⟩ := hn
      -- `xi (1 - (-2*(n+1))) = xi (-2*(n+1)) = 0` by symmetry, but `1 - (-2(n+1)) > 1`
      set w : ℂ := 1 - (-2 * ((n : ℂ) + 1)) with hwdef
      have hsymm : xi w = 0 := by
        rw [xi_one_sub]; simpa using hxi
      have hwre : w.re = 1 + 2 * ((n : ℝ) + 1) := by
        simp [hwdef]
      have hw0 : w ≠ 0 := by
        intro h
        rw [h] at hwre
        simp at hwre
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hw1 : w ≠ 1 := by
        intro h
        rw [h] at hwre
        simp at hwre
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hwrepos : 0 < w.re := by
        rw [hwre]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hG : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos hwrepos
      have hz : riemannZeta w ≠ 0 := by
        apply riemannZeta_ne_zero_of_one_le_re
        rw [hwre]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      rw [xi_eq_mul_completedRiemannZeta hw0 hw1] at hsymm
      have hcompw : completedRiemannZeta w = 0 := by
        have h3 : (w * (w - 1)) * completedRiemannZeta w = 0 := by
          rcases mul_eq_zero.mp hsymm with h | h
          · norm_num at h
          · exact h
        rcases mul_eq_zero.mp h3 with h | h
        · rcases mul_eq_zero.mp h with h' | h'
          · exact absurd h' hw0
          · exact absurd (sub_eq_zero.mp h') hw1
        · exact h
      have hζw : riemannZeta w = completedRiemannZeta w / Gammaℝ w := riemannZeta_def_of_ne_zero hw0
      rw [hζw, hcompw, zero_div] at hz
      exact hz rfl
    · exact ⟨hzeta, hstrip.1, hstrip.2⟩
  · rintro ⟨hzeta, hpos, hlt⟩
    have hρ0 : ρ ≠ 0 := by
      intro h; rw [h] at hpos; simp at hpos
    have hρ1 : ρ ≠ 1 := by
      intro h; rw [h] at hlt; simp at hlt
    have hG : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
    have hcomp : completedRiemannZeta ρ = 0 := by
      have hζ : riemannZeta ρ = completedRiemannZeta ρ / Gammaℝ ρ := riemannZeta_def_of_ne_zero hρ0
      rw [hζ] at hzeta
      exact (div_eq_zero_iff.mp hzeta).resolve_right hG
    rw [xi_eq_mul_completedRiemannZeta hρ0 hρ1, hcomp]
    ring

end XiBasic
