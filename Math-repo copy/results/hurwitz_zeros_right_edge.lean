/-
  First proved values-of-ζ facts for the contour route.
  Swarm `smxihvm9k`, member m3, direction d5.

  No numerical input, no axiom, no sorry: everything is derived from Mathlib's
  Dirichlet-series representation `zeta_eq_tsum_one_div_nat_add_one_cpow`
  (valid on `1 < re s`) plus the p-series test and `∑ n⁻² = π²/6`.

  Main results (all unconditional):
  * `norm_riemannZeta_sub_one_le`      : `2 ≤ re s → ‖ζ s - 1‖ ≤ π²/6 - 1`
  * `norm_riemannZeta_sub_one_lt_one`  : `2 ≤ re s → ‖ζ s - 1‖ < 1`
  * `norm_riemannZeta_le`, `norm_riemannZeta_ge`
  * `riemannZeta_re_pos_of_two_le_re`, `riemannZeta_ne_zero_of_two_le_re`
  * `rightEdge_ne_zero`: `ζ` is nonzero on the whole right edge
    `{2 + iy | y : ℝ}` of the rectangle `[-1,2] × [0,39.5]`.
-/
import Mathlib

open Complex

namespace ZetaRightEdge

/-! ### The `p = 2` tail of the p-series from `n = 2` on

`∑_{n≥0} 1/(n+2)² = π²/6 - 1`, the exact value for the tail bound. -/
theorem tsum_one_div_nat_add_two_sq :
    (∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
  have hsum : (∑ i ∈ Finset.range 2, 1 / ((i : ℝ)) ^ 2) = 1 := by
    norm_num [Finset.sum_range_succ]
  have hmain : HasSum (fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ)) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    refine (hasSum_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℝ)) ^ 2) 2).mpr ?_
    rw [hsum]
    simpa using hasSum_zeta_two
  have hfun : (fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ)) ^ 2)
      = fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2 := by
    funext n
    norm_num [Nat.cast_add]
  rw [hfun] at hmain
  exact hmain.tsum_eq

/-! ### The main estimate -/

/-- **`ζ` is within `π²/6 - 1` of `1` on the half-plane `re s ≥ 2`.**

Proof: on `re s > 1` the Dirichlet series converges, `ζ s = 1 + ∑_{n≥2} n^{-s}`;
the triangle inequality and `‖n^{-s}‖ = n^{-re s} ≤ n^{-2}` give the bound, and the
`n ≥ 2` part of `∑ n^{-2}` is exactly `π²/6 - 1`. -/
theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have h1 : 1 < s.re := by linarith
  set g : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 2) ^ s with hg
  -- the Dirichlet series, with the `n = 1` term split off
  have hζ : riemannZeta s = 1 + ∑' n : ℕ, g n := by
    have hsumm : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
      have hbase : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ)) ^ s) :=
        (Complex.summable_one_div_nat_cpow (p := s)).mpr h1
      have hshift : Summable (fun n : ℕ => (1 : ℂ) / (((n + 1 : ℕ) : ℂ)) ^ s) :=
        (summable_nat_add_iff 1).mpr hbase
      simpa only [Nat.cast_add, Nat.cast_one] using hshift
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1, hsumm.tsum_eq_zero_add]
    have h0 : (1 : ℂ) / ((↑(0 : ℕ) : ℂ) + 1) ^ s = 1 := by
      simp
    rw [h0]
    have hfun : (fun b : ℕ => (1 : ℂ) / (((b + 1 : ℕ) : ℂ) + 1) ^ s) = g := by
      funext n
      simp only [hg]
      have hbase : (((n + 1 : ℕ) : ℂ) + 1) = ((n : ℂ) + 2) := by push_cast; ring
      rw [hbase]
    rw [hfun]
  -- termwise norm
  have hnorm_term : ∀ n : ℕ, ‖g n‖ = 1 / ((n : ℝ) + 2) ^ s.re := by
    intro n
    have hcast : ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    simp only [hg, hcast, norm_div, norm_one,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  -- summability of the two comparison series
  have hsumm2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) ^ 2) := by
    have h := (summable_nat_add_iff 2 (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ)) ^ 2)).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
    have hfun : (fun n : ℕ => (1 : ℝ) / (((n + 2 : ℕ) : ℝ)) ^ 2)
        = fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2 := by
      funext n
      norm_num [Nat.cast_add]
    rwa [hfun] at h
  have hsumm_s : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) ^ s.re) := by
    have h := (summable_nat_add_iff 2 (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ)) ^ s.re)).mpr
      (Real.summable_one_div_nat_rpow.mpr h1)
    have hfun : (fun n : ℕ => (1 : ℝ) / (((n + 2 : ℕ) : ℝ)) ^ s.re)
        = fun n : ℕ => 1 / ((n : ℝ) + 2) ^ s.re := by
      funext n
      norm_num [Nat.cast_add]
    rwa [hfun] at h
  have hsumm_norm : Summable (fun n : ℕ => ‖g n‖) := by
    simpa only [hnorm_term] using hsumm_s
  -- the termwise comparison `n^{-re s} ≤ n^{-2}`
  have hcmp : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ^ s.re ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hx : (1 : ℝ) < (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have hle : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + 2) ^ s.re := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_left_iff hx).mpr hs
    exact one_div_le_one_div_of_le (pow_pos hpos 2) hle
  calc ‖riemannZeta s - 1‖ = ‖∑' n : ℕ, g n‖ := by rw [hζ, add_sub_cancel_left]
    _ ≤ ∑' n : ℕ, ‖g n‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ = ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ s.re := by simp only [hnorm_term]
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 :=
        Summable.tsum_le_tsum hcmp hsumm_s hsumm2
    _ = Real.pi ^ 2 / 6 - 1 := tsum_one_div_nat_add_two_sq

/-- **The constant `π²/6 - 1` is optimal**: it is attained at `s = 2`, so no smaller constant
can hold on the half-plane `re s ≥ 2`. -/
theorem norm_riemannZeta_sub_one_eq_at_two :
    ‖riemannZeta 2 - 1‖ = Real.pi ^ 2 / 6 - 1 := by
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpos : Real.pi ^ 2 / 6 - 1 = (Real.pi : ℂ) ^ 2 / 6 - 1 := by norm_num
  rw [riemannZeta_two,
    show ((Real.pi : ℂ) ^ 2 / 6 - 1 : ℂ) = (((Real.pi ^ 2 / 6 - 1 : ℝ)) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  nlinarith

/-- `π²/6 - 1 < 1`, the numerical input of the whole section: `π² < 12`, from `π < 3.15`. -/
theorem pi_sq_div_six_sub_one_lt_one : Real.pi ^ 2 / 6 - 1 < 1 := by
  have hπ := Real.pi_lt_d2
  have hpos := Real.pi_pos
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

/-- **`ζ` maps the half-plane `re s ≥ 2` into the open disc of radius `1` about `1`.** -/
theorem norm_riemannZeta_sub_one_lt_one {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ < 1 :=
  lt_of_le_of_lt (norm_riemannZeta_sub_one_le hs) pi_sq_div_six_sub_one_lt_one

/-- `‖ζ s‖ ≤ π²/6` on `re s ≥ 2`. -/
theorem norm_riemannZeta_le {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ Real.pi ^ 2 / 6 := by
  have h := norm_riemannZeta_sub_one_le hs
  calc ‖riemannZeta s‖ = ‖(riemannZeta s - 1) + 1‖ := by
        rw [show (riemannZeta s - 1) + 1 = riemannZeta s by ring]
    _ ≤ ‖riemannZeta s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ Real.pi ^ 2 / 6 - 1 + 1 := by
        simpa only [norm_one] using add_le_add h le_rfl
    _ = Real.pi ^ 2 / 6 := by ring

/-- `‖ζ s‖ ≥ 2 - π²/6 > 0` on `re s ≥ 2`: an explicit distance from the origin. -/
theorem norm_riemannZeta_ge {s : ℂ} (hs : 2 ≤ s.re) : 2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta s‖ := by
  have h := norm_riemannZeta_sub_one_le hs
  have h1 : (1 : ℝ) ≤ ‖riemannZeta s‖ + ‖riemannZeta s - 1‖ := by
    have := norm_sub_le (riemannZeta s) (riemannZeta s - 1)
    simpa using this
  linarith

/-- `re (ζ s) > 0` on `re s ≥ 2`. -/
theorem riemannZeta_re_pos_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) : 0 < (riemannZeta s).re := by
  have hlt : ‖riemannZeta s - 1‖ < 1 := norm_riemannZeta_sub_one_lt_one hs
  have habs : |(riemannZeta s - 1).re| ≤ ‖riemannZeta s - 1‖ := Complex.abs_re_le_norm _
  have hre : (riemannZeta s).re = (riemannZeta s - 1).re + 1 := by
    simp only [Complex.sub_re, Complex.one_re]
    ring
  have := (abs_le.mp habs).1
  rw [hre]
  linarith

/-- **`ζ` has no zeros on the half-plane `re s ≥ 2`.** -/
theorem riemannZeta_ne_zero_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) : riemannZeta s ≠ 0 := by
  intro h
  have hlt : ‖riemannZeta s - 1‖ < 1 := norm_riemannZeta_sub_one_lt_one hs
  rw [h, zero_sub, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-! ### The right edge of `[-1,2] × [0,39.5]` -/

/-- **The right edge is zero-free**: the `z₂`-side hypothesis of
`RectWinding.rectArgumentPrinciple`. -/
theorem rightEdge_ne_zero (y : ℝ) : riemannZeta ((2 : ℂ) + (y : ℂ) * I) ≠ 0 := by
  refine riemannZeta_ne_zero_of_two_le_re ?_
  simp

/-- `ζ` is continuous on the right edge (it is analytic there: `2 + iy ≠ 1`). -/
theorem continuousOn_riemannZeta_rightEdge :
    ContinuousOn (fun y : ℝ => riemannZeta ((2 : ℂ) + (y : ℂ) * I)) (Set.Icc 0 (79 / 2)) := by
  intro y _
  have hne : ((2 : ℂ) + (y : ℂ) * I) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have h1 : ContinuousAt (fun y : ℝ => (2 : ℂ) + (y : ℂ) * I) y := by fun_prop
  have h2 : ContinuousAt (fun y : ℝ => riemannZeta ((2 : ℂ) + (y : ℂ) * I)) y :=
    ContinuousAt.comp (x := y) (f := fun y : ℝ => (2 : ℂ) + (y : ℂ) * I) (g := riemannZeta)
      (differentiableAt_riemannZeta hne).continuousAt h1
  exact ContinuousAt.continuousWithinAt h2

end ZetaRightEdge

#print axioms ZetaRightEdge.norm_riemannZeta_sub_one_le
#print axioms ZetaRightEdge.norm_riemannZeta_sub_one_lt_one
#print axioms ZetaRightEdge.norm_riemannZeta_sub_one_eq_at_two
#print axioms ZetaRightEdge.riemannZeta_ne_zero_of_two_le_re
#print axioms ZetaRightEdge.rightEdge_ne_zero
#print axioms ZetaRightEdge.continuousOn_riemannZeta_rightEdge
