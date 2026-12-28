/-
# The trivial zeros of `ζ` are **simple** (multiplicity one)

Swarm `smxic509i`, member `m1`, direction `d4` — piece **B** of
`Z 1 = 18`: the multiplicities of the trivial zeros `-2, -4, …, -12`.

The zero *set* `{-2, -4, -6, -8, -10, -12}` is a separate piece (direction `d1`).  Counting the
zeros inside the window with multiplicity, however, needs more: `Z` sums
`(MeromorphicOn.divisor ζ W z).toNat`, and for that sum to equal `6` on the trivial zeros each of
them must have order **exactly** `1`.  This file proves that:

* `meromorphicOrderAt_riemannZeta_neg_two_mul_nat_add_one (n : ℕ)` :
  `meromorphicOrderAt riemannZeta (-2 * (n + 1)) = 1`  (all `n`, not just those in the window);
* `riemannZeta_neg_two_mul_nat_add_one` (Mathlib) gives `ζ (-2 * (n+1)) = 0`, so each of these is
  a zero of order exactly one;
* consequently the divisor of `ζ` on the window `W` takes the value `1` at `-2, -4, …, -12`, and
  the trivial part of the count is `6`
  (`divisor_riemannZeta_trivialZero`, `sum_toNat_divisor_trivialZeros_eq_six`).

Everything is reduced to the functional equation `riemannZeta_one_sub`:

  `ζ(σ) = 2 * (2π) ^ (-(1 - σ)) * Γ (1 - σ) * cos (π (1 - σ) / 2) * ζ (1 - σ)`

valid for `Re σ < 0`.  There `(2π)^(-(1-σ))`, `Γ (1-σ)` and `ζ (1-σ)` are analytic and non-zero
at `σ`, while `cos (π (1-σ)/2)` has a *simple* zero exactly at the points `σ = -2, -4, -6, …`
(`π(1-σ)/2` is then an odd multiple of `π/2`, where the derivative `-sin` is `±1 ≠ 0`).  Hence the
order of `ζ` there is `1`.

No `sorry`, no `admit`, no new `axiom`.
-/
import Mathlib

open Complex Filter Topology Set

namespace ZetaTrivialZeros

/-! ## 0. Elementary facts -/

lemma two_pi_ne_zero : (2 * (Real.pi : ℂ)) ≠ 0 := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero two_ne_zero hp

/-- `(2π)^(-(1-σ))` is never zero. -/
lemma two_pi_cpow_ne_zero (σ : ℂ) : (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl two_pi_ne_zero)

/-! ## 1. Analyticity of the three non-vanishing factors, near `↑x` with `x < 0` -/

lemma cpow_analytic (x : ℝ) :
    AnalyticAt ℂ (fun σ : ℂ => (2 * (Real.pi : ℂ)) ^ (-(1 - σ))) ((x : ℝ) : ℂ) := by
  have hfun : (fun σ : ℂ => (2 * (Real.pi : ℂ)) ^ (-(1 - σ)))
      = fun σ : ℂ => cexp (log (2 * (Real.pi : ℂ)) * (-(1 - σ))) := by
    funext σ
    rw [Complex.cpow_def_of_ne_zero two_pi_ne_zero]
  rw [hfun]
  fun_prop

/-- The set of points with negative real part is a neighbourhood of `↑x` when `x < 0`. -/
lemma eventually_re_neg {x : ℝ} (hx : x < 0) :
    ∀ᶠ σ : ℂ in 𝓝 ((x : ℝ) : ℂ), σ.re < 0 :=
  IsOpen.mem_nhds (isOpen_lt continuous_re continuous_const) (by simpa using hx)

lemma gamma_analytic (x : ℝ) (hx : x < 0) :
    AnalyticAt ℂ (fun σ : ℂ => Gamma (1 - σ)) ((x : ℝ) : ℂ) := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_re_neg hx] with σ hσ
  have hcond : ∀ m : ℕ, (1 - σ : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have hr : (1 - σ).re = 1 - σ.re := by simp
    have h2 : (1 - σ).re = -((m : ℝ)) := by rw [h]; simp
    linarith
  exact (Complex.differentiableAt_Gamma (1 - σ) hcond).comp σ (by fun_prop)

lemma gamma_ne_zero_of_re_neg {σ : ℂ} (hσ : σ.re < 0) : Gamma (1 - σ) ≠ 0 := by
  refine Complex.Gamma_ne_zero ?_
  intro m h
  have hr : (1 - σ).re = 1 - σ.re := by simp
  have h2 : (1 - σ).re = -((m : ℝ)) := by rw [h]; simp
  linarith

lemma zeta_analytic (x : ℝ) (hx : x < 0) :
    AnalyticAt ℂ (fun σ : ℂ => riemannZeta (1 - σ)) ((x : ℝ) : ℂ) := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_re_neg hx] with σ hσ
  have hne : (1 - σ : ℂ) ≠ 1 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
    linarith
  exact (differentiableAt_riemannZeta hne).comp σ (by fun_prop)

lemma zeta_ne_zero_of_re_neg {σ : ℂ} (hσ : σ.re < 0) : riemannZeta (1 - σ) ≠ 0 := by
  refine riemannZeta_ne_zero_of_one_lt_re ?_
  have hr : (1 - σ).re = 1 - σ.re := by simp
  linarith

/-! ## 2. `cos (π (1 - σ) / 2)` has a simple zero at `σ = -2, -4, -6, …` -/

lemma gamma_ne_zero_of_re_nonpos {σ : ℂ} (hσ : σ.re ≤ 0) : Gamma (1 - σ) ≠ 0 := by
  refine Complex.Gamma_ne_zero ?_
  intro m h
  have hr : (1 - σ).re = 1 - σ.re := by simp
  have h2 : (1 - σ).re = -((m : ℝ)) := by rw [h]; simp
  linarith

lemma zeta_ne_zero_of_re_nonpos {σ : ℂ} (hσ : σ.re ≤ 0) : riemannZeta (1 - σ) ≠ 0 := by
  refine riemannZeta_ne_zero_of_one_le_re ?_
  have hr : (1 - σ).re = 1 - σ.re := by simp
  linarith

/-- At `x = -2 (k+1)` the point `π (1-x)/2` is the odd multiple `(2k+3) π / 2` of `π/2`. -/
lemma pi_one_sub_div_two (k : ℕ) :
    (Real.pi : ℂ) * (1 - (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ)) / 2
      = (2 * (k : ℤ) + 3 : ℤ) * (Real.pi : ℂ) / 2 := by
  push_cast
  ring

/-- **`cos (π (1 - σ)/2)` has a simple zero at `σ = -2 (k+1)`.** -/
theorem meromorphicOrderAt_cos_neg_even (k : ℕ) :
    meromorphicOrderAt (fun σ : ℂ => cos ((Real.pi : ℂ) * (1 - σ) / 2))
      (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ) = 1 := by
  set x : ℝ := -2 * ((k : ℝ) + 1) with hxdef
  set θ : ℂ := (Real.pi : ℂ) * (1 - ((x : ℝ) : ℂ)) / 2 with hθdef
  have hstep : meromorphicOrderAt (fun σ : ℂ => cos ((Real.pi : ℂ) * (1 - σ) / 2)) ((x : ℝ) : ℂ)
      = meromorphicOrderAt (fun z : ℂ => cos z) θ := by
    have hg : AnalyticAt ℂ (fun σ : ℂ => (Real.pi : ℂ) * (1 - σ) / 2) ((x : ℝ) : ℂ) := by
      fun_prop
    have hg' : deriv (fun σ : ℂ => (Real.pi : ℂ) * (1 - σ) / 2) ((x : ℝ) : ℂ) ≠ 0 := by
      have h1 : HasDerivAt (fun σ : ℂ => (1 - σ)) (-1) ((x : ℝ) : ℂ) := by
        simpa using (hasDerivAt_id ((x : ℝ) : ℂ)).const_sub (1 : ℂ)
      have h2 : HasDerivAt (fun σ : ℂ => (Real.pi : ℂ) * (1 - σ) / 2)
          ((Real.pi : ℂ) * (-1) / 2) ((x : ℝ) : ℂ) := by
        have := h1.const_mul ((Real.pi : ℂ) / 2)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
      rw [h2.deriv]
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact div_ne_zero (mul_ne_zero hp (by norm_num)) two_ne_zero
    exact meromorphicOrderAt_comp_of_deriv_ne_zero (f := fun z : ℂ => cos z) hg hg'
  rw [hstep]
  have hθ : θ = (2 * (k : ℤ) + 3 : ℤ) * (Real.pi : ℂ) / 2 := by
    rw [hθdef, hxdef]
    exact pi_one_sub_div_two k
  have hcos0 : cos θ = 0 := by
    rw [hθ, Complex.cos_eq_zero_iff]
    exact ⟨(k : ℤ) + 1, by push_cast; ring⟩
  have hderiv : deriv (fun z : ℂ => cos z) θ ≠ 0 := by
    have hd : deriv (fun z : ℂ => cos z) θ = -sin θ := Complex.deriv_cos
    rw [hd]
    intro h
    have hsin : sin θ = 0 := by simpa using h
    have hsq := Complex.sin_sq_add_cos_sq θ
    rw [hsin, hcos0] at hsq
    norm_num at hsq
  have hana : analyticOrderAt (fun z : ℂ => cos z) θ = 1 :=
    AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by fun_prop) hcos0 hderiv
  rw [AnalyticAt.meromorphicOrderAt_eq (by fun_prop : AnalyticAt ℂ (fun z : ℂ => cos z) θ), hana]
  simp

/-! ## 3. The functional equation in the shape used below -/

/-- For `Re σ ≤ 0`, `σ ≠ 0`, the functional equation reads
`ζ(σ) = 2 (2π)^{-(1-σ)} Γ(1-σ) cos (π(1-σ)/2) ζ(1-σ)`. -/
theorem riemannZeta_eq_of_re_nonpos {σ : ℂ} (hσ : σ.re ≤ 0) (h0 : σ ≠ 0) :
    riemannZeta σ = 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * Gamma (1 - σ)
      * cos ((Real.pi : ℂ) * (1 - σ) / 2) * riemannZeta (1 - σ) := by
  have h1 : ∀ m : ℕ, (1 - σ : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have hr : (1 - σ).re = 1 - σ.re := by simp
    have h2 : (1 - σ).re = -((m : ℝ)) := by rw [h]; simp
    linarith
  have h2 : (1 - σ : ℂ) ≠ 1 := by
    intro h
    exact h0 (by linear_combination -h)
  simpa using riemannZeta_one_sub h1 h2

/-- For `Re σ < 0` the functional equation reads
`ζ(σ) = 2 (2π)^{-(1-σ)} Γ(1-σ) cos (π(1-σ)/2) ζ(1-σ)`. -/
theorem riemannZeta_eq_of_re_neg {σ : ℂ} (hσ : σ.re < 0) :
    riemannZeta σ = 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * Gamma (1 - σ)
      * cos ((Real.pi : ℂ) * (1 - σ) / 2) * riemannZeta (1 - σ) := by
  have h0 : σ ≠ 0 := by
    intro h
    rw [h] at hσ
    simp at hσ
  exact riemannZeta_eq_of_re_nonpos hσ.le h0

theorem eventually_riemannZeta_eq {x : ℝ} (hx : x < 0) :
    ∀ᶠ σ : ℂ in 𝓝[≠] ((x : ℝ) : ℂ),
      riemannZeta σ = 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * Gamma (1 - σ)
        * cos ((Real.pi : ℂ) * (1 - σ) / 2) * riemannZeta (1 - σ) := by
  filter_upwards [nhdsWithin_le_nhds (eventually_re_neg hx)] with σ hσ
  exact riemannZeta_eq_of_re_neg hσ

/-! ## 4. The main theorem: the order of `ζ` at `-2 (k+1)` is `1` -/

theorem meromorphicOrderAt_riemannZeta_neg_even (k : ℕ) :
    meromorphicOrderAt riemannZeta (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ) = 1 := by
  set x : ℝ := -2 * ((k : ℝ) + 1) with hxdef
  have hx : x < 0 := by
    rw [hxdef]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  -- replace `ζ` by the right-hand side of the functional equation
  have hcongr : meromorphicOrderAt riemannZeta ((x : ℝ) : ℂ)
      = meromorphicOrderAt (fun σ : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * Gamma (1 - σ)
          * cos ((Real.pi : ℂ) * (1 - σ) / 2) * riemannZeta (1 - σ)) ((x : ℝ) : ℂ) :=
    meromorphicOrderAt_congr (eventually_riemannZeta_eq hx)
  rw [hcongr]
  -- collect the three analytic non-vanishing factors into one
  have hreassoc : ∀ᶠ σ : ℂ in 𝓝[≠] ((x : ℝ) : ℂ),
      (2 * (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * Gamma (1 - σ)
          * cos ((Real.pi : ℂ) * (1 - σ) / 2) * riemannZeta (1 - σ))
        = 2 * ((2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * (Gamma (1 - σ) * riemannZeta (1 - σ)))
          * cos ((Real.pi : ℂ) * (1 - σ) / 2) := by
    filter_upwards with σ
    ring
  rw [meromorphicOrderAt_congr hreassoc]
  have hG : AnalyticAt ℂ
      (fun σ : ℂ => 2 * ((2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * (Gamma (1 - σ) * riemannZeta (1 - σ))))
      ((x : ℝ) : ℂ) :=
    (analyticAt_const (v := (2 : ℂ))).mul
      ((cpow_analytic x).mul ((gamma_analytic x hx).mul (zeta_analytic x hx)))
  have hGne : 2 * ((2 * (Real.pi : ℂ)) ^ (-(1 - ((x : ℝ) : ℂ)))
      * (Gamma (1 - ((x : ℝ) : ℂ)) * riemannZeta (1 - ((x : ℝ) : ℂ)))) ≠ 0 := by
    refine mul_ne_zero two_ne_zero (mul_ne_zero (two_pi_cpow_ne_zero _) (mul_ne_zero ?_ ?_))
    · exact gamma_ne_zero_of_re_neg (σ := ((x : ℝ) : ℂ)) (by simpa using hx)
    · exact zeta_ne_zero_of_re_neg (σ := ((x : ℝ) : ℂ)) (by simpa using hx)
  have hmul : meromorphicOrderAt
      (fun σ : ℂ => 2 * ((2 * (Real.pi : ℂ)) ^ (-(1 - σ))
        * (Gamma (1 - σ) * riemannZeta (1 - σ))) * cos ((Real.pi : ℂ) * (1 - σ) / 2))
      ((x : ℝ) : ℂ) = meromorphicOrderAt (fun σ : ℂ => cos ((Real.pi : ℂ) * (1 - σ) / 2)) ((x : ℝ) : ℂ) :=
    meromorphicOrderAt_mul_of_ne_zero
      (g := fun σ : ℂ => 2 * ((2 * (Real.pi : ℂ)) ^ (-(1 - σ))
        * (Gamma (1 - σ) * riemannZeta (1 - σ))))
      (f := fun σ : ℂ => cos ((Real.pi : ℂ) * (1 - σ) / 2)) hG hGne
  rw [hmul]
  have hcos := meromorphicOrderAt_cos_neg_even k
  rw [← hxdef] at hcos
  exact hcos

/-- Restatement in the form of Mathlib's `riemannZeta_neg_two_mul_nat_add_one`. -/
theorem meromorphicOrderAt_riemannZeta_neg_two_mul_nat_add_one (n : ℕ) :
    meromorphicOrderAt riemannZeta (-2 * (n + 1)) = 1 := by
  have harg : (-2 * (n + 1) : ℂ) = (((-2 : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg]
  exact meromorphicOrderAt_riemannZeta_neg_even n


/-! ## 4'. Every zero in the left half-plane is a trivial zero

This is the `Re σ < 0` half of "the trivial zeros are the only zeros off the critical strip",
proved from the same functional equation: for `Re σ < 0` the factors `2`, `(2π)^{-(1-σ)}`, `Γ(1-σ)`
and `ζ(1-σ)` are all analytic and non-zero, so `ζ(σ) = 0` exactly where `cos (π(1-σ)/2) = 0`, i.e.
exactly at the negative even integers. -/

theorem cos_pi_one_sub_div_two_eq_zero_iff (σ : ℂ) :
    cos ((Real.pi : ℂ) * (1 - σ) / 2) = 0 ↔ ∃ k : ℤ, σ = -2 * k := by
  rw [Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h1 : (1 - σ) = (2 * (k : ℂ) + 1) := by
      field_simp at hk
      exact hk
    linear_combination -h1
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- **Zeros in the left half-plane are exactly the negative even integers.** -/
theorem riemannZeta_eq_zero_iff_of_re_neg {σ : ℂ} (hσ : σ.re < 0) :
    riemannZeta σ = 0 ↔ ∃ k : ℤ, σ = -2 * k := by
  rw [riemannZeta_eq_of_re_neg hσ]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hA := two_pi_cpow_ne_zero σ
  have hΓ := gamma_ne_zero_of_re_neg hσ
  have hζ := zeta_ne_zero_of_re_neg hσ
  have hcos_iff := cos_pi_one_sub_div_two_eq_zero_iff σ
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h h2
          · exact absurd h hA
        · exact absurd h hΓ
      · exact hcos_iff.mp h
    · exact absurd h hζ
  · rintro ⟨k, rfl⟩
    rw [hcos_iff.mpr ⟨k, rfl⟩]
    ring

/-- **All zeros in the closed left half-plane are the trivial zeros `-2, -4, -6, …`**, and
conversely. -/
theorem riemannZeta_eq_zero_iff_of_re_nonpos {σ : ℂ} (hσ : σ.re ≤ 0) :
    riemannZeta σ = 0 ↔ ∃ k : ℤ, 1 ≤ k ∧ σ = -2 * k := by
  rcases eq_or_ne σ 0 with h0 | h0
  · subst h0
    rw [riemannZeta_zero]
    constructor
    · intro hc
      norm_num at hc
    · rintro ⟨k, hk1, hk⟩
      have hk0 : (k : ℂ) = 0 := by
        rcases mul_eq_zero.mp hk.symm with h | h
        · norm_num at h
        · exact h
      have hkz : k = 0 := by exact_mod_cast hk0
      omega
  · rw [riemannZeta_eq_of_re_nonpos hσ h0]
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hA := two_pi_cpow_ne_zero σ
    have hΓ := gamma_ne_zero_of_re_nonpos hσ
    have hζ := zeta_ne_zero_of_re_nonpos hσ
    have hcos_iff := cos_pi_one_sub_div_two_eq_zero_iff σ
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact absurd h h2
            · exact absurd h hA
          · exact absurd h hΓ
        · obtain ⟨k, hk⟩ := hcos_iff.mp h
          refine ⟨k, ?_, hk⟩
          have hkre : (-2 * (k : ℂ)).re = -2 * (k : ℝ) := by
            simp
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := by
            rw [hk, hkre] at hσ
            linarith
          have hkz : k ≠ 0 := by
            intro hh
            apply h0
            rw [hk, hh]
            norm_num
          have : (0 : ℤ) ≤ k := by exact_mod_cast hk0
          omega
      · exact absurd h hζ
    · rintro ⟨k, hk1, hk⟩
      rw [show cos ((Real.pi : ℂ) * (1 - σ) / 2) = 0 from hcos_iff.mpr ⟨k, hk⟩]
      ring

/-! ## 5. `ζ` is meromorphic at `1`, hence on the window `W` -/

lemma analyticAt_gamma_div_two (x : ℂ) (hx : 0 < x.re) :
    AnalyticAt ℂ (fun s : ℂ => Gamma (s / 2)) x := by
  rw [analyticAt_iff_eventually_differentiableAt]
  have hmem : {z : ℂ | 0 < z.re} ∈ 𝓝 x :=
    IsOpen.mem_nhds (isOpen_lt continuous_const continuous_re) hx
  filter_upwards [hmem] with z hz
  have hcond : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := by
    intro m h
    have hr : (z / 2).re = z.re / 2 := by simp
    have h2 : (z / 2).re = -((m : ℝ)) := by rw [h]; simp
    linarith
  exact (Complex.differentiableAt_Gamma (z / 2) hcond).comp z (by fun_prop)

lemma analyticAt_pi_cpow (x : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) x := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfun : (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
      = fun s : ℂ => cexp (log (Real.pi : ℂ) * (-s / 2)) := by
    funext s
    rw [Complex.cpow_def_of_ne_zero hπ]
  rw [hfun]
  fun_prop

/-- `1 / (1 - s)` is meromorphic at `1`. -/
lemma meromorphicAt_one_div_one_sub : MeromorphicAt (fun s : ℂ => 1 / (1 - s)) 1 := by
  have h : AnalyticAt ℂ (fun s : ℂ => 1 - s) 1 := by fun_prop
  have h2 : MeromorphicAt (fun s : ℂ => (1 - s)⁻¹) 1 := h.meromorphicAt.inv
  have heq : (fun s : ℂ => (1 - s)⁻¹) = (fun s : ℂ => 1 / (1 - s)) := by
    funext s
    rw [one_div]
  rwa [heq] at h2

/-- **`ζ` is meromorphic at its pole `s = 1`.** Uses the representation
`ζ(s) = (Λ₀(s) - 1/s - 1/(1-s)) / (π^{-s/2} Γ(s/2))`, in which only `1/(1-s)` is singular. -/
theorem meromorphicAt_riemannZeta_one : MeromorphicAt riemannZeta 1 := by
  have hΛ : AnalyticAt ℂ completedRiemannZeta₀ 1 :=
    (analyticOnNhd_univ_iff_differentiable.mpr differentiable_completedZeta₀) 1 trivial
  have h1 : MeromorphicAt (fun s : ℂ => 1 / s) 1 := by
    have h : AnalyticAt ℂ (fun s : ℂ => 1 / s) 1 := by
      rw [analyticAt_iff_eventually_differentiableAt]
      filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz
      fun_prop
    exact h.meromorphicAt
  have hnum : MeromorphicAt (fun s : ℂ => completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) 1 :=
    (hΛ.meromorphicAt.sub h1).sub meromorphicAt_one_div_one_sub
  have hden : MeromorphicAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2)) 1 :=
    ((analyticAt_pi_cpow 1).mul (analyticAt_gamma_div_two 1 (by simp))).meromorphicAt
  refine MeromorphicAt.congr (hnum.div hden) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with s hs1 hs0
  exact (riemannZeta_eq_completedRiemannZeta₀ hs0).symm

theorem meromorphicAt_riemannZeta (x : ℂ) : MeromorphicAt riemannZeta x := by
  rcases eq_or_ne x 1 with rfl | hx
  · exact meromorphicAt_riemannZeta_one
  · exact (analyticOn_riemannZeta x (by simpa using hx)).meromorphicAt

/-! ## 6. The divisor of `ζ` on the window at the trivial zeros is `1` -/

/-- The window `W = [-25/2, 5/2] × [-79/2, 79/2]`.
Copied verbatim from `results/hurwitz_zeros_stability.lean` (`namespace HurwitzConcrete`,
`def W`, line 1342 of that file) / `results/hurwitz_zeros_concrete_basecounts.lean` (line 573). -/
def W : Set ℂ := {s | s.re ∈ Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Icc (-79 / 2 : ℝ) (79 / 2)}

theorem meromorphicOn_riemannZeta_W : MeromorphicOn riemannZeta W :=
  fun _ _ => meromorphicAt_riemannZeta _

/-- The trivial zeros `-2, -4, …, -12` lie in the window. -/
theorem neg_even_mem_W (k : ℕ) (hk : k ≤ 5) :
    (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ) ∈ W := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk5 : (k : ℝ) ≤ 5 := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · rw [Complex.ofReal_re]
    constructor <;> linarith
  · rw [Complex.ofReal_im]
    constructor <;> norm_num

/-- **Each trivial zero in the window contributes exactly `1` to the divisor of `ζ` on `W`.** -/
theorem divisor_riemannZeta_trivialZero (k : ℕ) (hk : k ≤ 5) :
    MeromorphicOn.divisor riemannZeta W (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ) = 1 := by
  rw [MeromorphicOn.divisor_apply meromorphicOn_riemannZeta_W (neg_even_mem_W k hk),
    meromorphicOrderAt_riemannZeta_neg_even k]
  rfl

/-- **The trivial part of the count is `6`**: summing `(divisor).toNat` over the six trivial
zeros of `ζ` in the window gives `6`. -/
theorem sum_toNat_divisor_trivialZeros_eq_six :
    ∑ k ∈ Finset.Icc (0 : ℕ) 5,
      (MeromorphicOn.divisor riemannZeta W (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ)).toNat
      = 6 := by
  have hterm : ∀ k ∈ Finset.Icc (0 : ℕ) 5,
      (MeromorphicOn.divisor riemannZeta W (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ)).toNat = 1 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [divisor_riemannZeta_trivialZero k hk.2]
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
  decide

end ZetaTrivialZeros

#print axioms ZetaTrivialZeros.meromorphicOrderAt_riemannZeta_neg_even
#print axioms ZetaTrivialZeros.meromorphicOrderAt_riemannZeta_neg_two_mul_nat_add_one
#print axioms ZetaTrivialZeros.meromorphicAt_riemannZeta
#print axioms ZetaTrivialZeros.divisor_riemannZeta_trivialZero
#print axioms ZetaTrivialZeros.sum_toNat_divisor_trivialZeros_eq_six
#print axioms ZetaTrivialZeros.riemannZeta_eq_zero_iff_of_re_neg
#print axioms ZetaTrivialZeros.riemannZeta_eq_zero_iff_of_re_nonpos
#print axioms ZetaTrivialZeros.meromorphicAt_riemannZeta_one
#print axioms ZetaTrivialZeros.neg_even_mem_W
