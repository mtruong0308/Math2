import Mathlib

open Complex Filter Set MeasureTheory Topology
open scoped ComplexConjugate Real

namespace GaussConvex

noncomputable section

local notation "γ" => Real.eulerMascheroniConstant

/-! ## Part 1: the real digamma function via convexity of `log ∘ Gamma` -/

/-- `log (Real.Gamma x)` on `(0, ∞)`. -/
def logGammaR (x : ℝ) : ℝ := Real.log (Real.Gamma x)

lemma differentiableAt_realGamma {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma (fun m => by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [neg_nonpos.mpr hm])

lemma differentiableAt_logGammaR {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ logGammaR x :=
  (differentiableAt_realGamma hx).log (Real.Gamma_pos_of_pos hx).ne'

/-- The logarithmic derivative of `Real.Gamma` on `(0, ∞)`. -/
def psiR (x : ℝ) : ℝ := deriv logGammaR x

lemma psiR_eq_deriv_div {x : ℝ} (hx : 0 < x) :
    psiR x = deriv Real.Gamma x / Real.Gamma x := by
  rw [psiR]
  exact deriv.log (differentiableAt_realGamma hx) (Real.Gamma_pos_of_pos hx).ne'

lemma psiR_add_one {x : ℝ} (hx : 0 < x) : psiR (x + 1) = psiR x + 1 / x := by
  have heq : (fun y : ℝ => logGammaR (y + 1)) =ᶠ[𝓝 x] fun y => Real.log y + logGammaR y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp only [logGammaR]
    rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
  have h1 : deriv (fun y : ℝ => logGammaR (y + 1)) x = psiR (x + 1) := by
    rw [deriv_comp_add_const]; rfl
  have h2 : deriv (fun y : ℝ => Real.log y + logGammaR y) x = 1 / x + psiR x := by
    change deriv (Real.log + logGammaR) x = 1 / x + psiR x
    rw [deriv_add (Real.differentiableAt_log hx.ne') (differentiableAt_logGammaR hx),
      Real.deriv_log]
    simp only [psiR]
    rw [one_div]
  rw [← h1, heq.deriv_eq, h2]
  ring

lemma psiR_one : psiR 1 = -γ := by
  rw [psiR_eq_deriv_div zero_lt_one]
  have h := Real.deriv_Gamma_nat 0
  norm_num at h
  rw [h, Real.Gamma_one]
  simp

lemma psiR_add_gamma_eq_sum (n : ℕ) :
    psiR ((n : ℝ) + 1) + γ = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) := by
  induction n with
  | zero => simp [psiR_one]
  | succ n ih =>
      have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by push_cast; ring
      rw [hcast, psiR_add_one hx, Finset.sum_range_succ, ← ih]
      ring

lemma psiR_add_nat_eq_sum (x : ℝ) (hx : 0 < x) (n : ℕ) :
    psiR (x + n) = psiR x + ∑ k ∈ Finset.range n, 1 / (x + (k : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hx' : (0 : ℝ) < x + (n : ℝ) := by positivity
      have hcast : x + ((n + 1 : ℕ) : ℝ) = (x + (n : ℝ)) + 1 := by push_cast; ring
      rw [hcast, psiR_add_one hx', ih, Finset.sum_range_succ]
      ring

lemma monotoneOn_psiR : MonotoneOn psiR (Set.Ioi (0 : ℝ)) := by
  have h := Real.convexOn_log_Gamma.monotoneOn_deriv
    (fun x hx => differentiableAt_logGammaR hx)
  convert h using 1
  ext x
  rfl

/-- The derivative at positive integers: `ψ(n+1) = H_n - γ`. -/
lemma psiR_nat_add_one (n : ℕ) : psiR ((n : ℝ) + 1) = (harmonic n : ℝ) - γ := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [psiR_eq_deriv_div hx]
  have hd : deriv Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) * (-γ + (harmonic n : ℝ)) := by
    simpa using Real.deriv_Gamma_nat n
  have hG : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
    simpa using Real.Gamma_nat_eq_factorial n
  rw [hd, hG]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Squeezing `ψ(n+x) - ψ(n) → 0` using monotonicity of `ψ`. -/
lemma tendsto_psiR_add_sub (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => psiR (x + n) - psiR (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, x ≤ (M : ℝ) := ⟨⌈x⌉₊, Nat.le_ceil x⟩
  have hupper : Tendsto (fun n : ℕ => (M : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M : ℝ)
    simpa [div_eq_mul_inv, mul_comm] using h
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hnx : (0 : ℝ) < x + (n : ℝ) := by linarith
    have hle : psiR (n : ℝ) ≤ psiR (x + (n : ℝ)) :=
      monotoneOn_psiR hnpos hnx (by linarith)
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hnx : (0 : ℝ) < x + (n : ℝ) := by linarith
    have hMbound : psiR (x + (n : ℝ)) - psiR (n : ℝ) ≤
        ∑ k ∈ Finset.range M, 1 / ((n : ℝ) + (k : ℝ)) := by
      have hEq : psiR ((n : ℝ) + (M : ℝ)) - psiR (n : ℝ) =
          ∑ k ∈ Finset.range M, 1 / ((n : ℝ) + (k : ℝ)) := by
        rw [psiR_add_nat_eq_sum (n : ℝ) hnpos M]
        ring
      have hstep : x + (n : ℝ) ≤ (n : ℝ) + (M : ℝ) := by linarith
      have hmono : psiR (x + (n : ℝ)) ≤ psiR ((n : ℝ) + (M : ℝ)) :=
        monotoneOn_psiR hnx (by simp only [Set.mem_Ioi]; positivity) hstep
      linarith [hEq]
    calc psiR (x + (n : ℝ)) - psiR (n : ℝ)
        ≤ ∑ k ∈ Finset.range M, 1 / ((n : ℝ) + (k : ℝ)) := hMbound
      _ ≤ ∑ _k ∈ Finset.range M, 1 / (n : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hle : (n : ℝ) ≤ (n : ℝ) + (k : ℝ) := by linarith
          exact one_div_le_one_div_of_le hnpos hle
      _ = (M : ℝ) / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp

/-- The partial sums `∑_{k<n} (1/(k+1) - 1/(x+k))` converge to `ψ(x) + γ`. -/
lemma tendsto_partial_sums (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / (x + (k : ℝ))))
      atTop (𝓝 (psiR x + γ)) := by
  have hsq := tendsto_psiR_add_sub x hx
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) - (psiR (x + (n : ℝ)) - psiR (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hinv.sub hsq
  have hcongr : (fun n : ℕ => ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / (x + (k : ℝ))) -
      (psiR x + γ)) =ᶠ[atTop]
      fun n : ℕ => (1 : ℝ) / (n : ℝ) - (psiR (x + (n : ℝ)) - psiR (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsum := psiR_add_nat_eq_sum x hx n
    have hA := psiR_add_gamma_eq_sum n
    have hstep : psiR ((n : ℝ) + 1) = psiR (n : ℝ) + 1 / (n : ℝ) := psiR_add_one hnpos
    rw [Finset.sum_sub_distrib, ← hA, hsum, hstep]
    ring
  have h2 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      (1 / ((k : ℝ) + 1) - 1 / (x + (k : ℝ))) - (psiR x + γ)) atTop (𝓝 0) :=
    hlim.congr' hcongr.symm
  simpa using h2.add_const (psiR x + γ)


/-! ## Part 2: the real x-space integral -/

lemma den_pos (u : ℝ) (hu : 0 < u) : 0 < 1 - Real.exp (-2 * u) := by
  have h : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

lemma one_sub_exp_neg_two_ge {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    (2 / 3) * u ≤ 1 - Real.exp (-2 * u) := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hpos : 0 < 1 + 2 * u := by linarith
  have h2 : Real.exp (-2 * u) ≤ 1 / (1 + 2 * u) := by
    rw [show (-2 * u : ℝ) = -(2 * u) by ring, Real.exp_neg]
    simpa [one_div] using inv_anti₀ hpos h1
  have h3 : 1 - 1 / (1 + 2 * u) = 2 * u / (1 + 2 * u) := by
    field_simp
    ring
  have h4 : (2 / 3) * u ≤ 2 * u / (1 + 2 * u) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

lemma one_sub_exp_neg_two_ge' {u : ℝ} (hu : 1 ≤ u) :
    1 - Real.exp (-2) ≤ 1 - Real.exp (-2 * u) := by
  have h : Real.exp (-2 * u) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.exp) (s := Set.Iic (0 : ℝ)) (C := 1)
    (fun x _ => Real.differentiableAt_exp)
    (fun x hx => by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_one_iff.mpr hx)
    (convex_Iic (0 : ℝ)) ha hb
  simpa [Real.norm_eq_abs, abs_sub_comm] using h

/-- The real integrand in the `u`-variable. -/
def Kr (x u : ℝ) : ℝ := 2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)) / (1 - Real.exp (-2 * u))

/-- The real `u`-space integral. -/
def Fr (x : ℝ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), Kr x u

lemma exp_neg_two_lt_one {u : ℝ} (hu : 0 < u) : Real.exp (-2 * u) < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

lemma abs_Kr_le (x u : ℝ) (hx : 0 < x) (hu : 0 < u) :
    |Kr x u| ≤ max (6 * |x - 1| * Real.exp (2 * min 1 x)) (4 / (1 - Real.exp (-2)))
      * Real.exp (-(2 * min 1 x) * u) := by
  set c : ℝ := 2 * min 1 x with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  have hden : 0 < 1 - Real.exp (-2 * u) := den_pos u hu
  have h1 : |Real.exp (-2 * u) - Real.exp (-2 * x * u)| ≤ 2 * u * |x - 1| := by
    have h := abs_exp_sub_exp_le_of_nonpos (a := -2 * u) (b := -2 * x * u)
      (by linarith) (by nlinarith)
    rw [show -2 * u - -2 * x * u = 2 * u * (x - 1) by ring,
      abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * u)] at h
    exact h
  have hKr : |Kr x u| = 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| /
      (1 - Real.exp (-2 * u)) := by
    rw [Kr, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hdenge : (2 / 3) * u ≤ 1 - Real.exp (-2 * u) := one_sub_exp_neg_two_ge hu hu1
    have hbound : |Kr x u| ≤ 6 * |x - 1| := by
      rw [hKr, div_le_iff₀ hden]
      have h2 : 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| ≤ 4 * u * |x - 1| := by linarith
      calc 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)|
          ≤ 4 * u * |x - 1| := h2
        _ = (6 * |x - 1|) * ((2 / 3) * u) := by ring
        _ ≤ (6 * |x - 1|) * (1 - Real.exp (-2 * u)) :=
            mul_le_mul_of_nonneg_left hdenge (by positivity)
    have hle1 : 6 * |x - 1| ≤ (max (6 * |x - 1| * Real.exp c) (4 / (1 - Real.exp (-2)))) *
        Real.exp (-c * u) := by
      have hpos1 : 0 ≤ 6 * |x - 1| := by positivity
      have hexp : (1 : ℝ) ≤ Real.exp c * Real.exp (-c * u) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have hstep : 6 * |x - 1| ≤ 6 * |x - 1| * Real.exp c * Real.exp (-c * u) := by
        have := mul_le_mul_of_nonneg_left hexp hpos1
        nlinarith [this]
      have hbase : 6 * |x - 1| * Real.exp c ≤ max (6 * |x - 1| * Real.exp c) (4 / (1 - Real.exp (-2))) :=
        le_max_left _ _
      have := mul_le_mul_of_nonneg_right hbase (le_of_lt (Real.exp_pos (-c * u)))
      linarith
    calc |Kr x u| ≤ 6 * |x - 1| := hbound
      _ ≤ _ := hle1
  · have hu1' : 1 ≤ u := le_of_lt hu1
    have hdenge : 1 - Real.exp (-2) ≤ 1 - Real.exp (-2 * u) := one_sub_exp_neg_two_ge' hu1'
    have hden0 : 0 < 1 - Real.exp (-2) := by
      have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hsumexp : Real.exp (-2 * u) + Real.exp (-2 * x * u) ≤ 2 * Real.exp (-c * u) := by
      have hxle : x ≤ 1 ∨ 1 ≤ x := le_total x 1
      rcases hxle with hxl | hxl
      · have hc : c = 2 * x := by rw [hcdef, min_eq_right hxl]
        have hE2 : Real.exp (-2 * x * u) = Real.exp (-c * u) := by rw [hc]; ring
        have hE1 : Real.exp (-2 * u) ≤ Real.exp (-c * u) := by
          apply Real.exp_le_exp.mpr
          rw [hc]; nlinarith
        rw [hE2]; linarith
      · have hc : c = 2 := by rw [hcdef, min_eq_left hxl]; norm_num
        have hE1 : Real.exp (-2 * u) = Real.exp (-c * u) := by rw [hc]
        have hE2 : Real.exp (-2 * x * u) ≤ Real.exp (-c * u) := by
          apply Real.exp_le_exp.mpr
          rw [hc]; nlinarith
        rw [hE1]; linarith
    have hbound : |Kr x u| ≤ 4 / (1 - Real.exp (-2)) * Real.exp (-c * u) := by
      have habs : |Real.exp (-2 * u) - Real.exp (-2 * x * u)| ≤
          Real.exp (-2 * u) + Real.exp (-2 * x * u) := by
        have h := abs_sub (Real.exp (-2 * u)) (Real.exp (-2 * x * u))
        rwa [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at h
      have hnum : 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| ≤ 4 * Real.exp (-c * u) := by
        linarith
      have h2 : 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| / (1 - Real.exp (-2 * u))
          ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u)) :=
        div_le_div_of_nonneg_right hnum hden.le
      have h3 : 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u))
          ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2)) :=
        div_le_div_of_nonneg_left (by positivity) hden0 hdenge
      calc |Kr x u| = 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| / (1 - Real.exp (-2 * u)) := hKr
        _ ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u)) := h2
        _ ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2)) := h3
        _ = 4 / (1 - Real.exp (-2)) * Real.exp (-c * u) := by ring
    calc |Kr x u| ≤ 4 / (1 - Real.exp (-2)) * Real.exp (-c * u) := hbound
      _ ≤ max (6 * |x - 1| * Real.exp c) (4 / (1 - Real.exp (-2))) * Real.exp (-c * u) := by
          apply mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _))

lemma integrableOn_Kr (x : ℝ) (hx : 0 < x) :
    Integrable (Kr x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  set c : ℝ := 2 * min 1 x with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  let C : ℝ := max (6 * |x - 1| * Real.exp c) (4 / (1 - Real.exp (-2)))
  have hC : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  have hint : Integrable (fun u : ℝ => C * Real.exp (-c * u)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := integrableOn_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
    have h2 : Integrable (fun u : ℝ => Real.exp ((-c) * u)) (volume.restrict (Set.Ioi (0 : ℝ))) := h
    simpa [mul_comm] using h2.const_mul C
  have hmeas : AEStronglyMeasurable (Kr x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hden : 1 - Real.exp (-2 * u) ≠ 0 := ne_of_gt (den_pos u hu)
    have hcont : ContinuousAt (fun v : ℝ => 2 * (Real.exp (-2 * v) - Real.exp (-2 * x * v)) /
        (1 - Real.exp (-2 * v))) u := by
      fun_prop
    exact hcont.continuousWithinAt
  refine Integrable.mono' hint hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs]
  exact abs_Kr_le x u hx hu

lemma geom_sum_sub (r s : ℝ) (n : ℕ) (hr : r ≠ 1) :
    ∑ k ∈ Finset.range n, 2 * (r ^ (k + 1) - s * r ^ k)
      = 2 * (r - s) * (1 - r ^ n) / (1 - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp [hr]
      ring_nf

lemma partial_sum_eq (x u : ℝ) (hu : 0 < u) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) - Real.exp (-2 * (x + (k : ℝ)) * u))
      = 2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)) *
          (1 - (Real.exp (-2 * u)) ^ n) / (1 - Real.exp (-2 * u)) := by
  set r : ℝ := Real.exp (-2 * u) with hrdef
  set s : ℝ := Real.exp (-2 * x * u) with hsdef
  have hr : r ≠ 1 := by rw [hrdef]; exact ne_of_lt (exp_neg_two_lt_one hu)
  have hsum : ∑ k ∈ Finset.range n,
        2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) - Real.exp (-2 * (x + (k : ℝ)) * u))
      = ∑ k ∈ Finset.range n, 2 * (r ^ (k + 1) - s * r ^ k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have e1 : Real.exp (-2 * ((k : ℝ) + 1) * u) = r ^ (k + 1) := by
      rw [hrdef, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e2 : Real.exp (-2 * (x + (k : ℝ)) * u) = s * r ^ k := by
      rw [hsdef, hrdef, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [e1, e2]
  rw [hsum, geom_sum_sub r s n hr]

lemma tendsto_integral_partial_sums (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ),
        ∑ k ∈ Finset.range n,
          2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) - Real.exp (-2 * (x + (k : ℝ)) * u)))
      atTop (𝓝 (Fr x)) := by
  have hKr := integrableOn_Kr x hx
  refine tendsto_integral_of_dominated_convergence (fun u => |Kr x u|) ?_ hKr.norm ?_ ?_
  · intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    apply continuousOn_finsetSum
    intro k hk
    have hcont : Continuous (fun u : ℝ => 2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) -
        Real.exp (-2 * (x + (k : ℝ)) * u))) := by fun_prop
    exact hcont.continuousOn
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [partial_sum_eq x u hu n]
    have hden : 0 < 1 - Real.exp (-2 * u) := den_pos u hu
    have hr0 : 0 < Real.exp (-2 * u) := Real.exp_pos _
    have hr1 : Real.exp (-2 * u) ≤ 1 := le_of_lt (exp_neg_two_lt_one hu)
    have hpow1 : (Real.exp (-2 * u)) ^ n ≤ 1 := pow_le_one₀ hr0.le hr1
    have hpow0 : 0 ≤ (Real.exp (-2 * u)) ^ n := by positivity
    have h1 : |1 - (Real.exp (-2 * u)) ^ n| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hKrval : |Kr x u| =
        2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| / (1 - Real.exp (-2 * u)) := by
      rw [Kr, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden]
    rw [Real.norm_eq_abs, hKrval, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden]
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith [abs_nonneg (Real.exp (-2 * u) - Real.exp (-2 * x * u))]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hr : |Real.exp (-2 * u)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact exp_neg_two_lt_one hu
    have hpow : Tendsto (fun n : ℕ => (Real.exp (-2 * u)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
    have hnum : Tendsto (fun n : ℕ => 2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)) *
        (1 - (Real.exp (-2 * u)) ^ n)) atTop
        (𝓝 (2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)) * (1 - 0))) := by
      have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have h := (hc1.sub hpow).const_mul
        (2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)))
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hden : (1 : ℝ) - Real.exp (-2 * u) ≠ 0 := ne_of_gt (den_pos u hu)
    have hlim : Tendsto (fun n : ℕ => 2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)) *
        (1 - (Real.exp (-2 * u)) ^ n) / (1 - Real.exp (-2 * u))) atTop (𝓝 (Kr x u)) := by
      have h := hnum.div_const (1 - Real.exp (-2 * u))
      simpa [Kr] using h
    refine hlim.congr' ?_
    filter_upwards with n
    exact (partial_sum_eq x u hu n).symm

lemma integral_two_exp_neg (a : ℝ) (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-2 * a * u) = 1 / a := by
  have h := integral_exp_mul_Ioi (a := -(2 * a)) (by linarith : -(2 * a) < 0) (0 : ℝ)
  have hfun : (fun u : ℝ => 2 * Real.exp (-2 * a * u)) =
      fun u : ℝ => 2 * Real.exp ((-(2 * a)) * u) := by
    ext u
    ring_nf
  rw [hfun, integral_const_mul, h]
  simp only [mul_zero, Real.exp_zero]
  have ha' : a ≠ 0 := ne_of_gt ha
  field_simp

lemma integrableOn_two_exp_neg (a : ℝ) (ha : 0 < a) :
    Integrable (fun u : ℝ => 2 * Real.exp (-2 * a * u)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have h := integrableOn_exp_mul_Ioi (a := -(2 * a)) (by linarith : -(2 * a) < 0) (0 : ℝ)
  have h2 : Integrable (fun u : ℝ => 2 * Real.exp ((-(2 * a)) * u)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    h.const_mul 2
  refine h2.congr ?_
  filter_upwards with u
  ring_nf

lemma integral_partial_sum (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ),
        ∑ k ∈ Finset.range n,
          2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) - Real.exp (-2 * (x + (k : ℝ)) * u))
      = ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / (x + (k : ℝ))) := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    have ha1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ha2 : (0 : ℝ) < x + (k : ℝ) := by positivity
    rw [show (fun u : ℝ => 2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) -
          Real.exp (-2 * (x + (k : ℝ)) * u)))
        = fun u : ℝ => 2 * Real.exp (-2 * ((k : ℝ) + 1) * u) -
            2 * Real.exp (-2 * (x + (k : ℝ)) * u) by ext u; ring]
    rw [integral_sub (integrableOn_two_exp_neg ((k : ℝ) + 1) ha1)
      (integrableOn_two_exp_neg (x + (k : ℝ)) ha2),
      integral_two_exp_neg ((k : ℝ) + 1) ha1, integral_two_exp_neg (x + (k : ℝ)) ha2]
  · intro k hk
    have ha1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ha2 : (0 : ℝ) < x + (k : ℝ) := by positivity
    have h := (integrableOn_two_exp_neg ((k : ℝ) + 1) ha1).sub
      (integrableOn_two_exp_neg (x + (k : ℝ)) ha2)
    refine h.congr ?_
    filter_upwards with u
    simp only [Pi.sub_apply]
    ring

lemma Fr_eq (x : ℝ) (hx : 0 < x) : Fr x = psiR x + γ := by
  have h1 := tendsto_integral_partial_sums x hx
  have h2 : (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ),
        ∑ k ∈ Finset.range n,
          2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) - Real.exp (-2 * (x + (k : ℝ)) * u)))
      = fun n : ℕ => ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / (x + (k : ℝ))) := by
    ext n
    exact integral_partial_sum x hx n
  rw [h2] at h1
  exact tendsto_nhds_unique h1 (tendsto_partial_sums x hx)


/-! ## Part 3: the complex `u`-space integral and its holomorphy -/

/-- Complex integrand in the `u`-variable. -/
def Kc (z : ℂ) (u : ℝ) : ℂ :=
  2 * (Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))) /
    (1 - Complex.exp ((-2 : ℂ) * (u : ℂ)))

/-- Derivative of `Kc` in `z`. -/
def KcD (z : ℂ) (u : ℝ) : ℂ :=
  4 * (u : ℂ) * Complex.exp ((-2 : ℂ) * z * (u : ℂ)) /
    (1 - Complex.exp ((-2 : ℂ) * (u : ℂ)))

/-- The complex `u`-space integral. -/
def Fc (z : ℂ) : ℂ := ∫ u in Set.Ioi (0 : ℝ), Kc z u

lemma exp_neg_two_mul_ofReal (u : ℝ) :
    Complex.exp ((-2 : ℂ) * (u : ℂ)) = ↑(Real.exp (-2 * u)) := by
  rw [show (-2 : ℂ) * (u : ℂ) = ↑(-2 * u) by push_cast; ring, Complex.ofReal_exp]

lemma norm_one_sub_exp_neg_two_mul (u : ℝ) (hu : 0 < u) :
    ‖1 - Complex.exp ((-2 : ℂ) * (u : ℂ))‖ = 1 - Real.exp (-2 * u) := by
  rw [exp_neg_two_mul_ofReal,
    show (1 : ℂ) - ↑(Real.exp (-2 * u)) = ↑(1 - Real.exp (-2 * u)) by push_cast; ring]
  exact Complex.norm_of_nonneg (den_pos u hu).le

lemma ne_one_sub_exp_neg_two_mul (u : ℝ) (hu : 0 < u) :
    1 - Complex.exp ((-2 : ℂ) * (u : ℂ)) ≠ 0 := by
  rw [exp_neg_two_mul_ofReal]
  have hpos : (1 - Real.exp (-2 * u) : ℝ) ≠ 0 := ne_of_gt (den_pos u hu)
  exact_mod_cast hpos

lemma norm_exp_neg_two_mul (z : ℂ) (u : ℝ) :
    ‖Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ = Real.exp (-2 * z.re * u) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

lemma norm_one_sub_exp_le (w : ℂ) : ‖1 - Complex.exp w‖ ≤ 2 * ‖w‖ * Real.exp ‖w‖ := by
  by_cases h : ‖w‖ ≤ 1
  · have h1 := Complex.norm_exp_sub_one_sub_id_le h
    have h2 : ‖1 - Complex.exp w‖ ≤ ‖w‖ ^ 2 + ‖w‖ := by
      have hsplit : 1 - Complex.exp w = -(Complex.exp w - 1 - w) - w := by ring
      rw [hsplit]
      calc ‖-(Complex.exp w - 1 - w) - w‖ ≤ ‖-(Complex.exp w - 1 - w)‖ + ‖w‖ := norm_sub_le _ _
        _ = ‖Complex.exp w - 1 - w‖ + ‖w‖ := by rw [norm_neg]
        _ ≤ ‖w‖ ^ 2 + ‖w‖ := by linarith
    have h3 : ‖w‖ ^ 2 + ‖w‖ ≤ 2 * ‖w‖ * Real.exp ‖w‖ := by
      have he : 1 + ‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
      have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
      nlinarith [mul_le_mul_of_nonneg_left he hw0]
    linarith
  · push_neg at h
    have h2 : ‖1 - Complex.exp w‖ ≤ 1 + Real.exp ‖w‖ := by
      have hnorm : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr (Complex.re_le_norm w)
      calc ‖1 - Complex.exp w‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp w‖ := norm_sub_le _ _
        _ ≤ 1 + Real.exp ‖w‖ := by rw [norm_one]; linarith
    have hnormw : 2 ≤ 2 * ‖w‖ := by linarith
    have hexp : 1 ≤ Real.exp ‖w‖ := Real.one_le_exp (norm_nonneg w)
    have hle : 2 * Real.exp ‖w‖ ≤ 2 * ‖w‖ * Real.exp ‖w‖ := by
      have := mul_le_mul_of_nonneg_right hnormw (Real.exp_pos ‖w‖).le
      linarith
    linarith

lemma norm_Kc_le (z : ℂ) (hz : 0 < z.re) (u : ℝ) (hu : 0 < u) :
    ‖Kc z u‖ ≤ max (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp (2 * min 1 z.re))
      (4 / (1 - Real.exp (-2))) * Real.exp (-(2 * min 1 z.re) * u) := by
  set c : ℝ := 2 * min 1 z.re with hcdef
  have hc : 0 < c := by rw [hcdef]; exact mul_pos two_pos (lt_min zero_lt_one hz)
  have hdenC : ‖1 - Complex.exp ((-2 : ℂ) * (u : ℂ))‖ = 1 - Real.exp (-2 * u) :=
    norm_one_sub_exp_neg_two_mul u hu
  have hdenpos : 0 < 1 - Real.exp (-2 * u) := den_pos u hu
  have hKc : ‖Kc z u‖ = 2 * ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) -
      Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ / (1 - Real.exp (-2 * u)) := by
    rw [Kc, norm_div, norm_mul, Complex.norm_ofNat, hdenC]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hdiff : ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
        ≤ 4 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * u := by
      have hB : Complex.exp ((-2 : ℂ) * z * (u : ℂ)) =
          Complex.exp ((-2 : ℂ) * (u : ℂ)) * Complex.exp ((-2 : ℂ) * (u : ℂ) * (z - 1)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      have hA : ‖Complex.exp ((-2 : ℂ) * (u : ℂ))‖ = Real.exp (-2 * u) := by
        rw [Complex.norm_exp]; simp
      have hw : ‖(-2 : ℂ) * (u : ℂ) * (z - 1)‖ = 2 * ‖z - 1‖ * u := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hu]
        ring
      have hwle : ‖(-2 : ℂ) * (u : ℂ) * (z - 1)‖ ≤ 2 * ‖z - 1‖ := by
        rw [hw]; nlinarith [norm_nonneg (z - 1), hu1]
      have h1 : ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
          = ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) *
              (1 - Complex.exp ((-2 : ℂ) * (u : ℂ) * (z - 1)))‖ := by
        rw [hB]; ring_nf
      rw [h1, norm_mul]
      calc ‖Complex.exp ((-2 : ℂ) * (u : ℂ))‖ *
            ‖1 - Complex.exp ((-2 : ℂ) * (u : ℂ) * (z - 1))‖
          ≤ 1 * (2 * ‖(-2 : ℂ) * (u : ℂ) * (z - 1)‖ *
              Real.exp ‖(-2 : ℂ) * (u : ℂ) * (z - 1)‖) := by
            apply mul_le_mul (by rw [hA]; exact Real.exp_le_one_iff.mpr (by linarith))
              (norm_one_sub_exp_le _) (norm_nonneg _) (by norm_num)
        _ ≤ 1 * (2 * (2 * ‖z - 1‖ * u) * Real.exp (2 * ‖z - 1‖)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul (by rw [hw]) (Real.exp_le_exp.mpr hwle)
              (Real.exp_pos _).le (by positivity)
        _ = 4 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * u := by ring
    have hbound : ‖Kc z u‖ ≤ 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) := by
      rw [hKc, div_le_iff₀ hdenpos]
      have hdenge := one_sub_exp_neg_two_ge hu hu1
      calc 2 * ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
          ≤ 2 * (4 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * u) := by linarith
        _ = (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖)) * ((2 / 3) * u) := by ring
        _ ≤ (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖)) * (1 - Real.exp (-2 * u)) :=
              mul_le_mul_of_nonneg_left hdenge (by positivity)
    have hle1 : 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) ≤
        max (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp c) (4 / (1 - Real.exp (-2))) *
          Real.exp (-c * u) := by
      have hexp : (1 : ℝ) ≤ Real.exp c * Real.exp (-c * u) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have hbase : 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp c ≤
          max (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp c) (4 / (1 - Real.exp (-2))) :=
        le_max_left _ _
      calc 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖)
          ≤ 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * (Real.exp c * Real.exp (-c * u)) := by
              have hA0 : (0 : ℝ) ≤ 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) := by positivity
              have := mul_le_mul_of_nonneg_left hexp hA0
              linarith
        _ = (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp c) * Real.exp (-c * u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbase (le_of_lt (Real.exp_pos _))
    linarith
  · have hu1' : 1 ≤ u := le_of_lt hu1
    have hdenge : 1 - Real.exp (-2) ≤ 1 - Real.exp (-2 * u) := one_sub_exp_neg_two_ge' hu1'
    have hden0 : 0 < 1 - Real.exp (-2) := by
      have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hsumexp : Real.exp (-2 * u) + Real.exp (-2 * z.re * u) ≤ 2 * Real.exp (-c * u) := by
      rcases le_total z.re 1 with hzl | hzl
      · have hc : c = 2 * z.re := by rw [hcdef, min_eq_right hzl]
        have hE2 : Real.exp (-2 * z.re * u) = Real.exp (-c * u) := by rw [hc]; ring
        have hE1 : Real.exp (-2 * u) ≤ Real.exp (-c * u) := by
          apply Real.exp_le_exp.mpr; rw [hc]; nlinarith
        rw [hE2]; linarith
      · have hc : c = 2 := by rw [hcdef, min_eq_left hzl]; norm_num
        have hE1 : Real.exp (-2 * u) = Real.exp (-c * u) := by rw [hc]
        have hE2 : Real.exp (-2 * z.re * u) ≤ Real.exp (-c * u) := by
          apply Real.exp_le_exp.mpr; rw [hc]; nlinarith
        rw [hE1]; linarith
    have hnum : 2 * ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
        ≤ 4 * Real.exp (-c * u) := by
      have h1 : ‖Complex.exp ((-2 : ℂ) * (u : ℂ))‖ = Real.exp (-2 * u) := by
        rw [Complex.norm_exp]; simp
      have h2 : ‖Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ = Real.exp (-2 * z.re * u) :=
        norm_exp_neg_two_mul z u
      have h3 : ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
          ≤ Real.exp (-2 * u) + Real.exp (-2 * z.re * u) := by
        calc ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
            ≤ ‖Complex.exp ((-2 : ℂ) * (u : ℂ))‖ + ‖Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ :=
              norm_sub_le _ _
          _ = Real.exp (-2 * u) + Real.exp (-2 * z.re * u) := by rw [h1, h2]
      linarith
    have h2 : 2 * ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ /
        (1 - Real.exp (-2 * u)) ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u)) :=
      div_le_div_of_nonneg_right hnum hdenpos.le
    have h3 : 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u))
        ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2)) :=
      div_le_div_of_nonneg_left (by positivity) hden0 hdenge
    calc ‖Kc z u‖ = 2 * ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) -
          Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ / (1 - Real.exp (-2 * u)) := hKc
      _ ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u)) := h2
      _ ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2)) := h3
      _ = 4 / (1 - Real.exp (-2)) * Real.exp (-c * u) := by ring
      _ ≤ max (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp (2 * min 1 z.re))
          (4 / (1 - Real.exp (-2))) * Real.exp (-c * u) := by
          apply mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _))

lemma Kc_continuousOn (z : ℂ) :
    ContinuousOn (fun u : ℝ => Kc z u) (Set.Ioi (0 : ℝ)) := by
  intro u hu
  have hden : 1 - Complex.exp ((-2 : ℂ) * (u : ℂ)) ≠ 0 := ne_one_sub_exp_neg_two_mul u hu
  have hA : ContinuousAt (fun v : ℝ =>
      2 * (Complex.exp ((-2 : ℂ) * (v : ℂ)) - Complex.exp ((-2 : ℂ) * z * (v : ℂ)))) u := by
    fun_prop
  have hB : ContinuousAt (fun v : ℝ => 1 - Complex.exp ((-2 : ℂ) * (v : ℂ))) u := by
    fun_prop
  exact (hA.div hB hden).continuousWithinAt

lemma integrableOn_Kc (z : ℂ) (hz : 0 < z.re) :
    Integrable (Kc z) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  set c : ℝ := 2 * min 1 z.re with hcdef
  have hc : 0 < c := by rw [hcdef]; exact mul_pos two_pos (lt_min zero_lt_one hz)
  let C : ℝ := max (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp c) (4 / (1 - Real.exp (-2)))
  have hint : Integrable (fun u : ℝ => C * Real.exp (-c * u)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := integrableOn_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
    have h2 : Integrable (fun u : ℝ => Real.exp ((-c) * u)) (volume.restrict (Set.Ioi (0 : ℝ))) := h
    simpa [mul_comm] using h2.const_mul C
  have hmeas : AEStronglyMeasurable (Kc z) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Kc_continuousOn z).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' hint hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_Kc_le z hz u hu

lemma u_div_one_sub_exp_neg_two_le (u : ℝ) (hu : 0 < u) :
    u / (1 - Real.exp (-2 * u)) ≤ 16 * (1 + u) := by
  rcases le_or_gt u 1 with hu1 | hu1
  · have hdenge := one_sub_exp_neg_two_ge hu hu1
    have hden := den_pos u hu
    rw [div_le_iff₀ hden]
    nlinarith
  · have hdenge := one_sub_exp_neg_two_ge' (le_of_lt hu1)
    have hden0 : 0 < 1 - Real.exp (-2) := by
      have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have h1 : u / (1 - Real.exp (-2 * u)) ≤ u / (1 - Real.exp (-2)) :=
      div_le_div_of_nonneg_left hu.le hden0 hdenge
    have h2 : u / (1 - Real.exp (-2)) ≤ 2 * u := by
      rw [div_le_iff₀ hden0]
      have : Real.exp (-2) ≤ 1 / 2 := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
        have hpos : 0 < Real.exp 2 := Real.exp_pos 2
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg, inv_eq_one_div]
        exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (by linarith)).trans (by norm_num)
      nlinarith
    nlinarith

lemma integrableOn_u_mul_exp_div (a : ℝ) (ha : 0 < a) :
    Integrable (fun u : ℝ => u * Real.exp (-a * u) / (1 - Real.exp (-2 * u)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let bound : ℝ → ℝ := fun u => 16 * (Real.exp (-a * u) + u * Real.exp (-a * u))
  have hbound : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h1 : Integrable (fun u : ℝ => Real.exp (-a * u)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      integrableOn_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)
    have h2 : Integrable (fun u : ℝ => u * Real.exp (-a * u))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := (1 : ℝ)) (b := a)
        (by norm_num) zero_lt_one ha
      simpa [IntegrableOn] using h
    have := (h1.add h2).const_mul 16
    simpa [bound, add_mul] using this
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => u * Real.exp (-a * u) / (1 - Real.exp (-2 * u)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hden : 1 - Real.exp (-2 * u) ≠ 0 := ne_of_gt (den_pos u hu)
    have hA : ContinuousAt (fun v : ℝ => v * Real.exp (-a * v)) u := by fun_prop
    have hB : ContinuousAt (fun v : ℝ => 1 - Real.exp (-2 * v)) u := by fun_prop
    exact (hA.div hB hden).continuousWithinAt
  refine Integrable.mono' hbound hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hden := den_pos u hu
  have hle := u_div_one_sub_exp_neg_two_le u hu
  have hexp : 0 ≤ Real.exp (-a * u) := (Real.exp_pos _).le
  have hnonneg : 0 ≤ u * Real.exp (-a * u) / (1 - Real.exp (-2 * u)) :=
    div_nonneg (mul_nonneg hu.le hexp) hden.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc u * Real.exp (-a * u) / (1 - Real.exp (-2 * u))
      = (u / (1 - Real.exp (-2 * u))) * Real.exp (-a * u) := by ring
    _ ≤ (16 * (1 + u)) * Real.exp (-a * u) := mul_le_mul_of_nonneg_right hle hexp
    _ = bound u := by simp [bound]; ring

lemma KcD_continuousOn (z : ℂ) :
    ContinuousOn (KcD z) (Set.Ioi (0 : ℝ)) := by
  intro u hu
  have hden : 1 - Complex.exp ((-2 : ℂ) * (u : ℂ)) ≠ 0 := ne_one_sub_exp_neg_two_mul u hu
  have hA : ContinuousAt (fun v : ℝ =>
      4 * (v : ℂ) * Complex.exp ((-2 : ℂ) * z * (v : ℂ))) u := by
    fun_prop
  have hB : ContinuousAt (fun v : ℝ => 1 - Complex.exp ((-2 : ℂ) * (v : ℂ))) u := by
    fun_prop
  exact (hA.div hB hden).continuousWithinAt

lemma integrableOn_KcD (z : ℂ) (hz : 0 < z.re) :
    Integrable (KcD z) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hbase := integrableOn_u_mul_exp_div z.re hz
  have hbound_int : Integrable
      (fun u : ℝ => (4 : ℝ) * (u * Real.exp (-z.re * u) / (1 - Real.exp (-2 * u))))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hbase.const_mul 4
  have hmeas : AEStronglyMeasurable (KcD z) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (KcD_continuousOn z).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' hbound_int hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hdenC := norm_one_sub_exp_neg_two_mul u hu0
  have hdenpos := den_pos u hu0
  have hnormK : ‖KcD z u‖ = 4 * u * Real.exp (-2 * z.re * u) / (1 - Real.exp (-2 * u)) := by
    simp only [KcD, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu0, hdenC, norm_exp_neg_two_mul]
  rw [hnormK]
  have hyp : Real.exp (-2 * z.re * u) ≤ Real.exp (-z.re * u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_pos hz hu0]
  calc 4 * u * Real.exp (-2 * z.re * u) / (1 - Real.exp (-2 * u))
      = 4 * (u * (Real.exp (-2 * z.re * u) / (1 - Real.exp (-2 * u)))) := by ring
    _ ≤ 4 * (u * (Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hyp hdenpos.le) hu0.le
    _ = 4 * (u * Real.exp (-z.re * u) / (1 - Real.exp (-2 * u))) := by ring

lemma Kc_hasDerivAt (z : ℂ) (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun w : ℂ => Kc w u) (KcD z u) z := by
  have hden : 1 - Complex.exp ((-2 : ℂ) * (u : ℂ)) ≠ 0 := ne_one_sub_exp_neg_two_mul u hu
  have hlin : HasDerivAt (fun w : ℂ => (-2 : ℂ) * w * (u : ℂ)) ((-2 : ℂ) * (u : ℂ)) z := by
    have h := ((hasDerivAt_id z).const_mul (-2 : ℂ)).mul_const (u : ℂ)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp ((-2 : ℂ) * w * (u : ℂ)))
      (Complex.exp ((-2 : ℂ) * z * (u : ℂ)) * ((-2 : ℂ) * (u : ℂ))) z := hlin.cexp
  have hconst : HasDerivAt (fun _ : ℂ => Complex.exp ((-2 : ℂ) * (u : ℂ))) 0 z :=
    hasDerivAt_const _ _
  have hnum := (hconst.sub hexp).const_mul (2 : ℂ)
  have hdiv := hnum.div_const (1 - Complex.exp ((-2 : ℂ) * (u : ℂ)))
  have hval : 2 * (0 - Complex.exp ((-2 : ℂ) * z * (u : ℂ)) * ((-2 : ℂ) * (u : ℂ))) /
      (1 - Complex.exp ((-2 : ℂ) * (u : ℂ))) = KcD z u := by
    simp only [KcD]
    ring_nf
  exact hdiv.congr_deriv hval

lemma Fc_hasDerivAt (z : ℂ) (hz : 0 < z.re) :
    HasDerivAt Fc (∫ u in Set.Ioi (0 : ℝ), KcD z u) z := by
  let s : Set ℂ := {w : ℂ | z.re / 2 < w.re}
  have hs_open : IsOpen s := isOpen_lt continuous_const continuous_re
  have hs_mem : s ∈ 𝓝 z := hs_open.mem_nhds (by simp [s]; linarith)
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (Kc w) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [hs_mem] with w hw
    have hwr : 0 < w.re := by simp [s] at hw; linarith
    exact (integrableOn_Kc w hwr).aestronglyMeasurable
  have hF_int : Integrable (Kc z) (volume.restrict (Set.Ioi (0 : ℝ))) := integrableOn_Kc z hz
  have hF'_meas : AEStronglyMeasurable (KcD z) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_KcD z hz).aestronglyMeasurable
  let bound : ℝ → ℝ := fun u => 4 * (u * Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_u_mul_exp_div z.re hz).const_mul 4
  have h_bound : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ s, ‖KcD w u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
    have hu0 : 0 < u := hu
    have hdenC := norm_one_sub_exp_neg_two_mul u hu0
    have hdenpos := den_pos u hu0
    have hwr : z.re / 2 < w.re := hw
    have hnormK : ‖KcD w u‖ = 4 * u * Real.exp (-2 * w.re * u) / (1 - Real.exp (-2 * u)) := by
      simp only [KcD, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hu0, hdenC, norm_exp_neg_two_mul]
    rw [hnormK]
    have hyp : Real.exp (-2 * w.re * u) ≤ Real.exp (-z.re * u) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_pos hu0 (by linarith : 0 < 2 * w.re - z.re)]
    calc 4 * u * Real.exp (-2 * w.re * u) / (1 - Real.exp (-2 * u))
        = 4 * (u * (Real.exp (-2 * w.re * u) / (1 - Real.exp (-2 * u)))) := by ring
      _ ≤ 4 * (u * (Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hyp hdenpos.le) hu0.le
      _ = bound u := by simp [bound]; ring
  have h_diff : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ w ∈ s, HasDerivAt (fun w : ℂ => Kc w u) (KcD w u) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
    exact Kc_hasDerivAt w u hu
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (u : ℝ) => Kc w u) (F' := fun (w : ℂ) (u : ℝ) => KcD w u)
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (bound := bound)
    hs_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

lemma Kc_ofReal (x u : ℝ) : Kc (x : ℂ) u = (Kr x u : ℂ) := by
  simp only [Kc, Kr]
  have h1 : Complex.exp ((-2 : ℂ) * (u : ℂ)) = ↑(Real.exp (-2 * u)) :=
    exp_neg_two_mul_ofReal u
  have h2 : Complex.exp ((-2 : ℂ) * (x : ℂ) * (u : ℂ)) = ↑(Real.exp (-2 * x * u)) := by
    rw [show (-2 : ℂ) * (x : ℂ) * (u : ℂ) = ↑(-2 * x * u) by push_cast; ring, Complex.ofReal_exp]
  rw [h1, h2]
  push_cast
  ring

lemma Fc_ofReal (x : ℝ) : Fc (x : ℂ) = (Fr x : ℂ) := by
  rw [Fc, Fr]
  have h : (fun u : ℝ => Kc (x : ℂ) u) = fun u : ℝ => (Kr x u : ℂ) := by
    ext u
    exact Kc_ofReal x u
  rw [h]
  exact integral_ofReal


/-! ## Part 4: compatibility, identity theorem, and the final real-part statement -/

lemma digamma_real_eq (x : ℝ) (hx : 0 < x) :
    deriv Real.Gamma x / Real.Gamma x = Fr x - γ := by
  rw [← psiR_eq_deriv_div hx, Fr_eq x hx]
  ring

lemma digamma_ofReal (x : ℝ) (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ↑(deriv Real.Gamma x / Real.Gamma x) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hneR : ∀ m : ℕ, x ≠ -(m : ℝ) := by
    intro m hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hCderiv : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ))
      (deriv Complex.Gamma (x : ℂ)) x :=
    (Complex.differentiableAt_Gamma (x : ℂ) hne).hasDerivAt.comp_ofReal
  have hRderiv : HasDerivAt (fun y : ℝ => (Real.Gamma y : ℂ)) (↑(deriv Real.Gamma x)) x :=
    (Real.differentiableAt_Gamma hneR).hasDerivAt.ofReal_comp
  have hRderiv' : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ))
      (↑(deriv Real.Gamma x)) x := by
    have hfun : (fun y : ℝ => Complex.Gamma (y : ℂ)) = fun y : ℝ => (Real.Gamma y : ℂ) := by
      ext y
      exact Complex.Gamma_ofReal y
    rwa [hfun]
  have hderiv_eq : deriv Complex.Gamma (x : ℂ) = ↑(deriv Real.Gamma x) :=
    hCderiv.unique hRderiv'
  rw [Complex.digamma_def, logDeriv_apply, hderiv_eq, Complex.Gamma_ofReal]
  push_cast
  ring

lemma digamma_pos_real (x : ℝ) (hx : 0 < x) :
    Complex.digamma (x : ℂ) = -(γ : ℂ) + Fc (x : ℂ) := by
  rw [digamma_ofReal x hx, digamma_real_eq x hx, Fc_ofReal]
  push_cast
  ring

/-- The open right half-plane. -/
def U : Set ℂ := {z : ℂ | 0 < z.re}

lemma isOpen_U : IsOpen U := isOpen_lt continuous_const continuous_re

lemma preconnected_U : IsPreconnected U := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected

lemma Fc_differentiableOn : DifferentiableOn ℂ Fc U :=
  fun z hz => (Fc_hasDerivAt z hz).differentiableAt.differentiableWithinAt

lemma digamma_differentiableOn : DifferentiableOn ℂ Complex.digamma U := by
  have hGamma_diffOn : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m hm
    have hzre : 0 < z.re := hz
    have hre := congrArg Complex.re hm
    simp at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hderiv_diffOn : DifferentiableOn ℂ (deriv Complex.Gamma) U :=
    hGamma_diffOn.deriv isOpen_U
  intro z hz
  have hGamma_diff : DifferentiableAt ℂ Complex.Gamma z :=
    hGamma_diffOn.differentiableAt (isOpen_U.mem_nhds hz)
  have hderiv_diff : DifferentiableAt ℂ (deriv Complex.Gamma) z :=
    hderiv_diffOn.differentiableAt (isOpen_U.mem_nhds hz)
  have hGamma_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
  have hquot : DifferentiableAt ℂ (fun w => deriv Complex.Gamma w / Complex.Gamma w) z :=
    hderiv_diff.div hGamma_diff hGamma_ne
  have hfun : Complex.digamma = fun w => deriv Complex.Gamma w / Complex.Gamma w := by
    ext w
    rw [Complex.digamma_def, logDeriv_apply]
  rw [hfun]
  exact hquot.differentiableWithinAt

/-- The complex Gauss representation for `Re z > 0`. -/
lemma complex_gauss_identity (z : ℂ) (hz : 0 < z.re) :
    Complex.digamma z = -(γ : ℂ) + Fc z := by
  let f : ℂ → ℂ := Complex.digamma
  let g : ℂ → ℂ := fun z => -(γ : ℂ) + Fc z
  have hf : AnalyticOnNhd ℂ f U := digamma_differentiableOn.analyticOnNhd isOpen_U
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    exact ((differentiableAt_const _).add (Fc_hasDerivAt z hz).differentiableAt).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd isOpen_U
  have heq_pos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ) := by
    intro x hx
    simpa [f, g] using digamma_pos_real x hx
  have hclosure : (1 : ℂ) ∈ closure ({z : ℂ | f z = g z} \ {1}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · constructor
      · exact heq_pos (1 + ε / 2) (by linarith)
      · simp only [Set.mem_singleton_iff]
        intro h
        have hre := congrArg Complex.re h
        norm_num at hre
        linarith
    · rw [dist_eq_norm]
      have hsub : (1 : ℂ) - ((1 + ε / 2 : ℝ) : ℂ) = -((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  have hEqOn := AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure hf hg
    preconnected_U h1U hclosure
  have hzU : z ∈ U := hz
  simpa [f, g] using hEqOn hzU

lemma Kc_re_eq_archK (t u : ℝ) :
    (Kc ((1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I) u).re =
      2 * (Real.exp (-2 * u) - Real.exp (-u / 2) * Real.cos (t * u)) /
        (1 - Real.exp (-2 * u)) := by
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I with hzdef
  have hexp_arg : (-2 : ℂ) * z * (u : ℂ) =
      ((-u / 2 : ℝ) : ℂ) + ((-(t * u) : ℝ) : ℂ) * Complex.I := by
    rw [hzdef]
    push_cast
    ring
  have hden : (1 : ℂ) - Complex.exp ((-2 : ℂ) * (u : ℂ)) = ↑(1 - Real.exp (-2 * u)) := by
    rw [exp_neg_two_mul_ofReal u]
    push_cast
    ring
  have hA : (Complex.exp ((-2 : ℂ) * (u : ℂ))).re = Real.exp (-2 * u) := by
    rw [Complex.exp_re]
    congr 1
    simp [Complex.mul_re]
  have hB : (Complex.exp ((-2 : ℂ) * z * (u : ℂ))).re =
      Real.exp (-u / 2) * Real.cos (t * u) := by
    rw [hexp_arg, Complex.exp_re]
    simp [Real.cos_neg]
  simp only [Kc]
  rw [hden, Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re, hA, hB]
  norm_num

lemma Fc_re_eq_archK (t : ℝ) :
    (Fc ((1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I)).re =
      ∫ u in Set.Ioi (0 : ℝ),
        2 * (Real.exp (-2 * u) - Real.exp (-u / 2) * Real.cos (t * u)) /
          (1 - Real.exp (-2 * u)) := by
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I with hzdef
  have hz : 0 < z.re := by rw [hzdef]; simp
  have hint : IntegrableOn (Kc z) (Set.Ioi (0 : ℝ)) := integrableOn_Kc z hz
  change Complex.reCLM (Fc z) = _
  rw [Fc, ← Complex.reCLM.integral_comp_comm hint]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simp only [Complex.reCLM_apply]
  exact Kc_re_eq_archK t u

/-- **Gauss's digamma representation** in the real-part form needed for the archimedean
identity (4.3). -/
theorem gaussDigamma :
    ∀ t : ℝ, (Complex.digamma (1 / 4 + (t / 2 : ℂ) * Complex.I)).re =
      -Real.eulerMascheroniConstant +
        ∫ u in Set.Ioi (0 : ℝ),
          2 * (Real.exp (-2 * u) - Real.exp (-u / 2) * Real.cos (t * u)) /
            (1 - Real.exp (-2 * u)) := by
  intro t
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I with hzdef
  have hz : 0 < z.re := by rw [hzdef]; simp
  have h := congrArg Complex.re (complex_gauss_identity z hz)
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h
  rw [Fc_re_eq_archK t] at h
  exact h

end

end GaussConvex

#print axioms GaussConvex.gaussDigamma
#print axioms GaussConvex.complex_gauss_identity
#print axioms GaussConvex.Fr_eq
