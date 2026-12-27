import Base
open Real Filter MeasureTheory Complex
open scoped Topology

namespace GaussProof

noncomputable section

/-- Cut-off approximation factor `(1 - x/n)^n` appearing in the Euler limit formula. -/
def gammaSeqFactor (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ (n : ℝ) then (1 - x / (n : ℝ)) ^ n else 0

lemma measurable_gammaSeqFactor (n : ℕ) : Measurable (gammaSeqFactor n) := by
  unfold gammaSeqFactor
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

lemma continuous_gammaSeqFactor {n : ℕ} (hn : n ≠ 0) : Continuous (gammaSeqFactor n) := by
  unfold gammaSeqFactor
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
  intro x hx
  subst hx
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp [hnR, hn]

lemma GammaSeq_eq_integral_Ioi {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    Complex.GammaSeq z n =
      ∫ x : ℝ in Set.Ioi 0, (gammaSeqFactor n x : ℂ) * (x : ℂ) ^ (z - 1) := by
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hz hn,
    intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  have h1 : (∫ x : ℝ in Set.Ioc 0 (n : ℝ),
        (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (z - 1))
      = ∫ x : ℝ in Set.Ioi 0,
        (Set.Ioc 0 (n : ℝ)).indicator
          (fun x : ℝ => (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)) x := by
    rw [← Measure.restrict_restrict_of_subset
      (s := Set.Ioc 0 (n : ℝ)) (t := Set.Ioi (0 : ℝ)) (by
        intro x hx; exact hx.1)]
    rw [← MeasureTheory.integral_indicator
      (μ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) measurableSet_Ioc]
  rw [h1]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  by_cases hxn : x ≤ (n : ℝ)
  · have hxIoc : x ∈ Set.Ioc (0 : ℝ) (n : ℝ) := ⟨hx, hxn⟩
    simp only [Set.indicator_of_mem hxIoc, gammaSeqFactor, if_pos hxn]
  · have hxnot : x ∉ Set.Ioc (0 : ℝ) (n : ℝ) := fun h => hxn h.2
    simp only [Set.indicator_of_notMem hxnot, gammaSeqFactor, if_neg hxn, Complex.ofReal_zero,
      zero_mul]

lemma Gamma_eq_integral_Ioi {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z =
      ∫ x : ℝ in Set.Ioi 0, (Real.exp (-x) : ℂ) * (x : ℂ) ^ (z - 1) := by
  rw [Complex.Gamma_eq_integral hz]
  rfl


lemma abs_gammaSeqFactor_sub_exp_le (n : ℕ) (x : ℝ) (hx : 0 < x) :
    |gammaSeqFactor n x - Real.exp (-x)| ≤ Real.exp (-x / 2) := by
  unfold gammaSeqFactor
  by_cases hxn : x ≤ (n : ℝ)
  · rw [if_pos hxn]
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hx hxn
    have hbase : 0 ≤ 1 - x / (n : ℝ) := by
      rw [sub_nonneg]
      exact (div_le_one hnpos).mpr hxn
    have hle : (1 - x / (n : ℝ)) ^ n ≤ Real.exp (-x) :=
      Real.one_sub_div_pow_le_exp_neg hxn
    have hnonneg : 0 ≤ (1 - x / (n : ℝ)) ^ n := pow_nonneg hbase n
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have he : Real.exp (-x) ≤ Real.exp (-x / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  · rw [if_neg hxn, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [not_le.mp hxn])

lemma tendsto_gammaSeqFactor (x : ℝ) :
    Tendsto (fun n : ℕ => gammaSeqFactor n x) atTop (𝓝 (Real.exp (-x))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-x)).congr' ?_
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  rw [Nat.ceil_le] at hn
  have hxle : x ≤ (n : ℝ) := hn
  simp only [gammaSeqFactor, if_pos hxle]
  congr 1
  ring

lemma tendsto_integral_gammaSeqFactor_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => ∫ x : ℝ in Set.Ioi 0,
      |gammaSeqFactor n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1)))
      atTop (𝓝 0) := by
  let bound : ℝ → ℝ := fun x => Real.exp (-x / 2) * (x ^ (a - 1) + x ^ (b - 1))
  have hbound_int : Integrable bound ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    have ha_int : IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-x / 2))
        (Set.Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := a - 1)
        (b := (1 / 2 : ℝ)) (by linarith) (by norm_num) (by norm_num)
      convert h using 1
      ext x
      rw [Real.rpow_one]
      ring_nf
    have hb_int : IntegrableOn (fun x : ℝ => x ^ (b - 1) * Real.exp (-x / 2))
        (Set.Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := b - 1)
        (b := (1 / 2 : ℝ)) (by linarith) (by norm_num) (by norm_num)
      convert h using 1
      ext x
      rw [Real.rpow_one]
      ring_nf
    have hsum := ha_int.add hb_int
    refine hsum.congr ?_
    filter_upwards with x
    simp only [bound, Pi.add_apply]
    ring
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x : ℝ => |gammaSeqFactor n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1)))
      ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    intro n
    apply Measurable.aestronglyMeasurable
    have h1 : Measurable (fun x : ℝ => |gammaSeqFactor n x - Real.exp (-x)|) :=
      (((measurable_gammaSeqFactor n).sub (by fun_prop)).abs)
    have h2 : Measurable (fun x : ℝ => x ^ (a - 1) + x ^ (b - 1)) := by fun_prop
    exact h1.mul h2
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ioi 0)),
      ‖(|gammaSeqFactor n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1)))‖ ≤ bound x := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    have hsumnonneg : 0 ≤ x ^ (a - 1) + x ^ (b - 1) := by
      have h1 : 0 ≤ x ^ (a - 1) := Real.rpow_nonneg hx.le _
      have h2 : 0 ≤ x ^ (b - 1) := Real.rpow_nonneg hx.le _
      linarith
    rw [abs_of_nonneg hsumnonneg]
    exact mul_le_mul_of_nonneg_right (abs_gammaSeqFactor_sub_exp_le n x hx) hsumnonneg
  have hlim : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ioi 0)),
      Tendsto (fun n : ℕ => |gammaSeqFactor n x - Real.exp (-x)| *
          (x ^ (a - 1) + x ^ (b - 1))) atTop (𝓝 0) := by
    filter_upwards with x
    have h1 : Tendsto (fun n : ℕ => |gammaSeqFactor n x - Real.exp (-x)|) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => Real.exp (-x)) atTop (𝓝 (Real.exp (-x))) :=
        tendsto_const_nhds
      have h := ((tendsto_gammaSeqFactor x).sub hconst).abs
      simpa using h
    simpa using h1.mul_const (x ^ (a - 1) + x ^ (b - 1))
  have h := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := (volume : Measure ℝ).restrict (Set.Ioi 0))
    (bound := bound)
    (F := fun n : ℕ => fun x : ℝ =>
      |gammaSeqFactor n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1)))
    (f := fun _ : ℝ => (0 : ℝ)) hmeas hbound_int hbound hlim
  simpa using h


lemma abs_gammaSeqFactor_le_one (n : ℕ) (x : ℝ) (hx : 0 < x) :
    |gammaSeqFactor n x| ≤ 1 := by
  unfold gammaSeqFactor
  by_cases hxn : x ≤ (n : ℝ)
  · rw [if_pos hxn]
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hx hxn
    have hbase0 : 0 ≤ 1 - x / (n : ℝ) := by
      rw [sub_nonneg]
      exact (div_le_one hnpos).mpr hxn
    have hbase1 : 1 - x / (n : ℝ) ≤ 1 := by
      have : 0 ≤ x / (n : ℝ) := div_nonneg hx.le hnpos.le
      linarith
    rw [abs_of_nonneg (pow_nonneg hbase0 n)]
    exact pow_le_one₀ hbase0 hbase1
  · rw [if_neg hxn, abs_zero]
    norm_num

lemma rpow_sub_one_le_add_of_le {x a b c : ℝ} (hx : 0 < x) (hac : a ≤ c) (hcb : c ≤ b) :
    x ^ (c - 1) ≤ x ^ (a - 1) + x ^ (b - 1) := by
  by_cases hx1 : 1 ≤ x
  · have h : x ^ (c - 1) ≤ x ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h2 : 0 ≤ x ^ (a - 1) := Real.rpow_nonneg hx.le _
    linarith
  · have hx1' : x ≤ 1 := le_of_not_ge hx1
    have h : x ^ (c - 1) ≤ x ^ (a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1' (by linarith)
    have h2 : 0 ≤ x ^ (b - 1) := Real.rpow_nonneg hx.le _
    linarith

lemma norm_GammaSeq_sub_Gamma_le {z : ℂ} (hz : 0 < z.re) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ z.re) (hzb : z.re ≤ b) {n : ℕ} (hn : n ≠ 0) :
    ‖Complex.GammaSeq z n - Complex.Gamma z‖ ≤
      ∫ x : ℝ in Set.Ioi 0,
        |gammaSeqFactor n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1)) := by
  rw [GammaSeq_eq_integral_Ioi hz hn, Gamma_eq_integral_Ioi hz]
  let f : ℝ → ℂ := fun x => (gammaSeqFactor n x : ℂ) * (x : ℂ) ^ (z - 1)
  let g : ℝ → ℂ := fun x => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (z - 1)
  change ‖(∫ x : ℝ in Set.Ioi 0, f x) - (∫ x : ℝ in Set.Ioi 0, g x)‖ ≤ _
  have hg : Integrable g ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    simpa [g, IntegrableOn] using Complex.GammaIntegral_convergent (s := z) hz
  have hf : Integrable f ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    have hbase : Integrable (fun x : ℝ => Real.exp (-x) * x ^ (z.re - 1))
        ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
      Real.GammaIntegral_convergent hz
    have hbound : Integrable (fun x : ℝ => Real.exp (n : ℝ) *
        (Real.exp (-x) * x ^ (z.re - 1))) ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
      hbase.const_mul _
    refine hbound.mono' ?_ ?_
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      intro x hx
      have hxpos : 0 < x := hx
      have hfac : ContinuousAt (gammaSeqFactor n) x :=
        (continuous_gammaSeqFactor hn).continuousAt
      have hcpow : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (z - 1)) x := by
        have h := continuousAt_cpow_const (a := (x : ℂ)) (b := z - 1)
          (Complex.ofReal_mem_slitPlane.mpr hxpos)
        exact h.comp (Complex.continuous_ofReal.continuousAt)
      exact (Complex.continuous_ofReal.continuousAt.comp hfac).mul hcpow |>.continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxpos : 0 < x := hx
      by_cases hxn : x ≤ (n : ℝ)
      · have hfac := abs_gammaSeqFactor_le_one n x hxpos
        have hcpow_norm : ‖(x : ℂ) ^ (z - 1)‖ = x ^ (z.re - 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re]
        have hxr : 0 ≤ x ^ (z.re - 1) := Real.rpow_nonneg hx.le _
        have h1 : ‖f x‖ ≤ x ^ (z.re - 1) := by
          simp only [f, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, hcpow_norm]
          simpa using mul_le_mul_of_nonneg_right hfac hxr
        have h2 : x ^ (z.re - 1) ≤ Real.exp (n : ℝ) * (Real.exp (-x) * x ^ (z.re - 1)) := by
          have he : (1 : ℝ) ≤ Real.exp (n : ℝ) * Real.exp (-x) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by linarith)
          calc x ^ (z.re - 1) = 1 * x ^ (z.re - 1) := (one_mul _).symm
            _ ≤ (Real.exp (n : ℝ) * Real.exp (-x)) * x ^ (z.re - 1) :=
                mul_le_mul_of_nonneg_right he hxr
            _ = Real.exp (n : ℝ) * (Real.exp (-x) * x ^ (z.re - 1)) := by ring
        exact h1.trans h2
      · have hzero : gammaSeqFactor n x = 0 := by
          simp only [gammaSeqFactor, if_neg hxn]
        simp only [f, hzero, Complex.ofReal_zero, zero_mul, norm_zero]
        have hxr : 0 ≤ x ^ (z.re - 1) := Real.rpow_nonneg hx.le _
        positivity
  have hsub : (∫ x : ℝ in Set.Ioi 0, f x) - (∫ x : ℝ in Set.Ioi 0, g x)
      = ∫ x : ℝ in Set.Ioi 0, (f x - g x) := by
    rw [MeasureTheory.integral_sub hf hg]
  calc ‖(∫ x : ℝ in Set.Ioi 0, f x) - (∫ x : ℝ in Set.Ioi 0, g x)‖
      = ‖∫ x : ℝ in Set.Ioi 0, (f x - g x)‖ := by rw [hsub]
    _ ≤ ∫ x : ℝ in Set.Ioi 0, ‖f x - g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ in Set.Ioi 0,
          |gammaSeqFactor n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1)) := by
        have hbound_int : Integrable (fun x : ℝ =>
            |gammaSeqFactor n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1)))
            ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
          have hdom : Integrable (fun x : ℝ =>
              Real.exp (-x / 2) * (x ^ (a - 1) + x ^ (b - 1)))
              ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
            have ha_int : IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-x / 2))
                (Set.Ioi 0) := by
              have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := a - 1)
                (b := (1 / 2 : ℝ)) (by linarith) (by norm_num) (by norm_num)
              convert h using 1
              ext x
              rw [Real.rpow_one]
              ring_nf
            have hb_int : IntegrableOn (fun x : ℝ => x ^ (b - 1) * Real.exp (-x / 2))
                (Set.Ioi 0) := by
              have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := b - 1)
                (b := (1 / 2 : ℝ)) (by linarith) (by norm_num) (by norm_num)
              convert h using 1
              ext x
              rw [Real.rpow_one]
              ring_nf
            have hsum := ha_int.add hb_int
            refine hsum.congr ?_
            filter_upwards with x
            simp only [Pi.add_apply]
            ring
          refine hdom.mono' ?_ ?_
          · apply Measurable.aestronglyMeasurable
            have h1 : Measurable (fun x : ℝ => |gammaSeqFactor n x - Real.exp (-x)|) :=
              (((measurable_gammaSeqFactor n).sub (by fun_prop)).abs)
            have h2 : Measurable (fun x : ℝ => x ^ (a - 1) + x ^ (b - 1)) := by fun_prop
            exact h1.mul h2
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [Real.norm_eq_abs, abs_mul, abs_abs]
            have h2 : 0 ≤ x ^ (a - 1) + x ^ (b - 1) := by
              have := Real.rpow_nonneg hx.le (a - 1)
              have := Real.rpow_nonneg hx.le (b - 1)
              linarith
            rw [abs_of_nonneg h2]
            exact mul_le_mul_of_nonneg_right (abs_gammaSeqFactor_sub_exp_le n x hx) h2
        have hfsub : Integrable (fun x : ℝ => ‖f x - g x‖)
            ((volume : Measure ℝ).restrict (Set.Ioi 0)) := (hf.sub hg).norm
        refine MeasureTheory.integral_mono_ae hfsub hbound_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hxpos : 0 < x := hx
        have heq : f x - g x =
            ((gammaSeqFactor n x - Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (z - 1) := by
          simp only [f, g, Complex.ofReal_sub]
          ring
        rw [heq, Complex.norm_mul, Complex.norm_real,
          Complex.norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re]
        have hle := rpow_sub_one_le_add_of_le hxpos hab hzb
        have h1 : 0 ≤ |gammaSeqFactor n x - Real.exp (-x)| := abs_nonneg _
        exact mul_le_mul_of_nonneg_left hle h1



lemma differentiableOn_GammaSeq (n : ℕ) :
    DifferentiableOn ℂ (fun w : ℂ => Complex.GammaSeq w n) {z : ℂ | 0 < z.re} := by
  by_cases hn : n = 0
  · subst hn
    refine (differentiableOn_const (0 : ℂ)).congr ?_
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h; rw [h] at hw; simp at hw
    simp [Complex.GammaSeq, Complex.zero_cpow hw0, hw0]
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hnum : DifferentiableOn ℂ (fun w : ℂ => (n : ℂ) ^ w * ((n.factorial : ℕ) : ℂ))
        {z : ℂ | 0 < z.re} := by
      refine DifferentiableOn.mul ?_ (differentiableOn_const ((n.factorial : ℕ) : ℂ))
      intro w hw
      exact (DifferentiableAt.const_cpow (f := fun w : ℂ => w) (c := (n : ℂ))
        differentiableAt_id (Or.inl hnC)).differentiableWithinAt
    have hden : DifferentiableOn ℂ
        (fun w : ℂ => ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) {z : ℂ | 0 < z.re} := by
      refine DifferentiableOn.fun_finsetProd ?_
      intro j hj
      intro w hw
      exact (differentiableAt_id.add_const (j : ℂ)).differentiableWithinAt
    have hne : ∀ w ∈ {z : ℂ | 0 < z.re},
        (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) ≠ 0 := by
      intro w hw
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro j hj
      have hwre : 0 < w.re := hw
      have hrew : 0 < (w + (j : ℂ)).re := by
        rw [Complex.add_re]
        have hjre : ((j : ℂ)).re = (j : ℝ) := by simp
        rw [hjre]
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      intro hzero
      rw [hzero] at hrew
      simp at hrew
    have h := hnum.div hden hne
    refine h.congr ?_
    intro w hw
    simp [Complex.GammaSeq, Pi.div_apply]


lemma logDeriv_const_cpow {c w : ℂ} (hc : c ≠ 0) :
    logDeriv (fun z : ℂ => c ^ z) w = Complex.log c := by
  have hderiv := Complex.deriv_const_cpow (f := fun z : ℂ => z) (x := w)
    differentiableAt_id c
  simp only [deriv_id'', mul_one] at hderiv
  rw [logDeriv_apply, hderiv]
  have hne : c ^ w ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hc]
    exact Complex.exp_ne_zero _
  field_simp [hne]

lemma logDeriv_add_const (c z : ℂ) :
    logDeriv (fun w : ℂ => w + c) z = (z + c)⁻¹ := by
  rw [logDeriv_apply]
  have h : HasDerivAt (fun w : ℂ => w + c) 1 z := by
    simpa using (hasDerivAt_id z).add_const c
  rw [h.deriv]
  simp [one_div]

lemma logDeriv_GammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    logDeriv (fun w : ℂ => Complex.GammaSeq w n) z =
      Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹ := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hEq : (fun w : ℂ => Complex.GammaSeq w n) =
      fun w : ℂ => ((n : ℂ) ^ w * ((n.factorial : ℕ) : ℂ)) /
        (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) := by
    ext w
    rfl
  rw [hEq]
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hcpow_ne : (n : ℂ) ^ z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hnC]
    exact Complex.exp_ne_zero _
  have hnum_ne : (n : ℂ) ^ z * ((n.factorial : ℕ) : ℂ) ≠ 0 := mul_ne_zero hcpow_ne hfac
  have hden_ne : (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro j hj
    have hrew : 0 < (z + (j : ℂ)).re := by
      rw [Complex.add_re]
      have hjre : ((j : ℂ)).re = (j : ℝ) := by simp
      rw [hjre]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    intro hzero
    rw [hzero] at hrew
    simp at hrew
  have hnum_diff : DifferentiableAt ℂ
      (fun w : ℂ => (n : ℂ) ^ w * ((n.factorial : ℕ) : ℂ)) z :=
    (DifferentiableAt.const_cpow (f := fun w : ℂ => w) (c := (n : ℂ))
      differentiableAt_id (Or.inl hnC)).mul_const _
  have hden_diff : DifferentiableAt ℂ
      (fun w : ℂ => ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) z :=
    DifferentiableAt.fun_finsetProd (fun j hj => differentiableAt_id.add_const (j : ℂ))
  rw [logDeriv_div z hnum_ne hden_ne hnum_diff hden_diff]
  rw [logDeriv_mul_const z ((n.factorial : ℕ) : ℂ) hfac]
  rw [logDeriv_const_cpow hnC]
  rw [logDeriv_prod (s := Finset.range (n + 1)) (f := fun j : ℕ => fun w : ℂ => w + (j : ℂ))
    (x := z)
    (fun j hj => by
      have hrew : 0 < (z + (j : ℂ)).re := by
        rw [Complex.add_re]
        have hjre : ((j : ℂ)).re = (j : ℝ) := by simp
        rw [hjre]
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      intro hzero
      rw [hzero] at hrew
      simp at hrew)
    (fun j hj => differentiableAt_id.add_const (j : ℂ))]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact logDeriv_add_const (j : ℂ) z


lemma GammaSeq_tendstoLocallyUniformlyOn :
    TendstoLocallyUniformlyOn (fun n : ℕ => fun z : ℂ => Complex.GammaSeq z n)
      Complex.Gamma atTop {z : ℂ | 0 < z.re} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z0 hz0
  have hz0pos : 0 < z0.re := hz0
  let t : Set ℂ := Metric.ball z0 (z0.re / 2)
  refine ⟨t, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z0 (by linarith)), ?_⟩
  let a : ℝ := z0.re / 2
  let b : ℝ := 3 * z0.re / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hlim := tendsto_integral_gammaSeqFactor_bound a b ha hb
  have hε_event : ∀ᶠ n : ℕ in atTop,
      (∫ x : ℝ in Set.Ioi 0,
        |gammaSeqFactor n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1))) < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  filter_upwards [hε_event, eventually_ge_atTop 1] with n hn hn1 z hz
  have hzre_bounds : |z.re - z0.re| < z0.re / 2 := by
    have hdist : ‖z - z0‖ < z0.re / 2 := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hz
    have h := Complex.abs_re_le_norm (z - z0)
    rw [Complex.sub_re] at h
    exact lt_of_le_of_lt h hdist
  rw [abs_lt] at hzre_bounds
  have hzre_pos : 0 < z.re := by linarith [hzre_bounds.1]
  have hza : a ≤ z.re := by dsimp [a]; linarith [hzre_bounds.1]
  have hzb : z.re ≤ b := by dsimp [b]; linarith [hzre_bounds.2]
  have hn0 : n ≠ 0 := by omega
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt (norm_GammaSeq_sub_Gamma_le hzre_pos ha hza hzb hn0) hn


lemma summable_digammaSeries {z : ℂ} (hz : 0 < z.re) :
    Summable (fun j : ℕ => ((j : ℂ) + 1)⁻¹ - (z + (j : ℂ))⁻¹) := by
  have hg : Summable (fun j : ℕ => (2 * ‖z - 1‖) * (((j : ℝ) ^ 2)⁻¹)) :=
    ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [eventually_ge_atTop (⌈2 * ‖z‖⌉₊ + 1)] with j hj
  have hj_ge_nat : ⌈2 * ‖z‖⌉₊ ≤ j := by omega
  have hj_ge : 2 * ‖z‖ ≤ (j : ℝ) := Nat.ceil_le.mp hj_ge_nat
  have hjpos : (0 : ℝ) < (j : ℝ) := by
    have h1 : (1 : ℕ) ≤ j := by
      have : (0 : ℕ) ≤ ⌈2 * ‖z‖⌉₊ := Nat.zero_le _
      omega
    exact_mod_cast h1
  have hnorm_zj : (j : ℝ) / 2 ≤ ‖z + (j : ℂ)‖ := by
    have h1 : ‖(j : ℂ)‖ ≤ ‖z + (j : ℂ)‖ + ‖z‖ := by
      calc ‖(j : ℂ)‖ = ‖(z + (j : ℂ)) - z‖ := by ring_nf
        _ ≤ ‖z + (j : ℂ)‖ + ‖z‖ := norm_sub_le _ _
    rw [Complex.norm_natCast] at h1
    linarith
  have h1 : (j : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < ((j : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
      linarith
    intro hzero
    rw [hzero] at this
    simp at this
  have h2 : z + (j : ℂ) ≠ 0 := by
    have hre : 0 < (z + (j : ℂ)).re := by
      rw [Complex.add_re]
      have hjre : ((j : ℂ)).re = (j : ℝ) := by simp
      rw [hjre]
      linarith
    intro hzero
    rw [hzero] at hre
    simp at hre
  have heq : ((j : ℂ) + 1)⁻¹ - (z + (j : ℂ))⁻¹ =
      (z - 1) / (((j : ℂ) + 1) * (z + (j : ℂ))) := by
    field_simp [h1, h2]
    ring
  rw [heq, norm_div, norm_mul]
  have hden1 : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
    have hcast : (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_natCast]
    push_cast
    ring
  rw [hden1]
  have hdenpos : 0 < ((j : ℝ) + 1) * ‖z + (j : ℂ)‖ :=
    mul_pos (by linarith) (by linarith)
  have hge : ((j : ℝ) ^ 2) / 2 ≤ ((j : ℝ) + 1) * ‖z + (j : ℂ)‖ := by
    have hmul : (j : ℝ) * ((j : ℝ) / 2) ≤ ((j : ℝ) + 1) * ‖z + (j : ℂ)‖ :=
      mul_le_mul (by linarith) hnorm_zj (by positivity) (by linarith)
    nlinarith
  have hmain : ‖z - 1‖ / (((j : ℝ) + 1) * ‖z + (j : ℂ)‖) ≤
      ‖z - 1‖ / (((j : ℝ) ^ 2) / 2) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hge
  refine hmain.trans_eq ?_
  have hj2 : ((j : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp [hj2]

lemma GammaSeq_logDeriv_tendsto_digamma {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => logDeriv (fun w : ℂ => Complex.GammaSeq w n) z) atTop
      (𝓝 (Complex.digamma z)) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h := Complex.logDeriv_tendsto (s := {z : ℂ | 0 < z.re}) hopen hz
    GammaSeq_tendstoLocallyUniformlyOn (Eventually.of_forall differentiableOn_GammaSeq)
    (Complex.Gamma_ne_zero_of_re_pos hz)
  simpa [Complex.digamma_def] using h

lemma sum_range_inv_nat_cast (m : ℕ) :
    (∑ j ∈ Finset.range m, ((j : ℂ) + 1)⁻¹) = ((harmonic m : ℚ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, harmonic_succ]
      push_cast
      ring

lemma tendsto_log_sub_harmonic_real :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) - ((harmonic (n + 1) : ℚ) : ℝ)) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  have h1 : Tendsto (fun n : ℕ => ((harmonic (n + 1) : ℚ) : ℝ) - Real.log ((n : ℝ) + 1))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_log_comp_add_sub_log 1).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using h
  have h3 := h1.add h2
  have h4 := h3.neg
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h4

lemma tendsto_log_sub_harmonic_complex :
    Tendsto (fun n : ℕ => Complex.log (n : ℂ) - ((harmonic (n + 1) : ℚ) : ℂ)) atTop
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
  have hC : Tendsto (fun n : ℕ =>
      (((Real.log (n : ℝ) - ((harmonic (n + 1) : ℚ) : ℝ)) : ℝ) : ℂ)) atTop
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have h := (Complex.continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp
      tendsto_log_sub_harmonic_real
    simpa [Function.comp_def] using h
  refine hC.congr' ?_
  filter_upwards with n
  rw [Complex.ofReal_sub, Complex.ofReal_log (Nat.cast_nonneg n)]
  push_cast
  ring

lemma digamma_eq_series {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) +
      ∑' j : ℕ, (((j : ℂ) + 1)⁻¹ - (z + (j : ℂ))⁻¹) := by
  let T : ℕ → ℂ := fun j => ((j : ℂ) + 1)⁻¹ - (z + (j : ℂ))⁻¹
  have hsumm : Summable T := summable_digammaSeries hz
  have hTs : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, T j) atTop (𝓝 (∑' j, T j)) :=
    hsumm.hasSum.tendsto_sum_nat
  have hTshift : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), T j) atTop
      (𝓝 (∑' j, T j)) := by
    have h := hTs.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h
  have hconst := tendsto_log_sub_harmonic_complex
  have hsum := hTshift.add hconst
  have hlim : Tendsto (fun n : ℕ => Complex.log (n : ℂ) -
      ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹) atTop
      (𝓝 ((∑' j, T j) + (-(Real.eulerMascheroniConstant : ℂ)))) := by
    refine hsum.congr' ?_
    filter_upwards with n
    dsimp only [T]
    rw [Finset.sum_sub_distrib, ← sum_range_inv_nat_cast (n + 1)]
    ring
  have hlog := GammaSeq_logDeriv_tendsto_digamma hz
  have hlog_event : Tendsto (fun n : ℕ => Complex.log (n : ℂ) -
      ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹) atTop (𝓝 (Complex.digamma z)) := by
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    rw [logDeriv_GammaSeq hz hn0]
  have heq := tendsto_nhds_unique hlim hlog_event
  change Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) + ∑' j : ℕ, T j
  rw [← heq]
  ring



/-- The complex point `1/4 + i t / 2`. -/
def Zt (t : ℝ) : ℂ := 1 / 4 + (t / 2 : ℂ) * Complex.I

lemma Zt_re (t : ℝ) : (Zt t).re = 1 / 4 := by
  simp [Zt]

lemma Zt_re_pos (t : ℝ) : 0 < (Zt t).re := by
  rw [Zt_re]; norm_num

lemma two_mul_Zt (t : ℝ) : (2 : ℂ) * Zt t = 1 / 2 + (t : ℂ) * Complex.I := by
  simp only [Zt]
  ring

lemma exp_neg_two_Zt_mul (t x : ℝ) :
    Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ)) =
      (Real.exp (-x / 2) : ℂ) * Complex.exp (Complex.I * (-(t * x) : ℝ)) := by
  rw [show -(2 : ℂ) * Zt t * (x : ℂ) =
      ((-x / 2 : ℝ) : ℂ) + Complex.I * ((-(t * x) : ℝ) : ℂ) by
    simp only [Zt]; push_cast; ring]
  rw [Complex.exp_add, Complex.ofReal_exp]

lemma exp_neg_two_mul_eq (x : ℝ) :
    Complex.exp (-(2 : ℂ) * (x : ℂ)) = (Real.exp (-2 * x) : ℂ) := by
  rw [show -(2 : ℂ) * (x : ℂ) = ((-2 * x : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_exp]

lemma norm_exp_neg_two_mul_sub_exp_neg_two_Zt_mul (t x : ℝ) (hx : 0 < x) :
    ‖Complex.exp (-(2 : ℂ) * (x : ℂ)) - Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ))‖ ≤
      (3 / 2 + |t|) * x * Real.exp (-x / 2) := by
  rw [exp_neg_two_mul_eq, exp_neg_two_Zt_mul]
  -- write as sum
  have hsplit : (Real.exp (-2 * x) : ℂ) -
      (Real.exp (-x / 2) : ℂ) * Complex.exp (Complex.I * (-(t * x) : ℝ)) =
      (((Real.exp (-2 * x) - Real.exp (-x / 2)) : ℝ) : ℂ) +
        (Real.exp (-x / 2) : ℂ) * (1 - Complex.exp (Complex.I * (-(t * x) : ℝ))) := by
    push_cast
    ring
  rw [hsplit]
  have h1 : ‖(((Real.exp (-2 * x) - Real.exp (-x / 2)) : ℝ) : ℂ)‖ ≤
      (3 / 2) * x * Real.exp (-x / 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hle : Real.exp (-2 * x) ≤ Real.exp (-x / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpos : 0 < Real.exp (-x / 2) := Real.exp_pos _
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hfactor : Real.exp (-x / 2) - Real.exp (-2 * x) =
        Real.exp (-x / 2) * (1 - Real.exp (-(3 / 2) * x)) := by
      have hexp : Real.exp (-x / 2) * Real.exp (-(3 / 2) * x) = Real.exp (-2 * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [mul_sub, mul_one, hexp]
    rw [hfactor]
    have hbound : 1 - Real.exp (-(3 / 2) * x) ≤ (3 / 2) * x := by
      have h := Real.add_one_le_exp (-(3 / 2) * x)
      linarith
    have hcoef : 0 ≤ Real.exp (-x / 2) := hpos.le
    have hx0 : 0 ≤ (3 / 2) * x := by positivity
    calc Real.exp (-x / 2) * (1 - Real.exp (-(3 / 2) * x))
        ≤ Real.exp (-x / 2) * ((3 / 2) * x) := mul_le_mul_of_nonneg_left hbound hcoef
      _ = (3 / 2) * x * Real.exp (-x / 2) := by ring
  have h2 : ‖(Real.exp (-x / 2) : ℂ) * (1 - Complex.exp (Complex.I * (-(t * x) : ℝ)))‖ ≤
      Real.exp (-x / 2) * (|t| * x) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hsub : ‖1 - Complex.exp (Complex.I * (-(t * x) : ℝ))‖ ≤ |t * x| := by
      rw [← norm_neg, neg_sub]
      have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(t * x))
      simpa using h
    have hcompile : |t * x| = |t| * x := by
      rw [abs_mul, abs_of_pos hx]
    rw [hcompile] at hsub
    exact mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
  calc ‖(((Real.exp (-2 * x) - Real.exp (-x / 2)) : ℝ) : ℂ) +
        (Real.exp (-x / 2) : ℂ) * (1 - Complex.exp (Complex.I * (-(t * x) : ℝ)))‖
      ≤ ‖(((Real.exp (-2 * x) - Real.exp (-x / 2)) : ℝ) : ℂ)‖ +
          ‖(Real.exp (-x / 2) : ℂ) * (1 - Complex.exp (Complex.I * (-(t * x) : ℝ)))‖ :=
        norm_add_le _ _
    _ ≤ (3 / 2) * x * Real.exp (-x / 2) + Real.exp (-x / 2) * (|t| * x) := add_le_add h1 h2
    _ = (3 / 2 + |t|) * x * Real.exp (-x / 2) := by ring


/-- Term `n` in the geometric expansion of the complex archimedean kernel. -/
def Gterm (t : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  2 * (Complex.exp ((-(2 : ℂ) * ((n : ℂ) + 1)) * (x : ℂ)) -
       Complex.exp ((-(2 : ℂ) * ((n : ℂ) + Zt t)) * (x : ℂ)))

/-- The complex archimedean kernel whose real part is `Arch.archK`. -/
def archComplexK (t x : ℝ) : ℂ :=
  2 * (Complex.exp (-(2 : ℂ) * (x : ℂ)) - Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ))) /
    (1 - Complex.exp (-(2 : ℂ) * (x : ℂ)))

lemma integral_exp_factor (a : ℂ) (ha : a.re < 0) :
    ∫ x : ℝ in Set.Ioi 0, Complex.exp (a * (x : ℂ)) = -a⁻¹ := by
  have h := integral_exp_mul_complex_Ioi (a := a) ha 0
  simpa [div_eq_mul_inv] using h

lemma integral_Gterm (t : ℝ) (n : ℕ) :
    ∫ x : ℝ in Set.Ioi 0, Gterm t n x =
      ((n : ℂ) + 1)⁻¹ - (Zt t + (n : ℂ))⁻¹ := by
  unfold Gterm
  have ha1 : (-(2 : ℂ) * ((n : ℂ) + 1)).re < 0 := by
    have hre : (-(2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      rw [show (-(2 : ℂ) * ((n : ℂ) + 1)) = ((-2 * ((n : ℝ) + 1) : ℝ) : ℂ) by
        push_cast; ring]
      simp
    rw [hre]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have ha2 : (-(2 : ℂ) * ((n : ℂ) + Zt t)).re < 0 := by
    have hre : (-(2 : ℂ) * ((n : ℂ) + Zt t)).re = -2 * ((n : ℝ) + 1 / 4) := by
      rw [show (-(2 : ℂ) * ((n : ℂ) + Zt t)) =
          ((-2 : ℝ) : ℂ) * (((n : ℝ) : ℂ) + Zt t) by push_cast; ring]
      rw [Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.natCast_re, Zt_re]
      ring
    rw [hre]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h1 : IntegrableOn (fun x : ℝ => Complex.exp ((-(2 : ℂ) * ((n : ℂ) + 1)) * (x : ℂ)))
      (Set.Ioi 0) := integrableOn_exp_mul_complex_Ioi ha1 0
  have h2 : IntegrableOn (fun x : ℝ =>
      Complex.exp ((-(2 : ℂ) * ((n : ℂ) + Zt t)) * (x : ℂ))) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi ha2 0
  rw [integral_const_mul, integral_sub h1 h2, integral_exp_factor _ ha1, integral_exp_factor _ ha2]
  have hne1 : (-(2 : ℂ) * ((n : ℂ) + 1)) ≠ 0 := by
    intro h; rw [h] at ha1; simp at ha1
  have hne2 : (-(2 : ℂ) * ((n : ℂ) + Zt t)) ≠ 0 := by
    intro h; rw [h] at ha2; simp at ha2
  field_simp [hne1, hne2]
  ring

lemma sum_Gterm_eq (t : ℝ) (N : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.range N, Gterm t n x =
      2 * (Complex.exp (-(2 : ℂ) * (x : ℂ)) - Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ))) *
        ∑ n ∈ Finset.range N, (Complex.exp (-(2 : ℂ) * (x : ℂ))) ^ n := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  unfold Gterm
  have h1 : Complex.exp ((-(2 : ℂ) * ((n : ℂ) + 1)) * (x : ℂ)) =
      Complex.exp (-(2 : ℂ) * (x : ℂ)) * (Complex.exp (-(2 : ℂ) * (x : ℂ))) ^ n := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp ((-(2 : ℂ) * ((n : ℂ) + Zt t)) * (x : ℂ)) =
      Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ)) * (Complex.exp (-(2 : ℂ) * (x : ℂ))) ^ n := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  rw [h1, h2]
  ring

lemma norm_geom_sum_le {r : ℂ} (hr : ‖r‖ < 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, r ^ n‖ ≤ (1 - ‖r‖)⁻¹ := by
  have h1 : ‖∑ n ∈ Finset.range N, r ^ n‖ ≤ ∑ n ∈ Finset.range N, ‖r‖ ^ n := by
    simpa [norm_pow] using norm_sum_le (Finset.range N) (fun n : ℕ => r ^ n)
  have hr0 : 0 ≤ ‖r‖ := norm_nonneg r
  have hne : ‖r‖ ≠ 1 := ne_of_lt hr
  have h2 : ∑ n ∈ Finset.range N, ‖r‖ ^ n = (‖r‖ ^ N - 1) / (‖r‖ - 1) :=
    geom_sum_eq hne N
  have h3 : (‖r‖ ^ N - 1) / (‖r‖ - 1) = (1 - ‖r‖ ^ N) / (1 - ‖r‖) := by
    field_simp
    ring
  have hpos : 0 < 1 - ‖r‖ := by linarith
  have h4 : (1 - ‖r‖ ^ N) / (1 - ‖r‖) ≤ (1 - ‖r‖)⁻¹ := by
    rw [div_le_iff₀ hpos]
    have hp : 0 ≤ ‖r‖ ^ N := pow_nonneg hr0 N
    field_simp [hpos.ne']
    linarith
  calc ‖∑ n ∈ Finset.range N, r ^ n‖ ≤ ∑ n ∈ Finset.range N, ‖r‖ ^ n := h1
    _ = (1 - ‖r‖ ^ N) / (1 - ‖r‖) := by rw [h2, h3]
    _ ≤ (1 - ‖r‖)⁻¹ := h4

lemma norm_archComplexK_le (t x : ℝ) (hx : 0 < x) :
    ‖archComplexK t x‖ ≤ (3 + 2 * |t|) * (x + 1 / 2) * Real.exp (-x / 2) := by
  have hden_complex : 1 - Complex.exp (-(2 : ℂ) * (x : ℂ)) =
      ((1 - Real.exp (-2 * x) : ℝ) : ℂ) := by
    rw [exp_neg_two_mul_eq x]
    push_cast
    ring
  have hdenge0 := Arch.one_sub_exp_neg_ge (x := x) hx.le
  have hden_real_pos : 0 < 1 - Real.exp (-2 * x) := by
    have : 0 < 2 * x / (1 + 2 * x) := by positivity
    linarith
  have hden_norm : ‖1 - Complex.exp (-(2 : ℂ) * (x : ℂ))‖ = 1 - Real.exp (-2 * x) := by
    rw [hden_complex, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_real_pos]
  have hnum := norm_exp_neg_two_mul_sub_exp_neg_two_Zt_mul t x hx
  unfold archComplexK
  have h2norm : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [norm_div, norm_mul, hden_norm, h2norm]
  have h1 : 2 * ‖Complex.exp (-(2 : ℂ) * (x : ℂ)) -
      Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ))‖ / (1 - Real.exp (-2 * x)) ≤
      2 * ((3 / 2 + |t|) * x * Real.exp (-x / 2)) / (1 - Real.exp (-2 * x)) := by
    gcongr
  have h2 : 2 * ((3 / 2 + |t|) * x * Real.exp (-x / 2)) / (1 - Real.exp (-2 * x)) ≤
      2 * ((3 / 2 + |t|) * x * Real.exp (-x / 2)) / (2 * x / (1 + 2 * x)) := by
    gcongr
  have hxpos : 0 < 2 * x / (1 + 2 * x) := by positivity
  have h3 : 2 * ((3 / 2 + |t|) * x * Real.exp (-x / 2)) / (2 * x / (1 + 2 * x)) =
      (3 + 2 * |t|) * (x + 1 / 2) * Real.exp (-x / 2) := by
    field_simp
    ring
  exact h1.trans (h2.trans_eq h3)

lemma norm_sum_Gterm_le (t : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖∑ n ∈ Finset.range N, Gterm t n x‖ ≤
      (3 + 2 * |t|) * (x + 1 / 2) * Real.exp (-x / 2) := by
  rw [sum_Gterm_eq]
  let r : ℂ := Complex.exp (-(2 : ℂ) * (x : ℂ))
  have hrnorm : ‖r‖ = Real.exp (-2 * x) := by
    dsimp [r]
    rw [show -(2 : ℂ) * (x : ℂ) = ((-2 * x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp]
    simp
  have hrlt : ‖r‖ < 1 := by
    rw [hrnorm, Real.exp_lt_one_iff]
    linarith
  have hgeom := norm_geom_sum_le hrlt N
  have hnum := norm_exp_neg_two_mul_sub_exp_neg_two_Zt_mul t x hx
  have hdenge0 := Arch.one_sub_exp_neg_ge (x := x) hx.le
  have hden_real_pos : 0 < 1 - Real.exp (-2 * x) := by
    have : 0 < 2 * x / (1 + 2 * x) := by positivity
    linarith
  have hgeom' : ‖∑ n ∈ Finset.range N, r ^ n‖ ≤ (1 - Real.exp (-2 * x))⁻¹ := by
    simpa [hrnorm] using hgeom
  have hnormeq : ‖2 * (Complex.exp (-(2 : ℂ) * (x : ℂ)) - Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ))) *
      ∑ n ∈ Finset.range N, r ^ n‖ =
      2 * (‖Complex.exp (-(2 : ℂ) * (x : ℂ)) - Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ))‖ *
        ‖∑ n ∈ Finset.range N, r ^ n‖) := by
    rw [norm_mul, norm_mul]
    have h2norm : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    rw [h2norm]
    ring
  rw [hnormeq]
  have hprod : ‖Complex.exp (-(2 : ℂ) * (x : ℂ)) - Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ))‖ *
      ‖∑ n ∈ Finset.range N, r ^ n‖ ≤
      ((3 / 2 + |t|) * x * Real.exp (-x / 2)) * (1 - Real.exp (-2 * x))⁻¹ :=
    mul_le_mul hnum hgeom' (norm_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
  calc 2 * (‖Complex.exp (-(2 : ℂ) * (x : ℂ)) - Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ))‖ *
        ‖∑ n ∈ Finset.range N, r ^ n‖)
      ≤ 2 * (((3 / 2 + |t|) * x * Real.exp (-x / 2)) * (1 - Real.exp (-2 * x))⁻¹) := by
        gcongr
    _ ≤ (3 + 2 * |t|) * (x + 1 / 2) * Real.exp (-x / 2) := by
        have hxpos : 0 < 2 * x / (1 + 2 * x) := by positivity
        have hle : (1 - Real.exp (-2 * x))⁻¹ ≤ (2 * x / (1 + 2 * x))⁻¹ :=
          inv_anti₀ hxpos hdenge0
        have hcoef : 0 ≤ 2 * ((3 / 2 + |t|) * x * Real.exp (-x / 2)) := by positivity
        have h := mul_le_mul_of_nonneg_left hle hcoef
        calc 2 * (((3 / 2 + |t|) * x * Real.exp (-x / 2)) * (1 - Real.exp (-2 * x))⁻¹)
            = 2 * ((3 / 2 + |t|) * x * Real.exp (-x / 2)) * (1 - Real.exp (-2 * x))⁻¹ := by ring
          _ ≤ 2 * ((3 / 2 + |t|) * x * Real.exp (-x / 2)) * (2 * x / (1 + 2 * x))⁻¹ := h
          _ = (3 + 2 * |t|) * (x + 1 / 2) * Real.exp (-x / 2) := by
              field_simp
              ring


lemma integrable_Gterm (t : ℝ) (n : ℕ) :
    Integrable (Gterm t n) ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  unfold Gterm
  have ha1 : (-(2 : ℂ) * ((n : ℂ) + 1)).re < 0 := by
    have hre : (-(2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      rw [show (-(2 : ℂ) * ((n : ℂ) + 1)) = ((-2 * ((n : ℝ) + 1) : ℝ) : ℂ) by
        push_cast; ring]
      simp
    rw [hre]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have ha2 : (-(2 : ℂ) * ((n : ℂ) + Zt t)).re < 0 := by
    have hre : (-(2 : ℂ) * ((n : ℂ) + Zt t)).re = -2 * ((n : ℝ) + 1 / 4) := by
      rw [show (-(2 : ℂ) * ((n : ℂ) + Zt t)) =
          ((-2 : ℝ) : ℂ) * (((n : ℝ) : ℂ) + Zt t) by push_cast; ring]
      rw [Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Zt_re]
      ring
    rw [hre]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h1 : IntegrableOn (fun x : ℝ => Complex.exp ((-(2 : ℂ) * ((n : ℂ) + 1)) * (x : ℂ)))
      (Set.Ioi 0) := integrableOn_exp_mul_complex_Ioi ha1 0
  have h2 : IntegrableOn (fun x : ℝ =>
      Complex.exp ((-(2 : ℂ) * ((n : ℂ) + Zt t)) * (x : ℂ))) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi ha2 0
  have hsub : Integrable (fun x : ℝ =>
      Complex.exp ((-(2 : ℂ) * ((n : ℂ) + 1)) * (x : ℂ)) -
      Complex.exp ((-(2 : ℂ) * ((n : ℂ) + Zt t)) * (x : ℂ)))
      ((volume : Measure ℝ).restrict (Set.Ioi 0)) := h1.sub h2
  exact hsub.const_mul 2

lemma tendsto_sum_Gterm (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, Gterm t n x) atTop
      (𝓝 (archComplexK t x)) := by
  let r : ℂ := Complex.exp (-(2 : ℂ) * (x : ℂ))
  have hrnorm : ‖r‖ = Real.exp (-2 * x) := by
    dsimp [r]
    rw [show -(2 : ℂ) * (x : ℂ) = ((-2 * x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp]
    simp
  have hrlt : ‖r‖ < 1 := by
    rw [hrnorm, Real.exp_lt_one_iff]
    linarith
  have hgeom : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, r ^ n) atTop (𝓝 (1 - r)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hrlt).tendsto_sum_nat
  have hmul := hgeom.const_mul
    (2 * (Complex.exp (-(2 : ℂ) * (x : ℂ)) - Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ))))
  have heq : (fun N : ℕ => ∑ n ∈ Finset.range N, Gterm t n x) =
      fun N : ℕ => (2 * (Complex.exp (-(2 : ℂ) * (x : ℂ)) -
        Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ)))) * ∑ n ∈ Finset.range N, r ^ n := by
    ext N
    exact sum_Gterm_eq t N x
  rw [heq]
  have hlim_eq : (2 * (Complex.exp (-(2 : ℂ) * (x : ℂ)) -
      Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ)))) * (1 - r)⁻¹ = archComplexK t x := by
    simp only [archComplexK, r, div_eq_mul_inv]
  rw [← hlim_eq]
  exact hmul

lemma integrable_bound_arch (t : ℝ) :
    Integrable (fun x : ℝ => (3 + 2 * |t|) * (x + 1 / 2) * Real.exp (-x / 2))
      ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  have h1 : IntegrableOn (fun x : ℝ => x * Real.exp (-x / 2)) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
      (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1
    ext x
    rw [Real.rpow_one]
    ring_nf
  have h0 : IntegrableOn (fun x : ℝ => Real.exp (-x / 2)) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (0 : ℝ))
      (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1
    ext x
    rw [Real.rpow_zero, Real.rpow_one]
    ring_nf
  have hsum : IntegrableOn (fun x : ℝ => x * Real.exp (-x / 2) + (1 / 2) * Real.exp (-x / 2))
      (Set.Ioi 0) := h1.add (h0.const_mul (1 / 2))
  have hscale := hsum.const_mul (3 + 2 * |t|)
  refine hscale.congr ?_
  filter_upwards with x
  ring

lemma tendsto_integral_sum_Gterm (t : ℝ) :
    Tendsto (fun N : ℕ => ∫ x : ℝ in Set.Ioi 0, ∑ n ∈ Finset.range N, Gterm t n x)
      atTop (𝓝 (∫ x : ℝ in Set.Ioi 0, archComplexK t x)) := by
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := (volume : Measure ℝ).restrict (Set.Ioi 0))
    (bound := fun x : ℝ => (3 + 2 * |t|) * (x + 1 / 2) * Real.exp (-x / 2))
    (F := fun N : ℕ => fun x : ℝ => ∑ n ∈ Finset.range N, Gterm t n x)
    (f := fun x : ℝ => archComplexK t x) ?_ (integrable_bound_arch t) ?_ ?_
  · intro N
    apply Measurable.aestronglyMeasurable
    have hcont : Continuous (fun x : ℝ => ∑ n ∈ Finset.range N, Gterm t n x) := by
      refine continuous_finset_sum _ ?_
      intro n hn
      unfold Gterm
      refine continuous_const.mul (Continuous.sub ?_ ?_)
      · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hcont.measurable
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_sum_Gterm_le t N hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact tendsto_sum_Gterm t hx

lemma integral_archComplexK_eq_tsum (t : ℝ) :
    ∫ x : ℝ in Set.Ioi 0, archComplexK t x =
      ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (Zt t + (n : ℂ))⁻¹) := by
  have hlim := tendsto_integral_sum_Gterm t
  have hsumm : Summable (fun n : ℕ => (((n : ℂ) + 1)⁻¹ - (Zt t + (n : ℂ))⁻¹)) :=
    summable_digammaSeries (Zt_re_pos t)
  have hseries : Tendsto (fun N : ℕ => ∫ x : ℝ in Set.Ioi 0, ∑ n ∈ Finset.range N, Gterm t n x)
      atTop (𝓝 (∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (Zt t + (n : ℂ))⁻¹))) := by
    refine hsumm.hasSum.tendsto_sum_nat.congr' ?_
    filter_upwards with N
    rw [MeasureTheory.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [integral_Gterm]
    · intro n hn
      exact integrable_Gterm t n
  exact tendsto_nhds_unique hlim hseries

lemma archComplexK_re (t x : ℝ) (hx : 0 < x) :
    (archComplexK t x).re = Arch.archK t x := by
  unfold archComplexK Arch.archK
  have hden_complex : 1 - Complex.exp (-(2 : ℂ) * (x : ℂ)) =
      ((1 - Real.exp (-2 * x) : ℝ) : ℂ) := by
    rw [exp_neg_two_mul_eq x]
    push_cast
    ring
  have hE1 : (Complex.exp (-(2 : ℂ) * (x : ℂ))).re = Real.exp (-2 * x) := by
    rw [exp_neg_two_mul_eq, Complex.ofReal_re]
  have hE2 : (Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ))).re =
      Real.exp (-x / 2) * Real.cos (t * x) := by
    rw [exp_neg_two_Zt_mul, Complex.re_ofReal_mul]
    have hu : Complex.exp (Complex.I * ((-(t * x) : ℝ) : ℂ)) =
        Complex.exp (((-(t * x) : ℝ) : ℂ) * Complex.I) := by rw [mul_comm]
    rw [hu, Complex.exp_ofReal_mul_I_re]
    simp [Real.cos_neg]
  have hnumre : (2 * (Complex.exp (-(2 : ℂ) * (x : ℂ)) -
      Complex.exp (-(2 : ℂ) * Zt t * (x : ℂ)))).re =
      2 * (Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)) := by
    have hre2 : ((2 : ℂ)).re = 2 := by norm_num
    have him2 : ((2 : ℂ)).im = 0 := by norm_num
    rw [Complex.mul_re, hre2, him2, zero_mul, sub_zero, Complex.sub_re, hE1, hE2]
  rw [hden_complex, Complex.div_ofReal_re, hnumre]

lemma integrable_archComplexK (t : ℝ) :
    Integrable (archComplexK t) ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  have hbound := integrable_bound_arch t
  refine hbound.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold archComplexK Zt
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_archComplexK_le t x hx

end

end GaussProof

namespace WeilArch

open GaussProof

/-- Gauss's digamma integral representation in the form needed for (4.5). -/
theorem gaussDigamma_proved : WeilArch.GaussDigamma := by
  intro t
  change (Complex.digamma (Zt t)).re =
    -Real.eulerMascheroniConstant + ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x
  have hz : 0 < (Zt t).re := Zt_re_pos t
  have hdig := digamma_eq_series hz
  have hre_dig : (Complex.digamma (Zt t)).re =
      -Real.eulerMascheroniConstant + (∑' n : ℕ,
        (((n : ℂ) + 1)⁻¹ - (Zt t + (n : ℂ))⁻¹)).re := by
    rw [hdig]
    simp [Complex.add_re, Complex.ofReal_re]
  have hRe_tsum : (∑' n : ℕ,
      (((n : ℂ) + 1)⁻¹ - (Zt t + (n : ℂ))⁻¹)).re =
      ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x := by
    rw [← integral_archComplexK_eq_tsum t]
    have hcomm := Complex.reCLM.integral_comp_comm (μ := (volume : Measure ℝ).restrict (Set.Ioi 0))
      (integrable_archComplexK t)
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact archComplexK_re t x hx
  rw [hre_dig, hRe_tsum]

/-- The archimedean identity (4.3), unconditional. -/
theorem archimedeanIdentity_unconditional : WeilEF.ArchimedeanIdentity :=
  WeilArch.archimedeanIdentity_from_gauss WeilArch.gaussDigamma_proved

/-- The version of the Gauss representation including integrability of the kernel. -/
theorem gaussDigammaIntegral_proved : Arch.GaussDigammaIntegral :=
  WeilArch.gaussDigamma_iff_arch.mp WeilArch.gaussDigamma_proved

/-- The general `x`-space archimedean identity (4.3), unconditional. -/
theorem archimedeanIdentity_general_unconditional {g : ℝ → ℝ} (hg : WeilEF.EvenRealTest g)
    {L : ℝ} (hL : 0 < L) (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    WeilEF.archIntegral g = WeilEF.archX g L :=
  WeilArch.archimedeanIdentity_general WeilArch.gaussDigamma_proved hg hL hsupp

end WeilArch

#print axioms WeilArch.gaussDigamma_proved
#print axioms WeilArch.archimedeanIdentity_unconditional
#print axioms WeilArch.gaussDigammaIntegral_proved
#print axioms WeilArch.archimedeanIdentity_general_unconditional
