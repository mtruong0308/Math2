import Mathlib

/-!
# The log-periodic law (Theorem `thm:logper`, §6.3 of `twisted-open.tex`)

For a bounded `p`-periodic function `h` of bounded variation on one period and
`b_k = h (log (k+1))` we prove the asymptotic formula
`(1/K) Σ_{k<K} b_k = G (log K) + O (log K / K)` with
`G L = ∫_{-∞}^0 h (L+w) e^w dw`, study `G` (continuity, `p`-periodicity,
`G' = h - G` at continuity points and a.e.), characterise convergence of the
running means, and compute the two companion examples.
-/

open Real Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal

namespace LogPer

/-! ## Definitions -/

/-- `G h L = ∫_{-∞}^0 h (L + w) exp w dw`. -/
noncomputable def G (h : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ w in Set.Iic (0 : ℝ), h (L + w) * Real.exp w

/-- The primitive `F h L = ∫_{-∞}^L h u exp u du = exp L * G h L`. -/
noncomputable def F (h : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ u in Set.Iic L, h u * Real.exp u

/-- Running mean `(1/K) Σ_{k<K} h (log (k+1))`. -/
noncomputable def runMean (h : ℝ → ℝ) (K : ℕ) : ℝ :=
  ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, h (Real.log (((k + 1 : ℕ) : ℝ)))

/-! ## Elementary identities for `F` and `G` -/

lemma integral_Iic_add_eq (f : ℝ → ℝ) (L : ℝ) :
    ∫ u in Set.Iic L, f u = ∫ w in Set.Iic (0 : ℝ), f (L + w) := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have htrans : ∫ u : ℝ, (Set.Iic L).indicator f u = ∫ w : ℝ, (Set.Iic L).indicator f (L + w) := by
    simpa using (integral_add_left_eq_self (fun u : ℝ => (Set.Iic L).indicator f u) L).symm
  rw [htrans]
  congr 1
  ext w
  by_cases hw : w ≤ 0
  · have hw' : L + w ∈ Set.Iic L := by simp [hw]
    simp [Set.indicator_of_mem, hw, hw']
  · have hw' : L + w ∉ Set.Iic L := by simp; linarith
    simp [Set.indicator_of_notMem, hw, hw']

lemma G_eq_exp_mul_F (h : ℝ → ℝ) (L : ℝ) :
    G h L = Real.exp (-L) * F h L := by
  unfold G F
  rw [integral_Iic_add_eq (fun u => h u * Real.exp u) L]
  have : ∀ w : ℝ, h (L + w) * Real.exp (L + w) = Real.exp L * (h (L + w) * Real.exp w) := by
    intro w; rw [Real.exp_add]; ring
  simp_rw [this, integral_const_mul]
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma integrableOn_F_integrand {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) (L : ℝ) :
    IntegrableOn (fun u : ℝ => h u * Real.exp u) (Set.Iic L) := by
  have h1 : IntegrableOn (fun u : ℝ => M * Real.exp u) (Set.Iic L) := by
    simpa only [IntegrableOn] using (integrableOn_exp_Iic L).const_mul M
  refine h1.mono' ?_ ?_
  · exact hsm.aestronglyMeasurable.mul
      Real.continuous_exp.measurable.aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos u)]
    exact mul_le_mul_of_nonneg_right (hb u) (Real.exp_pos u).le

lemma integrableOn_G_integrand {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) (L : ℝ) :
    IntegrableOn (fun w : ℝ => h (L + w) * Real.exp w) (Set.Iic 0) := by
  have h1 : IntegrableOn (fun w : ℝ => M * Real.exp w) (Set.Iic 0) :=
    (integrableOn_exp_Iic 0).const_mul M
  refine h1.mono' ?_ ?_
  · exact ((hsm.comp_measurable (measurable_const_add L)).aestronglyMeasurable).mul
      Real.continuous_exp.measurable.aestronglyMeasurable
  · filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos w)]
    exact mul_le_mul_of_nonneg_right (hb (L + w)) (Real.exp_pos w).le

lemma abs_G_le {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) (L : ℝ) :
    |G h L| ≤ M := by
  have hint := integrableOn_G_integrand hsm hb L
  unfold G
  calc |∫ w in Set.Iic (0 : ℝ), h (L + w) * Real.exp w|
      ≤ ∫ w in Set.Iic (0 : ℝ), |h (L + w) * Real.exp w| :=
        abs_integral_le_integral_abs (μ := volume.restrict (Set.Iic 0))
    _ ≤ ∫ w in Set.Iic (0 : ℝ), M * Real.exp w := by
        exact setIntegral_mono_on (μ := volume) (f := fun w => |h (L + w) * Real.exp w|)
          (g := fun w => M * Real.exp w) hint.abs ((integrableOn_exp_Iic 0).const_mul M)
          measurableSet_Iic (fun w _ => by
            rw [abs_mul, abs_of_pos (Real.exp_pos w)]
            exact mul_le_mul_of_nonneg_right (hb (L + w)) (Real.exp_pos w).le)
    _ = M := by
        rw [integral_const_mul, integral_exp_Iic_zero, mul_one]

lemma abs_F_sub_le_aux {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) {L0 L : ℝ} (hle : L0 ≤ L) :
    |F h L - F h L0| ≤ M * |Real.exp L - Real.exp L0| := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (h 0)) (hb 0)
  have hintL : IntegrableOn (fun u : ℝ => h u * Real.exp u) (Set.Iic L) :=
    integrableOn_F_integrand hsm hb L
  have hintL0 : IntegrableOn (fun u : ℝ => h u * Real.exp u) (Set.Iic L0) :=
    integrableOn_F_integrand hsm hb L0
  have hsub : F h L - F h L0 = ∫ u in L0..L, h u * Real.exp u := by
    unfold F
    exact intervalIntegral.integral_Iic_sub_Iic hintL0 hintL
  rw [hsub, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))]
  have hIntf : IntervalIntegrable (fun u : ℝ => h u * Real.exp u) volume L0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hintL.mono_set (fun x hx => by simpa using hx.2)
  have hIntg : IntervalIntegrable (fun u : ℝ => M * Real.exp u) volume L0 L :=
    (Real.continuous_exp.intervalIntegrable (μ := volume) L0 L).const_mul M
  calc |∫ u in L0..L, h u * Real.exp u|
      ≤ ∫ u in L0..L, |h u * Real.exp u| := intervalIntegral.abs_integral_le_integral_abs hle
    _ ≤ ∫ u in L0..L, M * Real.exp u := by
        refine intervalIntegral.integral_mono_on hle ?_ ?_ (fun u _ => ?_)
        · exact hIntf.abs
        · exact hIntg
        · rw [abs_mul, abs_of_pos (Real.exp_pos u)]
          exact mul_le_mul_of_nonneg_right (hb u) (Real.exp_pos u).le
    _ = M * (Real.exp L - Real.exp L0) := by
        rw [intervalIntegral.integral_const_mul, integral_exp]

lemma abs_F_sub_le {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) (L L0 : ℝ) :
    |F h L - F h L0| ≤ M * |Real.exp L - Real.exp L0| := by
  rcases le_total L0 L with h | h
  · exact abs_F_sub_le_aux hsm hb h
  · rw [abs_sub_comm, abs_sub_comm (Real.exp L)]
    exact abs_F_sub_le_aux hsm hb h

lemma F_continuous {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) : Continuous (F h) := by
  rw [continuous_iff_continuousAt]
  intro L0
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hM1 : 0 < M + 1 := by
    have := le_trans (abs_nonneg (h 0)) (hb 0); linarith
  have hcont_exp : ContinuousAt (fun L : ℝ => Real.exp L) L0 := Real.continuous_exp.continuousAt
  rw [Metric.continuousAt_iff] at hcont_exp
  obtain ⟨δ, hδpos, hδ⟩ := hcont_exp (ε / (M + 1)) (by positivity)
  refine ⟨δ, hδpos, fun L hL => ?_⟩
  have h1 := abs_F_sub_le hsm hb L L0
  have h2 : |Real.exp L - Real.exp L0| < ε / (M + 1) := by
    simpa [Real.dist_eq] using hδ hL
  calc |F h L - F h L0| ≤ M * |Real.exp L - Real.exp L0| := h1
    _ ≤ (M + 1) * |Real.exp L - Real.exp L0| := by gcongr; linarith
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left h2 hM1
    _ = ε := by field_simp

lemma G_continuous {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) : Continuous (G h) := by
  have hF : Continuous (F h) := F_continuous hsm hb
  have : G h = fun L => Real.exp (-L) * F h L := by
    funext L; exact G_eq_exp_mul_F h L
  rw [this]
  exact (Real.continuous_exp.comp continuous_neg).mul hF

lemma G_periodic {h : ℝ → ℝ} {p : ℝ} (hper : Function.Periodic h p) :
    Function.Periodic (G h) p := by
  intro L
  unfold G
  congr 1 with w
  rw [show L + p + w = (L + w) + p by ring, hper]

lemma F_hasDerivAt {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) {L0 : ℝ}
    (hc : ContinuousAt h L0) :
    HasDerivAt (F h) (h L0 * Real.exp L0) L0 := by
  let f : ℝ → ℝ := fun u => h u * Real.exp u
  let a : ℝ := L0 - 1
  have hL0a : a < L0 := by simp [a]
  have hintL0 : IntegrableOn f (Set.Iic L0) := integrableOn_F_integrand hsm hb L0
  have hinta : IntegrableOn f (Set.Iic a) := integrableOn_F_integrand hsm hb a
  have hInt : IntervalIntegrable f volume a L0 := by
    rw [intervalIntegrable_iff]
    refine hintL0.mono_set ?_
    intro x hx
    rw [uIoc_of_le hL0a.le] at hx
    exact hx.2
  have hfcont : ContinuousAt f L0 := hc.mul Real.continuous_exp.continuousAt
  have hsmf : StronglyMeasurable f :=
    hsm.mul Real.continuous_exp.stronglyMeasurable
  have hderiv_int : HasDerivAt (fun L => ∫ u in a..L, f u) (f L0) L0 :=
    intervalIntegral.integral_hasDerivAt_right hInt hsmf.stronglyMeasurableAtFilter hfcont
  have hderiv : HasDerivAt (fun L => F h a + ∫ u in a..L, f u) (f L0) L0 :=
    hderiv_int.const_add (F h a)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds hL0a] with L hL
  have hLa : a ≤ L := hL
  have hintL : IntegrableOn f (Set.Iic L) := integrableOn_F_integrand hsm hb L
  have hsub := intervalIntegral.integral_Iic_sub_Iic (f := f) hinta hintL
  change F h L = F h a + ∫ u in a..L, f u
  unfold F
  linarith [hsub]

lemma G_hasDerivAt {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) {L0 : ℝ}
    (hc : ContinuousAt h L0) :
    HasDerivAt (G h) (h L0 - G h L0) L0 := by
  have hF' := F_hasDerivAt hsm hb hc
  have hExp : HasDerivAt (fun L : ℝ => Real.exp (-L)) (-Real.exp (-L0)) L0 := by
    have h1 : HasDerivAt (fun L : ℝ => -L) (-1) L0 := (hasDerivAt_id L0).neg
    simpa using h1.exp
  have hprod := hExp.mul hF'
  have hEq : G h = (fun L : ℝ => Real.exp (-L)) * F h := by
    funext L; exact G_eq_exp_mul_F h L
  rw [hEq]
  refine hprod.congr_deriv ?_
  have hexp : Real.exp (-L0) * Real.exp L0 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [Pi.mul_apply]
  rw [← G_eq_exp_mul_F h L0, G_eq_exp_mul_F h L0]
  calc
    -Real.exp (-L0) * F h L0 + Real.exp (-L0) * (h L0 * Real.exp L0)
        = -Real.exp (-L0) * F h L0 + (Real.exp (-L0) * Real.exp L0) * h L0 := by ring
    _ = h L0 - Real.exp (-L0) * F h L0 := by rw [hexp]; ring

/-! ## Periodicity and bounded variation -/

lemma eVariationOn_Icc_int_mul_add {h : ℝ → ℝ} {p : ℝ}
    (hper : Function.Periodic h p) (k : ℤ) :
    eVariationOn h (Set.Icc ((k : ℝ) * p) ((k : ℝ) * p + p)) =
      eVariationOn h (Set.Icc 0 p) := by
  let φ : ℝ → ℝ := fun t => (k : ℝ) * p + t
  have hφ : MonotoneOn φ (Set.Icc 0 p) := by
    intro x hx y hy hxy
    simp only [φ]
    linarith
  have himg : φ '' Set.Icc 0 p = Set.Icc ((k : ℝ) * p) ((k : ℝ) * p + p) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [φ]
      constructor <;> linarith [ht.1, ht.2]
    · intro hx
      refine ⟨x - (k : ℝ) * p, ?_, ?_⟩
      · constructor <;> linarith [hx.1, hx.2]
      · simp [φ]
  rw [← himg, ← eVariationOn.comp_eq_of_monotoneOn h φ hφ]
  have hcongr : EqOn (h ∘ φ) h (Set.Icc 0 p) := by
    intro t ht
    simp only [Function.comp_apply, φ]
    have := (hper.int_mul k) t
    simpa [add_comm] using this
  exact eVariationOn.congr hcongr

lemma eVariationOn_Icc_symm_cover {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (N : ℕ) :
    eVariationOn h (Set.Icc (-(N : ℝ) * p) ((N : ℝ) * p)) =
      (2 * N : ℝ≥0∞) * eVariationOn h (Set.Icc 0 p) := by
  let I : ℕ → ℝ := fun i => (((i : ℤ) - (N : ℤ) : ℤ) : ℝ) * p
  have hI : Monotone I := by
    intro i j hij
    simp only [I]
    apply mul_le_mul_of_nonneg_right ?_ hp.le
    exact_mod_cast (show (i : ℤ) - (N : ℤ) ≤ (j : ℤ) - (N : ℤ) by omega)
  have hsum := eVariationOn.sum' h hI (n := 2 * N)
  have hI0 : I 0 = -(N : ℝ) * p := by
    simp only [I]
    norm_num
  have hIend : I (2 * N) = (N : ℝ) * p := by
    simp only [I]
    push_cast
    ring
  rw [hI0, hIend] at hsum
  rw [← hsum]
  have hterm : ∀ i ∈ Finset.range (2 * N),
      eVariationOn h (Set.Icc (I i) (I (i + 1))) = eVariationOn h (Set.Icc 0 p) := by
    intro i hi
    have := eVariationOn_Icc_int_mul_add hper ((i : ℤ) - (N : ℤ))
    have h1 : ((↑((i : ℤ) - (N : ℤ)) : ℝ) * p) = I i := by simp [I]
    have h2 : ((↑((i : ℤ) - (N : ℤ)) : ℝ) * p + p) = I (i + 1) := by
      simp only [I]
      push_cast
      ring
    rwa [h1, h2] at this
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  norm_num

lemma locallyBoundedVariationOn_of_periodic {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbv : BoundedVariationOn h (Set.Icc 0 p)) :
    LocallyBoundedVariationOn h Set.univ := by
  intro a b ha hb
  simp only [Set.univ_inter]
  by_cases hab : a ≤ b
  · obtain ⟨N, hN⟩ := exists_nat_ge (max |a| |b| / p)
    have hNp : max |a| |b| ≤ (N : ℝ) * p := by
      have := (div_le_iff₀ hp).mp hN
      linarith [mul_comm (N : ℝ) p]
    have haN : -(N : ℝ) * p ≤ a := by
      have h1 : |a| ≤ (N : ℝ) * p := le_trans (le_max_left _ _) hNp
      have := neg_abs_le a
      linarith
    have hbN : b ≤ (N : ℝ) * p := by
      have h1 : |b| ≤ (N : ℝ) * p := le_trans (le_max_right _ _) hNp
      have := le_abs_self b
      linarith
    have hsubset : Set.Icc a b ⊆ Set.Icc (-(N : ℝ) * p) ((N : ℝ) * p) := by
      intro x hx
      exact ⟨le_trans haN hx.1, le_trans hx.2 hbN⟩
    have hfin : eVariationOn h (Set.Icc (-(N : ℝ) * p) ((N : ℝ) * p)) ≠ ∞ := by
      rw [eVariationOn_Icc_symm_cover hp hper N]
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top N))
        (by simpa [BoundedVariationOn] using hbv)
    exact ne_top_of_le_ne_top hfin (eVariationOn.mono h hsubset)
  · have hempty : Set.Icc a b = ∅ := Set.Icc_eq_empty hab
    rw [hempty]
    exact BoundedVariationOn.of_subsingleton (by simp)

lemma stronglyMeasurable_of_periodic_bv {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbv : BoundedVariationOn h (Set.Icc 0 p)) :
    StronglyMeasurable h := by
  have hloc := locallyBoundedVariationOn_of_periodic hp hper hbv
  obtain ⟨u, v, hu, hv, huv⟩ := hloc.exists_monotoneOn_sub_monotoneOn
  rw [monotoneOn_univ] at hu hv
  have hm : Measurable h := by
    have : h = fun x => u x - v x := by rw [huv]; rfl
    rw [this]
    exact hu.measurable.sub hv.measurable
  exact hm.stronglyMeasurable

lemma G_log_eq_integral (h : ℝ → ℝ) {K : ℝ} (hK : 0 < K) :
    K * G h (Real.log K) = ∫ x in Set.Ioc (0 : ℝ) K, h (Real.log x) := by
  have htrans : G h (Real.log K) =
      ∫ u in Set.Iic (Real.log K), h u * Real.exp (u - Real.log K) := by
    unfold G
    rw [integral_Iic_add_eq (fun u => h u * Real.exp (u - Real.log K)) (Real.log K)]
    congr 1
    ext w
    ring_nf
  rw [htrans, ← integral_const_mul]
  have hKexp : Real.exp (Real.log K) = K := Real.exp_log hK
  have hpoint : ∀ u : ℝ, K * (h u * Real.exp (u - Real.log K)) = h u * Real.exp u := by
    intro u
    calc
      K * (h u * Real.exp (u - Real.log K))
          = Real.exp (Real.log K) * (h u * Real.exp (u - Real.log K)) := by rw [hKexp]
      _ = h u * (Real.exp (Real.log K) * Real.exp (u - Real.log K)) := by ring
      _ = h u * Real.exp u := by
        rw [← Real.exp_add]
        congr 2
        ring
  simp_rw [hpoint]
  have himg : Real.exp '' Set.Iic (Real.log K) = Set.Ioc (0 : ℝ) K := by
    rw [Real.image_exp_Iic, hKexp]
  rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
    (f := Real.exp) (f' := Real.exp) (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (Real.exp_injective.injOn) (fun x => h (Real.log x))]
  congr 1
  ext u
  simp [Real.log_exp, abs_of_pos (Real.exp_pos u), smul_eq_mul, mul_comm]

/-! ## Comparing the running mean with the integral -/

lemma intervalIntegrable_log_comp {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => h (Real.log x)) volume (k : ℝ) (((k + 1 : ℕ) : ℝ)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)]
  refine MeasureTheory.IntegrableOn.of_bound (measure_Ioc_lt_top) ?_ M ?_
  · exact (hsm.comp_measurable Real.measurable_log).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hb (Real.log x)

lemma integral_log_Ioc_eq_sum {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) (K : ℕ) :
    ∫ x in Set.Ioc (0 : ℝ) (K : ℝ), h (Real.log x) =
      ∑ k ∈ Finset.range K, ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), h (Real.log x) := by
  rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg (α := ℝ) K)]
  simpa using (intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ)) (f := fun x : ℝ => h (Real.log x)) (μ := volume) (n := K)
    (fun k _ => intervalIntegrable_log_comp hsm hb k)).symm

lemma abs_h_sub_integral_le {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M)
    (hv : LocallyBoundedVariationOn h Set.univ) {k : ℕ} (hk : 1 ≤ k) :
    |h (Real.log (((k + 1 : ℕ) : ℝ))) -
        ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), h (Real.log x)| ≤
      variationOnFromTo h Set.univ (Real.log (k : ℝ))
        (Real.log (((k + 1 : ℕ) : ℝ))) := by
  let c : ℝ := h (Real.log (((k + 1 : ℕ) : ℝ)))
  let W : ℝ → ℝ := fun t => variationOnFromTo h Set.univ 0 t
  have hWmono : Monotone W := by
    intro a b hab
    exact variationOnFromTo.monotoneOn (f := h) (s := Set.univ) hv (Set.mem_univ 0)
      (Set.mem_univ a) (Set.mem_univ b) hab
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := hkpos
    push_cast
    linarith
  have hle_k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlog_le : Real.log (k : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ)) :=
    Real.log_le_log hkpos hle_k
  have hInt := intervalIntegrable_log_comp hsm hb k
  have hConstInt : IntervalIntegrable (fun _ : ℝ => c) volume (k : ℝ) (((k + 1 : ℕ) : ℝ)) :=
    intervalIntegrable_const
  have hsub_int : ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), (c - h (Real.log x)) =
      c - ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), h (Real.log x) := by
    rw [intervalIntegral.integral_sub hConstInt hInt]
    simp [c]
  have hC_nonneg : 0 ≤ variationOnFromTo h Set.univ (Real.log (k : ℝ))
      (Real.log (((k + 1 : ℕ) : ℝ))) :=
    variationOnFromTo.nonneg_of_le h Set.univ hlog_le
  have hpoint : ∀ᵐ x ∂volume, x ∈ Set.Ioc (k : ℝ) (((k + 1 : ℕ) : ℝ)) →
      ‖c - h (Real.log x)‖ ≤ variationOnFromTo h Set.univ (Real.log (k : ℝ))
        (Real.log (((k + 1 : ℕ) : ℝ))) := by
    filter_upwards with x hx
    rw [Real.norm_eq_abs]
    have hxpos : (0 : ℝ) < x := lt_trans hkpos hx.1
    have hxk : Real.log (k : ℝ) ≤ Real.log x := Real.log_le_log hkpos (le_of_lt hx.1)
    have hxle : Real.log x ≤ Real.log (((k + 1 : ℕ) : ℝ)) :=
      Real.log_le_log hxpos hx.2
    have h1 := variationOnFromTo.abs_sub_le_sub_of_le (f := h) (s := Set.univ) hv
      (Set.mem_univ 0) (Set.mem_univ (Real.log x)) (Set.mem_univ (Real.log (((k + 1 : ℕ) : ℝ))))
      hxle
    have h2 : W (Real.log (k : ℝ)) ≤ W (Real.log x) := hWmono hxk
    have h3 : variationOnFromTo h Set.univ (Real.log (k : ℝ))
        (Real.log (((k + 1 : ℕ) : ℝ))) =
        W (Real.log (((k + 1 : ℕ) : ℝ))) - W (Real.log (k : ℝ)) := by
      have hadd := variationOnFromTo.add (f := h) (s := Set.univ) hv
        (Set.mem_univ 0) (Set.mem_univ (Real.log (k : ℝ)))
        (Set.mem_univ (Real.log (((k + 1 : ℕ) : ℝ))))
      simp only [W] at hadd ⊢
      linarith
    linarith
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (f := fun x : ℝ => c - h (Real.log x))
    (g := fun _ : ℝ => variationOnFromTo h Set.univ (Real.log (k : ℝ))
      (Real.log (((k + 1 : ℕ) : ℝ)))) hle_k hpoint intervalIntegrable_const
  have hint_eq : ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)),
      variationOnFromTo h Set.univ (Real.log (k : ℝ)) (Real.log (((k + 1 : ℕ) : ℝ))) =
      variationOnFromTo h Set.univ (Real.log (k : ℝ)) (Real.log (((k + 1 : ℕ) : ℝ))) := by
    rw [intervalIntegral.integral_const]
    simp
  rw [← hsub_int]
  simpa [Real.norm_eq_abs, hint_eq] using hnorm

lemma abs_g_zero_le {h : ℝ → ℝ} {M : ℝ}
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) :
    |h (Real.log (((0 + 1 : ℕ) : ℝ))) -
        ∫ x in (0 : ℝ)..(((0 + 1 : ℕ) : ℝ)), h (Real.log x)| ≤ 2 * M := by
  have hlog1 : Real.log (((0 + 1 : ℕ) : ℝ)) = 0 := by norm_num
  have hint_eq : ∫ x in (0 : ℝ)..(((0 + 1 : ℕ) : ℝ)), h (Real.log x) = G h 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have h := G_log_eq_integral h (K := 1) (by norm_num)
    simpa [hlog1] using h.symm
  rw [hint_eq, hlog1]
  have h1 : |h 0| ≤ M := hb 0
  have h2 : |G h 0| ≤ M := abs_G_le hsm hb 0
  calc |h 0 - G h 0| ≤ |h 0| + |G h 0| := abs_sub _ _
    _ ≤ M + M := add_le_add h1 h2
    _ = 2 * M := by ring

lemma sum_sub_integral_bound {h : ℝ → ℝ} {M p : ℝ}
    (hp : 0 < p) (hper : Function.Periodic h p)
    (hbv : BoundedVariationOn h (Set.Icc 0 p))
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M)
    {K : ℕ} (hK : 1 ≤ K) :
    |∑ k ∈ Finset.range K, h (Real.log (((k + 1 : ℕ) : ℝ))) -
        ∫ x in Set.Ioc (0 : ℝ) (K : ℝ), h (Real.log x)| ≤
      2 * M + variationOnFromTo h Set.univ 0 (Real.log (K : ℝ)) := by
  have hv : LocallyBoundedVariationOn h Set.univ :=
    locallyBoundedVariationOn_of_periodic hp hper hbv
  let g : ℕ → ℝ := fun k => h (Real.log (((k + 1 : ℕ) : ℝ))) -
    ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), h (Real.log x)
  have hdecomp : (∑ k ∈ Finset.range K, h (Real.log (((k + 1 : ℕ) : ℝ)))) -
      ∫ x in Set.Ioc (0 : ℝ) (K : ℝ), h (Real.log x) = ∑ k ∈ Finset.range K, g k := by
    rw [integral_log_Ioc_eq_sum hsm hb K, ← Finset.sum_sub_distrib]
  rw [hdecomp]
  have hK' : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
  have hsplit : ∑ k ∈ Finset.range K, g k =
      ∑ k ∈ Finset.range (K - 1), g (k + 1) + g 0 := by
    rw [hK']
    exact Finset.sum_range_succ' g (K - 1)
  rw [hsplit]
  calc |(∑ k ∈ Finset.range (K - 1), g (k + 1)) + g 0|
      ≤ |∑ k ∈ Finset.range (K - 1), g (k + 1)| + |g 0| := abs_add_le _ _
    _ ≤ ∑ k ∈ Finset.range (K - 1), |g (k + 1)| + |g 0| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (K - 1),
          variationOnFromTo h Set.univ (Real.log (((k + 1 : ℕ) : ℝ)))
            (Real.log (((k + 2 : ℕ) : ℝ))) + 2 * M := by
        gcongr with k hk
        · have hkg : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
          have := abs_h_sub_integral_le hsm hb hv hkg
          have hcast : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
          simpa [g, hcast] using this
        · simpa [g] using abs_g_zero_le hsm hb
    _ = 2 * M + variationOnFromTo h Set.univ 0 (Real.log (K : ℝ)) := by
        have htele : ∑ k ∈ Finset.range (K - 1),
            variationOnFromTo h Set.univ (Real.log (((k + 1 : ℕ) : ℝ)))
              (Real.log (((k + 2 : ℕ) : ℝ))) =
            variationOnFromTo h Set.univ 0 (Real.log (K : ℝ)) := by
          let f : ℕ → ℝ := fun i => variationOnFromTo h Set.univ 0 (Real.log (((i + 1 : ℕ) : ℝ)))
          have hsub : ∑ k ∈ Finset.range (K - 1),
              variationOnFromTo h Set.univ (Real.log (((k + 1 : ℕ) : ℝ)))
                (Real.log (((k + 2 : ℕ) : ℝ))) =
              ∑ k ∈ Finset.range (K - 1), (f (k + 1) - f k) := by
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hadd := variationOnFromTo.add (f := h) (s := Set.univ) hv
              (Set.mem_univ 0) (Set.mem_univ (Real.log (((k + 1 : ℕ) : ℝ))))
              (Set.mem_univ (Real.log (((k + 2 : ℕ) : ℝ))))
            simp only [f]
            have hcast : ((k + 2 : ℕ) : ℝ) = (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
            rw [hcast] at hadd ⊢
            linarith
          rw [hsub, Finset.sum_range_sub f (K - 1)]
          have hKm : K - 1 + 1 = K := Nat.sub_add_cancel hK
          have hf0 : f 0 = 0 := by
            simp [f, variationOnFromTo.self]
          rw [hf0, sub_zero]
          simp only [f]
          rw [hKm]
        rw [htele]
        ring

lemma variationOnFromTo_zero_le_mul {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbv : BoundedVariationOn h (Set.Icc 0 p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 2 ≤ t →
      variationOnFromTo h Set.univ 0 t ≤ C * t := by
  let V : ℝ≥0∞ := eVariationOn h (Set.Icc 0 p)
  have hVtop : V ≠ ∞ := by simpa [V, BoundedVariationOn] using hbv
  let Vr : ℝ := V.toReal
  have hVr : 0 ≤ Vr := ENNReal.toReal_nonneg
  refine ⟨Vr * (2 / p + 2 / Real.log 2), by positivity, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (Real.log_nonneg (by norm_num)) ht
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let N : ℕ := Nat.ceil (t / p)
  have hNle : t ≤ (N : ℝ) * p := by
    have := (div_le_iff₀ hp).mp (Nat.le_ceil (t / p))
    simpa [N, mul_comm] using this
  have hNlt : (N : ℝ) < t / p + 1 := by
    have := Nat.ceil_lt_add_one (div_nonneg ht0 hp.le)
    simpa [N] using this
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (-(N : ℝ) * p) ((N : ℝ) * p) := by
    intro x hx
    constructor
    · have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith [mul_nonneg hN0 hp.le, hx.1]
    · exact le_trans hx.2 hNle
  have heq : variationOnFromTo h Set.univ 0 t = (eVariationOn h (Set.Icc 0 t)).toReal := by
    rw [variationOnFromTo.eq_of_le h Set.univ ht0]
    simp
  rw [heq]
  have hle1 : eVariationOn h (Set.Icc 0 t) ≤
      eVariationOn h (Set.Icc (-(N : ℝ) * p) ((N : ℝ) * p)) :=
    eVariationOn.mono h hsub
  have hle2 : eVariationOn h (Set.Icc (-(N : ℝ) * p) ((N : ℝ) * p)) = (2 * N : ℝ≥0∞) * V := by
    simpa [V] using eVariationOn_Icc_symm_cover hp hper N
  have hfin : ((2 * N : ℝ≥0∞) * V) ≠ ∞ := by
    refine ENNReal.mul_ne_top ?_ hVtop
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top N)
  have hreal : (eVariationOn h (Set.Icc 0 t)).toReal ≤ (2 * (N : ℝ)) * Vr := by
    rw [hle2] at hle1
    have hle := ENNReal.toReal_mono hfin hle1
    simpa [Vr, ENNReal.toReal_mul, mul_comm, mul_left_comm, mul_assoc] using hle
  have hNbound : 2 * (N : ℝ) ≤ (2 / p + 2 / Real.log 2) * t := by
    have h1 : 2 * (N : ℝ) ≤ 2 * (t / p + 1) := by linarith
    have h2 : (2 : ℝ) ≤ (2 / Real.log 2) * t := by
      have hcoef : 0 ≤ 2 / Real.log 2 := by positivity
      calc (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp
        _ ≤ (2 / Real.log 2) * t := mul_le_mul_of_nonneg_left ht hcoef
    have h3 : 2 * (t / p + 1) = (2 / p) * t + 2 := by ring
    linarith
  calc (eVariationOn h (Set.Icc 0 t)).toReal ≤ (2 * (N : ℝ)) * Vr := hreal
    _ ≤ ((2 / p + 2 / Real.log 2) * t) * Vr := by
        exact mul_le_mul_of_nonneg_right hNbound hVr
    _ = Vr * (2 / p + 2 / Real.log 2) * t := by ring

theorem runMean_asymptotic {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbound : ∃ M : ℝ, ∀ x, |h x| ≤ M)
    (hbv : BoundedVariationOn h (Set.Icc 0 p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 2 ≤ K →
      |runMean h K - G h (Real.log (K : ℝ))| ≤ C * (Real.log (K : ℝ) / (K : ℝ)) := by
  obtain ⟨M, hM⟩ := hbound
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (h 0)) (hM 0)
  have hsm : StronglyMeasurable h := stronglyMeasurable_of_periodic_bv hp hper hbv
  obtain ⟨Cvar, hCvar0, hCvar⟩ := variationOnFromTo_zero_le_mul hp hper hbv
  refine ⟨2 * M / Real.log 2 + Cvar, by positivity, fun K hK => ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have : (0:ℝ) < (K:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hK)
    exact this
  have hlogK : Real.log 2 ≤ Real.log (K : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hK
  have hlogKpos : 0 < Real.log (K : ℝ) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlogK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hG : G h (Real.log (K : ℝ)) =
      ((K : ℝ)⁻¹) * ∫ x in Set.Ioc (0 : ℝ) (K : ℝ), h (Real.log x) := by
    have hGl := G_log_eq_integral h hKpos
    have hmul : ((K : ℝ)⁻¹) * ((K : ℝ) * G h (Real.log (K : ℝ))) = G h (Real.log (K : ℝ)) := by
      field_simp
    rw [hGl] at hmul
    exact hmul.symm
  have hdiff : runMean h K - G h (Real.log (K : ℝ)) =
      ((K : ℝ)⁻¹) * ((∑ k ∈ Finset.range K, h (Real.log (((k + 1 : ℕ) : ℝ)))) -
        ∫ x in Set.Ioc (0 : ℝ) (K : ℝ), h (Real.log x)) := by
    rw [hG]
    unfold runMean
    ring
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
  have hsum := sum_sub_integral_bound hp hper hbv hsm hM (K := K) (by omega)
  have hvar := hCvar (Real.log (K : ℝ)) hlogK
  have hbound1 : |(∑ k ∈ Finset.range K, h (Real.log (((k + 1 : ℕ) : ℝ)))) -
        ∫ x in Set.Ioc (0 : ℝ) (K : ℝ), h (Real.log x)| ≤
      2 * M + Cvar * Real.log (K : ℝ) := by
    linarith
  have hbound2 : 2 * M ≤ (2 * M / Real.log 2) * Real.log (K : ℝ) := by
    have hcoef : 0 ≤ 2 * M / Real.log 2 := by positivity
    calc 2 * M = (2 * M / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (2 * M / Real.log 2) * Real.log (K : ℝ) :=
        mul_le_mul_of_nonneg_left hlogK hcoef
  calc ((K : ℝ)⁻¹) * |(∑ k ∈ Finset.range K, h (Real.log (((k + 1 : ℕ) : ℝ)))) -
        ∫ x in Set.Ioc (0 : ℝ) (K : ℝ), h (Real.log x)|
      ≤ ((K : ℝ)⁻¹) * (2 * M + Cvar * Real.log (K : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hbound1 (inv_nonneg.mpr hKpos.le)
    _ ≤ ((K : ℝ)⁻¹) * ((2 * M / Real.log 2 + Cvar) * Real.log (K : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hKpos.le)
        nlinarith [hbound2]
    _ = (2 * M / Real.log 2 + Cvar) * (Real.log (K : ℝ) / (K : ℝ)) := by
        field_simp

lemma G_eq_const_of_log_nat_tendsto {h : ℝ → ℝ} {p c : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hcont : Continuous (G h))
    (hc : Tendsto (fun K : ℕ => G h (Real.log (K : ℝ))) atTop (𝓝 c)) :
    ∀ x : ℝ, G h x = c := by
  intro x
  let T : ℕ → ℝ := fun n => x + (n : ℝ) * p
  let K : ℕ → ℕ := fun n => Nat.ceil (Real.exp (T n))
  have hT_tendsto : Tendsto T atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * p) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hp
    exact tendsto_atTop_add_const_left _ _ h1
  have hExp_tendsto : Tendsto (fun n => Real.exp (T n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hT_tendsto
  have hK_tendsto : Tendsto K atTop atTop := by
    have hKreal : Tendsto (fun n : ℕ => (K n : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_mono (fun n => Nat.le_ceil (Real.exp (T n))) hExp_tendsto
    exact (tendsto_natCast_atTop_iff).mp hKreal
  have hK_ge_exp : ∀ n, Real.exp (T n) ≤ (K n : ℝ) := fun n => Nat.le_ceil _
  have hK_lt_exp : ∀ n, (K n : ℝ) < Real.exp (T n) + 1 := by
    intro n
    have := Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos (T n)))
    simpa [K] using this
  have hK_pos : ∀ n, (0 : ℝ) < (K n : ℝ) := fun n =>
    lt_of_lt_of_le (Real.exp_pos (T n)) (hK_ge_exp n)
  have hdelta_nonneg : ∀ n, 0 ≤ Real.log (K n : ℝ) - T n := by
    intro n
    have hlog := Real.log_le_log (Real.exp_pos (T n)) (hK_ge_exp n)
    rw [Real.log_exp] at hlog
    linarith
  have hdelta_le : ∀ n, Real.log (K n : ℝ) - T n ≤ Real.exp (-T n) := by
    intro n
    have hKpos := hK_pos n
    have hexp_pos : 0 < Real.exp (T n) := Real.exp_pos _
    have hu_pos : 0 < (K n : ℝ) / Real.exp (T n) := div_pos hKpos hexp_pos
    have hlogeq : Real.log (K n : ℝ) - T n = Real.log ((K n : ℝ) / Real.exp (T n)) := by
      rw [Real.log_div (ne_of_gt hKpos) (ne_of_gt hexp_pos), Real.log_exp]
    rw [hlogeq]
    have hle := Real.log_le_sub_one_of_pos hu_pos
    calc Real.log ((K n : ℝ) / Real.exp (T n)) ≤ (K n : ℝ) / Real.exp (T n) - 1 := hle
      _ = ((K n : ℝ) - Real.exp (T n)) / Real.exp (T n) := by field_simp
      _ ≤ 1 / Real.exp (T n) := by
          gcongr
          linarith [hK_lt_exp n]
      _ = Real.exp (-T n) := by rw [Real.exp_neg, one_div]
  have hdelta_tendsto : Tendsto (fun n => Real.log (K n : ℝ) - T n) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n => -T n) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hT_tendsto
    have hexp0 : Tendsto (fun n => Real.exp (-T n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    exact squeeze_zero hdelta_nonneg hdelta_le hexp0
  have hlim_cont : Tendsto (fun n => G h (Real.log (K n : ℝ))) atTop (𝓝 (G h x)) := by
    have hGper : Function.Periodic (G h) p := G_periodic hper
    have hshift : ∀ n, G h (Real.log (K n : ℝ)) = G h (x + (Real.log (K n : ℝ) - T n)) := by
      intro n
      have hpern := hGper.nat_mul n
      have := hpern (x + (Real.log (K n : ℝ) - T n))
      have heq : x + (Real.log (K n : ℝ) - T n) + (n : ℝ) * p = Real.log (K n : ℝ) := by
        simp only [T]; ring
      rw [heq] at this
      exact this
    have hcontx : Tendsto (fun n => G h (x + (Real.log (K n : ℝ) - T n))) atTop (𝓝 (G h x)) := by
      have harg : Tendsto (fun n : ℕ => x + (Real.log (K n : ℝ) - T n)) atTop (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).add hdelta_tendsto
      exact (hcont.tendsto x).comp harg
    exact (tendsto_congr hshift).mpr hcontx
  have hlim_seq : Tendsto (fun n => G h (Real.log (K n : ℝ))) atTop (𝓝 c) :=
    hc.comp hK_tendsto
  exact tendsto_nhds_unique hlim_cont hlim_seq

lemma ae_continuousAt_of_periodic_bv {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbv : BoundedVariationOn h (Set.Icc 0 p)) :
    ∀ᵐ x ∂volume, ContinuousAt h x := by
  have hloc := locallyBoundedVariationOn_of_periodic hp hper hbv
  obtain ⟨u, v, hu, hv, huv⟩ := hloc.exists_monotoneOn_sub_monotoneOn
  rw [monotoneOn_univ] at hu hv
  have hucount : {x | ¬ContinuousAt u x}.Countable := hu.countable_not_continuousAt
  have hvcount : {x | ¬ContinuousAt v x}.Countable := hv.countable_not_continuousAt
  have hsub : {x | ¬ContinuousAt h x} ⊆
      {x | ¬ContinuousAt u x} ∪ {x | ¬ContinuousAt v x} := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    apply hx
    have hux : ContinuousAt u x := not_not.mp hnot.1
    have hvx : ContinuousAt v x := not_not.mp hnot.2
    have hcont : ContinuousAt (u - v) x := hux.sub hvx
    simpa [huv] using hcont
  have hcount : {x | ¬ContinuousAt h x}.Countable := (hucount.union hvcount).mono hsub
  simpa using hcount.ae_notMem volume

lemma G_hasDerivAt_ae {h : ℝ → ℝ} {M p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbv : BoundedVariationOn h (Set.Icc 0 p))
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) :
    ∀ᵐ x ∂volume, HasDerivAt (G h) (h x - G h x) x :=
  (ae_continuousAt_of_periodic_bv hp hper hbv).mono fun _ hx => G_hasDerivAt hsm hb hx

lemma G_eq_const_iff_ae_eq_const {h : ℝ → ℝ} {M p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbv : BoundedVariationOn h (Set.Icc 0 p))
    (hsm : StronglyMeasurable h) (hb : ∀ x, |h x| ≤ M) (c : ℝ) :
    (∀ L : ℝ, G h L = c) ↔ h =ᵐ[volume] fun _ => c := by
  constructor
  · intro hGc
    have hae := G_hasDerivAt_ae (h := h) hp hper hbv hsm hb
    filter_upwards [hae] with x hx
    have hconst : G h = fun _ => c := funext hGc
    have hderiv0 : HasDerivAt (G h) 0 x := by
      rw [hconst]
      exact hasDerivAt_const x c
    have hzero : h x - G h x = 0 := hx.unique hderiv0
    have hGx : G h x = c := hGc x
    linarith
  · intro hc L
    unfold G
    have hnull : volume {x : ℝ | h x ≠ c} = 0 := by
      have hc' : ∀ᵐ x ∂volume, h x = c := hc
      exact ae_iff.mp hc'
    have hae_shift : ∀ᵐ w ∂volume, h (L + w) = c := by
      have hpre := MeasureTheory.measure_preimage_add volume L {x : ℝ | h x ≠ c}
      have hzero : volume {w : ℝ | h (L + w) ≠ c} = 0 := by
        have := hpre.trans hnull
        simpa using this
      exact (ae_iff).mpr hzero
    have hcongr : ∫ w in Set.Iic (0 : ℝ), h (L + w) * Real.exp w =
        ∫ w in Set.Iic (0 : ℝ), c * Real.exp w := by
      refine setIntegral_congr_ae measurableSet_Iic ?_
      filter_upwards [hae_shift] with w hw _
      rw [hw]
    rw [hcongr, integral_const_mul, integral_exp_Iic_zero, mul_one]

theorem runMean_tendsto_iff {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbound : ∃ M : ℝ, ∀ x, |h x| ≤ M)
    (hbv : BoundedVariationOn h (Set.Icc 0 p)) :
    (∃ c : ℝ, Tendsto (runMean h) atTop (𝓝 c)) ↔
      ∃ c : ℝ, h =ᵐ[volume] fun _ => c := by
  obtain ⟨M, hM⟩ := hbound
  have hsm : StronglyMeasurable h := stronglyMeasurable_of_periodic_bv hp hper hbv
  have hlogdiv_real : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) (n := 1) one_ne_zero
  have hlogdiv : Tendsto (fun K : ℕ => Real.log (K : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
    hlogdiv_real.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨C, hC0, hCbound⟩ := runMean_asymptotic hp hper ⟨M, hM⟩ hbv
  have herr_tend : Tendsto (fun K : ℕ => C * (Real.log (K : ℝ) / (K : ℝ))) atTop (𝓝 0) := by
    simpa using hlogdiv.const_mul C
  constructor
  · rintro ⟨c, hc⟩
    have herror_zero : Tendsto (fun K : ℕ => |runMean h K - G h (Real.log (K : ℝ))|)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun K => abs_nonneg _) ?_ herr_tend
      filter_upwards [Filter.eventually_ge_atTop 2] with K hK
      exact hCbound K hK
    have hdiff_zero : Tendsto (fun K : ℕ => runMean h K - G h (Real.log (K : ℝ)))
        atTop (𝓝 0) := by
      have := (tendsto_zero_iff_abs_tendsto_zero
        (fun K : ℕ => runMean h K - G h (Real.log (K : ℝ)))).mpr herror_zero
      simpa [Function.comp] using this
    have hGlog : Tendsto (fun K : ℕ => G h (Real.log (K : ℝ))) atTop (𝓝 c) := by
      have hsub := hc.sub hdiff_zero
      have heq : (fun K : ℕ => runMean h K - (runMean h K - G h (Real.log (K : ℝ)))) =
          fun K : ℕ => G h (Real.log (K : ℝ)) := by
        funext K
        ring
      rw [heq] at hsub
      simpa using hsub
    have hGconst : ∀ L : ℝ, G h L = c :=
      G_eq_const_of_log_nat_tendsto hp hper (G_continuous hsm hM) hGlog
    exact ⟨c, (G_eq_const_iff_ae_eq_const hp hper hbv hsm hM c).mp hGconst⟩
  · rintro ⟨c, hc⟩
    have hGconst : ∀ L : ℝ, G h L = c :=
      (G_eq_const_iff_ae_eq_const hp hper hbv hsm hM c).mpr hc
    have habs_zero : Tendsto (fun K : ℕ => |runMean h K - c|) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun K => abs_nonneg _) ?_ herr_tend
      filter_upwards [Filter.eventually_ge_atTop 2] with K hK
      have h := hCbound K hK
      rwa [hGconst (Real.log (K : ℝ))] at h
    have hzero : Tendsto (fun K : ℕ => runMean h K - c) atTop (𝓝 0) := by
      have := (tendsto_zero_iff_abs_tendsto_zero (fun K : ℕ => runMean h K - c)).mpr habs_zero
      simpa [Function.comp] using this
    have hrun : Tendsto (fun K : ℕ => (runMean h K - c) + c) atTop (𝓝 (0 + c)) :=
      hzero.add (tendsto_const_nhds (x := c))
    refine ⟨c, ?_⟩
    simpa using hrun

theorem runMean_tendsto_iff_of_continuous {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbound : ∃ M : ℝ, ∀ x, |h x| ≤ M)
    (hbv : BoundedVariationOn h (Set.Icc 0 p)) (hcont : Continuous h) :
    (∃ c : ℝ, Tendsto (runMean h) atTop (𝓝 c)) ↔
      ∃ c : ℝ, ∀ x : ℝ, h x = c := by
  rw [runMean_tendsto_iff hp hper hbound hbv]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x => ?_⟩
    have heq : h = fun _ => c := by
      exact (Continuous.ae_eq_iff_eq volume hcont continuous_const).mp hc
    exact congrFun heq x
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have : h = fun _ => c := funext hc
    rw [this]

/-! ## The alternating step function `(-1)^{⌊L⌋}` and the companion examples -/

/-- `h(L) = (-1)^{⌊L⌋}` (with `1` on `[2k, 2k+1)` and `-1` on `[2k+1, 2k+2)`). -/
noncomputable def alt (L : ℝ) : ℝ :=
  if Even (Int.floor L) then (1 : ℝ) else -1

/-- The constant `(e - 1)/(e + 1) = 0.462117...`. -/
noncomputable def altConst : ℝ := (Real.exp 1 - 1) / (Real.exp 1 + 1)

lemma alt_add_one (L : ℝ) : alt (L + 1) = -alt L := by
  unfold alt
  rw [Int.floor_add_one]
  by_cases he : Even (Int.floor L)
  · have hnot : ¬ Even (Int.floor L + 1) := by
      simpa [Int.even_add_one] using he
    simp [he, hnot]
  · have hyes : Even (Int.floor L + 1) := by
      simpa [Int.even_add_one] using he
    simp [he, hyes]

lemma alt_add_two (L : ℝ) : alt (L + 2) = alt L := by
  have h1 := alt_add_one (L + 1)
  have h2 := alt_add_one L
  have heq : L + 2 = (L + 1) + 1 := by ring
  rw [heq, h1, h2, neg_neg]

lemma alt_periodic_two : Function.Periodic alt 2 := by
  intro L
  simpa [two_mul] using alt_add_two L

lemma abs_alt_le_one (L : ℝ) : |alt L| ≤ 1 := by
  unfold alt
  split_ifs <;> norm_num

lemma feasible_alt_eq {n : ℤ} {x : ℝ} (hx : (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1) :
    alt x = if Even n then (1 : ℝ) else -1 := by
  unfold alt
  have hfloor : Int.floor x = n := Int.floor_eq_iff.mpr ⟨hx.1, hx.2⟩
  rw [hfloor]

lemma measurable_alt : Measurable alt := by
  unfold alt
  refine Measurable.ite ?_ measurable_const measurable_const
  have hset : {x : ℝ | Even (Int.floor x)} = Int.floor ⁻¹' {n : ℤ | Even n} := rfl
  rw [hset]
  exact Int.measurable_floor (MeasurableSet.of_discrete)

lemma stronglyMeasurable_alt : StronglyMeasurable alt := measurable_alt.stronglyMeasurable

lemma continuousAt_alt_of_mem_Ioo {n : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) : ContinuousAt alt x := by
  have hconst : ∀ y ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), alt y = alt x := by
    intro y hy
    rw [feasible_alt_eq ⟨le_of_lt hy.1, hy.2⟩, feasible_alt_eq ⟨le_of_lt hx.1, hx.2⟩]
  have hev : alt =ᶠ[𝓝 x] fun _ => alt x := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hconst y hy
  exact hev.continuousAt

lemma G_alt_add_one (L : ℝ) : G alt (L + 1) = -G alt L := by
  unfold G
  have hpoint : ∀ w : ℝ, alt (L + 1 + w) * Real.exp w = -(alt (L + w) * Real.exp w) := by
    intro w
    rw [show L + 1 + w = (L + w) + 1 by ring, alt_add_one]
    ring
  simp_rw [hpoint, integral_neg]

/-- The elementary ODE lemma used for the explicit formula of `G`: if `f' = λ (s - f)` on
`(a,b)` and `f` is continuous on `[a,b]`, then `f(x) = s + (f(a)-s) exp(-λ(x-a))`. -/
lemma ODE_solution {f : ℝ → ℝ} {a b lam s : ℝ} (hab : a < b) (_hlam : 0 < lam)
    (hfcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (lam * (s - f x)) x) :
    f b = s + (f a - s) * Real.exp (-(lam * (b - a))) := by
  let g : ℝ → ℝ := fun x => (f x - s) * Real.exp (lam * x)
  have hgcont : ContinuousOn g (Set.Icc a b) := by
    exact (hfcont.sub continuousOn_const).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hgderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt g 0 x := by
    intro x hx
    have hf' := hderiv x hx
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (lam * y)) (lam * Real.exp (lam * x)) x := by
      have h1 : HasDerivAt (fun y : ℝ => lam * y) lam x := by
        simpa using (hasDerivAt_id x).const_mul lam
      convert h1.exp using 1
      ring
    have hprod := (hf'.sub_const s).mul hexp
    have hzero : lam * (s - f x) * Real.exp (lam * x) +
        (f x - s) * (lam * Real.exp (lam * x)) = 0 := by ring
    rw [hzero] at hprod
    exact hprod
  have hgdiff : DifferentiableOn ℝ g (Set.Ioo a b) := by
    intro x hx
    exact (hgderiv x hx).differentiableAt.differentiableWithinAt
  have hderivzero : Set.EqOn (deriv g) 0 (Set.Ioo a b) := by
    intro x hx
    exact (hgderiv x hx).deriv
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hgdiff hderivzero
  have hgIoo : Set.EqOn g (fun _ => c) (Set.Ioo a b) := fun x hx => hc x hx
  have hclosure : closure (Set.Ioo a b) = Set.Icc a b := closure_Ioo hab.ne
  have hgIcc : Set.EqOn g (fun _ => c) (Set.Icc a b) := by
    refine Set.EqOn.of_subset_closure hgIoo hgcont continuousOn_const
      (fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩) (by rw [hclosure])
  have hga : g a = c := hgIcc ⟨le_rfl, hab.le⟩
  have hgb : g b = c := hgIcc ⟨hab.le, le_rfl⟩
  have heq : g a = g b := hga.trans hgb.symm
  simp only [g] at heq
  have hden : Real.exp (lam * b) ≠ 0 := Real.exp_ne_zero _
  have heq2 : (f b - s) * Real.exp (lam * b) = (f a - s) * Real.exp (lam * a) := heq.symm
  have hfb : f b - s = (f a - s) * Real.exp (lam * a) / Real.exp (lam * b) := by
    rw [eq_div_iff hden]
    exact heq2
  have hfb' : f b = s + (f a - s) * (Real.exp (lam * a) / Real.exp (lam * b)) := by
    calc
      f b = (f b - s) + s := by ring
      _ = (f a - s) * Real.exp (lam * a) / Real.exp (lam * b) + s := by rw [hfb]
      _ = (f a - s) * (Real.exp (lam * a) / Real.exp (lam * b)) + s := by
        rw [mul_div_assoc]
      _ = s + (f a - s) * (Real.exp (lam * a) / Real.exp (lam * b)) := by ring
  rw [hfb']
  have hexpdiv : Real.exp (lam * a) / Real.exp (lam * b) = Real.exp (-(lam * (b - a))) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexpdiv]

lemma G_alt_add_two (L : ℝ) : G alt (L + 2) = G alt L := by
  have h1 := G_alt_add_one (L + 1)
  have h2 := G_alt_add_one L
  have heq : L + 2 = (L + 1) + 1 := by ring
  rw [heq, h1, h2, neg_neg]

lemma G_alt_periodic_two : Function.Periodic (G alt) 2 := by
  intro L
  simpa [two_mul] using G_alt_add_two L

lemma alt_zero : alt 0 = 1 := by norm_num [alt]
lemma alt_one : alt 1 = -1 := by norm_num [alt]

lemma G_alt_int_step (n : ℤ) :
    G alt ((n : ℝ) + 1) = alt (n : ℝ) + (G alt (n : ℝ) - alt (n : ℝ)) * Real.exp (-1) := by
  have hab : (n : ℝ) < (n : ℝ) + 1 := by linarith
  have hcont : ContinuousOn (G alt) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    (G_continuous stronglyMeasurable_alt abs_alt_le_one).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt (G alt) (1 * (alt (n : ℝ) - G alt x)) x := by
    intro x hx
    have hxIoo : x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) := hx
    have hG := G_hasDerivAt (h := alt) stronglyMeasurable_alt abs_alt_le_one
      (continuousAt_alt_of_mem_Ioo hxIoo)
    have hxalt : alt x = alt (n : ℝ) := by
      rw [feasible_alt_eq (n := n) (x := x) ⟨le_of_lt hx.1, hx.2⟩,
        feasible_alt_eq (n := n) (x := (n : ℝ)) ⟨le_rfl, by linarith⟩]
    rw [hxalt] at hG
    simpa using hG
  have hode := ODE_solution hab (by norm_num : (0 : ℝ) < 1) hcont hderiv
  simpa [show (1 : ℝ) * (((n : ℝ) + 1) - (n : ℝ)) = 1 by ring] using hode

lemma G_alt_zero : G alt 0 = -(Real.exp 1 - 1) / (Real.exp 1 + 1) := by
  have h0 : G alt 1 = 1 + (G alt 0 - 1) * Real.exp (-1) := by
    have := G_alt_int_step 0
    simpa [alt_zero] using this
  have h1 : G alt 2 = -1 + (G alt 1 + 1) * Real.exp (-1) := by
    have h := G_alt_int_step 1
    norm_num [alt_one] at h
    simpa using h
  have h2 : G alt 2 = G alt 0 := by
    have := G_alt_add_two 0
    simpa using this
  let r : ℝ := Real.exp (-1)
  have hx : G alt 0 = -1 + ((1 + (G alt 0 - 1) * r) + 1) * r := by
    calc
      G alt 0 = G alt 2 := h2.symm
      _ = -1 + (G alt 1 + 1) * r := h1
      _ = -1 + ((1 + (G alt 0 - 1) * r) + 1) * r := by rw [h0]
  have hE : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hE1 : Real.exp 1 + 1 ≠ 0 := by positivity
  have hEm1 : Real.exp 1 - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have hr : r = (Real.exp 1)⁻¹ := by simp [r, Real.exp_neg]
  rw [hr] at hx
  have hpoly : G alt 0 * Real.exp 1 ^ 2 =
      -Real.exp 1 ^ 2 + (Real.exp 1 + (G alt 0 - 1) + Real.exp 1) := by
    field_simp [hE] at hx
    linarith [hx]
  have hfact : (Real.exp 1 - 1) * (G alt 0 * (Real.exp 1 + 1) + (Real.exp 1 - 1)) = 0 := by
    have heq : (Real.exp 1 - 1) * (G alt 0 * (Real.exp 1 + 1) + (Real.exp 1 - 1)) =
        G alt 0 * Real.exp 1 ^ 2 -
          (-Real.exp 1 ^ 2 + (Real.exp 1 + (G alt 0 - 1) + Real.exp 1)) := by ring
    rw [heq, hpoly, sub_self]
  have hlin : G alt 0 * (Real.exp 1 + 1) + (Real.exp 1 - 1) = 0 :=
    (mul_eq_zero.mp hfact).resolve_left hEm1
  field_simp [hE1]
  linarith [hlin]

lemma G_alt_formula_Icc_zero_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    G alt x = 1 + (G alt 0 - 1) * Real.exp (-x) := by
  rcases eq_or_lt_of_le hx.1 with hx0 | hxpos
  · rw [← hx0]
    simp
  · have hxle : x ≤ 1 := hx.2
    have hcont : ContinuousOn (G alt) (Set.Icc (0 : ℝ) x) :=
      (G_continuous stronglyMeasurable_alt abs_alt_le_one).continuousOn
    have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) x,
        HasDerivAt (G alt) (1 * (1 - G alt y)) y := by
      intro y hy
      have hyIoo : y ∈ Set.Ioo ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + 1) := by
        constructor
        · simpa using hy.1
        · simp only [Int.cast_zero, zero_add]
          exact lt_of_lt_of_le hy.2 hxle
      have hG := G_hasDerivAt (h := alt) stronglyMeasurable_alt abs_alt_le_one
        (continuousAt_alt_of_mem_Ioo hyIoo)
      have hyalt : alt y = 1 := by
        rw [feasible_alt_eq (n := 0) (x := y)
          ⟨by simpa using le_of_lt hy.1, by simpa using lt_of_lt_of_le hy.2 hxle⟩]
        norm_num
      rw [hyalt] at hG
      simpa using hG
    have hode := ODE_solution (a := 0) (b := x) (lam := 1) (s := 1) hxpos
      (by norm_num) hcont hderiv
    simpa [show (1 : ℝ) * (x - 0) = x by ring] using hode

lemma exists_Icc_zero_two_of_periodic {f : ℝ → ℝ} (hper : Function.Periodic f 2) (L : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 2, f L = f t := by
  let k : ℤ := Int.floor (L / 2)
  let t : ℝ := L - 2 * (k : ℝ)
  have hk1 : (k : ℝ) ≤ L / 2 := Int.floor_le (L / 2)
  have hk2 : L / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (L / 2)
  have ht0 : 0 ≤ t := by
    have := mul_le_mul_of_nonneg_left hk1 (by norm_num : (0 : ℝ) ≤ 2)
    simp only [t]
    linarith
  have ht2 : t ≤ 2 := by
    have h2 : L < 2 * ((k : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hk2 (by norm_num : (0 : ℝ) < 2)
      linarith
    simp only [t]
    linarith
  refine ⟨t, ⟨ht0, ht2⟩, ?_⟩
  have hperk := hper.int_mul k
  have heq : t + (k : ℝ) * 2 = L := by
    simp only [t]
    ring
  have := hperk t
  rwa [heq] at this

lemma G_alt_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    G alt x ∈ Set.Icc (-altConst) altConst := by
  let E : ℝ := Real.exp 1
  let c : ℝ := (E - 1) / (E + 1)
  have hE : 0 < E := Real.exp_pos 1
  have hE1 : 0 < E + 1 := by positivity
  have hG0 : G alt 0 = -c := by
    rw [G_alt_zero]
    simp only [c, E]
    field_simp [hE1.ne']
  have hformula0 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      G alt x = 1 - (2 * E / (E + 1)) * Real.exp (-x) := by
    intro y hy
    have h := G_alt_formula_Icc_zero_one hy
    have hc1 : 1 + c = 2 * E / (E + 1) := by
      simp only [c]
      field_simp [hE1.ne']
      ring
    rw [h]
    have hGy0 : G alt 0 = -c := hG0
    have hcoef : -c - 1 = -(2 * E / (E + 1)) := by
      rw [← hc1]
      ring
    rw [hGy0, hcoef]
    ring
  have hbound01 : ∀ x ∈ Set.Icc (0 : ℝ) 1, -c ≤ G alt x ∧ G alt x ≤ c := by
    intro y hy
    have hform := hformula0 y hy
    have hy0 : 0 ≤ y := hy.1
    have hy1 : y ≤ 1 := hy.2
    have hexp_le_one : Real.exp (-y) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (show -y ≤ 0 by linarith)
    have hexp_ge_inv : Real.exp (-1) ≤ Real.exp (-y) := by
      exact Real.exp_le_exp.mpr (by linarith)
    have hcoef_pos : 0 < 2 * E / (E + 1) := by positivity
    constructor
    · rw [hform]
      have h1 : (2 * E / (E + 1)) * Real.exp (-y) ≤ 2 * E / (E + 1) := by
        have := mul_le_mul_of_nonneg_left hexp_le_one hcoef_pos.le
        simpa using this
      have h2 : 2 * E / (E + 1) = 1 + c := by
        simp only [c]
        field_simp [hE1.ne']
        ring
      have h3 : (1 : ℝ) - (1 + c) ≤ -c := by ring_nf; linarith
      linarith
    · rw [hform]
      have h1 : (2 * E / (E + 1)) * Real.exp (-1) ≤ (2 * E / (E + 1)) * Real.exp (-y) := by
        exact mul_le_mul_of_nonneg_left hexp_ge_inv hcoef_pos.le
      have h2 : (2 * E / (E + 1)) * Real.exp (-1) = 1 - c := by
        have : Real.exp (-1) = E⁻¹ := by simp [E, Real.exp_neg]
        have hc_sub : 1 - c = 2 / (E + 1) := by
          simp only [c]
          field_simp [hE1.ne']
          ring
        rw [this, hc_sub]
        field_simp [hE.ne', hE1.ne']
      linarith
  have hbound12 : ∀ x ∈ Set.Icc (1 : ℝ) 2, -c ≤ G alt x ∧ G alt x ≤ c := by
    intro y hy
    have hy1 : y - 1 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hy.1, hy.2]
    have hanti : G alt y = -G alt (y - 1) := by
      have h := G_alt_add_one (y - 1)
      have heq : y - 1 + 1 = y := by ring
      rw [heq] at h
      exact h
    have hb := hbound01 (y - 1) hy1
    rw [hanti]
    constructor <;> linarith [hb.1, hb.2]
  have hcalt : c = altConst := rfl
  rcases le_total x 1 with hx1 | hx1
  · have hb := hbound01 x ⟨hx.1, hx1⟩
    rw [hcalt] at hb
    exact hb
  · have hb := hbound12 x ⟨hx1, hx.2⟩
    rw [hcalt] at hb
    exact hb

theorem G_alt_range :
    Set.range (G alt) = Set.Icc (-altConst) altConst := by
  ext y
  constructor
  · rintro ⟨L, rfl⟩
    obtain ⟨t, ht, hGL⟩ := exists_Icc_zero_two_of_periodic G_alt_periodic_two L
    rw [hGL]
    exact G_alt_mem_Icc ht
  · intro hy
    have hG0 : G alt 0 = -altConst := by
      rw [G_alt_zero]
      simp only [altConst]
      field_simp
    have hG1 : G alt 1 = altConst := by
      have h := G_alt_add_one 0
      rw [hG0] at h
      simpa using h
    have hcont : ContinuousOn (G alt) (Set.Icc (0 : ℝ) 1) :=
      (G_continuous stronglyMeasurable_alt abs_alt_le_one).continuousOn
    have himg := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont
    rw [hG0, hG1] at himg
    obtain ⟨x, hx, hxy⟩ := himg hy
    exact ⟨x, hxy⟩

/-! ## The base-2 companion example -/

/-- Base-2 rescaling of the alternating step function: `alt₂(u) = alt(u / log 2)`. -/
noncomputable def alt2 (u : ℝ) : ℝ := alt (u / Real.log 2)

/-- The base-2 analogue of `G`, in the variable `L = log₂ K`:
`G₂(L) = ∫_{-∞}^0 alt(L+w) 2^w log 2 dw = G alt₂ (L log 2)`. -/
noncomputable def Gbase2 (L : ℝ) : ℝ := G alt2 (L * Real.log 2)

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log2_ne_zero : Real.log 2 ≠ 0 := ne_of_gt log2_pos

lemma alt2_add_log2 (u : ℝ) : alt2 (u + Real.log 2) = -alt2 u := by
  unfold alt2
  have hdiv : (u + Real.log 2) / Real.log 2 = u / Real.log 2 + 1 := by
    field_simp [log2_ne_zero]
  rw [hdiv, alt_add_one]

lemma alt2_periodic_two_log : Function.Periodic alt2 (2 * Real.log 2) := by
  intro u
  have heq : u + 2 * Real.log 2 = (u + Real.log 2) + Real.log 2 := by ring
  rw [heq, alt2_add_log2, alt2_add_log2, neg_neg]

lemma abs_alt2_le_one (u : ℝ) : |alt2 u| ≤ 1 := abs_alt_le_one _

lemma stronglyMeasurable_alt2 : StronglyMeasurable alt2 := by
  unfold alt2
  exact stronglyMeasurable_alt.comp_measurable (measurable_id.div_const _)

lemma continuousAt_alt2_of_mem_Ioo {n : ℤ} {u : ℝ}
    (hu : u / Real.log 2 ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) : ContinuousAt alt2 u := by
  unfold alt2
  have hcont_div : ContinuousAt (fun v : ℝ => v / Real.log 2) u :=
    continuousAt_id.div_const _
  have hcont_alt : ContinuousAt alt (u / Real.log 2) := continuousAt_alt_of_mem_Ioo hu
  have hcomp : ContinuousAt (alt ∘ fun v : ℝ => v / Real.log 2) u :=
    ContinuousAt.comp (f := fun v : ℝ => v / Real.log 2) hcont_alt hcont_div
  exact hcomp

lemma G_alt2_add_log2 (u : ℝ) : G alt2 (u + Real.log 2) = -G alt2 u := by
  unfold G
  have hpoint : ∀ w : ℝ, alt2 (u + Real.log 2 + w) * Real.exp w =
      -(alt2 (u + w) * Real.exp w) := by
    intro w
    rw [show u + Real.log 2 + w = (u + w) + Real.log 2 by ring, alt2_add_log2]
    ring
  simp_rw [hpoint, integral_neg]

lemma Gbase2_add_one (L : ℝ) : Gbase2 (L + 1) = -Gbase2 L := by
  unfold Gbase2
  have harg : (L + 1) * Real.log 2 = L * Real.log 2 + Real.log 2 := by ring
  rw [harg, G_alt2_add_log2]

lemma Gbase2_add_two (L : ℝ) : Gbase2 (L + 2) = Gbase2 L := by
  have h1 := Gbase2_add_one (L + 1)
  have h2 := Gbase2_add_one L
  have heq : L + 2 = (L + 1) + 1 := by ring
  rw [heq, h1, h2, neg_neg]

lemma Gbase2_periodic_two : Function.Periodic Gbase2 2 := by
  intro L
  simpa [two_mul] using Gbase2_add_two L

lemma hasDerivAt_Gbase2_of_mem_Ioo {n : ℤ} {L : ℝ}
    (hL : L ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :
    HasDerivAt Gbase2 (Real.log 2 * (alt (n : ℝ) - Gbase2 L)) L := by
  let u : ℝ := L * Real.log 2
  have hu_alt2 : u / Real.log 2 ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) := by
    simp only [u]
    field_simp [log2_ne_zero]
    exact hL
  have hcont_alt2 : ContinuousAt alt2 u := continuousAt_alt2_of_mem_Ioo hu_alt2
  have hG := G_hasDerivAt (h := alt2) stronglyMeasurable_alt2 abs_alt2_le_one hcont_alt2
  have harg : HasDerivAt (fun x : ℝ => x * Real.log 2) (Real.log 2) L := by
    simpa using (hasDerivAt_id L).mul_const (Real.log 2)
  have hcomp := hG.comp L harg
  have hu_eq : u = L * Real.log 2 := rfl
  have hLalt : alt2 u = alt (n : ℝ) := by
    simp only [alt2, u]
    have hdiv : L * Real.log 2 / Real.log 2 = L := by field_simp [log2_ne_zero]
    rw [hdiv]
    rw [feasible_alt_eq (n := n) (x := L) ⟨le_of_lt hL.1, hL.2⟩,
      feasible_alt_eq (n := n) (x := (n : ℝ)) ⟨le_rfl, by linarith⟩]
  have hcomp' : HasDerivAt (fun x : ℝ => G alt2 (x * Real.log 2))
      ((alt2 u - G alt2 u) * Real.log 2) L := hcomp
  have hderiv_eq : (alt2 u - G alt2 u) * Real.log 2 =
      Real.log 2 * (alt (n : ℝ) - Gbase2 L) := by
    simp only [Gbase2, u]
    rw [hLalt]
    ring
  rw [hderiv_eq] at hcomp'
  change HasDerivAt (fun x : ℝ => G alt2 (x * Real.log 2))
    (Real.log 2 * (alt (n : ℝ) - G alt2 (L * Real.log 2))) L
  exact hcomp'

lemma continuous_Gbase2 : Continuous Gbase2 := by
  unfold Gbase2
  exact (G_continuous stronglyMeasurable_alt2 abs_alt2_le_one).comp
    (continuous_id.mul continuous_const)

lemma Gbase2_int_step (n : ℤ) :
    Gbase2 ((n : ℝ) + 1) =
      alt (n : ℝ) + (Gbase2 (n : ℝ) - alt (n : ℝ)) * (1 / 2 : ℝ) := by
  have hab : (n : ℝ) < (n : ℝ) + 1 := by linarith
  have hcont : ContinuousOn Gbase2 (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    continuous_Gbase2.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt Gbase2 (Real.log 2 * (alt (n : ℝ) - Gbase2 x)) x :=
    fun x hx => hasDerivAt_Gbase2_of_mem_Ioo hx
  have hode := ODE_solution (f := Gbase2) (a := (n : ℝ)) (b := (n : ℝ) + 1)
    (lam := Real.log 2) (s := alt (n : ℝ)) hab log2_pos hcont hderiv
  have hexp : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  simpa [hexp] using hode

lemma Gbase2_zero : Gbase2 0 = -(1 / 3 : ℝ) := by
  have h0 : Gbase2 1 = 1 + (Gbase2 0 - 1) * (1 / 2 : ℝ) := by
    have h := Gbase2_int_step 0
    simpa [alt_zero] using h
  have h1 : Gbase2 2 = -1 + (Gbase2 1 + 1) * (1 / 2 : ℝ) := by
    have h := Gbase2_int_step 1
    norm_num [alt_one] at h
    simpa using h
  have h2 : Gbase2 2 = Gbase2 0 := by
    have h := Gbase2_add_two 0
    simpa using h
  have hx : Gbase2 0 = -1 + ((1 + (Gbase2 0 - 1) * (1 / 2 : ℝ)) + 1) * (1 / 2 : ℝ) := by
    calc
      Gbase2 0 = Gbase2 2 := h2.symm
      _ = -1 + (Gbase2 1 + 1) * (1 / 2 : ℝ) := h1
      _ = -1 + ((1 + (Gbase2 0 - 1) * (1 / 2 : ℝ)) + 1) * (1 / 2 : ℝ) := by rw [h0]
  field_simp at hx ⊢
  linarith

lemma Gbase2_formula_Icc_zero_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Gbase2 x = 1 + (Gbase2 0 - 1) * Real.exp (-(Real.log 2 * x)) := by
  rcases eq_or_lt_of_le hx.1 with hx0 | hxpos
  · rw [← hx0]
    simp
  · have hxle : x ≤ 1 := hx.2
    have hcont : ContinuousOn Gbase2 (Set.Icc (0 : ℝ) x) := continuous_Gbase2.continuousOn
    have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) x,
        HasDerivAt Gbase2 (Real.log 2 * (1 - Gbase2 y)) y := by
      intro y hy
      have hyIoo : y ∈ Set.Ioo ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + 1) := by
        constructor
        · simpa using hy.1
        · simp only [Int.cast_zero, zero_add]
          exact lt_of_lt_of_le hy.2 hxle
      have h := hasDerivAt_Gbase2_of_mem_Ioo (n := 0) hyIoo
      -- alt (0:ℝ) = 1
      have h0 : alt ((0 : ℤ) : ℝ) = 1 := by simpa using alt_zero
      rw [h0] at h
      exact h
    have hode := ODE_solution (f := Gbase2) (a := 0) (b := x)
      (lam := Real.log 2) (s := 1) hxpos log2_pos hcont hderiv
    simpa [show Real.log 2 * (x - 0) = Real.log 2 * x by ring] using hode

lemma Gbase2_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    Gbase2 x ∈ Set.Icc (-(1 / 3 : ℝ)) (1 / 3 : ℝ) := by
  have hG0 : Gbase2 0 = -(1 / 3 : ℝ) := Gbase2_zero
  have hformula0 : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      Gbase2 y = 1 - (4 / 3 : ℝ) * Real.exp (-(Real.log 2 * y)) := by
    intro y hy
    have h := Gbase2_formula_Icc_zero_one hy
    rw [hG0] at h
    rw [h]
    ring
  have hbound01 : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      -(1 / 3 : ℝ) ≤ Gbase2 y ∧ Gbase2 y ≤ 1 / 3 := by
    intro y hy
    have hy0 : 0 ≤ y := hy.1
    have hy1 : y ≤ 1 := hy.2
    have hp : 0 < Real.log 2 := log2_pos
    have hlow : Real.exp (-Real.log 2) ≤ Real.exp (-(Real.log 2 * y)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hhigh : Real.exp (-(Real.log 2 * y)) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (show -(Real.log 2 * y) ≤ 0 by nlinarith)
    have hhalf : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hformula0 y hy]
    constructor
    · have : (4 / 3 : ℝ) * Real.exp (-(Real.log 2 * y)) ≤ 4 / 3 := by
        have := mul_le_mul_of_nonneg_left hhigh (by norm_num : (0 : ℝ) ≤ 4 / 3)
        linarith
      linarith
    · have : (4 / 3 : ℝ) * (1 / 2 : ℝ) ≤ (4 / 3 : ℝ) * Real.exp (-(Real.log 2 * y)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4 / 3)
        rw [← hhalf]
        exact hlow
      linarith
  have hbound12 : ∀ y ∈ Set.Icc (1 : ℝ) 2,
      -(1 / 3 : ℝ) ≤ Gbase2 y ∧ Gbase2 y ≤ 1 / 3 := by
    intro y hy
    have hy1 : y - 1 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hy.1, hy.2]
    have hanti : Gbase2 y = -Gbase2 (y - 1) := by
      have h := Gbase2_add_one (y - 1)
      have heq : y - 1 + 1 = y := by ring
      rw [heq] at h
      exact h
    have hb := hbound01 (y - 1) hy1
    rw [hanti]
    constructor <;> linarith [hb.1, hb.2]
  rcases le_total x 1 with hx1 | hx1
  · exact hbound01 x ⟨hx.1, hx1⟩
  · exact hbound12 x ⟨hx1, hx.2⟩

theorem Gbase2_range :
    Set.range Gbase2 = Set.Icc (-(1 / 3 : ℝ)) (1 / 3 : ℝ) := by
  ext y
  constructor
  · rintro ⟨L, rfl⟩
    obtain ⟨t, ht, hLt⟩ := exists_Icc_zero_two_of_periodic Gbase2_periodic_two L
    rw [hLt]
    exact Gbase2_mem_Icc ht
  · intro hy
    have hG0 : Gbase2 0 = -(1 / 3 : ℝ) := Gbase2_zero
    have hG1 : Gbase2 1 = (1 / 3 : ℝ) := by
      have h := Gbase2_add_one 0
      rw [hG0] at h
      norm_num at h
      exact h
    have hcont : ContinuousOn Gbase2 (Set.Icc (0 : ℝ) 1) := continuous_Gbase2.continuousOn
    have himg := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont
    rw [hG0, hG1] at himg
    obtain ⟨x, hx, hxy⟩ := himg hy
    exact ⟨x, hxy⟩

lemma Gbase2_eq_integral (L : ℝ) :
    Gbase2 L = ∫ w in Set.Iic (0 : ℝ),
      alt (L + w) * (Real.exp (w * Real.log 2) * Real.log 2) := by
  have hpos : (0 : ℝ) < Real.log 2 := log2_pos
  have himg : (fun s : ℝ => s * Real.log 2) '' Set.Iic (0 : ℝ) = Set.Iic (0 : ℝ) := by
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      simp only [Set.mem_Iic] at hs ⊢
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hs hpos.le]
    · intro hw
      refine ⟨w / Real.log 2, ?_, ?_⟩
      · simp only [Set.mem_Iic] at hw ⊢
        field_simp [hpos.ne']
        nlinarith
      · field_simp [hpos.ne']
  -- rewrite the left side as the integral over Iic 0 of the pullback
  unfold Gbase2 G
  have hleft : ∫ w in Set.Iic (0 : ℝ),
      alt2 ((L * Real.log 2) + w) * Real.exp w =
      ∫ w in (fun s : ℝ => s * Real.log 2) '' Set.Iic (0 : ℝ),
        alt2 ((L * Real.log 2) + w) * Real.exp w := by rw [himg]
  rw [hleft]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
    (f := fun s : ℝ => s * Real.log 2) (f' := fun _ => Real.log 2)
    (fun s _ => by
      have hd : HasDerivAt (fun t : ℝ => t * Real.log 2) (Real.log 2) s := by
        simpa using (hasDerivAt_id s).mul_const (Real.log 2)
      exact hd.hasDerivWithinAt)
    (fun s _ t _ hst => by
      have : s * Real.log 2 = t * Real.log 2 := hst
      exact mul_right_cancel₀ hpos.ne' this)
    (fun w => alt2 ((L * Real.log 2) + w) * Real.exp w)]
  congr 1
  ext s
  simp only [alt2, abs_of_pos hpos, smul_eq_mul]
  have hdiv : (L * Real.log 2 + s * Real.log 2) / Real.log 2 = L + s := by
    field_simp [hpos.ne']
  rw [hdiv]
  ring

/-! ## Wrappers under the paper's hypotheses -/

theorem G_continuous_of_periodic_bv {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbound : ∃ M : ℝ, ∀ x, |h x| ≤ M)
    (hbv : BoundedVariationOn h (Set.Icc 0 p)) : Continuous (G h) := by
  obtain ⟨M, hM⟩ := hbound
  exact G_continuous (stronglyMeasurable_of_periodic_bv hp hper hbv) hM

theorem G_hasDerivAt_of_periodic_bv {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbound : ∃ M : ℝ, ∀ x, |h x| ≤ M)
    (hbv : BoundedVariationOn h (Set.Icc 0 p)) {x : ℝ} (hc : ContinuousAt h x) :
    HasDerivAt (G h) (h x - G h x) x := by
  obtain ⟨M, hM⟩ := hbound
  exact G_hasDerivAt (stronglyMeasurable_of_periodic_bv hp hper hbv) hM hc

theorem runMean_isBigO {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbound : ∃ M : ℝ, ∀ x, |h x| ≤ M)
    (hbv : BoundedVariationOn h (Set.Icc 0 p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 2 ≤ K →
      |runMean h K - G h (Real.log (K : ℝ))| ≤ C * (Real.log (K : ℝ) / (K : ℝ)) :=
  runMean_asymptotic hp hper hbound hbv

/-- Bundled form of Theorem `thm:logper` (`§6.3`): asymptotic, continuity, periodicity,
derivative identity and the convergence criterion. -/
theorem thm_logper {h : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hbound : ∃ M : ℝ, ∀ x, |h x| ≤ M)
    (hbv : BoundedVariationOn h (Set.Icc 0 p)) :
    Continuous (G h) ∧
    Function.Periodic (G h) p ∧
    (∀ x : ℝ, ContinuousAt h x → HasDerivAt (G h) (h x - G h x) x) ∧
    (∀ᵐ x ∂volume, HasDerivAt (G h) (h x - G h x) x) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 2 ≤ K →
      |runMean h K - G h (Real.log (K : ℝ))| ≤ C * (Real.log (K : ℝ) / (K : ℝ))) ∧
    ((∃ c : ℝ, Tendsto (runMean h) atTop (𝓝 c)) ↔
      ∃ c : ℝ, h =ᵐ[volume] fun _ => c) := by
  obtain ⟨M, hM⟩ := hbound
  have hsm : StronglyMeasurable h := stronglyMeasurable_of_periodic_bv hp hper hbv
  refine ⟨G_continuous_of_periodic_bv hp hper ⟨M, hM⟩ hbv,
    G_periodic hper, ?_, G_hasDerivAt_ae hp hper hbv hsm hM,
    runMean_asymptotic hp hper ⟨M, hM⟩ hbv,
    runMean_tendsto_iff hp hper ⟨M, hM⟩ hbv⟩
  intro x hx
  exact G_hasDerivAt hsm hM hx

/-- The two companion examples: natural log gives `±(e-1)/(e+1)` and base 2 gives `±1/3`. -/
theorem companion_examples :
    Set.range (G alt) = Set.Icc (-altConst) altConst ∧
    Set.range Gbase2 = Set.Icc (-(1 / 3 : ℝ)) (1 / 3 : ℝ) :=
  ⟨G_alt_range, Gbase2_range⟩

end LogPer
