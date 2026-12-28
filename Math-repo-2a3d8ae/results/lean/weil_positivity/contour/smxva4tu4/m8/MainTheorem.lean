import BoundaryFinal

open MeasureTheory Complex Real Filter
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilCSM
open WeilEF WeilContour WeilCritLineRe

/-- Polynomial growth bound for `ζ'/ζ` on the strip `a ≤ Re s ≤ b` at heights `±T`. -/
def HorizontalGrowthBound (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, A < 2 ∧
    ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ C * T ^ A

lemma norm_zeroWeight_le_one (ρ : ℂ) : ‖zeroWeight ρ‖ ≤ 1 := by
  unfold zeroWeight
  split_ifs <;> norm_num

lemma measurable_Flit {g : ℝ → ℝ} (hg : EvenRealTest g) : Measurable (Flit g) := by
  have hζ : Measurable riemannZeta :=
    measurable_of_continuousOn_compl_singleton 1 differentiableOn_riemannZeta.continuousOn
  have hder : Measurable (deriv riemannZeta) := measurable_deriv _
  have hlog : Measurable (fun z => -logDeriv riemannZeta z) := by
    have hEq : (fun z => -logDeriv riemannZeta z) =
        fun z => -(deriv riemannZeta z / riemannZeta z) := by
      funext z; rw [logDeriv_apply]
    rw [hEq]
    exact (hder.div hζ).neg
  have hΦ : Measurable (Phi g) := (Phi_differentiable hg).continuous.measurable
  exact hlog.mul hΦ

/-- Integrability of the real part of `(-ζ'/ζ)·Φ` on the critical line. -/
lemma integrable_re_Flit_crit {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (fun t : ℝ => (Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re) := by
  set φ : ℝ → ℝ := fun t => ∫ u : ℝ, g u * Real.cos (t * u) with hφ_def
  have hΦ : ∀ t : ℝ, Phi g (1 / 2 + Complex.I * (t : ℂ)) = (φ t : ℂ) := fun t =>
    Phi_critical_line hg t
  have hfhat_phi : ∀ t : ℝ, WeilEF.fhat g (t : ℂ) = (φ t : ℂ) := by
    intro t
    have harg : ((1 / 2 + Complex.I * (t : ℂ) - 1 / 2) / Complex.I) = (t : ℂ) := by
      field_simp [Complex.I_ne_zero]
      ring
    calc WeilEF.fhat g (t : ℂ)
        = WeilEF.fhat g (((1 / 2 + Complex.I * (t : ℂ)) - 1 / 2) / Complex.I) := by rw [harg]
      _ = Phi g (1 / 2 + Complex.I * (t : ℂ)) := (Phi_eq_fhat g _).symm
      _ = (φ t : ℂ) := hΦ t
  have hF_re : ∀ t : ℝ,
      (Flit g (1 / 2 + Complex.I * (t : ℂ))).re =
        (-logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ))).re * φ t := by
    intro t; rw [Flit, hΦ]; simp [Complex.mul_re]
  have hre_eq : (fun t : ℝ => (Flit g (1 / 2 + Complex.I * (t : ℂ))).re) =ᵐ[volume]
      fun t : ℝ => φ t * (-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re) := by
    filter_upwards [ae_re_neg_logDeriv_zeta_critical_line] with t ht
    rw [hF_re t, ht]
    ring
  have hφ_cont : Continuous φ := by
    have h : Continuous (fun t : ℝ => Phi g (1 / 2 + Complex.I * (t : ℂ))) :=
      (Phi_differentiable hg).continuous.comp (by fun_prop)
    have hre : Continuous (fun t : ℝ => (Phi g (1 / 2 + Complex.I * (t : ℂ))).re) :=
      Complex.continuous_re.comp h
    refine hre.congr ?_
    intro t
    rw [hΦ t]
    simp
  let R : ℝ → ℝ := fun t => φ t * (-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)
  have hR_cont : Continuous R := by
    refine hφ_cont.mul ?_
    refine continuous_const.add (continuous_const.mul ?_)
    simpa [mul_comm, div_eq_mul_inv] using continuous_re_digamma_line
  have hlogpi_le : |Real.log Real.pi| ≤ 3 := by
    have hpos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.two_le_pi])
    rw [abs_of_pos hpos]
    have h1 := Real.log_le_sub_one_of_pos Real.pi_pos
    have hpi : Real.pi < 4 := by linarith [Real.pi_lt_four]
    linarith
  have hR_bound : ∀ t : ℝ, |R t| ≤ 102 * ((1 + t ^ 2) * ‖WeilEF.fhat g (t : ℂ)‖) := by
    intro t
    have hψ := abs_re_digamma_le t
    have hφeq : |φ t| = ‖WeilEF.fhat g (t : ℂ)‖ := by
      rw [hfhat_phi t, Complex.norm_real, Real.norm_eq_abs]
    have hlin : |-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re| ≤ 102 * (1 + t ^ 2) := by
      calc |-(1 / 2) * Real.log Real.pi +
            (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re|
          ≤ |-(1 / 2) * Real.log Real.pi| +
              |(1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re| := abs_add_le _ _
        _ ≤ (3 / 2) + (1 / 2) * (201 * (1 + t ^ 2)) := by
            have h1 : |-(1 / 2) * Real.log Real.pi| = (1 / 2) * |Real.log Real.pi| := by
              rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
            have h2 : |(1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re| =
                (1 / 2) * |(Complex.digamma (1 / 4 + Complex.I * t / 2)).re| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
            rw [h1, h2]
            nlinarith [hlogpi_le, hψ]
        _ ≤ 102 * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
    have h2 : |R t| = |φ t| * |(-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)| := by
      simp only [R, abs_mul]
    have hstep : |φ t| * |(-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)|
        ≤ |φ t| * (102 * (1 + t ^ 2)) :=
      mul_le_mul_of_nonneg_left hlin (abs_nonneg _)
    have hfinal : |φ t| * (102 * (1 + t ^ 2)) =
        102 * ((1 + t ^ 2) * ‖WeilEF.fhat g (t : ℂ)‖) := by
      rw [hφeq]; ring
    exact le_trans (le_of_eq h2) (le_trans hstep (le_of_eq hfinal))
  have hR_int : Integrable R := by
    have hdom : Integrable (fun t : ℝ =>
        102 * ((1 + t ^ 2) * ‖WeilEF.fhat g (t : ℂ)‖)) :=
      (integrable_fhat_norm_pow2_weil hg).const_mul 102
    refine Integrable.mono' hdom hR_cont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact hR_bound t
  exact hR_int.congr hre_eq.symm

/-- Horizontal edges vanish: under `HorizontalGrowthBound (1/2) c`, the difference of the
top and bottom horizontal integrals over `[1/2, c]` tends to `0`. -/
lemma tendsto_horizontal_half {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (hG : HorizontalGrowthBound (1 / 2) c) :
    Tendsto (fun T : ℝ =>
      (∫ x in (1 / 2)..c,
        Flit g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (1 / 2)..c,
        Flit g ((x : ℂ) + (T : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, A, hA, hbound⟩ := hG
  obtain ⟨Cg, hCg, hPhi⟩ := exists_Phi_decay_strip_half hg c
  have hab : (1 / 2 : ℝ) ≤ c := by linarith
  let M : ℝ := 2 * (c - 1 / 2) * C * Cg
  have hM : 0 ≤ M := by
    have : 0 ≤ c - 1 / 2 := by linarith
    positivity
  have hlim : Tendsto (fun T : ℝ => M * T ^ (A - 2)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (y := 2 - A) (by linarith)).const_mul M
    have hEq : (fun T : ℝ => M * T ^ (-(2 - A))) = fun T : ℝ => M * T ^ (A - 2) := by
      funext T; congr 1; ring
    rw [hEq] at hpow
    simpa using hpow
  refine squeeze_zero_norm' (a := fun T : ℝ => M * T ^ (A - 2)) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hT0 : 0 ≤ T := by linarith
  have hTA : 0 ≤ T ^ A := Real.rpow_nonneg hT0 A
  have hbound_plus := WeilContourShift.norm_horizontal_integral_le (g := g) hg
    (a := (1 / 2 : ℝ)) (b := c) (D := C * T ^ A) (Y := T) (Cg := Cg) hab
    (mul_nonneg hC hTA) hCg hPhi (fun σ hσ1 hσ2 => (hbound T hT σ hσ1 hσ2).1)
  have hbound_minus := WeilContourShift.norm_horizontal_integral_le (g := g) hg
    (a := (1 / 2 : ℝ)) (b := c) (D := C * T ^ A) (Y := -T) (Cg := Cg) hab
    (mul_nonneg hC hTA) hCg hPhi (fun σ hσ1 hσ2 => by
      have := (hbound T hT σ hσ1 hσ2).2
      simpa using this)
  have hsum : ‖(∫ x in (1 / 2)..c,
        Flit g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (1 / 2)..c,
        Flit g ((x : ℂ) + (T : ℂ) * Complex.I))‖
      ≤ ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + (-T) ^ 2)) +
        ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + T ^ 2)) := by
    simpa [Flit] using le_trans (norm_sub_le _ _) (add_le_add hbound_minus hbound_plus)
  have hle2 : ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + (-T) ^ 2)) +
        ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + T ^ 2))
      = M * (T ^ A / (1 + T ^ 2)) := by
    have hsq : (-T) ^ 2 = T ^ 2 := by ring
    rw [hsq]
    dsimp [M]
    ring
  have hfrac : T ^ A / (1 + T ^ 2) ≤ T ^ (A - 2) := by
    have hposT : 0 < T := by linarith
    have h1 : T ^ A / (1 + T ^ 2) ≤ T ^ A / T ^ 2 := by
      apply div_le_div_of_nonneg_left hTA (by positivity)
      nlinarith [sq_nonneg T]
    have h2 : T ^ A / T ^ 2 = T ^ (A - 2) := by
      rw [← Real.rpow_two (x := T), ← Real.rpow_sub hposT A 2]
    linarith
  calc ‖(∫ x in (1 / 2)..c,
        Flit g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (1 / 2)..c,
        Flit g ((x : ℂ) + (T : ℂ) * Complex.I))‖
      ≤ ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + (-T) ^ 2)) +
        ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + T ^ 2)) := hsum
    _ = M * (T ^ A / (1 + T ^ 2)) := hle2
    _ ≤ M * T ^ (A - 2) := mul_le_mul_of_nonneg_left hfrac hM

/-- The integral of a continuous function from `c₀` to `a` tends to `0` as `a ↓ c₀`. -/
lemma tendsto_intervalIntegral_left_zero {F : ℝ → ℂ} {c0 b : ℝ} (hc : c0 < b)
    (hF : ContinuousOn F (Set.Icc c0 b)) :
    Tendsto (fun a : ℝ => ∫ x in c0..a, F x) (𝓝[>] c0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := c0) (b := b)).exists_bound_of_continuousOn
    (f := F) hF
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hlim : Tendsto (fun a : ℝ => max M 0 * (a - c0)) (𝓝[>] c0) (𝓝 0) := by
    have hcont : Continuous (fun a : ℝ => a - c0) := by fun_prop
    have h1 : Tendsto (fun a : ℝ => a - c0) (𝓝[>] c0) (𝓝 0) := by
      have h0 := (hcont.continuousAt (x := c0)).tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    simpa using h1.const_mul (max M 0)
  refine squeeze_zero_norm' (a := fun a : ℝ => max M 0 * (a - c0)) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hc] with a ha
  have hle : ∀ x ∈ Set.uIoc c0 a, ‖F x‖ ≤ max M 0 := by
    intro x hx
    have hca : c0 ≤ a := le_of_lt ha.1
    rw [Set.uIoc_of_le hca] at hx
    have hxI : x ∈ Set.Icc c0 b := ⟨le_of_lt hx.1, le_trans hx.2 (le_of_lt ha.2)⟩
    exact le_trans (hM x hxI) (le_max_left _ _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
  have habs : |a - c0| = a - c0 := abs_of_nonneg (by linarith [ha.1])
  rw [habs] at h
  exact h

/-- Continuity of `a ↦ ∫_a^b F` at the left endpoint `c₀`. -/
lemma tendsto_intervalIntegral_right_const {F : ℝ → ℂ} {c0 b : ℝ} (hc : c0 < b)
    (hF : ContinuousOn F (Set.Icc c0 b)) :
    Tendsto (fun a : ℝ => ∫ x in a..b, F x) (𝓝[>] c0) (𝓝 (∫ x in c0..b, F x)) := by
  have hleft := tendsto_intervalIntegral_left_zero hc hF
  have hInt : IntervalIntegrable F volume c0 b := by
    have hF' : ContinuousOn F (Set.uIcc c0 b) := by rwa [Set.uIcc_of_le hc.le]
    exact hF'.intervalIntegrable
  have heq : ∀ᶠ a : ℝ in 𝓝[>] c0,
      ∫ x in a..b, F x = (∫ x in c0..b, F x) - ∫ x in c0..a, F x := by
    filter_upwards [Ioo_mem_nhdsGT hc] with a ha
    have ha_le : a ≤ b := le_of_lt ha.2
    have hF_a : ContinuousOn F (Set.Icc c0 a) :=
      hF.mono (Set.Icc_subset_Icc_right ha_le)
    have hInt_a : IntervalIntegrable F volume c0 a := by
      have hF_a' : ContinuousOn F (Set.uIcc c0 a) := by
        rwa [Set.uIcc_of_le (le_of_lt ha.1)]
      exact hF_a'.intervalIntegrable
    exact (intervalIntegral.integral_interval_sub_left hInt hInt_a).symm
  have hlim := (tendsto_const_nhds (x := ∫ x in c0..b, F x)).sub hleft
  simpa using hlim.congr' (heq.mono (fun a ha => ha.symm))

/-- Split of the weighted zero sum: the weight `1/2` on the critical line yields
`∑_{Re>1/2} m Φ + (1/2) ∑_{Re=1/2} m Φ`. -/
lemma sum_strip_split (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ =
      (∑ ρ ∈ (stripSet T).filter (fun ρ => 1 / 2 < ρ.re), zeroMult ρ * Phi g ρ) +
        (1 / 2) * ∑ ρ ∈ critZeros T, zeroMult ρ * Phi g ρ := by
  set S := stripSet T
  set A := S.filter (fun ρ : ℂ => 1 / 2 < ρ.re)
  set B := S.filter (fun ρ : ℂ => ρ.re < 1 / 2)
  set C := S.filter (fun ρ : ℂ => ρ.re = 1 / 2)
  have hCeq : C = critZeros T := rfl
  have hsplit1 : ∑ ρ ∈ S, zeroMult ρ * zeroWeight ρ * Phi g ρ =
      ∑ ρ ∈ A, zeroMult ρ * zeroWeight ρ * Phi g ρ +
        ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re),
          zeroMult ρ * zeroWeight ρ * Phi g ρ :=
    (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => 1 / 2 < ρ.re)
      (fun ρ => zeroMult ρ * zeroWeight ρ * Phi g ρ)).symm
  have hsplit2 : ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re),
        zeroMult ρ * zeroWeight ρ * Phi g ρ =
      ∑ ρ ∈ C, zeroMult ρ * zeroWeight ρ * Phi g ρ +
        ∑ ρ ∈ B, zeroMult ρ * zeroWeight ρ * Phi g ρ := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re)) (fun ρ : ℂ => ρ.re = 1 / 2)
      (fun ρ => zeroMult ρ * zeroWeight ρ * Phi g ρ)]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ρ; simp only [Finset.mem_filter, C]
      constructor
      · rintro ⟨⟨hρS, _⟩, hre⟩; exact ⟨hρS, hre⟩
      · rintro ⟨hρS, hre⟩; exact ⟨⟨hρS, by rw [hre]; simp⟩, hre⟩
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ρ; simp only [Finset.mem_filter, B]
      constructor
      · rintro ⟨⟨hρS, hnot⟩, hne⟩
        exact ⟨hρS, lt_of_le_of_ne (le_of_not_gt hnot) hne⟩
      · rintro ⟨hρS, hlt⟩
        exact ⟨⟨hρS, not_lt.mpr (le_of_lt hlt)⟩, ne_of_lt hlt⟩
  have hA : ∑ ρ ∈ A, zeroMult ρ * zeroWeight ρ * Phi g ρ =
      ∑ ρ ∈ A, zeroMult ρ * Phi g ρ := by
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    rw [zeroWeight, if_pos hρ.2]
    ring
  have hB : ∑ ρ ∈ B, zeroMult ρ * zeroWeight ρ * Phi g ρ = 0 := by
    refine Finset.sum_eq_zero ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have hnot : ¬ 1 / 2 < ρ.re := not_lt.mpr (le_of_lt hρ.2)
    have hne : ρ.re ≠ 1 / 2 := ne_of_lt hρ.2
    rw [zeroWeight, if_neg hnot, if_neg hne]
    ring
  have hC : ∑ ρ ∈ C, zeroMult ρ * zeroWeight ρ * Phi g ρ =
      (1 / 2) * ∑ ρ ∈ C, zeroMult ρ * Phi g ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have hnot : ¬ 1 / 2 < ρ.re := by rw [hρ.2]; simp
    rw [zeroWeight, if_neg hnot, if_pos hρ.2]
    ring
  rw [hsplit1, hsplit2, hA, hB, hC, add_zero, hCeq]

/-- A finite set has a positive gap above `1/2`. -/
lemma exists_small_above_half (Z : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ ρ ∈ Z, 1 / 2 < ρ.re → 1 / 2 + δ ≤ ρ.re := by
  classical
  set Z' := Z.filter (fun ρ : ℂ => 1 / 2 < ρ.re) with hZ'
  by_cases hZ : Z'.Nonempty
  · set d := (Z'.image (fun ρ : ℂ => ρ.re - 1 / 2)).min' (hZ.image _)
    have hdpos : 0 < d := by
      have hmem := Finset.min'_mem _ (hZ.image (fun ρ : ℂ => ρ.re - 1 / 2))
      rcases Finset.mem_image.mp hmem with ⟨ρ, hρ, hdeq⟩
      have hgt : 1 / 2 < ρ.re := (Finset.mem_filter.mp hρ).2
      have hd : d = ρ.re - 1 / 2 := hdeq.symm
      rw [hd]; linarith
    refine ⟨min (1 / 2) (d / 2), by positivity, min_le_left _ _, ?_⟩
    intro ρ hρ hgt
    have hρ' : ρ ∈ Z' := Finset.mem_filter.mpr ⟨hρ, hgt⟩
    have hmem : ρ.re - 1 / 2 ∈ Z'.image (fun ρ : ℂ => ρ.re - 1 / 2) :=
      Finset.mem_image.mpr ⟨ρ, hρ', rfl⟩
    have hle : d ≤ ρ.re - 1 / 2 := Finset.min'_le _ _ hmem
    have h2 : min (1 / 2) (d / 2) ≤ d / 2 := min_le_right _ _
    linarith
  · refine ⟨1 / 2, by norm_num, le_refl _, ?_⟩
    intro ρ hρ hgt
    exact absurd ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hgt⟩⟩ hZ

/-- Eventually (as `a ↓ 1/2`), the zeros in the rectangle `[a, c] × [-T, T]` are exactly
the zeros in the strip with `Re > 1/2`. -/
lemma rectZeros_eventually_eq {T c : ℝ} (hc : 1 < c) (hT : 0 < T)
    (hgood : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T) :
    ∀ᶠ a : ℝ in 𝓝[>] (1 / 2),
      WeilContourShift.rectZeros a c T = (stripSet T).filter (fun ρ => 1 / 2 < ρ.re) := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ :=
    exists_small_above_half ((zeroSet (T + 2)).filter (fun ρ => 1 / 2 < ρ.re))
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (1 / 2 : ℝ) < 1 / 2 + δ)] with a ha
  have ha1 : (1 / 2 : ℝ) < a := ha.1
  have ha2 : a < 1 / 2 + δ := ha.2
  apply Finset.ext
  intro ρ
  constructor
  · intro hρ
    rw [WeilContourShift.rectZeros, Finset.mem_filter] at hρ
    obtain ⟨hρZ, hre1, hre2, him1, him2⟩ := hρ
    have hnt : NontrivialZero ρ := (mem_zeroSet.mp hρZ).2
    rw [Finset.mem_filter, mem_stripSet]
    refine ⟨⟨?_, hnt⟩, by linarith⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hρ
    rw [Finset.mem_filter, mem_stripSet] at hρ
    obtain ⟨⟨him, hnt⟩, hre⟩ := hρ
    have hζ : riemannZeta ρ = 0 := hnt.zeta_eq_zero
    have him_lt : |ρ.im| < T := by
      have h1 : |ρ.im| ≤ T := him
      have h2 : |ρ.im| ≠ T := hgood ρ hnt
      exact lt_of_le_of_ne h1 h2
    have hre_lt : ρ.re < c := by
      have := ZetaZeroStructure.NontrivialZero.re_lt_one hnt
      linarith
    have hre_gt : a < ρ.re := by
      have hnorm : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
        calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ρ.re| + |ρ.im| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
      have hre_abs : |ρ.re| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [ZetaZeroStructure.NontrivialZero.re_pos hnt, ZetaZeroStructure.NontrivialZero.re_lt_one hnt]
      have hball : ρ ∈ zeroSet (T + 2) := by
        rw [mem_zeroSet]
        refine ⟨?_, hnt⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      have hZ : ρ ∈ (zeroSet (T + 2)).filter (fun ρ => 1 / 2 < ρ.re) :=
        Finset.mem_filter.mpr ⟨hball, hre⟩
      have := hδ ρ hZ hre
      linarith
    rw [WeilContourShift.rectZeros, Finset.mem_filter]
    refine ⟨?_, hre_gt, hre_lt, by linarith [(abs_lt.mp him_lt).1], by linarith [(abs_lt.mp him_lt).2]⟩
    rw [mem_zeroSet]
    refine ⟨?_, hnt⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
      calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |ρ.re| + |ρ.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
    have hre_abs : |ρ.re| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ZetaZeroStructure.NontrivialZero.re_pos hnt, ZetaZeroStructure.NontrivialZero.re_lt_one hnt]
    have ha_abs : |a| = a := abs_of_pos (by linarith)
    have hc_abs : |c| = c := abs_of_pos (by linarith)
    have hT_abs : |T| = T := abs_of_pos hT
    rw [ha_abs, hc_abs, hT_abs]
    linarith

lemma continuousAt_Flit {g : ℝ → ℝ} (hg : EvenRealTest g) {z : ℂ} (hz1 : z ≠ 1)
    (hζ : riemannZeta z ≠ 0) : ContinuousAt (Flit g) z := by
  have hzan : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hz1)
  have hlog : ContinuousAt (fun s => -logDeriv riemannZeta s) z := by
    have h1 : AnalyticAt ℂ (logDeriv riemannZeta) z := by
      have hder : AnalyticAt ℂ (deriv riemannZeta) z := hzan.deriv
      have hdiv : AnalyticAt ℂ (fun w => deriv riemannZeta w / riemannZeta w) z :=
        hder.div hzan hζ
      have hEq : logDeriv riemannZeta = fun w => deriv riemannZeta w / riemannZeta w := by
        funext w; rw [logDeriv_apply]
      rw [hEq]; exact hdiv
    exact h1.continuousAt.neg
  have hΦ : ContinuousAt (fun s => Phi g s) z :=
    (Phi_differentiable hg).continuous.continuousAt
  exact hlog.mul hΦ

/-- The boundary condition of the rectangular residue theorem holds eventually as `a ↓ 1/2`. -/
lemma hbound_eventually {T c : ℝ} (hc : 1 < c) (hT : 0 < T)
    (hgood : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T) :
    ∀ᶠ a : ℝ in 𝓝[>] (1 / 2), ∀ ρ ∈ RectTest.closedRect a c T,
      (ρ.re = a ∨ ρ.re = c ∨ ρ.im = -T ∨ ρ.im = T) → riemannZeta ρ ≠ 0 := by
  classical
  let Bad : Finset ℝ := (zeroSet (T + 2)).image (fun ρ => ρ.re)
  have hBad_fin : ((Bad.erase (1 / 2 : ℝ) : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 (1 / 2 : ℝ) := by
    have hclosed : IsClosed ((Bad.erase (1 / 2 : ℝ) : Finset ℝ) : Set ℝ) :=
      (Bad.erase (1 / 2 : ℝ)).finite_toSet.isClosed
    have hnot : (1 / 2 : ℝ) ∉ ((Bad.erase (1 / 2 : ℝ) : Finset ℝ) : Set ℝ) := by
      simp
    exact hclosed.isOpen_compl.mem_nhds hnot
  filter_upwards [nhdsWithin_le_nhds hBad_fin, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with a ha hagt ha_lt
  intro ρ hρ hbd hζ
  rw [RectTest.closedRect] at hρ
  obtain ⟨hre1, hre2, him1, him2⟩ := hρ
  have ha1 : (1 / 2 : ℝ) < a := hagt
  have ha2 : a < 1 := ha_lt.2
  rcases hbd with hre | hre | him | him
  · -- ρ.re = a
    apply ha
    simp only [Finset.mem_coe, Finset.mem_erase]
    refine ⟨by linarith, ?_⟩
    show a ∈ (zeroSet (T + 2)).image (fun ρ => ρ.re)
    refine Finset.mem_image.mpr ⟨ρ, mem_zeroSet.mpr ⟨?_, ?_⟩, hre⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hre_abs : |ρ.re| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have him_abs : |ρ.im| ≤ T := by
        rw [abs_le]; constructor <;> linarith
      have hnorm : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
        calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ρ.re| + |ρ.im| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
      linarith
    · exact ZetaZeroStructure.nontrivialZero_iff.mpr ⟨hζ, by linarith, by linarith⟩
  · -- ρ.re = c
    have h1 : (1 : ℝ) ≤ ρ.re := by rw [hre]; linarith
    exact riemannZeta_ne_zero_of_one_le_re h1 hζ
  · -- ρ.im = −T
    have him_ne : ρ.im ≠ 0 := by rw [him]; linarith
    have hnt : NontrivialZero ρ := nontrivialZero_of_zeta_eq_zero_of_im_ne_zero hζ him_ne
    exact hgood ρ hnt (by rw [him]; simp [abs_of_pos hT])
  · -- ρ.im = T
    have him_ne : ρ.im ≠ 0 := by rw [him]; linarith
    have hnt : NontrivialZero ρ := nontrivialZero_of_zeta_eq_zero_of_im_ne_zero hζ him_ne
    exact hgood ρ hnt (by rw [him]; simp [abs_of_pos hT])

/-- **Rectangle identity at the critical line** (fixed `T` with no zero at height `±T`):
the rectangle `[1/2, c] × [-T, T]` gives the contour shift with the half-residue weight at
the critical-line zeros. -/
lemma contour_identity_half {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    {T : ℝ} (hT : 0 < T)
    (hgood : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T) :
    lineIntegralTrunc g c T
      - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
      - (critLineRePartial g T : ℂ)
      = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ((∫ x in (1 / 2)..c, Flit g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
           (∫ x in (1 / 2)..c, Flit g ((x : ℂ) + (T : ℂ) * Complex.I))) := by
  classical
  set R : Finset ℂ := (stripSet T).filter (fun ρ => 1 / 2 < ρ.re) with hRdef
  set C : Finset ℂ := critZeros T with hCdef
  have hcont_plus : ContinuousOn (fun x : ℝ => Flit g ((x : ℂ) + (T : ℂ) * Complex.I))
      (Set.Icc (1 / 2) c) := by
    intro x _
    have hz1 : ((x : ℂ) + (T : ℂ) * Complex.I) ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hζ : riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have him : ((x : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
      have hnt := nontrivialZero_of_zeta_eq_zero_of_im_ne_zero h0 (by rw [him]; linarith)
      exact hgood _ hnt (by rw [him]; simp [abs_of_pos hT])
    have hca : ContinuousAt (fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I) x := by fun_prop
    exact (ContinuousAt.comp (g := Flit g)
      (f := fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I)
      (continuousAt_Flit hg hz1 hζ) hca).continuousWithinAt
  have hcont_minus : ContinuousOn (fun x : ℝ => Flit g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      (Set.Icc (1 / 2) c) := by
    intro x _
    have hz1 : ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hζ : riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have him : ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im = -T := by simp
      have hnt := nontrivialZero_of_zeta_eq_zero_of_im_ne_zero h0 (by rw [him]; linarith)
      exact hgood _ hnt (by rw [him]; simp [abs_of_pos hT])
    have hca : ContinuousAt (fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) x := by fun_prop
    exact (ContinuousAt.comp (g := Flit g)
      (f := fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
      (continuousAt_Flit hg hz1 hζ) hca).continuousWithinAt
  let Bf : ℝ → ℂ := fun a => ∫ x in a..c, Flit g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
  let Uf : ℝ → ℂ := fun a => ∫ x in a..c, Flit g ((x : ℂ) + (T : ℂ) * Complex.I)
  have hBlim : Tendsto Bf (𝓝[>] (1 / 2)) (𝓝 (Bf (1 / 2))) :=
    tendsto_intervalIntegral_right_const (by linarith) hcont_minus
  have hUlim : Tendsto Uf (𝓝[>] (1 / 2)) (𝓝 (Uf (1 / 2))) :=
    tendsto_intervalIntegral_right_const (by linarith) hcont_plus
  let E : ℝ → ℂ := fun a => lineIntegralTrunc g c T - lineIntegralTrunc g a T - Phi g 1
      + ∑ ρ ∈ R, zeroMult ρ * Phi g ρ
      + (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (Bf a - Uf a)
  have hEzero : ∀ᶠ a : ℝ in 𝓝[>] (1 / 2), E a = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1),
      rectZeros_eventually_eq (T := T) (c := c) hc hT hgood,
      hbound_eventually (T := T) (c := c) hc hT hgood] with a ha hrect hbdd
    have ha1 : (1 / 2 : ℝ) < a := ha.1
    have ha2 : a < 1 := ha.2
    have hrect_id := WeilContourShift.contour_identity_rect (g := g) hg
      (by linarith : (1 / 2 : ℝ) < a) ha2 hc hT hbdd
    have hsum_eq : ∑ ρ ∈ WeilContourShift.rectZeros a c T,
        ((WeilContourShift.zeroMult ρ : ℕ) : ℂ) * Phi g ρ = ∑ ρ ∈ R, zeroMult ρ * Phi g ρ := by
      rw [hrect]
      refine Finset.sum_congr rfl ?_
      intro ρ hρ
      simp [zeroMult, WeilContourShift.zeroMult]
    have hB_eq : (∫ x in a..c, (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) *
        Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) = Bf a := rfl
    have hU_eq : (∫ x in a..c, (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
        Phi g ((x : ℂ) + (T : ℂ) * Complex.I)) = Uf a := rfl
    rw [hsum_eq, hB_eq, hU_eq] at hrect_id
    simp only [E]
    linear_combination hrect_id
  have hElim : Tendsto E (𝓝[>] (1 / 2)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hEzero.mono (fun a ha => ha.symm))
  have hlimL := tendsto_lineIntegralTrunc_half hg hT hgood
  have hlimE : Tendsto E (𝓝[>] (1 / 2))
      (𝓝 (lineIntegralTrunc g c T - (critLineRePartial g T -
        (1 / 2) * ∑ ρ ∈ C, zeroMult ρ * Phi g ρ) - Phi g 1
        + ∑ ρ ∈ R, zeroMult ρ * Phi g ρ
        + (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (Bf (1 / 2) - Uf (1 / 2)))) := by
    have h1 : Tendsto (fun a : ℝ => lineIntegralTrunc g c T - lineIntegralTrunc g a T - Phi g 1
        + ∑ ρ ∈ R, zeroMult ρ * Phi g ρ)
        (𝓝[>] (1 / 2))
        (𝓝 (lineIntegralTrunc g c T - (critLineRePartial g T -
          (1 / 2) * ∑ ρ ∈ C, zeroMult ρ * Phi g ρ) - Phi g 1
            + ∑ ρ ∈ R, zeroMult ρ * Phi g ρ)) :=
      ((tendsto_const_nhds.sub hlimL).sub tendsto_const_nhds).add tendsto_const_nhds
    have h2 := (hBlim.sub hUlim).const_mul (1 / (2 * (Real.pi : ℂ) * Complex.I))
    exact h1.add h2
  have hzero := tendsto_nhds_unique hlimE hElim
  have hsplit := sum_strip_split g hg T
  rw [hsplit]
  rw [show lineIntegralTrunc g c T - (Phi g 1 - ((∑ ρ ∈ R, zeroMult ρ * Phi g ρ) +
      (1 / 2) * ∑ ρ ∈ C, zeroMult ρ * Phi g ρ)) - (critLineRePartial g T : ℂ)
      = (lineIntegralTrunc g c T - (critLineRePartial g T -
          (1 / 2) * ∑ ρ ∈ C, zeroMult ρ * Phi g ρ) - Phi g 1
          + ∑ ρ ∈ R, zeroMult ρ * Phi g ρ
          + (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (Bf (1 / 2) - Uf (1 / 2)))
        - (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (Bf (1 / 2) - Uf (1 / 2)) from by ring]
  rw [hzero]
  ring

end WeilCSM
