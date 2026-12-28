import MultBasic

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- Away from `1`, the analytic order of vanishing of `ζ` is finite. -/
lemma analyticOrderAt_riemannZeta_ne_top {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hzmem : z ∈ ({1}ᶜ : Set ℂ) := by simpa using hz
  refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hpre h2 hzmem ?_
  have h2an : AnalyticAt ℂ riemannZeta (2 : ℂ) := analyticOn_riemannZeta 2 h2
  rw [h2an.analyticOrderAt_eq_zero.mpr (riemannZeta_ne_zero_of_one_le_re (by simp))]
  exact ENat.zero_ne_top

/-- Local factorization of `ζ` at a nontrivial zero. -/
lemma riemannZeta_local_factor {ρ : ℂ} (hρ : NontrivialZero ρ) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u ρ ∧ u ρ ≠ 0 ∧
      ∀ᶠ z in 𝓝 ρ, riemannZeta z = (z - ρ) ^ (analyticOrderNatAt riemannZeta ρ) * u z := by
  have hne1 : ρ ≠ 1 := hρ.2.1
  have haz : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hne1)
  have hne_top := analyticOrderAt_riemannZeta_ne_top hne1
  have hcast : analyticOrderAt riemannZeta ρ =
      ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℕ∞) := by
    rw [Nat.cast_analyticOrderNatAt hne_top]
  obtain ⟨u, hu_an, hu_ne, hu_eq⟩ := (haz.analyticOrderAt_eq_natCast).mp hcast
  refine ⟨u, hu_an, hu_ne, ?_⟩
  filter_upwards [hu_eq] with z hz
  simpa [smul_eq_mul] using hz

private lemma analyticAt_gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.Gamma z := by
  let r : ℝ := z.re / 2
  have hr : 0 < r := by positivity
  have hdiffOn : DifferentiableOn ℂ Complex.Gamma (Metric.ball z r) := by
    intro w hw
    apply (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro m hwm
    have hwball : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre_abs : |w.re - z.re| ≤ ‖w - z‖ := by
      have := Complex.abs_re_le_norm (w - z)
      simpa [Complex.sub_re] using this
    have hwre : 0 < w.re := by
      have := abs_le.mp hre_abs
      dsimp [r] at hwball
      linarith
    have hm : (m : ℂ).re = (m : ℝ) := by simp
    have hre : w.re = -(m : ℝ) := by
      rw [hwm, Complex.neg_re, hm]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (hdiffOn.analyticOnNhd Metric.isOpen_ball) z (Metric.mem_ball_self hr)

/-- The functional-equation prefactor `F(z) = 2 (2π)^{-z} Γ(z) cos(πz/2)`. -/
private noncomputable def feFactor (z : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * Complex.cos (Real.pi * z / 2)

private lemma feFactor_analyticAt {ρ : ℂ} (hρ : NontrivialZero ρ) :
    AnalyticAt ℂ feFactor ρ := by
  unfold feFactor
  have hbase : AnalyticAt ℂ (fun _ : ℂ => (2 * (Real.pi : ℂ))) ρ := analyticAt_const
  have hexp : AnalyticAt ℂ (fun z : ℂ => -z) ρ := analyticAt_id.neg
  have hslit : (2 * (Real.pi : ℂ)) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simp [Real.pi_pos]
  have hcpow : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) ρ :=
    hbase.cpow hexp hslit
  have hgamma : AnalyticAt ℂ Complex.Gamma ρ :=
    analyticAt_gamma_of_re_pos (WeilContour.NontrivialZero.re_pos hρ)
  have hcos : AnalyticAt ℂ (fun z : ℂ => Complex.cos (Real.pi * z / 2)) ρ := by
    have hlin : AnalyticAt ℂ (fun z : ℂ => Real.pi * z / 2) ρ := by fun_prop
    exact Complex.analyticAt_cos.comp hlin
  exact ((analyticAt_const.mul hcpow).mul hgamma).mul hcos

private lemma feFactor_ne_zero {ρ : ℂ} (hρ : NontrivialZero ρ) : feFactor ρ ≠ 0 := by
  unfold feFactor
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-ρ) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]
    left; exact hpi
  have hgamma : Complex.Gamma ρ ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (WeilContour.NontrivialZero.re_pos hρ)
  have hcos : Complex.cos (Real.pi * ρ / 2) ≠ 0 := by
    intro hz
    rw [Complex.cos_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    have hρeq : ρ = (2 * (k : ℂ) + 1) := by
      have hpi2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp [hpi2] at hk
      ring_nf at hk ⊢
      linear_combination hk
    have hre : ρ.re = 2 * (k : ℝ) + 1 := by
      rw [hρeq]
      simp
    have hpos := WeilContour.NontrivialZero.re_pos hρ
    have hlt := WeilContour.NontrivialZero.re_lt_one hρ
    -- an odd integer cannot lie strictly between 0 and 1
    have hk_lt : (k : ℝ) < 0 := by linarith
    have hk_ge : (0 : ℝ) ≤ (k : ℝ) := by
      by_contra hneg
      push Not at hneg
      have hk_neg : k < 0 := by exact_mod_cast hneg
      have : k ≤ -1 := by omega
      have : (k : ℝ) ≤ -1 := by exact_mod_cast this
      linarith
    linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) hgamma) hcos

/-- Multiplicity of a nontrivial zero is invariant under the functional-equation symmetry
`ρ ↦ 1 - ρ`. -/
theorem analyticOrderNatAt_riemannZeta_one_sub {ρ : ℂ} (hρ : NontrivialZero ρ) :
    analyticOrderNatAt riemannZeta (1 - ρ) = analyticOrderNatAt riemannZeta ρ := by
  set m : ℕ := analyticOrderNatAt riemannZeta ρ with hm
  obtain ⟨u, hu_an, hu_ne, hu_eq⟩ := riemannZeta_local_factor hρ
  let ρ' : ℂ := 1 - ρ
  have hρ'_ne1 : ρ' ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [ρ'] at this
    linarith [WeilContour.NontrivialZero.re_pos hρ]
  have hρ'_an : AnalyticAt ℂ riemannZeta ρ' :=
    analyticOn_riemannZeta ρ' (by simpa using hρ'_ne1)
  -- local factorization `v` at `1 - ρ`
  let v : ℂ → ℂ := fun w => (-1 : ℂ) ^ m * feFactor (1 - w) * u (1 - w)
  have hv_an : AnalyticAt ℂ v ρ' := by
    have hsub : AnalyticAt ℂ (fun w : ℂ => 1 - w) ρ' := analyticAt_const.sub analyticAt_id
    have hF : AnalyticAt ℂ (fun w : ℂ => feFactor (1 - w)) ρ' := by
      have h1 : AnalyticAt ℂ feFactor (1 - ρ') := by
        have : 1 - ρ' = ρ := by simp [ρ']
        rw [this]; exact feFactor_analyticAt hρ
      exact h1.comp hsub
    have hu : AnalyticAt ℂ (fun w : ℂ => u (1 - w)) ρ' := by
      have h1 : AnalyticAt ℂ u (1 - ρ') := by
        have : 1 - ρ' = ρ := by simp [ρ']
        rw [this]; exact hu_an
      exact h1.comp hsub
    exact ((analyticAt_const.mul hF).mul hu)
  have hv_ne : v ρ' ≠ 0 := by
    have h1 : 1 - ρ' = ρ := by simp [ρ']
    have hpow : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hF : feFactor (1 - ρ') ≠ 0 := by rw [h1]; exact feFactor_ne_zero hρ
    have hu : u (1 - ρ') ≠ 0 := by rw [h1]; exact hu_ne
    simpa [v] using mul_ne_zero (mul_ne_zero hpow hF) hu
  -- transfer the local functional equation and factorization to a neighbourhood of `ρ'`
  have hcont_map : Tendsto (fun w : ℂ => 1 - w) (𝓝 ρ') (𝓝 ρ) := by
    have hc : Continuous (fun w : ℂ => 1 - w) := by fun_prop
    have h1 : 1 - ρ' = ρ := by simp [ρ']
    simpa [h1] using (hc.tendsto ρ')
  have hev_re : ∀ᶠ z in 𝓝 ρ, 0 < z.re ∧ z.re < 1 := by
    have h1 : ∀ᶠ z in 𝓝 ρ, 0 < z.re :=
      (Complex.continuous_re.tendsto ρ).eventually (Ioi_mem_nhds (WeilContour.NontrivialZero.re_pos hρ))
    have h2 : ∀ᶠ z in 𝓝 ρ, z.re < 1 :=
      (Complex.continuous_re.tendsto ρ).eventually (Iio_mem_nhds (WeilContour.NontrivialZero.re_lt_one hρ))
    exact h1.and h2
  have hev_factor : ∀ᶠ z in 𝓝 ρ, 0 < z.re ∧ z.re < 1 ∧
      riemannZeta z = (z - ρ) ^ m * u z := by
    filter_upwards [hev_re, hu_eq] with z hz hfac
    exact ⟨hz.1, hz.2, by simpa [hm] using hfac⟩
  have hv_eq : ∀ᶠ w in 𝓝 ρ', riemannZeta w = (w - ρ') ^ m * v w := by
    filter_upwards [hcont_map.eventually hev_factor] with w hw
    obtain ⟨hzpos, hzlt, hfac⟩ := hw
    set z : ℂ := 1 - w
    have hz : z = 1 - w := rfl
    have hz_ne_neg : ∀ n : ℕ, z ≠ -(n : ℂ) := by
      intro n hzn
      have hre' : z.re = -(n : ℝ) := by
        have h := congrArg Complex.re hzn
        simpa using h
      linarith [hzpos, hre', Nat.cast_nonneg (α := ℝ) n]
    have hz_ne_one : z ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hzlt, hre]
    have hfe := riemannZeta_one_sub (s := z) hz_ne_neg hz_ne_one
    -- `ζ w = F(z) * ζ z` and `z - ρ = -(w - (1-ρ))`
    have hzw : 1 - z = w := by simp [z]
    rw [hzw] at hfe
    calc riemannZeta w = feFactor z * riemannZeta z := by
          simpa [feFactor] using hfe
      _ = feFactor z * ((z - ρ) ^ m * u z) := by rw [hfac]
      _ = (w - ρ') ^ m * v w := by
          have hzr : z - ρ = -(w - ρ') := by
            simp [z, ρ']; ring
          rw [hzr, neg_pow]
          simp [v, z]
          ring
  -- conclude the order at `ρ'` equals `m`
  have hne_top' : analyticOrderAt riemannZeta ρ' ≠ ⊤ :=
    analyticOrderAt_riemannZeta_ne_top hρ'_ne1
  have hord : analyticOrderNatAt riemannZeta ρ' = m :=
    (hρ'_an.analyticOrderNatAt_eq_iff hne_top').mpr ⟨v, hv_an, hv_ne, hv_eq⟩
  simpa [ρ', hm] using hord

/-- Multiplicity-weighted `sum_strip_weighted`: the residue weight `1, 1/2, 0` gives half
of the multiplicity-weighted strip sum. -/
lemma sum_strip_weighted_mult (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ =
      (1 / 2) * ∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ := by
  set S := stripSet T
  set A := S.filter (fun ρ : ℂ => 1 / 2 < ρ.re)
  set B := S.filter (fun ρ : ℂ => ρ.re < 1 / 2)
  set C := S.filter (fun ρ : ℂ => ρ.re = 1 / 2)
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
    have h : 1 / 2 < ρ.re := hρ.2
    rw [zeroWeight, if_pos h]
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
  have hAB : ∑ ρ ∈ A, zeroMult ρ * Phi g ρ = ∑ ρ ∈ B, zeroMult ρ * Phi g ρ := by
    refine Finset.sum_bij (fun ρ _ => 1 - ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      rw [Finset.mem_filter]
      refine ⟨stripSet_one_sub hρ.1, ?_⟩
      rw [Complex.sub_re, Complex.one_re]
      linarith [hρ.2]
    · intro ρ₁ _ ρ₂ _ heq
      have := congrArg (fun z : ℂ => 1 - z) heq
      simpa using this
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨1 - b, ?_, by ring⟩
      rw [Finset.mem_filter]
      refine ⟨stripSet_one_sub hb.1, ?_⟩
      rw [Complex.sub_re, Complex.one_re]
      linarith [hb.2]
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have hnt : NontrivialZero ρ := (mem_stripSet.mp hρ.1).2
      have hmul : zeroMult (1 - ρ) = zeroMult ρ := by
        unfold zeroMult
        rw [analyticOrderNatAt_riemannZeta_one_sub hnt]
      rw [hmul, Phi_one_sub g hg.even]
  have hS : ∑ ρ ∈ S, zeroMult ρ * Phi g ρ =
      ∑ ρ ∈ A, zeroMult ρ * Phi g ρ + ∑ ρ ∈ C, zeroMult ρ * Phi g ρ +
        ∑ ρ ∈ B, zeroMult ρ * Phi g ρ := by
    have h1 : ∑ ρ ∈ S, zeroMult ρ * Phi g ρ =
        ∑ ρ ∈ A, zeroMult ρ * Phi g ρ +
          ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re),
            zeroMult ρ * Phi g ρ :=
      (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => 1 / 2 < ρ.re)
        (fun ρ => zeroMult ρ * Phi g ρ)).symm
    have h2 : ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re),
          zeroMult ρ * Phi g ρ =
        ∑ ρ ∈ C, zeroMult ρ * Phi g ρ + ∑ ρ ∈ B, zeroMult ρ * Phi g ρ := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re)) (fun ρ : ℂ => ρ.re = 1 / 2)
        (fun ρ => zeroMult ρ * Phi g ρ)]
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
    rw [h1, h2]
    ring
  calc ∑ ρ ∈ S, zeroMult ρ * zeroWeight ρ * Phi g ρ
      = ∑ ρ ∈ A, zeroMult ρ * zeroWeight ρ * Phi g ρ +
          ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re),
            zeroMult ρ * zeroWeight ρ * Phi g ρ := hsplit1
    _ = ∑ ρ ∈ A, zeroMult ρ * zeroWeight ρ * Phi g ρ +
          (∑ ρ ∈ C, zeroMult ρ * zeroWeight ρ * Phi g ρ +
            ∑ ρ ∈ B, zeroMult ρ * zeroWeight ρ * Phi g ρ) := by rw [hsplit2]
    _ = ∑ ρ ∈ A, zeroMult ρ * Phi g ρ +
          ((1 / 2) * ∑ ρ ∈ C, zeroMult ρ * Phi g ρ + 0) := by rw [hA, hC, hB]
    _ = (1 / 2) * ∑ ρ ∈ S, zeroMult ρ * Phi g ρ := by rw [hS, hAB]; ring

end WeilCritLineRe
