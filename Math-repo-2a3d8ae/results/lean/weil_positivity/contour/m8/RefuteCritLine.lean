import CritLineFix

open Real MeasureTheory Filter Complex Set
open scoped Topology
open WeilEF

namespace WeilCritLine

/-- If `ζ` vanishes at `ρ = 1/2 + iγ` and `Φ g(1/2+iγ) ≠ 0`, then the critical-line integrand of
`WeilContour.CritLineIntegrable` is not integrable: it has a non-integrable `1/|t-γ|` singularity. -/
theorem not_integrable_critLine_of_zero {g : ℝ → ℝ} (hg : EvenRealTest g) {γ : ℝ}
    (hζ : riemannZeta (1 / 2 + Complex.I * (γ : ℂ)) = 0)
    (hφ : Phi g (1 / 2 + Complex.I * (γ : ℂ)) ≠ 0) :
    ¬ Integrable (fun t : ℝ => (-logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ)))
      * Phi g (1 / 2 + Complex.I * (t : ℂ))) := by
  set ρ : ℂ := 1 / 2 + Complex.I * (γ : ℂ) with hρdef
  have hρre : ρ.re = 1/2 := by simp [hρdef]
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at hρre; norm_num at hρre
  have hana : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hρ1)
  have hmero : MeromorphicAt riemannZeta ρ := hana.meromorphicAt
  have hne_top : meromorphicOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have hpt : ∀ᶠ z in 𝓝[≠] ρ, riemannZeta z = 0 := meromorphicOrderAt_eq_top_iff.mp htop
    have hfull : riemannZeta =ᶠ[𝓝 ρ] 0 := by
      rw [eventually_nhdsWithin_iff] at hpt
      filter_upwards [hpt] with z hz
      by_cases hzρ : z = ρ
      · simp [hzρ, hζ]
      · exact hz (by simpa using hzρ)
    have heq : Set.EqOn riemannZeta 0 {1}ᶜ :=
      analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
        (by simp [hρ1]) hfull
    have h0 : riemannZeta 0 = 0 := heq (x := 0) (by simp)
    rw [riemannZeta_zero] at h0
    norm_num at h0
  have hne_zero : meromorphicOrderAt riemannZeta ρ ≠ 0 := by
    intro h0
    obtain ⟨c, hcne, hlim⟩ := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hmero).mpr h0
    have hlim2 : Tendsto riemannZeta (𝓝[≠] ρ) (𝓝 (riemannZeta ρ)) :=
      hana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0c : (0:ℂ) = c := tendsto_nhds_unique (by simpa [hζ] using hlim2) hlim
    exact hcne h0c.symm
  have hord : meromorphicOrderAt (logDeriv riemannZeta) ρ = -1 :=
    meromorphicOrderAt_logDeriv_eq_neg_one hmero hne_zero hne_top
  have hlogmero : MeromorphicAt (logDeriv riemannZeta) ρ := hmero.logDeriv
  obtain ⟨G, hGan, hGne, hGeq⟩ := (meromorphicOrderAt_eq_int_iff hlogmero).mp hord
  have hGcont : ContinuousAt G ρ := hGan.continuousAt
  have hGnormpos : 0 < ‖G ρ‖ := norm_pos_iff.mpr hGne
  have hevG : ∀ᶠ z in 𝓝[≠] ρ, ‖G ρ‖ / 2 ≤ ‖G z‖ := by
    obtain ⟨δG, hδGpos, hδG⟩ := Metric.continuousAt_iff.mp hGcont (‖G ρ‖ / 2) (by positivity)
    have hc : ∀ᶠ z in 𝓝 ρ, dist (G z) (G ρ) < ‖G ρ‖ / 2 := by
      filter_upwards [Metric.ball_mem_nhds (x := ρ) hδGpos] with z hz
      exact hδG hz
    filter_upwards [hc.filter_mono nhdsWithin_le_nhds] with z hz
    have h1 : ‖G ρ‖ - ‖G z‖ ≤ ‖G ρ - G z‖ := norm_sub_norm_le _ _
    rw [dist_eq_norm] at hz
    have h2 : ‖G z - G ρ‖ = ‖G ρ - G z‖ := norm_sub_rev _ _
    linarith
  have hloglb : ∀ᶠ z in 𝓝[≠] ρ,
      ‖G ρ‖ / 2 / ‖z - ρ‖ ≤ ‖logDeriv riemannZeta z‖ := by
    filter_upwards [hGeq, hevG, self_mem_nhdsWithin] with z hz hGz hzne
    rw [hz, zpow_neg_one, smul_eq_mul, norm_mul, norm_inv]
    calc ‖G ρ‖ / 2 / ‖z - ρ‖ = (‖G ρ‖ / 2) * ‖z - ρ‖⁻¹ := by ring
      _ ≤ ‖G z‖ * ‖z - ρ‖⁻¹ := mul_le_mul_of_nonneg_right hGz (by positivity)
      _ = ‖z - ρ‖⁻¹ * ‖G z‖ := by ring
  have hloglb_t : ∀ᶠ t in 𝓝[≠] γ,
      ‖G ρ‖ / 2 / |t - γ| ≤
        ‖logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ := by
    have hcont : ContinuousAt (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) γ := by fun_prop
    have hmap : Tendsto (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) (𝓝[≠] γ) (𝓝[≠] ρ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr (fun t => by simp)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        apply ht
        have := congrArg Complex.im h
        simp [hρdef] at this
        exact this
    have hnorm : ∀ t : ℝ, ‖(1 / 2 + Complex.I * (t : ℂ)) - ρ‖ = |t - γ| := by
      intro t
      rw [hρdef]
      have h1 : (1 / 2 + Complex.I * (t : ℂ)) - (1 / 2 + Complex.I * (γ : ℂ)) =
          Complex.I * ((t - γ : ℝ) : ℂ) := by push_cast; ring
      rw [h1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (hmap.eventually hloglb).mono (fun t ht => ?_)
    rwa [hnorm t] at ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloglb_t
  obtain ⟨ε₁, hε₁pos, hε₁⟩ := hloglb_t
  have hΦlb : ∀ᶠ t : ℝ in 𝓝 γ,
      ‖Phi g ρ‖ / 2 ≤ ‖Phi g (1 / 2 + Complex.I * (t : ℂ))‖ := by
    have hcont : ContinuousAt (fun t : ℝ => Phi g (1 / 2 + Complex.I * (t : ℂ))) γ := by
      have h1 : Continuous (fun t : ℝ => Phi g (1/2 + Complex.I * (t:ℂ))) :=
        (Phi_differentiable hg).continuous.comp (by fun_prop)
      exact h1.continuousAt
    obtain ⟨δΦ, hδΦpos, hδΦ⟩ := Metric.continuousAt_iff.mp hcont (‖Phi g ρ‖/2) (by positivity)
    have hc : ∀ᶠ t : ℝ in 𝓝 γ, dist (Phi g (1 / 2 + Complex.I * (t:ℂ))) (Phi g ρ) < ‖Phi g ρ‖/2 := by
      filter_upwards [Metric.ball_mem_nhds (x := γ) hδΦpos] with t ht
      exact hδΦ ht
    filter_upwards [hc] with t ht
    have h1 : ‖Phi g ρ‖ - ‖Phi g (1/2 + Complex.I * (t:ℂ))‖ ≤
        ‖Phi g ρ - Phi g (1/2 + Complex.I * (t:ℂ))‖ := norm_sub_norm_le _ _
    rw [dist_eq_norm, norm_sub_rev] at ht
    linarith
  rw [Metric.eventually_nhds_iff] at hΦlb
  obtain ⟨ε₂, hε₂pos, hε₂⟩ := hΦlb
  intro hInt
  set δ := min ε₁ ε₂ with hδdef
  have hδpos : 0 < δ := lt_min hε₁pos hε₂pos
  set c : ℝ := (‖G ρ‖ / 2) * (‖Phi g ρ‖ / 2) with hcdef
  have hcpos : 0 < c := by positivity
  have hlb : ∀ t ∈ Ioo γ (γ + δ),
      c / (t - γ) ≤ ‖(-logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ)))
        * Phi g (1 / 2 + Complex.I * (t : ℂ))‖ := by
    intro t ht
    have ht1 : γ < t := ht.1
    have ht2 : t < γ + δ := ht.2
    have habs : |t - γ| = t - γ := abs_of_pos (by linarith)
    have hd1 : |t - γ| < ε₁ := by rw [habs]; linarith [min_le_left ε₁ ε₂, ht2]
    have hd2 : |t - γ| < ε₂ := by rw [habs]; linarith [min_le_right ε₁ ε₂, ht2]
    have h1 : ‖G ρ‖ / 2 / |t - γ| ≤
        ‖logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ :=
      hε₁ (y := t) (by rw [Real.dist_eq]; exact hd1) (by simp; linarith)
    have h2 : ‖Phi g ρ‖ / 2 ≤ ‖Phi g (1 / 2 + Complex.I * (t : ℂ))‖ :=
      hε₂ (y := t) (by rw [Real.dist_eq]; exact hd2)
    rw [norm_mul, norm_neg]
    rw [habs] at h1
    have hGnn : 0 ≤ ‖G ρ‖ / 2 := by positivity
    have hΦnn : 0 ≤ ‖Phi g ρ‖ / 2 := by positivity
    calc c / (t - γ) = (‖G ρ‖ / 2 / (t - γ)) * (‖Phi g ρ‖ / 2) := by
          simp only [hcdef]; ring
      _ ≤ ‖logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ *
            ‖Phi g (1 / 2 + Complex.I * (t : ℂ))‖ :=
          mul_le_mul h1 h2 hΦnn (norm_nonneg _)
  have hIntInv : IntegrableOn (fun t : ℝ => (t - γ)⁻¹) (Ioo γ (γ + δ)) := by
    have hF : IntegrableOn (fun t : ℝ => (-logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ)))
        * Phi g (1 / 2 + Complex.I * (t : ℂ))) (Ioo γ (γ + δ)) := hInt.integrableOn
    refine (hF.norm.const_mul (c⁻¹)).mono' ?_ ?_
    · refine (ContinuousOn.inv₀ (f := fun t : ℝ => t - γ) (by fun_prop) ?_).aestronglyMeasurable
        measurableSet_Ioo
      intro t ht
      linarith [ht.1]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hle := hlb t ht
      have hpos : 0 < t - γ := by linarith [ht.1]
      have hnn : 0 ≤ ‖(-logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ)))
          * Phi g (1 / 2 + Complex.I * (t : ℂ))‖ := norm_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (inv_pos.mpr hcpos))
      have hsimp : c⁻¹ * (c / (t - γ)) = 1 / (t - γ) := by field_simp
      rw [hsimp] at hmul
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
      simpa [one_div] using hmul
  have hnot : ¬ IntegrableOn (fun t : ℝ => (t - γ)⁻¹) (Ioo γ (γ + δ)) := by
    intro h
    have hint : IntervalIntegrable (fun t : ℝ => (t - γ)⁻¹) volume γ (γ + δ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
      exact h
    rw [intervalIntegrable_sub_inv_iff] at hint
    rcases hint with h | h
    · linarith
    · apply h
      rw [Set.uIcc_of_le (by linarith)]
      exact ⟨le_rfl, by linarith⟩
  exact hnot hIntInv

end WeilCritLine
