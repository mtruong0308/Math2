import BoundaryFromM8
import Final

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilRefute

open WeilEF WeilContour WeilCritLineRe

/-! ## Analytic blow-up of `ζ'/ζ` at a nontrivial zero -/

/-- At any zero `ρ` of an analytic function `f` of finite order `m ≥ 1`, the norm of
the logarithmic derivative `f'/f` tends to `+∞` along the punctured neighbourhood of `ρ`. -/
lemma tendsto_norm_logDeriv_at_analytic_zero
    {f : ℂ → ℂ} {ρ : ℂ}
    (hf : AnalyticAt ℂ f ρ) (hftop : analyticOrderAt f ρ ≠ ⊤)
    (hρ : f ρ = 0) :
    Tendsto (fun z => ‖logDeriv f z‖) (𝓝[≠] ρ) atTop := by
  set m : ℕ := analyticOrderNatAt f ρ with hmdef
  have hm0 : m ≠ 0 := by
    intro h0
    have hcast := Nat.cast_analyticOrderNatAt (f := f) (z₀ := ρ) hftop
    rw [← hmdef, h0] at hcast
    have : analyticOrderAt f ρ = 0 := by simpa using hcast.symm
    rw [analyticOrderAt_eq_zero] at this
    rcases this with hna | hne
    · exact hna hf
    · exact hne hρ
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  obtain ⟨g, hg, hgne, hfac⟩ := hf.analyticOrderAt_ne_top.mp hftop
  have hfac' : f =ᶠ[𝓝[≠] ρ] fun z => (z - ρ) ^ m * g z := by
    filter_upwards [hfac.filter_mono nhdsWithin_le_nhds] with z hz
    simpa [smul_eq_mul] using hz
  have hcongr : logDeriv f =ᶠ[𝓝[≠] ρ] logDeriv (fun z => (z - ρ) ^ m * g z) :=
    logDeriv_congr_nhdsNE hfac'
  have hg_event : ∀ᶠ z in 𝓝[≠] ρ, g z ≠ 0 ∧ DifferentiableAt ℂ g z := by
    have h1 : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hgne
    have h2 : ∀ᶠ z in 𝓝 ρ, DifferentiableAt ℂ g z := by
      filter_upwards [hg.eventually_analyticAt] with z hz
      exact hz.differentiableAt
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds,
      h2.filter_mono nhdsWithin_le_nhds] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hlogDeriv_sub_pow : ∀ z : ℂ, z ≠ ρ →
      logDeriv (fun w : ℂ => (w - ρ) ^ m) z = (m : ℂ) / (z - ρ) := by
    intro z _
    have hcomp : (fun w : ℂ => (w - ρ) ^ m) =
        (fun w : ℂ => w ^ m) ∘ (fun w : ℂ => w - ρ) := rfl
    rw [hcomp, logDeriv_comp]
    · simp [logDeriv_pow]
    · fun_prop
    · fun_prop
  have heq : ∀ᶠ z in 𝓝[≠] ρ, logDeriv f z = (m : ℂ) / (z - ρ) + logDeriv g z := by
    filter_upwards [hcongr, hg_event, self_mem_nhdsWithin] with z hz hgz hzne
    rw [hz]
    have hzrho : z - ρ ≠ 0 := sub_ne_zero.mpr hzne
    have hfz : (z - ρ) ^ m ≠ 0 := pow_ne_zero m hzrho
    rw [logDeriv_mul z hfz hgz.1 (by fun_prop) hgz.2]
    rw [hlogDeriv_sub_pow z hzne]
  have hlogg_an : AnalyticAt ℂ (logDeriv g) ρ := by
    have hd : AnalyticAt ℂ (deriv g) ρ := hg.deriv
    change AnalyticAt ℂ (fun z => deriv g z / g z) ρ
    exact hd.div hg hgne
  have hlogg_cont : ContinuousAt (fun z => ‖logDeriv g z‖) ρ :=
    hlogg_an.continuousAt.norm
  obtain ⟨M, hMpos, hM⟩ := Metric.continuousAt_iff.mp hlogg_cont (1 : ℝ) zero_lt_one
  have hbound : ∀ᶠ z in 𝓝[≠] ρ, ‖logDeriv g z‖ ≤ ‖logDeriv g ρ‖ + 1 := by
    have hball : ∀ᶠ z in 𝓝 ρ, ‖logDeriv g z‖ ≤ ‖logDeriv g ρ‖ + 1 := by
      filter_upwards [Metric.ball_mem_nhds (x := ρ) (ε := M) hMpos] with z hz
      have hdist : dist z ρ < M := by simpa [Metric.mem_ball] using hz
      have hd := hM hdist
      rw [dist_eq_norm] at hd
      have hd' : |‖logDeriv g z‖ - ‖logDeriv g ρ‖| < 1 := by
        simpa [Real.dist_eq] using hd
      have hlt : ‖logDeriv g z‖ - ‖logDeriv g ρ‖ < 1 := (abs_lt.mp hd').2
      linarith
    exact hball.filter_mono nhdsWithin_le_nhds
  set M' : ℝ := ‖logDeriv g ρ‖ + 1 with hM'def
  rw [Filter.tendsto_atTop]
  intro B
  set ε : ℝ := m / (|B| + M' + 1) with hεdef
  have hεpos : 0 < ε := by
    have : 0 < (m : ℝ) := Nat.cast_pos.mpr hmpos
    positivity
  have hev : ∀ᶠ z in 𝓝[≠] ρ, ‖z - ρ‖ < ε := by
    have hball : ∀ᶠ z in 𝓝 ρ, ‖z - ρ‖ < ε := by
      filter_upwards [Metric.ball_mem_nhds (x := ρ) (ε := ε) hεpos] with z hz
      have hdist : dist z ρ < ε := by simpa [Metric.mem_ball] using hz
      simpa [dist_eq_norm] using hdist
    exact hball.filter_mono nhdsWithin_le_nhds
  filter_upwards [heq, hbound, hev, self_mem_nhdsWithin] with z hzeq hzb hzd hzne
  rw [hzeq]
  have hnz : 0 < ‖z - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
  have h1 : (m : ℝ) / ‖z - ρ‖ > |B| + M' + 1 := by
    rw [gt_iff_lt, lt_div_iff₀ hnz]
    have hpos : 0 < |B| + M' + 1 := by positivity
    have hεmul : ε * (|B| + M' + 1) = m := by
      rw [hεdef]
      exact div_mul_cancel₀ (m : ℝ) (ne_of_gt hpos)
    nlinarith [hzd, hεmul, hpos, hm_real]
  have h2 : ‖(m : ℂ) / (z - ρ)‖ = (m : ℝ) / ‖z - ρ‖ := by
    rw [norm_div, Complex.norm_natCast]
  have h3 : ‖(m : ℂ) / (z - ρ) + logDeriv g z‖ ≥ ‖(m : ℂ) / (z - ρ)‖ - ‖logDeriv g z‖ := by
    have h := norm_sub_norm_le ((m : ℂ) / (z - ρ)) (-(logDeriv g z))
    simp only [norm_neg] at h
    have hsub : (m : ℂ) / (z - ρ) - -(logDeriv g z) = (m : ℂ) / (z - ρ) + logDeriv g z := by ring
    rwa [hsub] at h
  have h4 : ‖(m : ℂ) / (z - ρ)‖ - ‖logDeriv g z‖ ≥ |B| + M' + 1 - M' := by
    rw [h2]; linarith
  have h5 : |B| + M' + 1 - M' > B := by
    have := le_abs_self B
    linarith
  linarith

/-- The analytic order of `ζ` at a nontrivial zero is finite. -/
lemma analyticOrderAt_riemannZeta_ne_top {ρ : ℂ} (hρ : WeilEF.NontrivialZero ρ) :
    analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hρmem : ρ ∈ ({1}ᶜ : Set ℂ) := by
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hρ.ne_one
  have h2 : analyticOrderAt riemannZeta (2 : ℂ) ≠ ⊤ := by
    have hne : riemannZeta (2 : ℂ) ≠ 0 := by
      apply riemannZeta_ne_zero_of_one_le_re
      norm_num
    have hzero : analyticOrderAt riemannZeta (2 : ℂ) = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hne)
    rw [hzero]
    simp
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected analyticOn_riemannZeta hU h2mem hρmem h2

/-- Blow-up of `‖ζ'/ζ‖` at every nontrivial zero of `ζ`. -/
lemma tendsto_norm_logDeriv_riemannZeta_at_nontrivialZero {ρ : ℂ}
    (hρ : WeilEF.NontrivialZero ρ) :
    Tendsto (fun z => ‖logDeriv riemannZeta z‖) (𝓝[≠] ρ) atTop := by
  have han : AnalyticAt ℂ riemannZeta ρ :=
    analyticOn_riemannZeta ρ (by
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hρ.ne_one)
  exact tendsto_norm_logDeriv_at_analytic_zero han (analyticOrderAt_riemannZeta_ne_top hρ)
    hρ.zeta_eq_zero

/-! ## Refutation of the literal pointwise strip bounds -/

/-- There is a nontrivial zero of `ζ` in the closed strip `1/2 ≤ Re s ≤ c` at height
`|Im ρ| ≥ 2`.  (This is true — the first zero is at `1/2 + 14.13… i` — but not available
in Mathlib: only discreteness of the zero set is formalised, not existence.) -/
def ZeroInStrip (c : ℝ) : Prop :=
  ∃ ρ : ℂ, WeilEF.NontrivialZero ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re ≤ c ∧ 2 ≤ |ρ.im|

/-- **Refutation lemma**: no polynomial pointwise bound on `‖ζ'/ζ(σ + iT)‖` can hold
at all non-exceptional heights `T ≥ 2` and all `σ ∈ [1/2,c]` when `ζ` has a nontrivial
zero in that strip at height `|Im ρ| ≥ 2`.  (Near the zero ordinate `γ = |Im ρ|`,
`ζ'/ζ(β + iT) ≈ m/(i(T-γ))` blows up while the good heights `T` are dense in `(γ-ε, γ+ε)`.) -/
theorem false_of_pointwise_bound_above_zero {c C A : ℝ} (hC : 0 ≤ C)
    (hZ : ZeroInStrip c)
    (hbound : ∀ T : ℝ, 2 ≤ T → ¬ WeilHeight.ExceptionalHeight T → ∀ σ : ℝ,
      1 / 2 ≤ σ → σ ≤ c →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A) : False := by
  obtain ⟨ρ, hρ, hre1, hre2, him2⟩ := hZ
  set β : ℝ := ρ.re with hβ
  set γ : ℝ := |ρ.im| with hγ
  have hγ2 : 2 ≤ γ := him2
  let ρ' : ℂ := (β : ℂ) + (γ : ℂ) * I
  have hρ're : ρ'.re = β := by simp [ρ']
  have hρ'im : ρ'.im = γ := by simp [ρ']
  have hzero : riemannZeta ρ' = 0 := by
    rcases le_or_gt 0 ρ.im with hpos | hneg
    · have heq : ρ' = ρ := by
        apply Complex.ext
        · simp [ρ', hβ]
        · simp [ρ', hγ, abs_of_nonneg hpos]
      rw [heq]; exact hρ.zeta_eq_zero
    · have heq : ρ' = starRingEnd ℂ ρ := by
        apply Complex.ext
        · simp [ρ', hβ]
        · simp [ρ', hγ, abs_of_neg hneg]
      rw [heq, riemannZeta_conj, hρ.zeta_eq_zero, map_zero]
  have hβlt1 : β < 1 := by
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re (by simpa [hβ] using h) hρ.zeta_eq_zero
  have hρ' : WeilEF.NontrivialZero ρ' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_riemannZetaZeros]
      exact hzero
    · intro h
      have hre : ρ'.re = 1 := by rw [h]; simp
      linarith [hρ're, hβlt1]
    · rintro ⟨n, hn⟩
      have him : |ρ.im| = 0 := by
        have h := congrArg Complex.im hn
        simpa [ρ', hγ] using h
      linarith [hγ2, hγ, him]
  have hblow : Tendsto (fun z : ℂ => ‖logDeriv riemannZeta z‖) (𝓝[≠] ρ') atTop :=
    tendsto_norm_logDeriv_riemannZeta_at_nontrivialZero hρ'
  -- construct good heights T n → γ
  have hseq : ∀ n : ℕ, ∃ T : ℝ, |T - γ| < 1 / (n + 1 : ℝ) ∧ 2 ≤ T ∧
      ¬ WeilHeight.ExceptionalHeight T := by
    intro n
    set e : ℝ := 1 / (n + 1 : ℝ) with he
    have hepos : 0 < e := by positivity
    obtain ⟨T, hTdist, hTgood⟩ :=
      WeilHeight.exists_good_height_near (γ + e / 2) (by positivity : 0 < e / 2)
    refine ⟨T, ?_, ?_, hTgood⟩
    · have h2 : |T - γ| = |(T - (γ + e / 2)) + e / 2| := by ring_nf
      rw [h2]
      calc |(T - (γ + e / 2)) + e / 2|
          ≤ |T - (γ + e / 2)| + |e / 2| := abs_add_le _ _
        _ < e / 2 + e / 2 := by
            have he2 : 0 < e / 2 := by linarith
            rw [abs_of_pos he2]
            linarith
        _ = e := by ring
    · have h1 := hTdist
      rw [abs_lt] at h1
      linarith
  choose T hTdist hT2 hTgood using hseq
  have hTle : ∀ n : ℕ, T n ≤ γ + 1 := by
    intro n
    have h := hTdist n
    have h1 : 1 / (n + 2 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 / (n + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : T n - γ < 1 := by
      have := (abs_lt.mp h).2
      linarith
    linarith
  have hTne : ∀ n : ℕ, T n ≠ γ := by
    intro n hn
    apply hTgood n
    refine ⟨ρ', hρ', ?_⟩
    rw [hρ'im, hn]
    exact abs_of_nonneg (by linarith)
  -- z n → ρ' within the punctured neighbourhood
  let z : ℕ → ℂ := fun n => (β : ℂ) + ((T n : ℝ) : ℂ) * I
  have hz_tendsto_nhds : Tendsto z atTop (𝓝 ρ') := by
    have hTlim : Tendsto T atTop (𝓝 γ) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      have hNpos : 0 < (N : ℝ) + 1 := by positivity
      have hNinε : 1 / ((N : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hNpos]
        have h1 : 1 / ε < (N : ℝ) + 1 := by linarith [hN]
        have := (div_lt_iff₀ hε).mp h1
        linarith
      have hnle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hlt : |T n - γ| < ε := lt_of_lt_of_le (hTdist n) (le_trans hnle (le_of_lt hNinε))
      rw [Real.dist_eq]
      exact hlt
    have hcont : Continuous (fun t : ℝ => (β : ℂ) + (t : ℂ) * I) := by fun_prop
    have := (hcont.continuousAt.tendsto.comp hTlim)
    simpa [z, ρ', Function.comp_def] using this
  have hz_mem : ∀ᶠ n : ℕ in atTop, z n ≠ ρ' := by
    filter_upwards with n
    intro h
    apply hTne n
    have him := congrArg Complex.im h
    simp [z, ρ'] at him
    linarith
  have hz_tendsto : Tendsto z atTop (𝓝[≠] ρ') := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hz_tendsto_nhds, hz_mem⟩
  have hcomp : Tendsto (fun n : ℕ => ‖logDeriv riemannZeta (z n)‖) atTop atTop :=
    hblow.comp hz_tendsto
  -- uniform bound from the pointwise hypothesis
  set M : ℝ := max ((2 : ℝ) ^ A) ((γ + 1) ^ A) with hM
  have hTpow : ∀ n : ℕ, (T n) ^ A ≤ M := by
    intro n
    have h2 : (0 : ℝ) < 2 := by norm_num
    have hle : (2 : ℝ) ≤ T n := hT2 n
    have hle' : T n ≤ γ + 1 := hTle n
    by_cases hA : 0 ≤ A
    · have h1 : (T n) ^ A ≤ (γ + 1) ^ A :=
        Real.rpow_le_rpow (by linarith) hle' hA
      exact le_trans h1 (le_max_right _ _)
    · push Not at hA
      have h1 : (T n) ^ A ≤ (2 : ℝ) ^ A :=
        Real.rpow_le_rpow_of_nonpos h2 hle (le_of_lt hA)
      exact le_trans h1 (le_max_left _ _)
  have hb : ∀ n : ℕ, ‖logDeriv riemannZeta (z n)‖ ≤ C * M := by
    intro n
    have h1 := hbound (T n) (hT2 n) (hTgood n) β hre1 (by simpa [hβ] using hre2)
    have h2 : C * (T n) ^ A ≤ C * M :=
      mul_le_mul_of_nonneg_left (hTpow n) hC
    exact le_trans h1 h2
  have hcontrad : ∀ᶠ n : ℕ in atTop, C * M < ‖logDeriv riemannZeta (z n)‖ :=
    hcomp.eventually (eventually_gt_atTop (C * M))
  obtain ⟨n, hn⟩ := hcontrad.exists
  linarith [hb n, hn]

/-- The literal m2 strip bound `HorizontalGrowthBoundStrip` is false whenever `ζ` has a
nontrivial zero in the strip `1/2 ≤ Re s ≤ c` at height `≥ 2`. -/
theorem not_horizontalGrowthBoundStrip_of_zero {c : ℝ} (hc : 1 < c)
    (hZ : ZeroInStrip c) : ¬ WeilCritLineRe.HorizontalGrowthBoundStrip := by
  intro hG
  obtain ⟨C, hC, A, hA, hb⟩ := hG c hc
  exact false_of_pointwise_bound_above_zero hC hZ
    (fun T hT hgood σ h1 h2 => (hb T hT hgood σ h1 h2).1)

/-- The weak-form polynomial bound `∃ C ≥ 0, ∃ A, ∀ T ≥ 2, ∀ σ ∈ [1/2,c], |ζ'/ζ| ≤ C T^A`
is false whenever `ζ` has a nontrivial zero in the strip at height `≥ 2`. -/
theorem not_pointwise_poly_bound_of_zero {c : ℝ} (hZ : ZeroInStrip c) :
    ¬ (∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, ∀ T : ℝ, 2 ≤ T → ¬ WeilHeight.ExceptionalHeight T →
        ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
          ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A) := by
  rintro ⟨C, hC, A, hb⟩
  exact false_of_pointwise_bound_above_zero hC hZ hb

/-- The literal `WeilCSM.HorizontalGrowthBound (1/2) c` (all heights, exponent `< 2`) is
false whenever `ζ` has a nontrivial zero in the strip `1/2 ≤ Re s ≤ c` at height `≥ 2`. -/
theorem not_weilCSM_horizontalGrowthBound_of_zero {c : ℝ} (hZ : ZeroInStrip c) :
    ¬ WeilCSM.HorizontalGrowthBound (1 / 2) c := by
  intro hB
  obtain ⟨C, hC, A, hA, hb⟩ := hB
  exact false_of_pointwise_bound_above_zero hC hZ
    (fun T hT _hgood σ h1 h2 => (hb T hT σ h1 h2).1)

/-- `WeilCSM.HorizontalGrowthHalf` is false whenever `ζ` has a nontrivial zero in some
strip `1/2 ≤ Re s ≤ c` (`c > 1`) at height `≥ 2`. -/
theorem not_weilCSM_horizontalGrowthHalf_of_zero {c : ℝ} (hc : 1 < c)
    (hZ : ZeroInStrip c) : ¬ WeilCSM.HorizontalGrowthHalf := by
  intro hH
  exact not_weilCSM_horizontalGrowthBound_of_zero hZ (hH c hc)

end WeilRefute
