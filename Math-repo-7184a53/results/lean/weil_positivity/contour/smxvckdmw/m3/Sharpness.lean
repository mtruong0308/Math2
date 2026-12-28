import BoundaryFromM8
import ZetaLocal

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilSharp

open WeilEF WeilContour WeilCritLineRe

/-! ## Blow-up of `ζ'/ζ` at a nontrivial zero

The following lemmas are adapted from the swarm's posted refutation
(`.ultramath/smxvckdmw/m4/Refute.lean`, finding f1 of direction d2). -/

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


/-! ## Sharpness: separation from zero ordinates is necessary -/

/-- The hypothesis that `ζ` has a nontrivial zero in the closed strip `1/2 ≤ Re s ≤ c`
at height `|Im ρ| ≥ 2`.  (True mathematically, not provable in Mathlib since no zero
existence theorem is formalised.) -/
def ZeroInStrip (c : ℝ) : Prop :=
  ∃ ρ : ℂ, WeilEF.NontrivialZero ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re ≤ c ∧ 2 ≤ |ρ.im|

/-- A height is *good* if it stays at distance at least `1/T^2` from every zero ordinate
`|Im ρ|` of a nontrivial zero of `ζ`. -/
def GoodHeight (T : ℝ) : Prop :=
  ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → 1 / T ^ 2 ≤ |T - (|ρ.im|)|

/-- Polynomial growth bound for `ζ'/ζ` on `1/2 ≤ Re s ≤ c` at good heights. -/
def GoodHeightGrowthBound : Prop :=
  ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ,
    ∀ T : ℝ, 2 ≤ T → GoodHeight T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ C * T ^ A

/-- Every good height is non-exceptional. -/
lemma goodHeight_imp_not_exceptional {T : ℝ} (hT : 2 ≤ T) (h : GoodHeight T) :
    ¬ WeilHeight.ExceptionalHeight T := by
  rintro ⟨ρ, hρ, him⟩
  have h1 := h ρ hρ
  rw [him, sub_self, abs_zero] at h1
  have h2 : (0 : ℝ) < 1 / T ^ 2 := by positivity
  linarith

/-- The literal pointwise strip bound implies the good-height bound: the good-height
formulation is strictly weaker than the literal (false) one. -/
theorem horizontalGrowthBoundStrip_imp_goodHeightGrowthBound
    (h : WeilCritLineRe.HorizontalGrowthBoundStrip) : GoodHeightGrowthBound := by
  intro c hc
  obtain ⟨C, hC, A, hA, hbound⟩ := h c hc
  refine ⟨C, hC, A, fun T hT hgood σ hσ1 hσ2 => ?_⟩
  exact hbound T hT (goodHeight_imp_not_exceptional hT hgood) σ hσ1 hσ2

/-- Vertical blow-up of `‖ζ'/ζ‖` as `T` approaches the ordinate `|Im ρ|` of a nontrivial
zero `ρ` from a vertical line. -/
lemma tendsto_vertical_logDeriv_at_nontrivialZero {ρ : ℂ} (hρ : WeilEF.NontrivialZero ρ)
    (hγ2 : 2 ≤ |ρ.im|) :
    Tendsto (fun T : ℝ => ‖logDeriv riemannZeta ((ρ.re : ℂ) + (T : ℂ) * Complex.I)‖)
      (𝓝[≠] |ρ.im|) atTop := by
  set β : ℝ := ρ.re with hβ
  set γ : ℝ := |ρ.im| with hγ
  let ρ' : ℂ := (β : ℂ) + (γ : ℂ) * Complex.I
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
  have hcont : Tendsto (fun T : ℝ => (ρ.re : ℂ) + (T : ℂ) * Complex.I) (𝓝 γ) (𝓝 ρ') := by
    have : Continuous (fun T : ℝ => (ρ.re : ℂ) + (T : ℂ) * Complex.I) := by fun_prop
    exact this.continuousAt.tendsto
  have hwithin : Tendsto (fun T : ℝ => (ρ.re : ℂ) + (T : ℂ) * Complex.I) (𝓝[≠] γ) (𝓝[≠] ρ') := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with T hT hEq
    apply hT
    have him := congrArg Complex.im hEq
    simp [ρ'] at him
    exact him
  have hcomp := hblow.comp hwithin
  rw [hβ]
  simpa only [Function.comp_def] using hcomp

/-- Near a zero ordinate `|Im ρ|` of a nontrivial zero `ρ`, the norm of `ζ'/ζ` on the
vertical line `Re s = ρ.re` exceeds any prescribed bound, at heights arbitrarily close
to `|Im ρ|` from above. -/
lemma vertical_eventually_gt {ρ : ℂ} (hρ : WeilEF.NontrivialZero ρ) (hγ2 : 2 ≤ |ρ.im|)
    (B : ℝ) :
    ∃ ε > 0, ∀ T : ℝ, |T - (|ρ.im|)| < ε → T ≠ |ρ.im| →
      B < ‖logDeriv riemannZeta ((ρ.re : ℂ) + (T : ℂ) * Complex.I)‖ := by
  have h := (tendsto_vertical_logDeriv_at_nontrivialZero hρ hγ2).eventually
    (eventually_gt_atTop B)
  rw [eventually_nhdsWithin_iff] at h
  have hmem : {T : ℝ | T ≠ |ρ.im| →
      B < ‖logDeriv riemannZeta ((ρ.re : ℂ) + (T : ℂ) * Complex.I)‖} ∈ 𝓝 |ρ.im| := h
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨ε, hε, hball⟩ := hmem
  refine ⟨ε, hε, fun T hT hne => ?_⟩
  exact hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hT) hne

/-- A good height at which the norm exceeds `B` exists arbitrarily close above `|Im ρ|`. -/
lemma exists_near_zero_large_norm_nonexceptional {ρ : ℂ} (hρ : WeilEF.NontrivialZero ρ)
    (hγ2 : 2 ≤ |ρ.im|) (B δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, |ρ.im| < T ∧ T < |ρ.im| + δ ∧ ¬ WeilHeight.ExceptionalHeight T ∧
      B < ‖logDeriv riemannZeta ((ρ.re : ℂ) + (T : ℂ) * Complex.I)‖ := by
  obtain ⟨ε, hε, hh⟩ := vertical_eventually_gt hρ hγ2 B
  set γ : ℝ := |ρ.im| with hγ
  set η : ℝ := min ε δ with hηdef
  have hη : 0 < η := lt_min hε hδ
  set S : Finset ℝ := (WeilEF.zeroSet (γ + η + 2)).image (fun ρ : ℂ => |ρ.im|)
  have hinf : Set.Infinite (Set.Ioo γ (γ + η)) := Set.Ioo_infinite (by linarith)
  obtain ⟨T, hTmem, hTnotin⟩ := hinf.exists_notMem_finset S
  refine ⟨T, hTmem.1, by linarith [hTmem.2, min_le_right ε δ], ?_, ?_⟩
  · intro hEx
    obtain ⟨ρ', hρ', him⟩ := hEx
    apply hTnotin
    rw [Finset.mem_image]
    refine ⟨ρ', ?_, him⟩
    rw [WeilEF.mem_zeroSet]
    refine ⟨?_, hρ'⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre1 : |ρ'.re| ≤ 1 := by
      have h1 := WeilZeroConv.nontrivialZero_re_lt_one hρ'
      have h0 := WeilZeroConv.nontrivialZero_re_pos hρ'
      rw [abs_le]; constructor <;> linarith
    have h2 : ‖ρ'‖ ≤ |ρ'.re| + |ρ'.im| := by
      calc ‖ρ'‖ = ‖(ρ'.re : ℂ) + (ρ'.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(ρ'.re : ℂ)‖ + ‖(ρ'.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |ρ'.re| + |ρ'.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
    have himle : |ρ'.im| = T := him
    have hTlt : T < γ + η := hTmem.2
    linarith
  · apply hh T
    · rw [abs_of_pos (by linarith [hTmem.1] : 0 < T - γ)]
      linarith [hTmem.2, min_le_left ε δ]
    · linarith [hTmem.1]

/-- **Sharpness theorem**: for any zero `ρ` in the strip `1/2 ≤ Re s ≤ c` and any
candidate bound `C T^A`, there are non-exceptional heights `T` with
`|T - |Im ρ|| < δ` at which `‖ζ'/ζ(ρ.re + iT)‖ > C T^A`.  Thus a pointwise polynomial
bound cannot hold on all non-exceptional heights: separation from the zero ordinates is
necessary. -/
theorem exists_bad_height_near_zero {ρ : ℂ} (hρ : WeilEF.NontrivialZero ρ) {c : ℝ}
    (hre1 : 1 / 2 ≤ ρ.re) (hre2 : ρ.re ≤ c) (hγ2 : 2 ≤ |ρ.im|)
    (C A δ : ℝ) (hδ : 0 < δ) :
    ∃ T σ : ℝ, 2 ≤ T ∧ 1 / 2 ≤ σ ∧ σ ≤ c ∧ |T - (|ρ.im|)| < δ ∧
      ¬ WeilHeight.ExceptionalHeight T ∧
      C * T ^ A < ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ := by
  set γ : ℝ := |ρ.im| with hγ
  set M : ℝ := |C| * ((γ + δ) ^ A + γ ^ A + 1) with hM
  obtain ⟨T, hTgt, hTlt, hTgood, hTnorm⟩ :=
    exists_near_zero_large_norm_nonexceptional hρ hγ2 M δ hδ
  refine ⟨T, ρ.re, ?_, hre1, hre2, ?_, hTgood, ?_⟩
  · have : 2 ≤ γ := hγ2
    linarith
  · rw [abs_of_pos (by linarith : 0 < T - γ)]
    linarith
  · have hpow : T ^ A ≤ (γ + δ) ^ A + γ ^ A + 1 := by
      by_cases hA : 0 ≤ A
      · have h1 : T ^ A ≤ (γ + δ) ^ A := Real.rpow_le_rpow (by linarith) (by linarith) hA
        have h2 : 0 ≤ γ ^ A := Real.rpow_nonneg (by linarith) A
        linarith
      · push Not at hA
        have h1 : T ^ A ≤ γ ^ A := by
          have := Real.rpow_le_rpow_of_nonpos (x := γ) (y := T) (z := A)
            (by linarith) (by linarith) (le_of_lt hA)
          exact this
        have h2 : 0 ≤ (γ + δ) ^ A := Real.rpow_nonneg (by linarith) A
        linarith
    have hCT : C * T ^ A ≤ M := by
      have h1 : C * T ^ A ≤ |C| * T ^ A := by
        have hTnn : 0 ≤ T ^ A := Real.rpow_nonneg (by linarith) A
        nlinarith [le_abs_self C]
      have h2 : |C| * T ^ A ≤ |C| * ((γ + δ) ^ A + γ ^ A + 1) :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
      exact le_trans h1 h2
    linarith

/-- A height predicate `P` that accumulates at a zero ordinate from above cannot carry
any polynomial bound on `ζ'/ζ`. -/
theorem no_poly_bound_of_predicate_accumulates {ρ : ℂ} (hρ : WeilEF.NontrivialZero ρ)
    {c : ℝ} (hre1 : 1 / 2 ≤ ρ.re) (hre2 : ρ.re ≤ c) (hγ2 : 2 ≤ |ρ.im|) (P : ℝ → Prop)
    (hacc : ∀ δ > 0, ∃ T : ℝ, |ρ.im| < T ∧ T < |ρ.im| + δ ∧ P T) :
    ¬ ∃ C A : ℝ, ∀ T : ℝ, 2 ≤ T → P T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A := by
  rintro ⟨C, A, hb⟩
  set γ : ℝ := |ρ.im| with hγ
  have hγ2' : 2 ≤ γ := hγ2
  set M : ℝ := |C| * ((γ + 1) ^ A + γ ^ A + 1) with hM
  obtain ⟨ε, hε, hh⟩ := vertical_eventually_gt hρ hγ2 M
  obtain ⟨T, hTgt, hTlt, hPT⟩ := hacc (min ε 1) (lt_min hε one_pos)
  have hT2 : 2 ≤ T := by linarith
  have hT1 : T < γ + 1 := by linarith [hTlt, min_le_right ε 1]
  have hTε : |T - γ| < ε := by
    rw [abs_of_pos (by linarith : 0 < T - γ)]
    have := min_le_left ε 1
    linarith
  have hTne : T ≠ γ := by linarith
  have hnorm : M < ‖logDeriv riemannZeta ((ρ.re : ℂ) + (T : ℂ) * Complex.I)‖ :=
    hh T hTε hTne
  have hbound := hb T hT2 hPT ρ.re hre1 hre2
  have hpow : T ^ A ≤ (γ + 1) ^ A + γ ^ A + 1 := by
    by_cases hA : 0 ≤ A
    · have h1 : T ^ A ≤ (γ + 1) ^ A := Real.rpow_le_rpow (by linarith) (le_of_lt hT1) hA
      have h2 : 0 ≤ γ ^ A := Real.rpow_nonneg (by linarith) A
      linarith
    · push Not at hA
      have h1 : T ^ A ≤ γ ^ A :=
        Real.rpow_le_rpow_of_nonpos (x := γ) (y := T) (z := A)
          (by linarith) (by linarith) (le_of_lt hA)
      have h2 : 0 ≤ (γ + 1) ^ A := Real.rpow_nonneg (by linarith) A
      linarith
  have hCT : C * T ^ A ≤ M := by
    have h1 : C * T ^ A ≤ |C| * T ^ A := by
      have hTnn : 0 ≤ T ^ A := Real.rpow_nonneg (by linarith) A
      nlinarith [le_abs_self C]
    have h2 : |C| * T ^ A ≤ |C| * ((γ + 1) ^ A + γ ^ A + 1) :=
      mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
    exact le_trans h1 h2
  linarith

/-- The literal m2 strip bound `HorizontalGrowthBoundStrip` is false whenever `ζ` has a
nontrivial zero in the strip `1/2 ≤ Re s ≤ c` at height `≥ 2`. -/
theorem not_horizontalGrowthBoundStrip_of_zeroInStrip {c : ℝ} (hc : 1 < c)
    (hZ : ZeroInStrip c) : ¬ WeilCritLineRe.HorizontalGrowthBoundStrip := by
  intro hG
  obtain ⟨C, hC, A, hA, hbound⟩ := hG c hc
  obtain ⟨ρ, hρ, hre1, hre2, hγ2⟩ := hZ
  obtain ⟨T, σ, hT2, hσ1, hσ2, _, hTgood, hv⟩ :=
    exists_bad_height_near_zero hρ hre1 hre2 hγ2 C A 1 one_pos
  have hle := (hbound T hT2 hTgood σ hσ1 hσ2).1
  linarith

/-- The weak-form polynomial bound on non-exceptional heights is also false under
`ZeroInStrip`. -/
theorem not_pointwise_poly_bound_of_zeroInStrip {c : ℝ} (hZ : ZeroInStrip c) :
    ¬ (∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, ∀ T : ℝ, 2 ≤ T →
        ¬ WeilHeight.ExceptionalHeight T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
          ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A) := by
  rintro ⟨C, hC, A, hb⟩
  obtain ⟨ρ, hρ, hre1, hre2, hγ2⟩ := hZ
  obtain ⟨T, σ, hT2, hσ1, hσ2, _, hTgood, hv⟩ :=
    exists_bad_height_near_zero hρ hre1 hre2 hγ2 C A 1 one_pos
  have hle := hb T hT2 hTgood σ hσ1 hσ2
  linarith

end WeilSharp
