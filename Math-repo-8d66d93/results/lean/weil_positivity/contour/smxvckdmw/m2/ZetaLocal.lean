import Mathlib

open MeasureTheory Complex Real Filter
open scoped Topology

set_option maxHeartbeats 800000

namespace ZetaLocal

lemma riemannZeta_analyticAt_of_ne_one {ρ : ℂ} (hρ : ρ ≠ 1) :
    AnalyticAt ℂ riemannZeta ρ :=
  analyticOn_riemannZeta ρ hρ

lemma riemannZeta_analyticOrderAt_ne_top {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have hglob : Set.EqOn riemannZeta 0 ({1}ᶜ : Set ℂ) :=
    analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hρ htop
  have h2 : riemannZeta (2 : ℂ) = 0 := hglob (by simp)
  exact riemannZeta_ne_zero_of_one_le_re (s := (2 : ℂ)) (by simp) h2

lemma riemannZeta_local_factor {ρ : ℂ} (hρ : ρ ≠ 1) :
    ∃ (m : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u ρ ∧ u ρ ≠ 0 ∧
      ∀ᶠ z in 𝓝 ρ, riemannZeta z = (z - ρ) ^ m * u z := by
  have han : AnalyticAt ℂ riemannZeta ρ := riemannZeta_analyticAt_of_ne_one hρ
  have hne := riemannZeta_analyticOrderAt_ne_top hρ
  obtain ⟨u, hu, hune, heq⟩ := (han.analyticOrderAt_ne_top).mp hne
  refine ⟨analyticOrderNatAt riemannZeta ρ, u, hu, hune, ?_⟩
  filter_upwards [heq] with z hz
  simpa [smul_eq_mul] using hz

end ZetaLocal

namespace ZetaLocal

lemma logDeriv_sub_const_eq {z0 z : ℂ} (hz : z ≠ z0) :
    logDeriv (fun w : ℂ => w - z0) z = 1 / (z - z0) := by
  simp [logDeriv_apply]

lemma logDeriv_pow_sub_eq {z0 z : ℂ} (m : ℕ) (hz : z ≠ z0) :
    logDeriv (fun w : ℂ => (w - z0) ^ m) z = (m : ℂ) / (z - z0) := by
  have h := logDeriv_fun_pow (f := fun w : ℂ => w - z0) (x := z) (by fun_prop) m
  rw [show (fun w : ℂ => (w - z0) ^ m) = ((fun w : ℂ => w - z0) · ^ m) from rfl, h]
  rw [logDeriv_sub_const_eq hz]
  field_simp [sub_ne_zero.mpr hz]

lemma analyticAt_eventually_ne_zero {u : ℂ → ℂ} {z0 : ℂ} (hu : AnalyticAt ℂ u z0) (hne : u z0 ≠ 0) :
    ∀ᶠ z in 𝓝 z0, u z ≠ 0 :=
  hu.continuousAt.eventually_ne hne

lemma logDeriv_eventuallyEq_of_factor {f u : ℂ → ℂ} {z0 : ℂ} {m : ℕ}
    (hf : ∀ᶠ z in 𝓝 z0, f z = (z - z0) ^ m * u z)
    (hu : AnalyticAt ℂ u z0) (hune : u z0 ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z0, logDeriv f z = (m : ℂ) / (z - z0) + logDeriv u z := by
  obtain ⟨U, hUeq, hUopen, hz0U⟩ := eventually_nhds_iff.mp hf
  have hunev := analyticAt_eventually_ne_zero hu hune
  filter_upwards [nhdsWithin_le_nhds (hUopen.mem_nhds hz0U),
    (hu.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    hunev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z hzU huan huz hzne
  have hcongr : logDeriv f z = logDeriv (fun w : ℂ => (w - z0) ^ m * u w) z := by
    have heq : f =ᶠ[𝓝 z] fun w : ℂ => (w - z0) ^ m * u w := by
      filter_upwards [hUopen.mem_nhds hzU] with w hw
      exact hUeq w hw
    exact (logDeriv_congr_nhds heq).eq_of_nhds
  rw [hcongr]
  have hz : z - z0 ≠ 0 := sub_ne_zero.mpr hzne
  have h1 : (z - z0) ^ m ≠ 0 := pow_ne_zero m hz
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => (w - z0) ^ m) z := by fun_prop
  have hd2 : DifferentiableAt ℂ u z := huan.differentiableAt
  rw [logDeriv_mul z h1 huz hd1 hd2, logDeriv_pow_sub_eq m hzne]

/-- Local factor `v(s) = (s-1) ζ(s)` extended at `1` with `v(1)=1`. -/
noncomputable def zetaAtOneFactor : ℂ → ℂ :=
  Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1

lemma zetaAtOneFactor_apply_of_ne {s : ℂ} (hs : s ≠ 1) :
    zetaAtOneFactor s = (s - 1) * riemannZeta s := by
  simp [zetaAtOneFactor, Function.update_of_ne hs]

lemma zetaAtOneFactor_one : zetaAtOneFactor 1 = 1 := by
  simp [zetaAtOneFactor]

lemma analyticAt_zetaAtOneFactor : AnalyticAt ℂ zetaAtOneFactor 1 := by
  have hcont : ContinuousAt zetaAtOneFactor 1 := by
    rw [zetaAtOneFactor, continuousAt_update_same]
    exact riemannZeta_residue_one
  have hdiff : ∀ᶠ s in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ zetaAtOneFactor s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hfun : zetaAtOneFactor =ᶠ[𝓝 s] fun w : ℂ => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hs] with w hw
      exact zetaAtOneFactor_apply_of_ne hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hfun
    have hζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
    fun_prop
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff hcont

lemma riemannZeta_eventuallyEq_div_one :
    ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s = zetaAtOneFactor s / (s - 1) := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [zetaAtOneFactor_apply_of_ne hs]
  field_simp [sub_ne_zero.mpr hs]

lemma neg_logDeriv_zeta_eventuallyEq_one :
    ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      -logDeriv riemannZeta s = 1 / (s - 1) - logDeriv zetaAtOneFactor s := by
  have hv := analyticAt_zetaAtOneFactor
  have hvne : zetaAtOneFactor 1 ≠ 0 := by rw [zetaAtOneFactor_one]; norm_num
  have hvne' := analyticAt_eventually_ne_zero hv hvne
  have hcongr : ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      logDeriv riemannZeta s = logDeriv (fun w : ℂ => zetaAtOneFactor w / (w - 1)) s := by
    apply logDeriv_congr_nhdsNE
    filter_upwards [riemannZeta_eventuallyEq_div_one] with s hs
    exact hs
  filter_upwards [hcongr, (hv.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    hvne'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hlog hvan hvn hne
  rw [hlog]
  have hz : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hd1 : DifferentiableAt ℂ zetaAtOneFactor s := hvan.differentiableAt
  have hd2 : DifferentiableAt ℂ (fun w : ℂ => w - 1) s := by fun_prop
  rw [logDeriv_div s hvn (by simpa using hz) hd1 hd2]
  rw [logDeriv_sub_const_eq hne]
  ring

end ZetaLocal

namespace ZetaLocal

lemma riemannZeta_local_factor' {ρ : ℂ} (hρ : ρ ≠ 1) :
    ∃ (u : ℂ → ℂ), AnalyticAt ℂ u ρ ∧ u ρ ≠ 0 ∧
      ∀ᶠ z in 𝓝 ρ, riemannZeta z =
        (z - ρ) ^ (analyticOrderNatAt riemannZeta ρ) * u z := by
  have han : AnalyticAt ℂ riemannZeta ρ := riemannZeta_analyticAt_of_ne_one hρ
  have hne := riemannZeta_analyticOrderAt_ne_top hρ
  obtain ⟨u, hu, hune, heq⟩ := (han.analyticOrderAt_ne_top).mp hne
  exact ⟨u, hu, hune, heq⟩

end ZetaLocal
