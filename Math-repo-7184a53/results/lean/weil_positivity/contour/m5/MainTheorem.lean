import Summability
import FourierLaplace
import ArchE2

set_option maxHeartbeats 800000

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilHadamard

open WeilEF WeilZeroConv

/-- Truncated vertical-line integral `(1/2π) ∫_{-T}^{T} (-ζ'/ζ)(c+it) Φ(c+it) dt`. -/
noncomputable def lineIntegralTrunc (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
    (-logDeriv riemannZeta (c + Complex.I * t)) * Phi g (c + Complex.I * t)

/-- Mellin–Perron at the line `Re s = 2` (a special case of `WeilContour.MellinPerron`). -/
def MellinPerronAt2 : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ))

/-- The archimedean `t`-integral at `Re s = 2` equals half the archimedean integral. -/
def ArchimedeanRe2Limit : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) *
      ∫ t in (-T)..T, (-(1 / 2 : ℂ) * Complex.log (↑Real.pi) +
        (1 / 2 : ℂ) * Complex.digamma ((2 + Complex.I * (t : ℂ)) / 2)) *
          Phi g (2 + Complex.I * (t : ℂ)))
      atTop (𝓝 ((1 / 2 : ℂ) * (archIntegral g : ℂ)))

/-- The analytic content of the Hadamard-product route: the integral of `ξ'/ξ`
against `Φ` is half the sum over zeros, counted with multiplicity. -/
def HadamardIntegralIdentity : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) *
      ∫ t in (-T)..T, logDeriv xi (2 + Complex.I * (t : ℂ)) *
        Phi g (2 + Complex.I * (t : ℂ)))
      atTop (𝓝 ((1 / 2 : ℂ) * ∑' ρ : ℂ,
        if NontrivialZero ρ then
          (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ
        else 0))

/-- Integral of `g(u) e^{u/2}` over `(0,∞)` plus that of `g(u) e^{-u/2}` equals `Φ g 1`. -/
lemma integral_Ioi_exp_half_add_exp_neg_half {g : ℝ → ℝ} (hg : EvenRealTest g) :
    (∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp ((1 / 2 : ℂ) * (u : ℂ))) +
      (∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (u : ℂ)))
      = Phi g 1 := by
  let f : ℝ → ℂ := fun u => (g u : ℂ) * Complex.exp ((1 / 2 : ℂ) * (u : ℂ))
  have hint : Integrable f := by
    have h := integrable_Phi_integrand hg 1
    convert h using 1
    ext u
    simp only [f, Phi]
    congr 2
    norm_num
  have hsplit := integral_add_compl (μ := volume) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := Set.compl_Ioi
  have hneg : ∫ u in Set.Iic (0 : ℝ), f u
      = ∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (u : ℂ)) := by
    have h := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f)
    rw [neg_zero] at h
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [f]
    have hgu : g (-u) = g u := hg.even u
    rw [hgu]
    congr 1
    push_cast
    ring
  have hPhi1 : Phi g 1 = ∫ u : ℝ, f u := by
    simp only [Phi, f]
    congr 1
    ext u
    congr 2
    norm_num
  calc (∫ u in Set.Ioi (0 : ℝ), f u) +
        (∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (u : ℂ)))
      = (∫ u in Set.Ioi (0 : ℝ), f u) + ∫ u in Set.Iic (0 : ℝ), f u := by rw [hneg]
    _ = ∫ u : ℝ, f u := by
        rw [← hsplit, hcompl]
    _ = Phi g 1 := hPhi1.symm

/-- The elementary part `1/s + 1/(s-1)` contributes `Φ g 1`. -/
lemma tendsto_E1 {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) *
      ∫ t in (-T)..T, ((1 : ℂ) / (2 + Complex.I * (t : ℂ)) +
          (1 : ℂ) / (2 + Complex.I * (t : ℂ) - 1)) *
        Phi g (2 + Complex.I * (t : ℂ)))
      atTop (𝓝 (Phi g 1)) := by
  let F : ℝ → ℂ := Fc g 2
  have hF : ContDiff ℝ ∞ F := Fc_contDiff hg 2
  have hFc : HasCompactSupport F := Fc_hasCompactSupport hg 2
  have hΦeq : ∀ t : ℝ, Phi g (2 + Complex.I * (t : ℂ)) = fourierC F t := fun t =>
    Phi_eq_fourierC g 2 t
  have h1 := tendsto_laplace_divided hF hFc (a := (2 : ℂ)) (by norm_num)
  have h2 := tendsto_laplace_divided hF hFc (a := (1 : ℂ)) (by norm_num)
  have hlim1 : (∫ s in Set.Ioi (0 : ℝ), F s * Complex.exp (-(2 : ℂ) * (s : ℂ)))
      = ∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (u : ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [F, Fc]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hlim2 : (∫ s in Set.Ioi (0 : ℝ), F s * Complex.exp (-(1 : ℂ) * (s : ℂ)))
      = ∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp ((1 / 2 : ℂ) * (u : ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [F, Fc]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hlim1] at h1
  rw [hlim2] at h2
  have hcont1 : Continuous (fun t : ℝ => fourierC F t / (2 + Complex.I * (t : ℂ))) := by
    refine Continuous.div ?_ ?_ ?_
    · exact fourierC_continuous hF hFc
    · fun_prop
    · intro t
      intro h0
      have := congrArg Complex.re h0
      simp at this
  have hcont2 : Continuous (fun t : ℝ => fourierC F t / (1 + Complex.I * (t : ℂ))) := by
    refine Continuous.div ?_ ?_ ?_
    · exact fourierC_continuous hF hFc
    · fun_prop
    · intro t
      intro h0
      have := congrArg Complex.re h0
      simp at this
  have hadd := h1.add h2
  have hlim : Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) *
      ∫ t in (-T)..T, (fourierC F t / (2 + Complex.I * (t : ℂ)) +
        fourierC F t / (1 + Complex.I * (t : ℂ))))
      atTop (𝓝 ((∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (u : ℂ))) +
        (∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp ((1 / 2 : ℂ) * (u : ℂ))))) := by
    refine hadd.congr ?_
    intro T
    rw [← mul_add, ← intervalIntegral.integral_add (hcont1.intervalIntegrable (-T) T)
      (hcont2.intervalIntegrable (-T) T)]
  have hlim' : Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) *
      ∫ t in (-T)..T, ((1 : ℂ) / (2 + Complex.I * (t : ℂ)) +
          (1 : ℂ) / (2 + Complex.I * (t : ℂ) - 1)) *
        Phi g (2 + Complex.I * (t : ℂ)))
      atTop (𝓝 ((∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (u : ℂ))) +
        (∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp ((1 / 2 : ℂ) * (u : ℂ))))) := by
    refine hlim.congr ?_
    intro T
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hΦeq t]
    have hfac : (2 + Complex.I * (t : ℂ) - 1) = 1 + Complex.I * (t : ℂ) := by ring
    rw [hfac]
    ring
  have hsum := integral_Ioi_exp_half_add_exp_neg_half hg
  rw [add_comm] at hsum
  rw [← hsum]
  exact hlim'

end WeilHadamard

namespace WeilHadamard

open WeilEF WeilZeroConv

lemma neg_logDeriv_riemannZeta_eq {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = 1 / s + 1 / (s - 1) - (1 / 2 : ℂ) * Complex.log (↑Real.pi)
      + (1 / 2 : ℂ) * Complex.digamma (s / 2) - logDeriv xi s := by
  have h := logDeriv_xi_eq hs
  rw [h]
  ring

lemma continuous_logDeriv_riemannZeta_line (c : ℝ) (hc : 1 < c) :
    Continuous (fun t : ℝ => logDeriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))) := by
  have hlin : Continuous (fun t : ℝ => (c : ℂ) + Complex.I * (t : ℂ)) := by fun_prop
  have hmaps : ∀ t : ℝ, ((c : ℂ) + Complex.I * (t : ℂ)) ∈ ({1}ᶜ : Set ℂ) := by
    intro t
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hζ : Continuous (fun t : ℝ => riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))) :=
    analyticOn_riemannZeta.continuousOn.comp_continuous hlin (by intro t; exact hmaps t)
  have hder : Continuous (fun t : ℝ => deriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))) :=
    analyticOn_riemannZeta.deriv.continuousOn.comp_continuous hlin (by intro t; exact hmaps t)
  unfold logDeriv
  refine Continuous.div hder hζ ?_
  intro t
  exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)

lemma continuousOn_digamma_re_pos :
    ContinuousOn (fun z : ℂ => Complex.digamma z) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    have hzre : 0 < z.re := hz
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hderiv : DifferentiableOn ℂ (deriv Complex.Gamma) {z : ℂ | 0 < z.re} :=
    hdiff.deriv hopen
  have hGam_cont : ContinuousOn (fun z : ℂ => Complex.Gamma z) {z : ℂ | 0 < z.re} :=
    hdiff.continuousOn
  have hder_cont : ContinuousOn (fun z : ℂ => deriv Complex.Gamma z) {z : ℂ | 0 < z.re} :=
    hderiv.continuousOn
  rw [show Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z by
    funext z; exact Complex.digamma_def ▸ rfl]
  refine ContinuousOn.div hder_cont hGam_cont ?_
  intro z hz
  apply Complex.Gamma_ne_zero
  intro m hm
  have hre := congrArg Complex.re hm
  simp at hre
  have hzre : 0 < z.re := hz
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- Pointwise decomposition of the truncated `-ζ'/ζ` integral on `Re s = 2`. -/
lemma lineIntegralTrunc_eq_parts {g : ℝ → ℝ} (hg : EvenRealTest g) (T : ℝ) :
    lineIntegralTrunc g 2 T =
      (1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        ((1 : ℂ) / (2 + Complex.I * (t : ℂ)) +
          (1 : ℂ) / (2 + Complex.I * (t : ℂ) - 1)) * Phi g (2 + Complex.I * (t : ℂ)))
      + (1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        (-(1 / 2 : ℂ) * Complex.log (↑Real.pi) +
          (1 / 2 : ℂ) * Complex.digamma ((2 + Complex.I * (t : ℂ)) / 2)) *
            Phi g (2 + Complex.I * (t : ℂ)))
      - (1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        logDeriv xi (2 + Complex.I * (t : ℂ)) * Phi g (2 + Complex.I * (t : ℂ))) := by
  have hlin : Continuous (fun t : ℝ => (2 : ℂ) + Complex.I * (t : ℂ)) := by fun_prop
  have hΦ_cont : Continuous (fun t : ℝ => Phi g (2 + Complex.I * (t : ℂ))) :=
    (Phi_differentiable hg).continuous.comp hlin
  have hζ_cont : Continuous (fun t : ℝ => logDeriv riemannZeta (2 + Complex.I * (t : ℂ))) :=
    continuous_logDeriv_riemannZeta_line 2 (by norm_num)
  have hψ_cont : Continuous (fun t : ℝ => Complex.digamma ((2 + Complex.I * (t : ℂ)) / 2)) := by
    have hmaps : ∀ t : ℝ, ((2 + Complex.I * (t : ℂ)) / 2) ∈ {z : ℂ | 0 < z.re} := by
      intro t
      simp [Complex.add_re, Complex.mul_re]
    have hlin2 : Continuous (fun t : ℝ => (2 + Complex.I * (t : ℂ)) / 2) := by fun_prop
    exact continuousOn_digamma_re_pos.comp_continuous hlin2 (by intro t; exact hmaps t)
  -- continuity of xi's logDeriv on this line
  have hxi_ne : ∀ t : ℝ, xi (2 + Complex.I * (t : ℂ)) ≠ 0 := by
    intro t ht
    have hnt : NontrivialZero (2 + Complex.I * (t : ℂ)) := (xi_eq_zero_iff_nontrivialZero _).mp ht
    have := WeilZeroConv.nontrivialZero_re_lt_one hnt
    simp at this
  have hxi_der_cont : Continuous (fun t : ℝ => deriv xi (2 + Complex.I * (t : ℂ))) := by
    have hxi_diff : Differentiable ℂ xi := xi_differentiable
    have hcont : Continuous (deriv xi) := by
      have ha : AnalyticOnNhd ℂ xi Set.univ := fun z _ => xi_differentiable.analyticAt z
      have hd : AnalyticOnNhd ℂ (deriv xi) Set.univ := ha.deriv
      simpa using hd.continuous
    exact hcont.comp hlin
  have hxi_log_cont : Continuous (fun t : ℝ => logDeriv xi (2 + Complex.I * (t : ℂ))) := by
    unfold logDeriv
    exact hxi_der_cont.div (by
      have hcont : Continuous (fun t : ℝ => xi (2 + Complex.I * (t : ℂ))) :=
        xi_differentiable.continuous.comp hlin
      exact hcont) hxi_ne
  -- integrability of each piece
  let F1 : ℝ → ℂ := fun t => ((1 : ℂ) / (2 + Complex.I * (t : ℂ)) +
          (1 : ℂ) / (2 + Complex.I * (t : ℂ) - 1)) * Phi g (2 + Complex.I * (t : ℂ))
  let F2 : ℝ → ℂ := fun t => (-(1 / 2 : ℂ) * Complex.log (↑Real.pi) +
          (1 / 2 : ℂ) * Complex.digamma ((2 + Complex.I * (t : ℂ)) / 2)) *
            Phi g (2 + Complex.I * (t : ℂ))
  let F3 : ℝ → ℂ := fun t => logDeriv xi (2 + Complex.I * (t : ℂ)) * Phi g (2 + Complex.I * (t : ℂ))
  have hF1_cont : Continuous F1 := by
    refine Continuous.mul ?_ hΦ_cont
    refine Continuous.add ?_ ?_
    · refine Continuous.div continuous_const ?_ ?_
      · fun_prop
      · intro t h0
        have := congrArg Complex.re h0
        simp at this
    · refine Continuous.div continuous_const ?_ ?_
      · fun_prop
      · intro t h0
        have := congrArg Complex.re h0
        norm_num at this
  have hF2_cont : Continuous F2 := by
    refine Continuous.mul ?_ hΦ_cont
    exact (continuous_const.mul hψ_cont).const_add _
  have hF3_cont : Continuous F3 := hxi_log_cont.mul hΦ_cont
  have hconn : ∀ t : ℝ,
      (-logDeriv riemannZeta (2 + Complex.I * (t : ℂ))) * Phi g (2 + Complex.I * (t : ℂ))
        = F1 t + F2 t - F3 t := by
    intro t
    have hs : 1 < (2 + Complex.I * (t : ℂ)).re := by simp
    rw [neg_logDeriv_riemannZeta_eq hs]
    simp only [F1, F2, F3]
    ring
  have hint1 : IntervalIntegrable F1 volume (-T) T := hF1_cont.intervalIntegrable (-T) T
  have hint2 : IntervalIntegrable F2 volume (-T) T := hF2_cont.intervalIntegrable (-T) T
  have hint3 : IntervalIntegrable F3 volume (-T) T := hF3_cont.intervalIntegrable (-T) T
  have hint12 : IntervalIntegrable (fun t => F1 t + F2 t) volume (-T) T :=
    hF1_cont.add hF2_cont |>.intervalIntegrable (-T) T
  calc lineIntegralTrunc g 2 T
      = (1 / (2 * Real.pi)) * ∫ t in (-T)..T, (F1 t + F2 t - F3 t) := by
        simp only [lineIntegralTrunc]
        simp only [show ((2 : ℝ) : ℂ) = (2 : ℂ) from by norm_num]
        congr 1
        apply intervalIntegral.integral_congr
        intro t _
        exact hconn t
    _ = (1 / (2 * Real.pi)) * ((∫ t in (-T)..T, F1 t) + (∫ t in (-T)..T, F2 t) -
          ∫ t in (-T)..T, F3 t) := by
        rw [intervalIntegral.integral_sub hint12 hint3]
        rw [intervalIntegral.integral_add hint1 hint2]
    _ = (1 / (2 * Real.pi)) * (∫ t in (-T)..T,
          ((1 : ℂ) / (2 + Complex.I * (t : ℂ)) +
            (1 : ℂ) / (2 + Complex.I * (t : ℂ) - 1)) * Phi g (2 + Complex.I * (t : ℂ)))
        + (1 / (2 * Real.pi)) * (∫ t in (-T)..T,
          (-(1 / 2 : ℂ) * Complex.log (↑Real.pi) +
            (1 / 2 : ℂ) * Complex.digamma ((2 + Complex.I * (t : ℂ)) / 2)) *
              Phi g (2 + Complex.I * (t : ℂ)))
        - (1 / (2 * Real.pi)) * (∫ t in (-T)..T,
          logDeriv xi (2 + Complex.I * (t : ℂ)) * Phi g (2 + Complex.I * (t : ℂ))) := by
        simp only [F1, F2, F3]
        ring

end WeilHadamard

namespace WeilHadamard

open WeilEF WeilZeroConv

lemma tendsto_sum_zeroSet_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) (hZC : ZeroCountingBound) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop
      (𝓝 (∑' ρ : ℂ, if NontrivialZero ρ then Phi g ρ else 0)) := by
  have hf := summable_zero_Phi hg hZC
  have hsupp : ∀ ρ : ℂ, ¬ NontrivialZero ρ → (if NontrivialZero ρ then Phi g ρ else 0) = 0 := by
    intro ρ hρ; simp [hρ]
  have h := tendsto_sum_zeroSet_of_summable hf hsupp
  refine h.congr ?_
  intro T
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [if_pos (mem_zeroSet.mp hρ).2]

/-- **Hadamard-product reduction of Weil's explicit formula (3.1)**.

Assume:
* `hHad`: the Hadamard-product integral identity for `ξ'/ξ` (multiplicities included),
* `hMP`: Mellin–Perron at `Re s = 2`,
* `hE2`: the archimedean `t`-integral at `Re s = 2`,
* `hSimple`: simplicity of all nontrivial zeros (open conjecture),
* `hZC`: the Riemann–von Mangoldt zero counting bound (Target A).

Then Weil's explicit formula (3.1), `WeilEF.ExplicitFormula31`, holds. -/
theorem explicitFormula31_of_hadamard
    (hHad : HadamardIntegralIdentity)
    (hMP : MellinPerronAt2)
    (hE2 : ArchimedeanRe2Limit)
    (hSimple : AllNontrivialZerosSimple)
    (hZC : ZeroCountingBound) :
    WeilEF.ExplicitFormula31 := by
  intro g hg
  let TsumMult : ℂ := ∑' ρ : ℂ,
    if NontrivialZero ρ then (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ else 0
  let Tsum : ℂ := ∑' ρ : ℂ, if NontrivialZero ρ then Phi g ρ else 0
  have hTsum_eq : TsumMult = Tsum := by
    apply tsum_congr
    intro ρ
    by_cases h : NontrivialZero ρ
    · simp only [h, if_true]
      rw [hSimple ρ h]
      simp
    · simp [h]
  -- the three limits
  have hL1 : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := hMP g hg
  have hE1 := tendsto_E1 (g := g) hg
  have hE2' := hE2 g hg
  have hHad' := hHad g hg
  have hCombined : Tendsto (fun T : ℝ =>
      ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        ((1 : ℂ) / (2 + Complex.I * (t : ℂ)) +
          (1 : ℂ) / (2 + Complex.I * (t : ℂ) - 1)) * Phi g (2 + Complex.I * (t : ℂ))))
      + ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        (-(1 / 2 : ℂ) * Complex.log (↑Real.pi) +
          (1 / 2 : ℂ) * Complex.digamma ((2 + Complex.I * (t : ℂ)) / 2)) *
            Phi g (2 + Complex.I * (t : ℂ))))
      - ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        logDeriv xi (2 + Complex.I * (t : ℂ)) * Phi g (2 + Complex.I * (t : ℂ)))))
      atTop (𝓝 (Phi g 1 + (1 / 2 : ℂ) * (archIntegral g : ℂ) - (1 / 2 : ℂ) * TsumMult)) := by
    exact (hE1.add hE2').sub hHad'
  have hL2 : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop
      (𝓝 (Phi g 1 + (1 / 2 : ℂ) * (archIntegral g : ℂ) - (1 / 2 : ℂ) * TsumMult)) := by
    refine hCombined.congr ?_
    intro T
    exact (lineIntegralTrunc_eq_parts hg T).symm
  have heq : ((primeSumGen g / 2 : ℝ) : ℂ) =
      Phi g 1 + (1 / 2 : ℂ) * (archIntegral g : ℂ) - (1 / 2 : ℂ) * TsumMult :=
    tendsto_nhds_unique hL1 hL2
  -- replace the multiplicity-weighted sum by the distinct-zero sum
  rw [hTsum_eq] at heq
  have hlim_sum : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop (𝓝 Tsum) :=
    tendsto_sum_zeroSet_Phi hg hZC
  have hlim_zero : Tendsto (fun T : ℝ => zeroSide31 g T) atTop (𝓝 (2 * Phi g 1 - Tsum)) := by
    have h2 : Tendsto (fun T : ℝ => (2 : ℂ) * Phi g 1 - ∑ ρ ∈ zeroSet T, Phi g ρ)
        atTop (𝓝 ((2 : ℂ) * Phi g 1 - Tsum)) :=
      tendsto_const_nhds.sub hlim_sum
    refine h2.congr ?_
    intro T
    simp only [zeroSide31]
    rw [Phi_one_eq_Phi_zero g hg.even]
    ring
  have hval : 2 * Phi g 1 - Tsum = ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
    have h := congrArg (fun z : ℂ => 2 * z) heq
    have hp : ((2 : ℂ) * ((primeSumGen g / 2 : ℝ) : ℂ)) = (primeSumGen g : ℂ) := by
      push_cast; ring
    rw [hp] at h
    have h' : (primeSumGen g : ℂ) = 2 * Phi g 1 + (archIntegral g : ℂ) - Tsum := by
      calc (primeSumGen g : ℂ)
          = 2 * (Phi g 1 + (1 / 2 : ℂ) * (archIntegral g : ℂ) - (1 / 2 : ℂ) * Tsum) := h
        _ = 2 * Phi g 1 + (archIntegral g : ℂ) - Tsum := by ring
    push_cast
    rw [h']
    ring
  have hlim_target : Tendsto (fun T : ℝ => zeroSide31 g T) atTop
      (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ)) := by
    rw [← hval]
    exact hlim_zero
  exact hlim_target

end WeilHadamard
