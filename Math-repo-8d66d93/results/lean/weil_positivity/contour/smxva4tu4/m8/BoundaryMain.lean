import BoundaryLimit

open MeasureTheory Complex Real Filter
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilCSM
open WeilEF WeilContour WeilCritLineRe

/-- Continuity of `Glit g T` off the finite set of critical-line zeros. -/
lemma continuousAt_Glit_off {g : ℝ → ℝ} (hg : EvenRealTest g) {T : ℝ} {z : ℂ}
    (hzC : z ∉ critZeros T) (hζ : riemannZeta z ≠ 0) (hz1 : z ≠ 1) :
    ContinuousAt (Glit g T) z := by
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
  have hF : ContinuousAt (Flit g) z := hlog.mul hΦ
  have hsum : ContinuousAt (fun s => ∑ ρ ∈ critZeros T,
      (zeroMult ρ * Phi g ρ) / (s - ρ)) z :=
    continuousAt_finset_sum_div (critZeros T) (fun ρ => zeroMult ρ * Phi g ρ)
      (fun ρ hρ h => hzC (h ▸ hρ))
  exact hF.add hsum

/-- Explicit value of `∫_{-T}^T dt / (ε + i(t - γ))` for `ε > 0`. -/
lemma integral_inv_affine_eq (γ T ε : ℝ) (hε : 0 < ε) :
    ∫ t in (-T)..T, (1 : ℂ) / ((ε : ℂ) + Complex.I * ((t - γ : ℝ) : ℂ))
      = -Complex.I * (Complex.log ((ε : ℂ) + Complex.I * ((T - γ : ℝ) : ℂ)) -
          Complex.log ((ε : ℂ) + Complex.I * ((-T - γ : ℝ) : ℂ))) := by
  have hslit : ∀ t : ℝ, ((ε : ℂ) + Complex.I * ((t - γ : ℝ) : ℂ)) ∈ Complex.slitPlane := by
    intro t
    rw [Complex.mem_slitPlane_iff]
    left
    simp [hε]
  have hderiv : ∀ t ∈ Set.uIcc (-T) T,
      HasDerivAt (fun t : ℝ =>
          -Complex.I * Complex.log ((ε : ℂ) + Complex.I * ((t - γ : ℝ) : ℂ)))
        ((1 : ℂ) / ((ε : ℂ) + Complex.I * ((t - γ : ℝ) : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (t - γ : ℝ)) 1 t := by
      simpa using (hasDerivAt_id t).sub_const γ
    have h2 : HasDerivAt (fun t : ℝ => ((t - γ : ℝ) : ℂ)) (1 : ℂ) t := by
      simpa using h1.ofReal_comp
    have h3 : HasDerivAt (fun t : ℝ => Complex.I * ((t - γ : ℝ) : ℂ)) (Complex.I * 1) t :=
      h2.const_mul Complex.I
    have hlin : HasDerivAt (fun t : ℝ => (ε : ℂ) + Complex.I * ((t - γ : ℝ) : ℂ))
        Complex.I t := by
      have h4 := (hasDerivAt_const t (ε : ℂ)).add h3
      have hderiv : (0 : ℂ) + Complex.I * 1 = Complex.I := by ring
      rw [hderiv] at h4
      exact h4
    have hlog := (Complex.hasDerivAt_log (hslit t)).comp t hlin
    have hfinal := hlog.const_mul (-Complex.I)
    have hderiv_eq : (-Complex.I) * (((ε : ℂ) + Complex.I * ((t - γ : ℝ) : ℂ))⁻¹ * Complex.I)
        = (1 : ℂ) / ((ε : ℂ) + Complex.I * ((t - γ : ℝ) : ℂ)) := by
      rw [div_eq_mul_inv]
      have hEq : (-Complex.I) * (((ε : ℂ) + Complex.I * ((t - γ : ℝ) : ℂ))⁻¹ * Complex.I)
          = ((-Complex.I) * Complex.I) * (((ε : ℂ) + Complex.I * ((t - γ : ℝ) : ℂ))⁻¹) := by
        ring
      rw [hEq]
      have hIsq : (-Complex.I) * Complex.I = 1 := by
        rw [neg_mul, Complex.I_mul_I]; norm_num
      rw [hIsq, one_mul]
    exact hderiv_eq ▸ hfinal
  have hint : IntervalIntegrable
      (fun t : ℝ => (1 : ℂ) / ((ε : ℂ) + Complex.I * ((t - γ : ℝ) : ℂ))) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    intro t _
    exact ContinuousAt.continuousWithinAt (by
      refine ContinuousAt.div continuousAt_const ?_ ?_
      · fun_prop
      · exact fun h => Complex.slitPlane_ne_zero (hslit t) h)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Limit of the elementary critical-line kernel as `ε → 0+`. -/
lemma tendsto_integral_inv_affine (γ T : ℝ) (hγ : |γ| < T) :
    Tendsto (fun ε : ℝ => ∫ t in (-T)..T,
        (1 : ℂ) / ((ε : ℂ) + Complex.I * ((t - γ : ℝ) : ℂ)))
      (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ) -
        Complex.I * (((Real.log (T - γ) - Real.log (T + γ)) : ℝ) : ℂ))) := by
  have hγ' := abs_lt.mp hγ
  have hTm : 0 < T - γ := by linarith
  have hTp : 0 < T + γ := by linarith
  have hslit1 : Complex.I * ((T - γ : ℝ) : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp [Complex.mul_im, hTm.ne']
  have hslit2 : Complex.I * ((-T - γ : ℝ) : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp [Complex.mul_im, show -T - γ ≠ 0 by linarith]
  have hlim1 : Tendsto (fun ε : ℝ => (ε : ℂ) + Complex.I * ((T - γ : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.I * ((T - γ : ℝ) : ℂ))) := by
    have hcont : Continuous (fun ε : ℝ => (ε : ℂ) + Complex.I * ((T - γ : ℝ) : ℂ)) := by
      fun_prop
    simpa using (hcont.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun ε : ℝ => (ε : ℂ) + Complex.I * ((-T - γ : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.I * ((-T - γ : ℝ) : ℂ))) := by
    have hcont : Continuous (fun ε : ℝ => (ε : ℂ) + Complex.I * ((-T - γ : ℝ) : ℂ)) := by
      fun_prop
    simpa using (hcont.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlog1 := hlim1.clog hslit1
  have hlog2 := hlim2.clog hslit2
  have hlim : Tendsto (fun ε : ℝ => -Complex.I *
      (Complex.log ((ε : ℂ) + Complex.I * ((T - γ : ℝ) : ℂ)) -
        Complex.log ((ε : ℂ) + Complex.I * ((-T - γ : ℝ) : ℂ))))
      (𝓝[>] 0)
      (𝓝 (-Complex.I * (Complex.log (Complex.I * ((T - γ : ℝ) : ℂ)) -
        Complex.log (Complex.I * ((-T - γ : ℝ) : ℂ))))) :=
    (hlog1.sub hlog2).const_mul (-Complex.I)
  -- evaluate the logarithm values
  have hlog1val : Complex.log (Complex.I * ((T - γ : ℝ) : ℂ)) =
      ((Real.log (T - γ) : ℝ) : ℂ) + Real.pi / 2 * Complex.I := by
    have hne : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [mul_comm Complex.I, Complex.log_ofReal_mul hTm hne, Complex.log_I]
  have hlog2val : Complex.log (Complex.I * ((-T - γ : ℝ) : ℂ)) =
      ((Real.log (T + γ) : ℝ) : ℂ) - Real.pi / 2 * Complex.I := by
    have h1 : Complex.I * ((-T - γ : ℝ) : ℂ) = ((T + γ : ℝ) : ℂ) * (-Complex.I) := by
      apply Complex.ext <;> simp <;> ring
    rw [h1, Complex.log_ofReal_mul hTp (neg_ne_zero.mpr Complex.I_ne_zero),
      Complex.log_neg_I]
    ring
  have hval : -Complex.I * (Complex.log (Complex.I * ((T - γ : ℝ) : ℂ)) -
      Complex.log (Complex.I * ((-T - γ : ℝ) : ℂ))) =
      (Real.pi : ℂ) - Complex.I * (((Real.log (T - γ) - Real.log (T + γ)) : ℝ) : ℂ) := by
    rw [hlog1val, hlog2val]
    push_cast
    have hIsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(Real.pi : ℂ)) * hIsq
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_inv_affine_eq γ T ε hε).symm

/-- A zero of `ζ` in the closed rectangle `[1/2, 1/2 + η/4] × [-T, T]` (with the gap
conditions) lies in `critZeros T`. -/
lemma zero_mem_critZeros {T η δ : ℝ} (hT : 0 < T) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hηgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => |ρ.im| ≤ T + 1),
      ρ.re ≠ 1 / 2 → η ≤ |ρ.re - 1 / 2|)
    (hδgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => T ≤ |ρ.im| ∧ |ρ.im| ≤ T + 1),
      T + δ ≤ |ρ.im|)
    {z : ℂ} (hz1 : 1 / 2 ≤ z.re) (hz2 : z.re ≤ 1 / 2 + η / 4) (hz3 : |z.im| ≤ T)
    (hζ : riemannZeta z = 0) : z ∈ critZeros T := by
  have hre : z.re = 1 / 2 := by
    apply zeta_zero_re_eq_half_of_gap hη0 hη1 hηgap hζ
    · rw [abs_le]
      have h3 := abs_le.mp hz3
      exact ⟨by linarith, by linarith⟩
    · rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  have him : |z.im| < T := by
    apply zeta_zero_im_lt hT hδ0 hδ1 hδgap hζ
    rw [abs_lt]
    have h3 := abs_le.mp hz3
    exact ⟨by linarith, by linarith⟩
  rw [mem_critZeros]
  refine ⟨?_, hre⟩
  rw [mem_stripSet]
  refine ⟨le_of_lt him, ?_⟩
  exact ZetaZeroStructure.nontrivialZero_iff.mpr ⟨hζ, by linarith, by linarith⟩

/-- Conjugation symmetry of the residue coefficient on the critical line. -/
lemma critZeros_conj_coeff {g : ℝ → ℝ} (hg : EvenRealTest g) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ critZeros T) :
    zeroMult (starRingEnd ℂ ρ) * Phi g (starRingEnd ℂ ρ) = zeroMult ρ * Phi g ρ := by
  have hρ' := mem_critZeros.mp hρ
  have hnt : NontrivialZero ρ := (mem_stripSet.mp hρ'.1).2
  have hconj : starRingEnd ℂ ρ = 1 - ρ := by
    apply Complex.ext
    · simp [Complex.sub_re, hρ'.2]; norm_num
    · simp [Complex.sub_im]
  rw [hconj]
  have hmul : zeroMult (1 - ρ) = zeroMult ρ := by
    unfold zeroMult
    rw [analyticOrderNatAt_riemannZeta_one_sub hnt]
  rw [hmul, Phi_one_sub g hg.even ρ]

lemma Ioo_mem_nhdsGT {a b : ℝ} (hab : a < b) : Set.Ioo a b ∈ 𝓝[>] a := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Set.Iio b, isOpen_Iio.mem_nhds hab, ?_⟩
  intro x hx
  exact ⟨hx.2, hx.1⟩

/-- Pointwise convergence of `Glit g T (a + i t)` to `Glim g T t` as `a ↓ 1/2`, away from
the critical-line zero ordinates. -/
lemma tendsto_Glit_half {g : ℝ → ℝ} (hg : EvenRealTest g) {T η δ : ℝ} (hT : 0 < T)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hηgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => |ρ.im| ≤ T + 1),
      ρ.re ≠ 1 / 2 → η ≤ |ρ.re - 1 / 2|)
    (hδgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => T ≤ |ρ.im| ∧ |ρ.im| ≤ T + 1),
      T + δ ≤ |ρ.im|)
    {t : ℝ} (ht : t ∈ Set.Ioc (-T) T)
    (hS : t ∉ ((critZeros T).image (fun ρ => ρ.im) : Set ℝ)) :
    Tendsto (fun a : ℝ => Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (1 / 2)) (𝓝 (Glim g T t)) := by
  have htz : |t| ≤ T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hz0 : ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) ∉ critZeros T := by
    intro hmem
    exact hS (Finset.mem_image.mpr ⟨_, hmem, by simp⟩)
  have hζ0 : riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    intro h0
    exact hz0 (zero_mem_critZeros hT hη0 hη1 hδ0 hδ1 hηgap hδgap
      (by simp) (by simp; linarith) (by simpa using htz) h0)
  have hz1 : ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hcont : ContinuousAt (Glit g T) ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) :=
    continuousAt_Glit_off hg hz0 hζ0 hz1
  have haff : Continuous (fun a : ℝ => (a : ℂ) + Complex.I * (t : ℂ)) := by fun_prop
  have hcomp : Tendsto (fun a : ℝ => Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (1 / 2)) (𝓝 (Glit g T ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) := by
    have hpt : Tendsto (fun a : ℝ => (a : ℂ) + Complex.I * (t : ℂ))
        (𝓝[>] (1 / 2)) (𝓝 ((1 / 2 : ℂ) + Complex.I * (t : ℂ))) := by
      have h := (haff.continuousAt (x := (1 / 2 : ℝ))).tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    exact hcont.tendsto.comp hpt
  have hGlim : Glim g T t = Glit g T ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) := by
    have hnot : ¬ ∃ ρ ∈ critZeros T, ρ.im = t := by
      rintro ⟨ρ, hρ, hγ⟩
      exact hS (Finset.mem_image.mpr ⟨ρ, hρ, hγ⟩)
    rw [Glim, if_neg hnot, Glit]
  rwa [hGlim]

/-- Dominated convergence: `∫_{-T}^T Glit g T (a + i t) dt → ∫_{-T}^T Glim g T t dt`
as `a ↓ 1/2`. -/
lemma tendsto_integral_Glit {g : ℝ → ℝ} (hg : EvenRealTest g) {T η δ : ℝ} (hT : 0 < T)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hηgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => |ρ.im| ≤ T + 1),
      ρ.re ≠ 1 / 2 → η ≤ |ρ.re - 1 / 2|)
    (hδgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => T ≤ |ρ.im| ∧ |ρ.im| ≤ T + 1),
      T + δ ≤ |ρ.im|)
    (hgood : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T) :
    Tendsto (fun a : ℝ => ∫ t in (-T)..T, Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (1 / 2)) (𝓝 (∫ t in (-T)..T, Glim g T t)) := by
  obtain ⟨M, hMnn, hM⟩ := exists_bound_Glit hg hT hη0 hη1 hδ0 hδ1 hηgap hδgap hgood
  have hη4 : (0 : ℝ) < η / 4 := by positivity
  have hF_meas : ∀ᶠ a : ℝ in 𝓝[>] (1 / 2),
      AEStronglyMeasurable (fun t : ℝ => Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
        (volume.restrict (Set.uIoc (-T) T)) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (1/2 : ℝ) < 1/2 + η/4)] with a ha
    have hcont : ContinuousOn (fun t : ℝ => Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
        (Set.uIoc (-T) T) := by
      intro t ht
      have ht' : t ∈ Set.Ioc (-T) T := by rwa [Set.uIoc_of_le (by linarith : (-T : ℝ) ≤ T)] at ht
      have htz : |t| ≤ T := abs_le.mpr ⟨by linarith [ht'.1], ht'.2⟩
      have hzC : ((a : ℂ) + Complex.I * (t : ℂ)) ∉ critZeros T := by
        intro hmem
        have := (mem_critZeros.mp hmem).2
        simp at this
        linarith [ha.1]
      have hζ : riemannZeta ((a : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
        intro h0
        exact hzC (zero_mem_critZeros hT hη0 hη1 hδ0 hδ1 hηgap hδgap
          (by simp; linarith [ha.1]) (by simp; linarith [ha.2]) (by simpa using htz) h0)
      have hz1 : ((a : ℂ) + Complex.I * (t : ℂ)) ≠ 1 := by
        intro h
        have h1 := congrArg Complex.re h
        simp at h1
        linarith [ha.2]
      have hca : ContinuousAt (fun t : ℝ => (a : ℂ) + Complex.I * (t : ℂ)) t := by fun_prop
      have hcomp : ContinuousAt (fun t : ℝ => Glit g T ((a : ℂ) + Complex.I * (t : ℂ))) t :=
        ContinuousAt.comp (g := Glit g T)
          (f := fun t : ℝ => (a : ℂ) + Complex.I * (t : ℂ))
          (continuousAt_Glit_off hg hzC hζ hz1) hca
      exact hcomp.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᶠ a : ℝ in 𝓝[>] (1 / 2), ∀ᵐ t ∂volume, t ∈ Set.uIoc (-T) T →
      ‖Glit g T ((a : ℂ) + Complex.I * (t : ℂ))‖ ≤ M := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (1/2 : ℝ) < 1/2 + η/4)] with a ha
    refine .of_forall (fun t ht => ?_)
    have ht' : t ∈ Set.Ioc (-T) T := by rwa [Set.uIoc_of_le (by linarith : (-T : ℝ) ≤ T)] at ht
    have htz : |t| ≤ T := abs_le.mpr ⟨by linarith [ht'.1], ht'.2⟩
    exact hM ((a : ℂ) + Complex.I * (t : ℂ)) (by simp; linarith [ha.1])
      (by simp; linarith [ha.2]) (by simpa using htz)
  have h_cont : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-T) T →
      ContinuousWithinAt (fun a : ℝ => Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
        (Set.Ioi (1 / 2)) (1 / 2) := by
    have hSfin : volume (((critZeros T).image (fun ρ => ρ.im)) : Set ℝ) = 0 :=
      (Finset.finite_toSet _).measure_zero volume
    have hae : (((critZeros T).image (fun ρ => ρ.im)) : Set ℝ)ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr hSfin
    filter_upwards [hae] with t ht htu
    have ht' : t ∈ Set.Ioc (-T) T := by rwa [Set.uIoc_of_le (by linarith : (-T : ℝ) ≤ T)] at htu
    have hGlim : Glim g T t = Glit g T ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) := by
      have hnot : ¬ ∃ ρ ∈ critZeros T, ρ.im = t := by
        rintro ⟨ρ, hρ, hγ⟩
        exact ht (Finset.mem_image.mpr ⟨ρ, hρ, hγ⟩)
      rw [Glim, if_neg hnot, Glit]
    have hh := tendsto_Glit_half hg hT hη0 hη1 hδ0 hδ1 hηgap hδgap ht' ht
    rw [hGlim] at hh
    simpa [ContinuousWithinAt] using hh
  have h := intervalIntegral.continuousWithinAt_of_dominated_interval (μ := volume)
    (F := fun (a : ℝ) (t : ℝ) => Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
    (x₀ := (1 / 2 : ℝ)) (bound := fun _ : ℝ => M) (s := Set.Ioi (1 / 2 : ℝ))
    (a := -T) (b := T) hF_meas h_bound intervalIntegrable_const h_cont
  have hSfin : volume (((critZeros T).image (fun ρ => ρ.im)) : Set ℝ) = 0 :=
    (Finset.finite_toSet _).measure_zero volume
  have hae : (((critZeros T).image (fun ρ => ρ.im)) : Set ℝ)ᶜ ∈ ae volume :=
    compl_mem_ae_iff.mpr hSfin
  have hint_eq : ∫ t in (-T)..T, Glim g T t =
      ∫ t in (-T)..T, Glit g T ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with t ht
    have hnot : ¬ ∃ ρ ∈ critZeros T, ρ.im = t := by
      rintro ⟨ρ, hρ, hγ⟩
      exact ht (Finset.mem_image.mpr ⟨ρ, hρ, hγ⟩)
    rw [Glim, if_neg hnot, Glit]
    intro _
    rfl
  simpa [ContinuousWithinAt, hint_eq] using h

/-- Measurability of `Glim`. -/
lemma aestronglyMeasurable_Glim {g : ℝ → ℝ} (hg : EvenRealTest g) (T : ℝ) :
    AEStronglyMeasurable (Glim g T) volume := by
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
  have hFlit : Measurable (Flit g) := hlog.mul hΦ
  have hform : Measurable (fun t : ℝ => Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) +
      ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) /
        (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - ρ)) := by
    have hφ : Measurable (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) := by fun_prop
    refine (hFlit.comp hφ).add ?_
    refine Finset.measurable_sum _ ?_
    intro ρ hρ
    exact measurable_const.div (hφ.sub measurable_const)
  have hSfin : volume (((critZeros T).image (fun ρ => ρ.im)) : Set ℝ) = 0 :=
    (Finset.finite_toSet _).measure_zero volume
  have hae : (((critZeros T).image (fun ρ => ρ.im)) : Set ℝ)ᶜ ∈ ae volume :=
    compl_mem_ae_iff.mpr hSfin
  refine hform.aestronglyMeasurable.congr ?_
  filter_upwards [hae] with t ht
  have hnot : ¬ ∃ ρ ∈ critZeros T, ρ.im = t := by
    rintro ⟨ρ, hρ, hγ⟩
    exact ht (Finset.mem_image.mpr ⟨ρ, hρ, hγ⟩)
  simp only [Glim, if_neg hnot, Glit]

/-- Pointwise bound of `Glim` on `[-T, T]`. -/
lemma norm_Glim_le {g : ℝ → ℝ} (hg : EvenRealTest g) {T η δ : ℝ} (hT : 0 < T)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hηgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => |ρ.im| ≤ T + 1),
      ρ.re ≠ 1 / 2 → η ≤ |ρ.re - 1 / 2|)
    (hδgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => T ≤ |ρ.im| ∧ |ρ.im| ≤ T + 1),
      T + δ ≤ |ρ.im|) (hgood : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T)
    {M : ℝ} (hMnn : 0 ≤ M)
    (hM : ∀ z : ℂ, 1 / 2 < z.re → z.re ≤ 1 / 2 + η / 4 → |z.im| ≤ T → ‖Glit g T z‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Ioc (-T) T) : ‖Glim g T t‖ ≤ M := by
  have htz : |t| ≤ T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  by_cases h : ∃ ρ ∈ critZeros T, ρ.im = t
  · rw [Glim, if_pos h]
    simpa using hMnn
  · rw [Glim, if_neg h]
    have hS : t ∉ ((critZeros T).image (fun ρ => ρ.im) : Set ℝ) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨ρ, hρ, hγ⟩
      exact h ⟨ρ, hρ, hγ⟩
    have hpt := tendsto_Glit_half hg hT hη0 hη1 hδ0 hδ1 hηgap hδgap ht hS
    have hnorm : Tendsto (fun a : ℝ => ‖Glit g T ((a : ℂ) + Complex.I * (t : ℂ))‖)
        (𝓝[>] (1 / 2)) (𝓝 ‖Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) +
          ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) /
            (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - ρ)‖) := by
      have hEq : Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) +
          ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) /
            (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - ρ) = Glim g T t := by
        rw [Glim, if_neg h]
      rw [hEq]
      exact hpt.norm
    have hev : ∀ᶠ a : ℝ in 𝓝[>] (1 / 2),
        ‖Glit g T ((a : ℂ) + Complex.I * (t : ℂ))‖ ≤ M := by
      filter_upwards [Ioo_mem_nhdsGT (by linarith : (1/2 : ℝ) < 1/2 + η/4)] with a ha
      exact hM _ (by simp; linarith [ha.1]) (by simp; linarith [ha.2]) (by simpa using htz)
    exact le_of_tendsto hnorm hev

/-- Conjugation symmetry of the critical-line sum. -/
lemma sum_crit_conj {g : ℝ → ℝ} (hg : EvenRealTest g) {T : ℝ} (z : ℂ)
    (hz : ∀ ρ ∈ critZeros T, z ≠ ρ) :
    ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) / (starRingEnd ℂ z - ρ)
      = starRingEnd ℂ (∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) / (z - ρ)) := by
  rw [map_sum]
  refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
  · intro ρ hρ
    exact critZeros_conj hρ
  · intro a _ b _ hab
    have := congrArg (starRingEnd ℂ) hab
    simpa using this
  · intro b hb
    refine ⟨starRingEnd ℂ b, critZeros_conj hb, ?_⟩
    simp
  · intro ρ hρ
    have hρC := critZeros_conj hρ
    have hcim : (zeroMult (starRingEnd ℂ ρ) * Phi g (starRingEnd ℂ ρ)).im = 0 :=
      zeroMult_Phi_im_eq_zero hg (mem_critZeros.mp hρC).2
    have hcc : starRingEnd ℂ (zeroMult (starRingEnd ℂ ρ) * Phi g (starRingEnd ℂ ρ)) =
        zeroMult (starRingEnd ℂ ρ) * Phi g (starRingEnd ℂ ρ) :=
      Complex.conj_eq_iff_im.mpr hcim
    have hcoeff := critZeros_conj_coeff hg hρ
    rw [map_div₀, hcc, map_sub, Complex.conj_conj, hcoeff]

/-- Conjugation symmetry of the limiting profile on the critical line. -/
lemma Glim_conj {g : ℝ → ℝ} (hg : EvenRealTest g) {T η δ : ℝ} (hT : 0 < T)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hηgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => |ρ.im| ≤ T + 1),
      ρ.re ≠ 1 / 2 → η ≤ |ρ.re - 1 / 2|)
    (hδgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => T ≤ |ρ.im| ∧ |ρ.im| ≤ T + 1),
      T + δ ≤ |ρ.im|)
    {t : ℝ} (ht : |t| ≤ T)
    (hS : t ∉ ((critZeros T).image (fun ρ => ρ.im) : Set ℝ))
    (hS' : -t ∉ ((critZeros T).image (fun ρ => ρ.im) : Set ℝ)) :
    Glim g T (-t) = starRingEnd ℂ (Glim g T t) := by
  set z : ℂ := (1 / 2 : ℂ) + Complex.I * (t : ℂ) with hzdef
  have hzc : starRingEnd ℂ z = (1 / 2 : ℂ) + Complex.I * ((-t : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [z]
    · simp [z]
  have hnot : ¬ ∃ ρ ∈ critZeros T, ρ.im = t := by
    rintro ⟨ρ, hρ, hγ⟩
    exact hS (Finset.mem_image.mpr ⟨ρ, hρ, hγ⟩)
  have hnot' : ¬ ∃ ρ ∈ critZeros T, ρ.im = -t := by
    rintro ⟨ρ, hρ, hγ⟩
    exact hS' (Finset.mem_image.mpr ⟨ρ, hρ, hγ⟩)
  have hznt : ∀ ρ ∈ critZeros T, z ≠ ρ := by
    intro ρ hρ hEq
    exact hnot ⟨ρ, hρ, by rw [← hEq]; simp [z]⟩
  have hζ : riemannZeta z ≠ 0 := by
    intro h0
    have hmem : z ∈ critZeros T := by
      apply zero_mem_critZeros hT hη0 hη1 hδ0 hδ1 hηgap hδgap
      · simp [z]
      · simp [z]; linarith
      · simpa [z] using ht
      · exact h0
    exact hnot ⟨z, hmem, by simp [z]⟩
  have hzc' : (1 / 2 : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = starRingEnd ℂ z := hzc.symm
  rw [Glim, if_neg hnot', Glim, if_neg hnot, hzc']
  have hFlit : Flit g (starRingEnd ℂ z) = starRingEnd ℂ (Flit g z) := by
    unfold Flit
    rw [logDeriv_riemannZeta_conj hζ, ← Phi_conj]
    simp only [map_neg, map_mul]
  rw [hFlit]
  have hsum := sum_crit_conj hg z hznt
  rw [hsum, map_add]

/-- Evaluation of the limiting critical-line integral: `∫_{-T}^T Glim = 2π critLineRePartial`. -/
lemma integral_Glim_eq {g : ℝ → ℝ} (hg : EvenRealTest g) {T η δ : ℝ} (hT : 0 < T)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hηgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => |ρ.im| ≤ T + 1),
      ρ.re ≠ 1 / 2 → η ≤ |ρ.re - 1 / 2|)
    (hδgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => T ≤ |ρ.im| ∧ |ρ.im| ≤ T + 1),
      T + δ ≤ |ρ.im|) (hgood : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T) :
    ∫ t in (-T)..T, Glim g T t = ((2 * Real.pi * critLineRePartial g T : ℝ) : ℂ) := by
  obtain ⟨M, hMnn, hM⟩ := exists_bound_Glit hg hT hη0 hη1 hδ0 hδ1 hηgap hδgap hgood
  have hAES : AEStronglyMeasurable (Glim g T) volume := aestronglyMeasurable_Glim hg T
  have huIoc : Set.uIoc (-T) T = Set.Ioc (-T) T := by
    rw [Set.uIoc_of_le (by linarith : (-T : ℝ) ≤ T)]
  have hint : IntervalIntegrable (Glim g T) volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (-T : ℝ) ≤ T)]
    refine Integrable.mono' (g := fun _ : ℝ => M) (integrable_const M) hAES.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact norm_Glim_le hg hT hη0 hη1 hδ0 hδ1 hηgap hδgap hgood hMnn hM ht
  have hSfin : volume (((critZeros T).image (fun ρ => ρ.im)) : Set ℝ) = 0 :=
    (Finset.finite_toSet _).measure_zero volume
  have hae : (((critZeros T).image (fun ρ => ρ.im)) : Set ℝ)ᶜ ∈ ae volume :=
    compl_mem_ae_iff.mpr hSfin
  -- real part
  have hre_int : ∫ t in (-T)..T, (Glim g T t).re =
      ∫ t in (-T)..T, (Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with t ht _
    have hnot : ¬ ∃ ρ ∈ critZeros T, ρ.im = t := by
      rintro ⟨ρ, hρ, hγ⟩
      exact ht (Finset.mem_image.mpr ⟨ρ, hρ, hγ⟩)
    rw [Glim, if_neg hnot]
    have hsumre : (∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) /
        (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - ρ)).re = 0 := by
      have hmap : Complex.reCLM (∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) /
          (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - ρ)) =
          ∑ ρ ∈ critZeros T, Complex.reCLM ((zeroMult ρ * Phi g ρ) /
            (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - ρ)) :=
        map_sum Complex.reCLM _ (critZeros T)
      change Complex.reCLM (∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) /
          (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - ρ)) = 0
      rw [hmap]
      apply Finset.sum_eq_zero
      intro ρ hρ
      exact (crit_term_re_im hg (mem_critZeros.mp hρ).2
        (fun h => hnot ⟨ρ, hρ, h.symm⟩)).1
    simp only [Complex.add_re, hsumre, add_zero]
  -- imaginary part
  have him_int : ∫ t in (-T)..T, (Glim g T t).im = 0 := by
    have hodd : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-T) T →
        (Glim g T (-t)).im = -(Glim g T t).im := by
      filter_upwards [hae] with t ht htu
      have ht' : t ∈ Set.Ioc (-T) T := by rwa [huIoc] at htu
      have htz : |t| ≤ T := abs_le.mpr ⟨by linarith [ht'.1], ht'.2⟩
      have hS : t ∉ ((critZeros T).image (fun ρ => ρ.im) : Set ℝ) := ht
      have hS' : -t ∉ ((critZeros T).image (fun ρ => ρ.im) : Set ℝ) := by
        intro hmem
        apply ht
        rcases Finset.mem_image.mp hmem with ⟨ρ, hρ, hγ⟩
        exact Finset.mem_image.mpr ⟨starRingEnd ℂ ρ, critZeros_conj hρ, by
          simp [Complex.conj_im, hγ]⟩
      rw [Glim_conj hg hT hη0 hη1 hδ0 hδ1 hηgap hδgap htz hS hS']
      simp
    have h1 : ∫ t in (-T)..T, (Glim g T (-t)).im = ∫ t in (-T)..T, (Glim g T t).im := by
      have := intervalIntegral.integral_comp_neg (f := fun t : ℝ => (Glim g T t).im) (a := -T) (b := T)
      simpa using this
    have h2 : ∫ t in (-T)..T, (Glim g T (-t)).im = -∫ t in (-T)..T, (Glim g T t).im := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hodd] with t ht
      exact ht
    linarith
  -- split the complex integral
  have hsplit : ∫ t in (-T)..T, Glim g T t =
      (((∫ t in (-T)..T, (Glim g T t).re) : ℝ) : ℂ) +
        Complex.I * (((∫ t in (-T)..T, (Glim g T t).im) : ℝ) : ℂ) := by
    have hre := (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    have him := (Complex.imCLM.intervalIntegral_comp_comm hint).symm
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, zero_add, sub_zero]
      simpa [Complex.reCLM_apply] using hre
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, zero_add, zero_mul]
      simpa [Complex.imCLM_apply] using him
  rw [hsplit, hre_int, him_int]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  have hcrit : critLineRePartial g T =
      (1 / (2 * Real.pi)) * ∫ t in (-T)..T, (Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re := rfl
  rw [hcrit]
  congr 1
  field_simp [Real.pi_ne_zero]

end WeilCSM
