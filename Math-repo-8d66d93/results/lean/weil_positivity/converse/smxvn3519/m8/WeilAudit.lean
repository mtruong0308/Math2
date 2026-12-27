import Summability
import TargetA

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilEF

/-! ## The absolutely convergent full zero sum -/

/-- The full zero sum `Q(f) = ∑_ρ Φ_f(ρ)^2` over all nontrivial zeros, understood as an
absolutely convergent series over `ℂ` (the summand is `0` away from the zeros). -/
noncomputable def Qfull (f : ℝ → ℝ) : ℂ :=
  ∑' ρ : ℂ, if NontrivialZero ρ then (Phi f ρ) ^ 2 else 0

/-- For every even real test function, the full zero sum is absolutely summable. -/
theorem summable_Qfull {f : ℝ → ℝ} (hf : EvenRealTest f) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then (Phi f ρ) ^ 2 else 0) := by
  have hg : EvenRealTest (convSelf f) := convSelf_evenRealTest hf
  have h := WeilHadamard.summable_zero_Phi hg TargetA.zeroCountingBound
  refine h.congr ?_
  intro ρ
  by_cases hρ : NontrivialZero ρ
  · simp [hρ, Phi_convSelf hf ρ]
  · simp [hρ]

/-- The truncated zero sums `Q_T(f)` converge to the full zero sum `Qfull f`. -/
theorem tendsto_Qtrunc_Qfull {f : ℝ → ℝ} (hf : EvenRealTest f) :
    Tendsto (fun T : ℝ => Qtrunc f T) atTop (𝓝 (Qfull f)) := by
  have hg : EvenRealTest (convSelf f) := convSelf_evenRealTest hf
  have hsum := WeilHadamard.summable_zero_Phi hg TargetA.zeroCountingBound
  have h := WeilHadamard.tendsto_sum_zeroSet_of_summable hsum (f := fun ρ : ℂ =>
      if NontrivialZero ρ then Phi (convSelf f) ρ else 0) ?_
  · have htsum : (∑' ρ : ℂ, if NontrivialZero ρ then Phi (convSelf f) ρ else 0) =
        Qfull f := by
      unfold Qfull
      congr 1 with ρ
      by_cases hρ : NontrivialZero ρ
      · simp [hρ, Phi_convSelf hf ρ]
      · simp [hρ]
    rw [htsum] at h
    refine h.congr ?_
    intro T
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    rw [Phi_convSelf hf ρ]
    simp [(mem_zeroSet.mp hρ).2]
  · intro ρ hρ
    simp [hρ]

/-- The symmetric limit of the real parts is the real part of the full zero sum. -/
theorem isWeilLimit_Qfull {f : ℝ → ℝ} (hf : EvenRealTest f) :
    IsWeilLimit f (Qfull f).re := by
  have h := (Complex.reCLM.continuous.tendsto (Qfull f)).comp (tendsto_Qtrunc_Qfull hf)
  simpa [IsWeilLimit, Function.comp_def, Complex.reCLM_apply] using h

/-- **Unconditional convergence of the Weil zero sum** for every even real test function
(reproved from the absolute summability of the full zero series). -/
theorem weilConvergence_unconditional : WeilConvergence := by
  intro f hf
  exact ⟨(Qfull f).re, isWeilLimit_Qfull hf⟩

/-- The Weil quadratic form `WeilQ f` is the real part of the full zero sum. -/
theorem WeilQ_eq_Qfull_re {f : ℝ → ℝ} (hf : EvenRealTest f) :
    WeilQ f = (Qfull f).re :=
  WeilQ_eq_of_tendsto (isWeilLimit_Qfull hf)

/-- `WeilPositivity` is equivalent to nonnegativity of the real part of the full zero sum
for every even real test function. -/
theorem weilPositivity_iff_forall_Qfull :
    WeilPositivity ↔ ∀ f : ℝ → ℝ, EvenRealTest f → 0 ≤ (Qfull f).re := by
  constructor
  · intro hpos f hf
    exact hpos f (Qfull f).re hf (isWeilLimit_Qfull hf)
  · intro hQ f L hf hL
    have h1 : IsWeilLimit f (Qfull f).re := isWeilLimit_Qfull hf
    have heq : L = (Qfull f).re := tendsto_nhds_unique hL h1
    rw [heq]
    exact hQ f hf

/-- The `Q(f)` form of Weil positivity, with the convergence hypothesis discharged. -/
theorem weilPositivityQ_iff_weilPositivity' :
    WeilPositivityQ ↔ WeilPositivity :=
  weilPositivityQ_iff_weilPositivity weilConvergence_unconditional

/-- `WeilPositivityQ` is also equivalent to nonnegativity of `(Qfull f).re`. -/
theorem weilPositivityQ_iff_forall_Qfull :
    WeilPositivityQ ↔ ∀ f : ℝ → ℝ, EvenRealTest f → 0 ≤ (Qfull f).re := by
  constructor
  · intro hQ f hf
    rw [← WeilQ_eq_Qfull_re hf]
    exact hQ f hf
  · intro hQ f hf
    rw [WeilQ_eq_Qfull_re hf]
    exact hQ f hf

/-! ## The orbit of a zero under the functional equation and conjugation -/

/-- The four-point orbit `{ρ, conj ρ, 1 - ρ, 1 - conj ρ}` of a zero. -/
noncomputable def zeroOrbit (ρ : ℂ) : Finset ℂ :=
  {ρ, starRingEnd ℂ ρ, 1 - ρ, 1 - starRingEnd ℂ ρ}

lemma mem_zeroOrbit {ρ z : ℂ} :
    z ∈ zeroOrbit ρ ↔ z = ρ ∨ z = starRingEnd ℂ ρ ∨ z = 1 - ρ ∨ z = 1 - starRingEnd ℂ ρ := by
  simp [zeroOrbit]

lemma zeroOrbit_subset_nontrivialZero {ρ : ℂ} (hρ : NontrivialZero ρ) :
    ∀ z ∈ zeroOrbit ρ, NontrivialZero z := by
  intro z hz
  rcases (mem_zeroOrbit.mp hz) with rfl | h | h | h
  · exact hρ
  · rw [h]; exact hρ.conj
  · rw [h]; exact hρ.one_sub
  · rw [h]; simpa using hρ.one_sub.conj

/-- Values of `Φ_f` on the four-point orbit when `Φ_f(ρ) = I` and `f` is even real. -/
lemma Phi_on_zeroOrbit {f : ℝ → ℝ} (hf : EvenRealTest f) {ρ : ℂ} (h : Phi f ρ = Complex.I) :
    Phi f ρ = Complex.I ∧
    Phi f (starRingEnd ℂ ρ) = -Complex.I ∧
    Phi f (1 - ρ) = Complex.I ∧
    Phi f (1 - starRingEnd ℂ ρ) = -Complex.I := by
  refine ⟨h, ?_, ?_, ?_⟩
  · have := Phi_conj f ρ
    rw [h] at this
    simpa using this.symm
  · rw [Phi_one_sub f hf.even ρ, h]
  · have hconj : starRingEnd ℂ (Phi f ρ) = Phi f (starRingEnd ℂ ρ) := Phi_conj f ρ
    rw [h] at hconj
    have hc : Phi f (starRingEnd ℂ ρ) = -Complex.I := by simpa using hconj.symm
    rw [Phi_one_sub f hf.even (starRingEnd ℂ ρ), hc]

/-- The four-point orbit has four distinct elements for an off-critical-line zero with
nonzero imaginary part. -/
lemma zeroOrbit_card_four {ρ : ℂ} (hre : ρ.re ≠ 1 / 2) (him : ρ.im ≠ 0) :
    (zeroOrbit ρ).card = 4 := by
  unfold zeroOrbit
  have h1 : ρ ≠ starRingEnd ℂ ρ := by
    intro h; apply him; exact Complex.conj_eq_iff_im.mp h.symm
  have h2 : ρ ≠ 1 - ρ := by
    intro h
    apply hre
    have := congrArg Complex.re h
    simp at this
    linarith
  have h3 : ρ ≠ 1 - starRingEnd ℂ ρ := by
    intro h
    apply hre
    have := congrArg Complex.re h
    simp at this
    linarith
  have h4 : starRingEnd ℂ ρ ≠ 1 - ρ := by
    intro h
    apply hre
    have hc := congrArg (starRingEnd ℂ) h
    simp at hc
    have := congrArg Complex.re hc
    simp at this
    linarith
  have h5 : starRingEnd ℂ ρ ≠ 1 - starRingEnd ℂ ρ := by
    intro h
    have := congrArg Complex.re h
    simp at this
    apply hre
    linarith
  have h6 : 1 - ρ ≠ 1 - starRingEnd ℂ ρ := by
    intro h
    apply him
    have hre : ρ = starRingEnd ℂ ρ := by
      have := congrArg (fun z : ℂ => 1 - z) h
      simpa using this
    exact Complex.conj_eq_iff_im.mp hre.symm
  simp [h1, h2, h3, h4, h5, h6]

/-- The contribution of the full four-point orbit `{ρ, conj ρ, 1-ρ, 1-conj ρ}` to `Qfull`
is `-4` when `Φ_f(ρ) = I` and `f` is even real. -/
lemma sum_orbit_sq {f : ℝ → ℝ} (hf : EvenRealTest f) {ρ : ℂ}
    (hρ : NontrivialZero ρ) (hre : ρ.re ≠ 1 / 2) (him : ρ.im ≠ 0)
    (hval : Phi f ρ = Complex.I) :
    ∑ z ∈ zeroOrbit ρ, (Phi f z) ^ 2 = -4 := by
  obtain ⟨v1, v2, v3, v4⟩ := Phi_on_zeroOrbit hf hval
  unfold zeroOrbit
  have h1 : ρ ≠ starRingEnd ℂ ρ := by
    intro h; exact him (Complex.conj_eq_iff_im.mp h.symm)
  have h2 : ρ ≠ 1 - ρ := by
    intro h
    apply hre
    have := congrArg Complex.re h
    simp at this
    linarith
  have h3 : ρ ≠ 1 - starRingEnd ℂ ρ := by
    intro h
    apply hre
    have := congrArg Complex.re h
    simp at this
    linarith
  have h4 : starRingEnd ℂ ρ ≠ 1 - ρ := by
    intro h
    apply hre
    have hc := congrArg (starRingEnd ℂ) h
    simp at hc
    have := congrArg Complex.re hc
    simp at this
    linarith
  have h5 : starRingEnd ℂ ρ ≠ 1 - starRingEnd ℂ ρ := by
    intro h
    have := congrArg Complex.re h
    simp at this
    apply hre
    linarith
  have h6 : 1 - ρ ≠ 1 - starRingEnd ℂ ρ := by
    intro h
    apply him
    have hre : ρ = starRingEnd ℂ ρ := by
      have := congrArg (fun z : ℂ => 1 - z) h
      simpa using this
    exact Complex.conj_eq_iff_im.mp hre.symm
  rw [Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
    Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
  simp [v1, v2, v3, v4]
  ring



/-! ## Splitting off the orbit and the isolation/tail hypothesis -/

/-- The part of the full zero sum away from the four-point orbit of `ρ`. -/
noncomputable def Qtail (f : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∑' z : {z : ℂ // z ∉ zeroOrbit ρ},
    if NontrivialZero z.1 then (Phi f z.1) ^ 2 else 0

/-- Splitting the full zero sum into the finite orbit of `ρ` and the tail. -/
theorem Qfull_eq_orbit_add_Qtail {f : ℝ → ℝ} (hf : EvenRealTest f) (ρ : ℂ) :
    Qfull f =
      (∑ z ∈ zeroOrbit ρ, if NontrivialZero z then (Phi f z) ^ 2 else 0) + Qtail f ρ := by
  have h := (summable_Qfull hf).sum_add_tsum_subtype_compl (zeroOrbit ρ)
  unfold Qfull Qtail
  rw [← h]

/-- On the orbit of a nontrivial zero every point is a nontrivial zero, so the `if`
in the orbit sum can be dropped. -/
lemma sum_zeroOrbit_ite_eq {f : ℝ → ℝ} {ρ : ℂ} (hρ : NontrivialZero ρ) :
    (∑ z ∈ zeroOrbit ρ, if NontrivialZero z then (Phi f z) ^ 2 else 0) =
      ∑ z ∈ zeroOrbit ρ, (Phi f z) ^ 2 := by
  refine Finset.sum_congr rfl ?_
  intro z hz
  rw [if_pos (zeroOrbit_subset_nontrivialZero hρ z hz)]

/-- If `Φ_f(ρ) = I` and the tail real part is `< 3`, then the full zero sum has negative
real part (the four orbit terms contribute `-4`). -/
theorem Qfull_re_neg_of_orbit_Itail {f : ℝ → ℝ} {ρ : ℂ}
    (hf : EvenRealTest f) (hρ : NontrivialZero ρ) (hre : ρ.re ≠ 1 / 2)
    (him : ρ.im ≠ 0) (hval : Phi f ρ = Complex.I) (htail : (Qtail f ρ).re < 3) :
    (Qfull f).re < 0 := by
  have hsplit := Qfull_eq_orbit_add_Qtail hf ρ
  have horb : (∑ z ∈ zeroOrbit ρ, if NontrivialZero z then (Phi f z) ^ 2 else 0) = -4 := by
    rw [sum_zeroOrbit_ite_eq hρ]
    exact sum_orbit_sq hf hρ hre him hval
  rw [hsplit, horb, Complex.add_re]
  simp
  linarith

/-- **Concrete isolation/tail hypothesis** (the even-real form of the compactly supported
interpolation lemma of Weil's converse): for every non-real zero off the critical line,
and every `η > 0`, there is an even real test function `f` with `Φ_f(ρ) = i` and with the
full zero sum over all zeros outside the four-point orbit of `ρ` having real part `< η`. -/
def EvenIsolationTail : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 → ∀ η : ℝ, 0 < η →
    ∃ f : ℝ → ℝ, EvenRealTest f ∧ Phi f ρ = Complex.I ∧ (Qtail f ρ).re < η

/-- The "negative test function" statement: every non-real zero off the critical line is
detected by an even real test function whose full zero sum has negative real part. -/
def WeilNegTest : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ f : ℝ → ℝ, EvenRealTest f ∧ (Qfull f).re < 0

/-- The isolation/tail hypothesis implies the negative-test statement. -/
theorem weilNegTest_of_isolationTail (h : EvenIsolationTail) : WeilNegTest := by
  intro ρ hρ hre him
  obtain ⟨f, hf, hval, htail⟩ := h ρ hρ hre him 3 (by norm_num)
  exact ⟨f, hf, Qfull_re_neg_of_orbit_Itail hf hρ hre him hval htail⟩

/-- **Reduction of Weil's converse to the negative-test statement**, assuming that there is
no non-real zero off the critical line. -/
theorem weilConverse_of_weilNegTest (h : WeilNegTest)
    (hnoReal : ∀ ρ : ℂ, NontrivialZero ρ → ρ.im ≠ 0) : WeilConverse := by
  intro hpos
  by_contra hRH
  unfold RiemannHypothesis at hRH
  push_neg at hRH
  obtain ⟨ρ, hzero, htriv, hone, hre⟩ := hRH
  have htriv' : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    exact htriv n hn
  have hρ : NontrivialZero ρ := ⟨mem_riemannZetaZeros.mpr hzero, hone, htriv'⟩
  obtain ⟨f, hf, hQneg⟩ := h ρ hρ hre (hnoReal ρ hρ)
  have hlim : IsWeilLimit f (Qfull f).re := isWeilLimit_Qfull hf
  exact (not_lt_of_ge (hpos f (Qfull f).re hf hlim)) hQneg

/-- **Reduction of Weil's converse to the isolation/tail hypothesis**, assuming that there is
no non-real zero off the critical line. -/
theorem weilConverse_of_isolationTail (h : EvenIsolationTail)
    (hnoReal : ∀ ρ : ℂ, NontrivialZero ρ → ρ.im ≠ 0) : WeilConverse :=
  weilConverse_of_weilNegTest (weilNegTest_of_isolationTail h) hnoReal



/-! ## Reality of the full zero sum -/

/-- The involution `τ(ρ) = 1 - conj ρ` preserves nontrivial zeros. -/
lemma NontrivialZero.one_sub_conj' {ρ : ℂ} (h : NontrivialZero ρ) :
    NontrivialZero (1 - starRingEnd ℂ ρ) := by
  simpa using h.one_sub.conj

lemma one_sub_conj_involutive : Function.Involutive (fun z : ℂ => 1 - starRingEnd ℂ z) := by
  intro z
  simp

/-- For even real `f`, `Φ_f(1 - conj ρ) = conj (Φ_f ρ)`. -/
lemma Phi_one_sub_conj {f : ℝ → ℝ} (hf : EvenRealTest f) (ρ : ℂ) :
    Phi f (1 - starRingEnd ℂ ρ) = starRingEnd ℂ (Phi f ρ) := by
  rw [Phi_one_sub f hf.even, Phi_conj]

/-- The full zero sum is real for every even real test function. -/
theorem Qfull_conj {f : ℝ → ℝ} (hf : EvenRealTest f) :
    starRingEnd ℂ (Qfull f) = Qfull f := by
  let g : ℂ → ℂ := fun z => if NontrivialZero z then (Phi f z) ^ 2 else 0
  let τ : ℂ → ℂ := fun z => 1 - starRingEnd ℂ z
  have hτ : Function.Involutive τ := one_sub_conj_involutive
  let e : ℂ ≃ ℂ := ⟨τ, τ, hτ, hτ⟩
  have h1 : ∑' z : ℂ, g (e z) = ∑' z : ℂ, g z := Equiv.tsum_eq e g
  have h2 : ∀ z : ℂ, g (e z) = starRingEnd ℂ (g z) := by
    intro z
    change (if NontrivialZero (τ z) then (Phi f (τ z)) ^ 2 else 0) =
      starRingEnd ℂ (if NontrivialZero z then (Phi f z) ^ 2 else 0)
    by_cases hz : NontrivialZero z
    · have hτz : NontrivialZero (τ z) := hz.one_sub_conj'
      rw [if_pos hτz, if_pos hz, Phi_one_sub_conj hf z]
      simp
    · have hτz : ¬ NontrivialZero (τ z) := by
        intro h
        apply hz
        have := h.one_sub_conj'
        simpa [τ, one_sub_conj_involutive z] using this
      rw [if_neg hτz, if_neg hz]
      simp
  have h3 : ∑' z : ℂ, g (e z) = starRingEnd ℂ (∑' z : ℂ, g z) := by
    simp_rw [h2]
    exact (Complex.conj_tsum g).symm
  unfold Qfull
  change starRingEnd ℂ (∑' z : ℂ, g z) = ∑' z : ℂ, g z
  rw [← h3, h1]

/-- The real part of `Qfull f` equals `Qfull f` itself for even real `f`
(in particular the imaginary part vanishes). -/
theorem Qfull_eq_re {f : ℝ → ℝ} (hf : EvenRealTest f) :
    ((Qfull f).re : ℂ) = Qfull f := by
  apply Complex.ext
  · simp
  · have h := congrArg Complex.im (Qfull_conj hf)
    simp only [Complex.conj_im] at h
    simp only [Complex.ofReal_im]
    linarith

/-- No nontrivial real zero (a classical theorem of the zeta function, via the alternating
series / functional equation; isolated here because it is not used elsewhere in the
formal development). -/
def NoRealNontrivialZero : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.im ≠ 0

/-- **Main reduction**: the even isolation/tail hypothesis together with the absence of real
nontrivial zeros implies Weil's converse. -/
theorem weilConverse_of_analyticInputs
    (hIso : EvenIsolationTail) (hNoReal : NoRealNontrivialZero) : WeilConverse :=
  weilConverse_of_isolationTail hIso hNoReal



/-- The two classical analytic inputs used in the reduction: the even isolation/tail
lemma (the compactly supported interpolation construction for Weil's converse) and the
non-vanishing of `ζ` on the real interval `(0, 1)`. -/
def WeilConverseInputs : Prop := EvenIsolationTail ∧ NoRealNontrivialZero

/-- **Weil's converse from the two explicit analytic inputs.** -/
theorem weilConverse_of_inputs (H : WeilConverseInputs) : WeilConverse :=
  weilConverse_of_analyticInputs H.1 H.2

end WeilEF
