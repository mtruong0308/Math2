import Mathlib

open MeasureTheory Complex Real
open scoped Topology Interval
open Set Filter

open intervalIntegral

set_option maxHeartbeats 800000

namespace RectTest

def openRect (a b T : ℝ) : Set ℂ :=
  {s : ℂ | a < s.re ∧ s.re < b ∧ -T < s.im ∧ s.im < T}

def closedRect (a b T : ℝ) : Set ℂ :=
  {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ -T ≤ s.im ∧ s.im ≤ T}

noncomputable def rectBoundary (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I))
    + I * (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * I))

lemma log_neg_of_im_pos (z : ℂ) (h : 0 < z.im) :
    Complex.log (-z) = Complex.log z - Real.pi * I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
  push_cast
  ring

lemma log_neg_of_im_neg (z : ℂ) (h : z.im < 0) :
    Complex.log (-z) = Complex.log z + Real.pi * I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]
  push_cast
  ring

lemma hasDerivAt_affine_I (c z0 : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => c + (x : ℂ) * I + z0) I x := by
  have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) * I) I x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const I
  exact (h2.const_add c).add_const z0

lemma im_sub_eq (x Y : ℝ) (p : ℂ) :
    (((x : ℂ) + (Y : ℂ) * I - p).im) = Y - p.im := by simp

lemma re_sub_eq (x Y : ℝ) (p : ℂ) :
    (((x : ℂ) + (Y : ℂ) * I - p).re) = x - p.re := by simp

lemma re_affine_right (b y : ℝ) (p : ℂ) :
    (((b : ℂ) + (y : ℂ) * I - p).re) = b - p.re := by simp

lemma integral_inv_line_horizontal (p : ℂ) (a b Y : ℝ) (hY : Y ≠ p.im) :
    (∫ x in a..b, (((x : ℂ) + (Y : ℂ) * I - p)⁻¹)) =
      Complex.log ((b : ℂ) + (Y : ℂ) * I - p) - Complex.log ((a : ℂ) + (Y : ℂ) * I - p) := by
  have hmem : ∀ x : ℝ, (x : ℂ) + (Y : ℂ) * I - p ∈ slitPlane := by
    intro x
    rw [Complex.mem_slitPlane_iff]
    right
    rw [im_sub_eq]
    intro h
    exact hY (by linarith)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.log ((t : ℂ) + (Y : ℂ) * I - p))
        (((x : ℂ) + (Y : ℂ) * I - p)⁻¹) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (Y : ℂ) * I - p) 1 x :=
      (h1.add_const ((Y : ℂ) * I)).sub_const p
    have hc := hlin.clog_real (hmem x)
    simpa [div_eq_inv_mul] using hc
  have hint : IntervalIntegrable (fun x : ℝ => (((x : ℂ) + (Y : ℂ) * I - p)⁻¹)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.inv₀ ?_ ?_
    · fun_prop
    · intro x _; exact slitPlane_ne_zero (hmem x)
  exact integral_eq_sub_of_hasDerivAt hderiv hint

lemma integral_inv_line_vertical_right (p : ℂ) (b T : ℝ) (hb : p.re < b) :
    I * (∫ y in (-T)..T, (((b : ℂ) + (y : ℂ) * I - p)⁻¹)) =
      Complex.log ((b : ℂ) + (T : ℂ) * I - p) -
        Complex.log ((b : ℂ) + ((-T : ℝ) : ℂ) * I - p) := by
  have hmem : ∀ y : ℝ, (b : ℂ) + (y : ℂ) * I - p ∈ slitPlane := by
    intro y
    rw [Complex.mem_slitPlane_iff]
    left
    rw [re_affine_right]
    linarith
  have hderiv : ∀ y ∈ Set.uIcc (-T) T,
      HasDerivAt (fun t : ℝ => Complex.log ((b : ℂ) + (t : ℂ) * I - p))
        (I * (((b : ℂ) + (y : ℂ) * I - p)⁻¹)) y := by
    intro y _
    have hlin : HasDerivAt (fun t : ℝ => (b : ℂ) + (t : ℂ) * I - p) I y :=
      hasDerivAt_affine_I (b : ℂ) (-p) y
    have hc := hlin.clog_real (hmem y)
    have hdiv : I / ((b : ℂ) + (y : ℂ) * I - p) = I * (((b : ℂ) + (y : ℂ) * I - p)⁻¹) := by
      rw [div_eq_mul_inv]
    rw [← hdiv]
    exact hc
  have hint : IntervalIntegrable (fun y : ℝ => I * (((b : ℂ) + (y : ℂ) * I - p)⁻¹)) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.inv₀ ?_ ?_
    · fun_prop
    · intro y _; exact slitPlane_ne_zero (hmem y)
  rw [← intervalIntegral.integral_const_mul]
  exact integral_eq_sub_of_hasDerivAt hderiv hint

lemma integral_inv_line_vertical_left (p : ℂ) (a T : ℝ) (ha : a < p.re) :
    I * (∫ y in (-T)..T, (((a : ℂ) + (y : ℂ) * I - p)⁻¹)) =
      Complex.log (p - (a : ℂ) - (T : ℂ) * I) -
        Complex.log (p - (a : ℂ) - ((-T : ℝ) : ℂ) * I) := by
  have hmem : ∀ y : ℝ, p - (a : ℂ) - (y : ℂ) * I ∈ slitPlane := by
    intro y
    rw [Complex.mem_slitPlane_iff]
    left
    have : (p - (a : ℂ) - (y : ℂ) * I).re = p.re - a := by simp
    rw [this]
    linarith
  have hderiv : ∀ y ∈ Set.uIcc (-T) T,
      HasDerivAt (fun t : ℝ => Complex.log (p - (a : ℂ) - (t : ℂ) * I))
        (I * (((a : ℂ) + (y : ℂ) * I - p)⁻¹)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I y := by
      simpa using h1.mul_const I
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I y := h2
    have hlin : HasDerivAt (fun t : ℝ => p - (a : ℂ) - (t : ℂ) * I) (-I) y := by
      have := (h2.const_sub (p - (a : ℂ)))
      -- h2.const_sub c : HasDerivAt (fun x => c - f x) (-I) x
      simpa using this
    have hc := hlin.clog_real (hmem y)
    have heq : -I / (p - (a : ℂ) - (y : ℂ) * I) = I * (((a : ℂ) + (y : ℂ) * I - p)⁻¹) := by
      have hz : p - (a : ℂ) - (y : ℂ) * I ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hz2 : (a : ℂ) + (y : ℂ) * I - p ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      rw [div_eq_mul_inv]
      have hz' : (a : ℂ) + (y : ℂ) * I - p = -(p - (a : ℂ) - (y : ℂ) * I) := by ring
      rw [hz', inv_neg]
      ring
    rw [← heq]
    exact hc
  have hint : IntervalIntegrable (fun y : ℝ => I * (((a : ℂ) + (y : ℂ) * I - p)⁻¹)) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.inv₀ ?_ ?_
    · fun_prop
    · intro y _
      have : ((a : ℂ) + (y : ℂ) * I - p) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      exact this
  rw [← intervalIntegral.integral_const_mul]
  exact integral_eq_sub_of_hasDerivAt hderiv hint



lemma rectBoundary_cauchy_eq (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundary f a b T =
      (∫ x : ℝ in a..b, f (x + (⟨a, -T⟩ : ℂ).im * I)) -
        (∫ x : ℝ in a..b, f (x + (⟨b, T⟩ : ℂ).im * I)) +
        I • (∫ y : ℝ in (⟨a, -T⟩ : ℂ).im..(⟨b, T⟩ : ℂ).im, f ((⟨b, T⟩ : ℂ).re + y * I)) -
        I • (∫ y : ℝ in (⟨a, -T⟩ : ℂ).im..(⟨b, T⟩ : ℂ).im, f ((⟨a, -T⟩ : ℂ).re + y * I)) := by
  simp [rectBoundary]

lemma rectBoundary_eq_zero_of_continuousOn_of_differentiableOn (f : ℂ → ℂ) {a b T : ℝ}
    (hab : a < b) (hT : 0 < T)
    (hc : ContinuousOn f (closedRect a b T))
    (hd : DifferentiableOn ℂ f (openRect a b T)) :
    rectBoundary f a b T = 0 := by
  rw [rectBoundary_cauchy_eq]
  have hsets : ([[(⟨a, -T⟩ : ℂ).re, (⟨b, T⟩ : ℂ).re]] ×ℂ
      [[(⟨a, -T⟩ : ℂ).im, (⟨b, T⟩ : ℂ).im]]) = closedRect a b T := by
    ext s
    rw [mem_reProdIm, Set.uIcc_of_le hab.le, Set.uIcc_of_le (by linarith : -T ≤ T)]
    simp only [Set.mem_Icc, closedRect, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hopen : (Set.Ioo (min (⟨a, -T⟩ : ℂ).re (⟨b, T⟩ : ℂ).re)
        (max (⟨a, -T⟩ : ℂ).re (⟨b, T⟩ : ℂ).re) ×ℂ
      Set.Ioo (min (⟨a, -T⟩ : ℂ).im (⟨b, T⟩ : ℂ).im)
        (max (⟨a, -T⟩ : ℂ).im (⟨b, T⟩ : ℂ).im)) = openRect a b T := by
    ext s
    rw [mem_reProdIm]
    have h1 : min (⟨a, -T⟩ : ℂ).re (⟨b, T⟩ : ℂ).re = a := min_eq_left hab.le
    have h2 : max (⟨a, -T⟩ : ℂ).re (⟨b, T⟩ : ℂ).re = b := max_eq_right hab.le
    have h3 : min (⟨a, -T⟩ : ℂ).im (⟨b, T⟩ : ℂ).im = -T := min_eq_left (by linarith)
    have h4 : max (⟨a, -T⟩ : ℂ).im (⟨b, T⟩ : ℂ).im = T := max_eq_right (by linarith)
    rw [h1, h2, h3, h4]
    simp only [Set.mem_Ioo, openRect, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    (⟨a, -T⟩ : ℂ) (⟨b, T⟩ : ℂ)
    (by rwa [hsets])
    (by rwa [hopen])
  simpa [smul_eq_mul] using h

lemma rectBoundary_inv_sub (p : ℂ) {a b T : ℝ} (ha : a < p.re) (hb : p.re < b)
    (hT1 : -T < p.im) (hT2 : p.im < T) :
    rectBoundary (fun s : ℂ => (s - p)⁻¹) a b T = 2 * Real.pi * I := by
  unfold rectBoundary
  rw [integral_inv_line_horizontal p a b (-T) (by linarith),
      integral_inv_line_horizontal p a b T (by linarith),
      integral_inv_line_vertical_right p b T hb,
      integral_inv_line_vertical_left p a T ha]
  set A : ℝ := p.re - a
  set U : ℝ := T - p.im
  set V : ℝ := T + p.im
  have hA : 0 < A := by simp [A]; linarith
  have hU : 0 < U := by simp [U]; linarith
  have hV : 0 < V := by simp [V]; linarith
  have e1 : (a : ℂ) + ((-T : ℝ) : ℂ) * I - p = -(((A : ℝ) : ℂ) + ((V : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp [A, V] <;> ring
  have e2 : (a : ℂ) + (T : ℂ) * I - p = -(((A : ℝ) : ℂ) + ((-U : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp [A, U] <;> ring
  have e3 : p - (a : ℂ) - (T : ℂ) * I = ((A : ℝ) : ℂ) + ((-U : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [A, U] <;> ring
  have e4 : p - (a : ℂ) - ((-T : ℝ) : ℂ) * I = ((A : ℝ) : ℂ) + ((V : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [A, V] <;> ring
  have l1 : Complex.log ((a : ℂ) + ((-T : ℝ) : ℂ) * I - p) =
      Complex.log (((A : ℝ) : ℂ) + ((V : ℝ) : ℂ) * I) - Real.pi * I := by
    rw [e1]
    apply log_neg_of_im_pos
    simp [V]; linarith
  have l2 : Complex.log ((a : ℂ) + (T : ℂ) * I - p) =
      Complex.log (((A : ℝ) : ℂ) + ((-U : ℝ) : ℂ) * I) + Real.pi * I := by
    rw [e2]
    apply log_neg_of_im_neg
    simp [U]; linarith
  rw [l1, l2, e3, e4]
  ring



lemma not_mem_S_of_boundary {a b T : ℝ} (S : Finset ℂ)
    (hS : ∀ p ∈ S, p ∈ openRect a b T) {s : ℂ}
    (h : s.re = a ∨ s.re = b ∨ s.im = -T ∨ s.im = T) : s ∉ S := by
  intro hs
  have hs' := hS s hs
  rcases h with h | h | h | h <;> simp [openRect, h] at hs'

lemma intervalIntegral_finset_sum_of_continuous {ι : Type*} (S : Finset ι)
    {f : ι → ℝ → ℂ} {l u : ℝ}
    (hf : ∀ i ∈ S, ContinuousOn (f i) (Set.uIcc l u)) :
    (∫ x in l..u, (∑ i ∈ S, f i x)) = ∑ i ∈ S, ∫ x in l..u, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      have hfa : ContinuousOn (f a) (Set.uIcc l u) := hf a (Finset.mem_insert_self a S)
      have hfS : ∀ i ∈ S, ContinuousOn (f i) (Set.uIcc l u) :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add hfa.intervalIntegrable
        ((continuousOn_finsetSum S hfS).intervalIntegrable)]
      rw [ih hfS]

lemma intervalIntegral_add_finset_sum_mul_inv (H : ℂ → ℂ) (S : Finset ℂ) (c : ℂ → ℂ)
    (γ : ℝ → ℂ) (l u : ℝ)
    (hHc : ContinuousOn (fun t => H (γ t)) (Set.uIcc l u))
    (hInv : ∀ p ∈ S, ContinuousOn (fun t => ((γ t - p)⁻¹)) (Set.uIcc l u)) :
    (∫ t in l..u, (H (γ t) + ∑ p ∈ S, c p * ((γ t - p)⁻¹)))
      = (∫ t in l..u, H (γ t)) +
        ∑ p ∈ S, c p * (∫ t in l..u, ((γ t - p)⁻¹)) := by
  have hsumcont : ContinuousOn (fun t => ∑ p ∈ S, c p * ((γ t - p)⁻¹)) (Set.uIcc l u) :=
    continuousOn_finsetSum S fun p hp =>
      (continuousOn_const (c := c p)).mul (hInv p hp)
  rw [intervalIntegral.integral_add hHc.intervalIntegrable hsumcont.intervalIntegrable]
  congr 1
  rw [intervalIntegral_finset_sum_of_continuous (S := S) (f := fun p t => c p * ((γ t - p)⁻¹))
    (fun p hp => (continuousOn_const (c := c p)).mul (hInv p hp))]
  apply Finset.sum_congr rfl
  intro p hp
  exact intervalIntegral.integral_const_mul (c p) (fun t => ((γ t - p)⁻¹))




lemma continuousOn_curve_comp (f : ℂ → ℂ) {a b T : ℝ} (hf : ContinuousOn f (closedRect a b T))
    {γ : ℝ → ℂ} {l u : ℝ} (hγ : Continuous γ)
    (hmaps : ∀ t ∈ Set.uIcc l u, γ t ∈ closedRect a b T) :
    ContinuousOn (fun t : ℝ => f (γ t)) (Set.uIcc l u) :=
  hf.comp hγ.continuousOn hmaps

lemma rectBoundary_add {a b T : ℝ} {f g : ℂ → ℂ} (hab : a < b) (hT : 0 < T)
    (hf : ContinuousOn f (closedRect a b T)) (hg : ContinuousOn g (closedRect a b T)) :
    rectBoundary (fun s => f s + g s) a b T = rectBoundary f a b T + rectBoundary g a b T := by
  let γb : ℝ → ℂ := fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * I
  let γt : ℝ → ℂ := fun x : ℝ => (x : ℂ) + (T : ℂ) * I
  let γr : ℝ → ℂ := fun y : ℝ => (b : ℂ) + (y : ℂ) * I
  let γl : ℝ → ℂ := fun y : ℝ => (a : ℂ) + (y : ℂ) * I
  have hcb : Continuous γb := by fun_prop
  have hct : Continuous γt := by fun_prop
  have hcr : Continuous γr := by fun_prop
  have hcl : Continuous γl := by fun_prop
  have hmap_bot : ∀ t ∈ Set.uIcc a b, γb t ∈ closedRect a b T := by
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    simp [γb, closedRect, ht.1, ht.2, hT.le]
  have hmap_top : ∀ t ∈ Set.uIcc a b, γt t ∈ closedRect a b T := by
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    simp [γt, closedRect, ht.1, ht.2, hT.le]
  have hmap_right : ∀ t ∈ Set.uIcc (-T) T, γr t ∈ closedRect a b T := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    simp [γr, closedRect, ht.1, ht.2, hab.le]
  have hmap_left : ∀ t ∈ Set.uIcc (-T) T, γl t ∈ closedRect a b T := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    simp [γl, closedRect, ht.1, ht.2, hab.le]
  unfold rectBoundary
  beta_reduce
  change (∫ x in a..b, (f (γb x) + g (γb x))) - (∫ x in a..b, (f (γt x) + g (γt x)))
      + I * (∫ y in (-T)..T, (f (γr y) + g (γr y)))
      - I * (∫ y in (-T)..T, (f (γl y) + g (γl y))) = _
  have e1 := intervalIntegral.integral_add (μ := volume)
    (continuousOn_curve_comp f hf hcb hmap_bot).intervalIntegrable
    (continuousOn_curve_comp g hg hcb hmap_bot).intervalIntegrable
  have e2 := intervalIntegral.integral_add (μ := volume)
    (continuousOn_curve_comp f hf hct hmap_top).intervalIntegrable
    (continuousOn_curve_comp g hg hct hmap_top).intervalIntegrable
  have e3 := intervalIntegral.integral_add (μ := volume)
    (continuousOn_curve_comp f hf hcr hmap_right).intervalIntegrable
    (continuousOn_curve_comp g hg hcr hmap_right).intervalIntegrable
  have e4 := intervalIntegral.integral_add (μ := volume)
    (continuousOn_curve_comp f hf hcl hmap_left).intervalIntegrable
    (continuousOn_curve_comp g hg hcl hmap_left).intervalIntegrable
  rw [e1, e2, e3, e4]
  simp only [γb, γt, γr, γl]
  ring




lemma not_mem_openRect_of_boundary {a b T : ℝ} {s : ℂ}
    (h : s.re = a ∨ s.re = b ∨ s.im = -T ∨ s.im = T) : s ∉ openRect a b T := by
  rintro ⟨h1, h2, h3, h4⟩
  rcases h with h | h | h | h <;> linarith

lemma rectBoundary_add_sum_boundary (H : ℂ → ℂ) (S : Finset ℂ) (c : ℂ → ℂ) {a b T : ℝ}
    (hab : a < b) (hT : 0 < T) (hH : ContinuousOn H (closedRect a b T))
    (hS : ∀ p ∈ S, p ∈ openRect a b T) :
    rectBoundary (fun s => H s + ∑ p ∈ S, c p * (s - p)⁻¹) a b T
      = rectBoundary H a b T + ∑ p ∈ S, c p * rectBoundary (fun s => (s - p)⁻¹) a b T := by
  let γb : ℝ → ℂ := fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * I
  let γt : ℝ → ℂ := fun x : ℝ => (x : ℂ) + (T : ℂ) * I
  let γr : ℝ → ℂ := fun y : ℝ => (b : ℂ) + (y : ℂ) * I
  let γl : ℝ → ℂ := fun y : ℝ => (a : ℂ) + (y : ℂ) * I
  have hcb : Continuous γb := by fun_prop
  have hct : Continuous γt := by fun_prop
  have hcr : Continuous γr := by fun_prop
  have hcl : Continuous γl := by fun_prop
  have hmap_bot : ∀ t ∈ Set.uIcc a b, γb t ∈ closedRect a b T := by
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    simp [γb, closedRect, ht.1, ht.2, hT.le]
  have hmap_top : ∀ t ∈ Set.uIcc a b, γt t ∈ closedRect a b T := by
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    simp [γt, closedRect, ht.1, ht.2, hT.le]
  have hmap_right : ∀ t ∈ Set.uIcc (-T) T, γr t ∈ closedRect a b T := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    simp [γr, closedRect, ht.1, ht.2, hab.le]
  have hmap_left : ∀ t ∈ Set.uIcc (-T) T, γl t ∈ closedRect a b T := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    simp [γl, closedRect, ht.1, ht.2, hab.le]
  have hbd_bot : ∀ t ∈ Set.uIcc a b, (γb t).re = a ∨ (γb t).re = b ∨ (γb t).im = -T ∨ (γb t).im = T := by
    intro t _
    exact Or.inr (Or.inr (Or.inl (by simp [γb])))
  have hbd_top : ∀ t ∈ Set.uIcc a b, (γt t).re = a ∨ (γt t).re = b ∨ (γt t).im = -T ∨ (γt t).im = T := by
    intro t _
    exact Or.inr (Or.inr (Or.inr (by simp [γt])))
  have hbd_right : ∀ t ∈ Set.uIcc (-T) T, (γr t).re = a ∨ (γr t).re = b ∨ (γr t).im = -T ∨ (γr t).im = T := by
    intro t _
    exact Or.inr (Or.inl (by simp [γr]))
  have hbd_left : ∀ t ∈ Set.uIcc (-T) T, (γl t).re = a ∨ (γl t).re = b ∨ (γl t).im = -T ∨ (γl t).im = T := by
    intro t _
    exact Or.inl (by simp [γl])
  have hInv_bot : ∀ p ∈ S, ContinuousOn (fun t : ℝ => ((γb t - p)⁻¹)) (Set.uIcc a b) := by
    intro p hp
    refine ContinuousOn.inv₀ (hcb.continuousOn.sub continuousOn_const) ?_
    intro t ht hzero
    have hEq : γb t = p := sub_eq_zero.mp hzero
    exact not_mem_openRect_of_boundary (hbd_bot t ht) (by rw [hEq]; exact hS p hp)
  have hInv_top : ∀ p ∈ S, ContinuousOn (fun t : ℝ => ((γt t - p)⁻¹)) (Set.uIcc a b) := by
    intro p hp
    refine ContinuousOn.inv₀ (hct.continuousOn.sub continuousOn_const) ?_
    intro t ht hzero
    have hEq : γt t = p := sub_eq_zero.mp hzero
    exact not_mem_openRect_of_boundary (hbd_top t ht) (by rw [hEq]; exact hS p hp)
  have hInv_right : ∀ p ∈ S, ContinuousOn (fun t : ℝ => ((γr t - p)⁻¹)) (Set.uIcc (-T) T) := by
    intro p hp
    refine ContinuousOn.inv₀ (hcr.continuousOn.sub continuousOn_const) ?_
    intro t ht hzero
    have hEq : γr t = p := sub_eq_zero.mp hzero
    exact not_mem_openRect_of_boundary (hbd_right t ht) (by rw [hEq]; exact hS p hp)
  have hInv_left : ∀ p ∈ S, ContinuousOn (fun t : ℝ => ((γl t - p)⁻¹)) (Set.uIcc (-T) T) := by
    intro p hp
    refine ContinuousOn.inv₀ (hcl.continuousOn.sub continuousOn_const) ?_
    intro t ht hzero
    have hEq : γl t = p := sub_eq_zero.mp hzero
    exact not_mem_openRect_of_boundary (hbd_left t ht) (by rw [hEq]; exact hS p hp)
  have e_bot := intervalIntegral_add_finset_sum_mul_inv H S c γb a b
    (continuousOn_curve_comp H hH hcb hmap_bot) hInv_bot
  have e_top := intervalIntegral_add_finset_sum_mul_inv H S c γt a b
    (continuousOn_curve_comp H hH hct hmap_top) hInv_top
  have e_right := intervalIntegral_add_finset_sum_mul_inv H S c γr (-T) T
    (continuousOn_curve_comp H hH hcr hmap_right) hInv_right
  have e_left := intervalIntegral_add_finset_sum_mul_inv H S c γl (-T) T
    (continuousOn_curve_comp H hH hcl hmap_left) hInv_left
  unfold rectBoundary
  beta_reduce
  change (∫ x in a..b, (H (γb x) + ∑ p ∈ S, c p * ((γb x - p)⁻¹)))
      - (∫ x in a..b, (H (γt x) + ∑ p ∈ S, c p * ((γt x - p)⁻¹)))
      + I * (∫ y in (-T)..T, (H (γr y) + ∑ p ∈ S, c p * ((γr y - p)⁻¹)))
      - I * (∫ y in (-T)..T, (H (γl y) + ∑ p ∈ S, c p * ((γl y - p)⁻¹)))
    = ((∫ x in a..b, H (γb x)) - (∫ x in a..b, H (γt x))
      + I * (∫ y in (-T)..T, H (γr y)) - I * (∫ y in (-T)..T, H (γl y)))
      + ∑ p ∈ S, c p * (((∫ x in a..b, ((γb x - p)⁻¹)))
        - (∫ x in a..b, ((γt x - p)⁻¹))
        + I * (∫ y in (-T)..T, ((γr y - p)⁻¹))
        - I * (∫ y in (-T)..T, ((γl y - p)⁻¹)))
  rw [e_bot, e_top, e_right, e_left]
  have hsum : (∑ p ∈ S, c p * (((∫ x in a..b, ((γb x - p)⁻¹)) - (∫ x in a..b, ((γt x - p)⁻¹)))
        + I * (∫ y in (-T)..T, ((γr y - p)⁻¹)) - I * (∫ y in (-T)..T, ((γl y - p)⁻¹))))
      = (∑ p ∈ S, c p * (∫ x in a..b, ((γb x - p)⁻¹)))
        - (∑ p ∈ S, c p * (∫ x in a..b, ((γt x - p)⁻¹)))
        + I * (∑ p ∈ S, c p * (∫ y in (-T)..T, ((γr y - p)⁻¹)))
        - I * (∑ p ∈ S, c p * (∫ y in (-T)..T, ((γl y - p)⁻¹))) := by
    have h1 : ∀ p : ℂ, c p * (((∫ x in a..b, ((γb x - p)⁻¹)) - (∫ x in a..b, ((γt x - p)⁻¹)))
        + I * (∫ y in (-T)..T, ((γr y - p)⁻¹)) - I * (∫ y in (-T)..T, ((γl y - p)⁻¹)))
        = (c p * (∫ x in a..b, ((γb x - p)⁻¹)) - c p * (∫ x in a..b, ((γt x - p)⁻¹)))
          + I * (c p * (∫ y in (-T)..T, ((γr y - p)⁻¹)))
          - I * (c p * (∫ y in (-T)..T, ((γl y - p)⁻¹))) := by
      intro p; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  ring




lemma rectBoundary_congr_of_eqOn_boundary (F G : ℂ → ℂ) {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (hFG : ∀ s ∈ closedRect a b T,
      (s.re = a ∨ s.re = b ∨ s.im = -T ∨ s.im = T) → F s = G s) :
    rectBoundary F a b T = rectBoundary G a b T := by
  let γb : ℝ → ℂ := fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * I
  let γt : ℝ → ℂ := fun x : ℝ => (x : ℂ) + (T : ℂ) * I
  let γr : ℝ → ℂ := fun y : ℝ => (b : ℂ) + (y : ℂ) * I
  let γl : ℝ → ℂ := fun y : ℝ => (a : ℂ) + (y : ℂ) * I
  have e_bot : (∫ x in a..b, F (γb x)) = (∫ x in a..b, G (γb x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    exact hFG (γb x) (by simp [γb, closedRect, hx.1, hx.2, hT.le])
      (Or.inr (Or.inr (Or.inl (by simp [γb]))))
  have e_top : (∫ x in a..b, F (γt x)) = (∫ x in a..b, G (γt x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    exact hFG (γt x) (by simp [γt, closedRect, hx.1, hx.2, hT.le])
      (Or.inr (Or.inr (Or.inr (by simp [γt]))))
  have e_right : (∫ y in (-T)..T, F (γr y)) = (∫ y in (-T)..T, G (γr y)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hy
    exact hFG (γr y) (by simp [γr, closedRect, hy.1, hy.2, hab.le])
      (Or.inr (Or.inl (by simp [γr])))
  have e_left : (∫ y in (-T)..T, F (γl y)) = (∫ y in (-T)..T, G (γl y)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hy
    exact hFG (γl y) (by simp [γl, closedRect, hy.1, hy.2, hab.le])
      (Or.inl (by simp [γl]))
  unfold rectBoundary
  beta_reduce
  change (∫ x in a..b, F (γb x)) - (∫ x in a..b, F (γt x))
      + I * (∫ y in (-T)..T, F (γr y)) - I * (∫ y in (-T)..T, F (γl y)) =
    (∫ x in a..b, G (γb x)) - (∫ x in a..b, G (γt x))
      + I * (∫ y in (-T)..T, G (γr y)) - I * (∫ y in (-T)..T, G (γl y))
  rw [e_bot, e_top, e_right, e_left]

theorem rectBoundary_eq_sum_residues (F H : ℂ → ℂ) {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (S : Finset ℂ) (c : ℂ → ℂ) (hS : ∀ p ∈ S, p ∈ openRect a b T)
    (Hcont : ContinuousOn H (closedRect a b T))
    (Hdiff : DifferentiableOn ℂ H (openRect a b T))
    (HF : ∀ s ∈ closedRect a b T, s ∉ S → F s = H s + ∑ p ∈ S, c p / (s - p)) :
    rectBoundary F a b T = 2 * Real.pi * I * ∑ p ∈ S, c p := by
  set G : ℂ → ℂ := fun s => H s + ∑ p ∈ S, c p / (s - p)
  have hFG : rectBoundary F a b T = rectBoundary G a b T := by
    apply rectBoundary_congr_of_eqOn_boundary F G hab hT
    intro s hs hbd
    apply HF s hs
    intro hsS
    exact not_mem_openRect_of_boundary hbd (hS s hsS)
  rw [hFG]
  have hlin := rectBoundary_add_sum_boundary H S c hab hT Hcont hS
  have hG : rectBoundary G a b T =
      rectBoundary H a b T + ∑ p ∈ S, c p * rectBoundary (fun s => (s - p)⁻¹) a b T := by
    simpa [G, div_eq_mul_inv] using hlin
  rw [hG, rectBoundary_eq_zero_of_continuousOn_of_differentiableOn H hab hT Hcont Hdiff]
  have hres : ∀ p ∈ S, rectBoundary (fun s : ℂ => (s - p)⁻¹) a b T = 2 * Real.pi * I := by
    intro p hp
    have hp' := hS p hp
    exact rectBoundary_inv_sub p hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2
  rw [Finset.sum_congr rfl (fun p hp => by rw [hres p hp])]
  have h0 : (0 : ℂ) + ∑ p ∈ S, c p * (2 * Real.pi * I) = ∑ p ∈ S, c p * (2 * Real.pi * I) := by
    rw [zero_add]
  have h1 : (2 * Real.pi * I) * ∑ p ∈ S, c p = ∑ p ∈ S, (2 * Real.pi * I) * c p := by
    rw [Finset.mul_sum]
  rw [h0, h1]
  exact Finset.sum_congr rfl (fun p _ => by ring)




lemma isOpen_openRect (a b T : ℝ) : IsOpen (openRect a b T) := by
  have h1 : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {s : ℂ | s.re < b} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {s : ℂ | -T < s.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {s : ℂ | s.im < T} := isOpen_lt Complex.continuous_im continuous_const
  have h12 : IsOpen ({s : ℂ | a < s.re} ∩ {s : ℂ | s.re < b}) := h1.inter h2
  have h34 : IsOpen ({s : ℂ | -T < s.im} ∩ {s : ℂ | s.im < T}) := h3.inter h4
  simpa [openRect, Set.setOf_and, Set.inter_assoc] using h12.inter h34

lemma isOpen_diff_finset {U : Set ℂ} (hU : IsOpen U) (S : Finset ℂ) :
    IsOpen (U \ (S : Set ℂ)) := by
  have hclosed : IsClosed ((S : Set ℂ)) := S.finite_toSet.isClosed
  simpa [Set.diff_eq] using hU.inter hclosed.isOpen_compl

lemma exists_extension_finset {U : Set ℂ} (hU : IsOpen U) (S : Finset ℂ) (hSU : ∀ p ∈ S, p ∈ U)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hbdd : ∀ p ∈ S, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, ‖f z‖ ≤ C) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ ∀ z, z ∉ S → H z = f z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
      refine ⟨f, ?_, by simp⟩
      simpa using hd
  | insert p S hpS ih =>
      have hSsub : ∀ q ∈ S, q ∈ U := fun q hq => hSU q (Finset.mem_insert_of_mem hq)
      have hpU : p ∈ U := hSU p (Finset.mem_insert_self p S)
      obtain ⟨C, hC⟩ := hbdd p (Finset.mem_insert_self p S)
      rw [eventually_nhdsWithin_iff] at hC
      obtain ⟨W, hWC, hWopen, hpW⟩ := eventually_nhds_iff.mp hC
      let V : Set ℂ := W ∩ U ∩ {z : ℂ | z ∉ S}
      have hSoo : IsOpen {z : ℂ | z ∉ S} := by
        have hclosed : IsClosed ((S : Set ℂ)) := S.finite_toSet.isClosed
        exact hclosed.isOpen_compl
      have hVopen : IsOpen V := (hWopen.inter hU).inter hSoo
      have hpV : p ∈ V := ⟨⟨hpW, hpU⟩, by simpa using hpS⟩
      have hVmem : V ∈ 𝓝 p := hVopen.mem_nhds hpV
      have hdiffV : DifferentiableOn ℂ f (V \ {p}) :=
        hd.mono (fun z hz => by
          rw [Set.mem_sdiff, Set.mem_singleton_iff] at hz
          obtain ⟨⟨⟨hzW, hzU⟩, hznotS⟩, hzp⟩ := hz
          rw [Set.mem_sdiff]
          refine ⟨hzU, ?_⟩
          rw [Finset.mem_coe, Finset.mem_insert, not_or]
          exact ⟨hzp, hznotS⟩)
      have hbddV : BddAbove (norm ∘ f '' (V \ {p})) := by
        refine ⟨C, ?_⟩
        rintro y ⟨z, hz, rfl⟩
        rw [Set.mem_sdiff, Set.mem_singleton_iff] at hz
        obtain ⟨⟨⟨hzW, hzU⟩, hznotS⟩, hzp⟩ := hz
        exact hWC z hzW hzp
      let f1 : ℂ → ℂ := Function.update f p (limUnder (𝓝[≠] p) f)
      have hdiff1V : DifferentiableOn ℂ f1 V := by
        have h := Complex.differentiableOn_update_limUnder_of_bddAbove (f := f) (s := V) (c := p)
          hVmem hdiffV hbddV
        simpa [f1] using h
      have hf1_eq : ∀ z, z ≠ p → f1 z = f z := fun z hz => Function.update_of_ne hz _ _
      have hd1 : DifferentiableOn ℂ f1 (U \ (S : Set ℂ)) := by
        have hopenUS : IsOpen (U \ (S : Set ℂ)) := isOpen_diff_finset hU S
        intro z hz
        rw [Set.mem_sdiff] at hz
        obtain ⟨hzU, hznotS⟩ := hz
        have hzmem : z ∈ U \ (S : Set ℂ) := ⟨hzU, hznotS⟩
        by_cases hzp : z = p
        · subst hzp
          exact (hdiff1V.differentiableAt hVmem).differentiableWithinAt
        · have hloc : f1 =ᶠ[𝓝 z] f := by
            filter_upwards [isOpen_ne.mem_nhds hzp] with w hw
            exact hf1_eq w hw
          have hmem : z ∈ U \ ((insert p S : Finset ℂ) : Set ℂ) := by
            rw [Set.mem_sdiff]
            refine ⟨hzU, ?_⟩
            rw [Finset.mem_coe, Finset.mem_insert, not_or]
            exact ⟨hzp, hznotS⟩
          have hfz : DifferentiableAt ℂ f z :=
            hd.differentiableAt ((isOpen_diff_finset hU (insert p S)).mem_nhds hmem)
          exact (hfz.congr_of_eventuallyEq hloc).differentiableWithinAt
      have hbdd1 : ∀ q ∈ S, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] q, ‖f1 z‖ ≤ C := by
        intro q hq
        obtain ⟨Cq, hCq⟩ := hbdd q (Finset.mem_insert_of_mem hq)
        have hqp : q ≠ p := fun h => hpS (h ▸ hq)
        refine ⟨Cq, ?_⟩
        have hne : ∀ᶠ z in 𝓝[≠] q, z ≠ p :=
          nhdsWithin_le_nhds (isOpen_ne.mem_nhds hqp)
        filter_upwards [hCq, hne] with z hz hzne
        simpa [hf1_eq z hzne] using hz
      obtain ⟨H, hHdiff, hHeq⟩ := ih (f := f1) hSsub hd1 hbdd1
      refine ⟨H, hHdiff, ?_⟩
      intro z hz
      have hz' : z ≠ p ∧ z ∉ S := by
        simp only [Finset.mem_insert, not_or] at hz
        exact hz
      exact (hHeq z hz'.2).trans (hf1_eq z hz'.1)
end RectTest
