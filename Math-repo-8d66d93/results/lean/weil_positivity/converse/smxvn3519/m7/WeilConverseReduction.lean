import WeilExplicitFormula

open Real Filter MeasureTheory Complex
open scoped Topology Convolution ContDiff

open Classical

namespace WeilConverseReduction

open WeilEF

/-! ## Elementary test-function constructions -/

/-- The symmetrized translate `f_R(u) = φ(u - R) + φ(u + R)` of a test function `φ`. -/
noncomputable def translateSymm (φ : ℝ → ℝ) (R : ℝ) : ℝ → ℝ :=
  fun u => φ (u - R) + φ (u + R)

lemma evenRealTest_translateSymm {φ : ℝ → ℝ} (hφ : EvenRealTest φ) (R : ℝ) :
    EvenRealTest (translateSymm φ R) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold translateSymm
    exact (hφ.contDiff.comp (contDiff_id.sub contDiff_const)).add
      (hφ.contDiff.comp (contDiff_id.add contDiff_const))
  · unfold translateSymm
    obtain ⟨r, hr0, hr⟩ := hφ.exists_support_radius
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) (|R| + r)) ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_contra hbig
    push Not at hbig
    have huR : |u| > |R| + r := hbig
    have h1 : φ (u - R) = 0 := by
      apply hr
      have : |u - R| ≥ |u| - |R| := abs_sub_abs_le_abs_sub u R
      linarith
    have h2 : φ (u + R) = 0 := by
      apply hr
      have : |u + R| ≥ |u| - |R| := by
        have := abs_sub_abs_le_abs_sub u (-R)
        simpa [sub_eq_add_neg, abs_neg, add_comm] using this
      linarith
    exact hu (by simp [h1, h2])
  · intro u
    unfold translateSymm
    rw [show -u - R = -(u + R) by ring, hφ.even (u + R),
      show -u + R = -(u - R) by ring, hφ.even (u - R)]
    ring

lemma integrable_shift_mul_exp {φ : ℝ → ℝ} (hφ : EvenRealTest φ) (R : ℝ) (s : ℂ) :
    Integrable (fun u : ℝ => (φ (u - R) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
  obtain ⟨r, hr0, hr⟩ := hφ.exists_support_radius
  have hcontφ : Continuous φ := hφ.continuous
  have hcs : HasCompactSupport (fun u : ℝ => φ (u - R)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) (|R| + r)) ?_
    intro u hu
    rw [Function.mem_support] at hu
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_contra h
    push Not at h
    exact hu (hr (u - R) (by
      have := abs_sub_abs_le_abs_sub u R
      linarith))
  have hcont : Continuous (fun u : ℝ =>
      (φ (u - R) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
    exact (Complex.continuous_ofReal.comp (hcontφ.comp (continuous_id.sub continuous_const))).mul
      (by fun_prop)
  have hcs' : HasCompactSupport (fun u : ℝ =>
      (φ (u - R) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
    have := hcs.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
    exact this.mul_right
  exact hcont.integrable_of_hasCompactSupport hcs'

lemma integrable_shift_mul_exp_add {φ : ℝ → ℝ} (hφ : EvenRealTest φ) (R : ℝ) (s : ℂ) :
    Integrable (fun u : ℝ => (φ (u + R) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
  obtain ⟨r, hr0, hr⟩ := hφ.exists_support_radius
  have hcontφ : Continuous φ := hφ.continuous
  have hcs : HasCompactSupport (fun u : ℝ => φ (u + R)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) (|R| + r)) ?_
    intro u hu
    rw [Function.mem_support] at hu
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_contra h
    push Not at h
    apply hu
    apply hr
    have habs := abs_sub_abs_le_abs_sub u (-R)
    simp only [abs_neg, sub_neg_eq_add] at habs
    linarith
  have hcont : Continuous (fun u : ℝ =>
      (φ (u + R) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
    exact (Complex.continuous_ofReal.comp (hcontφ.comp (continuous_id.add continuous_const))).mul
      (by fun_prop)
  have hcs' : HasCompactSupport (fun u : ℝ =>
      (φ (u + R) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
    have := hcs.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
    exact this.mul_right
  exact hcont.integrable_of_hasCompactSupport hcs'

/-- The Mellin transform of the symmetrized translate factors through `cosh`. -/
theorem Phi_translateSymm {φ : ℝ → ℝ} (hφ : EvenRealTest φ) (R : ℝ) (s : ℂ) :
    Phi (translateSymm φ R) s =
      (Complex.exp ((s - 1 / 2) * (R : ℂ)) +
        Complex.exp (-((s - 1 / 2) * (R : ℂ)))) * Phi φ s := by
  set a : ℂ := s - 1 / 2 with ha
  have h1 := integrable_shift_mul_exp hφ R s
  have h2 := integrable_shift_mul_exp_add hφ R s
  have hsplit : Phi (translateSymm φ R) s =
      (∫ u : ℝ, (φ (u - R) : ℂ) * Complex.exp (a * (u : ℂ)))
        + (∫ u : ℝ, (φ (u + R) : ℂ) * Complex.exp (a * (u : ℂ))) := by
    simp only [Phi, translateSymm]
    have hEq : (fun u : ℝ => ((φ (u - R) : ℝ) + φ (u + R) : ℝ) * Complex.exp ((s - 1 / 2) * (u : ℂ)))
        = fun u : ℝ => (φ (u - R) : ℂ) * Complex.exp (a * (u : ℂ))
            + (φ (u + R) : ℂ) * Complex.exp (a * (u : ℂ)) := by
      ext u
      simp [a, Complex.ofReal_add, add_mul]
    rw [hEq]
    exact integral_add h1 h2
  have hphi : Phi φ s = ∫ x : ℝ, (φ x : ℂ) * Complex.exp (a * (x : ℂ)) := by
    simp only [Phi, ← ha]
  have hfirst : (∫ u : ℝ, (φ (u - R) : ℂ) * Complex.exp (a * (u : ℂ)))
      = Complex.exp (a * (R : ℂ)) * Phi φ s := by
    have hEq : (fun u : ℝ => (φ (u - R) : ℂ) * Complex.exp (a * (u : ℂ)))
        = fun u : ℝ => Complex.exp (a * (R : ℂ)) *
            ((φ (u - R) : ℂ) * Complex.exp (a * ((u - R : ℝ) : ℂ))) := by
      ext u
      have hu : (u : ℂ) = (R : ℂ) + ((u - R : ℝ) : ℂ) := by push_cast; ring
      rw [hu, mul_add, Complex.exp_add]
      ring
    rw [hEq, integral_const_mul]
    have htrans := integral_sub_right_eq_self (μ := volume)
      (fun x : ℝ => (φ x : ℂ) * Complex.exp (a * (x : ℂ))) R
    rw [htrans, ← hphi]
  have hsecond : (∫ u : ℝ, (φ (u + R) : ℂ) * Complex.exp (a * (u : ℂ)))
      = Complex.exp (-(a * (R : ℂ))) * Phi φ s := by
    have hEq : (fun u : ℝ => (φ (u + R) : ℂ) * Complex.exp (a * (u : ℂ)))
        = fun u : ℝ => Complex.exp (-(a * (R : ℂ))) *
            ((φ (u + R) : ℂ) * Complex.exp (a * ((u + R : ℝ) : ℂ))) := by
      ext u
      have hu : (u : ℂ) = -((R : ℂ)) + ((u + R : ℝ) : ℂ) := by push_cast; ring
      rw [hu]
      have haux : a * (-((R : ℂ)) + ((u + R : ℝ) : ℂ)) = -(a * (R : ℂ)) + a * ((u + R : ℝ) : ℂ) := by ring
      rw [haux, Complex.exp_add]
      ring
    rw [hEq, integral_const_mul]
    have htrans := integral_add_right_eq_self (μ := volume)
      (fun x : ℝ => (φ x : ℂ) * Complex.exp (a * (x : ℂ))) R
    rw [htrans, ← hphi]
  rw [hsplit, hfirst, hsecond]
  ring

/-! ## Phases of `Φ` under differentiation -/

lemma contDiff_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  rw [iteratedDeriv_eq_iterate]
  exact hf.iterate_deriv n

lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv

lemma even_iteratedDeriv {f : ℝ → ℝ} (hf : Function.Even f) {n : ℕ} (hn : Even n) :
    Function.Even (iteratedDeriv n f) := by
  intro x
  have hcomp : (fun y : ℝ => f (-y)) = f := funext hf
  have h := iteratedDeriv_comp_neg (𝕜 := ℝ) n f x
  rw [hcomp] at h
  have hsign : ((-1 : ℝ) ^ n) = 1 := hn.neg_one_pow
  rw [hsign, one_smul] at h
  exact h.symm

lemma integrable_mul_exp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (s : ℂ) :
    Integrable (fun u : ℝ => (f u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
  have hcont : Continuous (fun u : ℝ => (f u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
    exact (Complex.continuous_ofReal.comp hf.continuous).mul (by fun_prop)
  have hcs' : HasCompactSupport (fun u : ℝ => (f u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
    have := hcs.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
    exact this.mul_right
  exact hcont.integrable_of_hasCompactSupport hcs'

lemma integrable_iteratedDeriv_mul_exp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcs : HasCompactSupport f) (n : ℕ) (s : ℂ) :
    Integrable (fun u : ℝ => ((iteratedDeriv (𝕜 := ℝ) n f u : ℝ) : ℂ) *
      Complex.exp ((s - 1 / 2) * (u : ℂ))) :=
  integrable_mul_exp (contDiff_iteratedDeriv hf n) (hasCompactSupport_iteratedDeriv hcs n) s

/-- Integration by parts: `Φ(f') = -(s - 1/2) Φ(f)`. -/
theorem Phi_deriv_of_contDiff_hasCompactSupport {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (s : ℂ) :
    Phi (deriv f) s = -(s - 1 / 2) * Phi f s := by
  set a : ℂ := s - 1 / 2 with ha
  let u : ℝ → ℂ := fun x => (f x : ℂ)
  let v : ℝ → ℂ := fun x => Complex.exp (a * (x : ℂ))
  let u' : ℝ → ℂ := fun x => ((deriv (𝕜 := ℝ) f x : ℝ) : ℂ)
  let v' : ℝ → ℂ := fun x => a * Complex.exp (a * (x : ℂ))
  have hderiv_f : ∀ x : ℝ, HasDerivAt u (u' x) x := by
    intro x
    have hfd : DifferentiableAt ℝ f x := (hf.differentiable (by simp)) x
    exact (hfd.hasDerivAt).ofReal_comp
  have hderiv_v : ∀ x : ℝ, HasDerivAt v (v' x) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ => a * (y : ℂ)) a x := by
      have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := (hasDerivAt_id x).ofReal_comp
      simpa using h1.const_mul a
    have hcomp := (Complex.hasDerivAt_exp (a * (x : ℂ))).comp x hlin
    have hcomp' : HasDerivAt (fun y : ℝ => Complex.exp (a * (y : ℂ)))
        (Complex.exp (a * (x : ℂ)) * a) x := by
      simpa [Function.comp_def] using hcomp
    convert hcomp' using 1
    simp [v']
    ring
  have hf'contDiff : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hf'cs : HasCompactSupport (deriv f) := hcs.deriv
  have huv' : Integrable (u * v') := by
    have h := integrable_mul_exp hf hcs s
    have hfun : (fun x : ℝ => u x * v' x) =
        fun x : ℝ => a * ((f x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ))) := by
      ext x
      simp only [u, v', a]
      ring
    change Integrable (fun x : ℝ => u x * v' x)
    rw [hfun]
    exact h.const_mul a
  have hu'v : Integrable (u' * v) := by
    have h := integrable_mul_exp hf'contDiff hf'cs s
    have hfun : (fun x : ℝ => u' x * v x) =
        fun x : ℝ => ((deriv (𝕜 := ℝ) f x : ℝ) : ℂ) *
          Complex.exp ((s - 1 / 2) * (x : ℂ)) := by
      ext x
      simp only [u', v, a]
    change Integrable (fun x : ℝ => u' x * v x)
    rw [hfun]
    exact h
  have huv : Integrable (u * v) := by
    have h := integrable_mul_exp hf hcs s
    have hfun : (fun x : ℝ => u x * v x) =
        fun x : ℝ => (f x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ)) := by
      ext x
      simp only [u, v, a]
    change Integrable (fun x : ℝ => u x * v x)
    rw [hfun]
    exact h
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (v := v) (u' := u') (v' := v')
    (fun x _ => hderiv_f x) (fun x _ => hderiv_v x) huv' hu'v huv
  have hleft : (∫ x : ℝ, u x * v' x) = a * Phi f s := by
    have hEq : (fun x : ℝ => u x * v' x) = fun x : ℝ => a * ((f x : ℂ) * Complex.exp (a * (x : ℂ))) := by
      ext x; simp [u, v', a]; ring
    rw [hEq, integral_const_mul]
    congr 1
  have hright : (∫ x : ℝ, u' x * v x) = Phi (deriv f) s := by
    simp only [Phi, u', v, ← ha]
  rw [hleft, hright] at hibp
  -- hibp : a * Phi f s = -Phi (deriv f) s
  have hsign : Phi (deriv f) s = -(a * Phi f s) := by
    linear_combination hibp
  rw [hsign, ha]
  ring

/-- Iterated integration by parts: `Φ(f^{(n)}) = (-(s - 1/2))^n Φ(f)`. -/
theorem Phi_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    (n : ℕ) (s : ℂ) :
    Phi (iteratedDeriv n f) s = (-(s - 1 / 2)) ^ n * Phi f s := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      rw [Phi_deriv_of_contDiff_hasCompactSupport (contDiff_iteratedDeriv hf n)
        (hasCompactSupport_iteratedDeriv hcs n) s, ih]
      ring

/-! ## Differential factors killing finitely many symmetry orbits of zeros -/

/-- The real constant-coefficient differential operator corresponding to
`z ↦ (z^2 - w^2)(\bar z^2 - w^2)` in the Mellin variable `w = s - 1/2`. -/
noncomputable def factorOperator (z : ℂ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun u => iteratedDeriv 4 f u - (2 * (z ^ 2).re) * iteratedDeriv 2 f u +
    (‖z‖ ^ 4) * f u

lemma tsupport_iteratedDeriv_subset (f : ℝ → ℝ) (n : ℕ) :
    tsupport (iteratedDeriv (𝕜 := ℝ) n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih

lemma support_factorOperator_subset (z : ℂ) (f : ℝ → ℝ) :
    Function.support (factorOperator z f) ⊆ tsupport f := by
  intro u hu
  by_contra hnot
  have h4 : iteratedDeriv 4 f u = 0 := by
    by_contra hne
    exact hnot (tsupport_iteratedDeriv_subset f 4 (subset_tsupport _ (Function.mem_support.mpr hne)))
  have h2 : iteratedDeriv 2 f u = 0 := by
    by_contra hne
    exact hnot (tsupport_iteratedDeriv_subset f 2 (subset_tsupport _ (Function.mem_support.mpr hne)))
  have h0 : f u = 0 := by
    by_contra hne
    exact hnot (subset_tsupport f (Function.mem_support.mpr hne))
  exact hu (by simp [factorOperator, h4, h2, h0])

lemma evenRealTest_factorOperator {f : ℝ → ℝ} (hf : EvenRealTest f) (z : ℂ) :
    EvenRealTest (factorOperator z f) := by
  refine ⟨?_, ?_, ?_⟩
  · have h4 := contDiff_iteratedDeriv hf.contDiff 4
    have h2 := contDiff_iteratedDeriv hf.contDiff 2
    have hc2 : ContDiff ℝ ∞ (fun u : ℝ => (2 * (z ^ 2).re) * iteratedDeriv 2 f u) :=
      contDiff_const.mul h2
    have hc0 : ContDiff ℝ ∞ (fun u : ℝ => (‖z‖ ^ 4) * f u) :=
      contDiff_const.mul hf.contDiff
    exact (h4.sub hc2).add hc0
  · exact HasCompactSupport.of_support_subset_isCompact hf.compact_support.isCompact
      (support_factorOperator_subset z f)
  · intro u
    simp only [factorOperator]
    rw [even_iteratedDeriv hf.even (by decide : Even 4) u,
      even_iteratedDeriv hf.even (by decide : Even 2) u, hf.even u]

lemma poly_factor (z w : ℂ) :
    w ^ 4 - ((2 * (z ^ 2).re : ℝ) : ℂ) * w ^ 2 + ((‖z‖ ^ 4 : ℝ) : ℂ) =
      (w ^ 2 - z ^ 2) * (w ^ 2 - (starRingEnd ℂ z) ^ 2) := by
  have h1 : z ^ 2 + (starRingEnd ℂ z) ^ 2 = ((2 * (z ^ 2).re : ℝ) : ℂ) := by
    have h := Complex.add_conj (z ^ 2)
    simpa [map_pow] using h
  have h2 : z ^ 2 * (starRingEnd ℂ z) ^ 2 = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
    have h : z ^ 2 * (starRingEnd ℂ z) ^ 2 = ((Complex.normSq z : ℝ) : ℂ) ^ 2 := by
      calc z ^ 2 * (starRingEnd ℂ z) ^ 2 = (z * (starRingEnd ℂ z)) ^ 2 := by ring
        _ = ((Complex.normSq z : ℝ) : ℂ) ^ 2 := by rw [Complex.mul_conj]
    rw [h]
    norm_cast
    rw [Complex.normSq_eq_norm_sq]
    ring
  rw [← h1, ← h2]
  ring

lemma Phi_factorOperator {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    (z : ℂ) (s : ℂ) :
    Phi (factorOperator z f) s =
      ((s - 1 / 2) ^ 4 - ((2 * (z ^ 2).re : ℝ) : ℂ) * (s - 1 / 2) ^ 2 +
        ((‖z‖ ^ 4 : ℝ) : ℂ)) * Phi f s := by
  set a : ℂ := s - 1 / 2 with ha
  have h4int := integrable_iteratedDeriv_mul_exp hf hcs 4 s
  have h2int := integrable_iteratedDeriv_mul_exp hf hcs 2 s
  have h0int := integrable_mul_exp hf hcs s
  have hc2int : Integrable (fun u : ℝ =>
      ((2 * (z ^ 2).re : ℝ) : ℂ) *
        (((iteratedDeriv (𝕜 := ℝ) 2 f u : ℝ) : ℂ) *
          Complex.exp ((s - 1 / 2) * (u : ℂ)))) :=
    h2int.const_mul (((2 * (z ^ 2).re : ℝ) : ℂ))
  have hc0int : Integrable (fun u : ℝ =>
      ((‖z‖ ^ 4 : ℝ) : ℂ) *
        (((f u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)))) :=
    h0int.const_mul ((‖z‖ ^ 4 : ℝ) : ℂ)
  have hlin : Phi (factorOperator z f) s =
      Phi (iteratedDeriv 4 f) s -
        ((2 * (z ^ 2).re : ℝ) : ℂ) * Phi (iteratedDeriv 2 f) s +
        ((‖z‖ ^ 4 : ℝ) : ℂ) * Phi f s := by
    simp only [Phi, factorOperator]
    have hEq : (fun u : ℝ =>
        (((iteratedDeriv (𝕜 := ℝ) 4 f u : ℝ) -
            ((2 * (z ^ 2).re) * iteratedDeriv (𝕜 := ℝ) 2 f u) +
            (‖z‖ ^ 4) * f u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)))
        = fun u : ℝ =>
            ((iteratedDeriv (𝕜 := ℝ) 4 f u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))
            - ((2 * (z ^ 2).re : ℝ) : ℂ) *
                (((iteratedDeriv (𝕜 := ℝ) 2 f u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)))
            + ((‖z‖ ^ 4 : ℝ) : ℂ) *
                (((f u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
      ext u
      push_cast
      ring
    rw [hEq]
    rw [integral_add]
    · rw [integral_sub]
      · rw [integral_const_mul, integral_const_mul]
      · exact h4int
      · exact hc2int
    · exact h4int.sub hc2int
    · exact hc0int
  rw [hlin]
  have h4 := Phi_iteratedDeriv hf hcs 4 s
  have h2 := Phi_iteratedDeriv hf hcs 2 s
  rw [h4, h2]
  have hpow4 : (-(s - 1 / 2)) ^ 4 = (s - 1 / 2) ^ 4 := by ring
  have hpow2 : (-(s - 1 / 2)) ^ 2 = (s - 1 / 2) ^ 2 := by ring
  rw [hpow4, hpow2]
  ring

/-- Apply the orbit-killing differential factors corresponding to a list of shifts `z`. -/
noncomputable def applyFactors : List ℂ → (ℝ → ℝ) → (ℝ → ℝ)
  | [], f => f
  | z :: zs, f => factorOperator z (applyFactors zs f)

lemma evenRealTest_applyFactors {f : ℝ → ℝ} (hf : EvenRealTest f) (L : List ℂ) :
    EvenRealTest (applyFactors L f) := by
  induction L with
  | nil => exact hf
  | cons z zs ih => exact evenRealTest_factorOperator ih z

/-- The factor polynomial `(w^2-z^2)(w^2-\bar z^2)` at `w = s-1/2`. -/
noncomputable def orbitPoly (z s : ℂ) : ℂ :=
  ((s - 1 / 2) ^ 2 - z ^ 2) * ((s - 1 / 2) ^ 2 - (starRingEnd ℂ z) ^ 2)

lemma Phi_applyFactors {f : ℝ → ℝ} (hf : EvenRealTest f) (L : List ℂ) (s : ℂ) :
    Phi (applyFactors L f) s = (L.map (fun z => orbitPoly z s)).prod * Phi f s := by
  induction L with
  | nil => simp [applyFactors]
  | cons z zs ih =>
      have hzs : EvenRealTest (applyFactors zs f) := evenRealTest_applyFactors hf zs
      change Phi (factorOperator z (applyFactors zs f)) s = _
      rw [Phi_factorOperator hzs.contDiff hzs.compact_support z s,
        poly_factor z (s - 1 / 2), ih]
      simp only [orbitPoly, List.map_cons, List.prod_cons]
      ring

lemma list_prod_map_eq_zero_of_mem {L : List ℂ} {z : ℂ} (hz : z ∈ L) (P : ℂ → ℂ)
    (hP : P z = 0) : (L.map P).prod = 0 := by
  induction L with
  | nil => cases hz
  | cons a as ih =>
      rcases List.mem_cons.mp hz with rfl | hmem
      · simp [hP]
      · simp [ih hmem]

lemma list_prod_map_ne_zero {L : List ℂ} {P : ℂ → ℂ} (h : ∀ z ∈ L, P z ≠ 0) :
    (L.map P).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (h a (by simp)) (ih (fun z hz => h z (by simp [hz])))

lemma orbitPoly_eq_zero_of_eq (z s : ℂ) (hs : s - 1 / 2 = z) : orbitPoly z s = 0 := by
  unfold orbitPoly
  rw [hs]
  ring

lemma orbitPoly_ne_zero {a z : ℂ} (h1 : a ≠ z) (h2 : a ≠ -z)
    (h3 : a ≠ starRingEnd ℂ z) (h4 : a ≠ -(starRingEnd ℂ z)) :
    ((a ^ 2 - z ^ 2) * (a ^ 2 - (starRingEnd ℂ z) ^ 2)) ≠ 0 := by
  rw [mul_ne_zero_iff]
  constructor
  · have h : a ^ 2 - z ^ 2 = (a - z) * (a + z) := by ring
    rw [h, mul_ne_zero_iff]
    exact ⟨sub_ne_zero.mpr h1, fun hz => h2 (by linear_combination hz)⟩
  · have h : a ^ 2 - (starRingEnd ℂ z) ^ 2 =
        (a - starRingEnd ℂ z) * (a + starRingEnd ℂ z) := by ring
    rw [h, mul_ne_zero_iff]
    exact ⟨sub_ne_zero.mpr h3, fun hz => h4 (by linear_combination hz)⟩

/-! ## A seed test function with `Φ(ρ) ≠ 0` -/

/-- Standard smooth bump supported in `(-2, 2)` and equal to `1` on `[-1, 1]`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

lemma bump_apply_zero : bump 0 = 1 := by
  have h := bump.one_of_mem_closedBall (x := (0 : ℝ)) (by simpa using bump.rIn_pos.le)
  simpa using h

lemma bump_even : Function.Even bump := fun x => bump.neg x

/-- `u ↦ bump(u) cos(t u)` is an even real test function. -/
noncomputable def cosTest (t : ℝ) : ℝ → ℝ := fun u => bump u * Real.cos (t * u)

lemma cosTest_contDiff (t : ℝ) : ContDiff ℝ ∞ (cosTest t) := by
  unfold cosTest
  exact bump.contDiff.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

lemma cosTest_hasCompactSupport (t : ℝ) : HasCompactSupport (cosTest t) := by
  unfold cosTest
  exact bump.hasCompactSupport.mul_right

lemma cosTest_even (t : ℝ) : Function.Even (cosTest t) := by
  intro u
  unfold cosTest
  rw [bump_even u]
  congr 1
  rw [mul_neg, Real.cos_neg]

lemma cosTest_evenRealTest (t : ℝ) : EvenRealTest (cosTest t) :=
  ⟨cosTest_contDiff t, cosTest_hasCompactSupport t, cosTest_even t⟩

/-- The real part of `Φ` at `ρ` for the seed `cosTest ρ.im` is a nonnegative
compactly supported integral. -/
lemma re_cosTest_mul_exp (ρ : ℂ) (u : ℝ) :
    (((cosTest ρ.im u : ℝ) : ℂ) * Complex.exp ((ρ - 1 / 2) * (u : ℂ))).re =
      bump u * Real.exp ((ρ.re - 1 / 2) * u) * (Real.cos (ρ.im * u)) ^ 2 := by
  have harg : (ρ - 1 / 2) * (u : ℂ) =
      (((ρ.re - 1 / 2) * u : ℝ) : ℂ) + (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im]
    · simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im]
  rw [harg, Complex.exp_add, Complex.exp_ofReal_mul_I]
  have hA : Complex.exp (((ρ.re - 1 / 2) * u : ℝ) : ℂ) =
      ((Real.exp ((ρ.re - 1 / 2) * u) : ℝ) : ℂ) := by simp
  rw [hA]
  simp only [cosTest, Complex.ofReal_mul, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma re_Phi_cosTest (ρ : ℂ) :
    (Phi (cosTest ρ.im) ρ).re =
      ∫ u : ℝ, bump u * Real.exp ((ρ.re - 1 / 2) * u) * (Real.cos (ρ.im * u)) ^ 2 := by
  have hint := integrable_Phi_integrand (cosTest_evenRealTest ρ.im) ρ
  simp only [Phi]
  change Complex.reCLM (∫ u : ℝ, (cosTest ρ.im u : ℂ) * Complex.exp ((ρ - 1 / 2) * u)) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  congr 1 with u
  exact re_cosTest_mul_exp ρ u

lemma integral_bump_exp_cos_sq_pos (β γ : ℝ) :
    0 < ∫ u : ℝ, bump u * Real.exp ((β - 1 / 2) * u) * (Real.cos (γ * u)) ^ 2 := by
  have hcont : Continuous (fun u : ℝ =>
      bump u * Real.exp ((β - 1 / 2) * u) * (Real.cos (γ * u)) ^ 2) := by
    exact (bump.continuous.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)
  have hcs : HasCompactSupport (fun u : ℝ =>
      bump u * Real.exp ((β - 1 / 2) * u) * (Real.cos (γ * u)) ^ 2) := by
    have h1 : HasCompactSupport (fun u : ℝ => bump u) := bump.hasCompactSupport
    exact (h1.mul_right (f' := fun u => Real.exp ((β - 1 / 2) * u))).mul_right
  have hnonneg : 0 ≤ fun u : ℝ =>
      bump u * Real.exp ((β - 1 / 2) * u) * (Real.cos (γ * u)) ^ 2 := by
    intro u
    have hb : 0 ≤ bump u := bump.nonneg
    positivity
  have hne : (fun u : ℝ =>
      bump u * Real.exp ((β - 1 / 2) * u) * (Real.cos (γ * u)) ^ 2) 0 ≠ 0 := by
    simp [bump_apply_zero]
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs hnonneg hne

lemma Phi_cosTest_ne_zero (ρ : ℂ) : Phi (cosTest ρ.im) ρ ≠ 0 := by
  intro h
  have hre := re_Phi_cosTest ρ
  rw [h] at hre
  simp at hre
  have hpos := integral_bump_exp_cos_sq_pos ρ.re ρ.im
  linarith

/-! ## The symmetry orbit of a zero -/

/-- The symmetry orbit of `ρ₀` under `ρ ↦ 1 - ρ` and `ρ ↦ conj ρ`. -/
noncomputable def orbitFinset (ρ₀ : ℂ) : Finset ℂ :=
  {ρ₀, 1 - ρ₀, starRingEnd ℂ ρ₀, 1 - starRingEnd ℂ ρ₀}

lemma mem_orbitFinset {ρ₀ ρ : ℂ} :
    ρ ∈ orbitFinset ρ₀ ↔
      ρ = ρ₀ ∨ ρ = 1 - ρ₀ ∨ ρ = starRingEnd ℂ ρ₀ ∨ ρ = 1 - starRingEnd ℂ ρ₀ := by
  simp [orbitFinset]

lemma orbitFinset_distinct {ρ₀ : ℂ} (hre : ρ₀.re ≠ 1 / 2) (him : ρ₀.im ≠ 0) :
    ρ₀ ≠ 1 - ρ₀ ∧ ρ₀ ≠ starRingEnd ℂ ρ₀ ∧ ρ₀ ≠ 1 - starRingEnd ℂ ρ₀ ∧
      1 - ρ₀ ≠ starRingEnd ℂ ρ₀ ∧ 1 - ρ₀ ≠ 1 - starRingEnd ℂ ρ₀ ∧
      starRingEnd ℂ ρ₀ ≠ 1 - starRingEnd ℂ ρ₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg Complex.re h
    simp [Complex.sub_re] at h'
    exact hre (by linarith)
  · intro h
    have h' := congrArg Complex.im h
    simp [Complex.conj_im] at h'
    exact him (by linarith)
  · intro h
    have h' := congrArg Complex.re h
    simp [Complex.sub_re, Complex.conj_re] at h'
    exact hre (by linarith)
  · intro h
    have h' := congrArg Complex.re h
    simp [Complex.sub_re, Complex.conj_re] at h'
    exact hre (by linarith)
  · intro h
    have h' := congrArg Complex.im h
    simp [Complex.sub_im, Complex.conj_im] at h'
    exact him (by linarith)
  · intro h
    have h' := congrArg Complex.re h
    simp [Complex.sub_re, Complex.conj_re] at h'
    exact hre (by linarith)

lemma orbitFinset_sum {f : ℝ → ℝ} (hf : EvenRealTest f) {ρ₀ : ℂ}
    (hre : ρ₀.re ≠ 1 / 2) (him : ρ₀.im ≠ 0) :
    ∑ ρ ∈ orbitFinset ρ₀, (Phi f ρ) ^ 2 =
      ((4 * (((Phi f ρ₀) ^ 2).re) : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := orbitFinset_distinct (ρ₀ := ρ₀) hre him
  unfold orbitFinset
  rw [Finset.sum_insert]
  swap
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> contradiction
  rw [Finset.sum_insert]
  swap
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> contradiction
  rw [Finset.sum_insert]
  swap
  · simp only [Finset.mem_singleton]
    exact h6
  rw [Finset.sum_singleton]
  -- evaluate at orbit points
  have hc : Phi f (starRingEnd ℂ ρ₀) = starRingEnd ℂ (Phi f ρ₀) :=
    (Phi_conj f ρ₀).symm
  have h1' : Phi f (1 - ρ₀) = Phi f ρ₀ := Phi_one_sub f hf.even ρ₀
  have hc' : Phi f (1 - starRingEnd ℂ ρ₀) = starRingEnd ℂ (Phi f ρ₀) := by
    rw [Phi_one_sub f hf.even (starRingEnd ℂ ρ₀), hc]
  simp only [h1', hc, hc']
  -- complex algebra
  set z : ℂ := (Phi f ρ₀) ^ 2 with hzdef
  have hz := Complex.add_conj z
  have hconj_sq : (starRingEnd ℂ (Phi f ρ₀)) ^ 2 = starRingEnd ℂ z := by
    rw [map_pow]
  rw [hconj_sq]
  calc z + (z + (starRingEnd ℂ z + starRingEnd ℂ z)) = 2 * (z + starRingEnd ℂ z) := by ring
    _ = 2 * ((2 * z.re : ℝ) : ℂ) := by rw [hz]
    _ = ((4 * z.re : ℝ) : ℂ) := by push_cast; ring

/-! ## Analytic inputs isolated as a structure -/

/-- The two classical analytic inputs used in the zero-side localization argument:
finiteness of zeros in every half-plane `Re s > σ` with `σ > 1/2` (the classical
zero-free region), absence of real nontrivial zeros, and absolute summability of
`|Φ_f(ρ)|²` over the nontrivial zeros. -/
structure WeilConverseHyp : Prop where
  finite_right : ∀ σ : ℝ, 1 / 2 < σ →
    {ρ : ℂ | NontrivialZero ρ ∧ σ ≤ ρ.re}.Finite
  no_real : ∀ ρ : ℂ, NontrivialZero ρ → ρ.im ≠ 0
  abs_summable : ∀ f : ℝ → ℝ, EvenRealTest f →
    Summable (fun ρ : ℂ => if NontrivialZero ρ then ‖Phi f ρ‖ ^ 2 else 0)

lemma finite_left_of_finite_right (H : WeilConverseHyp) {σ : ℝ} (hσ : 1 / 2 < σ) :
    {ρ : ℂ | NontrivialZero ρ ∧ ρ.re ≤ 1 - σ}.Finite := by
  have hR := H.finite_right σ hσ
  let f : ℂ → ℂ := fun ρ => 1 - ρ
  have himg : (f '' {ρ : ℂ | NontrivialZero ρ ∧ σ ≤ ρ.re}).Finite := hR.image f
  refine himg.subset ?_
  intro ρ hρ
  refine ⟨1 - ρ, ?_, ?_⟩
  · rw [Set.mem_setOf_eq] at hρ ⊢
    refine ⟨hρ.1.one_sub, ?_⟩
    have hre : (1 - ρ).re = 1 - ρ.re := by simp
    rw [hre]
    linarith [hρ.2]
  · simp [f]

lemma finite_bigZeros_of_hyp (H : WeilConverseHyp) {β₀ : ℝ} (hβ₀ : 1 / 2 < β₀) :
    {ρ : ℂ | NontrivialZero ρ ∧ (β₀ ≤ ρ.re ∨ ρ.re ≤ 1 - β₀)}.Finite := by
  have h1 := H.finite_right β₀ hβ₀
  have h2 := finite_left_of_finite_right H hβ₀
  refine (h1.union h2).subset ?_
  intro ρ hρ
  rw [Set.mem_setOf_eq] at hρ
  rcases hρ.2 with h | h
  · exact Or.inl ⟨hρ.1, h⟩
  · exact Or.inr ⟨hρ.1, h⟩

/-- The zero-side summand extended by zero off the nontrivial zeros. -/
noncomputable def zeroTerm (f : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  if NontrivialZero ρ then (Phi f ρ) ^ 2 else 0

lemma zeroTerm_eq_zero_of_not_nontrivial {f : ℝ → ℝ} {ρ : ℂ} (h : ¬ NontrivialZero ρ) :
    zeroTerm f ρ = 0 := by
  simp [zeroTerm, h]

lemma summable_zeroTerm (H : WeilConverseHyp) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    Summable (zeroTerm f) := by
  have h := H.abs_summable f hf
  refine Summable.of_norm_bounded h ?_
  intro ρ
  by_cases hρ : NontrivialZero ρ
  · simp [zeroTerm, hρ]
  · simp [zeroTerm, hρ]

/-- Sums of `f` over `zeroSet T` converge to the full unconditional zero sum whenever
the zero-sided series is summable. -/
lemma tendsto_sum_zeroSet_of_summable {f : ℂ → ℂ} (hf : Summable f)
    (hsupp : ∀ ρ : ℂ, ¬ NontrivialZero ρ → f ρ = 0) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, f ρ) atTop (𝓝 (∑' ρ, f ρ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum : Tendsto (fun s : Finset ℂ => ∑ ρ ∈ s, f ρ) atTop (𝓝 (∑' ρ, f ρ)) := hf.hasSum
  rw [Metric.tendsto_atTop] at hsum
  obtain ⟨F, hF⟩ := hsum ε hε
  let R : ℝ := max 2 (∑ ρ ∈ F, ‖ρ‖)
  refine ⟨R, fun T hT => ?_⟩
  have hFsub : F ⊆ zeroSet T ∪ F := Finset.subset_union_right
  have hdist := hF (zeroSet T ∪ F) hFsub
  have hvanish : ∀ ρ ∈ F, ρ ∉ zeroSet T → f ρ = 0 := by
    intro ρ hρF hρnot
    by_contra hfne
    have hnt : NontrivialZero ρ := by
      by_contra hnot
      exact hfne (hsupp ρ hnot)
    have hnorm : ‖ρ‖ ≤ T := by
      have hle : ‖ρ‖ ≤ ∑ σ ∈ F, ‖σ‖ :=
        Finset.single_le_sum (fun σ _ => norm_nonneg σ) hρF
      have hle2 : (∑ σ ∈ F, ‖σ‖) ≤ R := le_max_right _ _
      linarith
    exact hρnot (mem_zeroSet.mpr ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm, hnt⟩)
  have hsum_union : ∑ ρ ∈ zeroSet T ∪ F, f ρ = ∑ ρ ∈ zeroSet T, f ρ := by
    have hunion : zeroSet T ∪ F = zeroSet T ∪ (F \ zeroSet T) := by
      ext x; simp
    have hdisj : Disjoint (zeroSet T) (F \ zeroSet T) := by
      rw [Finset.disjoint_left]
      intro x hx hxs
      rw [Finset.mem_sdiff] at hxs
      exact hxs.2 hx
    rw [hunion, Finset.sum_union hdisj]
    have hzero : ∑ ρ ∈ F \ zeroSet T, f ρ = 0 := by
      apply Finset.sum_eq_zero
      intro ρ hρ
      rw [Finset.mem_sdiff] at hρ
      exact hvanish ρ hρ.1 hρ.2
    rw [hzero, add_zero]
  rw [hsum_union] at hdist
  exact hdist

lemma Qtrunc_eq_sum_zeroTerm (f : ℝ → ℝ) (T : ℝ) :
    Qtrunc f T = ∑ ρ ∈ zeroSet T, zeroTerm f ρ := by
  unfold Qtrunc zeroTerm
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [if_pos (mem_zeroSet.mp hρ).2]

lemma isWeilLimit_of_hyp (H : WeilConverseHyp) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    IsWeilLimit f ((∑' ρ : ℂ, zeroTerm f ρ).re) := by
  have hsum := summable_zeroTerm H hf
  have hlim : Tendsto (fun T : ℝ => Qtrunc f T) atTop (𝓝 (∑' ρ : ℂ, zeroTerm f ρ)) := by
    have h := tendsto_sum_zeroSet_of_summable hsum (fun ρ hρ => zeroTerm_eq_zero_of_not_nontrivial hρ)
    refine h.congr ?_
    intro T
    exact (Qtrunc_eq_sum_zeroTerm f T).symm
  exact (Complex.reCLM.continuous.tendsto _).comp hlim

/-- A nonnegative summable family: the sum over the complement of a finite set is at
most the full sum. -/
lemma tsum_compl_le_tsum {a : ℂ → ℝ} (ha0 : ∀ ρ : ℂ, 0 ≤ a ρ) (ha : Summable a)
    (S : Finset ℂ) :
    (∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)}, a ρ.1) ≤ ∑' ρ : ℂ, a ρ := by
  let g : ℂ → ℝ := fun ρ => if ρ ∈ S then 0 else a ρ
  have hg0 : ∀ ρ : ℂ, 0 ≤ g ρ := by
    intro ρ
    by_cases h : ρ ∈ S
    · simp [g, h]
    · simp [g, h, ha0 ρ]
  have hgle : ∀ ρ : ℂ, g ρ ≤ a ρ := by
    intro ρ
    by_cases h : ρ ∈ S
    · simp [g, h, ha0 ρ]
    · simp [g, h]
  have hgsum : Summable g := Summable.of_nonneg_of_le hg0 hgle ha
  have hsupp : Function.support g ⊆ (S : Set ℂ)ᶜ := by
    intro ρ hρ
    rw [Set.mem_compl_iff]
    intro hmem
    have hmem' : ρ ∈ S := by simpa using hmem
    exact hρ (by simp [g, hmem'])
  have htsum_sub : (∑' ρ : ↥((S : Set ℂ)ᶜ), g ρ.1) = ∑' ρ : ℂ, g ρ :=
    tsum_subtype_eq_of_support_subset hsupp
  have hfun : (fun ρ : {x : ℂ // x ∉ (S : Set ℂ)} => a ρ.1) =
      fun ρ : {x : ℂ // x ∉ (S : Set ℂ)} => g ρ.1 := by
    ext ρ
    have hnot : ρ.1 ∉ S := by simpa using ρ.2
    simp [g, hnot]
  calc (∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)}, a ρ.1)
      = ∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)}, g ρ.1 := by rw [hfun]
    _ = ∑' ρ : ℂ, g ρ := htsum_sub
    _ ≤ ∑' ρ : ℂ, a ρ := by
        exact Summable.tsum_le_tsum (fun ρ => hgle ρ) hgsum ha

/-- Tail norm bound over the complement of a finite set of zeros. -/
lemma tsum_compl_norm_le (H : WeilConverseHyp) {f : ℝ → ℝ} (hf : EvenRealTest f)
    (S : Finset ℂ) :
    (∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)},
        (if NontrivialZero ρ.1 then ‖Phi f ρ.1‖ ^ 2 else 0)) ≤
      ∑' ρ : ℂ, (if NontrivialZero ρ then ‖Phi f ρ‖ ^ 2 else 0) :=
  tsum_compl_le_tsum (fun ρ => by split_ifs <;> positivity) (H.abs_summable f hf) S

lemma norm_tsum_compl_zeroTerm_le (H : WeilConverseHyp) {f : ℝ → ℝ} (hf : EvenRealTest f)
    (S : Finset ℂ) :
    ‖∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)}, zeroTerm f ρ.1‖ ≤
      ∑' ρ : ℂ, (if NontrivialZero ρ then ‖Phi f ρ‖ ^ 2 else 0) := by
  have hsum := summable_zeroTerm H hf
  have hsub : Summable (fun ρ : {x : ℂ // x ∉ (S : Set ℂ)} => zeroTerm f ρ.1) :=
    hsum.subtype (fun ρ => ρ ∉ (S : Set ℂ))
  have hnorm := hsub.norm
  calc ‖∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)}, zeroTerm f ρ.1‖
      ≤ ∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)}, ‖zeroTerm f ρ.1‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' ρ : ℂ, ‖zeroTerm f ρ‖ :=
        tsum_compl_le_tsum (fun ρ => norm_nonneg _) hsum.norm S
    _ = ∑' ρ : ℂ, (if NontrivialZero ρ then ‖Phi f ρ‖ ^ 2 else 0) := by
        apply tsum_congr
        intro ρ
        by_cases hρ : NontrivialZero ρ
        · simp [zeroTerm, hρ]
        · simp [zeroTerm, hρ]

/-- Finite-set gap: if every element of a finite set is at distance `< c` from the
critical line, there is a uniform positive gap. -/
lemma exists_pos_sub_gap_finset {S : Finset ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ ρ ∈ S, |ρ.re - 1 / 2| < c) :
    ∃ η > 0, ∀ ρ ∈ S, |ρ.re - 1 / 2| ≤ c - η := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨c / 2, by linarith, by simp⟩
  | insert a s has ih =>
      have ha_lt : |a.re - 1 / 2| < c := h a (by simp)
      have hs_lt : ∀ ρ ∈ s, |ρ.re - 1 / 2| < c := fun ρ hρ => h ρ (by simp [hρ])
      obtain ⟨η, hηpos, hη⟩ := ih hs_lt
      refine ⟨min η (c - |a.re - 1 / 2|), lt_min hηpos (by linarith), ?_⟩
      intro ρ hρ
      rw [Finset.mem_insert] at hρ
      rcases hρ with rfl | hρs
      · have := min_le_right η (c - |ρ.re - 1 / 2|)
        linarith
      · have h1 := hη ρ hρs
        have h2 : min η (c - |a.re - 1 / 2|) ≤ η := min_le_left _ _
        linarith

/-! ## The finite orbit-killing test function -/

noncomputable def bigZeroFinset (H : WeilConverseHyp) {β₀ : ℝ} (hβ₀ : 1 / 2 < β₀) : Finset ℂ :=
  (finite_bigZeros_of_hyp H hβ₀).toFinset

lemma mem_bigZeroFinset (H : WeilConverseHyp) {β₀ : ℝ} (hβ₀ : 1 / 2 < β₀) {ρ : ℂ} :
    ρ ∈ bigZeroFinset H hβ₀ ↔
      NontrivialZero ρ ∧ (β₀ ≤ ρ.re ∨ ρ.re ≤ 1 - β₀) := by
  simp [bigZeroFinset, Set.Finite.mem_toFinset]

noncomputable def killList (ρ₀ : ℂ) (K : Finset ℂ) : List ℂ :=
  (K.filter (fun ρ => ρ ∉ orbitFinset ρ₀)).toList.map (fun ρ => ρ - 1 / 2)

lemma mem_killList {z ρ₀ : ℂ} {K : Finset ℂ} :
    z ∈ killList ρ₀ K ↔ z + 1 / 2 ∈ K ∧ z + 1 / 2 ∉ orbitFinset ρ₀ := by
  unfold killList
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have haeq : a = z + 1 / 2 := by linear_combination hEq
    rw [Finset.mem_toList, Finset.mem_filter] at ha
    simpa [haeq] using ha
  · rintro ⟨hK, hnot⟩
    refine ⟨z + 1 / 2, ?_, by ring⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨hK, hnot⟩

lemma orbitFinset_subset_bigZeroFinset (H : WeilConverseHyp) {ρ₀ : ℂ}
    (hρ₀ : NontrivialZero ρ₀) (hβ₀ : 1 / 2 < ρ₀.re) :
    orbitFinset ρ₀ ⊆ bigZeroFinset H hβ₀ := by
  intro ρ hρ
  rw [mem_orbitFinset] at hρ
  rw [mem_bigZeroFinset]
  rcases hρ with rfl | rfl | rfl | rfl
  · exact ⟨hρ₀, Or.inl le_rfl⟩
  · exact ⟨hρ₀.one_sub, Or.inr (by simp)⟩
  · exact ⟨hρ₀.conj, Or.inl (by simpa using hβ₀.le)⟩
  · exact ⟨hρ₀.conj.one_sub, Or.inr (by simp)⟩

lemma orbitPoly_ne_zero_of_not_orbit {ρ₀ ρ : ℂ}
    (hρ : ρ ∉ orbitFinset ρ₀) :
    orbitPoly (ρ - 1 / 2) ρ₀ ≠ 0 := by
  unfold orbitPoly
  refine orbitPoly_ne_zero ?_ ?_ ?_ ?_
  all_goals intro h
  · apply hρ
    rw [mem_orbitFinset]
    left
    linear_combination -h
  · apply hρ
    rw [mem_orbitFinset]
    right; left
    linear_combination h
  · apply hρ
    rw [mem_orbitFinset]
    right; right; left
    have hc := congrArg (starRingEnd ℂ) h
    simp only [map_sub, map_div₀, map_one, map_ofNat, Complex.conj_ofNat,
      Complex.conj_conj] at hc
    linear_combination -hc
  · apply hρ
    rw [mem_orbitFinset]
    right; right; right
    have hc := congrArg (starRingEnd ℂ) h
    simp only [map_neg, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_ofNat,
      Complex.conj_conj] at hc
    linear_combination hc

lemma localizedTest_evenRealTest (H : WeilConverseHyp) {ρ₀ : ℂ} (hβ₀ : 1 / 2 < ρ₀.re) :
    EvenRealTest (applyFactors (killList ρ₀ (bigZeroFinset H hβ₀)) (cosTest ρ₀.im)) :=
  evenRealTest_applyFactors (cosTest_evenRealTest ρ₀.im) _

lemma localizedTest_Phi_ne_zero (H : WeilConverseHyp) {ρ₀ : ℂ} (hβ₀ : 1 / 2 < ρ₀.re) :
    Phi (applyFactors (killList ρ₀ (bigZeroFinset H hβ₀)) (cosTest ρ₀.im)) ρ₀ ≠ 0 := by
  set L := killList ρ₀ (bigZeroFinset H hβ₀)
  rw [Phi_applyFactors (cosTest_evenRealTest ρ₀.im) L ρ₀]
  refine mul_ne_zero ?_ (Phi_cosTest_ne_zero ρ₀)
  apply list_prod_map_ne_zero
  intro z hz
  dsimp [L] at hz
  rw [mem_killList] at hz
  have h := orbitPoly_ne_zero_of_not_orbit (ρ := z + 1 / 2) hz.2
  simpa using h

lemma localizedTest_Phi_eq_zero (H : WeilConverseHyp) {ρ₀ ρ : ℂ} (hβ₀ : 1 / 2 < ρ₀.re)
    (hρK : ρ ∈ bigZeroFinset H hβ₀) (hρnot : ρ ∉ orbitFinset ρ₀) :
    Phi (applyFactors (killList ρ₀ (bigZeroFinset H hβ₀)) (cosTest ρ₀.im)) ρ = 0 := by
  set L := killList ρ₀ (bigZeroFinset H hβ₀)
  rw [Phi_applyFactors (cosTest_evenRealTest ρ₀.im) L ρ]
  have hzmem : ρ - 1 / 2 ∈ L := by
    dsimp [L]
    rw [mem_killList]
    simpa using ⟨hρK, hρnot⟩
  have hPzero : orbitPoly (ρ - 1 / 2) ρ = 0 :=
    orbitPoly_eq_zero_of_eq (ρ - 1 / 2) ρ rfl
  have hprod := list_prod_map_eq_zero_of_mem hzmem (fun z => orbitPoly z ρ) hPzero
  rw [hprod, zero_mul]

/-- Uniform gap in real parts: all nontrivial zeros outside the finite `bigZeroFinset`
lie strictly inside the strip `1-β₀ < Re ρ < β₀`, with a uniform positive margin. -/
lemma exists_gap_of_zeros (H : WeilConverseHyp) {β₀ : ℝ} (hβ₀ : 1 / 2 < β₀) :
    ∃ η > 0, ∀ ρ : ℂ, NontrivialZero ρ → ρ ∉ bigZeroFinset H hβ₀ →
      |ρ.re - 1 / 2| ≤ (β₀ - 1 / 2) - η := by
  set a₀ : ℝ := β₀ - 1 / 2 with ha₀
  have ha₀pos : 0 < a₀ := by simp [ha₀]; linarith
  set σ : ℝ := β₀ - a₀ / 2 with hσdef
  have hσ : 1 / 2 < σ := by simp [hσdef, ha₀]; linarith
  set Kmid : Finset ℂ := bigZeroFinset H hσ
  set K0 : Finset ℂ := bigZeroFinset H hβ₀
  have hK0sub : K0 ⊆ Kmid := by
    intro ρ hρ
    rw [mem_bigZeroFinset] at hρ ⊢
    refine ⟨hρ.1, ?_⟩
    rcases hρ.2 with h | h
    · left
      simp [hσdef, ha₀] at h ⊢
      linarith
    · right
      simp [hσdef, ha₀] at h ⊢
      linarith
  have hgapS : ∀ ρ ∈ Kmid \ K0, |ρ.re - 1 / 2| < a₀ := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    rcases hρ with ⟨hρmid, hρnotK0⟩
    rw [mem_bigZeroFinset] at hρmid hρnotK0
    have hnot := hρnotK0
    push Not at hnot
    have hpair := hnot hρmid.1
    have hlt : ρ.re < β₀ := hpair.1
    have hgt : 1 - β₀ < ρ.re := hpair.2
    rw [abs_lt]
    constructor <;> [simp [ha₀]; simp [ha₀]] <;> linarith
  obtain ⟨η₀, hη₀pos, hη₀⟩ := exists_pos_sub_gap_finset ha₀pos hgapS
  refine ⟨min (a₀ / 2) η₀, lt_min (by linarith) hη₀pos, ?_⟩
  intro ρ hρnt hρnotK0
  by_cases hρmid : ρ ∈ Kmid
  · have hmem : ρ ∈ Kmid \ K0 := Finset.mem_sdiff.mpr ⟨hρmid, hρnotK0⟩
    have h := hη₀ ρ hmem
    have hle : min (a₀ / 2) η₀ ≤ η₀ := min_le_right _ _
    linarith
  · have hnot : ¬ (σ ≤ ρ.re ∨ ρ.re ≤ 1 - σ) := by
      intro h
      exact hρmid (by
        rw [mem_bigZeroFinset]
        exact ⟨hρnt, h⟩)
    push Not at hnot
    have hlt : |ρ.re - 1 / 2| < a₀ / 2 := by
      rw [abs_lt]
      constructor
      · simp [hσdef, ha₀] at hnot
        linarith
      · simp [hσdef, ha₀] at hnot
        linarith
    have hle : min (a₀ / 2) η₀ ≤ a₀ / 2 := min_le_left _ _
    linarith

lemma norm_exp_add_neg_le (z : ℂ) :
    ‖Complex.exp z + Complex.exp (-z)‖ ≤ 2 * Real.exp |z.re| := by
  calc ‖Complex.exp z + Complex.exp (-z)‖
      ≤ ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ := norm_add_le _ _
    _ = Real.exp z.re + Real.exp (-z.re) := by
        rw [Complex.norm_exp, Complex.norm_exp]
        simp
    _ ≤ 2 * Real.exp |z.re| := by
        have h1 : Real.exp z.re ≤ Real.exp |z.re| := Real.exp_le_exp.mpr (le_abs_self _)
        have h2 : Real.exp (-z.re) ≤ Real.exp |z.re| := by
          apply Real.exp_le_exp.mpr
          calc -z.re ≤ |-z.re| := le_abs_self _
            _ = |z.re| := abs_neg _
        linarith

/-- Pointwise bound for the zero-side summand of a symmetrized translate. -/
lemma norm_zeroTerm_translateSymm_le {φ : ℝ → ℝ} (hφ : EvenRealTest φ) {R : ℝ} (hR : 0 ≤ R)
    (ρ : ℂ) :
    ‖zeroTerm (translateSymm φ R) ρ‖ ≤
      4 * Real.exp (2 * R * |ρ.re - 1 / 2|) *
        (if NontrivialZero ρ then ‖Phi φ ρ‖ ^ 2 else 0) := by
  by_cases hnt : NontrivialZero ρ
  · have hPhi := Phi_translateSymm hφ R ρ
    have hnorm : ‖Phi (translateSymm φ R) ρ‖ ≤
        2 * Real.exp (R * |ρ.re - 1 / 2|) * ‖Phi φ ρ‖ := by
      rw [hPhi, norm_mul]
      have h1 := norm_exp_add_neg_le ((ρ - 1 / 2) * (R : ℂ))
      have hre : (((ρ - 1 / 2) * (R : ℂ)).re) = R * (ρ.re - 1 / 2) := by
        simp [Complex.mul_re]
        ring
      rw [hre] at h1
      have h2 : |R * (ρ.re - 1 / 2)| = R * |ρ.re - 1 / 2| := by
        rw [abs_mul, abs_of_nonneg hR]
      rw [h2] at h1
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hsq : ‖zeroTerm (translateSymm φ R) ρ‖ =
        ‖Phi (translateSymm φ R) ρ‖ ^ 2 := by
      simp only [zeroTerm, if_pos hnt, norm_pow]
    rw [hsq, if_pos hnt]
    have h1 : ‖Phi (translateSymm φ R) ρ‖ ^ 2 ≤
        (2 * Real.exp (R * |ρ.re - 1 / 2|) * ‖Phi φ ρ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : (2 * Real.exp (R * |ρ.re - 1 / 2|) * ‖Phi φ ρ‖) ^ 2 =
        4 * Real.exp (2 * R * |ρ.re - 1 / 2|) * ‖Phi φ ρ‖ ^ 2 := by
      rw [mul_pow, mul_pow]
      have he : (Real.exp (R * |ρ.re - 1 / 2|)) ^ 2 =
          Real.exp (2 * R * |ρ.re - 1 / 2|) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [he]
      norm_num
    rw [h2] at h1
    exact h1
  · rw [zeroTerm_eq_zero_of_not_nontrivial hnt]
    simp [hnt]

/-- Tail bound for the symmetrized translate at a zero outside the finite exceptional set. -/
lemma tsum_compl_zeroTerm_translateSymm_le (H : WeilConverseHyp) {φ : ℝ → ℝ}
    (hφ : EvenRealTest φ) {β₀ : ℝ} (hβ₀ : 1 / 2 < β₀) {η : ℝ} (hη : 0 < η)
    (hgap : ∀ ρ : ℂ, NontrivialZero ρ → ρ ∉ bigZeroFinset H hβ₀ →
      |ρ.re - 1 / 2| ≤ (β₀ - 1 / 2) - η)
    {R : ℝ} (hR : 0 ≤ R) :
    ‖∑' ρ : {x : ℂ // x ∉ (bigZeroFinset H hβ₀ : Set ℂ)},
        zeroTerm (translateSymm φ R) ρ.1‖ ≤
      (4 * Real.exp (2 * R * ((β₀ - 1 / 2) - η))) *
        (∑' ρ : ℂ, (if NontrivialZero ρ then ‖Phi φ ρ‖ ^ 2 else 0)) := by
  set S : Finset ℂ := bigZeroFinset H hβ₀
  set E : ℝ := Real.exp (2 * R * ((β₀ - 1 / 2) - η))
  have hsub : Summable (fun ρ : {x : ℂ // x ∉ (S : Set ℂ)} => zeroTerm (translateSymm φ R) ρ.1) :=
    (summable_zeroTerm H (evenRealTest_translateSymm hφ R)).subtype (fun ρ => ρ ∉ (S : Set ℂ))
  have hnormsub : Summable (fun ρ : {x : ℂ // x ∉ (S : Set ℂ)} =>
      ‖zeroTerm (translateSymm φ R) ρ.1‖) := hsub.norm
  have hind : Summable (fun ρ : {x : ℂ // x ∉ (S : Set ℂ)} =>
      (if NontrivialZero ρ.1 then ‖Phi φ ρ.1‖ ^ 2 else 0)) :=
    (H.abs_summable φ hφ).subtype (fun ρ => ρ ∉ (S : Set ℂ))
  have hbound : ∀ ρ : {x : ℂ // x ∉ (S : Set ℂ)},
      ‖zeroTerm (translateSymm φ R) ρ.1‖ ≤
        4 * E * (if NontrivialZero ρ.1 then ‖Phi φ ρ.1‖ ^ 2 else 0) := by
    intro x
    have h1 := norm_zeroTerm_translateSymm_le hφ hR x.1
    by_cases hnt : NontrivialZero x.1
    · rw [if_pos hnt] at h1 ⊢
      have hxnot : x.1 ∉ S := by simpa using x.2
      have hgapx := hgap x.1 hnt hxnot
      have hexp : Real.exp (2 * R * |x.1.re - 1 / 2|) ≤ E := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_left hgapx (by positivity : 0 ≤ 2 * R)
        linarith
      calc ‖zeroTerm (translateSymm φ R) x.1‖
          ≤ 4 * Real.exp (2 * R * |x.1.re - 1 / 2|) * ‖Phi φ x.1‖ ^ 2 := h1
        _ ≤ 4 * E * ‖Phi φ x.1‖ ^ 2 := by gcongr
    · rw [if_neg hnt]
      rw [zeroTerm_eq_zero_of_not_nontrivial hnt]
      simp
  calc ‖∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)}, zeroTerm (translateSymm φ R) ρ.1‖
      ≤ ∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)}, ‖zeroTerm (translateSymm φ R) ρ.1‖ :=
        norm_tsum_le_tsum_norm hnormsub
    _ ≤ ∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)},
          4 * E * (if NontrivialZero ρ.1 then ‖Phi φ ρ.1‖ ^ 2 else 0) :=
        Summable.tsum_le_tsum hbound hnormsub
          (by simpa [mul_assoc] using hind.mul_left (4 * E))
    _ = 4 * E * (∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)},
          (if NontrivialZero ρ.1 then ‖Phi φ ρ.1‖ ^ 2 else 0)) := by
        rw [tsum_mul_left]
    _ ≤ 4 * E * (∑' ρ : ℂ, (if NontrivialZero ρ then ‖Phi φ ρ‖ ^ 2 else 0)) := by
        gcongr
        exact tsum_compl_norm_le H hφ S

lemma orbitFinset_nontrivial {ρ₀ : ℂ} (hρ₀ : NontrivialZero ρ₀) :
    ∀ ρ ∈ orbitFinset ρ₀, NontrivialZero ρ := by
  intro ρ hρ
  rw [mem_orbitFinset] at hρ
  rcases hρ with rfl | rfl | rfl | rfl
  · exact hρ₀
  · exact hρ₀.one_sub
  · exact hρ₀.conj
  · exact hρ₀.conj.one_sub

/-- The orbit sum for the symmetrized translate, expanded into the leading oscillating term. -/
lemma orbitSum_translateSymm {φ : ℝ → ℝ} (hφ : EvenRealTest φ) {ρ₀ : ℂ}
    (hρ₀ : NontrivialZero ρ₀) (hre : ρ₀.re ≠ 1 / 2) (him : ρ₀.im ≠ 0) (R : ℝ) :
    ∑ ρ ∈ orbitFinset ρ₀, zeroTerm (translateSymm φ R) ρ =
      ((4 * ((((Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
          Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * (Phi φ ρ₀) ^ 2).re)) : ℝ) :
        ℂ) := by
  have hsumSq := orbitFinset_sum (evenRealTest_translateSymm hφ R) hre him
  have hzeros : ∑ ρ ∈ orbitFinset ρ₀, zeroTerm (translateSymm φ R) ρ =
      ∑ ρ ∈ orbitFinset ρ₀, (Phi (translateSymm φ R) ρ) ^ 2 := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hnt := orbitFinset_nontrivial hρ₀ ρ hρ
    simp only [zeroTerm, if_pos hnt]
  have hsq : (Phi (translateSymm φ R) ρ₀) ^ 2 =
      (Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
        Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * (Phi φ ρ₀) ^ 2 := by
    rw [Phi_translateSymm hφ R ρ₀]
    have hw : (R : ℂ) * (ρ₀ - 1 / 2) = (ρ₀ - 1 / 2) * (R : ℂ) := by ring
    rw [hw]
    rw [mul_pow]
    congr 1
    set w : ℂ := (R : ℂ) * (ρ₀ - 1 / 2)
    have hw' : w = (ρ₀ - 1 / 2) * (R : ℂ) := by simp [w, mul_comm]
    calc (Complex.exp ((ρ₀ - 1 / 2) * (R : ℂ)) +
            Complex.exp (-((ρ₀ - 1 / 2) * (R : ℂ)))) ^ 2
        = Complex.exp ((ρ₀ - 1 / 2) * (R : ℂ)) * Complex.exp ((ρ₀ - 1 / 2) * (R : ℂ)) +
            2 * (Complex.exp ((ρ₀ - 1 / 2) * (R : ℂ)) *
              Complex.exp (-((ρ₀ - 1 / 2) * (R : ℂ)))) +
            Complex.exp (-((ρ₀ - 1 / 2) * (R : ℂ))) *
              Complex.exp (-((ρ₀ - 1 / 2) * (R : ℂ))) := by ring
      _ = Complex.exp (2 * w) + 2 + Complex.exp (-(2 * w)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : (ρ₀ - 1 / 2) * (R : ℂ) + (ρ₀ - 1 / 2) * (R : ℂ) = 2 * w := by
            simp [w]; ring
          have h2 : -((ρ₀ - 1 / 2) * (R : ℂ)) + -((ρ₀ - 1 / 2) * (R : ℂ)) = -(2 * w) := by
            simp [w]; ring
          have h3 : (ρ₀ - 1 / 2) * (R : ℂ) + -((ρ₀ - 1 / 2) * (R : ℂ)) = 0 := by ring
          rw [h1, h2, h3]
          simp
    rw [hw']
  rw [hzeros, hsumSq, hsq]

/-! ## Choosing the scale so that an off-line zero gives a negative value -/

lemma z_eq_norm_exp_arg {z : ℂ} (hz : z ≠ 0) :
    z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.cos_arg hz, Complex.sin_arg]
    field_simp [hn]
  · simp [Complex.mul_im, Complex.cos_arg hz, Complex.sin_arg]
    field_simp [hn]

lemma re_mul_exp_I (z : ℂ) (φ : ℝ) :
    (z * Complex.exp ((φ : ℂ) * Complex.I)).re = ‖z‖ * Real.cos (z.arg + φ) := by
  by_cases hz : z = 0
  · subst hz; simp
  conv_lhs => rw [z_eq_norm_exp_arg hz]
  rw [mul_assoc, ← Complex.exp_add]
  have harg : (z.arg : ℂ) * Complex.I + (φ : ℂ) * Complex.I =
      ((z.arg + φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero]

/-- For any nonzero `z` and any `T`, there is `R ≥ T` with the phase `2 R γ` making
`Re (z e^{2 i R γ}) = -‖z‖` (for `γ > 0`). -/
lemma exists_large_re_le (z : ℂ) (hz : z ≠ 0) {γ : ℝ} (hγ : 0 < γ) (T : ℝ) :
    ∃ R : ℝ, T ≤ R ∧ (z * Complex.exp (((2 * R * γ : ℝ) : ℂ) * Complex.I)).re = -‖z‖ := by
  let α := z.arg
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * γ * T + α - π) / (2 * π))
  let R : ℝ := (π - α + 2 * π * n) / (2 * γ)
  refine ⟨R, ?_, ?_⟩
  · have h2π : 0 < 2 * π := by positivity
    have h2γ : 0 < 2 * γ := by positivity
    have hn' : (2 * γ * T + α - π) / (2 * π) < n := hn
    rw [div_lt_iff₀ h2π] at hn'
    have hnum : 2 * γ * T ≤ π - α + 2 * π * n := by nlinarith
    dsimp [R]
    rw [le_div_iff₀ h2γ]
    nlinarith
  · rw [re_mul_exp_I]
    have harg2 : α + 2 * R * γ = π + (n : ℝ) * (2 * π) := by
      dsimp [R]
      field_simp [hγ.ne']
      ring
    rw [show z.arg + 2 * R * γ = π + (n : ℝ) * (2 * π) by simpa [α] using harg2]
    rw [Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    ring

/-- The leading real-part decomposition of the orbit sum. -/
lemma orbitSum_re_eq (ρ₀ : ℂ) (φ : ℝ → ℝ) (R : ℝ) :
    ((((Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
        Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * (Phi φ ρ₀) ^ 2).re)) =
      Real.exp (2 * R * (ρ₀.re - 1 / 2)) *
          (((Phi φ ρ₀) ^ 2 * Complex.exp (((2 * R * ρ₀.im : ℝ) : ℂ) * Complex.I)).re) +
        2 * (((Phi φ ρ₀) ^ 2).re) +
        Real.exp (-(2 * R * (ρ₀.re - 1 / 2))) *
          (((Phi φ ρ₀) ^ 2 * Complex.exp (((-(2 * R * ρ₀.im) : ℝ) : ℂ) * Complex.I)).re) := by
  set Z : ℂ := (Phi φ ρ₀) ^ 2
  set A : ℝ := 2 * R * (ρ₀.re - 1 / 2)
  set B : ℝ := 2 * R * ρ₀.im
  have hexp1 : Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) =
      (Real.exp A : ℂ) * Complex.exp ((B : ℂ) * Complex.I) := by
    have harg : 2 * ((R : ℂ) * (ρ₀ - 1 / 2)) = (A : ℂ) + (B : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [A, B, Complex.mul_re, Complex.mul_im] <;> ring
    rw [harg, Complex.exp_add]
    simp
  have hexp2 : Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2)))) =
      (Real.exp (-A) : ℂ) * Complex.exp (((-B : ℝ) : ℂ) * Complex.I) := by
    have harg : -(2 * ((R : ℂ) * (ρ₀ - 1 / 2))) = ((-A : ℝ) : ℂ) + ((-B : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [A, B, Complex.mul_re, Complex.mul_im] <;> ring
    rw [harg, Complex.exp_add]
    simp
  have hcalc : (Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
        Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * Z =
      (Real.exp A : ℂ) * (Z * Complex.exp ((B : ℂ) * Complex.I)) +
        2 * Z +
        (Real.exp (-A) : ℂ) * (Z * Complex.exp (((-B : ℝ) : ℂ) * Complex.I)) := by
    rw [hexp1, hexp2]
    ring
  rw [hcalc]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, add_zero]
  ring

lemma tsum_zeroTerm_translateSymm_re_eq (H : WeilConverseHyp) {ρ₀ : ℂ}
    (hρ₀ : NontrivialZero ρ₀) (hβ₀ : 1 / 2 < ρ₀.re) (hγ₀ : 0 < ρ₀.im)
    {φ : ℝ → ℝ} (hφ : EvenRealTest φ)
    (hkill : ∀ ρ ∈ bigZeroFinset H hβ₀, ρ ∉ orbitFinset ρ₀ → Phi φ ρ = 0)
    (R : ℝ) :
    (∑' ρ : ℂ, zeroTerm (translateSymm φ R) ρ).re =
      4 * ((((Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
        Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * (Phi φ ρ₀) ^ 2).re)) +
      (∑' ρ : {x : ℂ // x ∉ (bigZeroFinset H hβ₀ : Set ℂ)},
        zeroTerm (translateSymm φ R) ρ.1).re := by
  set S : Finset ℂ := bigZeroFinset H hβ₀
  have hsum := summable_zeroTerm H (evenRealTest_translateSymm hφ R)
  have hsplit := hsum.sum_add_tsum_compl (s := S)
  have hsumS : ∑ ρ ∈ S, zeroTerm (translateSymm φ R) ρ =
      ∑ ρ ∈ orbitFinset ρ₀, zeroTerm (translateSymm φ R) ρ := by
    refine (Finset.sum_subset (orbitFinset_subset_bigZeroFinset H hρ₀ hβ₀) ?_).symm
    intro ρ hρS hρnotO
    have hzeroPhi := hkill ρ hρS hρnotO
    have hnt := (mem_bigZeroFinset H hβ₀).mp hρS |>.1
    have hPhiR : Phi (translateSymm φ R) ρ = 0 := by
      rw [Phi_translateSymm hφ R ρ, hzeroPhi, mul_zero]
    simp [zeroTerm, hnt, hPhiR]
  rw [hsumS] at hsplit
  have htsum_eq : (∑' ρ : ℂ, zeroTerm (translateSymm φ R) ρ) =
      (∑ ρ ∈ orbitFinset ρ₀, zeroTerm (translateSymm φ R) ρ) +
        ∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)}, zeroTerm (translateSymm φ R) ρ.1 :=
    hsplit.symm
  rw [htsum_eq, Complex.add_re]
  congr 1
  rw [orbitSum_translateSymm hφ hρ₀ (by linarith) (ne_of_gt hγ₀) R]
  simp

/-- If the oscillating phase at `ρ₀` is chosen with real part `-‖Z‖` and
`exp(2 R (Re ρ₀ - 1/2)) ≥ 6`, then the orbit contribution is at most
`-2 ‖Z‖ exp(2 R (Re ρ₀ - 1/2))`. -/
lemma orbitSum_re_le_of_phase {ρ₀ : ℂ} {φ : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (ha : 0 < ρ₀.re - 1 / 2)
    (hphase : (((Phi φ ρ₀) ^ 2 *
      Complex.exp (((2 * R * ρ₀.im : ℝ) : ℂ) * Complex.I)).re) = -‖(Phi φ ρ₀) ^ 2‖)
    (hbig : 6 ≤ Real.exp (2 * R * (ρ₀.re - 1 / 2))) :
    4 * ((((Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
        Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * (Phi φ ρ₀) ^ 2).re)) ≤
      -2 * ‖(Phi φ ρ₀) ^ 2‖ * Real.exp (2 * R * (ρ₀.re - 1 / 2)) := by
  set Z : ℂ := (Phi φ ρ₀) ^ 2 with hZdef
  set A : ℝ := 2 * R * (ρ₀.re - 1 / 2) with hAdef
  set B : ℝ := 2 * R * ρ₀.im with hBdef
  have hdecomp := orbitSum_re_eq ρ₀ φ R
  -- rewrite with A, B and Z
  have hdecomp' : ((((Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
        Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * Z).re)) =
      Real.exp A * ((Z * Complex.exp ((B : ℂ) * Complex.I)).re) +
        2 * Z.re + Real.exp (-A) * ((Z * Complex.exp (((-B : ℝ) : ℂ) * Complex.I)).re) := by
    simpa [Z, A, B] using hdecomp
  have hphase' : ((Z * Complex.exp ((B : ℂ) * Complex.I)).re) = -‖Z‖ := by
    simpa [Z, B] using hphase
  have hre2 : 2 * Z.re ≤ 2 * ‖Z‖ := by
    have h := Complex.abs_re_le_norm Z
    linarith [le_abs_self Z.re]
  have hre3 : (Z * Complex.exp (((-B : ℝ) : ℂ) * Complex.I)).re ≤ ‖Z‖ := by
    have hnorm : ‖Z * Complex.exp (((-B : ℝ) : ℂ) * Complex.I)‖ = ‖Z‖ := by
      rw [norm_mul, Complex.norm_exp]
      have h0 : ((((-B : ℝ) : ℂ) * Complex.I).re) = 0 := by simp
      rw [h0]
      simp
    have h := Complex.abs_re_le_norm (Z * Complex.exp (((-B : ℝ) : ℂ) * Complex.I))
    have := le_abs_self (Z * Complex.exp (((-B : ℝ) : ℂ) * Complex.I)).re
    linarith
  have hEneg : Real.exp (-A) ≤ (6 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 6) hbig
  have hZnn : 0 ≤ ‖Z‖ := norm_nonneg Z
  have hEpos : 0 < Real.exp A := Real.exp_pos A
  have hEnegpos : 0 ≤ Real.exp (-A) := le_of_lt (Real.exp_pos _)
  have hKey : 4 * ((((Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
        Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * Z).re)) ≤
      4 * (Real.exp A * (-‖Z‖) + 2 * ‖Z‖ + Real.exp (-A) * ‖Z‖) := by
    rw [hdecomp']
    have h1 : Real.exp A * ((Z * Complex.exp ((B : ℂ) * Complex.I)).re) =
        Real.exp A * (-‖Z‖) := by rw [hphase']
    rw [h1]
    nlinarith [hre2, hre3, mul_le_mul_of_nonneg_left hre3 (le_of_lt (Real.exp_pos (-A)))]
  have hFinal : 4 * (Real.exp A * (-‖Z‖) + 2 * ‖Z‖ + Real.exp (-A) * ‖Z‖) ≤
      -2 * ‖Z‖ * Real.exp A := by
    have hmul : Real.exp (-A) * ‖Z‖ ≤ (6 : ℝ)⁻¹ * ‖Z‖ :=
      mul_le_mul_of_nonneg_right hEneg hZnn
    nlinarith [hZnn, hbig, hEpos]
  calc 4 * ((((Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
        Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * (Phi φ ρ₀) ^ 2).re))
      = 4 * ((((Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
        Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * Z).re)) := by rw [hZdef]
    _ ≤ 4 * (Real.exp A * (-‖Z‖) + 2 * ‖Z‖ + Real.exp (-A) * ‖Z‖) := hKey
    _ ≤ -2 * ‖Z‖ * Real.exp A := hFinal
    _ = -2 * ‖(Phi φ ρ₀) ^ 2‖ * Real.exp (2 * R * (ρ₀.re - 1 / 2)) := by
        rw [hAdef]

lemma exists_offLine_zero_of_not_RH (H : WeilConverseHyp) (hRH : ¬ RiemannHypothesis) :
    ∃ ρ₀ : ℂ, NontrivialZero ρ₀ ∧ 1 / 2 < ρ₀.re ∧ 0 < ρ₀.im := by
  unfold RiemannHypothesis at hRH
  push Not at hRH
  obtain ⟨ρ, hζ, htriv, hne1, hre⟩ := hRH
  have hnt : NontrivialZero ρ :=
    ⟨mem_riemannZetaZeros.mpr hζ, hne1, fun ⟨n, hn⟩ => htriv n hn⟩
  obtain ⟨ρ₁, hρ₁nt, hβ₁⟩ : ∃ ρ₁ : ℂ, NontrivialZero ρ₁ ∧ 1 / 2 < ρ₁.re := by
    by_cases h : 1 / 2 < ρ.re
    · exact ⟨ρ, hnt, h⟩
    · have hlt : ρ.re < 1 / 2 := lt_of_le_of_ne (le_of_not_gt h) hre
      refine ⟨1 - ρ, hnt.one_sub, ?_⟩
      simp [Complex.sub_re]
      linarith
  by_cases him : 0 < ρ₁.im
  · exact ⟨ρ₁, hρ₁nt, hβ₁, him⟩
  · have himne : ρ₁.im ≠ 0 := H.no_real ρ₁ hρ₁nt
    have himneg : ρ₁.im < 0 := lt_of_le_of_ne (le_of_not_gt him) himne
    refine ⟨starRingEnd ℂ ρ₁, hρ₁nt.conj, ?_, ?_⟩
    · simpa using hβ₁
    · simp [Complex.conj_im]
      linarith

/-- For an off-line zero, some symmetrized translate has negative real limit. -/
lemma exists_neg_tsum_translateSymm (H : WeilConverseHyp) {ρ₀ : ℂ} (hρ₀ : NontrivialZero ρ₀)
    (hβ₀ : 1 / 2 < ρ₀.re) (hγ₀ : 0 < ρ₀.im) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∑' ρ : ℂ, zeroTerm (translateSymm
        (applyFactors (killList ρ₀ (bigZeroFinset H hβ₀)) (cosTest ρ₀.im)) R) ρ).re < 0 := by
  set S : Finset ℂ := bigZeroFinset H hβ₀ with hS
  set φ : ℝ → ℝ :=
    applyFactors (killList ρ₀ (bigZeroFinset H hβ₀)) (cosTest ρ₀.im) with hφdef
  have hφ : EvenRealTest φ := localizedTest_evenRealTest H hβ₀
  have hPhiφ : Phi φ ρ₀ ≠ 0 := localizedTest_Phi_ne_zero H hβ₀
  have hkill : ∀ ρ ∈ bigZeroFinset H hβ₀, ρ ∉ orbitFinset ρ₀ → Phi φ ρ = 0 :=
    fun ρ hρ hρnot => localizedTest_Phi_eq_zero H hβ₀ hρ hρnot
  set Z : ℂ := (Phi φ ρ₀) ^ 2 with hZdef
  have hZ : Z ≠ 0 := by rw [hZdef]; exact pow_ne_zero 2 hPhiφ
  have hZnormpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  set C : ℝ := ∑' ρ : ℂ, (if NontrivialZero ρ then ‖Phi φ ρ‖ ^ 2 else 0) with hCdef
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact tsum_nonneg (fun ρ => by split_ifs <;> positivity)
  obtain ⟨η, hηpos, hgap⟩ := exists_gap_of_zeros H hβ₀
  have ha' : 0 < ρ₀.re - 1 / 2 := by linarith
  let T : ℝ := max 0 (max (Real.log (8 * C / ‖Z‖ + 1) / (2 * η)) (Real.log 6 / (2 * (ρ₀.re - 1 / 2))))
  have hTnonneg : 0 ≤ T := le_max_left _ _
  obtain ⟨R, hRT, hphase⟩ := exists_large_re_le Z hZ hγ₀ T
  have hR : 0 ≤ R := le_trans hTnonneg hRT
  have hT1 : Real.log (8 * C / ‖Z‖ + 1) / (2 * η) ≤ R := by
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRT
  have hT2 : Real.log 6 / (2 * (ρ₀.re - 1 / 2)) ≤ R := by
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRT
  have hbig : 6 ≤ Real.exp (2 * R * (ρ₀.re - 1 / 2)) := by
    have h2a : 0 < 2 * (ρ₀.re - 1 / 2) := by linarith
    have hlog : Real.log 6 ≤ 2 * R * (ρ₀.re - 1 / 2) := by
      have h := hT2
      rw [div_le_iff₀ h2a] at h
      linarith
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 6)] at h
  have herr : 4 * C * Real.exp (-(2 * R * η)) ≤ ‖Z‖ / 2 := by
    have h2η : 0 < 2 * η := by positivity
    have hlog : Real.log (8 * C / ‖Z‖ + 1) ≤ 2 * R * η := by
      have h := hT1
      rw [div_le_iff₀ h2η] at h
      linarith
    have hargpos : 0 < 8 * C / ‖Z‖ + 1 := by positivity
    have hexp : 8 * C / ‖Z‖ + 1 ≤ Real.exp (2 * R * η) := by
      have h := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log hargpos] at h
    have hlt : 8 * C / ‖Z‖ < Real.exp (2 * R * η) := by linarith
    have hmul : 8 * C < Real.exp (2 * R * η) * ‖Z‖ := by
      have h := mul_lt_mul_of_pos_right hlt hZnormpos
      rwa [div_mul_cancel₀ _ hZnormpos.ne'] at h
    have hprod : Real.exp (2 * R * η) * Real.exp (-(2 * R * η)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    have h2 := mul_le_mul_of_nonneg_right hmul.le (le_of_lt (Real.exp_pos (-(2 * R * η))))
    have h3 : (Real.exp (2 * R * η) * ‖Z‖) * Real.exp (-(2 * R * η)) = ‖Z‖ := by
      calc (Real.exp (2 * R * η) * ‖Z‖) * Real.exp (-(2 * R * η))
          = ‖Z‖ * (Real.exp (2 * R * η) * Real.exp (-(2 * R * η))) := by ring
        _ = ‖Z‖ := by rw [hprod, mul_one]
    nlinarith
  have hphase' : (((Phi φ ρ₀) ^ 2 *
      Complex.exp (((2 * R * ρ₀.im : ℝ) : ℂ) * Complex.I)).re) = -‖(Phi φ ρ₀) ^ 2‖ := by
    have h := hphase
    simp only [Z] at h
    simpa [hγ₀.le] using h
  have horbit := orbitSum_re_le_of_phase (ρ₀ := ρ₀) (φ := φ) (R := R) hR ha' hphase' hbig
  have hsplit_re := tsum_zeroTerm_translateSymm_re_eq H hρ₀ hβ₀ hγ₀ hφ hkill R
  have htail := tsum_compl_zeroTerm_translateSymm_le H hφ hβ₀ hηpos hgap hR
  have htail' : ‖∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)},
      zeroTerm (translateSymm φ R) ρ.1‖ ≤ (‖Z‖ / 2) * Real.exp (2 * R * (ρ₀.re - 1 / 2)) := by
    refine le_trans htail ?_
    have hEq : 4 * Real.exp (2 * R * (ρ₀.re - 1 / 2 - η)) * C =
        (4 * C * Real.exp (-(2 * R * η))) * Real.exp (2 * R * (ρ₀.re - 1 / 2)) := by
      rw [show 2 * R * (ρ₀.re - 1 / 2 - η) =
          2 * R * (ρ₀.re - 1 / 2) + -(2 * R * η) by ring, Real.exp_add]
      ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right herr (le_of_lt (Real.exp_pos _))
  have hEbound : (∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)},
        zeroTerm (translateSymm φ R) ρ.1).re ≤
      ‖Z‖ / 2 * Real.exp (2 * R * (ρ₀.re - 1 / 2)) := by
    have h1 : (∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)},
        zeroTerm (translateSymm φ R) ρ.1).re ≤
        ‖∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)},
          zeroTerm (translateSymm φ R) ρ.1‖ :=
      le_trans (le_abs_self _)
        (Complex.abs_re_le_norm (∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)},
          zeroTerm (translateSymm φ R) ρ.1))
    linarith
  refine ⟨R, hR, ?_⟩
  have hsplit_re' : (∑' ρ : ℂ, zeroTerm (translateSymm φ R) ρ).re =
      4 * ((((Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
        Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * (Phi φ ρ₀) ^ 2).re)) +
      (∑' ρ : {x : ℂ // x ∉ (S : Set ℂ)},
        zeroTerm (translateSymm φ R) ρ.1).re := by
    simpa [hS] using hsplit_re
  rw [hsplit_re']
  have horbit' : 4 * ((((Complex.exp (2 * ((R : ℂ) * (ρ₀ - 1 / 2))) + 2 +
        Complex.exp (-(2 * ((R : ℂ) * (ρ₀ - 1 / 2))))) * (Phi φ ρ₀) ^ 2).re)) ≤
      -2 * ‖Z‖ * Real.exp (2 * R * (ρ₀.re - 1 / 2)) := by
    simpa [Z] using horbit
  have hEpos : 0 < Real.exp (2 * R * (ρ₀.re - 1 / 2)) := Real.exp_pos _
  have hprodpos : 0 < ‖Z‖ * Real.exp (2 * R * (ρ₀.re - 1 / 2)) :=
    mul_pos hZnormpos hEpos
  linarith [horbit', hEbound, hprodpos]

/-- **Weil's converse from the three isolated analytic inputs.** -/
theorem weilConverse_of_hyp (H : WeilConverseHyp) : WeilConverse := by
  intro hpos
  by_contra hRH
  obtain ⟨ρ₀, hρ₀, hβ₀, hγ₀⟩ := exists_offLine_zero_of_not_RH H hRH
  obtain ⟨R, hR, hneg⟩ := exists_neg_tsum_translateSymm H hρ₀ hβ₀ hγ₀
  let φ : ℝ → ℝ :=
    applyFactors (killList ρ₀ (bigZeroFinset H hβ₀)) (cosTest ρ₀.im)
  have hφ : EvenRealTest φ := localizedTest_evenRealTest H hβ₀
  have hf : EvenRealTest (translateSymm φ R) := evenRealTest_translateSymm hφ R
  have hlim : IsWeilLimit (translateSymm φ R)
      ((∑' ρ : ℂ, zeroTerm (translateSymm φ R) ρ).re) :=
    isWeilLimit_of_hyp H hf
  have hnonneg := hpos (translateSymm φ R) _ hf hlim
  exact (not_lt_of_ge hnonneg) hneg

end WeilConverseReduction

#print axioms WeilConverseReduction.weilConverse_of_hyp
#print axioms WeilConverseReduction.exists_neg_tsum_translateSymm
#print axioms WeilConverseReduction.tsum_zeroTerm_translateSymm_re_eq
#print axioms WeilConverseReduction.orbitSum_translateSymm
#print axioms WeilConverseReduction.localizedTest_Phi_eq_zero
#print axioms WeilConverseReduction.Phi_factorOperator
#print axioms WeilConverseReduction.Phi_translateSymm
#print axioms WeilConverseReduction.exists_offLine_zero_of_not_RH
#print axioms WeilConverseReduction.exists_gap_of_zeros
#print axioms WeilConverseReduction.isWeilLimit_of_hyp
