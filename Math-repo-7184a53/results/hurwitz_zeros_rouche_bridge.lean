/-
  The argument principle on a rectangle, machine-checked.

  Main theorem (`RectWinding.rectArgumentPrinciple`): for `f` meromorphic on the closed rectangle
  with no zeros and no poles on its boundary,

      bdry (logDeriv f) z₁ z₂ = 2πi · divSum f (openRect z₁ z₂),

  where `bdry` is the oriented four-side boundary integral. This was the last open item of the
  Hurwitz-zeta project's formalisation: it is the contour the zero-count certificate actually uses,
  and the one statement the circle argument principle of `results/hurwitz_zeros_argp.lean` does not
  cover.

  PROVENANCE. The file is `.ultramath/smxi873ch/m4/RectWinding.lean` (member m4 of the Ultramath
  run `smxi873ch`, verified and accepted) with a new section appended by the coordinator:
  * `isCompact_closedRect`, `convex_closedRect`, `isPreconnected_closedRect`, `preperfect_closedRect`
    and `divisor_support_finite_closedRect` — the set-theoretic facts about closed rectangles that
    the assembly needs;
  * `ContinuousOnBdry.div_sub_of_notMem`, `.zero`, `.finset_sum_div`, `.logDeriv_of_analytic` —
    continuity of the pieces on the four sides;
  * `intervalIntegral_congr_of_finite` and `bdry_congr_of_codiscreteWithin` — the transfer from a
    codiscrete equality to the boundary integral. THIS is the step nobody had done: the
    factorisation of a meromorphic function agrees with it only off a discrete set, so the two
    logarithmic derivatives can differ at isolated boundary points and no pointwise congruence is
    available. The transfer goes through "discrete within a compact set is finite, hence null on
    each side";
  * `divSum_openRect_eq_sum` — the divisor bookkeeping;
  * `rectArgumentPrinciple` — the assembly, following the structure of
    `HurwitzArgPrinciple.circleArgumentPrinciple` in `results/hurwitz_zeros_argp.lean`, with
    `bdry` in place of `circleIntegral` and `MeromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect`
    (with the closed rectangle as a `Preperfect` set) in place of the open-ball argument.

  `lean results/hurwitz_zeros_rectap.lean` -- no `sorry`, no `admit`, no `axiom`;
  `#print axioms` on every theorem is [propext, Classical.choice, Quot.sound].
-/
/-
The winding number of a rectangle: `∮_{∂R} dw/(w - z) = 2 π I` for `z` in the interior of `R`.

Swarm `smxi873ch`, member m4 (direction R3/R4).

The proof never uses a branch of the complex logarithm: on each of the four sides the
integrand `1/(w - z)` is written in real coordinates and integrated with the real
primitives

  `W a b = (1/2) log (a^2 + b^2) - I * arctan (a / b)`      (horizontal sides),
  `U a b = arctan (b / a) - I * ((1/2) log (a^2 + b^2))`    (vertical sides),

whose derivatives are `(a + I b)⁻¹`.  The four boundary terms then add up to `2 π I`:
the logarithmic parts cancel identically, and the arctangent parts combine through
`arctan (a/b) + arctan (b/a) = ±π/2`, with the signs of the four corners of the
rectangle around `z`.

No `sorry`, no `admit`, no new `axiom`.
-/
import Mathlib

open Complex Real Set
open scoped Interval Topology Classical

namespace RectWinding

noncomputable section

/-! ## The boundary integral of a rectangle -/

/-- The counterclockwise boundary integral of `f` over the rectangle with opposite
corners `z` and `w`, in exactly the normal form used by
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
noncomputable def bdry (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
    I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-! ## Elementary facts -/

lemma pos_sq_add_sq (a b : ℝ) (hb : b ≠ 0) : 0 < a ^ 2 + b ^ 2 := by
  have hb2 : 0 < b ^ 2 := by positivity
  nlinarith [sq_nonneg a]

lemma sq_add_sq_ne_zero (a b : ℝ) (hb : b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 :=
  (pos_sq_add_sq a b hb).ne'

/-- The real-coordinate formula for the inverse of a complex number. -/
lemma inv_add_mul_I (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹
      = ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹.re = x / (x ^ 2 + y ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_add_mul_I]
    simp [Complex.add_re, Complex.mul_re]
  have him : ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹.im = -(y / (x ^ 2 + y ^ 2)) := by
    rw [Complex.inv_im, Complex.normSq_add_mul_I]
    simp [neg_div]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, hre]
    ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, him]
    ring

/-- Rewriting `t + y I - z` in coordinates centred at `z`. -/
lemma integrand_eq (z : ℂ) (y t : ℝ) :
    ((t : ℂ) + (y : ℂ) * Complex.I - z)
      = (((t - z.re) : ℝ) : ℂ) + (((y - z.im) : ℝ) : ℂ) * Complex.I := by
  have hz : z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I := (Complex.re_add_im z).symm
  conv_lhs => rw [hz]
  push_cast
  ring

lemma im_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

lemma re_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp

/-! ## The two real primitives of `w ↦ 1/w` -/

/-- Primitive for a horizontal side: `d/da W a b = (a + I b)⁻¹`. -/
noncomputable def W (a b : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (Real.log (a ^ 2 + b ^ 2) : ℂ) - Complex.I * (Real.arctan (a / b) : ℂ)

/-- Primitive for a vertical side: `d/db U a b = (a + I b)⁻¹`. -/
noncomputable def U (a b : ℝ) : ℂ :=
  (Real.arctan (b / a) : ℂ) - Complex.I * ((1 / 2 : ℂ) * (Real.log (a ^ 2 + b ^ 2) : ℂ))

lemma hasDerivAt_W (b : ℝ) (hb : b ≠ 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ => W t b) ((t : ℂ) + (b : ℂ) * Complex.I)⁻¹ t := by
  have hpos : 0 < t ^ 2 + b ^ 2 := pos_sq_add_sq t b hb
  have hinner : HasDerivAt (fun u : ℝ => u ^ 2 + b ^ 2) (2 * t) t := by
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    simpa using h2.add_const (b ^ 2)
  have hlog : HasDerivAt (fun u : ℝ => Real.log (u ^ 2 + b ^ 2))
      (2 * t / (t ^ 2 + b ^ 2)) t :=
    hinner.log hpos.ne'
  have harctan : HasDerivAt (fun u : ℝ => Real.arctan (u / b))
      (1 / (1 + (t / b) ^ 2) * (1 / b)) t :=
    ((hasDerivAt_id t).div_const b).arctan
  refine ((hlog.ofReal_comp.const_mul (1 / 2 : ℂ)).sub
    (harctan.ofReal_comp.const_mul Complex.I)).congr_deriv ?_
  have h2 : (1 / (1 + (t / b) ^ 2) * (1 / b) : ℝ) = b / (t ^ 2 + b ^ 2) := by
    have hpos1 : (1 + (t / b) ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  rw [h2, inv_add_mul_I]
  have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hh]
  push_cast
  ring

lemma hasDerivAt_U (a : ℝ) (ha : a ≠ 0) (s : ℝ) :
    HasDerivAt (fun s : ℝ => U a s) ((a : ℂ) + (s : ℂ) * Complex.I)⁻¹ s := by
  have hpos : 0 < a ^ 2 + s ^ 2 := by
    have : 0 < a ^ 2 := by positivity
    nlinarith [sq_nonneg s]
  have hinner : HasDerivAt (fun u : ℝ => a ^ 2 + u ^ 2) (2 * s) s := by
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    simpa [add_comm] using h2.const_add (a ^ 2)
  have hlog : HasDerivAt (fun u : ℝ => Real.log (a ^ 2 + u ^ 2))
      (2 * s / (a ^ 2 + s ^ 2)) s := by
    exact hinner.log (by positivity : a ^ 2 + s ^ 2 ≠ 0)
  have harctan : HasDerivAt (fun u : ℝ => Real.arctan (u / a))
      (1 / (1 + (s / a) ^ 2) * (1 / a)) s :=
    ((hasDerivAt_id s).div_const a).arctan
  refine ((harctan.ofReal_comp).sub
    (((hlog.ofReal_comp).const_mul (1 / 2 : ℂ)).const_mul Complex.I)).congr_deriv ?_
  have h2 : (1 / (1 + (s / a) ^ 2) * (1 / a) : ℝ) = a / (a ^ 2 + s ^ 2) := by
    have hpos1 : (1 + (s / a) ^ 2) ≠ 0 := by positivity
    field_simp
  have h3 : (1 / 2 : ℂ) * ((2 * s / (a ^ 2 + s ^ 2) : ℝ) : ℂ)
      = ((s / (a ^ 2 + s ^ 2) : ℝ) : ℂ) := by
    have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hh]
    push_cast
    ring
  rw [h2, h3, inv_add_mul_I]
  push_cast
  ring

/-! ## The four side integrals -/

/-- A horizontal side, in coordinates centred at the singularity. -/
lemma integral_W (b c a1 a2 : ℝ) (hb : b ≠ 0) :
    ∫ t : ℝ in a1..a2, (((t - c : ℝ) : ℂ) + (b : ℂ) * Complex.I)⁻¹ =
      W (a2 - c) b - W (a1 - c) b := by
  have hderiv : ∀ t ∈ uIcc a1 a2,
      HasDerivAt (fun t : ℝ => W (t - c) b) ((((t - c : ℝ) : ℂ) + (b : ℂ) * Complex.I)⁻¹) t :=
    fun t _ => (hasDerivAt_W b hb (t - c)).comp_sub_const t c
  have hcont : Continuous (fun t : ℝ => (((t - c : ℝ) : ℂ) + (b : ℂ) * Complex.I)⁻¹) := by
    apply Continuous.inv₀ _ (fun t => ?_)
    · fun_prop
    · intro h
      have him := im_add_mul_I (t - c) b
      rw [h, Complex.zero_im] at him
      exact hb him.symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.continuousOn.intervalIntegrable

/-- A vertical side, in coordinates centred at the singularity. -/
lemma integral_U (a d b1 b2 : ℝ) (ha : a ≠ 0) :
    ∫ s : ℝ in b1..b2, ((a : ℂ) + (((s - d) : ℝ) : ℂ) * Complex.I)⁻¹ =
      U a (b2 - d) - U a (b1 - d) := by
  have hderiv : ∀ s ∈ uIcc b1 b2,
      HasDerivAt (fun s : ℝ => U a (s - d)) (((a : ℂ) + ((((s - d) : ℝ)) : ℂ) * Complex.I)⁻¹) s :=
    fun s _ => (hasDerivAt_U a ha (s - d)).comp_sub_const s d
  have hcont : Continuous (fun s : ℝ => ((a : ℂ) + (((s - d) : ℝ) : ℂ) * Complex.I)⁻¹) := by
    apply Continuous.inv₀ _ (fun s => ?_)
    · fun_prop
    · intro h
      have hre := re_add_mul_I a (s - d)
      rw [h, Complex.zero_re] at hre
      exact ha hre.symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.continuousOn.intervalIntegrable

/-! ## The logarithmic parts cancel; the arctangent parts add up -/

/-- `-(arctan (a/b) + arctan (b/a))`, the arctangent content of one corner. -/
noncomputable def Pn (a b : ℝ) : ℝ := -(Real.arctan (a / b) + Real.arctan (b / a))

/-- At a corner, `W - I * U` is purely imaginary: the two logarithms cancel. -/
lemma W_sub_I_mul_U (a b : ℝ) (_ha : a ≠ 0) (_hb : b ≠ 0) :
    W a b - Complex.I * U a b = ((Pn a b : ℝ) : ℂ) * Complex.I := by
  have hI : ∀ x : ℂ, Complex.I * (Complex.I * x) = -x := fun x => by
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  simp only [W, U, Pn]
  have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hh]
  push_cast
  rw [mul_sub, hI]
  ring

lemma arctan_div_add_of_pos {a b : ℝ} (hab : 0 < a * b) :
    Real.arctan (a / b) + Real.arctan (b / a) = π / 2 := by
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hba : 0 < b / a := div_pos hb ha
    have h := Real.arctan_inv_of_pos hba
    rw [inv_div] at h
    linarith
  · have hba : 0 < b / a := div_pos_of_neg_of_neg hb ha
    have h := Real.arctan_inv_of_pos hba
    rw [inv_div] at h
    linarith

lemma arctan_div_add_of_neg {a b : ℝ} (hab : a * b < 0) :
    Real.arctan (a / b) + Real.arctan (b / a) = -(π / 2) := by
  rcases mul_neg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hba : b / a < 0 := div_neg_of_neg_of_pos hb ha
    have h := Real.arctan_inv_of_neg hba
    rw [inv_div] at h
    linarith
  · have hba : b / a < 0 := div_neg_of_pos_of_neg hb ha
    have h := Real.arctan_inv_of_neg hba
    rw [inv_div] at h
    linarith

/-! ## The winding number -/

/-- **The winding number of a rectangle is one.**  For `z` strictly inside the rectangle
with opposite corners `z₁ = x₁ + y₁ I` and `z₂ = x₂ + y₂ I` (`x₁ < x₂`, `y₁ < y₂`), the
counterclockwise boundary integral of `1/(w - z)` is `2 π I`. -/
theorem bdry_sub_inv_eq_two_pi_I (z₁ z₂ z : ℂ)
    (h1 : z₁.re < z.re) (h2 : z.re < z₂.re) (h3 : z₁.im < z.im) (h4 : z.im < z₂.im) :
    bdry (fun u => (u - z)⁻¹) z₁ z₂ = 2 * π * Complex.I := by
  set p1 : ℝ := z₁.re - z.re with hp1def
  set p2 : ℝ := z₂.re - z.re with hp2def
  set q1 : ℝ := z₁.im - z.im with hq1def
  set q2 : ℝ := z₂.im - z.im with hq2def
  have hp1 : p1 < 0 := by rw [hp1def]; linarith
  have hp2 : 0 < p2 := by rw [hp2def]; linarith
  have hq1 : q1 < 0 := by rw [hq1def]; linarith
  have hq2 : 0 < q2 := by rw [hq2def]; linarith
  have hp1' : p1 ≠ 0 := ne_of_lt hp1
  have hp2' : p2 ≠ 0 := ne_of_gt hp2
  have hq1' : q1 ≠ 0 := ne_of_lt hq1
  have hq2' : q2 ≠ 0 := ne_of_gt hq2
  -- the four side integrals
  have e1 : (∫ x : ℝ in z₁.re..z₂.re, (fun u : ℂ => (u - z)⁻¹) (x + z₁.im * I)) =
      W p2 q1 - W p1 q1 := by
    have hcongr : (∫ x : ℝ in z₁.re..z₂.re, (fun u : ℂ => (u - z)⁻¹) (x + z₁.im * I)) =
        ∫ t : ℝ in z₁.re..z₂.re,
          (((t - z.re : ℝ) : ℂ) + ((z₁.im - z.im : ℝ)) * Complex.I)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only
      rw [integrand_eq]
    rw [hcongr, integral_W (z₁.im - z.im) z.re z₁.re z₂.re hq1']
  have e2 : (∫ x : ℝ in z₁.re..z₂.re, (fun u : ℂ => (u - z)⁻¹) (x + z₂.im * I)) =
      W p2 q2 - W p1 q2 := by
    have hcongr : (∫ x : ℝ in z₁.re..z₂.re, (fun u : ℂ => (u - z)⁻¹) (x + z₂.im * I)) =
        ∫ t : ℝ in z₁.re..z₂.re,
          (((t - z.re : ℝ) : ℂ) + ((z₂.im - z.im : ℝ)) * Complex.I)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only
      rw [integrand_eq]
    rw [hcongr, integral_W (z₂.im - z.im) z.re z₁.re z₂.re hq2']
  have e3 : (∫ y : ℝ in z₁.im..z₂.im, (fun u : ℂ => (u - z)⁻¹) (z₂.re + y * I)) =
      U p2 q2 - U p2 q1 := by
    have hcongr : (∫ y : ℝ in z₁.im..z₂.im, (fun u : ℂ => (u - z)⁻¹) (z₂.re + y * I)) =
        ∫ s : ℝ in z₁.im..z₂.im,
          (((z₂.re - z.re : ℝ) : ℂ) + (((s - z.im) : ℝ) : ℂ) * Complex.I)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only
      rw [integrand_eq]
    rw [hcongr, integral_U (z₂.re - z.re) z.im z₁.im z₂.im (by rw [← hp2def]; exact hp2')]
  have e4 : (∫ y : ℝ in z₁.im..z₂.im, (fun u : ℂ => (u - z)⁻¹) (z₁.re + y * I)) =
      U p1 q2 - U p1 q1 := by
    have hcongr : (∫ y : ℝ in z₁.im..z₂.im, (fun u : ℂ => (u - z)⁻¹) (z₁.re + y * I)) =
        ∫ s : ℝ in z₁.im..z₂.im,
          (((z₁.re - z.re : ℝ) : ℂ) + (((s - z.im) : ℝ) : ℂ) * Complex.I)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only
      rw [integrand_eq]
    rw [hcongr, integral_U (z₁.re - z.re) z.im z₁.im z₂.im (by rw [← hp1def]; exact hp1')]
  simp only [bdry]
  rw [e1, e2, e3, e4]
  -- everything is now at the four corners of the rectangle
  have h21 : Real.arctan (p2 / q1) + Real.arctan (q1 / p2) = -(π / 2) :=
    arctan_div_add_of_neg (by nlinarith)
  have h11 : Real.arctan (p1 / q1) + Real.arctan (q1 / p1) = π / 2 :=
    arctan_div_add_of_pos (by nlinarith)
  have h22 : Real.arctan (p2 / q2) + Real.arctan (q2 / p2) = π / 2 :=
    arctan_div_add_of_pos (by nlinarith)
  have h12 : Real.arctan (p1 / q2) + Real.arctan (q2 / p1) = -(π / 2) :=
    arctan_div_add_of_neg (by nlinarith)
  have hW21 := W_sub_I_mul_U p2 q1 hp2' hq1'
  have hW11 := W_sub_I_mul_U p1 q1 hp1' hq1'
  have hW22 := W_sub_I_mul_U p2 q2 hp2' hq2'
  have hW12 := W_sub_I_mul_U p1 q2 hp1' hq2'
  have hsum : Pn p2 q1 - Pn p1 q1 - Pn p2 q2 + Pn p1 q2 = 2 * π := by
    simp only [Pn]
    linarith
  have k21 : W p2 q1 = ((Pn p2 q1 : ℝ) : ℂ) * Complex.I + Complex.I * U p2 q1 := by
    rw [← hW21]; ring
  have k11 : W p1 q1 = ((Pn p1 q1 : ℝ) : ℂ) * Complex.I + Complex.I * U p1 q1 := by
    rw [← hW11]; ring
  have k22 : W p2 q2 = ((Pn p2 q2 : ℝ) : ℂ) * Complex.I + Complex.I * U p2 q2 := by
    rw [← hW22]; ring
  have k12 : W p1 q2 = ((Pn p1 q2 : ℝ) : ℂ) * Complex.I + Complex.I * U p1 q2 := by
    rw [← hW12]; ring
  have step : W p2 q1 - W p1 q1 - (W p2 q2 - W p1 q2) +
      Complex.I * (U p2 q2 - U p2 q1) - Complex.I * (U p1 q2 - U p1 q1) =
      ((Pn p2 q1 - Pn p1 q1 - Pn p2 q2 + Pn p1 q2 : ℝ) : ℂ) * Complex.I := by
    rw [k21, k11, k22, k12]
    push_cast
    ring
  rw [step, hsum]
  push_cast
  ring
/-! ## The rectangle argument principle

Mathlib's Cauchy–Goursat theorem for a rectangle gives the vanishing of the boundary
integral of any function differentiable on the closed rectangle.  Applied to `u'/u` for
`u` analytic and zero-free this gives the vanishing of the "unit factor" contribution to
the argument principle; the single-factor contribution `n / (w - z₀)` is exactly the
winding number computed above.  What is *not* done here is the factorisation of a
meromorphic function into a finite product of such factors times a zero-free analytic
unit (Mathlib has the normal form, but assembling the global product is a substantial
piece of work); accordingly the argument principle itself is stated below as the
predicate `RectAP`, and everything that follows from it is proved.
-/

/-- The open rectangle with corners `z₁`, `z₂`. -/
noncomputable def openRect (z₁ z₂ : ℂ) : Set ℂ := Ioo z₁.re z₂.re ×ℂ Ioo z₁.im z₂.im

/-- The closed rectangle with corners `z₁`, `z₂`, as used by Mathlib's Cauchy–Goursat. -/
noncomputable def closedRect (z₁ z₂ : ℂ) : Set ℂ := [[z₁.re, z₂.re]] ×ℂ [[z₁.im, z₂.im]]

/-- `divSum f U` is the sum of the divisor of `f` over `U`: the number of zeros of `f` in
`U` minus its number of poles in `U`, counted with multiplicity.  (Same definition as
`RoucheScope.divSum` of member m5.) -/
noncomputable def divSum (f : ℂ → ℂ) (U : Set ℂ) : ℤ := ∑ᶠ z, MeromorphicOn.divisor f U z

/-- **The argument principle for a rectangle**, as a predicate: the boundary integral of the
logarithmic derivative of `f` counts the zeros minus the poles of `f` inside the rectangle. -/
noncomputable def RectAP (f : ℂ → ℂ) (z₁ z₂ : ℂ) : Prop :=
  bdry (logDeriv f) z₁ z₂ = 2 * (Real.pi : ℂ) * I * (divSum f (openRect z₁ z₂) : ℂ)

/-! ### Cauchy–Goursat for `bdry`, and the unit factor -/

lemma mem_closedRect_of {z₁ z₂ : ℂ} {x y : ℝ}
    (hx : x ∈ uIcc z₁.re z₂.re) (hy : y ∈ uIcc z₁.im z₂.im) :
    ((x : ℂ) + (y : ℂ) * Complex.I) ∈ closedRect z₁ z₂ := by
  rw [closedRect, Complex.mem_reProdIm, re_add_mul_I, im_add_mul_I]
  exact ⟨hx, hy⟩

lemma bdry_congr {f g : ℂ → ℂ} {z₁ z₂ : ℂ}
    (h : ∀ w ∈ closedRect z₁ z₂, f w = g w) : bdry f z₁ z₂ = bdry g z₁ z₂ := by
  have hmem1 : z₁.im ∈ uIcc z₁.im z₂.im := left_mem_uIcc
  have hmem2 : z₂.im ∈ uIcc z₁.im z₂.im := right_mem_uIcc
  have hmem3 : z₂.re ∈ uIcc z₁.re z₂.re := right_mem_uIcc
  have hmem4 : z₁.re ∈ uIcc z₁.re z₂.re := left_mem_uIcc
  simp only [bdry]
  rw [intervalIntegral.integral_congr (fun x hx => h _ (mem_closedRect_of hx hmem1)),
    intervalIntegral.integral_congr (fun x hx => h _ (mem_closedRect_of hx hmem2)),
    intervalIntegral.integral_congr (fun y hy => h _ (mem_closedRect_of hmem3 hy)),
    intervalIntegral.integral_congr (fun y hy => h _ (mem_closedRect_of hmem4 hy))]

/-- **Cauchy–Goursat for a rectangle, in the `bdry` normal form.** -/
theorem bdry_eq_zero_of_differentiableOn (f : ℂ → ℂ) (z₁ z₂ : ℂ)
    (H : DifferentiableOn ℂ f (closedRect z₁ z₂)) : bdry f z₁ z₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z₁ z₂ H
  simpa only [bdry, closedRect, smul_eq_mul] using h

/-- The derivative of an analytic function is analytic, so the logarithmic derivative of an
analytic zero-free function is differentiable. -/
lemma differentiableAt_logDeriv {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) (hne : f w ≠ 0) :
    DifferentiableAt ℂ (logDeriv f) w := by
  have h1 : AnalyticAt ℂ (deriv f) w := hf.deriv
  have h2 : AnalyticAt ℂ (fun z => deriv f z / f z) w := h1.div hf hne
  have h3 : DifferentiableAt ℂ (fun z => deriv f z / f z) w := h2.differentiableAt
  exact h3

/-- **The zero-free analytic factor contributes nothing**: if `u` is analytic and nonzero on
a neighbourhood of the closed rectangle then `∮_{∂R} u'/u = 0`.  This is the step of the
argument principle that cancels the unit factor. -/
theorem bdry_logDeriv_eq_zero_of_analyticOn_ne_zero {u : ℂ → ℂ} {z₁ z₂ : ℂ}
    (hu : AnalyticOnNhd ℂ u (closedRect z₁ z₂)) (hne : ∀ w ∈ closedRect z₁ z₂, u w ≠ 0) :
    bdry (logDeriv u) z₁ z₂ = 0 :=
  bdry_eq_zero_of_differentiableOn (logDeriv u) z₁ z₂ fun w hw =>
    (differentiableAt_logDeriv (hu w hw) (hne w hw)).differentiableWithinAt

/-! ### From the argument principle to Rouché on a rectangle -/

lemma intCast_ne_half' (k : ℤ) : ((k : ℝ)) ≠ 1 / 2 := by
  intro h
  have h2 : (2 * k : ℤ) = 1 := by
    exact_mod_cast (show ((2 * k : ℤ) : ℝ) = 1 by push_cast; linarith)
  omega

/-- A continuous complex-valued function on `[u,v]` that takes only integer values is
constant.  (The `[0,1]` case is `RoucheScope.eq_of_continuousOn_intValued` of m5.) -/
lemma eq_of_continuousOn_intValued {ψ : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hψ : ContinuousOn ψ (Icc u v)) (hint : ∀ t ∈ Icc u v, ∃ n : ℤ, ψ t = (n : ℂ)) :
    ψ u = ψ v := by
  by_contra hne
  have hρ : ContinuousOn (fun t => ‖ψ t - ψ u‖) (Icc u v) :=
    (hψ.sub continuousOn_const).norm
  have hcast : ∀ n m : ℤ, (n : ℂ) - (m : ℂ) = ((n - m : ℤ) : ℂ) := by
    intro n m; push_cast; ring
  have h1 : (1 : ℝ) ≤ ‖ψ v - ψ u‖ := by
    obtain ⟨n, hn⟩ := hint v ⟨huv, le_rfl⟩
    obtain ⟨m, hm⟩ := hint u ⟨le_rfl, huv⟩
    rw [hn, hm, hcast, Complex.norm_intCast]
    have hnm : n - m ≠ 0 := by
      intro h0
      have hnm' : n = m := by omega
      exact hne (by rw [hn, hm, hnm'])
    have := Int.one_le_abs hnm
    exact_mod_cast this
  have hmem : (1 / 2 : ℝ) ∈ Icc (‖ψ u - ψ u‖) (‖ψ v - ψ u‖) := by
    rw [sub_self, norm_zero]
    constructor <;> linarith
  obtain ⟨t, ht, hval⟩ := intermediate_value_Icc huv hρ hmem
  obtain ⟨n, hn⟩ := hint t ht
  obtain ⟨m, hm⟩ := hint u ⟨le_rfl, huv⟩
  simp only at hval
  rw [hn, hm, hcast, Complex.norm_intCast] at hval
  rcases abs_choice (((n - m : ℤ)) : ℝ) with h | h
  · rw [h] at hval
    exact intCast_ne_half' (n - m) hval
  · rw [h] at hval
    exact intCast_ne_half' (-(n - m)) (by rw [Int.cast_neg]; linarith)

/-- **The argument principle for a rectangle implies constancy of the zero-pole count along a
continuous family**: if every member of the family satisfies the rectangle argument principle
and the boundary integrals depend continuously on the parameter, the divisor sums on the
open rectangle agree at the two ends. -/
theorem divSum_eq_of_rectAP {F : ℝ → ℂ → ℂ} {z₁ z₂ : ℂ}
    (hAP : ∀ t ∈ Icc (0 : ℝ) 1, RectAP (F t) z₁ z₂)
    (hcont : ContinuousOn (fun t => bdry (logDeriv (F t)) z₁ z₂) (Icc 0 1)) :
    divSum (F 1) (openRect z₁ z₂) = divSum (F 0) (openRect z₁ z₂) := by
  have htwopi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero h2 hp) Complex.I_ne_zero
  have h2 : ContinuousOn
      (fun t => (2 * (Real.pi : ℂ) * I)⁻¹ * bdry (logDeriv (F t)) z₁ z₂) (Icc 0 1) :=
    continuousOn_const.mul hcont
  have hψ : ContinuousOn (fun t => (divSum (F t) (openRect z₁ z₂) : ℂ)) (Icc 0 1) := by
    refine h2.congr ?_
    intro t ht
    simp only []
    rw [show bdry (logDeriv (F t)) z₁ z₂
        = 2 * (Real.pi : ℂ) * I * (divSum (F t) (openRect z₁ z₂) : ℂ) from hAP t ht]
    field_simp
  have heq : (fun t => (divSum (F t) (openRect z₁ z₂) : ℂ)) 0
      = (fun t => (divSum (F t) (openRect z₁ z₂) : ℂ)) 1 :=
    eq_of_continuousOn_intValued (by norm_num : (0 : ℝ) ≤ 1) hψ fun t _ =>
      ⟨divSum (F t) (openRect z₁ z₂), rfl⟩
  simp only at heq
  exact_mod_cast heq.symm

/-- **Rouché on a rectangle, conditional on the rectangle argument principle.**  `f = F 1`
and `g = F 0` for the straight-line family `F t = g + t (f - g)`. -/
theorem rouche_rect {f g : ℂ → ℂ} {z₁ z₂ : ℂ}
    (hAP : ∀ t ∈ Icc (0 : ℝ) 1, RectAP (fun w => g w + (t : ℂ) * (f w - g w)) z₁ z₂)
    (hcont : ContinuousOn
      (fun (t : ℝ) => bdry (logDeriv (fun w => g w + (t : ℂ) * (f w - g w))) z₁ z₂)
      (Icc 0 1)) :
    divSum f (openRect z₁ z₂) = divSum g (openRect z₁ z₂) := by
  have h := divSum_eq_of_rectAP (F := fun t w => g w + (t : ℂ) * (f w - g w)) hAP hcont
  simpa using h

/-- The pointwise estimate behind Rouché: on the boundary, the straight-line family from `g`
to `f` never vanishes as soon as `‖f - g‖ < ‖g‖`. -/
lemma family_ne_zero {f g : ℂ} (h : ‖f - g‖ < ‖g‖) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    g + (t : ℂ) * (f - g) ≠ 0 := by
  intro hz
  have hgs : g = -((t : ℂ) * (f - g)) := by linear_combination hz
  have hc : ‖(t : ℂ)‖ = t := by
    have h1' : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]
      ring
    nlinarith [norm_nonneg (t : ℂ)]
  have hb : ‖(t : ℂ) * (f - g)‖ ≤ ‖f - g‖ := by
    rw [norm_mul, hc]
    nlinarith [norm_nonneg (f - g)]
  have h2 : ‖f - g‖ < ‖(t : ℂ) * (f - g)‖ := by
    have hgg : ‖g‖ = ‖(t : ℂ) * (f - g)‖ := by
      simpa using congrArg norm hgs
    linarith
  linarith

/-- **Rouché on a rectangle, for an interval of parameters**: if every member of the family
satisfies the rectangle argument principle on the rectangle, the boundary integrals depend
continuously on the parameter, and the zero-pole count `Z` is the divisor sum, then `Z` is
constant on the parameter interval.  This is the shape of one Rouché cell of the project's
certificate (`RouchePreserves` of `HurwitzReduction.lean`). -/
theorem divSum_eq_on_Icc_of_rectAP {F : ℝ → ℂ → ℂ} {z₁ z₂ : ℂ} {u v : ℝ} (huv : u ≤ v)
    (hAP : ∀ a ∈ Icc u v, RectAP (F a) z₁ z₂)
    (hcont : ContinuousOn (fun a => bdry (logDeriv (F a)) z₁ z₂) (Icc u v)) :
    ∀ a ∈ Icc u v, divSum (F a) (openRect z₁ z₂) = divSum (F u) (openRect z₁ z₂) := by
  intro a ha
  have hua : u ≤ a := ha.1
  have hAP' : ∀ t ∈ Icc (0 : ℝ) 1, RectAP (fun w => F (u + t * (a - u)) w) z₁ z₂ := by
    intro t ht
    have ht' : u + t * (a - u) ∈ Icc u v := by
      constructor
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2, ha.2]
    exact hAP _ ht'
  have hcont' : ContinuousOn
      (fun t => bdry (logDeriv (fun w => F (u + t * (a - u)) w)) z₁ z₂) (Icc 0 1) := by
    refine hcont.comp (by fun_prop) ?_
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2, ha.2]
  have h := divSum_eq_of_rectAP hAP' hcont'
  simpa using h

/-- The `RouchePreserves` form of the rectangle Rouché step: the zero count is constant on
the parameter interval, equal to its value at the left endpoint. -/
theorem rouchePreserves_of_rectAP {Z : ℝ → ℕ} {F : ℝ → ℂ → ℂ} {z₁ z₂ : ℂ} {u v : ℝ}
    (huv : u ≤ v)
    (hAP : ∀ a ∈ Icc u v, RectAP (F a) z₁ z₂)
    (hcont : ContinuousOn (fun a => bdry (logDeriv (F a)) z₁ z₂) (Icc u v))
    (hZ : ∀ a ∈ Icc u v, (Z a : ℤ) = divSum (F a) (openRect z₁ z₂)) :
    ∀ x ∈ Icc u v, Z x = Z u := by
  intro x hx
  have h := divSum_eq_on_Icc_of_rectAP huv hAP hcont x hx
  have h2 : (Z x : ℤ) = (Z u : ℤ) := by rw [hZ x hx, h, ← hZ u ⟨le_rfl, huv⟩]
  exact_mod_cast h2

/-! ## R4: the rectangle argument principle from the meromorphic factorisation

The factorisation `f = (∏ᶠ u, (· - u)^(divisor f U u)) • g` with `g` analytic and zero-free is
`MeromorphicOn.extract_zeros_poles` (Mathlib).  Below: the per-factor integrals on the rectangle
(from R3 and from Cauchy–Goursat), the codiscrete transfer of the equality to the boundary, the
product rule for `logDeriv`, and the assembly.
-/

section ArgumentPrinciple

lemma mem_openRect_iff {z₁ z₂ w : ℂ} :
    w ∈ openRect z₁ z₂ ↔
      (z₁.re < w.re ∧ w.re < z₂.re) ∧ (z₁.im < w.im ∧ w.im < z₂.im) := by
  rw [openRect, Complex.mem_reProdIm, mem_Ioo, mem_Ioo]

/-- The logarithmic derivative of a single factor. -/
lemma logDeriv_sub_zpow (w : ℂ) (n : ℤ) {z : ℂ} (hz : z ≠ w) :
    logDeriv (fun y : ℂ => (y - w) ^ n) z = (n : ℂ) / (z - w) := by
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr hz
  have hderiv : HasDerivAt (fun y : ℂ => (y - w) ^ n) ((n : ℂ) * (z - w) ^ (n - 1)) z := by
    have h₁ : HasDerivAt (fun u : ℂ => u ^ n) ((n : ℂ) * (z - w) ^ (n - 1)) (z - w) :=
      hasDerivAt_zpow n (z - w) (Or.inl hzw)
    simpa [Function.comp_def] using h₁.comp z ((hasDerivAt_id z).sub_const w)
  simp only [logDeriv, Pi.div_apply, hderiv.deriv]
  rw [zpow_sub_one₀ hzw]
  field_simp

/-- The logarithmic derivative of a finite product of factors. -/
lemma logDeriv_prod_sub_zpow (s : Finset ℂ) (m : ℂ → ℤ) {z : ℂ} (hz : ∀ w ∈ s, z ≠ w) :
    logDeriv (fun y : ℂ => ∏ w ∈ s, (y - w) ^ m w) z = ∑ w ∈ s, (m w : ℂ) / (z - w) := by
  rw [logDeriv_prod (f := fun w y => (y - w) ^ m w) ?_ ?_]
  · exact Finset.sum_congr rfl fun w hw => logDeriv_sub_zpow w (m w) (hz w hw)
  · intro w hw
    exact zpow_ne_zero _ (sub_ne_zero.mpr (hz w hw))
  · intro w hw
    exact (differentiableAt_id.sub_const w).zpow (Or.inl (sub_ne_zero.mpr (hz w hw)))

/-! ### Continuity on the four sides of the rectangle -/

/-- `f` is continuous on the four sides of the rectangle with corners `z₁`, `z₂`. -/
def ContinuousOnBdry (f : ℂ → ℂ) (z₁ z₂ : ℂ) : Prop :=
  ContinuousOn (fun t : ℝ => f (t + z₁.im * I)) (uIcc z₁.re z₂.re) ∧
    ContinuousOn (fun t : ℝ => f (t + z₂.im * I)) (uIcc z₁.re z₂.re) ∧
    ContinuousOn (fun s : ℝ => f (z₁.re + s * I)) (uIcc z₁.im z₂.im) ∧
    ContinuousOn (fun s : ℝ => f (z₂.re + s * I)) (uIcc z₁.im z₂.im)

lemma ContinuousOnBdry.add {f g : ℂ → ℂ} (hf : ContinuousOnBdry f z₁ z₂)
    (hg : ContinuousOnBdry g z₁ z₂) :
    ContinuousOnBdry (fun z => f z + g z) z₁ z₂ :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

lemma ContinuousOnBdry.const_mul (a : ℂ) {f : ℂ → ℂ} (hf : ContinuousOnBdry f z₁ z₂) :
    ContinuousOnBdry (fun z => a * f z) z₁ z₂ :=
  ⟨continuousOn_const.mul hf.1, continuousOn_const.mul hf.2.1,
    continuousOn_const.mul hf.2.2.1, continuousOn_const.mul hf.2.2.2⟩

lemma ContinuousOnBdry.of_continuousOn {f : ℂ → ℂ} (hf : ContinuousOn f (closedRect z₁ z₂)) :
    ContinuousOnBdry f z₁ z₂ := by
  have key : ∀ y ∈ uIcc z₁.im z₂.im, ∀ x ∈ uIcc z₁.re z₂.re,
      ((x : ℂ) + (y : ℂ) * I) ∈ closedRect z₁ z₂ := fun y hy x hx => mem_closedRect_of hx hy
  refine ⟨hf.comp ?_ ?_, hf.comp ?_ ?_, hf.comp ?_ ?_, hf.comp ?_ ?_⟩
  · fun_prop
  · intro t ht; exact key z₁.im (left_mem_uIcc) t ht
  · fun_prop
  · intro t ht; exact key z₂.im (right_mem_uIcc) t ht
  · fun_prop
  · intro s hs; exact key s hs z₁.re left_mem_uIcc
  · fun_prop
  · intro s hs; exact key s hs z₂.re right_mem_uIcc

/-- `a / (· - w)` is continuous on the four sides when `w` is inside the open rectangle. -/
lemma ContinuousOnBdry.div_sub (a : ℂ) {z₁ z₂ w : ℂ} (hw : w ∈ openRect z₁ z₂) :
    ContinuousOnBdry (fun z => a / (z - w)) z₁ z₂ := by
  rw [mem_openRect_iff] at hw
  obtain ⟨⟨h11, h12⟩, h21, h22⟩ := hw
  have hne₁ : ∀ t : ℝ, ((t : ℂ) + (z₁.im : ℂ) * I - w) ≠ 0 := by
    intro t h
    have h' : ((t : ℂ) + (z₁.im : ℂ) * Complex.I) = w := sub_eq_zero.mp h
    have him : z₁.im = w.im := by simpa [im_add_mul_I] using congrArg Complex.im h'
    linarith
  have hne₂ : ∀ t : ℝ, ((t : ℂ) + (z₂.im : ℂ) * I - w) ≠ 0 := by
    intro t h
    have h' : ((t : ℂ) + (z₂.im : ℂ) * Complex.I) = w := sub_eq_zero.mp h
    have him : z₂.im = w.im := by simpa [im_add_mul_I] using congrArg Complex.im h'
    linarith
  have hne₃ : ∀ t : ℝ, ((z₁.re : ℂ) + (t : ℂ) * I - w) ≠ 0 := by
    intro t h
    have h' : ((z₁.re : ℂ) + (t : ℂ) * Complex.I) = w := sub_eq_zero.mp h
    have hre : z₁.re = w.re := by simpa [re_add_mul_I] using congrArg Complex.re h'
    linarith
  have hne₄ : ∀ t : ℝ, ((z₂.re : ℂ) + (t : ℂ) * I - w) ≠ 0 := by
    intro t h
    have h' : ((z₂.re : ℂ) + (t : ℂ) * Complex.I) = w := sub_eq_zero.mp h
    have hre : z₂.re = w.re := by simpa [re_add_mul_I] using congrArg Complex.re h'
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ContinuousOn.div continuousOn_const (by fun_prop) (fun t _ => hne₁ t)
  · exact ContinuousOn.div continuousOn_const (by fun_prop) (fun t _ => hne₂ t)
  · exact ContinuousOn.div continuousOn_const (by fun_prop) (fun t _ => hne₃ t)
  · exact ContinuousOn.div continuousOn_const (by fun_prop) (fun t _ => hne₄ t)

/-! ### Linearity of the boundary integral -/

lemma bdry_const_mul (a : ℂ) (f : ℂ → ℂ) (z₁ z₂ : ℂ) :
    bdry (fun w => a * f w) z₁ z₂ = a * bdry f z₁ z₂ := by
  simp only [bdry, intervalIntegral.integral_const_mul]
  ring

lemma bdry_add {f g : ℂ → ℂ} {z₁ z₂ : ℂ} (hf : ContinuousOnBdry f z₁ z₂)
    (hg : ContinuousOnBdry g z₁ z₂) :
    bdry (fun w => f w + g w) z₁ z₂ = bdry f z₁ z₂ + bdry g z₁ z₂ := by
  simp only [bdry, intervalIntegral.integral_add (hf.1.intervalIntegrable) (hg.1.intervalIntegrable),
    intervalIntegral.integral_add (hf.2.1.intervalIntegrable) (hg.2.1.intervalIntegrable),
    intervalIntegral.integral_add (hf.2.2.1.intervalIntegrable) (hg.2.2.1.intervalIntegrable),
    intervalIntegral.integral_add (hf.2.2.2.intervalIntegrable) (hg.2.2.2.intervalIntegrable)]
  ring

lemma bdry_zero (z₁ z₂ : ℂ) : bdry (0 : ℂ → ℂ) z₁ z₂ = 0 := by
  simp [bdry]

/-! ### Points of a side are not in the open rectangle -/

lemma notMem_openRect_horiz₁ {z₁ z₂ : ℂ} {t : ℝ} :
    ((t : ℂ) + (z₁.im : ℂ) * Complex.I) ∉ openRect z₁ z₂ := by
  rw [openRect, Complex.mem_reProdIm, im_add_mul_I]
  simp

lemma notMem_openRect_horiz₂ {z₁ z₂ : ℂ} {t : ℝ} :
    ((t : ℂ) + (z₂.im : ℂ) * Complex.I) ∉ openRect z₁ z₂ := by
  rw [openRect, Complex.mem_reProdIm, im_add_mul_I]
  simp

lemma notMem_openRect_vert₁ {z₁ z₂ : ℂ} {s : ℝ} :
    ((z₁.re : ℂ) + (s : ℂ) * Complex.I) ∉ openRect z₁ z₂ := by
  rw [openRect, Complex.mem_reProdIm, re_add_mul_I]
  simp

lemma notMem_openRect_vert₂ {z₁ z₂ : ℂ} {s : ℝ} :
    ((z₂.re : ℂ) + (s : ℂ) * Complex.I) ∉ openRect z₁ z₂ := by
  rw [openRect, Complex.mem_reProdIm, re_add_mul_I]
  simp

/-- The boundary integral only depends on the values on the boundary (the four sides). -/
lemma bdry_congr_of_boundary {f g : ℂ → ℂ} {z₁ z₂ : ℂ}
    (h : ∀ z ∈ closedRect z₁ z₂, z ∉ openRect z₁ z₂ → f z = g z) :
    bdry f z₁ z₂ = bdry g z₁ z₂ := by
  simp only [bdry]
  rw [intervalIntegral.integral_congr
      (fun t ht => h _ (mem_closedRect_of ht left_mem_uIcc) notMem_openRect_horiz₁),
    intervalIntegral.integral_congr
      (fun t ht => h _ (mem_closedRect_of ht right_mem_uIcc) notMem_openRect_horiz₂),
    intervalIntegral.integral_congr
      (fun s hs => h _ (mem_closedRect_of left_mem_uIcc hs) notMem_openRect_vert₁),
    intervalIntegral.integral_congr
      (fun s hs => h _ (mem_closedRect_of right_mem_uIcc hs) notMem_openRect_vert₂)]

/-- A factor `(· - w)^n` with `w` strictly inside the rectangle contributes `n · 2πi`. -/
theorem bdry_logDeriv_sub_zpow_of_mem {z₁ z₂ : ℂ} {w : ℂ} (h1 : z₁.re < w.re)
    (h2 : w.re < z₂.re) (h3 : z₁.im < w.im) (h4 : w.im < z₂.im) (n : ℤ) :
    bdry (logDeriv fun z => (z - w) ^ n) z₁ z₂ = (n : ℂ) * (2 * (Real.pi : ℂ) * I) := by
  have hw : w ∈ openRect z₁ z₂ := by rw [mem_openRect_iff]; exact ⟨⟨h1, h2⟩, h3, h4⟩
  have hEq : ∀ z ∈ closedRect z₁ z₂, z ∉ openRect z₁ z₂ →
      logDeriv (fun y : ℂ => (y - w) ^ n) z = (n : ℂ) * (z - w)⁻¹ := by
    intro z _ hzo
    have hzw : z ≠ w := fun h => hzo (h ▸ hw)
    rw [logDeriv_sub_zpow w n hzw, div_eq_mul_inv]
  have hdiv : bdry (fun z => (n : ℂ) * (z - w)⁻¹) z₁ z₂ = (n : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    rw [bdry_const_mul, bdry_sub_inv_eq_two_pi_I z₁ z₂ w h1 h2 h3 h4]
  rw [← hdiv]
  exact bdry_congr_of_boundary hEq

/-- A factor `(· - w)^n` with `w` outside the closed rectangle contributes nothing. -/
theorem bdry_logDeriv_sub_zpow_of_notMem {z₁ z₂ : ℂ} {w : ℂ} (hw : w ∉ closedRect z₁ z₂) (n : ℤ) :
    bdry (logDeriv fun z => (z - w) ^ n) z₁ z₂ = 0 := by
  have hEq : ∀ z ∈ closedRect z₁ z₂, z ∉ openRect z₁ z₂ →
      logDeriv (fun y : ℂ => (y - w) ^ n) z = (n : ℂ) * (z - w)⁻¹ := by
    intro z hz _
    have hzw : z ≠ w := fun h => hw (h ▸ hz)
    rw [logDeriv_sub_zpow w n hzw, div_eq_mul_inv]
  have hzero : bdry (fun z : ℂ => (z - w)⁻¹) z₁ z₂ = 0 := by
    refine bdry_eq_zero_of_differentiableOn (fun z : ℂ => (z - w)⁻¹) z₁ z₂ (fun z hz => ?_)
    have hzw : z - w ≠ 0 := by
      intro h
      have hzw' : z = w := sub_eq_zero.mp h
      exact hw (hzw' ▸ hz)
    exact DifferentiableAt.differentiableWithinAt
      (DifferentiableAt.inv (by fun_prop) hzw)
  rw [bdry_congr_of_boundary hEq, bdry_const_mul, hzero, mul_zero]

lemma openRect_subset_closedRect (z₁ z₂ : ℂ) : openRect z₁ z₂ ⊆ closedRect z₁ z₂ := by
  intro z hz
  rw [mem_openRect_iff] at hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rw [← Complex.re_add_im z]
  exact mem_closedRect_of
    (by rw [mem_uIcc]; exact Or.inl ⟨le_of_lt h1, le_of_lt h2⟩)
    (by rw [mem_uIcc]; exact Or.inl ⟨le_of_lt h3, le_of_lt h4⟩)

lemma continuousOnBdry_finset_sum_div (s : Finset ℂ) (a : ℂ → ℂ) {z₁ z₂ : ℂ}
    (hs : ∀ w ∈ s, w ∈ openRect z₁ z₂ ∨ w ∉ closedRect z₁ z₂) :
    ContinuousOnBdry (fun z : ℂ => ∑ w ∈ s, a w / (z - w)) z₁ z₂ := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun z : ℂ => ∑ w ∈ (∅ : Finset ℂ), a w / (z - w)) = 0 := by
      funext z; simp
    rw [h0]
    exact ContinuousOnBdry.of_continuousOn continuousOn_const
  | insert y t hy ih =>
    have hyt : y ∈ openRect z₁ z₂ ∨ y ∉ closedRect z₁ z₂ :=
      hs y (Finset.mem_insert_self y t)
    have hts : ∀ w ∈ t, w ∈ openRect z₁ z₂ ∨ w ∉ closedRect z₁ z₂ :=
      fun w hw => hs w (Finset.mem_insert_of_mem hw)
    have hsplit2 : (fun z : ℂ => ∑ w ∈ insert y t, a w / (z - w))
        = fun z => a y / (z - y) + ∑ w ∈ t, a w / (z - w) := by
      funext z; rw [Finset.sum_insert hy]
    rw [hsplit2]
    refine ContinuousOnBdry.add ?_ (ih hts)
    rcases hyt with h | h
    · exact ContinuousOnBdry.div_sub (a y) h
    · refine ContinuousOnBdry.of_continuousOn ?_
      refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
      intro z hz hh
      exact h (sub_eq_zero.mp hh ▸ hz)

theorem bdry_finset_sum_div (s : Finset ℂ) (a : ℂ → ℂ) {z₁ z₂ : ℂ}
    (hs : ∀ w ∈ s, w ∈ openRect z₁ z₂ ∨ w ∉ closedRect z₁ z₂) :
    bdry (fun z => ∑ w ∈ s, a w / (z - w)) z₁ z₂
      = ∑ w ∈ s.filter (fun w => w ∈ openRect z₁ z₂), a w * (2 * (Real.pi : ℂ) * I) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun z : ℂ => ∑ w ∈ (∅ : Finset ℂ), a w / (z - w)) = 0 := by
      funext z; simp
    rw [h0, bdry_zero]; simp
  | insert x s hx ih =>
    have hxs : x ∈ openRect z₁ z₂ ∨ x ∉ closedRect z₁ z₂ :=
      hs x (Finset.mem_insert_self x s)
    have hss : ∀ w ∈ s, w ∈ openRect z₁ z₂ ∨ w ∉ closedRect z₁ z₂ :=
      fun w hw => hs w (Finset.mem_insert_of_mem hw)
    have hsplit : (fun z : ℂ => ∑ w ∈ insert x s, a w / (z - w))
        = fun z => a x / (z - x) + ∑ w ∈ s, a w / (z - w) := by
      funext z; rw [Finset.sum_insert hx]
    have hcontS : ContinuousOnBdry (fun z : ℂ => ∑ w ∈ s, a w / (z - w)) z₁ z₂ :=
      continuousOnBdry_finset_sum_div s a hss
    have hcontX : ContinuousOnBdry (fun z : ℂ => a x / (z - x)) z₁ z₂ := by
      rcases hxs with h | h
      · exact ContinuousOnBdry.div_sub (a x) h
      · refine ContinuousOnBdry.of_continuousOn ?_
        refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
        intro z hz hh
        have hzx : z = x := sub_eq_zero.mp hh
        exact h (hzx ▸ hz)
    rw [hsplit, bdry_add hcontX hcontS, ih hss, Finset.filter_insert]
    by_cases hxo : x ∈ openRect z₁ z₂
    · rw [if_pos hxo]
      have hmem := mem_openRect_iff.mp hxo
      have hx1 : z₁.re < x.re := hmem.1.1
      have hx2 : x.re < z₂.re := hmem.1.2
      have hx3 : z₁.im < x.im := hmem.2.1
      have hx4 : x.im < z₂.im := hmem.2.2
      have hfac : bdry (fun z : ℂ => a x / (z - x)) z₁ z₂
          = a x * (2 * (Real.pi : ℂ) * I) := by
        have h1 : (fun z : ℂ => a x / (z - x)) = fun z => a x * ((z - x)⁻¹) := by
          funext z; rw [div_eq_mul_inv]
        rw [h1, bdry_const_mul, bdry_sub_inv_eq_two_pi_I z₁ z₂ x hx1 hx2 hx3 hx4]
      rw [hfac, Finset.sum_insert (by intro hh; exact hx (Finset.mem_of_mem_filter x hh))]
    · rw [if_neg hxo]
      have hxc : x ∉ closedRect z₁ z₂ := by
        rcases hxs with h | h
        · exact absurd h hxo
        · exact h
      have hfac : bdry (fun z : ℂ => a x / (z - x)) z₁ z₂ = 0 := by
        have h1 : (fun z : ℂ => a x / (z - x)) = fun z => a x * ((z - x)⁻¹) := by
          funext z; rw [div_eq_mul_inv]
        have hz : bdry (fun z : ℂ => (z - x)⁻¹) z₁ z₂ = 0 := by
          refine bdry_eq_zero_of_differentiableOn (fun z : ℂ => (z - x)⁻¹) z₁ z₂ (fun z hz' => ?_)
          have hzw : z - x ≠ 0 := by
            intro hh
            have hzx : z = x := sub_eq_zero.mp hh
            exact hxc (hzx ▸ hz')
          exact DifferentiableAt.differentiableWithinAt (DifferentiableAt.inv (by fun_prop) hzw)
        rw [h1, bdry_const_mul, hz, mul_zero]
      rw [hfac, zero_add]

end ArgumentPrinciple


/-! ## The argument principle on a rectangle -/

section RectAP

variable {z₁ z₂ : ℂ}

/-- A closed rectangle in `ℂ` is compact. -/
lemma isCompact_closedRect : IsCompact (closedRect z₁ z₂) := by
  unfold closedRect
  exact isCompact_uIcc.reProdIm isCompact_uIcc

/-- A closed rectangle in `ℂ` is convex. -/
lemma convex_closedRect : Convex ℝ (closedRect z₁ z₂) := by
  have h := Complex.convexHull_reProdIm (uIcc z₁.re z₂.re) (uIcc z₁.im z₂.im)
  rw [(convex_uIcc z₁.re z₂.re).convexHull_eq, (convex_uIcc z₁.im z₂.im).convexHull_eq] at h
  unfold closedRect
  rw [← h]
  exact convex_convexHull ℝ _

/-- A closed rectangle in `ℂ` is preconnected. -/
lemma isPreconnected_closedRect : IsPreconnected (closedRect z₁ z₂) :=
  convex_closedRect.isPreconnected

/-- A nondegenerate closed rectangle is preperfect. -/
lemma preperfect_closedRect (hzx : z₁.re < z₂.re) (hzy : z₁.im < z₂.im) :
    Preperfect (closedRect z₁ z₂) := by
  refine isPreconnected_closedRect.preperfect_of_nontrivial ⟨z₁, ?_, z₂, ?_, ?_⟩
  · simp [closedRect, mem_reProdIm, uIcc]
  · simp [closedRect, mem_reProdIm, uIcc]
  · exact ne_of_apply_ne Complex.re (ne_of_lt hzx)

/-- The divisor of a meromorphic function on a closed rectangle has finite support. -/
lemma divisor_support_finite_closedRect {f : ℂ → ℂ} (hf : MeromorphicOn f (closedRect z₁ z₂)) :
    (MeromorphicOn.divisor f (closedRect z₁ z₂)).support.Finite :=
  (MeromorphicOn.divisor f (closedRect z₁ z₂)).finiteSupport isCompact_closedRect

end RectAP


/-! ### Continuity on the four sides -/

/-- `a / (· - w)` is continuous on the four sides when `w` is outside the closed rectangle. -/
lemma ContinuousOnBdry.div_sub_of_notMem {a w : ℂ} (hw : w ∉ closedRect z₁ z₂) :
    ContinuousOnBdry (fun z => a / (z - w)) z₁ z₂ := by
  refine ContinuousOnBdry.of_continuousOn ?_
  refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
  intro z hz h
  rw [sub_eq_zero] at h
  exact hw (h ▸ hz)

/-- The zero function is continuous on the four sides. -/
lemma ContinuousOnBdry.zero : ContinuousOnBdry (0 : ℂ → ℂ) z₁ z₂ :=
  ContinuousOnBdry.of_continuousOn continuousOn_const

/-- A finite sum of simple poles, each either inside the open rectangle or outside the closed one,
is continuous on the four sides. -/
lemma ContinuousOnBdry.finset_sum_div (s : Finset ℂ) (a : ℂ → ℂ)
    (h : ∀ w ∈ s, w ∈ openRect z₁ z₂ ∨ w ∉ closedRect z₁ z₂) :
    ContinuousOnBdry (fun z => ∑ w ∈ s, a w / (z - w)) z₁ z₂ := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun z : ℂ => ∑ w ∈ (∅ : Finset ℂ), a w / (z - w)) = 0 := by
      funext z; simp
    rw [h0]
    exact ContinuousOnBdry.zero (z₁ := z₁) (z₂ := z₂)
  | insert x s hx ih =>
    have hx' : x ∈ openRect z₁ z₂ ∨ x ∉ closedRect z₁ z₂ :=
      h x (Finset.mem_insert_self x s)
    have hs' : ∀ w ∈ s, w ∈ openRect z₁ z₂ ∨ w ∉ closedRect z₁ z₂ :=
      fun w hw => h w (Finset.mem_insert_of_mem hw)
    have hsplit : (fun z : ℂ => ∑ w ∈ insert x s, a w / (z - w))
        = fun z => a x / (z - x) + ∑ w ∈ s, a w / (z - w) := by
      funext z; rw [Finset.sum_insert hx]
    rw [hsplit]
    exact (show ContinuousOnBdry (fun z => a x / (z - x)) z₁ z₂ from
        hx'.elim (fun hw => ContinuousOnBdry.div_sub (a x) hw)
          (fun hw => ContinuousOnBdry.div_sub_of_notMem (a := a x) hw)).add (ih hs')

/-- `logDeriv g` is continuous on the four sides when `g` is analytic and zero-free there. -/
lemma ContinuousOnBdry.logDeriv_of_analytic {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedRect z₁ z₂)) (hne : ∀ z ∈ closedRect z₁ z₂, g z ≠ 0) :
    ContinuousOnBdry (logDeriv g) z₁ z₂ :=
  ContinuousOnBdry.of_continuousOn fun z hz =>
    (differentiableAt_logDeriv (hg z hz) (hne z hz)).continuousAt.continuousWithinAt


/-- The boundary of the closed rectangle: the closed rectangle minus its interior. -/
noncomputable def rectBoundary (z₁ z₂ : ℂ) : Set ℂ := closedRect z₁ z₂ \ openRect z₁ z₂

/-! ### Transferring a codiscrete equality to the rectangle integral -/

/-- Integrals over an interval agree when the functions differ on a finite set. -/
lemma intervalIntegral_congr_of_finite {f g : ℝ → ℂ} {a b : ℝ}
    (h : {x : ℝ | x ∈ uIcc a b ∧ f x ≠ g x}.Finite) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun x hx => ?_) (h.measure_zero (MeasureTheory.volume))
  simp only [Set.mem_ofPred_eq, Classical.not_imp] at hx
  exact ⟨Set.uIoc_subset_uIcc hx.1, hx.2⟩

/-- **Transfer to the boundary integral.** If two functions agree except on a set that is discrete
within the closed rectangle, their boundary integrals agree. -/
lemma bdry_congr_of_codiscreteWithin {f g : ℂ → ℂ} {z₁ z₂ : ℂ}
    (h : f =ᶠ[Filter.codiscreteWithin (closedRect z₁ z₂)] g) :
    bdry f z₁ z₂ = bdry g z₁ z₂ := by
  have hF : (closedRect z₁ z₂ \ {x : ℂ | f x = g x}).Finite :=
    isCompact_closedRect.finite_sdiff_of_mem_codiscreteWithin h
  have hhoriz : ∀ y ∈ uIcc z₁.im z₂.im,
      {t : ℝ | t ∈ uIcc z₁.re z₂.re ∧ f (t + y * I) ≠ g (t + y * I)}.Finite := by
    intro y hy
    refine Set.Finite.subset (hF.preimage (f := fun t : ℝ => (t : ℂ) + y * I) ?_) ?_
    · intro a _ b _ hh
      have := congrArg Complex.re hh
      simpa using this
    · intro t ht
      refine ⟨?_, ?_⟩
      · exact mem_closedRect_of ht.1 hy
      · simpa using ht.2
  have hvert : ∀ x ∈ uIcc z₁.re z₂.re,
      {s : ℝ | s ∈ uIcc z₁.im z₂.im ∧ f (x + s * I) ≠ g (x + s * I)}.Finite := by
    intro x hx
    refine Set.Finite.subset (hF.preimage (f := fun s : ℝ => (x : ℂ) + s * I) ?_) ?_
    · intro a _ b _ hh
      have := congrArg Complex.im hh
      simpa [Complex.add_im, Complex.ofReal_im, mul_one] using this
    · intro s hs
      refine ⟨?_, ?_⟩
      · exact mem_closedRect_of hx hs.1
      · simpa using hs.2
  simp only [bdry]
  rw [intervalIntegral_congr_of_finite (hhoriz z₁.im left_mem_uIcc),
    intervalIntegral_congr_of_finite (hhoriz z₂.im right_mem_uIcc),
    intervalIntegral_congr_of_finite (hvert z₁.re left_mem_uIcc),
    intervalIntegral_congr_of_finite (hvert z₂.re right_mem_uIcc)]

/-! ### The divisor sum over the open rectangle -/

/-- The divisor sum over the open rectangle is the sum of the divisor over the closed rectangle,
restricted to the open one. -/
lemma divSum_openRect_eq_sum {f : ℂ → ℂ} (hf : MeromorphicOn f (closedRect z₁ z₂))
    (hDfin : (MeromorphicOn.divisor f (closedRect z₁ z₂)).support.Finite) :
    divSum f (openRect z₁ z₂)
      = ∑ w ∈ hDfin.toFinset.filter (fun w => w ∈ openRect z₁ z₂),
          MeromorphicOn.divisor f (closedRect z₁ z₂) w := by
  classical
  have hsub := openRect_subset_closedRect (z₁ := z₁) (z₂ := z₂)
  have hmono : MeromorphicOn f (openRect z₁ z₂) := hf.mono_set hsub
  have hpt : ∀ z, MeromorphicOn.divisor f (openRect z₁ z₂) z
      = if z ∈ openRect z₁ z₂ then MeromorphicOn.divisor f (closedRect z₁ z₂) z else 0 := by
    intro z
    by_cases hz : z ∈ openRect z₁ z₂
    · rw [if_pos hz, MeromorphicOn.divisor_apply hmono hz,
        MeromorphicOn.divisor_apply hf (hsub hz)]
    · rw [if_neg hz, MeromorphicOn.divisor_def]; simp [hz]
  have hsupp : Function.support (fun z => MeromorphicOn.divisor f (openRect z₁ z₂) z)
      ⊆ ↑(hDfin.toFinset.filter (fun w => w ∈ openRect z₁ z₂)) := by
    intro z hz
    simp only [Function.mem_support, ne_eq] at hz
    have hzo : z ∈ openRect z₁ z₂ := by
      by_contra h
      exact hz (by rw [hpt, if_neg h])
    have hDz : MeromorphicOn.divisor f (closedRect z₁ z₂) z ≠ 0 := by
      intro h
      exact hz (by rw [hpt, if_pos hzo, h])
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset hDfin).mpr (by simpa [Function.mem_support] using hDz), hzo⟩)
  rw [divSum, finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [hpt, if_pos (Finset.mem_filter.mp hw).2]

/-! ### The argument principle on a rectangle -/

/-- **The argument principle on a rectangle.** For `f` meromorphic on the closed rectangle with no
zeros and no poles on its boundary, the boundary integral of the logarithmic derivative is `2πi`
times the divisor sum of `f` over the open rectangle. -/
theorem rectArgumentPrinciple {f : ℂ → ℂ}
    (hzx : z₁.re < z₂.re) (hzy : z₁.im < z₂.im)
    (hf : MeromorphicOn f (closedRect z₁ z₂))
    (hb : ∀ p ∈ rectBoundary z₁ z₂, meromorphicOrderAt f p = 0) :
    bdry (logDeriv f) z₁ z₂
      = 2 * (Real.pi : ℂ) * I * (divSum f (openRect z₁ z₂) : ℂ) := by
  classical
  set U : Set ℂ := closedRect z₁ z₂ with hU
  have hfU : MeromorphicOn f U := by rw [hU]; exact hf
  have hsub : openRect z₁ z₂ ⊆ U := by rw [hU]; exact openRect_subset_closedRect z₁ z₂
  have hbU : rectBoundary z₁ z₂ ⊆ U := fun p hp => by rw [hU]; exact hp.1
  have hprep : Preperfect U := by rw [hU]; exact preperfect_closedRect hzx hzy
  by_cases hcase : ∃ x ∈ U, meromorphicOrderAt f x ≠ ⊤
  · obtain ⟨x₀, hx₀U, hx₀⟩ := hcase
    have hnt : ∀ x ∈ U, meromorphicOrderAt f x ≠ ⊤ := fun x hx =>
      MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected hfU (by rw [hU]; exact isPreconnected_closedRect)
        hx₀U hx hx₀
    have hDfin : (MeromorphicOn.divisor f U).support.Finite := by
      rw [hU]; exact divisor_support_finite_closedRect hf
    obtain ⟨g, hgan, hgne, hfeq⟩ :=
      MeromorphicOn.extract_zeros_poles hfU (fun u => hnt u.1 u.2) hDfin
    set S : Finset ℂ := hDfin.toFinset with hS
    set P : ℂ → ℂ := fun z => ∏ w ∈ S, (z - w) ^ MeromorphicOn.divisor f U w with hP
    -- the finprod is the finset product
    have hP_eq : (∏ᶠ u, (fun z : ℂ => z - u) ^ MeromorphicOn.divisor f U u) = P := by
      rw [hP, finprod_eq_prod_of_mulSupport_subset
        (f := fun u : ℂ => (fun z : ℂ => z - u) ^ MeromorphicOn.divisor f U u) (s := S) ?_]
      · funext z; simp [Finset.prod_apply]
      · intro u hu
        rw [Function.mem_mulSupport] at hu
        have hdu : MeromorphicOn.divisor f U u ≠ 0 := by
          intro h
          apply hu
          funext z
          simp [h]
        exact (Set.Finite.mem_toFinset hDfin).mpr (by simpa [Function.mem_support] using hdu)
    have hfeq' : f =ᶠ[Filter.codiscreteWithin U] fun z => P z * g z := by
      filter_upwards [hfeq] with z hz
      rw [hz, hP_eq]
      simp [smul_eq_mul]
    have hPmero : MeromorphicOn P U := by
      rw [← hP_eq]
      exact (Function.FactorizedRational.meromorphicNFOn (MeromorphicOn.divisor f U) U).meromorphicOn
    -- the divisor at a boundary point is zero
    have hDboundary : ∀ p ∈ rectBoundary z₁ z₂, MeromorphicOn.divisor f U p = 0 := by
      intro p hp
      rw [MeromorphicOn.divisor_apply hfU (hbU hp), hb p hp]
      simp
    -- pointwise equality of logarithmic derivatives on the boundary
    have hlogeq : logDeriv f =ᶠ[Filter.codiscreteWithin U] logDeriv (fun z => P z * g z) := by
      refine mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun p hp => ?_
      have hpt : f =ᶠ[𝓝[≠] p] fun z => P z * g z :=
        MeromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
          (hfU p hp) ((hPmero p hp).mul (hgan p hp).meromorphicAt) hp hprep hfeq'
      exact Filter.mem_of_superset (logDeriv_congr_nhdsNE hpt) Set.subset_union_left
    -- the product rule on the boundary
    have hprod : ∀ p ∈ rectBoundary z₁ z₂,
        logDeriv (fun z => P z * g z) p
          = (∑ w ∈ S, (MeromorphicOn.divisor f U w : ℂ) / (p - w)) + logDeriv g p := by
      intro p hp
      have hpU : p ∈ U := hbU hp
      have hDp : MeromorphicOn.divisor f U p = 0 := hDboundary p hp
      have hpS : p ∉ S := by
        intro h
        have hsupp : p ∈ (MeromorphicOn.divisor f U).support :=
          (Set.Finite.mem_toFinset hDfin).mp h
        rw [Function.mem_support] at hsupp
        exact hsupp hDp
      have hpw : ∀ w ∈ S, p ≠ w := by
        intro w hw h
        exact hpS (h ▸ hw)
      have hPp : P p ≠ 0 := by
        rw [hP]
        refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
        exact zpow_ne_zero _ (sub_ne_zero.mpr (hpw w hw))
      have hPdiff : DifferentiableAt ℂ P p := by
        rw [hP]
        exact DifferentiableAt.fun_finsetProd fun w hw =>
          (differentiableAt_id.sub_const w).zpow (Or.inl (sub_ne_zero.mpr (hpw w hw)))
      rw [logDeriv_mul p hPp (hgne ⟨p, hpU⟩) hPdiff (hgan p hpU).differentiableAt,
        logDeriv_prod_sub_zpow S (MeromorphicOn.divisor f U) hpw]
    -- the boundary points of `S` avoid the boundary
    have hSsplit : ∀ w ∈ S, w ∈ openRect z₁ z₂ ∨ w ∉ closedRect z₁ z₂ := by
      intro w hw
      by_cases hwc : w ∈ closedRect z₁ z₂
      · left
        by_contra hwo
        have hwb : w ∈ rectBoundary z₁ z₂ := ⟨hwc, hwo⟩
        have hsupp : w ∈ (MeromorphicOn.divisor f U).support :=
          (Set.Finite.mem_toFinset hDfin).mp hw
        rw [Function.mem_support] at hsupp
        exact hsupp (hDboundary w hwb)
      · exact Or.inr hwc
    -- assembly
    have h1 : bdry (logDeriv f) z₁ z₂ = bdry (logDeriv (fun z => P z * g z)) z₁ z₂ :=
      bdry_congr_of_codiscreteWithin hlogeq
    have h2 : bdry (logDeriv (fun z => P z * g z)) z₁ z₂
        = bdry (fun z => (∑ w ∈ S, (MeromorphicOn.divisor f U w : ℂ) / (z - w))
            + logDeriv g z) z₁ z₂ :=
      bdry_congr_of_boundary fun z hz hzo => hprod z ⟨hz, hzo⟩
    have hcontQ : ContinuousOnBdry (fun z => ∑ w ∈ S, (MeromorphicOn.divisor f U w : ℂ) / (z - w))
        z₁ z₂ := ContinuousOnBdry.finset_sum_div S _ hSsplit
    have hmemU : ∀ z ∈ closedRect z₁ z₂, z ∈ U := fun z hz => by rw [hU]; exact hz
    have hgne' : ∀ z ∈ closedRect z₁ z₂, g z ≠ 0 := fun z hz => hgne ⟨z, hmemU z hz⟩
    have hcontg : ContinuousOnBdry (logDeriv g) z₁ z₂ :=
      ContinuousOnBdry.logDeriv_of_analytic (hU ▸ hgan) hgne'
    have h3 : bdry (fun z => (∑ w ∈ S, (MeromorphicOn.divisor f U w : ℂ) / (z - w))
          + logDeriv g z) z₁ z₂
        = bdry (fun z => ∑ w ∈ S, (MeromorphicOn.divisor f U w : ℂ) / (z - w)) z₁ z₂
          + bdry (logDeriv g) z₁ z₂ :=
      bdry_add hcontQ hcontg
    have h4 : bdry (fun z => ∑ w ∈ S, (MeromorphicOn.divisor f U w : ℂ) / (z - w)) z₁ z₂
        = ∑ w ∈ S.filter (fun w => w ∈ openRect z₁ z₂),
            (MeromorphicOn.divisor f U w : ℂ) * (2 * (Real.pi : ℂ) * I) :=
      bdry_finset_sum_div S (fun w => (MeromorphicOn.divisor f U w : ℂ)) hSsplit
    have h5 : bdry (logDeriv g) z₁ z₂ = 0 :=
      bdry_logDeriv_eq_zero_of_analyticOn_ne_zero (hU ▸ hgan) hgne'
    have h6 := divSum_openRect_eq_sum (z₁ := z₁) (z₂ := z₂) hf (by rw [← hU]; exact hDfin)
    rw [h1, h2, h3, h4, h5, add_zero, h6, ← Finset.sum_mul]
    push_cast
    ring
  · -- degenerate case: `f` has infinite order everywhere, hence vanishes identically
    push Not at hcase
    have hlogzero : logDeriv f =ᶠ[Filter.codiscreteWithin U] (0 : ℂ → ℂ) := by
      refine mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun p hp => ?_
      have h0 : f =ᶠ[𝓝[≠] p] (0 : ℂ → ℂ) := meromorphicOrderAt_eq_top_iff.mp (hcase p hp)
      filter_upwards [logDeriv_congr_nhdsNE h0] with w hw
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      left
      rw [hw]
      simp [logDeriv]
    have hbdry0 : bdry (logDeriv f) z₁ z₂ = 0 := by
      rw [show bdry (logDeriv f) z₁ z₂ = bdry (0 : ℂ → ℂ) z₁ z₂ from
        bdry_congr_of_codiscreteWithin hlogzero, bdry_zero]
    have hds : divSum f (openRect z₁ z₂) = 0 := by
      have hfo : MeromorphicOn f (openRect z₁ z₂) := hfU.mono_set hsub
      have hz0 : ∀ z, MeromorphicOn.divisor f (openRect z₁ z₂) z = 0 := by
        intro z
        by_cases hz : z ∈ openRect z₁ z₂
        · rw [MeromorphicOn.divisor_apply hfo hz, hcase z (hsub hz)]
          simp
        · rw [MeromorphicOn.divisor_def]; simp [hz]
      rw [divSum]
      simp [hz0]
    rw [hbdry0, hds]
    simp


-- APPEND HERE

end

end RectWinding

/-! ## Axiom audit -/

#print axioms RectWinding.rectArgumentPrinciple
#print axioms RectWinding.bdry_congr_of_codiscreteWithin
#print axioms RectWinding.intervalIntegral_congr_of_finite
#print axioms RectWinding.divSum_openRect_eq_sum
#print axioms RectWinding.preperfect_closedRect
#print axioms RectWinding.isCompact_closedRect

open Complex
open scoped Classical

namespace HurwitzRouche

open Set

/-! ## 1. The concrete function and the concrete counting function -/

/-- The Hurwitz zeta function as a function of `s`, for parameter `a : ℝ`. -/
noncomputable def ZetaA (a : ℝ) : ℂ → ℂ := fun s => HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s

/-- The window `W = [-25/2, 5/2] × [-79/2, 79/2]` (copied verbatim from
`results/hurwitz_zeros_stability.lean`, line 1342). -/
def W : Set ℂ := {s | s.re ∈ Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Icc (-79 / 2 : ℝ) (79 / 2)}

/-- The zero count of `ZetaA a` in the window `W`, with multiplicity. -/
noncomputable def Z (a : ℝ) : ℕ := ∑ᶠ z, (MeromorphicOn.divisor (ZetaA a) W z).toNat

/-- One Rouché cell (copied verbatim from `results/hurwitz_zeros_stability.lean`, line 1383). -/
def RouchePreserves (Z : ℝ → ℕ) (u v : ℝ) : Prop := ∀ x ∈ Icc u v, Z x = Z u

/-! ## 2. Meromorphy of the Hurwitz zeta function -/

lemma differentiableAt_one_div_sub_one_div_Gammaℝ {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun s : ℂ => 1 / (s - 1) / Complex.Gammaℝ s) s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (s - 1)⁻¹) s :=
    (differentiableAt_id.sub_const 1).inv (by simpa using sub_ne_zero.2 hs)
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) s :=
    differentiable_Gammaℝ_inv s
  have hprod := h1.mul h2
  have hEq : ((fun s : ℂ => (s - 1)⁻¹) * (fun s : ℂ => (Complex.Gammaℝ s)⁻¹))
      = (fun s : ℂ => 1 / (s - 1) / Complex.Gammaℝ s) := by
    funext x
    simp [one_div, div_eq_mul_inv]
  rw [hEq] at hprod
  exact hprod

lemma analyticAt_one_div_sub_one_div_Gammaℝ {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (fun s : ℂ => 1 / (s - 1) / Complex.Gammaℝ s) s := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  have hopen : ({1} : Set ℂ)ᶜ ∈ 𝓝 s :=
    (isOpen_compl_iff.2 isClosed_singleton).mem_nhds (by simpa using hs)
  filter_upwards [hopen] with t ht
  exact differentiableAt_one_div_sub_one_div_Gammaℝ (by simpa using ht)

lemma differentiable_hurwitzZeta_sub_singular (a : UnitAddCircle) :
    Differentiable ℂ (fun s : ℂ => HurwitzZeta.hurwitzZeta a s - 1 / (s - 1) / Complex.Gammaℝ s) := by
  intro s
  by_cases hs : s = 1
  · subst hs
    exact HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div a
  · exact (HurwitzZeta.differentiableAt_hurwitzZeta a hs).sub
      (differentiableAt_one_div_sub_one_div_Gammaℝ hs)

lemma meromorphicAt_singular_part :
    MeromorphicAt (fun s : ℂ => 1 / (s - 1) / Complex.Gammaℝ s) 1 := by
  have hid : MeromorphicAt (fun s : ℂ => s - 1) 1 :=
    (MeromorphicAt.id (1 : ℂ)).sub (MeromorphicAt.const 1 1)
  have hinv : MeromorphicAt (fun s : ℂ => (s - 1)⁻¹) 1 := hid.inv
  have hG : AnalyticAt ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) 1 :=
    Complex.analyticAt_iff_eventually_differentiableAt.2
      (Filter.Eventually.of_forall differentiable_Gammaℝ_inv)
  have hprod : MeromorphicAt (fun s : ℂ => (s - 1)⁻¹ * (Complex.Gammaℝ s)⁻¹) 1 :=
    hinv.mul hG.meromorphicAt
  refine hprod.congr ?_
  filter_upwards with s
  rw [one_div, div_eq_mul_inv]

/-- **The Hurwitz zeta function is meromorphic everywhere.** -/
theorem meromorphic_hurwitzZeta (a : UnitAddCircle) : Meromorphic (HurwitzZeta.hurwitzZeta a) := by
  intro s
  by_cases hs : s = 1
  · subst hs
    have hBan : AnalyticAt ℂ
        (fun s : ℂ => HurwitzZeta.hurwitzZeta a s - 1 / (s - 1) / Complex.Gammaℝ s) 1 :=
      Complex.analyticAt_iff_eventually_differentiableAt.2
        (Filter.Eventually.of_forall (differentiable_hurwitzZeta_sub_singular a))
    have hsum := hBan.meromorphicAt.add meromorphicAt_singular_part
    refine hsum.congr ?_
    filter_upwards with t
    simp
  · have hB : AnalyticAt ℂ
        (fun s : ℂ => HurwitzZeta.hurwitzZeta a s - 1 / (s - 1) / Complex.Gammaℝ s) s :=
      Complex.analyticAt_iff_eventually_differentiableAt.2
        (Filter.Eventually.of_forall (differentiable_hurwitzZeta_sub_singular a))
    have hsum := hB.meromorphicAt.add (analyticAt_one_div_sub_one_div_Gammaℝ hs).meromorphicAt
    refine hsum.congr ?_
    filter_upwards with t
    simp

theorem meromorphicOn_ZetaA (a : ℝ) (U : Set ℂ) : MeromorphicOn (ZetaA a) U :=
  fun _ _ => meromorphic_hurwitzZeta _ _

/-! ## 3. The window is compact, so the divisor has finite support -/

theorem isClosed_W : IsClosed W :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

theorem isBounded_W : Bornology.IsBounded W := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 52)).subset ?_
  intro s hs
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im s
  simp only [W, mem_setOf_eq, mem_Icc] at hs
  have h1 : |s.re| ≤ 25 / 2 := abs_le.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  have h2 : |s.im| ≤ 79 / 2 := abs_le.mpr ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  linarith

theorem isCompact_W : IsCompact W :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_W, isBounded_W⟩

theorem finite_support_divisor_ZetaA (a : ℝ) :
    (MeromorphicOn.divisor (ZetaA a) W).support.Finite :=
  (MeromorphicOn.divisor (ZetaA a) W).finiteSupport isCompact_W

/-- `Z a` is the finite sum of the orders of the zeros of `ZetaA a` in the window. -/
theorem Z_eq_sum (a : ℝ) :
    Z a = ∑ z ∈ (finite_support_divisor_ZetaA a).toFinset,
      (MeromorphicOn.divisor (ZetaA a) W z).toNat := by
  refine finsum_eq_sum_of_support_subset_of_finite _ ?_ (finite_support_divisor_ZetaA a)
  intro z hz
  simp only [Function.mem_support, ne_eq] at hz ⊢
  exact fun h => hz (by simp [h])

/-! ## 4. `Z` versus `divSum`: poles contribute `0` -/

lemma toNat_eq_self_add_neg_toNat (k : ℤ) : (k.toNat : ℤ) = k + ((-k).toNat : ℤ) := by
  rcases le_total 0 k with h | h
  · rw [Int.toNat_of_nonneg h, Int.toNat_of_nonpos (by omega : -k ≤ 0)]
    ring
  · rw [Int.toNat_of_nonpos h, Int.toNat_of_nonneg (by omega : 0 ≤ -k)]
    ring

/-- **The bridge between `Z` and the divisor sum.**  The `Int.toNat` sum counts zeros with
multiplicity and gives `0` to a pole (negative order); hence it equals the divisor sum (zeros minus
poles) plus the total multiplicity of the poles. -/
theorem finsum_toNat_eq_finsum_add (d : ℂ → ℤ) {s : Set ℂ} (hfin : s.Finite)
    (h : Function.support d ⊆ s) :
    ((∑ᶠ z, (d z).toNat : ℕ) : ℤ) = (∑ᶠ z, d z) + ((∑ᶠ z, (-(d z)).toNat : ℕ) : ℤ) := by
  have h2 : Function.support (fun z => (d z).toNat) ⊆ s := fun z hz => h (by
    simp only [Function.mem_support, ne_eq] at hz ⊢
    exact fun hd => hz (by simp [hd]))
  have h3 : Function.support (fun z => (-(d z)).toNat) ⊆ s := fun z hz => h (by
    simp only [Function.mem_support, ne_eq] at hz ⊢
    exact fun hd => hz (by simp [hd]))
  rw [finsum_eq_sum_of_support_subset_of_finite (fun z => (d z).toNat) h2 hfin,
    finsum_eq_sum_of_support_subset_of_finite d h hfin,
    finsum_eq_sum_of_support_subset_of_finite (fun z => (-(d z)).toNat) h3 hfin]
  simp only [Nat.cast_sum]
  rw [Finset.sum_congr rfl fun z _ => toNat_eq_self_add_neg_toNat (d z), Finset.sum_add_distrib]

/-- **`Z` versus the divisor sum on the window itself.**  `Z a` is the sum of the *positive* orders
(zeros, with multiplicity) while `divSum` is the sum of all orders (zeros minus poles).  The
difference is exactly the total pole multiplicity, which is positive because `s = 1 ∈ W` is a pole.
This is the precise sense in which `Z a ≠ divSum (ZetaA a) W`. -/
theorem Z_eq_divSum_add_poles (a : ℝ) :
    (Z a : ℤ) = RectWinding.divSum (ZetaA a) W
      + ((∑ᶠ z, (-(MeromorphicOn.divisor (ZetaA a) W z)).toNat : ℕ) : ℤ) :=
  finsum_toNat_eq_finsum_add _ (finite_support_divisor_ZetaA a) subset_rfl

/-! ## 5. The Rouché bridge -/

/-- **Boundary orders are zero.**  A meromorphic function which is continuous and nonvanishing at
`p` has order `0` at `p`. -/
theorem meromorphicOrderAt_eq_zero_of_continuousAt {f : ℂ → ℂ} {p : ℂ}
    (hmero : MeromorphicAt f p) (hcont : ContinuousAt f p) (hne : f p ≠ 0) :
    meromorphicOrderAt f p = 0 := by
  refine (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hmero).1 ⟨f p, hne, ?_⟩
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Boundary orders are zero** for a family satisfying the sup-norm inequality against the base
member. -/
theorem order_zero_on_boundary {F : ℝ → ℂ → ℂ} {z₁ z₂ : ℂ} {u v : ℝ}
    (hmero : ∀ a ∈ Icc u v, ∀ p ∈ RectWinding.rectBoundary z₁ z₂, MeromorphicAt (F a) p)
    (hcont : ∀ a ∈ Icc u v, ∀ p ∈ RectWinding.rectBoundary z₁ z₂, ContinuousAt (F a) p)
    (hineq : ∀ a ∈ Icc u v, ∀ p ∈ RectWinding.rectBoundary z₁ z₂, ‖F a p - F u p‖ < ‖F u p‖) :
    ∀ a ∈ Icc u v, ∀ p ∈ RectWinding.rectBoundary z₁ z₂, meromorphicOrderAt (F a) p = 0 := by
  intro a ha p hp
  apply meromorphicOrderAt_eq_zero_of_continuousAt (hmero a ha p hp) (hcont a ha p hp)
  intro h0
  have h := hineq a ha p hp
  rw [h0, zero_sub, norm_neg] at h
  exact lt_irrefl _ h

/-- **One Rouché cell from a boundary sup-norm inequality.**  For a count `Z` which agrees with the
divisor sum of `F a` on the open rectangle up to a constant `c` (the pole correction), the boundary
inequality and the continuity of the boundary integral in the parameter force `Z` to be constant on
`[u,v]`. -/
theorem rouchePreserves_of_bound {F : ℝ → ℂ → ℂ} {Z : ℝ → ℕ} {z₁ z₂ : ℂ} {u v : ℝ} {c : ℤ}
    (huv : u ≤ v) (hzx : z₁.re < z₂.re) (hzy : z₁.im < z₂.im)
    (hmero : ∀ a ∈ Icc u v, MeromorphicOn (F a) (RectWinding.closedRect z₁ z₂))
    (hcontp : ∀ a ∈ Icc u v, ∀ p ∈ RectWinding.rectBoundary z₁ z₂, ContinuousAt (F a) p)
    (hcont : ContinuousOn (fun a => RectWinding.bdry (logDeriv (F a)) z₁ z₂) (Icc u v))
    (hineq : ∀ a ∈ Icc u v, ∀ p ∈ RectWinding.rectBoundary z₁ z₂, ‖F a p - F u p‖ < ‖F u p‖)
    (hZ : ∀ a ∈ Icc u v, (Z a : ℤ) = RectWinding.divSum (F a) (RectWinding.openRect z₁ z₂) + c) :
    ∀ x ∈ Icc u v, Z x = Z u := by
  have hbnd : ∀ a ∈ Icc u v, ∀ p ∈ RectWinding.rectBoundary z₁ z₂,
      meromorphicOrderAt (F a) p = 0 :=
    order_zero_on_boundary (fun a ha p hp => hmero a ha p hp.1) hcontp hineq
  have hAP : ∀ a ∈ Icc u v, RectWinding.RectAP (F a) z₁ z₂ := fun a ha =>
    RectWinding.rectArgumentPrinciple hzx hzy (hmero a ha) (hbnd a ha)
  intro x hx
  have h1 : RectWinding.divSum (F x) (RectWinding.openRect z₁ z₂)
      = RectWinding.divSum (F u) (RectWinding.openRect z₁ z₂) :=
    RectWinding.divSum_eq_on_Icc_of_rectAP huv hAP hcont x hx
  have h2 : (Z x : ℤ) = (Z u : ℤ) := by
    rw [hZ x hx, hZ u ⟨le_rfl, huv⟩, h1]
  exact_mod_cast h2

/-! ## 6. The concrete corner points of the window -/

/-- South-west corner of the window. -/
noncomputable def zSW : ℂ := ⟨-25 / 2, -79 / 2⟩

/-- North-east corner of the window. -/
noncomputable def zNE : ℂ := ⟨5 / 2, 79 / 2⟩

theorem zSW_re_lt_zNE_re : zSW.re < zNE.re := by norm_num [zSW, zNE]

theorem zSW_im_lt_zNE_im : zSW.im < zNE.im := by norm_num [zSW, zNE]

/-- The window is the closed rectangle with corners `zSW`, `zNE`. -/
theorem W_eq_closedRect : W = RectWinding.closedRect zSW zNE := by
  ext s
  simp only [W, RectWinding.closedRect, Complex.mem_reProdIm, mem_setOf_eq, mem_Icc, zSW, zNE,
    uIcc_of_le (by norm_num : (-25 / 2 : ℝ) ≤ 5 / 2),
    uIcc_of_le (by norm_num : (-79 / 2 : ℝ) ≤ 79 / 2)]

/-- `s = 1` lies in the interior of the window (so it is not on the Rouché boundary). -/
theorem one_mem_openRect : (1 : ℂ) ∈ RectWinding.openRect zSW zNE := by
  simp only [RectWinding.openRect, Complex.mem_reProdIm, zSW, zNE, Complex.one_re, Complex.one_im]
  constructor <;> norm_num

theorem one_notMem_rectBoundary : (1 : ℂ) ∉ RectWinding.rectBoundary zSW zNE :=
  fun h => h.2 one_mem_openRect

/-- Every boundary point of the window is a point of differentiability of every `ZetaA a`. -/
theorem differentiableAt_ZetaA_of_mem_rectBoundary {a : ℝ} {p : ℂ}
    (hp : p ∈ RectWinding.rectBoundary zSW zNE) : DifferentiableAt ℂ (ZetaA a) p := by
  have hp1 : p ≠ 1 := fun h => one_notMem_rectBoundary (h ▸ hp)
  exact HurwitzZeta.differentiableAt_hurwitzZeta _ (by simpa using hp1)

/-! ## 7. The Rouché cell for the concrete count -/

/-- **The concrete Rouché cell.**  If the sup-norm inequality `‖ζ(s,a) - ζ(s,u)‖ < ‖ζ(s,u)‖` holds
on the boundary of the window for all `a ∈ [u,v]`, the boundary integral of the logarithmic
derivative is continuous in `a`, and the count `Z` is the divisor sum up to the (constant) pole
correction `c`, then `Z` is constant on `[u,v]`. -/
theorem zetaA_rouchePreserves {u v : ℝ} (huv : u ≤ v) {c : ℤ}
    (hcont : ContinuousOn
      (fun a => RectWinding.bdry (logDeriv (ZetaA a)) zSW zNE) (Icc u v))
    (hineq : ∀ a ∈ Icc u v, ∀ p ∈ RectWinding.rectBoundary zSW zNE,
      ‖ZetaA a p - ZetaA u p‖ < ‖ZetaA u p‖)
    (hZ : ∀ a ∈ Icc u v,
      (Z a : ℤ) = RectWinding.divSum (ZetaA a) (RectWinding.openRect zSW zNE) + c) :
    RouchePreserves Z u v :=
  rouchePreserves_of_bound huv zSW_re_lt_zNE_re zSW_im_lt_zNE_im
    (fun _ _ => meromorphicOn_ZetaA _ _)
    (fun _ _ p hp => (differentiableAt_ZetaA_of_mem_rectBoundary hp).continuousAt)
    hcont hineq hZ

/-! ## 8. The ladder of the certificate -/

/-- `1/2 → 0.51 → 0.5175 → 0.52875 → 0.5371875 → 0.54984375 → 0.554589844 → 0.55503479`
(copied verbatim from `results/hurwitz_zeros_stability.lean`, line 1363). -/
noncomputable def up : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 51 / 100
  | 2 => 5175 / 10000
  | 3 => 52875 / 100000
  | 4 => 5371875 / 10000000
  | 5 => 54984375 / 100000000
  | 6 => 554589844 / 1000000000
  | _ => 55503479 / 100000000

/-- `1 → 0.98 → 0.96 → 0.94 → 0.93 → 0.9290625`
(copied verbatim from `results/hurwitz_zeros_stability.lean`, line 1374). -/
noncomputable def down : ℕ → ℝ
  | 0 => 1
  | 1 => 98 / 100
  | 2 => 96 / 100
  | 3 => 94 / 100
  | 4 => 93 / 100
  | _ => 2973 / 3200

theorem up_mono_fin : ∀ j : Fin 7, up j ≤ up (j + 1) := by
  intro j
  fin_cases j <;> norm_num [up]

/-- **The seven upward cells of the certificate follow from the boundary inequalities.** -/
theorem zetaA_cells_up {c : ℤ}
    (hcont : ∀ j : Fin 7, ContinuousOn
      (fun a => RectWinding.bdry (logDeriv (ZetaA a)) zSW zNE) (Icc (up j) (up (j + 1))))
    (hineq : ∀ j : Fin 7, ∀ a ∈ Icc (up j) (up (j + 1)),
      ∀ p ∈ RectWinding.rectBoundary zSW zNE,
      ‖ZetaA a p - ZetaA (up j) p‖ < ‖ZetaA (up j) p‖)
    (hZ : ∀ j : Fin 7, ∀ a ∈ Icc (up j) (up (j + 1)),
      (Z a : ℤ) = RectWinding.divSum (ZetaA a) (RectWinding.openRect zSW zNE) + c) :
    ∀ j : Fin 7, RouchePreserves Z (up j) (up (j + 1)) :=
  fun j => zetaA_rouchePreserves (up_mono_fin j) (hcont j) (hineq j) (hZ j)


/-- **The pole at `s = 1` is simple.**  Every `hurwitzZeta a` has order exactly `-1` at `s = 1`. -/
theorem meromorphicOrderAt_hurwitzZeta_one (a : UnitAddCircle) :
    meromorphicOrderAt (HurwitzZeta.hurwitzZeta a) 1 = -1 := by
  have hmero : MeromorphicAt (HurwitzZeta.hurwitzZeta a) 1 := meromorphic_hurwitzZeta a 1
  have hAan : AnalyticAt ℂ
      (fun s : ℂ => HurwitzZeta.hurwitzZeta a s - 1 / (s - 1) / Complex.Gammaℝ s) 1 :=
    Complex.analyticAt_iff_eventually_differentiableAt.2
      (Filter.Eventually.of_forall (differentiable_hurwitzZeta_sub_singular a))
  have hGan : AnalyticAt ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹
      + (s - 1) * (HurwitzZeta.hurwitzZeta a s - 1 / (s - 1) / Complex.Gammaℝ s)) 1 := by
    have h1 : AnalyticAt ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) 1 :=
      Complex.analyticAt_iff_eventually_differentiableAt.2
        (Filter.Eventually.of_forall differentiable_Gammaℝ_inv)
    exact h1.add (((analyticAt_id (z := (1 : ℂ))).sub analyticAt_const).mul hAan)
  have hGne : (fun s : ℂ => (Complex.Gammaℝ s)⁻¹
      + (s - 1) * (HurwitzZeta.hurwitzZeta a s - 1 / (s - 1) / Complex.Gammaℝ s)) 1 ≠ 0 := by
    simp
  refine (meromorphicOrderAt_eq_int_iff hmero).2 ⟨_, hGan, hGne, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [zpow_neg_one, smul_eq_mul]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  field_simp
  ring



/-- `s = 1` lies in the window. -/
theorem one_mem_W : (1 : ℂ) ∈ W := by
  rw [W_eq_closedRect]
  exact RectWinding.openRect_subset_closedRect zSW zNE one_mem_openRect

/-- The divisor of `ZetaA a` at `s = 1`, where the order is `-1`: the simple pole. -/
theorem divisor_ZetaA_one (a : ℝ) : MeromorphicOn.divisor (ZetaA a) W 1 = -1 := by
  rw [MeromorphicOn.divisor_apply (meromorphicOn_ZetaA a W) one_mem_W]
  have hord : meromorphicOrderAt (ZetaA a) 1 = ((-1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_hurwitzZeta_one (a : UnitAddCircle)
  rw [hord]
  rfl

/-- **`Z` is the divisor sum plus exactly `1`.**  If `s = 1` is the only point of the window at
which `ZetaA a` has nonzero order (so that the simple pole there is the only pole in `W`), then the
`Int.toNat` count exceeds the divisor sum by exactly the multiplicity `1` of that pole.  This is the
rigorous form of "do not just add 1": the `1` is computed from `meromorphicOrderAt _ 1 = -1`. -/
theorem Z_eq_divSum_add_one {a : ℝ}
    (honly : ∀ z ∈ W, MeromorphicOn.divisor (ZetaA a) W z ≠ 0 → z = 1) :
    (Z a : ℤ) = RectWinding.divSum (ZetaA a) W + 1 := by
  rw [Z_eq_divSum_add_poles]
  congr 1
  rw [finsum_eq_single _ (1 : ℂ)]
  · rw [divisor_ZetaA_one a]
    norm_num
  · intro z hz
    have hdz : MeromorphicOn.divisor (ZetaA a) W z = 0 := by
      by_cases hzW : z ∈ W
      · by_cases hd : MeromorphicOn.divisor (ZetaA a) W z = 0
        · exact hd
        · exact absurd (honly z hzW hd) hz
      · simp [hzW]
    simp [hdz]


end HurwitzRouche

#print axioms HurwitzRouche.isCompact_W
#print axioms HurwitzRouche.W_eq_closedRect
#print axioms HurwitzRouche.Z_eq_sum
#print axioms HurwitzRouche.Z_eq_divSum_add_poles
#print axioms HurwitzRouche.meromorphic_hurwitzZeta
#print axioms HurwitzRouche.finsum_toNat_eq_finsum_add
#print axioms HurwitzRouche.order_zero_on_boundary
#print axioms HurwitzRouche.rouchePreserves_of_bound
#print axioms HurwitzRouche.zetaA_rouchePreserves
#print axioms HurwitzRouche.meromorphicOrderAt_hurwitzZeta_one
#print axioms HurwitzRouche.one_mem_W
#print axioms HurwitzRouche.divisor_ZetaA_one
#print axioms HurwitzRouche.Z_eq_divSum_add_one
#print axioms HurwitzRouche.zetaA_cells_up
