/-
  The argument principle on a circle, machine-checked end to end.

  Main theorem (`circleArgumentPrinciple`): for `f` meromorphic on `ball c (R + ε)` with `ε > 0`,
  finite orders there, and no zeros or poles on the sphere `|z - c| = R` (stated as
  `meromorphicOrderAt f z = 0` on the sphere),

      ∮_{|z-c|=R} logDeriv f = 2πi · divSum f (ball c R),

  which is exactly the hypothesis `RoucheScope.CircleArgumentPrinciple` consumed by m5's
  `divSum_eq_of_circleArgumentPrinciple` (swarm `smxi7e2v7`), hence the circle case of Rouché.

  STRUCTURE. Nothing here re-proves Mathlib. The chain is:
  * MeromorphicOn.extract_zeros_poles (Mathlib, Analysis/Meromorphic/FactorizedRational.lean l. 296)
    factors f =ᶠ[codiscreteWithin U] (∏ᶠ u, (·-u)^divisor f U u) • g with g analytic and nonzero;
  * the finprod becomes a Finset product over the finite divisor support
    (`finprod_eq_prod_of_mulSupport_subset`);
  * the codiscrete equality is carried to the sphere
    (`Filter.codiscreteWithin_mono` + `logDeriv_congr_codiscreteWithin` +
    `circleIntegral.circleIntegral_congr_codiscreteWithin`);
  * the circle integral of the product is computed termwise: a factor inside the disc contributes
    2πi·m (`circleIntegral_logDeriv_sub_zpow`, from the Cauchy formula), one outside the closed disc
    contributes 0 (`circleIntegral_div_sub_of_notMem_closedBall`), and the analytic zero-free factor
    contributes 0 (`circleIntegral_logDeriv_eq_zero`, Cauchy applied to `g'/g`);
  * the resulting Finset sum over the divisor support cut down to the ball is identified with
    `divSum f (ball c R)` (`divSum_ball_eq_sum_divisor`).

  PROVENANCE. The product-form half, the inside/outside split and the finset assembly, together with
  the file's `HurwitzArgPrinciple` namespace, are from member m6 of the Ultramath swarm `smxi873ch`
  (`.ultramath/smxi873ch/m6/ArgPrinciple2.lean`), which built on this project's scaffold; the
  `divSum` reconciliation (step 4 in m6's report) and the final composition `circleArgumentPrinciple`
  were added here. I compiled and audited m6's file before extending it.

  `lean results/hurwitz_zeros_argp.lean` -- no `sorry`, no `admit`, no `axiom`;
  `#print axioms` on every theorem is [propext, Classical.choice, Quot.sound].
-/
import Mathlib

open Complex Metric Set Filter
open scoped Classical Topology

namespace HurwitzArgPrinciple

noncomputable section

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

lemma logDeriv_prod_sub_zpow (s : Finset ℂ) (m : ℂ → ℤ) {z : ℂ} (hz : ∀ w ∈ s, z ≠ w) :
    logDeriv (fun y : ℂ => ∏ w ∈ s, (y - w) ^ m w) z = ∑ w ∈ s, (m w : ℂ) / (z - w) := by
  rw [logDeriv_prod (f := fun w y => (y - w) ^ m w) ?_ ?_]
  · exact Finset.sum_congr rfl fun w hw => logDeriv_sub_zpow w (m w) (hz w hw)
  · intro w hw
    exact zpow_ne_zero _ (sub_ne_zero.mpr (hz w hw))
  · intro w hw
    exact (differentiableAt_id.sub_const w).zpow (Or.inl (sub_ne_zero.mpr (hz w hw)))

theorem circleIntegral_logDeriv_sub_zpow (c w : ℂ) (n : ℤ) {R : ℝ} (hw : w ∈ ball c R) :
    circleIntegral (logDeriv fun z => (z - w) ^ n) c R = (n : ℂ) * (2 * (Real.pi : ℂ) * I) := by
  have hz : ‖w - c‖ < R := by rwa [mem_ball, dist_eq_norm] at hw
  have hmain : (2 * (Real.pi : ℂ) * I)⁻¹ * circleIntegral (logDeriv fun z => (z - w) ^ n) c R
      = (n : ℂ) := by
    have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hz
    have hEq : EqOn (logDeriv fun y => (y - w) ^ n)
        (fun y => (n : ℂ) * (y - w)⁻¹) (sphere c R) := by
      intro y hy
      have hy' : ‖y - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy
      have hyw : y ≠ w := by
        intro h
        rw [h] at hy'
        linarith [mem_ball.mp hw]
      rw [logDeriv_sub_zpow w n hyw, div_eq_mul_inv]
    have hC : ((2 * (Real.pi : ℂ) * I)⁻¹) * circleIntegral (fun y => (y - w)⁻¹) c R = 1 := by
      have hmain := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (E := ℂ) (R := R) (c := c) (w := w) (f := fun _ : ℂ => (1 : ℂ)) (s := ∅) (by simp)
        (by simpa [dist_eq_norm] using hz) continuousOn_const (by intro x hx; simp)
      have hcongr : circleIntegral (fun y => (y - w)⁻¹ • (1:ℂ)) c R
          = circleIntegral (fun y => (y - w)⁻¹) c R := by
        apply circleIntegral.integral_congr hR.le
        intro y _; simp
      rw [hcongr] at hmain
      exact hmain
    rw [circleIntegral.integral_congr hR.le hEq, circleIntegral.integral_const_mul]
    calc (2 * (Real.pi : ℂ) * I)⁻¹ * ((n : ℂ) * circleIntegral (fun y => (y - w)⁻¹) c R)
        = (n : ℂ) * ((2 * (Real.pi : ℂ) * I)⁻¹ * circleIntegral (fun y => (y - w)⁻¹) c R) := by ring
      _ = (n : ℂ) * 1 := by rw [hC]
      _ = (n : ℂ) := by ring
  have h2 : (2 * (Real.pi : ℂ) * I) * (2 * (Real.pi : ℂ) * I)⁻¹ = 1 := by field_simp
  calc circleIntegral (logDeriv fun z => (z - w) ^ n) c R
      = ((2 * (Real.pi : ℂ) * I) * (2 * (Real.pi : ℂ) * I)⁻¹)
          * circleIntegral (logDeriv fun z => (z - w) ^ n) c R := by rw [h2, one_mul]
    _ = (2 * (Real.pi : ℂ) * I) * ((2 * (Real.pi : ℂ) * I)⁻¹
          * circleIntegral (logDeriv fun z => (z - w) ^ n) c R) := by ring
    _ = (2 * (Real.pi : ℂ) * I) * (n : ℂ) := by rw [hmain]
    _ = (n : ℂ) * (2 * (Real.pi : ℂ) * I) := by ring

lemma circleIntegral_zero (c : ℂ) (R : ℝ) : circleIntegral (0 : ℂ → ℂ) c R = 0 := by
  have h : (0 : ℂ → ℂ) = fun z => (0 : ℂ) * (1 : ℂ) := by funext z; simp
  rw [h, circleIntegral.integral_const_mul, zero_mul]

/-- On the sphere, `logDeriv ((· - w)^1) = (· - w)⁻¹`. -/
lemma logDeriv_sub_one_eqOn {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    EqOn (logDeriv fun z => (z - w) ^ (1 : ℤ)) (fun z => (z - w)⁻¹) (sphere c R) := by
  intro z hz
  have hz' : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
  have hzw : z ≠ w := by
    intro h
    have h2 : ‖w - c‖ < R := by simpa [dist_eq_norm] using mem_ball.mp hw
    rw [h] at hz'
    linarith
  rw [logDeriv_sub_zpow w 1 hzw]
  norm_num

/-- For `w` inside the disc, `∮ dz/(z - w) = 2πi`. -/
theorem circleIntegral_sub_inv (c w : ℂ) {R : ℝ} (hw : w ∈ ball c R) :
    circleIntegral (fun z => (z - w)⁻¹) c R = 2 * (Real.pi : ℂ) * I := by
  have hR : 0 < R := by
    have h2 : ‖w - c‖ < R := by simpa [dist_eq_norm] using mem_ball.mp hw
    linarith [norm_nonneg (w - c)]
  calc circleIntegral (fun z => (z - w)⁻¹) c R
      = circleIntegral (logDeriv fun z => (z - w) ^ (1 : ℤ)) c R := by
        symm
        exact circleIntegral.integral_congr hR.le (logDeriv_sub_one_eqOn hw)
    _ = ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := circleIntegral_logDeriv_sub_zpow c w 1 hw
    _ = 2 * (Real.pi : ℂ) * I := by ring

/-- For `w` inside the disc, `∮ a/(z - w) = a·2πi`. -/
theorem circleIntegral_div_sub (c w : ℂ) {R : ℝ} (hw : w ∈ ball c R) (a : ℂ) :
    circleIntegral (fun z => a / (z - w)) c R = a * (2 * (Real.pi : ℂ) * I) := by
  have h : (fun z : ℂ => a / (z - w)) = fun z => a * (z - w)⁻¹ := by
    funext z; rw [div_eq_mul_inv]
  rw [h, circleIntegral.integral_const_mul, circleIntegral_sub_inv c w hw]

/-- `a/(· - w)` is continuous on the sphere when `w` is inside the disc. -/
lemma continuousOn_div_sub {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) (a : ℂ) :
    ContinuousOn (fun z : ℂ => a / (z - w)) (sphere c R) := by
  refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
  intro z hz h
  have h1 : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
  have h2 : ‖w - c‖ < R := by simpa [dist_eq_norm] using mem_ball.mp hw
  have hzw : z = w := sub_eq_zero.mp h
  rw [← hzw] at h2
  linarith

lemma continuousOn_finset_sum_div (s : Finset ℂ) (a : ℂ → ℂ) {c : ℂ} {R : ℝ}
    (hs : ∀ w ∈ s, w ∈ ball c R) :
    ContinuousOn (fun z : ℂ => ∑ w ∈ s, a w / (z - w)) (sphere c R) :=
  continuousOn_finsetSum _ fun w hw => continuousOn_div_sub (hs w hw) (a w)

lemma circleIntegrable_div_sub (c w : ℂ) {R : ℝ} (hw : w ∈ ball c R) (a : ℂ) :
    CircleIntegrable (fun z => a / (z - w)) c R := by
  have hR : 0 < R := by
    have h2 : ‖w - c‖ < R := by simpa [dist_eq_norm] using mem_ball.mp hw
    linarith [norm_nonneg (w - c)]
  exact ContinuousOn.circleIntegrable hR.le (continuousOn_div_sub hw a)

/-- The circle integral of a finite sum of simple poles inside the disc. -/
theorem circleIntegral_finset_sum_div (s : Finset ℂ) (a : ℂ → ℂ) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hs : ∀ w ∈ s, w ∈ ball c R) :
    circleIntegral (fun z => ∑ w ∈ s, a w / (z - w)) c R
      = ∑ w ∈ s, a w * (2 * (Real.pi : ℂ) * I) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun z : ℂ => ∑ w ∈ (∅ : Finset ℂ), a w / (z - w)) = 0 := by
      funext z; simp
    rw [h0, circleIntegral_zero]
    simp
  | insert x s hx ih =>
    have hxs : x ∈ ball c R := hs x (Finset.mem_insert_self x s)
    have hss : ∀ w ∈ s, w ∈ ball c R := fun w hw => hs w (Finset.mem_insert_of_mem hw)
    have hsplit : (fun z : ℂ => ∑ w ∈ insert x s, a w / (z - w))
        = fun z => a x / (z - x) + ∑ w ∈ s, a w / (z - w) := by
      funext z; rw [Finset.sum_insert hx]
    rw [hsplit, circleIntegral.integral_add (circleIntegrable_div_sub c x hxs (a x))
      (ContinuousOn.circleIntegrable hR.le (continuousOn_finset_sum_div s a hss)),
      circleIntegral_div_sub c x hxs (a x), ih hss, Finset.sum_insert hx]

/-- **The unit (zero-free) case:** if `g` is analytic and nowhere zero on the closed disc, then
`∮ g'/g = 0`.  No holomorphic logarithm is needed: Cauchy is applied to the analytic function
`g'/g`. -/
theorem circleIntegral_logDeriv_eq_zero (g : ℂ → ℂ) {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ z ∈ closedBall c R, AnalyticAt ℂ g z)
    (hgn : ∀ z ∈ closedBall c R, g z ≠ 0) :
    circleIntegral (logDeriv g) c R = 0 := by
  have hcont : ContinuousOn (logDeriv g) (closedBall c R) := by
    refine fun z hz => ContinuousWithinAt.div ?_ ?_ ?_
    · exact ((hg z hz).deriv.continuousAt).continuousWithinAt
    · exact ((hg z hz).continuousAt).continuousWithinAt
    · exact hgn z hz
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty hcont ?_
  intro z hz
  have hz' : AnalyticAt ℂ g z := hg z (ball_subset_closedBall hz.1)
  exact DifferentiableAt.div hz'.deriv.differentiableAt hz'.differentiableAt
    (hgn z (ball_subset_closedBall hz.1))

/-- The pointwise product rule on the sphere: `logDeriv (P * g) = logDeriv P + logDeriv g`. -/
lemma logDeriv_prod_mul_eqOn (s : Finset ℂ) (m : ℂ → ℤ) (g : ℂ → ℂ) {c : ℂ} {R : ℝ}
    (hs : ∀ w ∈ s, w ∈ ball c R) (hg : ∀ z ∈ closedBall c R, AnalyticAt ℂ g z)
    (hgn : ∀ z ∈ closedBall c R, g z ≠ 0) :
    EqOn (logDeriv fun z => (∏ w ∈ s, (z - w) ^ m w) * g z)
      (fun z => (∑ w ∈ s, (m w : ℂ) / (z - w)) + logDeriv g z) (sphere c R) := by
  intro z hz
  have hz' : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
  have hzc : z ∈ closedBall c R := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hzw : ∀ w ∈ s, z ≠ w := by
    intro w hw h
    have h2 : ‖w - c‖ < R := by simpa [dist_eq_norm] using mem_ball.mp (hs w hw)
    rw [h] at hz'
    linarith
  have hP : (∏ w ∈ s, (z - w) ^ m w) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w hw => zpow_ne_zero _ (sub_ne_zero.mpr (hzw w hw))
  have hPdiff : DifferentiableAt ℂ (fun y : ℂ => ∏ w ∈ s, (y - w) ^ m w) z :=
    DifferentiableAt.fun_finsetProd fun w hw =>
      (differentiableAt_id.sub_const w).zpow (Or.inl (sub_ne_zero.mpr (hzw w hw)))
  rw [logDeriv_mul z hP (hgn z hzc) hPdiff (hg z hzc).differentiableAt,
    logDeriv_prod_sub_zpow s m hzw]

/-- **The log-derivative integral of `(∏ (· - w)^{m w}) · g`**: the product contributes
`2πi ∑ m w`, the analytic nowhere-zero factor contributes nothing. -/
theorem circleIntegral_logDeriv_prod_zpow_mul (s : Finset ℂ) (m : ℂ → ℤ) (g : ℂ → ℂ)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hs : ∀ w ∈ s, w ∈ ball c R)
    (hg : ∀ z ∈ closedBall c R, AnalyticAt ℂ g z) (hgn : ∀ z ∈ closedBall c R, g z ≠ 0) :
    circleIntegral (logDeriv fun z => (∏ w ∈ s, (z - w) ^ m w) * g z) c R
      = (∑ w ∈ s, (m w : ℂ)) * (2 * (Real.pi : ℂ) * I) := by
  have hEq := logDeriv_prod_mul_eqOn s m g hs hg hgn
  have hcontP : ContinuousOn (fun z : ℂ => ∑ w ∈ s, (m w : ℂ) / (z - w)) (sphere c R) :=
    continuousOn_finset_sum_div s (fun w => (m w : ℂ)) hs
  have hcontG : ContinuousOn (logDeriv g) (sphere c R) := by
    refine fun z hz => ((?_) : ContinuousWithinAt (logDeriv g) (sphere c R) z)
    have hz' : z ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
      linarith
    exact ContinuousWithinAt.div ((hg z hz').deriv.continuousAt).continuousWithinAt
      ((hg z hz').continuousAt).continuousWithinAt (hgn z hz')
  rw [circleIntegral.integral_congr hR.le hEq,
    circleIntegral.integral_add (hcontP.circleIntegrable hR.le)
      (hcontG.circleIntegrable hR.le),
    circleIntegral_finset_sum_div s (fun w => (m w : ℂ)) hR hs, Finset.sum_mul,
    circleIntegral_logDeriv_eq_zero g hR.le hg hgn, add_zero]


/-! ## 3. Factors outside the disc; the general product formula

The scaffold above (lemmas 1–`circleIntegral_logDeriv_prod_zpow_mul`) assumes every factor sits
*inside* the disc.  For the argument principle the factors are the zeros and poles of `f` in an
open ball `ball c (R+ε)`, and only those strictly inside `ball c R` may contribute: a factor
`(· - u)^m` with `u` outside the closed disc contributes `0`.  That is the content of this
section. -/

/-- A pole outside the closed disc contributes nothing to the circle integral. -/
theorem circleIntegral_div_sub_of_notMem_closedBall (c w : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hw : w ∉ closedBall c R) (a : ℂ) :
    circleIntegral (fun z => a / (z - w)) c R = 0 := by
  have hRw : R < ‖w - c‖ := by
    have h1 : ¬(‖w - c‖ ≤ R) := by simpa [mem_closedBall, dist_eq_norm] using hw
    linarith
  have hne : ∀ z ∈ closedBall c R, z ≠ w := by
    intro z hz h
    have h2 : ‖z - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
    rw [h] at h2
    linarith
  have hEq : (fun z : ℂ => a / (z - w)) = fun z => a * (z - w)⁻¹ := by
    funext z; rw [div_eq_mul_inv]
  rw [hEq, circleIntegral.integral_const_mul]
  have hzero : circleIntegral (fun z : ℂ => (z - w)⁻¹) c R = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable (R := R) (c := c) (s := ∅)
      hR countable_empty ?_ ?_
    · rw [show (fun z : ℂ => (z - w)⁻¹) = (fun z => z - w)⁻¹ by rfl]
      refine ContinuousOn.inv₀ (by fun_prop) ?_
      intro z hz
      exact sub_ne_zero.mpr (hne z hz)
    · intro z hz
      rw [sdiff_empty] at hz
      exact DifferentiableAt.inv (by fun_prop)
        (sub_ne_zero.mpr (hne z (ball_subset_closedBall hz)))
  rw [hzero, mul_zero]

/-- Continuity on the circle of `a / (· - w)` for a pole off the circle. -/
lemma continuousOn_div_sub_of_notMem_sphere {c w : ℂ} {R : ℝ} (hw : w ∉ sphere c R) (a : ℂ) :
    ContinuousOn (fun z : ℂ => a / (z - w)) (sphere c R) := by
  refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
  intro z hz h
  have hzw : z = w := sub_eq_zero.mp h
  exact hw (hzw ▸ hz)

lemma circleIntegrable_div_sub_of_notMem_sphere {c w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hw : w ∉ sphere c R) (a : ℂ) : CircleIntegrable (fun z => a / (z - w)) c R :=
  (continuousOn_div_sub_of_notMem_sphere hw a).circleIntegrable hR

/-- The circle integral of a finite sum of simple poles, only the ones inside the disc counting. -/
theorem circleIntegral_finset_sum_div' (s : Finset ℂ) (a : ℂ → ℂ) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hs : ∀ w ∈ s, w ∉ sphere c R) :
    circleIntegral (fun z => ∑ w ∈ s, a w / (z - w)) c R
      = ∑ w ∈ s.filter (fun w => w ∈ ball c R), a w * (2 * (Real.pi : ℂ) * I) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun z : ℂ => ∑ w ∈ (∅ : Finset ℂ), a w / (z - w)) = 0 := by
      funext z; simp
    rw [h0, circleIntegral_zero]
    simp
  | insert x s hx ih =>
    have hxs : x ∉ sphere c R := hs x (Finset.mem_insert_self x s)
    have hss : ∀ w ∈ s, w ∉ sphere c R := fun w hw => hs w (Finset.mem_insert_of_mem hw)
    have hsplit : (fun z : ℂ => ∑ w ∈ insert x s, a w / (z - w))
        = fun z => a x / (z - x) + ∑ w ∈ s, a w / (z - w) := by
      funext z; rw [Finset.sum_insert hx]
    have hcontS : ContinuousOn (fun z : ℂ => ∑ w ∈ s, a w / (z - w)) (sphere c R) :=
      continuousOn_finsetSum _ fun w hw => continuousOn_div_sub_of_notMem_sphere (hss w hw) (a w)
    rw [hsplit, circleIntegral.integral_add
        (circleIntegrable_div_sub_of_notMem_sphere hR.le hxs (a x))
        (hcontS.circleIntegrable hR.le), ih hss, Finset.filter_insert]
    by_cases hxb : x ∈ ball c R
    · rw [if_pos hxb, circleIntegral_div_sub c x hxb (a x),
        Finset.sum_insert (by simp [hx])]
    · have hxcl : x ∉ closedBall c R := by
        intro h
        rcases lt_or_eq_of_le (mem_closedBall.mp h) with h1 | h1
        · exact hxb (mem_ball.mpr h1)
        · exact hxs (mem_sphere.mpr h1)
      rw [if_neg hxb, circleIntegral_div_sub_of_notMem_closedBall c x hR.le hxcl (a x), zero_add]

/-- The pointwise product rule on the sphere, with factors anywhere off the circle. -/
lemma logDeriv_prod_mul_eqOn' (s : Finset ℂ) (m : ℂ → ℤ) (g : ℂ → ℂ) {c : ℂ} {R : ℝ}
    (hs : ∀ w ∈ s, w ∉ sphere c R) (hg : ∀ z ∈ closedBall c R, AnalyticAt ℂ g z)
    (hgn : ∀ z ∈ closedBall c R, g z ≠ 0) :
    EqOn (logDeriv fun z => (∏ w ∈ s, (z - w) ^ m w) * g z)
      (fun z => (∑ w ∈ s, (m w : ℂ) / (z - w)) + logDeriv g z) (sphere c R) := by
  intro z hz
  have hzc : z ∈ closedBall c R := by
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
    linarith
  have hzw : ∀ w ∈ s, z ≠ w := by
    intro w hw h
    exact hs w hw (h ▸ hz)
  have hP : (∏ w ∈ s, (z - w) ^ m w) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w hw => zpow_ne_zero _ (sub_ne_zero.mpr (hzw w hw))
  have hPdiff : DifferentiableAt ℂ (fun y : ℂ => ∏ w ∈ s, (y - w) ^ m w) z :=
    DifferentiableAt.fun_finsetProd fun w hw =>
      (differentiableAt_id.sub_const w).zpow (Or.inl (sub_ne_zero.mpr (hzw w hw)))
  rw [logDeriv_mul z hP (hgn z hzc) hPdiff (hg z hzc).differentiableAt,
    logDeriv_prod_sub_zpow s m hzw]

/-- **The log-derivative integral of `(∏ (· - w)^{m w}) · g` with factors off the circle**: only
the factors with `w` inside the disc contribute `2πi m w`; the analytic nowhere-zero factor `g`
contributes nothing. -/
theorem circleIntegral_logDeriv_prod_zpow_mul' (s : Finset ℂ) (m : ℂ → ℤ) (g : ℂ → ℂ)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hs : ∀ w ∈ s, w ∉ sphere c R)
    (hg : ∀ z ∈ closedBall c R, AnalyticAt ℂ g z) (hgn : ∀ z ∈ closedBall c R, g z ≠ 0) :
    circleIntegral (logDeriv fun z => (∏ w ∈ s, (z - w) ^ m w) * g z) c R
      = ∑ w ∈ s.filter (fun w => w ∈ ball c R), (m w : ℂ) * (2 * (Real.pi : ℂ) * I) := by
  have hEq := logDeriv_prod_mul_eqOn' s m g hs hg hgn
  have hcontP : ContinuousOn (fun z : ℂ => ∑ w ∈ s, (m w : ℂ) / (z - w)) (sphere c R) :=
    continuousOn_finsetSum _ fun w hw => continuousOn_div_sub_of_notMem_sphere (hs w hw) _
  have hcontG : ContinuousOn (logDeriv g) (sphere c R) := by
    refine fun z hz => ((?_) : ContinuousWithinAt (logDeriv g) (sphere c R) z)
    have hz' : z ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
      linarith
    exact ContinuousWithinAt.div ((hg z hz').deriv.continuousAt).continuousWithinAt
      ((hg z hz').continuousAt).continuousWithinAt (hgn z hz')
  rw [circleIntegral.integral_congr hR.le hEq,
    circleIntegral.integral_add (hcontP.circleIntegrable hR.le) (hcontG.circleIntegrable hR.le),
    circleIntegral_finset_sum_div' s (fun w => (m w : ℂ)) hR hs,
    circleIntegral_logDeriv_eq_zero g hR.le hg hgn, add_zero]

/-! ## 4. Assembly: `MeromorphicOn.extract_zeros_poles` ⟹ the argument principle

`MeromorphicOn.extract_zeros_poles` (Mathlib, `Analysis/Meromorphic/FactorizedRational.lean`)
factorizes a meromorphic function on the *open* set `U` into `(∏ᶠ u, (·-u)^(divisor f U u)) • g`
with `g` analytic and nonvanishing, modulo equality on a codiscrete subset of `U`.  Below we
transfer that equality from `U = ball c (R+ε)` to the sphere (a subset of `U`, so every set
codiscrete within `U` is codiscrete within the sphere — `Filter.codiscreteWithin_mono`), turn the
`finprod` into the Finset product over the finite support (`finprod_eq_prod_of_mulSupport_subset`
with `Function.FactorizedRational.mulSupport`), and apply the product formula of §3. -/

/-- **The circle argument principle**, finset form: for `f` meromorphic on the open ball
`ball c (R+ε)` (`ε > 0`), nowhere locally zero on it, with no zeros and no poles on the sphere
`|z - c| = R` (order `0` there), the circle integral of `logDeriv f` is `2πi` times the
multiplicities of the zeros and poles of `f` strictly inside the circle. -/
theorem circleIntegral_logDeriv_eq_sum_divisor (f : ℂ → ℂ) {c : ℂ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hU : MeromorphicOn f (ball c (R + ε)))
    (hfin : ∀ u : ball c (R + ε), meromorphicOrderAt f u ≠ ⊤)
    (hDfin : (MeromorphicOn.divisor f (ball c (R + ε))).support.Finite)
    (S : Finset ℂ) (hS : (MeromorphicOn.divisor f (ball c (R + ε))).support ⊆ (S : Set ℂ))
    (hSne : ∀ w ∈ S, MeromorphicOn.divisor f (ball c (R + ε)) w ≠ 0)
    (hsphere : ∀ z ∈ sphere c R, meromorphicOrderAt f z = 0) :
    circleIntegral (logDeriv f) c R
      = ∑ w ∈ S.filter (fun w => w ∈ ball c R),
          ((MeromorphicOn.divisor f (ball c (R + ε)) w : ℂ) * (2 * (Real.pi : ℂ) * I)) := by
  classical
  set U : Set ℂ := ball c (R + ε) with hUdef
  set D : ℂ → ℤ := fun w => MeromorphicOn.divisor f U w with hDdef
  obtain ⟨g, hgan, hgne, hfeq⟩ := MeromorphicOn.extract_zeros_poles (U := U) hU hfin hDfin
  -- the finprod is the Finset product over `S`
  have hPfun : (∏ᶠ u, (· - u) ^ D u) = fun z : ℂ => ∏ u ∈ S, (z - u) ^ D u := by
    rw [finprod_eq_prod_of_mulSupport_subset (f := fun u : ℂ => (· - u) ^ D u) (s := S) ?_]
    · funext z; simp [Finset.prod_apply]
    · rw [Function.FactorizedRational.mulSupport]; exact hS
  have hfeq' : f =ᶠ[codiscreteWithin U] fun z => (∏ u ∈ S, (z - u) ^ D u) * g z := by
    filter_upwards [hfeq] with z hz
    rw [hz, hPfun]
    simp [smul_eq_mul]
  -- transfer to the sphere
  have hsphereU : sphere c R ⊆ U := by
    intro z hz
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
    rw [h1]; linarith
  have hmono := Filter.codiscreteWithin_mono hsphereU
  have hcl : closedBall c R ⊆ U := by
    intro z hz
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖z - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
    linarith
  -- `S` meets no point of the sphere, since the divisor vanishes there
  have hSsphere : ∀ w ∈ S, w ∉ sphere c R := by
    intro w hw hws
    have hwU : w ∈ U := by
      by_contra hwu
      exact hSne w hw (by rw [MeromorphicOn.divisor_def]; simp [hwu])
    refine hSne w hw ?_
    rw [MeromorphicOn.divisor_apply hU hwU, hsphere w hws]
    simp
  -- the log-derivative identity on the sphere
  have hlog : logDeriv f =ᶠ[codiscreteWithin (sphere c R)]
      logDeriv (fun z => (∏ u ∈ S, (z - u) ^ D u) * g z) :=
    hmono (logDeriv_congr_codiscreteWithin isOpen_ball hfeq')
  have hintegral : circleIntegral (logDeriv f) c R
      = circleIntegral (logDeriv (fun z => (∏ u ∈ S, (z - u) ^ D u) * g z)) c R := by
    refine circleIntegral.circleIntegral_congr_codiscreteWithin ?_ hR.ne'
    simpa [abs_of_pos hR] using hlog
  rw [hintegral]
  refine circleIntegral_logDeriv_prod_zpow_mul' S D g hR hSsphere ?_ ?_
  · intro z hz
    exact hgan z (hcl hz)
  · intro z hz
    exact hgne ⟨z, hcl hz⟩

/-! ## 4b. Step 4: the finset sum is the divisor sum -/

/-- Sum of the divisor of `f` over `U`: zeros minus poles, counted with multiplicity. -/
noncomputable def divSum (f : ℂ → ℂ) (U : Set ℂ) : ℤ := ∑ᶠ z, MeromorphicOn.divisor f U z

/-- On the smaller ball the divisor is the divisor computed on the larger one, and it vanishes
outside the smaller ball; hence the finsum over all of `ℂ` is the Finset sum over the support cut
down to the ball. -/
theorem divSum_ball_eq_sum_divisor (f : ℂ → ℂ) {c : ℂ} {R ε : ℝ}
    (hε : 0 < ε) (hU : MeromorphicOn f (ball c (R + ε)))
    (hDfin : (MeromorphicOn.divisor f (ball c (R + ε))).support.Finite) :
    divSum f (ball c R)
      = ∑ w ∈ hDfin.toFinset.filter (fun w => w ∈ ball c R),
          MeromorphicOn.divisor f (ball c (R + ε)) w := by
  classical
  have hUb : ball c R ⊆ ball c (R + ε) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    linarith
  have hmono : MeromorphicOn f (ball c R) := hU.mono_set hUb
  have hpt : ∀ z, MeromorphicOn.divisor f (ball c R) z
      = if z ∈ ball c R then MeromorphicOn.divisor f (ball c (R + ε)) z else 0 := by
    intro z
    by_cases hz : z ∈ ball c R
    · rw [if_pos hz, MeromorphicOn.divisor_apply hmono hz,
        MeromorphicOn.divisor_apply hU (hUb hz)]
    · rw [if_neg hz, MeromorphicOn.divisor_def]; simp [hz]
  have hsupp : Function.support (fun z => MeromorphicOn.divisor f (ball c R) z)
      ⊆ ↑(hDfin.toFinset.filter (fun w => w ∈ ball c R)) := by
    intro z hz
    simp only [Function.mem_support, ne_eq] at hz
    have hzb : z ∈ ball c R := by
      by_contra h
      exact hz (by rw [hpt, if_neg h])
    have hDz : MeromorphicOn.divisor f (ball c (R + ε)) z ≠ 0 := by
      intro h
      exact hz (by rw [hpt, if_pos hzb, h])
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset hDfin).mpr (by simpa [Function.mem_support] using hDz), hzb⟩)
  rw [divSum, finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [hpt, if_pos (Finset.mem_filter.mp hw).2]

/-- **The argument principle on a circle**, in the normalisation of the project: for `f` meromorphic
on `ball c (R+ε)` with finite orders, no zeros and no poles on the sphere, the circle integral of
`logDeriv f` is `2πi` times the divisor sum of `f` over `ball c R`. -/
theorem circleArgumentPrinciple (f : ℂ → ℂ) {c : ℂ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hU : MeromorphicOn f (ball c (R + ε)))
    (hfin : ∀ u : ball c (R + ε), meromorphicOrderAt f u ≠ ⊤)
    (hDfin : (MeromorphicOn.divisor f (ball c (R + ε))).support.Finite)
    (hsphere : ∀ z ∈ sphere c R, meromorphicOrderAt f z = 0) :
    circleIntegral (logDeriv f) c R
      = 2 * (Real.pi : ℂ) * I * (divSum f (ball c R) : ℂ) := by
  classical
  have hSsub : (MeromorphicOn.divisor f (ball c (R + ε))).support
      ⊆ (hDfin.toFinset : Set ℂ) := fun x hx => (Set.Finite.mem_toFinset hDfin).mpr hx
  have hSne : ∀ w ∈ hDfin.toFinset, MeromorphicOn.divisor f (ball c (R + ε)) w ≠ 0 := by
    intro w hw
    have hw' : w ∈ (MeromorphicOn.divisor f (ball c (R + ε))).support :=
      (Set.Finite.mem_toFinset hDfin).mp hw
    simpa [Function.mem_support] using hw'
  rw [circleIntegral_logDeriv_eq_sum_divisor f hR hε hU hfin hDfin hDfin.toFinset hSsub hSne
      hsphere,
    divSum_ball_eq_sum_divisor f hε hU hDfin, ← Finset.sum_mul]
  push_cast
  ring

/-! ## 5. Axiom audit -/

#print axioms HurwitzArgPrinciple.logDeriv_sub_zpow
#print axioms HurwitzArgPrinciple.logDeriv_prod_sub_zpow
#print axioms HurwitzArgPrinciple.circleIntegral_logDeriv_sub_zpow
#print axioms HurwitzArgPrinciple.circleIntegral_sub_inv
#print axioms HurwitzArgPrinciple.circleIntegral_div_sub
#print axioms HurwitzArgPrinciple.circleIntegral_finset_sum_div
#print axioms HurwitzArgPrinciple.circleIntegral_logDeriv_eq_zero
#print axioms HurwitzArgPrinciple.circleIntegral_logDeriv_prod_zpow_mul
#print axioms HurwitzArgPrinciple.circleIntegral_div_sub_of_notMem_closedBall
#print axioms HurwitzArgPrinciple.circleIntegral_finset_sum_div'
#print axioms HurwitzArgPrinciple.circleIntegral_logDeriv_prod_zpow_mul'
#print axioms HurwitzArgPrinciple.circleIntegral_logDeriv_eq_sum_divisor
#print axioms HurwitzArgPrinciple.divSum_ball_eq_sum_divisor
#print axioms HurwitzArgPrinciple.circleArgumentPrinciple

end

end HurwitzArgPrinciple
