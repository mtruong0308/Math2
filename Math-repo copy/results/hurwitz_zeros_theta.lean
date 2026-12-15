/-
# Piece A — the Riemann–Siegel theta function, by the integral route

The project's last hypothesis is `N 39.5 = 6`, where the Riemann–von Mangoldt formula reads

    N T = theta T / π + 1 + arg ζ(1/2 + T * I) / π

with `theta T = im log Γ(1/4 + T/2 * I) - (T/2) log π`, the branch continuous from `theta 0 = 0`.
The trap: `Complex.log` is the *principal* logarithm, so at `T = 39.5` the principal value
`(Complex.log (Complex.Gamma (1/4 + 39.5/2 * I))).im` is `12π` below the continuous branch (the path
`T ↦ Γ(1/4 + iT/2)` crosses the negative real axis six times on `[0, 39.5]`).

This file sidesteps the convention entirely by *defining* the continuous branch as the integral of the
imaginary part of the logarithmic derivative of the path:

    theta T = ∫_{0}^{T} ( im ((Γ'/Γ)(1/4 + t/2 * I) * (I/2)) - (log π)/2 ) dt .

Then `theta 0 = 0` holds by construction, `theta` is differentiable on all of `ℝ` with that
integrand as derivative, and — the branch bookkeeping, and the point of the file —
**on every interval on which the path avoids the negative real axis, `theta` coincides exactly with the
principal-branch formula `(log Γ(1/4+iT/2)).im - (T/2) log π`, with no `2πk` correction.**
So a correction can only enter through a crossing of the cut, and it is `2π` per crossing.
-/
import Mathlib

open Complex

namespace HurwitzTheta

/-- The right half-plane, on which `Γ` is holomorphic and non-zero. -/
def RHP : Set ℂ := {s | 0 < s.re}

lemma isOpen_RHP : IsOpen RHP := isOpen_lt continuous_const Complex.continuous_re

lemma differentiableOn_Gamma_RHP : DifferentiableOn ℂ Complex.Gamma RHP := by
  intro s hs
  simp only [RHP, Set.mem_ofPred_eq] at hs
  refine (Complex.differentiableAt_Gamma s ?_).differentiableWithinAt
  intro m h
  have hre : s.re = -(m : ℝ) := by
    rw [h]; simp
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma contDiffOn_Gamma_RHP : ContDiffOn ℂ ⊤ Complex.Gamma RHP :=
  AnalyticOn.contDiffOn (DifferentiableOn.analyticOn differentiableOn_Gamma_RHP isOpen_RHP)
    isOpen_RHP.uniqueDiffOn

/-- The logarithmic derivative `Γ'/Γ` is continuous on the right half-plane. -/
lemma continuousOn_deriv_Gamma_RHP : ContinuousOn (deriv Complex.Gamma) RHP :=
  contDiffOn_Gamma_RHP.continuousOn_deriv_of_isOpen isOpen_RHP le_top

lemma continuousOn_Gamma_RHP : ContinuousOn Complex.Gamma RHP :=
  contDiffOn_Gamma_RHP.continuousOn

/-- The argument of `Γ` along the critical line: `1/4 + T/2 * I`. -/
noncomputable def gamArg (T : ℝ) : ℂ := (1/4 : ℂ) + (T : ℂ) * (Complex.I/2)

lemma gamArg_eq (T : ℝ) : gamArg T = 1/4 + T/2 * Complex.I := by
  simp only [gamArg]; ring

/-- The path `T ↦ Γ(1/4 + T/2 * I)` along which the total phase of `Γ` is measured. -/
noncomputable def gam (T : ℝ) : ℂ := Complex.Gamma (gamArg T)

lemma gamArg_mem_RHP (T : ℝ) : gamArg T ∈ RHP := by
  have h : (gamArg T).re = 1/4 := by simp [gamArg]
  simp only [RHP, Set.mem_ofPred_eq, h]
  norm_num

lemma gamArg_ne_neg_nat (T : ℝ) (m : ℕ) : gamArg T ≠ -(m : ℂ) := by
  intro h
  have hre : (1/4 : ℝ) = -(m : ℝ) := by
    have := congrArg Complex.re h
    simpa [gamArg] using this
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma gam_ne_zero (T : ℝ) : gam T ≠ 0 :=
  Complex.Gamma_ne_zero (gamArg_ne_neg_nat T)

lemma differentiableAt_Gamma_gamArg (T : ℝ) : DifferentiableAt ℂ Complex.Gamma (gamArg T) :=
  Complex.differentiableAt_Gamma _ (gamArg_ne_neg_nat T)

/-- `T ↦ 1/4 + T/2 * I` is differentiable with derivative `I/2`. -/
lemma hasDerivAt_gamArg (T : ℝ) : HasDerivAt gamArg (Complex.I/2) T := by
  have hreal : HasDerivAt (fun T : ℝ => (T : ℂ)) (1 : ℂ) T :=
    HasDerivAt.ofReal_comp (hasDerivAt_id T)
  have hlin : HasDerivAt (fun z : ℂ => (1/4 : ℂ) + z * (Complex.I/2)) (Complex.I/2) (T : ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ => z * (Complex.I/2)) (Complex.I/2) (T : ℂ) := by
      simpa using (hasDerivAt_id (x := (T : ℂ))).mul_const (Complex.I/2)
    simpa using h1.const_add (1/4 : ℂ)
  have h := hlin.comp T hreal
  have hfun : gamArg = ((fun z : ℂ => (1/4 : ℂ) + z * (Complex.I/2)) ∘ ofReal) := by
    funext x; simp [gamArg, Function.comp]
  rw [hfun]
  simpa using h

lemma gamArg_continuous : Continuous gamArg := by
  unfold gamArg; fun_prop

lemma gam_continuous : Continuous gam :=
  continuousOn_Gamma_RHP.comp_continuous gamArg_continuous gamArg_mem_RHP

lemma gam_hasDerivAt (T : ℝ) :
    HasDerivAt gam (deriv Complex.Gamma (gamArg T) * (Complex.I/2)) T :=
  ((differentiableAt_Gamma_gamArg T).hasDerivAt).comp T (hasDerivAt_gamArg T)


/-- The logarithmic derivative `Γ'/Γ`, evaluated at `1/4 + T/2 * I`. -/
noncomputable def lderiv (T : ℝ) : ℂ := deriv Complex.Gamma (gamArg T) / gam T

/-- The integrand of the Riemann–Siegel theta function: `im(ψ(1/4+iT/2) * i/2) - (log π)/2`,
where `ψ = Γ'/Γ`.  This is the derivative of the continuous branch of the phase of `Γ` along the
critical line, minus `(log π)/2`. -/
noncomputable def thetaIntegrand (T : ℝ) : ℝ :=
  (lderiv T * (Complex.I/2)).im - Real.log Real.pi / 2

/-- **The Riemann–Siegel theta function**, defined as the integral of its derivative with `theta 0 = 0`.
This is the branch-continuous `im log Γ(1/4+iT/2) - (T/2) log π` with no principal-logarithm
ambiguity left: the definition itself picks the branch. -/
noncomputable def theta (T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, thetaIntegrand t

lemma continuous_deriv_Gamma_comp :
    Continuous fun T : ℝ => deriv Complex.Gamma (gamArg T) :=
  continuousOn_deriv_Gamma_RHP.comp_continuous gamArg_continuous gamArg_mem_RHP

lemma continuous_lderiv : Continuous lderiv :=
  continuous_deriv_Gamma_comp.div gam_continuous gam_ne_zero

lemma continuous_thetaIntegrand : Continuous thetaIntegrand :=
  (Complex.continuous_im.comp (continuous_lderiv.mul continuous_const)).sub continuous_const

/-- `theta 0 = 0`: the branch convention is built into the definition, not asserted. -/
@[simp] lemma theta_zero : theta 0 = 0 := intervalIntegral.integral_same

/-- The derivative of the theta function: `θ'(T) = im(ψ(1/4+iT/2) i/2) - (log π)/2`. -/
lemma theta_hasDerivAt (T : ℝ) : HasDerivAt theta (thetaIntegrand T) T :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_thetaIntegrand.intervalIntegrable _ _)
    (continuous_thetaIntegrand.stronglyMeasurableAtFilter _ _)
    continuous_thetaIntegrand.continuousAt

lemma theta_continuous : Continuous theta :=
  continuous_iff_continuousAt.2 fun T => (theta_hasDerivAt T).continuousAt

lemma theta_differentiableAt (T : ℝ) : DifferentiableAt ℝ theta T :=
  (theta_hasDerivAt T).differentiableAt

/-- Projection of a derivative onto the imaginary part (over `ℝ`). -/
lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {T : ℝ} (h : HasDerivAt f f' T) :
    HasDerivAt (fun t => (f t).im) f'.im T := by
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt T h
  have hfun : (fun t => (f t).im) = (⇑Complex.imCLM ∘ f) := by
    funext x; simp [Function.comp, Complex.imCLM_apply]
  rw [hfun]
  simpa using h2

/-- A field identity used to reorder the logarithmic derivative. -/
private lemma mul_div_comm' (a b c : ℂ) : a * b / c = a / c * b := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- The phase `im log Γ(1/4+iT/2)` has, wherever the path is off the negative real axis, the
derivative `θ'(T) + (log π)/2`.  This is the logarithmic-derivative identity, branch-free. -/
lemma hasDerivAt_log_im (T : ℝ) (hT : gam T ∈ Complex.slitPlane) :
    HasDerivAt (fun t => (Complex.log (gam t)).im) (thetaIntegrand T + Real.log Real.pi / 2) T := by
  have hg : HasDerivAt (fun t => Complex.log (gam t))
      ((deriv Complex.Gamma (gamArg T) * (Complex.I/2)) / gam T) T :=
    (gam_hasDerivAt T).clog_real hT
  have hcomp : HasDerivAt (fun t => (Complex.log (gam t)).im)
      (((deriv Complex.Gamma (gamArg T) * (Complex.I/2)) / gam T)).im T :=
    hasDerivAt_im hg
  convert hcomp using 1
  simp only [thetaIntegrand, lderiv]
  rw [mul_div_comm' (deriv Complex.Gamma (gamArg T)) (Complex.I/2) (gam T)]
  ring


/-- The *principal-branch* formula for the Riemann–Siegel theta function: what you get if you plug
`Complex.log` (principal logarithm) into the textbook definition.  Because `Complex.log` jumps on the
negative real axis, this is **not** the branch continuous from `0`; it differs from `theta` by
`2π k` where `k` counts the crossings of the cut by the path `T ↦ Γ(1/4+iT/2)`. -/
noncomputable def thetaPrincipal (T : ℝ) : ℝ := (Complex.log (gam T)).im - T/2 * Real.log Real.pi

lemma gam_zero : gam 0 = ((Real.Gamma (1/4) : ℝ) : ℂ) := by
  have h : gamArg 0 = ((1/4 : ℝ) : ℂ) := by simp [gamArg]
  rw [gam, h, Complex.Gamma_ofReal]

lemma log_gam_zero_im : (Complex.log (gam 0)).im = 0 := by
  rw [gam_zero, ← Complex.ofReal_log (le_of_lt (Real.Gamma_pos_of_pos (by norm_num)))]
  simp

/-- `thetaPrincipal 0 = 0` as well: at `T = 0` the principal branch is the continuous branch. -/
lemma thetaPrincipal_zero : thetaPrincipal 0 = 0 := by
  simp [thetaPrincipal, log_gam_zero_im]

/-- **The branch bookkeeping.**  If the path `T ↦ Γ(1/4+iT/2)` stays off the negative real axis on
`[0,b]`, then the continuous branch `theta` agrees *exactly* with the principal-branch formula
`thetaPrincipal` on `[0,b]` — no `2πk` correction.  So a correction can only be produced by a crossing
of the cut, and each crossing contributes `2π` (equivalently `2` to `theta / π`). -/
theorem theta_eq_thetaPrincipal_of_avoids {b : ℝ}
    (havoid : ∀ t ∈ Set.Icc 0 b, gam t ∈ Complex.slitPlane)
    (T : ℝ) (hT : T ∈ Set.Icc 0 b) :
    theta T = thetaPrincipal T := by
  have hcont : ContinuousOn (fun t => (Complex.log (gam t)).im) (Set.Icc 0 T) := by
    intro x hx
    exact ((hasDerivAt_log_im x (havoid x ⟨hx.1, le_trans hx.2 hT.2⟩)).continuousAt).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo 0 T, HasDerivAt (fun t => (Complex.log (gam t)).im)
      (thetaIntegrand x + Real.log Real.pi / 2) x := by
    intro x hx
    exact hasDerivAt_log_im x (havoid x ⟨le_of_lt hx.1, le_trans hx.2.le hT.2⟩)
  have hint : IntervalIntegrable (fun t => thetaIntegrand t + Real.log Real.pi / 2) MeasureTheory.volume 0 T :=
    (continuous_thetaIntegrand.add continuous_const).intervalIntegrable 0 T
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.1 hcont hderiv hint
  have hsplit : ∫ y in (0 : ℝ)..T, (thetaIntegrand y + Real.log Real.pi / 2)
      = theta T + T * (Real.log Real.pi / 2) := by
    rw [intervalIntegral.integral_add (continuous_thetaIntegrand.intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable 0 T), intervalIntegral.integral_const]
    simp only [theta, smul_eq_mul, sub_zero]
  rw [hsplit, log_gam_zero_im, sub_zero] at key
  rw [thetaPrincipal]
  linarith [key]

/-- Corollary in the form the project consumes: off the cut, the textbook formula
`im log Γ(1/4+iT/2) - (T/2) log π` *is* the Riemann–Siegel theta function. -/
theorem theta_eq_log_im_sub {b : ℝ}
    (havoid : ∀ t ∈ Set.Icc 0 b, gam t ∈ Complex.slitPlane)
    (T : ℝ) (hT : T ∈ Set.Icc 0 b) :
    theta T = (Complex.log (gam T)).im - T/2 * Real.log Real.pi := by
  rw [theta_eq_thetaPrincipal_of_avoids havoid T hT, thetaPrincipal]

/-- **Transfer of the enclosure across the cut.**  Suppose the continuous branch exceeds the
principal value at `T = 39.5` by `2π * 6` — i.e. the path crosses the negative real axis six times on
`[0, 39.5]`, which is a purely combinatorial statement about the curve, certified outside Lean
(`report.md`, §3).  Then a `3 %`-accuracy enclosure of the *principal* value, which is what a
branch-free numerical computation delivers, transfers to the enclosure of `theta 39.5` that
Riemann–von Mangoldt consumes. -/
theorem theta_interval_transfer
    (hk : theta 39.5 = thetaPrincipal 39.5 + 2 * Real.pi * 6)
    (h : thetaPrincipal 39.5 / Real.pi ∈ Set.Ioo (-6.9) (-6.8)) :
    theta 39.5 / Real.pi ∈ Set.Ioo (5.1) (5.2) := by
  have h12 : (2 * Real.pi * 6 : ℝ) / Real.pi = 12 := by
    field_simp
    norm_num
  have hval : theta 39.5 / Real.pi = thetaPrincipal 39.5 / Real.pi + 12 := by
    rw [hk, add_div, h12]
  constructor
  · rw [hval]; linarith [h.1]
  · rw [hval]; linarith [h.2]


/-- **The correction is constant between crossings.**  On any interval `[a,b]` on which the path
`T ↦ Γ(1/4+iT/2)` avoids the negative real axis, the difference `theta - thetaPrincipal` does not
move.  So the branch correction is a step function that changes only when the path crosses the cut,
which is what makes "`k` crossings contribute `2π k`" meaningful. -/
theorem theta_sub_thetaPrincipal_of_avoids {a b : ℝ} (hab : a ≤ b)
    (havoid : ∀ t ∈ Set.Icc a b, gam t ∈ Complex.slitPlane) :
    theta b - theta a = thetaPrincipal b - thetaPrincipal a := by
  have hcont : ContinuousOn (fun t => (Complex.log (gam t)).im) (Set.Icc a b) := by
    intro x hx
    exact ((hasDerivAt_log_im x (havoid x hx)).continuousAt).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (Complex.log (gam t)).im)
      (thetaIntegrand x + Real.log Real.pi / 2) x := by
    intro x hx
    exact hasDerivAt_log_im x (havoid x ⟨le_of_lt hx.1, hx.2.le⟩)
  have hi : IntervalIntegrable thetaIntegrand MeasureTheory.volume a b :=
    continuous_thetaIntegrand.intervalIntegrable a b
  have hint : IntervalIntegrable (fun t => thetaIntegrand t + Real.log Real.pi / 2)
      MeasureTheory.volume a b := (continuous_thetaIntegrand.add continuous_const).intervalIntegrable a b
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint
  have hadj : (∫ y in (0 : ℝ)..a, thetaIntegrand y) + ∫ y in a..b, thetaIntegrand y
      = ∫ y in (0 : ℝ)..b, thetaIntegrand y :=
    intervalIntegral.integral_add_adjacent_intervals
      (continuous_thetaIntegrand.intervalIntegrable 0 a) hi
  have htheta : ∫ y in a..b, thetaIntegrand y = theta b - theta a := by
    simp only [theta]; linarith
  have hsplit : ∫ y in a..b, (thetaIntegrand y + Real.log Real.pi / 2)
      = (theta b - theta a) + (b - a) * (Real.log Real.pi / 2) := by
    rw [intervalIntegral.integral_add hi (continuous_const.intervalIntegrable a b),
      intervalIntegral.integral_const, htheta]
    simp only [smul_eq_mul]
  rw [hsplit] at key
  rw [thetaPrincipal, thetaPrincipal]
  linarith [key]


/-! ## Axiom audit -/

#print axioms HurwitzTheta.theta_zero
#print axioms HurwitzTheta.theta_hasDerivAt
#print axioms HurwitzTheta.theta_continuous
#print axioms HurwitzTheta.hasDerivAt_log_im
#print axioms HurwitzTheta.thetaPrincipal_zero
#print axioms HurwitzTheta.theta_eq_thetaPrincipal_of_avoids
#print axioms HurwitzTheta.theta_sub_thetaPrincipal_of_avoids
#print axioms HurwitzTheta.theta_eq_log_im_sub
#print axioms HurwitzTheta.theta_interval_transfer

end HurwitzTheta
