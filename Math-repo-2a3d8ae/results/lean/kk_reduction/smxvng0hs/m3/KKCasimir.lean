/-
  ==============================================================================
  KK Casimir energy: zeta regularisation and Theorem 2.8 of the KK deep-dive

  Formalises the one-loop sums of §2.3 of results/tex/kk-deep-dive-paper.tex
  (companion note results/kk-classical-reduction.md §3):

    * Proposition 2.7 (n = 1 case, `poisson_circle`): 1-D Gaussian Poisson identity
      `∑_k exp(-s (2πk/L)²) = L/(2√(πs)) ∑_w exp(-w²L²/(4s))`, derived from
      Mathlib's `Real.tsum_exp_neg_mul_int_sq`.
    * Theorem 2.8 (`casimirEnergyDensity_eq`): the zeta-regularised Casimir energy
      density of a real massless scalar on ℝ^{1,D-2} × S¹_L satisfies
        E_Cas / V_{D-2} = C_D L^{-(D-1)},   C_D = -Γ(D/2) ζ(D) / π^{D/2},
      for D > 1, L > 0.
    * The note's derivation is formalised: `poisson_trace_eq` (Poisson resummation
      of the heat trace), `casimirEnergyDensity_eq_integral` (interchange of the
      proper-time integral and the w-sum via Tonelli/Fubini), and
      `integral_rpow_exp_neg_div` (the proper-time integral = Γ(D/2) a^{-D/2}).
    * Special values `casimirCoeff_two/four/six/eight`:
        C_2 = -π/6,  C_4 = -π²/90,  C_6 = -2π³/945,  C_8 = -π⁴/1575.
    * Spectral-zeta formulation: `circleSpectralZeta` (D = 2, analytic continuation
      of the circle spectral zeta function), `casimirEnergyDensity_two`,
      and the general-D continuation formula `kkSpectralZeta` with
      `casimirEnergyDensity_eq_half_kkSpectralZeta`.

  Self-contained: only `import Mathlib`.  No sorry, no axiom, no native_decide.
  ==============================================================================
-/

import Mathlib

open Real Complex MeasureTheory

namespace KK

noncomputable def zetaR (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re

lemma zetaR_eq_tsum {s : ℝ} (hs : 1 < s) :
    zetaR s = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) := by
  have hsc : 1 < (s : ℂ).re := by simpa using hs
  rw [zetaR, zeta_eq_tsum_one_div_nat_add_one_cpow hsc]
  have hsum' : Summable (fun m : ℕ => (1 : ℂ) / (m : ℂ) ^ (s : ℂ)) :=
    (summable_one_div_nat_cpow (p := (s : ℂ))).mpr hsc
  have hsum : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ (s : ℂ)) := by
    have h := (summable_nat_add_iff 1).mpr hsum'
    simpa using h
  rw [Complex.re_tsum hsum]
  congr 1 with n
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hre : (1 / (((n : ℂ) + 1) ^ (s : ℂ))).re = 1 / ((n : ℝ) + 1) ^ s := by
    have hn : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hn, ← Complex.ofReal_cpow hpos.le]
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre, Real.rpow_neg hpos.le]
  simp [one_div]

lemma tsum_int_eq_zero_add_two_mul_tsum_nat {f : ℤ → ℝ} (hf : Summable f)
    (heven : ∀ n : ℤ, f (-n) = f n) :
    (∑' n : ℤ, f n) = f 0 + 2 * ∑' n : ℕ, f (n + 1) := by
  have heven' : Function.Even f := fun n => heven n
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven' hf]
  have hstep : (∑' n : ℕ+, f ↑n) = ∑' n : ℕ, f (n + 1) := by
    have h := tsum_pnat_eq_tsum_succ (f := fun k : ℕ => f (k : ℤ))
    simpa using h
  rw [hstep, nsmul_eq_mul]
  norm_num

lemma tsum_abs_int_rpow_eq {D : ℝ} (hD : 1 < D) :
    (∑' w : ℤ, |(w : ℝ)| ^ (-D)) = 2 * zetaR D := by
  have hsum : Summable (fun w : ℤ => |(w : ℝ)| ^ (-D)) := Real.summable_abs_int_rpow hD
  have heven : ∀ n : ℤ, |(((-n : ℤ) : ℝ))| ^ (-D) = |((n : ℤ) : ℝ)| ^ (-D) := by
    intro n; simp [abs_neg]
  rw [tsum_int_eq_zero_add_two_mul_tsum_nat hsum heven]
  have h0 : |(((0 : ℤ) : ℝ))| ^ (-D) = 0 := by
    simp [Real.zero_rpow (by linarith : (-D) ≠ 0)]
  rw [h0, zero_add]
  congr 1
  rw [zetaR_eq_tsum hD]
  congr 1 with n
  have hcast : (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast, abs_of_nonneg (by positivity)]

lemma integral_rpow_exp_neg_div {D a : ℝ} (hD : 0 < D) (ha : 0 < a) :
    (∫ t : ℝ in Set.Ioi 0, t ^ (-(D / 2) - 1) * Real.exp (-a / t)) =
      Real.Gamma (D / 2) * a ^ (-(D / 2)) := by
  have hsub := MeasureTheory.integral_comp_rpow_Ioi
    (g := fun y : ℝ => y ^ (D / 2 - 1) * Real.exp (-(a * y))) (p := (-1 : ℝ)) (by norm_num)
  have hcongr : (∫ x : ℝ in Set.Ioi 0, (|-1| * x ^ ((-1 : ℝ) - 1)) •
      ((x ^ (-1 : ℝ)) ^ (D / 2 - 1) * Real.exp (-(a * (x ^ (-1 : ℝ)))))) =
      ∫ x : ℝ in Set.Ioi 0, x ^ (-(D / 2) - 1) * Real.exp (-a / x) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hxpos : 0 < x := hx
    simp only [abs_neg, abs_one, one_mul, smul_eq_mul]
    have h1 : (-1 : ℝ) - 1 = -2 := by norm_num
    rw [h1]
    rw [Real.rpow_neg_one]
    have hA : (x⁻¹) ^ (D / 2 - 1) = x ^ (-(D / 2 - 1)) := by
      rw [Real.inv_rpow hxpos.le, ← Real.rpow_neg hxpos.le]
    rw [hA]
    have hB : x ^ (-2 : ℝ) * x ^ (-(D / 2 - 1)) = x ^ (-2 + -(D / 2 - 1)) := by
      rw [← Real.rpow_add hxpos]
    rw [← mul_assoc, hB]
    have hexp : (-2 + -(D / 2 - 1)) = -(D / 2) - 1 := by ring
    rw [hexp]
    have harg : -(a * x⁻¹) = -a / x := by ring
    rw [harg]
  rw [← hcongr, hsub]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < D / 2) ha]
  have h : (1 / a) ^ (D / 2) = a ^ (-(D / 2)) := by
    rw [one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  rw [h, mul_comm]

lemma poisson_circle (L s : ℝ) (hL : 0 < L) (hs : 0 < s) :
    (∑' k : ℤ, Real.exp (-(s * (2 * Real.pi * (k : ℝ) / L) ^ 2))) =
      L / (2 * Real.sqrt (Real.pi * s)) *
        ∑' w : ℤ, Real.exp (-((w : ℝ) ^ 2 * L ^ 2) / (4 * s)) := by
  have ha : 0 < 4 * Real.pi * s / L ^ 2 := by positivity
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have hLHS : (fun k : ℤ => Real.exp (-(s * (2 * Real.pi * (k : ℝ) / L) ^ 2))) =
      (fun k : ℤ => Real.exp (-Real.pi * (4 * Real.pi * s / L ^ 2) * (k : ℝ) ^ 2)) := by
    funext k
    congr 1
    field_simp
    ring
  rw [hLHS, h]
  have hcoef : (1 : ℝ) / (4 * Real.pi * s / L ^ 2) ^ (1 / 2 : ℝ) =
      L / (2 * Real.sqrt (Real.pi * s)) := by
    have hsq : 4 * Real.pi * s / L ^ 2 = (2 * Real.sqrt (Real.pi * s) / L) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ Real.pi * s)]
      field_simp
      ring
    rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    field_simp
  rw [hcoef]
  congr 1
  congr 1 with w
  congr 1
  field_simp

/-- The zeta-regularised Casimir energy coefficient `C_D = -Γ(D/2) ζ(D) / π^(D/2)`. -/
noncomputable def casimirCoeff (D : ℝ) : ℝ :=
  -Real.Gamma (D / 2) * zetaR D / Real.pi ^ (D / 2)

/-- The zeta-regularised one-loop effective action per unit volume
`Γ / V_{D-1}` on `ℝ^{1,D-2} × S¹_L`, obtained from the proper-time representation after
Poisson resummation with the `w = 0` scaleless (non-compact vacuum) term subtracted. -/
noncomputable def casimirEnergyDensity (D L : ℝ) : ℝ :=
  -(1 / 2) * L * (4 * Real.pi) ^ (-(D / 2)) *
    ∑' w : ℤ, (if w = 0 then 0 else
      ∫ t : ℝ in Set.Ioi 0, t ^ (-(D / 2) - 1) *
        Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t))))

lemma rpow_div_four (D L : ℝ) (w : ℤ) (hL : 0 < L) :
    (((w : ℝ) ^ 2 * L ^ 2 / 4) ^ (-(D / 2))) =
      2 ^ D * |(w : ℝ)| ^ (-D) * L ^ (-D) := by
  have hsq : (w : ℝ) ^ 2 * L ^ 2 / 4 = (|(w : ℝ)| * L / 2) ^ 2 := by
    rw [div_pow, mul_pow, sq_abs]
    ring
  rw [hsq, ← Real.rpow_natCast (|(w : ℝ)| * L / 2) 2, ← Real.rpow_mul (by positivity)]
  have hexp0 : ((2 : ℕ) : ℝ) * -(D / 2) = -D := by push_cast; ring
  rw [hexp0]
  have hstep : (|(w : ℝ)| * L / 2) ^ (-D) = |(w : ℝ)| ^ (-D) * (L / 2) ^ (-D) := by
    rw [show |(w : ℝ)| * L / 2 = |(w : ℝ)| * (L / 2) by ring,
      Real.mul_rpow (abs_nonneg _) (by positivity)]
  rw [hstep]
  have hL2 : (L / 2) ^ (-D) = 2 ^ D * L ^ (-D) := by
    rw [Real.div_rpow hL.le (by norm_num)]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [div_inv_eq_mul]
    ring
  rw [hL2]
  ring


theorem casimirEnergyDensity_eq {D L : ℝ} (hD : 1 < D) (hL : 0 < L) :
    casimirEnergyDensity D L = casimirCoeff D * L ^ (-(D - 1)) := by
  have hD0 : 0 < D := by linarith
  have hterm : ∀ w : ℤ, (if w = 0 then (0:ℝ) else
      ∫ t : ℝ in Set.Ioi 0, t ^ (-(D / 2) - 1) * Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t))))
      = Real.Gamma (D / 2) * (2 ^ D * |(w : ℝ)| ^ (-D) * L ^ (-D)) := by
    intro w
    by_cases hw : w = 0
    · subst hw
      simp only [if_true, Int.cast_zero, abs_zero]
      rw [Real.zero_rpow (by linarith : -D ≠ 0)]
      ring
    · rw [if_neg hw]
      have hwne : (w : ℝ) ≠ 0 := by exact_mod_cast hw
      have ha : 0 < (w : ℝ) ^ 2 * L ^ 2 / 4 := by positivity
      have harg : ∀ t : ℝ, -((w : ℝ) ^ 2 * L ^ 2 / (4 * t)) =
          -((w : ℝ) ^ 2 * L ^ 2 / 4) / t := fun t => by ring
      simp_rw [harg]
      rw [integral_rpow_exp_neg_div (a := (w : ℝ) ^ 2 * L ^ 2 / 4) (by linarith) ha,
        rpow_div_four D L w hL]
  rw [casimirEnergyDensity, tsum_congr hterm]
  have hsum' : (∑' w : ℤ, Real.Gamma (D / 2) * (2 ^ D * |(w : ℝ)| ^ (-D) * L ^ (-D)))
      = Real.Gamma (D / 2) * 2 ^ D * L ^ (-D) * ∑' w : ℤ, |(w : ℝ)| ^ (-D) := by
    have hfun : (fun w : ℤ => Real.Gamma (D / 2) * (2 ^ D * |(w : ℝ)| ^ (-D) * L ^ (-D)))
        = fun w : ℤ => (Real.Gamma (D / 2) * 2 ^ D * L ^ (-D)) * |(w : ℝ)| ^ (-D) := by
      funext w; ring
    rw [hfun, tsum_mul_left]
  rw [hsum', tsum_abs_int_rpow_eq hD]
  rw [casimirCoeff]
  have h4pi : (4 * Real.pi) ^ (-(D / 2)) = (2 : ℝ) ^ (-D) * Real.pi ^ (-(D / 2)) := by
    rw [Real.mul_rpow (by norm_num) Real.pi_pos.le]
    congr 1
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have h2 : (2 : ℝ) ^ (-D) * 2 ^ D = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have hpi : Real.pi ^ (-(D / 2)) = (Real.pi ^ (D / 2))⁻¹ := Real.rpow_neg Real.pi_pos.le (D / 2)
  have hLp : L * L ^ (-D) = L ^ (-(D - 1)) := by
    have h1 : (1 : ℝ) + (-D) = -(D - 1) := by ring
    rw [← h1, Real.rpow_add hL, Real.rpow_one]
  rw [h4pi, hpi]
  have hpi_ne : Real.pi ^ (D / 2) ≠ 0 := by positivity
  calc -(1 / 2) * L * (2 ^ (-D) * (Real.pi ^ (D / 2))⁻¹) *
        (Real.Gamma (D / 2) * 2 ^ D * L ^ (-D) * (2 * zetaR D))
      = -(Real.Gamma (D / 2) * zetaR D * (Real.pi ^ (D / 2))⁻¹) *
          ((2 ^ (-D) * 2 ^ D) * (L * L ^ (-D))) := by ring
    _ = -(Real.Gamma (D / 2) * zetaR D * (Real.pi ^ (D / 2))⁻¹) *
          (1 * L ^ (-(D - 1))) := by rw [h2, hLp]
    _ = -Real.Gamma (D / 2) * zetaR D / Real.pi ^ (D / 2) * L ^ (-(D - 1)) := by
          field_simp


lemma integrableOn_rpow_exp_neg_mul_Ioi {a s : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => y ^ (s - 1) * Real.exp (-(a * y))) (Set.Ioi 0) := by
  have hf : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hs
  have hcomp : IntegrableOn (fun x : ℝ => Real.exp (-(a * x)) * (a * x) ^ (s - 1)) (Set.Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) 0 ha).mpr (by simpa using hf)
    exact h
  have hconst : IntegrableOn (fun x : ℝ => a ^ (s - 1) * (x ^ (s - 1) * Real.exp (-(a * x)))) (Set.Ioi 0) := by
    refine hcomp.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hxpos : 0 < x := hx
    change Real.exp (-(a * x)) * (a * x) ^ (s - 1) = a ^ (s - 1) * (x ^ (s - 1) * Real.exp (-(a * x)))
    rw [Real.mul_rpow ha.le hxpos.le]
    ring
  have hcne : a ^ (s - 1) ≠ 0 := by positivity
  have h2 : IntegrableOn (fun x : ℝ => (a ^ (s - 1))⁻¹ * (a ^ (s - 1) * (x ^ (s - 1) * Real.exp (-(a * x))))) (Set.Ioi 0) :=
    hconst.const_mul (a ^ (s - 1))⁻¹
  refine IntegrableOn.congr_fun h2 (fun x hx => ?_) measurableSet_Ioi
  field_simp [hcne]

lemma integrableOn_rpow_exp_neg_div {D a : ℝ} (hD : 0 < D) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (-(D / 2) - 1) * Real.exp (-a / t)) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun y : ℝ => y ^ (D / 2 - 1) * Real.exp (-(a * y))) (Set.Ioi 0) :=
    integrableOn_rpow_exp_neg_mul_Ioi (by linarith : 0 < D / 2) ha
  have h := (integrableOn_Ioi_comp_rpow_iff
    (fun y : ℝ => y ^ (D / 2 - 1) * Real.exp (-(a * y))) (p := (-1 : ℝ)) (by norm_num)).mpr hg
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have htpos : 0 < t := ht
  simp only [abs_neg, abs_one, one_mul, smul_eq_mul]
  have h1 : (-1 : ℝ) - 1 = -2 := by norm_num
  rw [h1, Real.rpow_neg_one]
  have hA : (t⁻¹) ^ (D / 2 - 1) = t ^ (-(D / 2 - 1)) := by
    rw [Real.inv_rpow htpos.le, ← Real.rpow_neg htpos.le]
  rw [hA, ← mul_assoc, ← Real.rpow_add htpos]
  have hexp : (-2 : ℝ) + -(D / 2 - 1) = -(D / 2) - 1 := by ring
  rw [hexp]
  congr 1
  ring


/-- The Poisson-resummed one-loop integrand on `ℝ^{1,D-2} × S¹_L` at proper time `t`,
with the scaleless `w = 0` vacuum term removed. -/
noncomputable def oneLoopDensityIntegrand (D L t : ℝ) : ℝ :=
  -(1 / 2) * L * (4 * Real.pi) ^ (-(D / 2)) * t ^ (-(D / 2) - 1) *
    ∑' w : ℤ, (if w = 0 then 0 else Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t))))

/-- The zeta-regularised effective action density as the proper-time integral of the
Poisson-resummed integrand equals the sum of the individual `w ≠ 0` proper-time integrals. -/
theorem casimirEnergyDensity_eq_integral {D L : ℝ} (hD : 1 < D) (hL : 0 < L) :
    casimirEnergyDensity D L =
      ∫ t : ℝ in Set.Ioi 0, oneLoopDensityIntegrand D L t := by
  let c : ℝ := -(1 / 2) * L * (4 * Real.pi) ^ (-(D / 2))
  let g : ℤ → ℝ → ℝ := fun w t =>
    if w = 0 then 0 else
      t ^ (-(D / 2) - 1) * Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t)))
  have hg_int : ∀ w : ℤ, IntegrableOn (g w) (Set.Ioi 0) := by
    intro w
    by_cases hw : w = 0
    · simp [g, hw]
    · simp only [g, if_neg hw]
      have hwne : (w : ℝ) ≠ 0 := by exact_mod_cast hw
      have ha : 0 < (w : ℝ) ^ 2 * L ^ 2 / 4 := by positivity
      have h := integrableOn_rpow_exp_neg_div (D := D) (a := (w : ℝ) ^ 2 * L ^ 2 / 4)
        (by linarith) ha
      refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      have harg : -((w : ℝ) ^ 2 * L ^ 2 / 4) / t = -((w : ℝ) ^ 2 * L ^ 2 / (4 * t)) := by
        ring
      rw [harg]
  have hint_norm : ∀ w : ℤ, (∫ t : ℝ in Set.Ioi 0, ‖g w t‖) =
      if w = 0 then 0 else
        Real.Gamma (D / 2) * 2 ^ D * |(w : ℝ)| ^ (-D) * L ^ (-D) := by
    intro w
    by_cases hw : w = 0
    · simp [g, hw]
    · simp only [if_neg hw, g]
      have ha : 0 < (w : ℝ) ^ 2 * L ^ 2 / 4 := by
        have hwne : (w : ℝ) ≠ 0 := by exact_mod_cast hw
        positivity
      have hnorm : ∀ t ∈ Set.Ioi 0, ‖t ^ (-(D / 2) - 1) *
          Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t)))‖ =
          t ^ (-(D / 2) - 1) * Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t))) := by
        intro t ht
        have htpos : 0 < t := ht
        rw [Real.norm_eq_abs, abs_of_pos]
        positivity
      rw [setIntegral_congr_fun measurableSet_Ioi hnorm]
      have harg : ∀ t : ℝ, -((w : ℝ) ^ 2 * L ^ 2 / (4 * t)) =
          -((w : ℝ) ^ 2 * L ^ 2 / 4) / t := fun t => by ring
      simp_rw [harg]
      rw [integral_rpow_exp_neg_div (by linarith) ha, rpow_div_four D L w hL]
      ring
  have hg_sum : Summable fun w : ℤ => ∫ t : ℝ in Set.Ioi 0, ‖g w t‖ := by
    have h1 : Summable fun w : ℤ =>
        (Real.Gamma (D / 2) * 2 ^ D * L ^ (-D)) * |(w : ℝ)| ^ (-D) :=
      (Real.summable_abs_int_rpow hD).mul_left _
    refine h1.congr (fun w => ?_)
    rw [hint_norm w]
    by_cases hw : w = 0
    · simp [hw, Real.zero_rpow (by linarith : -D ≠ 0)]
    · simp only [hw, if_false]
      ring
  have hExch : (∑' w : ℤ, ∫ t : ℝ in Set.Ioi 0, g w t) =
      ∫ t : ℝ in Set.Ioi 0, ∑' w : ℤ, g w t :=
    integral_tsum_of_summable_integral_norm hg_int hg_sum
  have hLHS : casimirEnergyDensity D L = c * ∑' w : ℤ, ∫ t : ℝ in Set.Ioi 0, g w t := by
    unfold casimirEnergyDensity
    change c * (∑' w : ℤ, if w = 0 then (0 : ℝ) else
      ∫ t : ℝ in Set.Ioi 0, t ^ (-(D / 2) - 1) *
        Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t)))) = _
    congr 1
    refine tsum_congr (fun w => ?_)
    by_cases hw : w = 0
    · simp [g, hw]
    · simp [g, hw]
  have hfun : ∀ t ∈ Set.Ioi 0, oneLoopDensityIntegrand D L t = c * ∑' w : ℤ, g w t := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt ht
    have hg_eq : ∀ w : ℤ, g w t =
        t ^ (-(D / 2) - 1) * (if w = 0 then 0 else
          Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t)))) := by
      intro w
      by_cases hw : w = 0 <;> simp [g, hw]
    calc oneLoopDensityIntegrand D L t
        = c * t ^ (-(D / 2) - 1) *
            ∑' w : ℤ, (if w = 0 then 0 else
              Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t)))) := rfl
      _ = c * (t ^ (-(D / 2) - 1) *
            ∑' w : ℤ, (if w = 0 then 0 else
              Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t))))) := by ring
      _ = c * ∑' w : ℤ, g w t := by
            rw [tsum_congr hg_eq, tsum_mul_left]
  have hRHS : (∫ t : ℝ in Set.Ioi 0, oneLoopDensityIntegrand D L t) =
      c * ∫ t : ℝ in Set.Ioi 0, ∑' w : ℤ, g w t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi hfun
  rw [hLHS, hRHS, ← hExch]

/-- Poisson resummation of the circle heat trace: the trace `Tr e^{-t(-Δ)}` on
`ℝ^{D-2} × S¹_L` in the form used in the proof of Theorem 2.8 / note Thm 3.2. -/
lemma poisson_trace_eq {D L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    (4 * Real.pi * t) ^ (-(D - 1) / 2) *
        (∑' k : ℤ, Real.exp (-(t * (2 * Real.pi * (k : ℝ) / L) ^ 2)))
      = L * (4 * Real.pi) ^ (-(D / 2)) * t ^ (-(D / 2)) *
        ∑' w : ℤ, Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t))) := by
  rw [poisson_circle L t hL ht]
  have hcoef : (4 * Real.pi * t) ^ (-(D - 1) / 2) * (L / (2 * Real.sqrt (Real.pi * t))) =
      L * (4 * Real.pi) ^ (-(D / 2)) * t ^ (-(D / 2)) := by
    have hpos : 0 < 4 * Real.pi * t := by positivity
    have hsqrt : Real.sqrt (4 * Real.pi * t) = 2 * Real.sqrt (Real.pi * t) := by
      rw [show 4 * Real.pi * t = 4 * (Real.pi * t) by ring,
        Real.sqrt_mul (by norm_num) (Real.pi * t)]
      norm_num
    have hsqrtinv : (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) = 1 / (2 * Real.sqrt (Real.pi * t)) := by
      rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, hsqrt, one_div]
    calc (4 * Real.pi * t) ^ (-(D - 1) / 2) * (L / (2 * Real.sqrt (Real.pi * t)))
        = L * ((4 * Real.pi * t) ^ (-(D - 1) / 2) * (1 / (2 * Real.sqrt (Real.pi * t)))) := by ring
      _ = L * ((4 * Real.pi * t) ^ (-(D - 1) / 2) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) := by
            rw [hsqrtinv]
      _ = L * (4 * Real.pi * t) ^ (-(D / 2)) := by
            rw [← Real.rpow_add hpos]
            congr 2
            ring
      _ = L * ((4 * Real.pi) ^ (-(D / 2)) * t ^ (-(D / 2))) := by
            rw [show 4 * Real.pi * t = (4 * Real.pi) * t by ring,
              Real.mul_rpow (by positivity) ht.le]
      _ = L * (4 * Real.pi) ^ (-(D / 2)) * t ^ (-(D / 2)) := by ring
  rw [← mul_assoc, hcoef]
  simp only [neg_div]

lemma zetaR_two : zetaR 2 = Real.pi ^ 2 / 6 := by
  have h2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  simp only [zetaR, h2, riemannZeta_two]
  norm_num
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma zetaR_four : zetaR 4 = Real.pi ^ 4 / 90 := by
  have h4 : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
  simp only [zetaR, h4, riemannZeta_four]
  norm_num
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma zetaR_six : zetaR 6 = Real.pi ^ 6 / 945 := by
  have h6 : ((6 : ℝ) : ℂ) = (6 : ℂ) := by norm_num
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  norm_num at h
  rw [zetaR, h6, h]
  have hb : bernoulli 6 = 1 / 42 := by decide +kernel
  rw [hb]
  norm_num
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  ring_nf

lemma zetaR_eight : zetaR 8 = Real.pi ^ 8 / 9450 := by
  have h8 : ((8 : ℝ) : ℂ) = (8 : ℂ) := by norm_num
  have h := riemannZeta_two_mul_nat (k := 4) (by norm_num)
  norm_num at h
  rw [zetaR, h8, h]
  have hb : bernoulli 8 = -1 / 30 := by decide +kernel
  rw [hb]
  norm_num
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  ring_nf

lemma zetaR_neg_one : zetaR (-1) = -1 / 12 := by
  have hm1 : ((-1 : ℝ) : ℂ) = (-1 : ℂ) := by norm_num
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  norm_num at h
  rw [zetaR, hm1, h]
  norm_num

/-- `C_2 = -Γ(1) ζ(2) / π = -π / 6`. -/
theorem casimirCoeff_two : casimirCoeff 2 = -Real.pi / 6 := by
  unfold casimirCoeff
  rw [zetaR_two]
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h1, Real.Gamma_one, Real.rpow_one]
  field_simp

/-- `C_4 = -Γ(2) ζ(4) / π² = -π² / 90`. -/
theorem casimirCoeff_four : casimirCoeff 4 = -Real.pi ^ 2 / 90 := by
  unfold casimirCoeff
  rw [zetaR_four]
  have h2 : (4 : ℝ) / 2 = 2 := by norm_num
  rw [h2]
  have hgam : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hgam]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- `C_6 = -Γ(3) ζ(6) / π³ = -2π³ / 945`. -/
theorem casimirCoeff_six : casimirCoeff 6 = -2 * Real.pi ^ 3 / 945 := by
  unfold casimirCoeff
  rw [zetaR_six]
  have h3 : (6 : ℝ) / 2 = 3 := by norm_num
  rw [h3]
  have hgam : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hgam]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- `C_8 = -Γ(4) ζ(8) / π⁴ = -π⁴ / 1575`. -/
theorem casimirCoeff_eight : casimirCoeff 8 = -Real.pi ^ 4 / 1575 := by
  unfold casimirCoeff
  rw [zetaR_eight]
  have h4 : (8 : ℝ) / 2 = 4 := by norm_num
  rw [h4]
  have hgam : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hgam]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  norm_num

/-- Circle spectral zeta function `ζ_L(s) = ∑_{k ≠ 0} ((2πk/L)²)^{-s}`, written in its
analytically continued form `2 (L/2π)^{2s} ζ_R(2s)` (valid for `Re s > 1/2`). -/
noncomputable def circleSpectralZeta (L s : ℝ) : ℝ :=
  2 * (L / (2 * Real.pi)) ^ (2 * s) * zetaR (2 * s)

lemma sq_rpow_neg_eq_abs (x s : ℝ) :
    (x ^ 2) ^ (-s) = |x| ^ (-(2 * s)) := by
  rw [← sq_abs, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]
  congr 1
  ring

lemma circleSpectralZeta_eq_tsum {L s : ℝ} (hL : 0 < L) (hs : 1 / 2 < s) :
    circleSpectralZeta L s =
      ∑' k : ℤ, if k = 0 then 0 else
        ((2 * Real.pi * (k : ℝ) / L) ^ 2) ^ (-s) := by
  have h2s : 1 < 2 * s := by linarith
  have hmain : (∑' k : ℤ, |(k : ℝ)| ^ (-(2 * s))) = 2 * zetaR (2 * s) :=
    tsum_abs_int_rpow_eq h2s
  have hc : ((2 * Real.pi / L) ^ 2 : ℝ) ^ (-s) = (L / (2 * Real.pi)) ^ (2 * s) := by
    have hpos : 0 < 2 * Real.pi / L := by positivity
    rw [sq_rpow_neg_eq_abs _ _, abs_of_pos hpos]
    have hinv : L / (2 * Real.pi) = (2 * Real.pi / L)⁻¹ := by field_simp
    rw [hinv, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
  have hterm : ∀ k : ℤ,
      (if k = 0 then (0 : ℝ) else ((2 * Real.pi * (k : ℝ) / L) ^ 2) ^ (-s)) =
        (L / (2 * Real.pi)) ^ (2 * s) * |(k : ℝ)| ^ (-(2 * s)) := by
    intro k
    by_cases hk : k = 0
    · simp [hk, Real.zero_rpow (by linarith : -(2 * s) ≠ 0)]
    · rw [if_neg hk]
      have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hfac : (2 * Real.pi * (k : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * (k : ℝ) ^ 2 := by
        ring
      rw [hfac, Real.mul_rpow (by positivity) (sq_nonneg _), hc,
        sq_rpow_neg_eq_abs _ _]
  rw [circleSpectralZeta, tsum_congr hterm, tsum_mul_left, hmain]
  ring

/-- The `D = 2` case: the zeta-regularised Casimir energy is the analytic continuation
`(1/2) ζ_L(-1/2)` of the circle spectral zeta function. -/
theorem casimirEnergyDensity_two_eq_spectralZeta (L : ℝ) (hL : 0 < L) :
    casimirEnergyDensity 2 L = (1 / 2) * circleSpectralZeta L (-1 / 2) := by
  rw [casimirEnergyDensity_eq (by norm_num) hL, casimirCoeff_two]
  unfold circleSpectralZeta
  rw [show (2 : ℝ) * (-1 / 2) = -1 by norm_num, zetaR_neg_one]
  have hL1 : L ^ (-((2 : ℝ) - 1)) = L⁻¹ := by
    rw [show -((2 : ℝ) - 1) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hinv : (L / (2 * Real.pi)) ^ (-1 : ℝ) = 2 * Real.pi / L := by
    rw [Real.rpow_neg (by positivity), Real.rpow_one]
    field_simp
  rw [hL1, hinv]
  field_simp
  ring

/-- The `D = 2` massless Casimir energy: `E_Cas / V_0 = -π / (6 L)` (`C_2 = -π/6`). -/
theorem casimirEnergyDensity_two (L : ℝ) (hL : 0 < L) :
    casimirEnergyDensity 2 L = -Real.pi / (6 * L) := by
  rw [casimirEnergyDensity_two_eq_spectralZeta L hL]
  unfold circleSpectralZeta
  rw [show (2 : ℝ) * (-1 / 2) = -1 by norm_num, zetaR_neg_one]
  have hinv : (L / (2 * Real.pi)) ^ (-1 : ℝ) = 2 * Real.pi / L := by
    rw [Real.rpow_neg (by positivity), Real.rpow_one]
    field_simp
  rw [hinv]
  field_simp
  ring

lemma Gamma_neg_one_half : Real.Gamma (-1 / 2) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := (-1 / 2 : ℝ)) (by norm_num)
  norm_num at h
  have hhalf : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  rw [hhalf] at h
  linarith

/-- The spectral zeta function of `-Δ` on `ℝ^{D-2} × S¹_L` per unit volume of `ℝ^{D-2}`,
in the meromorphic-continuation form obtained from the heat kernel by Poisson resummation
and Mellin transform (the `w = 0` scaleless term is set to zero). -/
noncomputable def kkSpectralZeta (D L s : ℝ) : ℝ :=
  2 ^ (1 - 2 * s) * Real.pi ^ (-(D - 1) / 2) *
    (Real.Gamma ((D - 1) / 2 - s) / Real.Gamma s) *
    L ^ (2 * s - D + 2) * zetaR (D - 1 - 2 * s)

/-- Zeta-regularised Casimir energy from the spectral zeta function: `E_Cas/V_{D-2} = (1/2) ζ_{D,L}(-1/2)`,
which equals `C_D L^{-(D-1)}`. -/
theorem casimirEnergyDensity_eq_half_kkSpectralZeta {D L : ℝ} (hD : 1 < D) (hL : 0 < L) :
    casimirEnergyDensity D L = (1 / 2) * kkSpectralZeta D L (-1 / 2) := by
  rw [casimirEnergyDensity_eq hD hL]
  unfold kkSpectralZeta casimirCoeff
  rw [Gamma_neg_one_half]
  -- simplify exponents
  have h1 : 2 * (-1 / 2) - D + 2 = -(D - 1) := by ring
  have h2 : (D - 1) / 2 - (-1 / 2) = D / 2 := by ring
  have h3 : D - 1 - 2 * (-1 / 2) = D := by ring
  have h4 : (1 : ℝ) - 2 * (-1 / 2) = 2 := by norm_num
  rw [h1, h2, h3, h4]
  have h2sq : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2sq]
  -- numeric/algebraic identity
  have hsqrt : Real.sqrt Real.pi = Real.pi ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  rw [hsqrt]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hLne : L ≠ 0 := ne_of_gt hL
  -- π^(-(D-1)/2) / π^(1/2) = π^(-(D/2))
  have hpipow : Real.pi ^ (-(D - 1) / 2) / Real.pi ^ (1 / 2 : ℝ) = Real.pi ^ (-(D / 2)) := by
    rw [← Real.rpow_sub hpi]
    congr 1
    ring
  have hkey : (1 / 2 : ℝ) * (4 * Real.pi ^ (-(D - 1) / 2) *
      (Real.Gamma (D / 2) / (-2 * Real.pi ^ (1 / 2 : ℝ))) * L ^ (-(D - 1)) * zetaR D) =
      -(Real.Gamma (D / 2) * zetaR D) *
        (Real.pi ^ (-(D - 1) / 2) / Real.pi ^ (1 / 2 : ℝ)) *
        L ^ (-(D - 1)) := by
    ring
  rw [hkey, hpipow]
  have hpi2 : Real.pi ^ (-(D / 2)) = 1 / Real.pi ^ (D / 2) := by
    rw [Real.rpow_neg hpi.le, one_div]
  rw [hpi2]
  have hpi_ne : Real.pi ^ (D / 2) ≠ 0 := by positivity
  field_simp


theorem casimirCoeff_neg {D : ℝ} (hD : 1 < D) : casimirCoeff D < 0 := by
  unfold casimirCoeff zetaR
  have hg : 0 < Real.Gamma (D / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hz : 0 < (riemannZeta (D : ℂ)).re := riemannZeta_re_pos_of_one_lt hD
  have hp : 0 < Real.pi ^ (D / 2) := by positivity
  have h : 0 < Real.Gamma (D / 2) * (riemannZeta (D : ℂ)).re / Real.pi ^ (D / 2) :=
    div_pos (mul_pos hg hz) hp
  have heq : -Real.Gamma (D / 2) * (riemannZeta (D : ℂ)).re / Real.pi ^ (D / 2) =
      -(Real.Gamma (D / 2) * (riemannZeta (D : ℂ)).re / Real.pi ^ (D / 2)) := by ring
  rw [heq]
  linarith

theorem casimirEnergyDensity_neg {D L : ℝ} (hD : 1 < D) (hL : 0 < L) :
    casimirEnergyDensity D L < 0 := by
  rw [casimirEnergyDensity_eq hD hL]
  have hc := casimirCoeff_neg hD
  have hLpos : 0 < L ^ (-(D - 1)) := Real.rpow_pos_of_pos hL _
  exact mul_neg_of_neg_of_pos hc hLpos

/-- The Casimir energy on `ℝ^{1,D-2} × S¹_L` with non-compact spatial volume `V_{D-2}`. -/
noncomputable def casimirEnergy (D L V : ℝ) : ℝ := V * casimirEnergyDensity D L

theorem casimirEnergy_eq {D L V : ℝ} (hD : 1 < D) (hL : 0 < L) :
    casimirEnergy D L V = casimirCoeff D * V * L ^ (-(D - 1)) := by
  rw [casimirEnergy, casimirEnergyDensity_eq hD hL]
  ring

theorem circleSpectralZeta_neg_half (L : ℝ) (hL : 0 < L) :
    circleSpectralZeta L (-1 / 2) = -Real.pi / (3 * L) := by
  unfold circleSpectralZeta
  rw [show (2 : ℝ) * (-1 / 2) = -1 by norm_num, zetaR_neg_one]
  have hinv : (L / (2 * Real.pi)) ^ (-1 : ℝ) = 2 * Real.pi / L := by
    rw [Real.rpow_neg (by positivity), Real.rpow_one]
    field_simp
  rw [hinv]
  field_simp
  ring

/-! ### Thermal-circle corollaries (Theorem 2.9, first two identities) -/

/-- Free-energy density `F/V_{D-1}` of a real massless scalar on
`ℝ^{D-1} × S¹_β` at temperature `T = 1/β`. -/
noncomputable def thermalFreeEnergyDensity (D T : ℝ) : ℝ :=
  T * casimirEnergyDensity D (1 / T)

/-- `log Z / V_{D-1}` of a real massless scalar on `ℝ^{D-1} × S¹_β`. -/
noncomputable def thermalLogZDensity (D T : ℝ) : ℝ :=
  -casimirEnergyDensity D (1 / T)

lemma inv_rpow_neg_eq {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (1 / T) ^ (-a) = T ^ a := by
  have h : (1 / T : ℝ) = T⁻¹ := by field_simp
  rw [h, Real.inv_rpow hT.le, ← Real.rpow_neg hT.le]
  congr 1
  ring

theorem thermalFreeEnergyDensity_eq {D T : ℝ} (hD : 1 < D) (hT : 0 < T) :
    thermalFreeEnergyDensity D T = casimirCoeff D * T ^ D := by
  unfold thermalFreeEnergyDensity
  rw [casimirEnergyDensity_eq hD (by positivity : 0 < 1 / T),
    inv_rpow_neg_eq hT]
  have h1 : T * T ^ (D - 1) = T ^ D := by
    have h := Real.rpow_add hT 1 (D - 1)
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  calc T * (casimirCoeff D * T ^ (D - 1))
      = casimirCoeff D * (T * T ^ (D - 1)) := by ring
    _ = casimirCoeff D * T ^ D := by rw [h1]

theorem thermalLogZDensity_eq {D T : ℝ} (hD : 1 < D) (hT : 0 < T) :
    thermalLogZDensity D T =
      Real.Gamma (D / 2) * zetaR D / Real.pi ^ (D / 2) * T ^ (D - 1) := by
  unfold thermalLogZDensity
  rw [casimirEnergyDensity_eq hD (by positivity : 0 < 1 / T),
    inv_rpow_neg_eq hT]
  unfold casimirCoeff
  ring

/-- The direct zeta-regularised mode sum in `D = 2`: `(2π/L) ζ(-1) = -π/(6L)`. -/
theorem directModeSum_two (L : ℝ) :
    (2 * Real.pi / L) * zetaR (-1) = -Real.pi / (6 * L) := by
  rw [zetaR_neg_one]
  ring

/-- The `D = 2` Casimir energy density equals the direct zeta-regularised mode sum
`(2π/L) ζ(-1)` of the note (`kk-classical-reduction.md` §3). -/
theorem casimirEnergyDensity_two_eq_modeSum (L : ℝ) (hL : 0 < L) :
    casimirEnergyDensity 2 L = (2 * Real.pi / L) * zetaR (-1) := by
  rw [casimirEnergyDensity_two L hL, zetaR_neg_one]
  ring

end KK


/-! ## Axiom transcript -/

#print axioms KK.poisson_circle
#print axioms KK.poisson_trace_eq
#print axioms KK.integral_rpow_exp_neg_div
#print axioms KK.casimirEnergyDensity_eq_integral
#print axioms KK.casimirEnergyDensity_eq
#print axioms KK.casimirEnergy_eq
#print axioms KK.casimirEnergyDensity_neg
#print axioms KK.casimirCoeff_two
#print axioms KK.casimirCoeff_four
#print axioms KK.casimirCoeff_six
#print axioms KK.casimirCoeff_eight
#print axioms KK.circleSpectralZeta_eq_tsum
#print axioms KK.casimirEnergyDensity_two_eq_spectralZeta
#print axioms KK.casimirEnergyDensity_two
#print axioms KK.casimirEnergyDensity_eq_half_kkSpectralZeta
#print axioms KK.thermalFreeEnergyDensity_eq
#print axioms KK.thermalLogZDensity_eq
#print axioms KK.directModeSum_two
#print axioms KK.casimirEnergyDensity_two_eq_modeSum
