import CorrectedReduction
import MultOneSub
import ContourShiftRect
import ZeroStructure

open MeasureTheory Complex Real Filter
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilCSM

open WeilEF WeilContour WeilCritLineRe

/-- A zero of `ζ` with nonzero imaginary part is a nontrivial zero (and lies in the
open critical strip). -/
lemma nontrivialZero_of_zeta_eq_zero_of_im_ne_zero {s : ℂ}
    (hζ : riemannZeta s = 0) (him : s.im ≠ 0) : NontrivialZero s := by
  rcases ZetaZeroStructure.zeta_eq_zero_imp_trivial_or_strip s hζ with ⟨n, hn⟩ | hstrip
  · exfalso
    apply him
    rw [hn]
    simp
  · exact ZetaZeroStructure.nontrivialZero_iff.mpr ⟨hζ, hstrip.1, hstrip.2⟩

/-- Conjugation invariance of `stripSet T`. -/
lemma stripSet_conj {T : ℝ} {ρ : ℂ} (h : ρ ∈ stripSet T) :
    starRingEnd ℂ ρ ∈ stripSet T := by
  rw [mem_stripSet] at h ⊢
  refine ⟨?_, h.2.conj⟩
  simpa [Complex.conj_im] using h.1

/-- On the critical line `Re s = 1/2`, `Φ` is real. -/
lemma Phi_conj_eq_self_of_re_eq_half {g : ℝ → ℝ} (hg : EvenRealTest g) {s : ℂ}
    (hs : s.re = 1 / 2) :
    starRingEnd ℂ (Phi g s) = Phi g s := by
  rw [Phi_conj]
  have hs' : starRingEnd ℂ s = 1 - s := by
    apply Complex.ext
    · simp [Complex.sub_re, hs]; norm_num
    · simp [Complex.sub_im]
  rw [hs', Phi_one_sub g hg.even]

/-- On the critical line, `Φ` takes real values (complex conjugation fixes it). -/
lemma Phi_eq_ofReal_of_re_eq_half {g : ℝ → ℝ} (hg : EvenRealTest g) {s : ℂ}
    (hs : s.re = 1 / 2) :
    Phi g s = ((Phi g s).re : ℂ) := by
  have h := Phi_conj_eq_self_of_re_eq_half hg hs
  exact (Complex.conj_eq_iff_re.mp h).symm

/-- Decay of `Φ g` on vertical strips `Re s ∈ [1/2, b]` (including the critical line):
`‖Φ g s‖ ≤ C / (1 + (Im s)^2)`. -/
lemma exists_Phi_decay_strip_half {g : ℝ → ℝ} (hg : EvenRealTest g) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ b →
      ‖Phi g s‖ ≤ C / (1 + s.im ^ 2) := by
  by_cases hb : 1 / 2 ≤ b
  swap
  · refine ⟨0, le_refl 0, fun s h0 h1 => ?_⟩
    exfalso; linarith
  obtain ⟨R, hR0, hR⟩ := hg.exists_support_radius
  have hcs2 : HasCompactSupport (deriv (deriv g)) := hg.compact_support.deriv.deriv
  have hcont2 : Continuous (deriv (deriv g)) := by
    have h' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg.contDiff).2
    exact (contDiff_infty_iff_deriv.mp h').2.continuous
  let M0 : ℝ := ∫ u : ℝ, ‖g u‖
  have hM0nn : 0 ≤ M0 := integral_nonneg (fun u => norm_nonneg _)
  have hInt0 : Integrable (fun u : ℝ => ‖g u‖) := hg.integrable.norm
  let M2 : ℝ := ∫ u : ℝ, ‖deriv (deriv g) u‖
  have hM2nn : 0 ≤ M2 := integral_nonneg (fun u => norm_nonneg _)
  have hInt2 : Integrable (fun u : ℝ => ‖deriv (deriv g) u‖) :=
    (hcont2.integrable_of_hasCompactSupport hcs2).norm
  obtain ⟨R2, hR20, hR2⟩ := WeilZeroConv.exists_support_radius_complex
    (fun u : ℝ => ((deriv (deriv g) u : ℝ) : ℂ)) (WeilZeroConv.hasCompactSupport_ofReal_comp hcs2)
  have hR2' : ∀ u : ℝ, R2 < |u| → deriv (deriv g) u = 0 := by
    intro u hu
    have := hR2 u hu
    exact_mod_cast this
  let M : ℝ := |b - 1 / 2|
  have hMnn : 0 ≤ M := abs_nonneg _
  let E0 : ℝ := Real.exp (M * R)
  let E2 : ℝ := Real.exp (M * R2)
  have hE0nn : 0 ≤ E0 := (Real.exp_pos _).le
  have hE2nn : 0 ≤ E2 := (Real.exp_pos _).le
  let C0 : ℝ := E0 * M0
  let C2 : ℝ := E2 * M2
  have hC0nn : 0 ≤ C0 := mul_nonneg hE0nn hM0nn
  have hC2nn : 0 ≤ C2 := mul_nonneg hE2nn hM2nn
  refine ⟨2 * max C0 C2, by positivity, fun s hs0 hs1 => ?_⟩
  have hMbound : |s.re - 1 / 2| ≤ M := by
    rw [abs_le]
    constructor
    · have hle : 1 / 2 - s.re ≤ b - 1 / 2 := by linarith
      have h1 : 0 ≤ b - 1 / 2 := by linarith
      have h2 : -(s.re - 1 / 2) ≤ 0 := by linarith
      have h3 : 0 ≤ |b - 1 / 2| := abs_nonneg _
      linarith
    · have h1 : 0 ≤ s.re - 1 / 2 := by linarith
      have h2 : s.re - 1 / 2 ≤ b - 1 / 2 := by linarith
      exact le_trans h2 (le_abs_self _)
  have hPhi_uniform : ‖Phi g s‖ ≤ C0 := by
    have h1 : ‖Phi g s‖ ≤ ∫ u : ℝ, ‖(g u : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ :=
      norm_integral_le_integral_norm _
    have h2 : ∀ u : ℝ, ‖(g u : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤ E0 * ‖g u‖ := by
      intro u
      rw [Complex.norm_mul, Complex.norm_exp, Complex.norm_real]
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, mul_zero, sub_zero]
      by_cases hg0 : g u = 0
      · simp [hg0]
      · have hu : |u| ≤ R := not_lt.mp (fun hgt => hg0 (hR u hgt))
        have hre : (s.re - 1 / 2) * u ≤ M * R := by
          have hprod : |(s.re - 1 / 2) * u| ≤ M * R := by
            rw [abs_mul]
            exact mul_le_mul hMbound hu (abs_nonneg _) hMnn
          exact le_trans (le_abs_self _) hprod
        have hexp : Real.exp ((s.re - 1 / 2) * u) ≤ E0 := by
          rw [show E0 = Real.exp (M * R) from rfl]
          exact Real.exp_le_exp.mpr hre
        have := mul_le_mul_of_nonneg_left hexp (norm_nonneg (g u))
        simpa [mul_comm] using this
    have h4 : ∫ u : ℝ, ‖(g u : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤
        ∫ u : ℝ, E0 * ‖g u‖ :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
        (hInt0.const_mul E0) (Eventually.of_forall h2)
    have h5 : ∫ u : ℝ, E0 * ‖g u‖ = C0 := by
      rw [integral_const_mul]
    linarith
  by_cases him : |s.im| ≤ 1
  · have h1 : 1 / (1 + s.im ^ 2) ≥ 1 / 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_abs s.im, abs_le.mp him]
    calc ‖Phi g s‖ ≤ C0 := hPhi_uniform
      _ ≤ 2 * max C0 C2 * (1 / 2) := by
          rw [show 2 * max C0 C2 * ((1 / 2 : ℝ)) = max C0 C2 by ring]
          exact le_max_left C0 C2
      _ ≤ 2 * max C0 C2 * (1 / (1 + s.im ^ 2)) := by
          apply mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * max C0 C2 / (1 + s.im ^ 2) := by ring
  · push_neg at him
    have hne : s - 1 / 2 ≠ 0 := by
      intro h
      have h2 : s.im = 0 := by
        have := congrArg Complex.im h
        simpa using this
      rw [h2] at him
      norm_num at him
    have h2ibp := WeilZeroConv.Phi_two_ibp g hg.contDiff hg.compact_support (s - 1 / 2) hne
    have hbound2 : ∀ u : ℝ,
        ‖((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤ E2 * ‖deriv (deriv g) u‖ := by
      intro u
      rw [Complex.norm_mul, Complex.norm_exp, Complex.norm_real]
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, mul_zero, sub_zero]
      by_cases hg0 : deriv (deriv g) u = 0
      · simp [hg0]
      · have hu : |u| ≤ R2 := not_lt.mp (fun hgt => hg0 (hR2' u hgt))
        have hre : (s.re - 1 / 2) * u ≤ M * R2 := by
          have hprod : |(s.re - 1 / 2) * u| ≤ M * R2 := by
            rw [abs_mul]
            exact mul_le_mul hMbound hu (abs_nonneg _) hMnn
          exact le_trans (le_abs_self _) hprod
        have hexp : Real.exp ((s.re - 1 / 2) * u) ≤ E2 := by
          rw [show E2 = Real.exp (M * R2) from rfl]
          exact Real.exp_le_exp.mpr hre
        have := mul_le_mul_of_nonneg_left hexp (norm_nonneg (deriv (deriv g) u))
        simpa [mul_comm] using this
    have hint_bound : Integrable (fun u : ℝ => E2 * ‖deriv (deriv g) u‖) := hInt2.const_mul E2
    have hnorm_int : ‖∫ u : ℝ, ((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤ C2 := by
      calc ‖∫ u : ℝ, ((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖
          ≤ ∫ u : ℝ, ‖((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, E2 * ‖deriv (deriv g) u‖ :=
            integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
              hint_bound (Eventually.of_forall hbound2)
        _ = C2 := by rw [integral_const_mul]
    have hPhi_norm : ‖Phi g s‖ ≤ C2 / ‖s - 1 / 2‖ ^ 2 := by
      unfold Phi
      rw [h2ibp, norm_mul, norm_inv, norm_pow]
      calc (‖s - 1 / 2‖ ^ 2)⁻¹ *
            ‖∫ u : ℝ, ((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖
          ≤ (‖s - 1 / 2‖ ^ 2)⁻¹ * C2 :=
            mul_le_mul_of_nonneg_left hnorm_int (by positivity)
        _ = C2 / ‖s - 1 / 2‖ ^ 2 := by field_simp
    have hnorm_sq : ‖s - 1 / 2‖ ^ 2 = (s.re - 1 / 2) ^ 2 + s.im ^ 2 := by
      have hre' : (s - 1 / 2).re = s.re - 1 / 2 := by simp
      have him' : (s - 1 / 2).im = s.im := by simp
      rw [Complex.sq_norm, Complex.normSq_apply, hre', him']
      ring
    have hsq_ge : s.im ^ 2 ≤ ‖s - 1 / 2‖ ^ 2 := by
      rw [hnorm_sq]; nlinarith [sq_nonneg (s.re - 1 / 2)]
    have himpos : 0 < s.im ^ 2 := by
      have hs2 : (1 : ℝ) ≤ s.im ^ 2 := by nlinarith [sq_abs s.im, abs_nonneg s.im]
      linarith
    have hstep : C2 / ‖s - 1 / 2‖ ^ 2 ≤ C2 / s.im ^ 2 :=
      div_le_div_of_nonneg_left hC2nn himpos hsq_ge
    have hstep2 : C2 / s.im ^ 2 ≤ 2 * max C0 C2 / (1 + s.im ^ 2) := by
      have hC2le : C2 ≤ max C0 C2 := le_max_right _ _
      have hs2 : (1 : ℝ) ≤ s.im ^ 2 := by
        nlinarith [sq_abs s.im, abs_nonneg s.im]
      have hmul : C2 * (1 + s.im ^ 2) ≤ 2 * max C0 C2 * s.im ^ 2 := by
        have h1 : 1 + s.im ^ 2 ≤ 2 * s.im ^ 2 := by linarith
        calc C2 * (1 + s.im ^ 2) ≤ C2 * (2 * s.im ^ 2) := by
              exact mul_le_mul_of_nonneg_left h1 hC2nn
          _ = 2 * C2 * s.im ^ 2 := by ring
          _ ≤ 2 * max C0 C2 * s.im ^ 2 := by
              have h2 : 2 * C2 * s.im ^ 2 ≤ 2 * max C0 C2 * s.im ^ 2 := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                linarith
              exact h2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith

end WeilCSM
