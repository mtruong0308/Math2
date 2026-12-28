import IntegratedReduction

/-!
# Conditional zero-free region from 3-4-1

We formalize the classical de la Vallée Poussin deduction: the 3-4-1 inequality together
with linear polylogarithmic bounds on `ζ'/ζ` on `Re s ≥ 1` (`HalfPlaneLogDerivLinear`)
and on the regular part of `-ζ'/ζ` at a zero (`LocalRegularLinear`) imply a zero-free
region `Re s > 1 - 1/(4 log Im s)`.

The two analytic hypotheses are the standard estimates one obtains from the Dirichlet
series / Hadamard factorization; they are isolated here as named propositions.
-/

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

set_option maxHeartbeats 800000

namespace WeilZeroFree

/-! ## The sharp pole bound at `s = 1` -/

/-- Near `s = 1`, `-ζ'/ζ(σ) - 1/(σ-1)` stays bounded.  Consequently there is `C₀ ≥ 0`
with `-ζ'/ζ(σ) ≤ 1/(σ-1) + C₀` for `1 < σ ≤ 2`. -/
lemma exists_re_neg_logDeriv_le_pole :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C0 := by
  -- continuity of `logDeriv zetaAtOneFactor` at `1`
  have hv : AnalyticAt ℂ ZetaLocal.zetaAtOneFactor 1 := ZetaLocal.analyticAt_zetaAtOneFactor
  have hvne : ZetaLocal.zetaAtOneFactor 1 ≠ 0 := by
    rw [ZetaLocal.zetaAtOneFactor_one]; norm_num
  have hderiv_cont : ContinuousAt (deriv ZetaLocal.zetaAtOneFactor) 1 := by
    have h := (hv.iterated_deriv 1).differentiableAt.continuousAt
    simpa [iteratedDeriv_one] using h
  have hlogderiv_cont : ContinuousAt (fun s : ℂ => logDeriv ZetaLocal.zetaAtOneFactor s) 1 := by
    unfold logDeriv
    exact hderiv_cont.div hv.continuousAt hvne
  obtain ⟨δ0, hδ0pos, hδ0⟩ := Metric.continuousAt_iff.mp hlogderiv_cont 1 (by norm_num)
  -- eventual formula near `1`
  have hEq := ZetaLocal.neg_logDeriv_zeta_eventuallyEq_one
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hEq
  obtain ⟨δ1, hδ1pos, hδ1⟩ := hEq
  let δ : ℝ := min δ0 δ1
  have hδpos : 0 < δ := lt_min hδ0pos hδ1pos
  let Cv : ℝ := ‖logDeriv ZetaLocal.zetaAtOneFactor 1‖ + 1
  have hCvnn : 0 ≤ Cv := by positivity
  have hcheb4 : 4 ≤ chebC := by
    unfold chebC
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  have hnum : 0 ≤ 8 * chebC - 1 := by linarith
  refine ⟨max Cv ((8 * chebC - 1) / (δ / 2)), ?_, fun σ hσ1 hσ2 => ?_⟩
  · exact le_trans hCvnn (le_max_left _ _)
  by_cases hsmall : σ - 1 < δ / 2
  · -- use the expansion at `1`
    have hdist : dist (σ : ℂ) (1 : ℂ) < δ := by
      rw [dist_eq_norm]
      have h1 : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have : σ - 1 < δ := by linarith [min_le_left δ0 δ1, min_le_right δ0 δ1]
      exact this
    have hne : (σ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hdist0 : dist (σ : ℂ) (1 : ℂ) < δ0 := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist1 : dist (σ : ℂ) (1 : ℂ) < δ1 := lt_of_lt_of_le hdist (min_le_right _ _)
    have heq := hδ1 (y := (σ : ℂ)) hdist1 (by simpa using hne)
    have hbound := hδ0 (x := (σ : ℂ)) hdist0
    have hbound' : ‖logDeriv ZetaLocal.zetaAtOneFactor (σ : ℂ)‖ ≤ Cv := by
      have htri : ‖logDeriv ZetaLocal.zetaAtOneFactor (σ : ℂ)‖
          ≤ ‖logDeriv ZetaLocal.zetaAtOneFactor (σ : ℂ) - logDeriv ZetaLocal.zetaAtOneFactor 1‖
            + ‖logDeriv ZetaLocal.zetaAtOneFactor 1‖ := by
        calc ‖logDeriv ZetaLocal.zetaAtOneFactor (σ : ℂ)‖
            = ‖(logDeriv ZetaLocal.zetaAtOneFactor (σ : ℂ) - logDeriv ZetaLocal.zetaAtOneFactor 1)
                + logDeriv ZetaLocal.zetaAtOneFactor 1‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [dist_eq_norm] at hbound
      have : ‖logDeriv ZetaLocal.zetaAtOneFactor (σ : ℂ) - logDeriv ZetaLocal.zetaAtOneFactor 1‖ < 1 := hbound
      dsimp [Cv]
      linarith
    have hunit : ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
    have hre : (-logDeriv riemannZeta (σ : ℂ)).re
        = (1 / (σ - 1)) - (logDeriv ZetaLocal.zetaAtOneFactor (σ : ℂ)).re := by
      have h := congrArg Complex.re heq
      rw [Complex.sub_re, hunit] at h
      have hone : ((1 : ℂ) / ((σ - 1 : ℝ) : ℂ)).re = 1 / (σ - 1) := by
        rw [Complex.div_ofReal_re]
        simp
      rw [hone] at h
      exact h
    have hre_ge : -Cv ≤ (logDeriv ZetaLocal.zetaAtOneFactor (σ : ℂ)).re := by
      have h1 : |(logDeriv ZetaLocal.zetaAtOneFactor (σ : ℂ)).re| ≤ Cv :=
        le_trans (Complex.abs_re_le_norm _) hbound'
      exact (abs_le.mp h1).1
    rw [hre]
    have h1le : Cv ≤ max Cv ((8 * chebC - 1) / (δ / 2)) := le_max_left _ _
    linarith
  · -- far from `1`: use the Chebyshev / Dirichlet-series bound
    push Not at hsmall
    have hσle2 : σ ≤ 2 := hσ2
    have hF := tsum_w_le hσ1 hσle2
    have hre : (-logDeriv riemannZeta (σ : ℂ)).re = ∑' n : ℕ, w σ n :=
      re_neg_logDeriv_eq_sum hσ1
    rw [hre]
    have hδ2 : 0 < δ / 2 := by positivity
    have hbound : (8 * chebC) / (σ - 1) ≤ 1 / (σ - 1) + max Cv ((8 * chebC - 1) / (δ / 2)) := by
      have hpos : 0 < σ - 1 := by linarith
      have h1 : (8 * chebC) / (σ - 1) = 1 / (σ - 1) + (8 * chebC - 1) / (σ - 1) := by
        field_simp [hpos.ne']; ring
      rw [h1]
      have h2 : (8 * chebC - 1) / (σ - 1) ≤ (8 * chebC - 1) / (δ / 2) := by
        apply div_le_div_of_nonneg_left hnum hδ2
        linarith
      have h3 : (8 * chebC - 1) / (δ / 2) ≤ max Cv ((8 * chebC - 1) / (δ / 2)) := le_max_right _ _
      linarith
    calc ∑' n : ℕ, w σ n ≤ 8 * chebC / (σ - 1) := hF
      _ ≤ 1 / (σ - 1) + max Cv ((8 * chebC - 1) / (δ / 2)) := hbound

/-- Multiplicity of a zero of `ζ` at `ρ ≠ 1` is positive. -/
lemma one_le_analyticOrderNatAt_of_zeta_eq_zero {ρ : ℂ} (hρne : ρ ≠ 1)
    (hz : riemannZeta ρ = 0) : 1 ≤ analyticOrderNatAt riemannZeta ρ := by
  obtain ⟨u, hu, hune, heq⟩ := ZetaLocal.riemannZeta_local_factor' hρne
  by_contra h
  have hm0 : analyticOrderNatAt riemannZeta ρ = 0 := by omega
  have hval : riemannZeta ρ = u ρ := by
    have h' := Filter.Eventually.self_of_nhds heq
    rw [h', hm0]
    simp
  exact hune (hval ▸ hz)

/-- **Linear half-plane bound**: `|ζ'/ζ(σ+it)| ≤ C log(2+|t|)` for `σ ≥ 1`, `|t| ≥ 2`. -/
def HalfPlaneLogDerivLinear : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, 1 ≤ σ → 2 ≤ |t| →
    ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.log (2 + |t|)

/-- **Linear regular-part bound at zeros**: at a nontrivial zero `ρ = β + i T`, the
regular part `-ζ'/ζ(s) + m/(s-ρ)` (with `m` the zero multiplicity) has real part at most
`C log(2+|T|)` on `Re s ≥ 1`. -/
def LocalRegularLinear : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → 2 ≤ |ρ.im| → ∀ σ : ℝ, 1 ≤ σ →
    (-logDeriv riemannZeta ((σ : ℂ) + (ρ.im : ℂ) * I)
      + (analyticOrderNatAt riemannZeta ρ : ℂ) /
          (((σ : ℂ) + (ρ.im : ℂ) * I) - ρ)).re
      ≤ C * Real.log (2 + |ρ.im|)

/-- **Conditional de la Vallée Poussin zero-free region** from 3-4-1 plus the two linear
polylogarithmic bounds. -/
theorem zero_free_region_of_linear_halfPlane_and_local
    (hHalf : HalfPlaneLogDerivLinear) (hLoc : LocalRegularLinear) :
    ∃ c : ℝ, 0 < c ∧ ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T : ℝ, T0 ≤ T → ∀ β : ℝ,
      1 - c / Real.log T ≤ β → β < 1 →
        riemannZeta ((β : ℂ) + (T : ℂ) * I) ≠ 0 := by
  obtain ⟨C0, hC0nn, hpole⟩ := exists_re_neg_logDeriv_le_pole
  obtain ⟨Ch, hChpos, hHalf'⟩ := hHalf
  obtain ⟨Cl, hClpos, hLoc'⟩ := hLoc
  let K : ℝ := 4 * Cl + 2 * Ch
  have hKnn : 0 ≤ K := by positivity
  let c : ℝ := 1 / (80 * (K + 1))
  have hcpos : 0 < c := by positivity
  let cL : ℝ := 2 * c
  have hcLpos : 0 < cL := by positivity
  let A : ℝ := 4 * cL
  have hApos : 0 < A := by positivity
  have hkey : 4 / (5 * cL) - (3 / A + K) = K + 2 := by
    dsimp [A, cL, c]
    field_simp
    ring
  refine ⟨c, hcpos, ?_⟩
  -- eventual large-T conditions
  have hL : Tendsto (fun T : ℝ => Real.log (2 + T)) atTop atTop := by
    have hlin : Tendsto (fun T : ℝ => 2 + T) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop 2 tendsto_id
    exact Real.tendsto_log_atTop.comp hlin
  have hev : ∀ᶠ T : ℝ in atTop,
      2 ≤ T ∧ 1 ≤ Real.log (2 + T) ∧ A ≤ Real.log (2 + T) ∧
      3 * C0 < (K + 2) * Real.log (2 + T) := by
    have h1 : ∀ᶠ T : ℝ in atTop, 2 ≤ T := eventually_ge_atTop 2
    have h2 : ∀ᶠ T : ℝ in atTop, 1 ≤ Real.log (2 + T) :=
      (tendsto_atTop.mp hL) 1
    have h3 : ∀ᶠ T : ℝ in atTop, A ≤ Real.log (2 + T) :=
      (tendsto_atTop.mp hL) A
    have hK2 : 0 < K + 2 := by linarith
    have h4 : ∀ᶠ T : ℝ in atTop, 3 * C0 / (K + 2) + 1 ≤ Real.log (2 + T) :=
      (tendsto_atTop.mp hL) (3 * C0 / (K + 2) + 1)
    filter_upwards [h1, h2, h3, h4] with T h1 h2 h3 h4
    refine ⟨h1, h2, h3, ?_⟩
    have h4' : 3 * C0 / (K + 2) < Real.log (2 + T) := by linarith
    rw [div_lt_iff₀ hK2] at h4'
    linarith
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T0, hT0⟩ := hev
  refine ⟨max T0 2, le_max_right _ _, fun T hT β hβ hβlt hζ => ?_⟩
  have hTbig : T0 ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hT2, hL1, hLA, hLC0⟩ := hT0 T hTbig
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog2T : Real.log T ≤ Real.log (2 + T) :=
    Real.log_le_log (by linarith) (by linarith)
  set L : ℝ := Real.log (2 + T) with hLdef
  have hLpos : 0 < L := by linarith
  -- `β` is a nontrivial zero
  have hβpos : 0 < β := by
    have hc_le : c ≤ 1 / 80 := by
      dsimp [c]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hlogT_half : (1 / 2 : ℝ) ≤ Real.log T := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT2
      linarith [Real.log_two_gt_d9]
    have hcdiv : c / Real.log T ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogT]
      nlinarith
    linarith
  have hρN : WeilEF.NontrivialZero ((β : ℂ) + (T : ℂ) * I) := by
    refine ZetaZeroStructure.nontrivialZero_iff.mpr ⟨hζ, ?_, ?_⟩
    · simpa using hβpos
    · simpa using hβlt
  have him : (((β : ℂ) + (T : ℂ) * I)).im = T := by simp
  -- σ = 1 + A/L
  set σ : ℝ := 1 + A / L with hσdef
  have hσ1 : 1 < σ := by
    have : 0 < A / L := by positivity
    linarith
  have hσle2 : σ ≤ 2 := by
    have hAL : A / L ≤ 1 := by
      rw [div_le_one hLpos]; exact hLA
    linarith
  -- 3-4-1
  have h341 := three_four_one (σ := σ) (t := T) hσ1
  rw [re_three_linear] at h341
  -- pole bound `F(σ) ≤ L/A + C0`
  have hFσ : (-logDeriv riemannZeta (σ : ℂ)).re ≤ L / A + C0 := by
    have hp := hpole σ hσ1 hσle2
    have hσm1 : σ - 1 = A / L := by rw [hσdef]; ring
    rw [hσm1] at hp
    have hdiv : 1 / (A / L) = L / A := by field_simp
    rwa [hdiv] at hp
  -- half-plane bound at `2T`
  have hF2 : (-logDeriv riemannZeta ((σ : ℂ) + ((2 * T : ℝ) : ℂ) * I)).re
      ≤ 2 * Ch * L := by
    have hnorm := hHalf' σ (2 * T) (le_of_lt hσ1) (by
      rw [abs_of_pos (by linarith)]; linarith)
    have hre : (-logDeriv riemannZeta ((σ : ℂ) + ((2 * T : ℝ) : ℂ) * I)).re
        ≤ ‖logDeriv riemannZeta ((σ : ℂ) + ((2 * T : ℝ) : ℂ) * I)‖ := by
      rw [Complex.neg_re]
      exact le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
    have habs : |2 * T| = 2 * T := abs_of_pos (by linarith)
    rw [habs] at hnorm
    refine le_trans hre (le_trans hnorm ?_)
    have hlogle : Real.log (2 + 2 * T) ≤ 2 * L := by
      have hle : 2 + 2 * T ≤ (2 + T) ^ 2 := by nlinarith
      calc Real.log (2 + 2 * T) ≤ Real.log ((2 + T) ^ 2) :=
            Real.log_le_log (by linarith) hle
        _ = 2 * Real.log (2 + T) := by rw [Real.log_pow]; norm_num
    have hmul : Ch * Real.log (2 + 2 * T) ≤ Ch * (2 * L) :=
      mul_le_mul_of_nonneg_left hlogle (le_of_lt hChpos)
    linarith
  -- local regular-part bound at ρ
  set ρ : ℂ := (β : ℂ) + (T : ℂ) * I with hρdef
  have hρim : ρ.im = T := by simp [hρdef]
  have hLocBound := hLoc' ρ hρN (by rw [hρim, abs_of_pos hTpos]; exact hT2) σ (le_of_lt hσ1)
  have hs_eq : (σ : ℂ) + (ρ.im : ℂ) * I = (σ : ℂ) + (T : ℂ) * I := by rw [hρim]
  have hdiff : ((σ : ℂ) + (T : ℂ) * I) - ρ = ((σ - β : ℝ) : ℂ) := by
    rw [hρdef]; push_cast; ring
  have hσβpos : 0 < σ - β := by linarith
  -- rewrite the local bound in terms of `m/(σ-β)`
  have hm : 1 ≤ analyticOrderNatAt riemannZeta ρ := by
    exact one_le_analyticOrderNatAt_of_zeta_eq_zero (by
      rw [hρdef]; intro h; have := congrArg Complex.im h; simp at this; linarith) hρN.zeta_eq_zero
  have hm_pos : (0 : ℝ) < (analyticOrderNatAt riemannZeta ρ : ℝ) := by exact_mod_cast hm
  have hlocal_re : (-logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re
      ≤ -((analyticOrderNatAt riemannZeta ρ : ℝ) / (σ - β)) + Cl * L := by
    have hloc' : (-logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)
        + (analyticOrderNatAt riemannZeta ρ : ℂ) /
          (((σ : ℂ) + (T : ℂ) * I) - ρ)).re ≤ Cl * Real.log (2 + |ρ.im|) := by
      have h := hLocBound
      rwa [hs_eq] at h
    have hre_add : (-logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)
        + (analyticOrderNatAt riemannZeta ρ : ℂ) /
          (((σ : ℂ) + (T : ℂ) * I) - ρ)).re
        = (-logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re
          + (analyticOrderNatAt riemannZeta ρ : ℝ) / (σ - β) := by
      rw [Complex.add_re, hdiff]
      congr 1
      rw [Complex.div_ofReal_re]
      simp
    rw [hre_add, hρim, abs_of_pos hTpos] at hloc'
    linarith
  -- combine
  have hsum_le : 3 * L / A + 4 * Cl * L + 2 * Ch * L + 3 * C0
      < 4 * L / (5 * cL) := by
    have h1 : 3 / A + K = 4 / (5 * cL) - (K + 2) := by
      linarith [hkey]
    have h2 : (3 / A + K) * L + 3 * C0 < (4 / (5 * cL)) * L := by
      nlinarith [h1, hLpos, hLC0]
    have h3 : (3 / A + K) * L + 3 * C0
        = 3 * L / A + 4 * Cl * L + 2 * Ch * L + 3 * C0 := by
      dsimp [K]; ring
    have h4 : (4 / (5 * cL)) * L = 4 * L / (5 * cL) := by ring
    linarith
  have hLHS : 4 * L / (5 * cL)
      ≤ 4 * ((analyticOrderNatAt riemannZeta ρ : ℝ) / (σ - β)) := by
    have hσβ : σ - β ≤ 5 * cL / L := by
      have hβge : 1 - c / Real.log T ≤ β := hβ
      have hLle : L ≤ 2 * Real.log T := by
        have hle : 2 + T ≤ T ^ 2 := by nlinarith [hT2]
        have h := Real.log_le_log (by linarith : (0 : ℝ) < 2 + T) hle
        rw [Real.log_pow] at h
        rw [hLdef]
        norm_num at h ⊢
        exact h
      have hcL_le : c / Real.log T ≤ cL / L := by
        dsimp [cL]
        rw [div_le_div_iff₀ hlogT hLpos]
        nlinarith [hcpos, hLle]
      have hσβeq : σ - β = A / L + (1 - β) := by rw [hσdef]; ring
      rw [hσβeq]
      have : 1 - β ≤ cL / L := by linarith
      have hAL : A / L = 4 * cL / L := by dsimp [A]
      rw [hAL]
      have hsum : 4 * cL / L + (1 - β) ≤ 5 * cL / L := by
        have h1 := add_le_add_left this (4 * cL / L)
        have h2 : 4 * cL / L + cL / L = 5 * cL / L := by ring
        linarith
      exact hsum
    calc 4 * L / (5 * cL) = 4 / (5 * cL / L) := by field_simp
      _ ≤ 4 / (σ - β) := by
          apply div_le_div_of_nonneg_left (by norm_num) hσβpos hσβ
      _ = 4 * (1 / (σ - β)) := by ring
      _ ≤ 4 * ((analyticOrderNatAt riemannZeta ρ : ℝ) / (σ - β)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hm1 : (1 : ℝ) ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := by exact_mod_cast hm
          exact div_le_div_of_nonneg_right hm1 (le_of_lt hσβpos)
  -- 3-4-1 lower/upper contradiction
  have hbig : 4 * ((analyticOrderNatAt riemannZeta ρ : ℝ) / (σ - β))
      ≤ 3 * (L / A + C0) + 4 * Cl * L + 2 * Ch * L := by
    have hF1 := hlocal_re
    have hbound : 3 * (-logDeriv riemannZeta (σ : ℂ)).re
        + 4 * (-logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re
        + (-logDeriv riemannZeta ((σ : ℂ) + ((2 * T : ℝ) : ℂ) * I)).re
        ≤ 3 * (L / A + C0)
          + 4 * (-((analyticOrderNatAt riemannZeta ρ : ℝ) / (σ - β)) + Cl * L)
          + 2 * Ch * L := by linarith
    linarith
  have hY : 3 * (L / A + C0) + 4 * Cl * L + 2 * Ch * L
      = 3 * L / A + 4 * Cl * L + 2 * Ch * L + 3 * C0 := by ring
  linarith

end WeilZeroFree
