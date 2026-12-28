import MainTheorems
import HeightReduction
import FourierDecay
import BoundaryFromM8

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators Interval

open Classical

namespace GoodHeightReduction

open WeilEF WeilContour WeilCritLineRe WeilHeight

/-- A height `T > 0` is good if every nontrivial zero has distance at least `1 / T^2`
from the horizontal line `Im s = T`. -/
def GoodHeight (T : ℝ) : Prop :=
  ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → 1 / T ^ 2 ≤ |ρ.im - T|

/-- Good heights are automatically non-exceptional: no nontrivial zero has ordinate `T`. -/
lemma goodHeight_not_exceptional {T : ℝ} (hT : 0 < T) (h : GoodHeight T) :
    ¬ WeilHeight.ExceptionalHeight T := by
  rintro ⟨ρ, hρ, hγ⟩
  have hpos : 0 < 1 / T ^ 2 := by positivity
  rcases (abs_eq hT.le).mp hγ with hγ' | hγ'
  · have hdist := h ρ hρ
    rw [hγ', sub_self, abs_zero] at hdist
    linarith
  · have hρ' : WeilEF.NontrivialZero (starRingEnd ℂ ρ) := hρ.conj
    have him' : (starRingEnd ℂ ρ).im = T := by simp [hγ']
    have hdist := h (starRingEnd ℂ ρ) hρ'
    rw [him', sub_self, abs_zero] at hdist
    linarith

/-- Density of good heights: every interval `[T, T + δ]` (`T` large) contains a good
height.  This uses only the unconditional Riemann–von Mangoldt bound. -/
lemma exists_goodHeight_interval (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + δ ∧ GoodHeight T' := by
  obtain ⟨Cz, hCzpos, hZC⟩ := WeilCritLineRe.zeroCountingBound_unconditional
  have hg := WeilHeight.tendsto_poly_log_div_quad
  have hlim : Tendsto (fun T : ℝ => 8 * Cz * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)))
      atTop (𝓝 0) := by
    simpa using hg.const_mul (8 * Cz)
  have hev : ∀ᶠ T : ℝ in atTop,
      4 ≤ T ∧ 2 * δ + 6 ≤ T ∧
      8 * Cz * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) < δ := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (2 * δ + 6),
      hlim.eventually (gt_mem_nhds hδ)] with T h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [hev] with T hT
  obtain ⟨hT4, hTδ, hsmall⟩ := hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hTδpos : (0 : ℝ) < T + δ := by linarith
  have hcard : ((WeilEF.zeroSet (T + δ + 3)).card : ℝ) ≤
      Cz * (T + δ + 3) * Real.log (T + δ + 3) := hZC (T + δ + 3) (by linarith)
  set S : Finset ℂ := WeilEF.zeroSet (T + δ + 3) with hSdef
  set U : Set ℝ := ⋃ ρ ∈ S, Set.Ioo (|ρ.im| - 1 / T ^ 2) (|ρ.im| + 1 / T ^ 2) with hUdef
  have hmeasU : volume U ≤
      ∑ ρ ∈ S, volume (Set.Ioo (|ρ.im| - 1 / T ^ 2) (|ρ.im| + 1 / T ^ 2)) := by
    rw [hUdef]
    exact measure_biUnion_finset_le S (fun ρ => Set.Ioo (|ρ.im| - 1 / T ^ 2) (|ρ.im| + 1 / T ^ 2))
  have hsumvol : ∑ ρ ∈ S, volume (Set.Ioo (|ρ.im| - 1 / T ^ 2) (|ρ.im| + 1 / T ^ 2)) =
      (S.card : ENNReal) * ENNReal.ofReal (2 / T ^ 2) := by
    have hterm : ∀ ρ ∈ S, volume (Set.Ioo (|ρ.im| - 1 / T ^ 2) (|ρ.im| + 1 / T ^ 2)) =
        ENNReal.ofReal (2 / T ^ 2) := by
      intro ρ hρ
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard_lt : (S.card : ℝ) * (2 / T ^ 2) < δ := by
    have h2 : (S.card : ℝ) * (2 / T ^ 2) ≤
        Cz * (T + δ + 3) * Real.log (T + δ + 3) * (2 / T ^ 2) := by
      apply mul_le_mul_of_nonneg_right hcard (by positivity)
    have h3 : Cz * (T + δ + 3) * Real.log (T + δ + 3) * (2 / T ^ 2) ≤
        8 * Cz * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) := by
      have hlog1 : Real.log (T + δ + 3) ≤ 2 * Real.log (T + 3) := by
        have hle : T + δ + 3 ≤ 2 * (T + 3) := by linarith
        have h1 : Real.log (T + δ + 3) ≤ Real.log (2 * (T + 3)) :=
          Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by norm_num) (by positivity)] at h1
        have h2 : Real.log 2 ≤ Real.log (T + 3) := by
          apply Real.log_le_log (by norm_num)
          linarith
        linarith
      have hTδ3 : T + δ + 3 ≤ 2 * T := by linarith
      have hnum : Cz * (T + δ + 3) * Real.log (T + δ + 3) ≤
          Cz * (2 * T) * (2 * Real.log (T + 3)) := by
        apply mul_le_mul _ hlog1 (Real.log_nonneg (by linarith)) (by positivity)
        exact mul_le_mul_of_nonneg_left hTδ3 hCzpos.le
      have h2 : Cz * (T + δ + 3) * Real.log (T + δ + 3) * (2 / T ^ 2) ≤
          8 * Cz * Real.log (T + 3) / T := by
        calc Cz * (T + δ + 3) * Real.log (T + δ + 3) * (2 / T ^ 2)
            ≤ (Cz * (2 * T) * (2 * Real.log (T + 3))) * (2 / T ^ 2) := by
              apply mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = 8 * Cz * Real.log (T + 3) / T := by
              field_simp [ne_of_gt hTpos]
              ring
      have hrat : Real.log (T + 3) / T ≤ (T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2) := by
        have hdenpos : 0 < 1 + (T - 2) ^ 2 := by positivity
        rw [div_le_div_iff₀ hTpos hdenpos]
        have hlognn : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
        have hle : 1 + (T - 2) ^ 2 ≤ T * (T + 3) := by nlinarith
        have hm := mul_le_mul_of_nonneg_right hle hlognn
        calc Real.log (T + 3) * (1 + (T - 2) ^ 2)
            ≤ Real.log (T + 3) * (T * (T + 3)) := by
                simpa [mul_comm, mul_left_comm, mul_assoc] using hm
          _ = (T + 3) * Real.log (T + 3) * T := by ring
      have h4 : 8 * Cz * Real.log (T + 3) / T ≤
          8 * Cz * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) := by
        calc 8 * Cz * Real.log (T + 3) / T = 8 * Cz * (Real.log (T + 3) / T) := by ring
          _ ≤ 8 * Cz * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) := by
              apply mul_le_mul_of_nonneg_left hrat (by positivity)
      linarith
    linarith
  have hmeas_lt : volume U < volume (Set.Icc T (T + δ)) := by
    rw [Real.volume_Icc, show T + δ - T = δ by ring]
    refine lt_of_le_of_lt hmeasU ?_
    rw [hsumvol]
    have hcast : ((S.card : ENNReal) * ENNReal.ofReal (2 / T ^ 2)) =
        ENNReal.ofReal ((S.card : ℝ) * (2 / T ^ 2)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    rw [hcast]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hcard_lt
  have hnotcover : ¬ (Set.Icc T (T + δ) ⊆ U) := by
    intro hsub
    have hle : volume (Set.Icc T (T + δ)) ≤ volume U := measure_mono hsub
    exact (not_lt_of_ge hle) hmeas_lt
  rw [Set.not_subset] at hnotcover
  obtain ⟨x, hxIcc, hxU⟩ := hnotcover
  refine ⟨x, hxIcc.1, hxIcc.2, fun ρ hρ => ?_⟩
  have hxT : T ≤ x := hxIcc.1
  have hxpos : 0 < x := by linarith
  have hxinv : 1 / x ^ 2 ≤ 1 / T ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  by_cases hmem : ρ ∈ S
  · have hxnot : x ∉ Set.Ioo (|ρ.im| - 1 / T ^ 2) (|ρ.im| + 1 / T ^ 2) := by
      intro hx
      exact hxU (Set.mem_biUnion hmem hx)
    have habs : 1 / T ^ 2 ≤ |ρ.im - x| := by
      rw [Set.mem_Ioo, not_and_or] at hxnot
      rcases hxnot with hle | hge
      · push Not at hle
        have h1 : |ρ.im| - x ≥ 1 / T ^ 2 := by linarith
        have h2 : |ρ.im| - x ≤ |ρ.im - x| := by
          have h := abs_sub_abs_le_abs_sub ρ.im x
          rw [abs_of_pos hxpos] at h
          have h' : |ρ.im| - x ≤ |(|ρ.im| - x)| := le_abs_self _
          linarith
        linarith
      · push Not at hge
        have h1 : x - |ρ.im| ≥ 1 / T ^ 2 := by linarith
        have h2 : x - |ρ.im| ≤ |ρ.im - x| := by
          have h := abs_sub_abs_le_abs_sub x ρ.im
          rw [abs_of_pos hxpos, abs_sub_comm] at h
          have h' : x - |ρ.im| ≤ |(x - |ρ.im|)| := le_abs_self _
          have h'' : |(x - |ρ.im|)| = |(|x| - |ρ.im|)| := by rw [abs_of_pos hxpos]
          linarith
        linarith
    linarith
  · have hnorm : T + δ + 3 < ‖ρ‖ := by
      by_contra hle
      push Not at hle
      exact hmem (by
        rw [hSdef, WeilEF.mem_zeroSet]
        exact ⟨Metric.mem_closedBall.mpr (by simpa using hle), hρ⟩)
    have hre : |ρ.re| < 1 := by
      rw [abs_lt]
      constructor
      · linarith [ZetaZeroStructure.NontrivialZero.re_pos hρ]
      · linarith [ZetaZeroStructure.NontrivialZero.re_lt_one hρ]
    have him : T + δ + 2 < |ρ.im| := by
      have h1 : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
        calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ρ.re| + |ρ.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
      linarith
    have h1 : |ρ.im - x| ≥ 2 := by
      have h2 : |ρ.im - x| ≥ |ρ.im| - x := by
        have h := abs_sub_abs_le_abs_sub ρ.im x
        rw [abs_of_pos hxpos] at h
        have h' : |ρ.im| - x ≤ |(|ρ.im| - x)| := le_abs_self _
        linarith
      have hxle : x ≤ T + δ := hxIcc.2
      linarith
    have h2 : 1 / x ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hxpos]
    linarith


/-- The corrected good-height polynomial bound for `ζ'/ζ` on the strip `1/2 ≤ Re s ≤ c`. -/
def GoodHeightBound : Prop :=
  ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, ∀ T : ℝ, 2 ≤ T → GoodHeight T →
    ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ C * T ^ A

/-- Horizontal integral bound with decay of arbitrary order for `Φ_g`. -/
lemma norm_horizontal_integral_le_pow {g : ℝ → ℝ} (hg : EvenRealTest g)
    {a b D Y Cg : ℝ} {n : ℕ} (hab : a ≤ b) (hD : 0 ≤ D) (hCg : 0 ≤ Cg)
    (hPhi : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Phi g s‖ ≤ Cg / (1 + |s.im|) ^ n)
    (hlog : ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖logDeriv riemannZeta ((σ : ℂ) + (Y : ℂ) * Complex.I)‖ ≤ D) :
    ‖∫ x in a..b,
      (-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * Complex.I)) *
        Phi g ((x : ℂ) + (Y : ℂ) * Complex.I)‖
      ≤ (b - a) * D * Cg / (1 + |Y|) ^ n := by
  have hden : 0 < (1 + |Y|) ^ n := by positivity
  have hbound : ∀ x ∈ Set.uIoc a b,
      ‖(-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * Complex.I)) *
        Phi g ((x : ℂ) + (Y : ℂ) * Complex.I)‖ ≤ D * Cg / (1 + |Y|) ^ n := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hxI : a ≤ x ∧ x ≤ b := ⟨le_of_lt hx.1, hx.2⟩
    have him : (((x : ℂ) + (Y : ℂ) * Complex.I).im) = Y := by simp
    have hre : (((x : ℂ) + (Y : ℂ) * Complex.I).re) = x := by simp
    calc ‖(-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + (Y : ℂ) * Complex.I)‖
        = ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * Complex.I)‖ *
            ‖Phi g ((x : ℂ) + (Y : ℂ) * Complex.I)‖ := by rw [norm_mul, norm_neg]
      _ ≤ D * (Cg / (1 + |Y|) ^ n) := by
          apply mul_le_mul
          · exact hlog x hxI.1 hxI.2
          · have := hPhi ((x : ℂ) + (Y : ℂ) * Complex.I) (by simpa [hre] using hxI.1)
              (by simpa [hre] using hxI.2)
            simpa [him] using this
          · exact norm_nonneg _
          · exact hD
      _ = D * Cg / (1 + |Y|) ^ n := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have habs : |b - a| = b - a := abs_of_nonneg (by linarith)
  rw [habs] at h
  calc ‖∫ x in a..b,
        (-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + (Y : ℂ) * Complex.I)‖
      ≤ (D * Cg / (1 + |Y|) ^ n) * (b - a) := h
    _ = (b - a) * D * Cg / (1 + |Y|) ^ n := by ring

/-- Quantitative horizontal correction bound at good heights: `O(T⁻³)`. -/
lemma goodHeight_hcorr_bound {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (hG : GoodHeightBound) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 2 ≤ T → GoodHeight T →
      ‖WeilCritLineRe.hcorrHalf g c T‖ ≤ M / (1 + T) ^ 3 := by
  obtain ⟨C, hC, A, hbound⟩ := hG c hc
  set n : ℕ := Nat.ceil A + 3 with hn
  obtain ⟨Cg, hCg, hPhi⟩ := WeilFourier.exists_Phi_decay_strip_pow (g := g) hg (1 / 2 : ℝ) c n
  refine ⟨2 * (c - 1 / 2) * C * Cg, ?_, fun T hT hgood => ?_⟩
  · have : 0 ≤ c - 1 / 2 := by linarith
    positivity
  have hTpos : 0 < T := by linarith
  have hTA : 0 ≤ T ^ A := Real.rpow_nonneg (by linarith) A
  have hbound_plus := norm_horizontal_integral_le_pow (g := g) hg (a := 1 / 2) (b := c) (D := C * T ^ A)
    (Y := T) (Cg := Cg) (n := n) (by linarith) (mul_nonneg hC hTA) hCg
    (fun s hs1 hs2 => hPhi s hs1 hs2)
    (fun σ hσ1 hσ2 => (hbound T hT hgood σ hσ1 hσ2).1)
  have hbound_minus := norm_horizontal_integral_le_pow (g := g) hg (a := 1 / 2) (b := c) (D := C * T ^ A)
    (Y := -T) (Cg := Cg) (n := n) (by linarith) (mul_nonneg hC hTA) hCg
    (fun s hs1 hs2 => hPhi s hs1 hs2)
    (fun σ hσ1 hσ2 => by
      have := (hbound T hT hgood σ hσ1 hσ2).2
      simpa using this)
  have hsum : ‖(∫ x in (1 / 2 : ℝ)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (1 / 2 : ℝ)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + (T : ℂ) * Complex.I))‖
      ≤ ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + |-T|) ^ n) +
        ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + |T|) ^ n) :=
    le_trans (norm_sub_le _ _) (add_le_add hbound_minus hbound_plus)
  have hcoef : ‖(1 / (2 * (Real.pi : ℂ) * I))‖ ≤ 1 := by
    have hnorm : ‖(1 / (2 * (Real.pi : ℂ) * I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_pos Real.pi_pos]
    rw [hnorm, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hTAle : T ^ A ≤ (1 + T) ^ n := by
    have hexp : A ≤ (n : ℝ) := by
      have hceil : A ≤ Nat.ceil A := Nat.le_ceil A
      have hn' : (n : ℝ) = (Nat.ceil A : ℝ) + 3 := by rw [hn]; push_cast; ring
      linarith
    have h1 : T ^ A ≤ T ^ (n : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    rw [Real.rpow_natCast] at h1
    have h2 : T ^ n ≤ (1 + T) ^ n := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    linarith
  have habsT : |-T| = T := by rw [abs_neg, abs_of_pos hTpos]
  calc ‖WeilCritLineRe.hcorrHalf g c T‖
      = ‖(1 / (2 * (Real.pi : ℂ) * I))‖ *
          ‖(∫ x in (1 / 2 : ℝ)..c,
              (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) *
                Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
            (∫ x in (1 / 2 : ℝ)..c,
              (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
                Phi g ((x : ℂ) + (T : ℂ) * Complex.I))‖ := by
          simp only [WeilCritLineRe.hcorrHalf, WeilCritLineRe.hcorrAt, norm_mul]
      _ ≤ 1 * (((c - 1 / 2) * (C * T ^ A) * Cg / (1 + |-T|) ^ n) +
              ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + |T|) ^ n)) :=
          mul_le_mul hcoef hsum (norm_nonneg _) zero_le_one
      _ = 2 * (c - 1 / 2) * C * Cg * (T ^ A / (1 + T) ^ n) := by
          rw [habsT, abs_of_pos hTpos]
          ring
      _ ≤ 2 * (c - 1 / 2) * C * Cg * (1 / (1 + T) ^ 3) := by
          have hMnn : 0 ≤ 2 * (c - 1 / 2) * C * Cg := by
            have : 0 ≤ c - 1 / 2 := by linarith
            positivity
          apply mul_le_mul_of_nonneg_left _ hMnn
          have hdenpos : 0 < (1 + T) ^ n := by positivity
          have hTAle' : T ^ A ≤ (1 + T) ^ Nat.ceil A := by
            have h1 : T ^ A ≤ T ^ ((Nat.ceil A : ℕ) : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
            rw [Real.rpow_natCast] at h1
            have h2 : T ^ Nat.ceil A ≤ (1 + T) ^ Nat.ceil A :=
              pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ T) (by linarith : T ≤ 1 + T) (Nat.ceil A)
            linarith
          have hratio : T ^ A / (1 + T) ^ n ≤ 1 / (1 + T) ^ 3 := by
            rw [hn]
            have hden' : 0 < (1 + T) ^ (Nat.ceil A + 3) := by positivity
            have hden3' : 0 < (1 + T) ^ 3 := by positivity
            rw [div_le_div_iff₀ hden' hden3']
            have hpow : (1 + T) ^ (Nat.ceil A + 3) =
                (1 + T) ^ Nat.ceil A * (1 + T) ^ 3 := by rw [pow_add]
            rw [hpow]
            have hm := mul_le_mul_of_nonneg_right hTAle' (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + T) 3)
            simpa using hm
          exact hratio
      _ = 2 * (c - 1 / 2) * C * Cg / (1 + T) ^ 3 := by ring

/-- Fixed-height identity: at a non-exceptional height the multiplicity-corrected
contour-shift error is minus the horizontal correction. -/
lemma contourErrMult_eq_neg_hcorr {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    {T : ℝ} (hT : 0 < T) (hTgood : ¬ WeilHeight.ExceptionalHeight T) :
    (WeilHeight.contourErrMult g c T).re = -(WeilCritLineRe.hcorrHalf g c T).re := by
  have hB : WeilCritLineRe.CriticalLineBoundaryLimit :=
    WeilCritLineRe.criticalLineBoundaryLimit_proved
  set S := stripSet T
  set A := S.filter (fun ρ : ℂ => 1 / 2 < ρ.re)
  set C := S.filter (fun ρ : ℂ => ρ.re = 1 / 2)
  obtain ⟨δ, hδpos, hδ⟩ := exists_gap_stripSet T
  let δ' : ℝ := min δ (1 / 2)
  have hδ'pos : 0 < δ' := lt_min hδpos (by norm_num)
  have hpw : ∀ ε : ℝ, 0 < ε → ε < δ' →
      (lineIntegralTrunc g c T).re - (lineIntegralTrunc g (1 / 2 + ε) T).re =
        (Phi g 1).re - (∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
          - (hcorrAt g (1 / 2 + ε) c T).re := by
    intro ε hε0 hεδ'
    have hε1 : ε < 1 / 2 := lt_of_lt_of_le hεδ' (min_le_right _ _)
    have hεδ : ∀ ρ ∈ stripSet T, 1 / 2 < ρ.re → 1 / 2 + ε < ρ.re := by
      intro ρ hρ hgt
      have h := hδ ρ hρ hgt
      have hle : ε < δ := lt_of_lt_of_le hεδ' (min_le_left _ _)
      linarith
    have hbound : ∀ ρ ∈ RectTest.closedRect (1 / 2 + ε) c T,
        (ρ.re = 1 / 2 + ε ∨ ρ.re = c ∨ ρ.im = -T ∨ ρ.im = T) → riemannZeta ρ ≠ 0 :=
      fun ρ hρ hb => zeta_ne_zero_closedRect_boundary hc hT hTgood hε0 hε1 hεδ hρ hb
    have hrect := WeilContourShift.contour_identity_rect (g := g) hg
      (a := 1 / 2 + ε) (b := c) (T := T) (by linarith) (by linarith) hc hT hbound
    have hsum : (∑ ρ ∈ WeilContourShift.rectZeros (1 / 2 + ε) c T,
        ((WeilContourShift.zeroMult ρ : ℕ) : ℂ) * Phi g ρ) =
        ∑ ρ ∈ A, zeroMult ρ * Phi g ρ := by
      rw [rectZeros_eq_gtZeros hc hT hTgood hε0 hε1 hεδ]
      refine Finset.sum_congr rfl ?_
      intro ρ hρ
      simp [WeilContourShift.zeroMult, zeroMult]
    rw [hsum] at hrect
    have hre := congrArg Complex.re hrect
    simpa only [hcorrAt, Complex.sub_re, Complex.ofReal_re] using hre
  have hshift : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) + ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (1 / 2 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun ε : ℝ => (1 / 2 : ℝ) + ε) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show (1 / 2 : ℝ) < 1 / 2 + ε
      linarith [show (0 : ℝ) < ε from hε]
  have hBlim := hB g hg T hT hTgood
  have hcorrlim := (tendsto_hcorrAt hg hc hT hTgood).comp hshift
  have hcorrRe : Tendsto (fun ε : ℝ => (hcorrAt g (1 / 2 + ε) c T).re)
      (𝓝[>] (0 : ℝ)) (𝓝 ((hcorrHalf g c T).re)) :=
    (Complex.continuous_re.tendsto _).comp hcorrlim
  have hLHS : Tendsto (fun ε : ℝ =>
      (lineIntegralTrunc g c T).re - (lineIntegralTrunc g (1 / 2 + ε) T).re)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((lineIntegralTrunc g c T).re
        - (critLineRePartial g T
          - (1 / 2) * (∑ ρ ∈ C, zeroMult ρ * Phi g ρ).re))) :=
    tendsto_const_nhds.sub hBlim
  have hRHS : Tendsto (fun ε : ℝ =>
      (Phi g 1).re - (∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
        - (hcorrAt g (1 / 2 + ε) c T).re)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Phi g 1).re - (∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
        - (hcorrHalf g c T).re)) :=
    (tendsto_const_nhds.sub tendsto_const_nhds).sub hcorrRe
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < δ' := by
    have hball : Metric.ball (0 : ℝ) δ' ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ'pos
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with ε hε hgt
    have hgt' : (0 : ℝ) < ε := hgt
    refine ⟨hgt', ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hgt'] using hε
  have hEqLim : (lineIntegralTrunc g c T).re
        - (critLineRePartial g T
          - (1 / 2) * (∑ ρ ∈ C, zeroMult ρ * Phi g ρ).re) =
      (Phi g 1).re - (∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
        - (hcorrHalf g c T).re := by
    apply tendsto_nhds_unique hLHS
    refine hRHS.congr' ?_
    filter_upwards [hev] with ε hε
    exact (hpw ε hε.1 hε.2).symm
  have hw := sum_strip_weighted_eq_gt_add_half_crit g hg T
  unfold WeilHeight.contourErrMult
  have hsumre : (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ).re =
      (Phi g 1).re - ((∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
        + (1 / 2) * (∑ ρ ∈ C, zeroMult ρ * Phi g ρ).re) := by
    rw [Complex.sub_re, hw, Complex.add_re, Complex.mul_re]
    norm_num
    dsimp only [A, C, S]
  have hsumre' : (Phi g 1).re -
        (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ).re =
      (Phi g 1).re - ((∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
        + (1 / 2) * (∑ ρ ∈ C, zeroMult ρ * Phi g ρ).re) := by
    rw [← Complex.sub_re, hsumre]
  simp only [Complex.sub_re, Complex.ofReal_re]
  rw [hsumre']
  linarith [hEqLim]


/-- Gluing lemma: a bound at good heights, together with density of good heights and
approximate continuity of the error, gives convergence to zero. -/
lemma tendsto_zero_of_dense_good_bound {E : ℝ → ℂ} {err : ℝ → ℝ} {G : ℝ → Prop}
    (herr : Tendsto err atTop (𝓝 0))
    (hgood : ∀ᶠ T in atTop, G T → ‖E T‖ ≤ err T)
    (happrox : ∀ δ > 0, ∀ᶠ T in atTop,
      ∃ T' : ℝ, |T' - T| < δ ∧ G T' ∧ ‖E T - E T'‖ < δ) :
    Tendsto E atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at herr
  obtain ⟨N₁, hN₁⟩ := herr (ε / 3) (by positivity)
  have hδpos : 0 < min (ε / 3) 1 := lt_min (by positivity) zero_lt_one
  rw [Filter.eventually_atTop] at hgood
  obtain ⟨N₀, hN₀⟩ := hgood
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (happrox (min (ε / 3) 1) hδpos)
  refine ⟨max N₂ (max N₀ N₁ + 1), fun T hT => ?_⟩
  have hT2 : N₂ ≤ T := le_trans (le_max_left _ _) hT
  have hT02 : max N₀ N₁ + 1 ≤ T := le_trans (le_max_right _ _) hT
  obtain ⟨T', hdist, hG', hdiff⟩ := hN₂ T hT2
  have hdist1 : |T' - T| < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hdist2 : |T' - T| < ε / 3 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hT'0 : N₀ ≤ T' := by
    have := abs_lt.mp hdist1
    have h1 : max N₀ N₁ ≤ T - 1 := by linarith
    have h2 : N₀ ≤ max N₀ N₁ := le_max_left _ _
    linarith [this.1, this.2]
  have hT'1 : N₁ ≤ T' := by
    have := abs_lt.mp hdist1
    have h1 : max N₀ N₁ ≤ T - 1 := by linarith
    have h2 : N₁ ≤ max N₀ N₁ := le_max_right _ _
    linarith [this.1, this.2]
  have hdiff2 : ‖E T - E T'‖ < ε / 3 := lt_of_lt_of_le hdiff (min_le_left _ _)
  have herrT' : |err T'| < ε / 3 := by
    have h := hN₁ T' hT'1
    simpa [Real.dist_eq] using h
  have hgenT' : ‖E T'‖ ≤ err T' := hN₀ T' hT'0 hG'
  have htri : ‖E T‖ ≤ ‖E T'‖ + ‖E T - E T'‖ := by
    have := norm_add_le (E T') (E T - E T')
    have hsum : E T' + (E T - E T') = E T := by ring
    rwa [hsum] at this
  rw [dist_zero_right]
  calc ‖E T‖ ≤ ‖E T'‖ + ‖E T - E T'‖ := htri
    _ ≤ err T' + ε / 3 := by linarith [hgenT', hdiff2]
    _ ≤ |err T'| + ε / 3 := by linarith [le_abs_self (err T')]
    _ < ε / 3 + ε / 3 := by linarith [herrT']
    _ < ε := by linarith

/-- **Good-height reduction**: the corrected good-height polynomial bound for `ζ'/ζ`
implies the multiplicity-corrected contour shift `ContourShiftMult`. -/
theorem contourShiftMult_of_goodHeightBound (hG : GoodHeightBound) :
    WeilCritLineRe.ContourShiftMult := by
  intro g hg c hc
  change Tendsto (fun T : ℝ => WeilHeight.contourErrMult g c T) atTop (𝓝 0)
  obtain ⟨M, hMnn, hcorr⟩ := goodHeight_hcorr_bound hg hc hG
  have herr : Tendsto (fun T : ℝ => M / (1 + T) ^ 3) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun T : ℝ => 1 + T) atTop atTop :=
      Filter.tendsto_atTop_mono (f := fun T : ℝ => T) (g := fun T : ℝ => 1 + T)
        (fun T => by linarith) tendsto_id
    have hpow : Tendsto (fun T : ℝ => (1 + T) ^ (-3 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp hcomp
    have hM : Tendsto (fun T : ℝ => M * (1 + T) ^ (-3 : ℝ)) atTop (𝓝 0) := by
      simpa using hpow.const_mul M
    have heq : (fun T : ℝ => M * (1 + T) ^ (-3 : ℝ)) =ᶠ[atTop]
        (fun T : ℝ => M / (1 + T) ^ 3) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hpos : 0 < 1 + T := by linarith
      have h1 : (1 + T) ^ (-3 : ℝ) = ((1 + T) ^ 3)⁻¹ := by
        rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + T)]
        norm_num
      rw [h1]
      rw [div_eq_mul_inv]
    exact hM.congr' heq
  have hgood : ∀ᶠ T : ℝ in atTop,
      GoodHeight T → ‖WeilHeight.contourErrMult g c T‖ ≤ M / (1 + T) ^ 3 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT hgoodT
    have hTpos : 0 < T := by linarith
    have hnonex : ¬ WeilHeight.ExceptionalHeight T := goodHeight_not_exceptional hTpos hgoodT
    have hid := contourErrMult_eq_neg_hcorr hg hc hTpos hnonex
    have him := WeilCritLineRe.contourErrMult_im_zero hg hc T
    have hnorm : ‖WeilHeight.contourErrMult g c T‖ =
        |(WeilHeight.contourErrMult g c T).re| :=
      WeilCritLineRe.norm_eq_abs_re_of_im_zero him
    rw [hnorm, hid, abs_neg]
    exact le_trans (Complex.abs_re_le_norm _) (hcorr T hT hgoodT)
  have happrox : ∀ δ > 0, ∀ᶠ T : ℝ in atTop,
      ∃ T' : ℝ, |T' - T| < δ ∧ GoodHeight T' ∧
        ‖WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c T'‖ < δ := by
    intro δ hδ
    obtain ⟨KF, hKFnn, hKF⟩ := WeilHeight.exists_lineIntegralTrunc_lipschitz hg hc
    obtain ⟨KC, hKCnn, hKC⟩ := WeilHeight.exists_critLineRePartial_lipschitz hg
    obtain ⟨KZ, hKZnn, hKZ⟩ := WeilHeight.norm_strip_mult_sub_le hg
    set K : ℝ := KF + KC + 1 with hKdef
    have hKpos : 0 < K := by positivity
    have hδ'pos : 0 < min (δ / (2 * K)) 1 := lt_min (by positivity) zero_lt_one
    have hδ'δ : min (δ / (2 * K)) 1 < δ := by
      refine lt_of_le_of_lt (min_le_left _ _) ?_
      rw [div_lt_iff₀ (by positivity)]
      have hK1 : (1 : ℝ) ≤ K := by rw [hKdef]; linarith
      nlinarith
    have hZlim : Tendsto (fun T : ℝ => KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)))
        atTop (𝓝 0) := by
      simpa [mul_assoc] using WeilHeight.tendsto_poly_log_div_quad.const_mul KZ
    have hevZ : ∀ᶠ T : ℝ in atTop,
        KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) < δ / 2 :=
      hZlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
    have hdens := exists_goodHeight_interval (min (δ / (2 * K)) 1 / 2) (by positivity)
    filter_upwards [hevZ, eventually_ge_atTop (3 : ℝ), hdens] with T hZsmall hT3 hdensT
    obtain ⟨T', hT'ge, hT'le, hgoodT'⟩ := hdensT
    have hdist : |T' - T| < min (δ / (2 * K)) 1 := by
      have h1 : T' - T ≤ min (δ / (2 * K)) 1 / 2 := by linarith
      have h2 : 0 ≤ T' - T := by linarith
      rw [abs_of_nonneg h2]
      have h3 : 0 < min (δ / (2 * K)) 1 := hδ'pos
      linarith
    refine ⟨T', lt_of_lt_of_le hdist (le_of_lt hδ'δ), hgoodT', ?_⟩
    have hdist1 : |T' - T| ≤ 1 := le_trans (le_of_lt hdist) (min_le_right _ _)
    have hdist2 : |T' - T| < δ / (2 * K) := lt_of_lt_of_le hdist (min_le_left _ _)
    have hT'2 : 2 ≤ T' := by
      have h0 : |T' - T| ≤ 1 := hdist1
      have := abs_le.mp h0
      linarith
    have hEeq : WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c T' =
        (lineIntegralTrunc g c T - lineIntegralTrunc g c T')
          + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
              (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
          - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)) := by
      simp only [WeilHeight.contourErrMult]; ring
    have hbF : ‖lineIntegralTrunc g c T - lineIntegralTrunc g c T'‖ ≤ KF * |T - T'| := hKF T T'
    have hbC : ‖(critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)‖ ≤ KC * |T - T'| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hKC T T'
    have hbZ : ‖(∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
        (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)‖ ≤
        KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) := by
      have h := hKZ T T' (by linarith) hT'2 (by rwa [abs_sub_comm])
      have hstep : (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) ≤
          (T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2) := by
        apply div_le_div_of_nonneg_left
          (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity)
        nlinarith
      have h' : KZ * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) =
          KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2)) := by ring
      rw [h'] at h
      exact le_trans h (mul_le_mul_of_nonneg_left hstep hKZnn)
    have hnorm : ‖(lineIntegralTrunc g c T - lineIntegralTrunc g c T')
          + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
              (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
          - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ))‖ ≤
        KF * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) +
          KC * |T - T'| := by
      have h1 := norm_sub_le ((lineIntegralTrunc g c T - lineIntegralTrunc g c T')
          + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
              (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)))
          ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ))
      have h2 := norm_add_le (lineIntegralTrunc g c T - lineIntegralTrunc g c T')
          ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
              (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
      linarith
    have hmain : ‖WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c T'‖ ≤
        KF * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) +
          KC * |T - T'| := by
      rw [hEeq]; exact hnorm
    calc ‖WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c T'‖
        ≤ KF * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) +
            KC * |T - T'| := hmain
      _ ≤ K * |T - T'| + δ / 2 := by
          have hKC' : KC * |T - T'| + KF * |T - T'| ≤ K * |T - T'| := by
            rw [hKdef]; nlinarith [abs_nonneg (T - T')]
          linarith [hZsmall]
      _ < K * (δ / (2 * K)) + δ / 2 := by
          have hlt : |T - T'| < δ / (2 * K) := by rwa [abs_sub_comm]
          have : K * |T - T'| < K * (δ / (2 * K)) :=
            mul_lt_mul_of_pos_left hlt hKpos
          linarith
      _ = δ := by
          field_simp
          ring
  exact tendsto_zero_of_dense_good_bound herr hgood happrox

/-- A polynomial lower bound for `|ζ|` on the strip at good heights. -/
def GoodHeightLowerBound : Prop :=
  ∀ c : ℝ, 1 < c → ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 2 ≤ T → GoodHeight T →
    ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      T ^ (-B) ≤ ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖

lemma norm_riemannZeta_conj_apply (z : ℂ) :
    ‖riemannZeta (starRingEnd ℂ z)‖ = ‖riemannZeta z‖ := by
  rw [riemannZeta_conj, norm_conj]

lemma norm_logDeriv_riemannZeta_conj (z : ℂ) :
    ‖logDeriv riemannZeta (starRingEnd ℂ z)‖ = ‖logDeriv riemannZeta z‖ := by
  by_cases hz : riemannZeta z = 0
  · have hz' : riemannZeta (starRingEnd ℂ z) = 0 := by rw [riemannZeta_conj, hz, map_zero]
    simp [logDeriv_apply, hz, hz']
  · rw [WeilContour.logDeriv_riemannZeta_conj hz, norm_conj]

/-- The polynomial lower bound for `|ζ|` at good heights implies the good-height
polynomial bound for `ζ'/ζ`, using the unconditional growth of `ζ'`. -/
theorem goodHeightBound_of_lowerBound (hL : GoodHeightLowerBound) : GoodHeightBound := by
  intro c hc
  obtain ⟨C1, hC1pos, hC1⟩ := ZetaStripGrowth.zeta_deriv_strip_growth c hc
  obtain ⟨B, hBnn, hL'⟩ := hL c hc
  refine ⟨C1, hC1pos.le, B + 2, fun T hT hgood σ hσ1 hσ2 => ?_⟩
  have hTpos : 0 < T := by linarith
  have hTabs : |T| = T := abs_of_pos hTpos
  have hlow := hL' T hT hgood σ hσ1 hσ2
  have hlowpos : 0 < T ^ (-B) := Real.rpow_pos_of_pos hTpos _
  have hinv : 1 / ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ T ^ B := by
    have hζpos : 0 < ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ :=
      lt_of_lt_of_le hlowpos hlow
    have h1 : (‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖)⁻¹ ≤ (T ^ (-B))⁻¹ :=
      inv_anti₀ hlowpos hlow
    have h2 : (T ^ (-B))⁻¹ = T ^ B := by
      rw [← Real.rpow_neg (le_of_lt hTpos), neg_neg]
    simpa [one_div, h2] using h1
  have hbound_plus : ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤
      C1 * T ^ (B + 2) := by
    have hζne : riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlow
      linarith
    have hder := hC1 σ hσ1 hσ2 T (by rw [hTabs]; exact hT)
    have hder' : ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤
        C1 * T ^ (2 : ℝ) := by
      have := hder
      rw [hTabs] at this
      simpa [Real.rpow_natCast] using this
    rw [logDeriv_apply, norm_div]
    have hquot : ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ /
        ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤
        (C1 * T ^ (2 : ℝ)) * T ^ B := by
      have h1 : ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ /
          ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ =
          ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ *
            (1 / ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖) := by ring
      rw [h1]
      exact mul_le_mul hder' hinv (by positivity) (by positivity)
    refine le_trans hquot ?_
    rw [mul_assoc, ← Real.rpow_add hTpos, show (2 : ℝ) + B = B + 2 by ring]
  have hbound_minus : ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤
      C1 * T ^ (B + 2) := by
    have hconj : ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) =
        starRingEnd ℂ ((σ : ℂ) + (T : ℂ) * Complex.I) := by
      simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj, norm_logDeriv_riemannZeta_conj]
    exact hbound_plus
  exact ⟨hbound_plus, hbound_minus⟩

/-- **Reduction from the lower bound**: the polynomial lower bound for `|ζ|` at good
heights implies `ContourShiftMult`. -/
theorem contourShiftMult_of_goodHeightLowerBound (hL : GoodHeightLowerBound) :
    WeilCritLineRe.ContourShiftMult :=
  contourShiftMult_of_goodHeightBound (goodHeightBound_of_lowerBound hL)

end GoodHeightReduction
