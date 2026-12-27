import Mathlib

/-!
# `ζ(t) < 0` for real `t ∈ (0,1)`, hence `ζ(t) ≠ 0` there

Route C: one-term Euler–Maclaurin with an *absolutely* convergent grouped series.
-/

open MeasureTheory Complex

namespace ZetaSign

/-- The `n`-th term of the grouped ("absolutely convergent") eta series. -/
noncomputable def etaTerm (s : ℂ) (n : ℕ) : ℂ :=
  (((2 * n + 1 : ℕ) : ℂ) ^ (-s)) - (((2 * n + 2 : ℕ) : ℂ) ^ (-s))

/-- The eta function, defined by the absolutely convergent grouped series. -/
noncomputable def etaG (s : ℂ) : ℂ := ∑' n, etaTerm s n

lemma integral_cpow_aux {s : ℂ} (hs : s ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, ((x : ℂ) ^ (-s - 1)) = (((b : ℂ) ^ (-s)) - ((a : ℂ) ^ (-s))) / (-s) := by
  have h1 : (0:ℝ) ∉ Set.uIcc a b := by
    rw [Set.mem_uIcc]; intro h
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith
  have h2 : (-s - 1 : ℂ) ≠ -1 := by simpa using hs
  rw [integral_cpow (Or.inr ⟨h2, h1⟩)]
  ring_nf

lemma etaTerm_eq {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    etaTerm s n = s * ∫ x in ((2 * n + 1 : ℕ) : ℝ)..((2 * n + 2 : ℕ) : ℝ),
      ((x : ℂ) ^ (-s - 1)) := by
  rw [integral_cpow_aux hs (by positivity) (by push_cast; ring_nf; simp)]
  have h1 : (((2 * n + 1 : ℕ) : ℝ) : ℂ) = ((2 * n + 1 : ℕ) : ℂ) := by push_cast; ring
  have h2 : (((2 * n + 2 : ℕ) : ℝ) : ℂ) = ((2 * n + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [h1, h2]
  simp only [etaTerm]
  field_simp
  ring

/-- Explicit majorant for the grouped eta terms. -/
lemma etaTerm_norm_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖etaTerm s n‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  rw [etaTerm_eq hs0 n, norm_mul]
  have hb : ‖∫ x in ((2 * n + 1 : ℕ) : ℝ)..((2 * n + 2 : ℕ) : ℝ), ((x : ℂ) ^ (-s - 1))‖
      ≤ (((2 * n + 1 : ℕ) : ℝ)) ^ (-s.re - 1) := by
    have key := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => ((x : ℂ) ^ (-s - 1)))
      (a := ((2 * n + 1 : ℕ) : ℝ)) (b := ((2 * n + 2 : ℕ) : ℝ))
      (C := (((2 * n + 1 : ℕ) : ℝ)) ^ (-s.re - 1)) ?_
    · have hd : |((2 * n + 2 : ℕ) : ℝ) - ((2 * n + 1 : ℕ) : ℝ)| = 1 := by
        rw [abs_of_pos (by push_cast; norm_num : (0:ℝ) < _), sub_eq_iff_eq_add]
        push_cast; ring
      rwa [hd, mul_one] at key
    · intro x hx
      have hmin : min ((2 * n + 1 : ℕ) : ℝ) ((2 * n + 2 : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by
        apply min_eq_left; push_cast; linarith
      have hxa : ((2 * n + 1 : ℕ) : ℝ) < x := by rw [← hmin]; exact hx.1
      have hx0 : 0 < x := lt_trans (by positivity) hxa
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [Complex.neg_re, Complex.sub_re, Complex.one_re]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hxa.le (by linarith : -s.re - 1 ≤ 0)
  calc ‖s‖ * ‖∫ x in ((2 * n + 1 : ℕ) : ℝ)..((2 * n + 2 : ℕ) : ℝ), ((x : ℂ) ^ (-s - 1))‖
      ≤ ‖s‖ * (((2 * n + 1 : ℕ) : ℝ)) ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg s)
    _ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith : -s.re - 1 ≤ 0)
        push_cast; linarith

/-- The majorant sequence is summable. -/
lemma summable_majorant {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ - 1)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ)) ^ (-σ - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ)) ^ (-σ - 1)) 1).mpr h
  simpa using h2

lemma etaTerm_summable {s : ℂ} (hs : 0 < s.re) : Summable (fun n : ℕ => etaTerm s n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1))
    ((summable_majorant hs).mul_left ‖s‖) (fun n => etaTerm_norm_le hs n)

lemma etaTerm_diff (n : ℕ) : Differentiable ℂ (fun s : ℂ => etaTerm s n) := by
  unfold etaTerm
  refine Differentiable.sub ?_ ?_
  · exact Differentiable.const_cpow differentiable_neg
      (Or.inl (by exact_mod_cast (by omega : (2 * n + 1 : ℕ) ≠ 0)))
  · exact Differentiable.const_cpow differentiable_neg
      (Or.inl (by exact_mod_cast (by omega : (2 * n + 2 : ℕ) ≠ 0)))

lemma differentiableOn_etaG : DifferentiableOn ℂ etaG {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  set δ : ℝ := s₀.re / 2 with hδ
  set N : ℝ := ‖s₀‖ + 1 with hN
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hUopen : IsOpen {s : ℂ | δ < s.re ∧ ‖s‖ < N} := by
    have h1 : IsOpen {s : ℂ | δ < s.re} := isOpen_lt continuous_const continuous_re
    have h2 : IsOpen {s : ℂ | ‖s‖ < N} := isOpen_lt continuous_norm continuous_const
    exact h1.inter h2
  have hmem : s₀ ∈ {s : ℂ | δ < s.re ∧ ‖s‖ < N} :=
    ⟨by rw [hδ]; linarith, by rw [hN]; linarith [norm_nonneg s₀]⟩
  have hdiff : DifferentiableOn ℂ (fun s : ℂ => ∑' n, etaTerm s n)
      {s : ℂ | δ < s.re ∧ ‖s‖ < N} := by
    have key := differentiableOn_tsum_of_summable_norm
      (F := fun n : ℕ => fun s : ℂ => etaTerm s n)
      (u := fun n : ℕ => N * ((n : ℝ) + 1) ^ (-δ - 1))
      ((summable_majorant hδpos).mul_left N)
      (fun n => (etaTerm_diff n).differentiableOn)
      hUopen
      (fun n w hw => ?_)
    · exact key
    · have hwre : δ < w.re := hw.1
      have h1 := etaTerm_norm_le (s := w) (by linarith) n
      refine h1.trans (mul_le_mul (le_of_lt hw.2) ?_ (by positivity) (by positivity))
      refine Real.rpow_le_rpow_of_exponent_le ?_ ?_
      · have : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      · linarith
  exact (hdiff.differentiableAt (hUopen.mem_nhds hmem)).differentiableWithinAt

lemma analyticOnNhd_etaG' : AnalyticOnNhd ℂ (fun s : ℂ => ∑' n, etaTerm s n)
    {s : ℂ | 0 < s.re} :=
  differentiableOn_etaG.analyticOnNhd (isOpen_lt continuous_const continuous_re)

lemma analyticOnNhd_etaG : AnalyticOnNhd ℂ etaG {s : ℂ | 0 < s.re} :=
  analyticOnNhd_etaG'

lemma etaG_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    etaG s = (1 - (2:ℂ)^(1-s)) * riemannZeta s := by
  have hsum : Summable (fun n : ℕ => (1:ℂ)/((n:ℂ)+1)^s) := by
    have h0 : Summable (fun n : ℕ => (1:ℂ)/((n:ℂ))^s) :=
      Complex.summable_one_div_nat_cpow.mpr hs
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => (1:ℂ)/((n:ℂ))^s) 1).mpr h0
    simpa using h1
  have hζs : (∑' n : ℕ, (1:ℂ)/((n:ℂ)+1)^s) = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  -- summabilities of the two subsequences
  have hodd_s : Summable (fun k : ℕ => (1:ℂ)/((((2*k:ℕ)):ℂ)+1)^s) :=
    hsum.comp_injective (by intro a b h; omega)
  have heven_s : Summable (fun k : ℕ => (1:ℂ)/((((2*k+1:ℕ)):ℂ)+1)^s) :=
    hsum.comp_injective (by intro a b h; simp only at h; omega)
  -- the even sum, as 2^(-s) * ζ
  have heven_val : (∑' k : ℕ, (1:ℂ)/((((2*k+1:ℕ)):ℂ)+1)^s) = (2:ℂ)^(-s) * riemannZeta s := by
    have step1 : (∑' k : ℕ, (2:ℂ)^(-s) * ((1:ℂ)/((k:ℂ)+1)^s)) = (2:ℂ)^(-s) * riemannZeta s := by
      rw [tsum_mul_left, hζs]
    rw [← step1]
    refine tsum_congr (fun k => ?_)
    have hc : ((((2*k+1:ℕ)):ℂ)+1) = ((2:ℂ) * ((k:ℂ)+1)) := by push_cast; ring
    rw [hc]
    have hb : ((k:ℂ)+1) = (((k:ℝ)+1 : ℝ) : ℂ) := by push_cast; ring
    rw [hb, show ((2:ℂ)) = (((2:ℝ)):ℂ) by norm_num,
      mul_cpow_ofReal_nonneg (by norm_num) (by positivity), one_div, one_div, mul_inv, cpow_neg]
  -- splitting
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => (1:ℂ)/((n:ℂ)+1)^s) hodd_s heven_s
  rw [hζs, heven_val] at hsplit
  -- eta as odd minus even
  have heta : etaG s = (∑' k : ℕ, (1:ℂ)/((((2*k:ℕ)):ℂ)+1)^s) - (2:ℂ)^(-s) * riemannZeta s := by
    rw [etaG, ← heven_val, ← Summable.tsum_sub hodd_s heven_s]
    refine tsum_congr (fun k => ?_)
    have hc : ∀ k : ℕ, ((((2*k:ℕ)):ℂ)+1) = (((2*k+1:ℕ)):ℂ) := by intro k; push_cast; ring
    have hc2 : ∀ k : ℕ, ((((2*k+1:ℕ)):ℂ)+1) = (((2*k+2:ℕ)):ℂ) := by intro k; push_cast; ring
    simp only [etaTerm, one_div, cpow_neg, hc, hc2]
  have hodd : (∑' k : ℕ, (1:ℂ)/((((2*k:ℕ)):ℂ)+1)^s)
      = riemannZeta s - (2:ℂ)^(-s) * riemannZeta s := by
    exact eq_sub_iff_add_eq.mpr hsplit
  rw [heta, hodd]
  have h2 : (2:ℂ)^(1-s) = 2 * (2:ℂ)^(-s) := by
    rw [show (1:ℂ)-s = 1 + (-s) by ring, cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0)]
    norm_num
  rw [h2]; ring


#print axioms ZetaSign.etaG_eq_zeta
#print axioms ZetaSign.analyticOnNhd_etaG
#print axioms ZetaSign.etaTerm_norm_le

end ZetaSign
