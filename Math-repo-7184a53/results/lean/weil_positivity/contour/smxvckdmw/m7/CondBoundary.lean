import CondAux

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-! ## Reflection symmetry of the weighted zero sum and the rectangle zero bookkeeping -/

/-- Reflection `ρ ↦ 1 - ρ` identifies the two half-planes inside `stripSet T` for the
multiplicity-weighted zero sum. -/
lemma sum_strip_gt_eq_lt (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    (∑ ρ ∈ (stripSet T).filter (fun ρ => 1 / 2 < ρ.re), zeroMult ρ * Phi g ρ) =
      ∑ ρ ∈ (stripSet T).filter (fun ρ => ρ.re < 1 / 2), zeroMult ρ * Phi g ρ := by
  refine Finset.sum_bij (fun ρ _ => 1 - ρ) ?_ ?_ ?_ ?_
  · intro ρ hρ
    rw [Finset.mem_filter] at hρ ⊢
    refine ⟨stripSet_one_sub hρ.1, ?_⟩
    rw [Complex.sub_re, Complex.one_re]
    linarith [hρ.2]
  · intro a _ b _ h
    have := congrArg (fun z : ℂ => 1 - z) h
    simpa using this
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨1 - b, ?_, by ring⟩
    rw [Finset.mem_filter]
    refine ⟨stripSet_one_sub hb.1, ?_⟩
    rw [Complex.sub_re, Complex.one_re]
    linarith [hb.2]
  · intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have hnt : NontrivialZero ρ := (mem_stripSet.mp hρ.1).2
    simp only [zeroMult]
    rw [analyticOrderNatAt_riemannZeta_one_sub hnt, Phi_one_sub g hg.even]

/-- The weighted multiplicity zero sum over `stripSet T` equals the sum over the right
half-plane plus half of the critical-line zeros. -/
lemma sum_strip_weighted_eq_gt_add_half_crit (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ =
      (∑ ρ ∈ (stripSet T).filter (fun ρ => 1 / 2 < ρ.re), zeroMult ρ * Phi g ρ)
        + (1 / 2) * (∑ ρ ∈ (stripSet T).filter (fun ρ => ρ.re = 1 / 2),
            zeroMult ρ * Phi g ρ) := by
  set S := stripSet T
  set A := S.filter (fun ρ : ℂ => 1 / 2 < ρ.re)
  set B := S.filter (fun ρ : ℂ => ρ.re < 1 / 2)
  set C := S.filter (fun ρ : ℂ => ρ.re = 1 / 2)
  have hsplit : ∑ ρ ∈ S, zeroMult ρ * Phi g ρ =
      ∑ ρ ∈ A, zeroMult ρ * Phi g ρ + ∑ ρ ∈ C, zeroMult ρ * Phi g ρ +
        ∑ ρ ∈ B, zeroMult ρ * Phi g ρ := by
    have h1 : ∑ ρ ∈ S, zeroMult ρ * Phi g ρ =
        ∑ ρ ∈ A, zeroMult ρ * Phi g ρ +
          ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re), zeroMult ρ * Phi g ρ :=
      (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => 1 / 2 < ρ.re)
        (fun ρ => zeroMult ρ * Phi g ρ)).symm
    have h2 : ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re), zeroMult ρ * Phi g ρ =
        ∑ ρ ∈ C, zeroMult ρ * Phi g ρ + ∑ ρ ∈ B, zeroMult ρ * Phi g ρ := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re)) (fun ρ : ℂ => ρ.re = 1 / 2)
        (fun ρ => zeroMult ρ * Phi g ρ)]
      congr 1
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ρ; simp only [Finset.mem_filter, C]
        constructor
        · rintro ⟨⟨hρS, _⟩, hre⟩; exact ⟨hρS, hre⟩
        · rintro ⟨hρS, hre⟩; exact ⟨⟨hρS, by rw [hre]; simp⟩, hre⟩
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ρ; simp only [Finset.mem_filter, B]
        constructor
        · rintro ⟨⟨hρS, hnot⟩, hne⟩
          exact ⟨hρS, lt_of_le_of_ne (le_of_not_gt hnot) hne⟩
        · rintro ⟨hρS, hlt⟩
          exact ⟨⟨hρS, not_lt.mpr (le_of_lt hlt)⟩, ne_of_lt hlt⟩
    rw [h1, h2]; ring
  have hAB := sum_strip_gt_eq_lt g hg T
  have hweight := sum_strip_weighted_mult g hg T
  change ∑ ρ ∈ S, zeroMult ρ * zeroWeight ρ * Phi g ρ =
    (∑ ρ ∈ A, zeroMult ρ * Phi g ρ) + (1 / 2) * ∑ ρ ∈ C, zeroMult ρ * Phi g ρ
  rw [hweight, hsplit, ← hAB]
  ring

/-- A zero of `ζ` in the open critical strip is a nontrivial zero. -/
lemma nontrivialZero_of_zeta_eq_zero_of_re_pos_lt_one {ρ : ℂ}
    (hζ : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : NontrivialZero ρ := by
  refine ⟨mem_riemannZetaZeros.mpr hζ, ?_, ?_⟩
  · intro h; rw [h] at h1; simp at h1
  · rintro ⟨n, hn⟩
    rw [hn] at h0
    have h2 : ((-2 * ((n : ℂ) + 1)).re) = -2 * ((n : ℝ) + 1) := by
      simp [Complex.mul_re]
    rw [h2] at h0
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Uniform positive gap between `1/2` and the real parts `> 1/2` of the zeros in
`stripSet T`. -/
lemma exists_gap_stripSet (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ ∈ stripSet T, 1 / 2 < ρ.re → 1 / 2 + δ ≤ ρ.re := by
  let A := (stripSet T).filter (fun ρ : ℂ => 1 / 2 < ρ.re)
  by_cases hA : A.Nonempty
  · obtain ⟨ρ0, hρ0A, hmin⟩ := Finset.exists_min_image A (fun ρ : ℂ => ρ.re) hA
    rw [Finset.mem_filter] at hρ0A
    refine ⟨(ρ0.re - 1 / 2) / 2, by linarith [hρ0A.2], fun ρ hρ hgt => ?_⟩
    have hρA : ρ ∈ A := Finset.mem_filter.mpr ⟨hρ, hgt⟩
    have hle : ρ0.re ≤ ρ.re := hmin ρ hρA
    linarith
  · refine ⟨1 / 2, by norm_num, fun ρ hρ hgt => ?_⟩
    exact absurd ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hgt⟩⟩ hA

/-- A zero on the boundary of the closed rectangle `[1/2+ε, c] × [-T, T]` is impossible
for small `ε` when `T` is not an exceptional height. -/
lemma zeta_ne_zero_closedRect_boundary {c T ε : ℝ} (hc : 1 < c) (hT : 0 < T)
    (hTgood : ¬ WeilHeight.ExceptionalHeight T) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hεδ : ∀ ρ ∈ stripSet T, 1 / 2 < ρ.re → 1 / 2 + ε < ρ.re)
    {ρ : ℂ} (hρ : ρ ∈ RectTest.closedRect (1 / 2 + ε) c T)
    (hb : ρ.re = 1 / 2 + ε ∨ ρ.re = c ∨ ρ.im = -T ∨ ρ.im = T) :
    riemannZeta ρ ≠ 0 := by
  intro hζ
  have hre0 : 0 < ρ.re := by
    rcases hb with h | h | h | h
    · rw [h]; linarith
    · rw [h]; linarith
    · exact lt_of_lt_of_le (by linarith) hρ.1
    · exact lt_of_lt_of_le (by linarith) hρ.1
  have hre1 : ρ.re < 1 := by
    by_contra hge
    push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge hζ
  have hnt : NontrivialZero ρ := nontrivialZero_of_zeta_eq_zero_of_re_pos_lt_one hζ hre0 hre1
  have him : |ρ.im| ≤ T := by
    rw [abs_le]; exact ⟨hρ.2.2.1, hρ.2.2.2⟩
  have hmem : ρ ∈ stripSet T := by
    rw [mem_stripSet]; exact ⟨him, hnt⟩
  rcases hb with h | h | h | h
  · have := hεδ ρ hmem (by rw [h]; linarith)
    linarith
  · linarith [hρ.2.1, h]
  · have hex : WeilHeight.ExceptionalHeight T :=
      ⟨ρ, hnt, by rw [h, abs_neg, abs_of_pos hT]⟩
    exact hTgood hex
  · have hex : WeilHeight.ExceptionalHeight T :=
      ⟨ρ, hnt, by rw [h, abs_of_pos hT]⟩
    exact hTgood hex

/-- The rectangles zeros equal the right-half-plane zeros of `stripSet T` for small `ε`. -/
lemma rectZeros_eq_gtZeros {c T ε : ℝ} (hc : 1 < c) (hT : 0 < T)
    (hTgood : ¬ WeilHeight.ExceptionalHeight T) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hεδ : ∀ ρ ∈ stripSet T, 1 / 2 < ρ.re → 1 / 2 + ε < ρ.re) :
    WeilContourShift.rectZeros (1 / 2 + ε) c T =
      (stripSet T).filter (fun ρ => 1 / 2 < ρ.re) := by
  ext ρ
  constructor
  · intro hρ
    rw [WeilContourShift.rectZeros, Finset.mem_filter] at hρ
    obtain ⟨hρzero, hreA, hreB, him1, him2⟩ := hρ
    have hnt : NontrivialZero ρ := (mem_zeroSet.mp hρzero).2
    have hmem : ρ ∈ stripSet T := by
      rw [mem_stripSet]
      refine ⟨?_, hnt⟩
      rw [abs_le]; constructor <;> linarith
    rw [Finset.mem_filter]
    exact ⟨hmem, by linarith⟩
  · intro hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hmem, hgt⟩ := hρ
    obtain ⟨him, hnt⟩ := mem_stripSet.mp hmem
    rw [WeilContourShift.rectZeros, Finset.mem_filter]
    have himlt : |ρ.im| < T := by
      rcases lt_or_eq_of_le him with h | h
      · exact h
      · exfalso
        exact hTgood ⟨ρ, hnt, h⟩
    have hre_lt_one : ρ.re < 1 := WeilContour.NontrivialZero.re_lt_one hnt
    have hre_pos : 0 < ρ.re := WeilContour.NontrivialZero.re_pos hnt
    have hbig : ρ ∈ zeroSet (|1 / 2 + ε| + |c| + |T| + 2) := by
      rw [mem_zeroSet]
      refine ⟨?_, hnt⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
        calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ρ.re| + |ρ.im| := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
      have ha : |1 / 2 + ε| = 1 / 2 + ε := abs_of_pos (by linarith)
      have hb : |c| = c := abs_of_pos (by linarith)
      have hTabs : |T| = T := abs_of_pos hT
      have hreabs : |ρ.re| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      rw [ha, hb, hTabs]
      nlinarith
    refine ⟨hbig, hεδ ρ hmem hgt, by linarith, ?_, ?_⟩
    · rw [abs_lt] at himlt; exact himlt.1
    · rw [abs_lt] at himlt; exact himlt.2

end WeilCritLineRe
