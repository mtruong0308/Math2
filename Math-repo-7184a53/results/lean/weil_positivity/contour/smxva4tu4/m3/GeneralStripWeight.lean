import MultOneSub

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- For any weight `w` invariant under the functional-equation symmetry `ρ ↦ 1 - ρ`
on the strip, the symmetric residue weight `1, 1/2, 0` gives half of the strip sum. -/
lemma sum_strip_weighted_of_one_sub_invariant {T : ℝ} {w : ℂ → ℂ}
    (hw : ∀ ρ ∈ stripSet T, w (1 - ρ) = w ρ)
    (g : ℝ → ℝ) (hg : EvenRealTest g) :
    ∑ ρ ∈ stripSet T, w ρ * zeroWeight ρ * Phi g ρ =
      (1 / 2) * ∑ ρ ∈ stripSet T, w ρ * Phi g ρ := by
  set S := stripSet T
  set A := S.filter (fun ρ : ℂ => 1 / 2 < ρ.re)
  set B := S.filter (fun ρ : ℂ => ρ.re < 1 / 2)
  set C := S.filter (fun ρ : ℂ => ρ.re = 1 / 2)
  have hsplit1 : ∑ ρ ∈ S, w ρ * zeroWeight ρ * Phi g ρ =
      ∑ ρ ∈ A, w ρ * zeroWeight ρ * Phi g ρ +
        ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re),
          w ρ * zeroWeight ρ * Phi g ρ :=
    (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => 1 / 2 < ρ.re)
      (fun ρ => w ρ * zeroWeight ρ * Phi g ρ)).symm
  have hsplit2 : ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re),
        w ρ * zeroWeight ρ * Phi g ρ =
      ∑ ρ ∈ C, w ρ * zeroWeight ρ * Phi g ρ +
        ∑ ρ ∈ B, w ρ * zeroWeight ρ * Phi g ρ := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re)) (fun ρ : ℂ => ρ.re = 1 / 2)
      (fun ρ => w ρ * zeroWeight ρ * Phi g ρ)]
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
  have hA : ∑ ρ ∈ A, w ρ * zeroWeight ρ * Phi g ρ =
      ∑ ρ ∈ A, w ρ * Phi g ρ := by
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have h : 1 / 2 < ρ.re := hρ.2
    rw [zeroWeight, if_pos h]
    ring
  have hB : ∑ ρ ∈ B, w ρ * zeroWeight ρ * Phi g ρ = 0 := by
    refine Finset.sum_eq_zero ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have hnot : ¬ 1 / 2 < ρ.re := not_lt.mpr (le_of_lt hρ.2)
    have hne : ρ.re ≠ 1 / 2 := ne_of_lt hρ.2
    rw [zeroWeight, if_neg hnot, if_neg hne]
    ring
  have hC : ∑ ρ ∈ C, w ρ * zeroWeight ρ * Phi g ρ =
      (1 / 2) * ∑ ρ ∈ C, w ρ * Phi g ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have hnot : ¬ 1 / 2 < ρ.re := by rw [hρ.2]; simp
    rw [zeroWeight, if_neg hnot, if_pos hρ.2]
    ring
  have hAB : ∑ ρ ∈ A, w ρ * Phi g ρ = ∑ ρ ∈ B, w ρ * Phi g ρ := by
    refine Finset.sum_bij (fun ρ _ => 1 - ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      rw [Finset.mem_filter]
      refine ⟨stripSet_one_sub hρ.1, ?_⟩
      rw [Complex.sub_re, Complex.one_re]
      linarith [hρ.2]
    · intro ρ₁ _ ρ₂ _ heq
      have := congrArg (fun z : ℂ => 1 - z) heq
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
      rw [hw ρ hρ.1, Phi_one_sub g hg.even]
  have hS : ∑ ρ ∈ S, w ρ * Phi g ρ =
      ∑ ρ ∈ A, w ρ * Phi g ρ + ∑ ρ ∈ C, w ρ * Phi g ρ +
        ∑ ρ ∈ B, w ρ * Phi g ρ := by
    have h1 : ∑ ρ ∈ S, w ρ * Phi g ρ =
        ∑ ρ ∈ A, w ρ * Phi g ρ +
          ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re),
            w ρ * Phi g ρ :=
      (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => 1 / 2 < ρ.re)
        (fun ρ => w ρ * Phi g ρ)).symm
    have h2 : ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re),
          w ρ * Phi g ρ =
        ∑ ρ ∈ C, w ρ * Phi g ρ + ∑ ρ ∈ B, w ρ * Phi g ρ := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re)) (fun ρ : ℂ => ρ.re = 1 / 2)
        (fun ρ => w ρ * Phi g ρ)]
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
    rw [h1, h2]
    ring
  calc ∑ ρ ∈ S, w ρ * zeroWeight ρ * Phi g ρ
      = ∑ ρ ∈ A, w ρ * zeroWeight ρ * Phi g ρ +
          ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re),
            w ρ * zeroWeight ρ * Phi g ρ := hsplit1
    _ = ∑ ρ ∈ A, w ρ * zeroWeight ρ * Phi g ρ +
          (∑ ρ ∈ C, w ρ * zeroWeight ρ * Phi g ρ +
            ∑ ρ ∈ B, w ρ * zeroWeight ρ * Phi g ρ) := by rw [hsplit2]
    _ = ∑ ρ ∈ A, w ρ * Phi g ρ +
          ((1 / 2) * ∑ ρ ∈ C, w ρ * Phi g ρ + 0) := by rw [hA, hC, hB]
    _ = (1 / 2) * ∑ ρ ∈ S, w ρ * Phi g ρ := by rw [hS, hAB]; ring

end WeilCritLineRe
