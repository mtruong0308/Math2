import AuxLemmas

open MeasureTheory Complex Real Filter
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilCSM
open WeilEF WeilContour WeilCritLineRe

/-- The critical-line zeros in the strip `|Im ρ| ≤ T`. -/
noncomputable def critZeros (T : ℝ) : Finset ℂ :=
  (stripSet T).filter (fun ρ => ρ.re = 1 / 2)

lemma mem_critZeros {T : ℝ} {ρ : ℂ} :
    ρ ∈ critZeros T ↔ ρ ∈ stripSet T ∧ ρ.re = 1 / 2 := by
  simp [critZeros, Finset.mem_filter]

lemma critZeros_conj {T : ℝ} {ρ : ℂ} (h : ρ ∈ critZeros T) :
    starRingEnd ℂ ρ ∈ critZeros T := by
  rw [mem_critZeros] at h ⊢
  refine ⟨stripSet_conj h.1, ?_⟩
  simp [h.2]

lemma critZeros_im_lt {T : ℝ} {ρ : ℂ} (h : ρ ∈ critZeros T)
    (hgood : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T) : |ρ.im| < T := by
  rw [mem_critZeros] at h
  have h1 : |ρ.im| ≤ T := (mem_stripSet.mp h.1).1
  have h2 : |ρ.im| ≠ T := hgood ρ (mem_stripSet.mp h.1).2
  exact lt_of_le_of_ne h1 h2

/-- A finite set of complex numbers has a positive gap from the line `Re = 1/2`. -/
lemma exists_gap_re (F : Finset ℂ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ ρ ∈ F, ρ.re ≠ 1 / 2 → η ≤ |ρ.re - 1 / 2| := by
  classical
  set S : Finset ℂ := F.filter (fun ρ => ρ.re ≠ 1 / 2) with hSdef
  by_cases hS : S.Nonempty
  · set Timg : Finset ℝ := S.image (fun ρ => |ρ.re - 1 / 2|) with hTdef
    have hTne : Timg.Nonempty := hS.image _
    let d : ℝ := Timg.min' hTne
    have hdmem : d ∈ Timg := Finset.min'_mem Timg hTne
    have hdpos : 0 < d := by
      rcases Finset.mem_image.mp hdmem with ⟨ρ, hρS, hρeq⟩
      have hne : ρ.re ≠ 1 / 2 := (Finset.mem_filter.mp hρS).2
      rw [← hρeq]
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    refine ⟨min (1 / 2) (d / 2), by positivity, min_le_left _ _, ?_⟩
    intro ρ hρF hne
    have hρS : ρ ∈ S := Finset.mem_filter.mpr ⟨hρF, hne⟩
    have hmem : |ρ.re - 1 / 2| ∈ Timg := Finset.mem_image.mpr ⟨ρ, hρS, rfl⟩
    have hle : d ≤ |ρ.re - 1 / 2| := Finset.min'_le Timg _ hmem
    have h2 : min (1 / 2) (d / 2) ≤ d / 2 := min_le_right _ _
    linarith
  · refine ⟨1 / 2, by norm_num, le_refl _, ?_⟩
    intro ρ hρF hne
    exfalso
    exact hS ⟨ρ, Finset.mem_filter.mpr ⟨hρF, hne⟩⟩

/-- A finite set of complex numbers with no element at height `±T` has a positive gap from
those lines. -/
lemma exists_gap_im (F : Finset ℂ) {T : ℝ}
    (hno : ∀ ρ ∈ F, |ρ.im| ≠ T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ ρ ∈ F, T ≤ |ρ.im| → T + δ ≤ |ρ.im| := by
  classical
  set S : Finset ℂ := F.filter (fun ρ => T ≤ |ρ.im|) with hSdef
  by_cases hS : S.Nonempty
  · set Timg : Finset ℝ := S.image (fun ρ => |ρ.im|) with hTdef
    have hTne : Timg.Nonempty := hS.image _
    let d : ℝ := Timg.min' hTne
    have hdmem : d ∈ Timg := Finset.min'_mem Timg hTne
    have hdgt : T < d := by
      rcases Finset.mem_image.mp hdmem with ⟨ρ, hρS, hρeq⟩
      have h1 : T ≤ |ρ.im| := (Finset.mem_filter.mp hρS).2
      have h2 : |ρ.im| ≠ T := hno ρ (Finset.mem_filter.mp hρS).1
      rw [← hρeq]
      exact lt_of_le_of_ne h1 (Ne.symm h2)
    refine ⟨min (1 / 2) ((d - T) / 2), by positivity, min_le_left _ _, ?_⟩
    intro ρ hρF hge
    have hρS : ρ ∈ S := Finset.mem_filter.mpr ⟨hρF, hge⟩
    have hmem : |ρ.im| ∈ Timg := Finset.mem_image.mpr ⟨ρ, hρS, rfl⟩
    have hle : d ≤ |ρ.im| := Finset.min'_le Timg _ hmem
    have h2 : min (1 / 2) ((d - T) / 2) ≤ (d - T) / 2 := min_le_right _ _
    linarith
  · refine ⟨1 / 2, by norm_num, le_refl _, ?_⟩
    intro ρ hρF hge
    exfalso
    exact hS ⟨ρ, Finset.mem_filter.mpr ⟨hρF, hge⟩⟩

/-- If a zero of `ζ` lies within `T+1` of the real axis and within `η` of the critical line,
where `η` is the gap of a finite set `F` containing all such zeros, then it lies exactly on
the critical line. -/
lemma zeta_zero_re_eq_half_of_gap {T η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hη : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => |ρ.im| ≤ T + 1),
      ρ.re ≠ 1 / 2 → η ≤ |ρ.re - 1 / 2|)
    {s : ℂ} (hζ : riemannZeta s = 0) (him : |s.im| ≤ T + 1) (hre : |s.re - 1 / 2| < η) :
    s.re = 1 / 2 := by
  by_contra hne
  rcases ZetaZeroStructure.zeta_eq_zero_imp_trivial_or_strip s hζ with ⟨n, hn⟩ | hstrip
  · rw [hn] at hre
    have hre' : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [hre'] at hre
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : |η| ≤ 1 / 2 := by rwa [abs_of_pos hη0]
    have h3 : |(-2 * ((n : ℝ) + 1)) - 1 / 2| = 2 * (n : ℝ) + 2 + 1 / 2 := by
      rw [abs_of_neg (by linarith)]
      ring
    rw [h3] at hre
    linarith
  · have hnt : NontrivialZero s :=
      ZetaZeroStructure.nontrivialZero_iff.mpr ⟨hζ, hstrip.1, hstrip.2⟩
    have hmem : s ∈ (zeroSet (T + 3)).filter (fun ρ => |ρ.im| ≤ T + 1) := by
      rw [Finset.mem_filter]
      refine ⟨?_, him⟩
      rw [mem_zeroSet]
      refine ⟨?_, hnt⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre0 : |s.re| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2]
      have hnorm : ‖s‖ ≤ |s.re| + |s.im| := by
        calc ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |s.re| + |s.im| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
      linarith
    have := hη s hmem hne
    linarith

/-- If a zero of `ζ` is below the height `T + δ` (with `δ` the gap of a finite set
containing all zeros of height `≤ T+1`), then it is below height `T`. -/
lemma zeta_zero_im_lt {T δ : ℝ} (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => T ≤ |ρ.im| ∧ |ρ.im| ≤ T + 1),
      T + δ ≤ |ρ.im|)
    {s : ℂ} (hζ : riemannZeta s = 0) (him : |s.im| < T + δ) : |s.im| < T := by
  by_contra hge
  push_neg at hge
  rcases ZetaZeroStructure.zeta_eq_zero_imp_trivial_or_strip s hζ with ⟨n, hn⟩ | hstrip
  · rw [hn] at hge
    simp at hge
    linarith
  · have hnt : NontrivialZero s :=
      ZetaZeroStructure.nontrivialZero_iff.mpr ⟨hζ, hstrip.1, hstrip.2⟩
    have hmem : s ∈ (zeroSet (T + 3)).filter (fun ρ => T ≤ |ρ.im| ∧ |ρ.im| ≤ T + 1) := by
      rw [Finset.mem_filter]
      refine ⟨?_, hge, by linarith⟩
      rw [mem_zeroSet]
      refine ⟨?_, hnt⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre0 : |s.re| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2]
      have hnorm : ‖s‖ ≤ |s.re| + |s.im| := by
        calc ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |s.re| + |s.im| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
      linarith
    have := hδ s hmem
    linarith

end WeilCSM
