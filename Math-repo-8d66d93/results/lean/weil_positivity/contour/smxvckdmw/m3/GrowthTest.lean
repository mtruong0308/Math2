import Mathlib

open Real MeasureTheory Filter Complex
open scoped Topology

open Classical

namespace XiGrowthAux

noncomputable def P : WeakFEPair ℂ := HurwitzZeta.hurwitzEvenFEPair 0

lemma P_k : P.k = 1 / 2 := rfl
lemma P_eps : P.ε = 1 := rfl
lemma P_f0 : P.f₀ = 1 := by simp [P, HurwitzZeta.hurwitzEvenFEPair]
lemma P_g0 : P.g₀ = 1 := by simp [P, HurwitzZeta.hurwitzEvenFEPair]
lemma P_f (x : ℝ) : P.f x = (HurwitzZeta.evenKernel 0 x : ℂ) := rfl
lemma P_symm : P.symm = P := HurwitzZeta.hurwitzEvenFEPair_zero_symm

lemma P_f_modif_eq_top {x : ℝ} (hx : 1 < x) : P.f_modif x = P.f x - 1 := by
  rw [WeakFEPair.f_modif]
  simp only [Pi.add_apply, Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
    Set.indicator_of_notMem (Set.notMem_Ioo_of_ge hx.le), add_zero, P_f0]

lemma P_f_modif_eq_bot {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    P.f_modif x = P.f x - Complex.ofReal (x ^ (-(1/2 : ℝ))) := by
  rw [WeakFEPair.f_modif]
  have hk : P.k = 1/2 := P_k
  have he : P.ε = 1 := P_eps
  have hg : P.g₀ = 1 := P_g0
  have hnot : x ∉ Set.Ioi (1:ℝ) := Set.notMem_Ioi.mpr hx1.le
  have hmem : x ∈ Set.Ioo (0:ℝ) 1 := Set.mem_Ioo.mpr ⟨hx0, hx1⟩
  rw [Pi.add_apply, Set.indicator_of_notMem hnot, zero_add, Set.indicator_of_mem hmem]
  rw [hk, he, hg]
  norm_num

#check @HurwitzZeta.isBigO_atTop_evenKernel_sub
#check @HurwitzZeta.continuousOn_evenKernel
#check @Asymptotics.IsBigO
#check @IsCompact.bddAbove_image

end XiGrowthAux

namespace XiGrowthAux

lemma bound_on_Icc {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ B := by
  have hcont : ContinuousOn (fun x => ‖f x‖) (Set.Icc a b) := hf.norm
  have hbdd := (isCompact_Icc (a := a) (b := b)).bddAbove_image hcont
  rw [bddAbove_def] at hbdd
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
  have := hB (‖f x‖) ⟨x, hx, rfl⟩
  linarith [le_max_left B 0]

lemma P_f_modif_at_one : P.f_modif 1 = 0 := by
  rw [WeakFEPair.f_modif]
  simp

lemma P_continuousOn_f : ContinuousOn (fun x : ℝ => P.f x) (Set.Ioi 0) := by
  have h := HurwitzZeta.continuousOn_evenKernel (0 : UnitAddCircle)
  have h2 : ContinuousOn (fun x : ℝ => (HurwitzZeta.evenKernel 0 x : ℂ)) (Set.Ioi 0) :=
    continuous_ofReal.comp_continuousOn h
  simpa [P_f] using h2

lemma exists_f_modif_top_bound :
    ∃ C > 0, ∃ p > 0, ∀ x : ℝ, 1 ≤ x → ‖P.f_modif x‖ ≤ C * Real.exp (-p * x) := by
  obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub (0 : UnitAddCircle)
  have hO' : (fun x : ℝ => HurwitzZeta.evenKernel (0:UnitAddCircle) x - 1) =O[atTop]
      fun x : ℝ => Real.exp (-p * x) := by simpa using hO
  rw [Asymptotics.isBigO_iff] at hO'
  obtain ⟨C1, hC1⟩ := hO'
  rw [Filter.eventually_atTop] at hC1
  obtain ⟨X, hX⟩ := hC1
  set X' : ℝ := max X 1 with hX'def
  have hX'1 : 1 ≤ X' := le_max_right _ _
  have hcont : ContinuousOn (fun x : ℝ => P.f x - 1) (Set.Icc 1 X') := by
    have hc : ContinuousOn (fun x : ℝ => P.f x) (Set.Icc 1 X') := by
      apply P_continuousOn_f.mono
      intro x hx
      simp only [Set.mem_Icc] at hx
      simp only [Set.mem_Ioi]
      linarith [hx.1]
    exact hc.sub continuousOn_const
  obtain ⟨B, hB0, hB⟩ := bound_on_Icc hX'1 hcont
  set C : ℝ := max (max C1 0) (B * Real.exp (p * X')) + 1 with hCdef
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, p, hp, ?_⟩
  intro x hx1
  have hCe : C1 ≤ C := by
    have h1 : C1 ≤ max C1 0 := le_max_left _ _
    have h2 : max C1 0 ≤ max (max C1 0) (B * Real.exp (p * X')) := le_max_left _ _
    rw [hCdef]; linarith
  have hBe : B * Real.exp (p * X') ≤ C := by
    have h2 : max (max C1 0) (B * Real.exp (p * X')) ≤ C := by
      rw [hCdef]; linarith
    exact le_trans (le_max_right _ _) h2
  by_cases hxX : x ≤ X'
  · rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · rw [P_f_modif_at_one]
      simp only [norm_zero]
      positivity
    · rw [P_f_modif_eq_top hx1']
      have h1 : ‖P.f x - 1‖ ≤ B := hB x (Set.mem_Icc.mpr ⟨hx1, hxX⟩)
      have hexp : Real.exp (p * X') * Real.exp (-p * x) = Real.exp (p * (X' - x)) := by
        rw [← Real.exp_add]; ring_nf
      have hge1 : 1 ≤ Real.exp (p * X') * Real.exp (-p * x) := by
        rw [hexp]
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith [hp, sub_nonneg.mpr hxX]
      have h3 : B ≤ B * Real.exp (p * X') * Real.exp (-p * x) := by
        calc B = B * 1 := (mul_one B).symm
          _ ≤ B * (Real.exp (p * X') * Real.exp (-p * x)) := by gcongr
          _ = B * Real.exp (p * X') * Real.exp (-p * x) := by ring
      calc ‖P.f x - 1‖ ≤ B := h1
        _ ≤ B * Real.exp (p * X') * Real.exp (-p * x) := h3
        _ ≤ C * Real.exp (-p * x) := by gcongr
  · push Not at hxX
    have hxX1 : 1 < x := lt_of_le_of_lt hX'1 hxX
    have hXX : X ≤ x := le_of_lt (lt_of_le_of_lt (le_max_left X 1) hxX)
    rw [P_f_modif_eq_top hxX1]
    have h1 := hX x hXX
    have h3 : ‖Real.exp (-p * x)‖ = Real.exp (-p * x) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [h3] at h1
    have h2 : ‖HurwitzZeta.evenKernel (0:UnitAddCircle) x - 1‖ = ‖P.f x - 1‖ := by
      rw [P_f]
      have hcast : (↑(HurwitzZeta.evenKernel 0 x) : ℂ) - 1 =
          ((HurwitzZeta.evenKernel 0 x - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [← h2]
    calc ‖HurwitzZeta.evenKernel (0:UnitAddCircle) x - 1‖ ≤ C1 * Real.exp (-p * x) := h1
      _ ≤ C * Real.exp (-p * x) := by gcongr

lemma exists_f_modif_bot_bound :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 → ‖P.f_modif x‖ ≤ C * x := by
  have hO := P.hf_zero 1
  have hO' : (fun x : ℝ => P.f x - Complex.ofReal (x ^ (-(1/2:ℝ)))) =O[𝓝[>] (0:ℝ)]
      fun x : ℝ => x := by
    simpa [P_k, P_eps, P_g0] using hO
  rw [Asymptotics.isBigO_iff] at hO'
  obtain ⟨C1, hC1⟩ := hO'
  rw [eventually_nhdsWithin_iff] at hC1
  rw [Metric.eventually_nhds_iff] at hC1
  obtain ⟨δ, hδpos, hδ⟩ := hC1
  set d : ℝ := min δ 1 with hddef
  have hdpos : 0 < d := lt_min hδpos zero_lt_one
  have hcont_g : ContinuousOn (fun x : ℝ => P.f x - Complex.ofReal (x ^ (-(1/2:ℝ)))) (Set.Ioi 0) := by
    apply ContinuousOn.sub P_continuousOn_f
    apply continuous_ofReal.comp_continuousOn
    apply continuousOn_of_forall_continuousAt
    intro x hx
    exact Real.continuousAt_rpow_const x (-(1/2:ℝ)) (Or.inl (ne_of_gt hx))
  have hcont_g' : ContinuousOn (fun x : ℝ => P.f x - Complex.ofReal (x ^ (-(1/2:ℝ)))) (Set.Icc d 1) := by
    apply hcont_g.mono
    intro x hx
    simp only [Set.mem_Icc] at hx
    simp only [Set.mem_Ioi]
    linarith [hx.1]
  have hd1 : d ≤ 1 := by rw [hddef]; exact min_le_right _ _
  obtain ⟨B, hB0, hB⟩ := bound_on_Icc (a := d) (b := 1) hd1 hcont_g'
  set C : ℝ := max C1 (B / d) + 1 with hCdef
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, ?_⟩
  intro x hx0 hx1
  have hC1le : C1 ≤ C := by
    have := le_max_left C1 (B / d); rw [hCdef]; linarith
  have hBle : B / d ≤ C := by
    have := le_max_right C1 (B / d); rw [hCdef]; linarith
  by_cases hxd : x < d
  · have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
      exact lt_of_lt_of_le hxd (min_le_left _ _)
    have h1 := hδ (y := x) hdist (by simp [hx0])
    have hnormx : ‖x‖ = x := by
      rw [Real.norm_eq_abs, abs_of_pos hx0]
    rw [hnormx] at h1
    rw [P_f_modif_eq_bot hx0 (lt_of_lt_of_le hxd (min_le_right _ _))]
    calc ‖P.f x - Complex.ofReal (x ^ (-(1/2:ℝ)))‖ ≤ C1 * x := h1
      _ ≤ C * x := by gcongr
  · push Not at hxd
    rcases eq_or_lt_of_le hx1 with hxeq | hxlt
    · rw [hxeq, P_f_modif_at_one]
      simp only [norm_zero]
      positivity
    · rw [P_f_modif_eq_bot hx0 hxlt]
      have h1 : ‖P.f x - Complex.ofReal (x ^ (-(1/2:ℝ)))‖ ≤ B :=
        hB x (Set.mem_Icc.mpr ⟨hxd, hx1⟩)
      have h2 : B ≤ B / d * x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hdpos]
        have : B * d ≤ B * x := by gcongr
        linarith [this]
      calc ‖P.f x - Complex.ofReal (x ^ (-(1/2:ℝ)))‖ ≤ B := h1
        _ ≤ B / d * x := h2
        _ ≤ C * x := by gcongr

end XiGrowthAux
