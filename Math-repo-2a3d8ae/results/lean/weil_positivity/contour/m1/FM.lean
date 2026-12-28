import Mathlib
import weil_explicit_formula
open Real Filter MeasureTheory Complex
open scoped Topology

namespace ZC

noncomputable def P : WeakFEPair ℂ := HurwitzZeta.hurwitzEvenFEPair 0

lemma f_modif_eq_Ioo (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    P.f_modif x = (HurwitzZeta.evenKernel 0 x : ℂ) - ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ) := by
  have h1 : ¬ (1 < x) := by linarith [hx.2]
  simp [P, WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair,
    Set.indicator_of_notMem (show x ∉ Set.Ioi 1 from h1), Set.indicator_of_mem hx]

lemma f_modif_eq_Ioi (x : ℝ) (hx : 1 < x) :
    P.f_modif x = (HurwitzZeta.evenKernel 0 x : ℂ) - 1 := by
  have h2 : x ∉ Set.Ioo (0:ℝ) 1 := by
    intro h; exact absurd h.2 (not_lt.mpr hx.le)
  simp [P, WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair,
    Set.indicator_of_mem (show x ∈ Set.Ioi 1 from hx), Set.indicator_of_notMem h2]

lemma f_modif_one : P.f_modif 1 = 0 := by
  simp [P, WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair]

lemma P_f_eq (x : ℝ) : P.f x = (HurwitzZeta.evenKernel 0 x : ℂ) := rfl

lemma P_eps : P.ε = 1 := rfl

lemma P_k : P.k = 1/2 := rfl

lemma P_g0 : P.g₀ = 1 := rfl

lemma P_f0 : P.f₀ = 1 := by
  simp [P, HurwitzZeta.hurwitzEvenFEPair]

/-- The function `evenKernel 0 - x^{-1/2}` on `(0,∞)`. -/
noncomputable def G (x : ℝ) : ℂ :=
  (HurwitzZeta.evenKernel 0 x : ℂ) - ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ)

lemma hf_zero_eq_G (x : ℝ) :
    P.f x - (P.ε * ↑(x ^ (-P.k))) • P.g₀ = G x := by
  simp [P_f_eq, P_eps, P_k, P_g0, G]

lemma continuousOn_G : ContinuousOn G (Set.Ioi (0:ℝ)) := by
  have hk : ContinuousOn (fun x : ℝ => (HurwitzZeta.evenKernel 0 x : ℂ)) (Set.Ioi (0:ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn (HurwitzZeta.continuousOn_evenKernel 0)
  have hr : ContinuousOn (fun x : ℝ => ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ)) (Set.Ioi (0:ℝ)) := by
    have h1 : ContinuousOn (fun x : ℝ => x ^ (-(1/2:ℝ))) (Set.Ioi (0:ℝ)) := by
      intro x hx
      exact (Real.continuousAt_rpow_const x (-(1/2:ℝ)) (Or.inl (Set.mem_Ioi.mp hx).ne')).continuousWithinAt
    exact Complex.continuous_ofReal.comp_continuousOn h1
  exact hk.sub hr

lemma continuousOn_f_modif_Ioo :
    ContinuousOn (fun x : ℝ => P.f_modif x) (Set.Ioo (0:ℝ) 1) := by
  refine continuousOn_G.mono (fun x hx => hx.1) |>.congr (fun x hx => ?_)
  exact (f_modif_eq_Ioo x hx).trans (by simp [G])

lemma continuousOn_f_modif_Ioi :
    ContinuousOn (fun x : ℝ => P.f_modif x) (Set.Ioi (1:ℝ)) := by
  have hk : ContinuousOn (fun x : ℝ => (HurwitzZeta.evenKernel 0 x : ℂ)) (Set.Ioi (1:ℝ)) :=
    (Complex.continuous_ofReal.comp_continuousOn (HurwitzZeta.continuousOn_evenKernel 0)).mono
      (fun x hx => by rw [Set.mem_Ioi] at hx ⊢; linarith)
  exact (hk.sub continuousOn_const).congr (fun x hx => f_modif_eq_Ioi x hx)

lemma f_modif_near_zero_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Ioo (0:ℝ) 1, ‖P.f_modif x‖ ≤ C * x^2 := by
  have hO := P.hf_zero 2
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨c, hc⟩ := hO
  rw [eventually_nhdsWithin_iff] at hc
  rw [Metric.eventually_nhds_iff] at hc
  obtain ⟨δ, hδpos, hδ⟩ := hc
  set δ' : ℝ := min δ 1 with hδ'def
  have hδ'pos : 0 < δ' := lt_min hδpos one_pos
  -- compact bound on [δ', 1]
  have hcont : ContinuousOn (fun x : ℝ => ‖G x‖) (Set.Icc δ' 1) := by
    have h1 : ContinuousOn G (Set.Icc δ' 1) :=
      continuousOn_G.mono (fun x hx => by
        rw [Set.mem_Icc] at hx; rw [Set.mem_Ioi]; linarith [hx.1])
    exact h1.norm
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set M : ℝ := max M0 0 with hMdef
  have hMnn : 0 ≤ M := le_max_right _ _
  have hMbound : ∀ x ∈ Set.Icc δ' 1, ‖G x‖ ≤ M := by
    intro x hx
    have h1 : ‖G x‖ ≤ M0 := by simpa using hM0 x hx
    exact le_trans h1 (le_max_left _ _)
  refine ⟨max c 0 + M / δ'^2 + 1, ?_, ?_⟩
  · positivity
  · intro x hx
    have hxpos : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    by_cases hlt : x < δ'
    · have hdist : dist x 0 < δ := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hxpos]
        exact lt_of_lt_of_le hlt (min_le_left _ _)
      have hb := hδ hdist (by rw [Set.mem_Ioi]; exact hxpos)
      rw [hf_zero_eq_G] at hb
      have hb' : ‖G x‖ ≤ c * x^2 := by
        rw [Real.norm_eq_abs] at hb
        have hxr : x ^ (2:ℝ) = x^2 := Real.rpow_two x
        rw [hxr] at hb
        rw [abs_of_nonneg (sq_nonneg x)] at hb
        exact hb
      rw [f_modif_eq_Ioo x hx]
      have hc_le : c ≤ max c 0 := le_max_left _ _
      have hx2nn : 0 ≤ x^2 := sq_nonneg x
      calc ‖G x‖ ≤ c * x^2 := hb'
        _ ≤ (max c 0 + M / δ'^2 + 1) * x^2 := by
          apply mul_le_mul_of_nonneg_right _ hx2nn
          linarith [le_max_left c 0, hMnn, sq_nonneg δ', div_nonneg hMnn (sq_nonneg δ')]
    · have hxmem : x ∈ Set.Icc δ' 1 := ⟨le_of_not_gt hlt, le_of_lt hx1⟩
      rw [f_modif_eq_Ioo x hx]
      have h1 := hMbound x hxmem
      have hxge : δ' ≤ x := le_of_not_gt hlt
      have hδ'2 : 0 < δ'^2 := by positivity
      have hsq : δ'^2 ≤ x^2 := by nlinarith [hδ'pos, hxge]
      have hstep : M ≤ (M / δ'^2) * x^2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ'2]
        calc M * δ'^2 = M * δ'^2 := rfl
          _ ≤ M * x^2 := by exact mul_le_mul_of_nonneg_left hsq hMnn
      have h2 : (M / δ'^2) * x^2 ≤ (max c 0 + M / δ'^2 + 1) * x^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
        linarith [le_max_right c 0]
      exact le_trans h1 (le_trans hstep h2)

lemma f_modif_atTop_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℝ, 0 < p ∧
      ∀ x : ℝ, 1 ≤ x → ‖P.f_modif x‖ ≤ C * Real.exp (-p * x) := by
  obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub 0
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨c, hc⟩ := hO
  rw [Filter.eventually_atTop] at hc
  obtain ⟨X, hX⟩ := hc
  have hXb : ∀ x : ℝ, X ≤ x →
      ‖HurwitzZeta.evenKernel 0 x - 1‖ ≤ c * Real.exp (-p * x) := by
    intro x hx
    have h := hX x hx
    simpa [Real.norm_eq_abs, abs_exp] using h
  set X' : ℝ := max X 1 with hX'def
  have hX'1 : (1:ℝ) ≤ X' := le_max_right X 1
  -- compact bound on [1, X']
  have hcont : ContinuousOn (fun x : ℝ => ‖HurwitzZeta.evenKernel 0 x - 1‖) (Set.Icc 1 X') := by
    have h1 : ContinuousOn (fun x : ℝ => HurwitzZeta.evenKernel 0 x - 1) (Set.Icc (1:ℝ) X') := by
      have hk : ContinuousOn (HurwitzZeta.evenKernel 0) (Set.Ioi (0:ℝ)) :=
        HurwitzZeta.continuousOn_evenKernel 0
      exact (hk.mono (fun x hx => by rw [Set.mem_Icc] at hx; rw [Set.mem_Ioi]; linarith [hx.1])).sub
        continuousOn_const
    exact h1.norm
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set M : ℝ := max M0 0 with hMdef
  have hMnn : 0 ≤ M := le_max_right _ _
  have hMbound : ∀ x ∈ Set.Icc (1:ℝ) X', ‖HurwitzZeta.evenKernel 0 x - 1‖ ≤ M := by
    intro x hx
    have h1 : ‖HurwitzZeta.evenKernel 0 x - 1‖ ≤ M0 := by simpa using hM0 x hx
    exact le_trans h1 (le_max_left _ _)
  refine ⟨max (max c 0) (M * Real.exp (p * X')) + 1, by positivity, p, hp, ?_⟩
  intro x hx1
  by_cases hxX : x ≤ X'
  · -- x in [1, X']
    have hxmem : x ∈ Set.Icc (1:ℝ) X' := ⟨hx1, hxX⟩
    have hnorm : ‖P.f_modif x‖ ≤ M := by
      rcases eq_or_lt_of_le hx1 with hxe | hxg
      · rw [← hxe, f_modif_one, norm_zero]
        exact hMnn
      · rw [f_modif_eq_Ioi x hxg]
        have : ‖(HurwitzZeta.evenKernel 0 x : ℂ) - 1‖ = ‖HurwitzZeta.evenKernel 0 x - 1‖ := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
        rw [this]
        exact hMbound x hxmem
    have hexp : (1:ℝ) ≤ Real.exp (p * X') * Real.exp (-p * x) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith [hp, hxX]
    have hMle : M ≤ M * (Real.exp (p * X') * Real.exp (-p * x)) := by
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * (Real.exp (p * X') * Real.exp (-p * x)) := by
            exact mul_le_mul_of_nonneg_left hexp hMnn
    have hrew : M * (Real.exp (p * X') * Real.exp (-p * x)) = M * Real.exp (p * X') * Real.exp (-p * x) := by ring
    refine le_trans hnorm (le_trans hMle ?_)
    rw [hrew]
    have hle : M * Real.exp (p * X') ≤ max (max c 0) (M * Real.exp (p * X')) + 1 := by
      have := le_max_right (max c 0) (M * Real.exp (p * X'))
      linarith
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  · -- x ≥ X'
    have hxX' : X' ≤ x := le_of_not_ge hxX
    have hxXle : X ≤ x := le_trans (le_max_left X 1) hxX'
    rcases eq_or_lt_of_le hx1 with hxe | hxg
    · rw [← hxe, f_modif_one, norm_zero]
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
    · rw [f_modif_eq_Ioi x hxg]
      have hcast : ‖(HurwitzZeta.evenKernel 0 x : ℂ) - 1‖ = ‖HurwitzZeta.evenKernel 0 x - 1‖ := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
      rw [hcast]
      have hb := hXb x hxXle
      have hc_le : c ≤ max c 0 := le_max_left c 0
      have hc_le' : max c 0 ≤ max (max c 0) (M * Real.exp (p * X')) + 1 := by
        have := le_max_left (max c 0) (M * Real.exp (p * X')); linarith
      calc ‖HurwitzZeta.evenKernel 0 x - 1‖ ≤ c * Real.exp (-p * x) := hb
        _ ≤ (max c 0) * Real.exp (-p * x) :=
            mul_le_mul_of_nonneg_right hc_le (Real.exp_pos _).le
        _ ≤ (max (max c 0) (M * Real.exp (p * X')) + 1) * Real.exp (-p * x) :=
            mul_le_mul_of_nonneg_right hc_le' (Real.exp_pos _).le

end ZC
