import Leta

set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma mem_S_iff_CesaroG {P : PellData} {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    ε ∈ TwistedOpen.S P.r ↔ ∃ C : ℝ,
      Tendsto (CesaroG (setupOfPell P) ε) atTop (𝓝 C) := by
  constructor
  · intro hS
    obtain ⟨L, hL⟩ := (TwistedOpen_S_iff P ε).mp hS
    refine ⟨L * (setupOfPell P).Delta, (amplitude_iff_CesaroG (setupOfPell P) hε L).mp hL⟩
  · rintro ⟨C, hC⟩
    refine (TwistedOpen_S_iff P ε).mpr ⟨C / (setupOfPell P).Delta, ?_⟩
    have hΔ : (setupOfPell P).Delta ≠ 0 := ne_of_gt (setupOfPell P).Delta_pos
    have hC' : Tendsto (CesaroG (setupOfPell P) ε) atTop
        (𝓝 ((C / (setupOfPell P).Delta) * (setupOfPell P).Delta)) := by
      simpa [div_mul_cancel₀ C hΔ] using hC
    exact (amplitude_iff_CesaroG (setupOfPell P) hε (C / (setupOfPell P).Delta)).mpr hC'

lemma not_mem_S_of_divSet (P : PellData) {θ : Torus} (hθ : θ ∈ DivSet P) :
    varepsilonTorus θ ∉ TwistedOpen.S P.r := by
  intro hS
  have hε : IsBoundedTwist (varepsilonTorus θ) := bounded_of_torus θ
  obtain ⟨C, hC⟩ := (mem_S_iff_CesaroG hε).mp hS
  have hB : Tendsto (fun K : ℕ => B P K θ) atTop (𝓝 C) := by
    refine hC.congr (fun K => ?_)
    exact (B_eq_CesaroG P θ K).symm
  have hsup : Filter.limsup (fun K : ℕ => B P K θ) atTop = C := hB.limsup_eq
  have hinf : Filter.liminf (fun K : ℕ => B P K θ) atTop = C := hB.liminf_eq
  have hH0 := H0_pos P
  have hsup_ge : H0 P ≤ Filter.limsup (fun K : ℕ => B P K θ) atTop := hθ.1
  have hinf_le : Filter.liminf (fun K : ℕ => B P K θ) atTop ≤ 0 := hθ.2
  rw [hsup] at hsup_ge
  rw [hinf] at hinf_le
  linarith

lemma torusChar_ptR_eq_exp (θ : ℝ × ℝ) (n : ℤ × ℤ) :
    torusChar (ptR θ) n =
      Complex.exp (2 * Real.pi * Complex.I *
        ((θ.1 * n.1 + θ.2 * n.2 : ℝ) : ℂ)) := by
  rw [torusChar_eq_fourier]
  have h1 : (fourier (T := 1) n.1 (ptR θ).1 : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (θ.1 : ℂ)) := by
    change (fourier (T := 1) n.1 (θ.1 : AddT) : ℂ) = _
    rw [fourier_coe_apply]
    norm_num
  have h2 : (fourier (T := 1) n.2 (ptR θ).2 : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (n.2 : ℂ) * (θ.2 : ℂ)) := by
    change (fourier (T := 1) n.2 (θ.2 : AddT) : ℂ) = _
    rw [fourier_coe_apply]
    norm_num
  rw [h1, h2, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma torusChar_ptR_re (θ : ℝ × ℝ) (n : ℤ × ℤ) :
    (torusChar (ptR θ) n).re =
      Real.cos (2 * Real.pi * (θ.1 * n.1 + θ.2 * n.2)) := by
  rw [torusChar_ptR_eq_exp]
  have h : (2 * Real.pi * Complex.I * ((θ.1 * n.1 + θ.2 * n.2 : ℝ) : ℂ)) =
      ((2 * Real.pi * (θ.1 * n.1 + θ.2 * n.2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

lemma exists_analytic_twist_not_mem_S (P : PellData) :
    ∃ w : ℝ × ℝ, (∃ F : ℝ × ℝ → ℝ,
        AnalyticOnNhd ℝ F Set.univ ∧
          ∀ n : ℤ × ℤ, Real.cos (2 * Real.pi * (w.1 * n.1 + w.2 * n.2)) = F (n.1, n.2)) ∧
      (fun n : ℤ × ℤ => Real.cos (2 * Real.pi * (w.1 * n.1 + w.2 * n.2))) ∉ TwistedOpen.S P.r := by
  have hne : (DivSet P).Nonempty := (DivSet_dense P).nonempty
  obtain ⟨θ, hθ⟩ := hne
  obtain ⟨w1, hw1⟩ := QuotientAddGroup.mk_surjective θ.1
  obtain ⟨w2, hw2⟩ := QuotientAddGroup.mk_surjective θ.2
  let w : ℝ × ℝ := (w1, w2)
  have hw : ptR w = θ := by
    ext
    · exact hw1
    · exact hw2
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    (2 * Real.pi * w1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * Real.pi * w2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hLapply : ∀ x : ℝ × ℝ, L x = 2 * Real.pi * (w1 * x.1 + w2 * x.2) := by
    intro x
    simp [L]
    ring
  let F : ℝ × ℝ → ℝ := fun x => Real.cos (L x)
  have hF : AnalyticOnNhd ℝ F Set.univ := by
    have hLin : AnalyticOnNhd ℝ L Set.univ := L.analyticOnNhd Set.univ
    have hcomp := (Real.analyticOnNhd_cos (s := Set.univ)).comp hLin
      (Set.mapsTo_univ L Set.univ)
    simpa [F, Function.comp_def] using hcomp
  let ε : ℤ × ℤ → ℝ := fun n => Real.cos (2 * Real.pi * (w1 * n.1 + w2 * n.2))
  have hεeq : ε = varepsilonTorus θ := by
    funext n
    unfold ε varepsilonTorus
    rw [← hw, torusChar_ptR_re]
  refine ⟨w, ⟨F, hF, fun n => ?_⟩, ?_⟩
  · simp only [F, hLapply, w]
  · have hεeq2 : (fun n : ℤ × ℤ => Real.cos (2 * Real.pi * (w.1 * n.1 + w.2 * n.2))) = ε := by
      funext n
      simp [ε, w]
    rw [hεeq2, hεeq]
    exact not_mem_S_of_divSet P hθ

end T7

end
