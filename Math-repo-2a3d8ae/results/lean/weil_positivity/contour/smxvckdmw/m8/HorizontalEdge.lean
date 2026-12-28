import FourierDecay
import Contour

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilFourier

open WeilEF

/-- Conjugation symmetry of `ζ'/ζ`, valid also at zeros (where both sides are `0`). -/
lemma logDeriv_riemannZeta_conj' (z : ℂ) :
    logDeriv riemannZeta (starRingEnd ℂ z) = starRingEnd ℂ (logDeriv riemannZeta z) := by
  by_cases hz : riemannZeta z = 0
  · have hz' : riemannZeta (starRingEnd ℂ z) = 0 := by
      rw [riemannZeta_conj, hz, map_zero]
    simp [logDeriv_apply, hz, hz']
  · exact WeilContour.logDeriv_riemannZeta_conj (z := z) hz

/-- The `-T` horizontal edge is the complex conjugate of the `+T` horizontal edge. -/
lemma horizontal_minus_eq_conj_plus (g : ℝ → ℝ) {a b T : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
        Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      = starRingEnd ℂ (∫ x in a..b,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I)) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  beta_reduce
  have harg : ((x : ℂ) + ((-T : ℝ) : ℂ) * I) =
      starRingEnd ℂ ((x : ℂ) + (T : ℂ) * I) := by
    simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [harg]
  rw [← Phi_conj g ((x : ℂ) + (T : ℂ) * I)]
  rw [logDeriv_riemannZeta_conj']
  simp [map_mul, map_neg]

/-- Vanishing of the `+T` horizontal edge at the standard line `Re s = 1/2`. -/
def HorizontalEdgeVanishingPlus : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ => ∫ x in (1 / 2)..c,
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
        Phi g ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0)

/-- Vanishing of both horizontal edges (`Im s = ±T`) at `Re s = 1/2`. -/
def HorizontalEdgeVanishing : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    (Tendsto (fun T : ℝ => ∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0)) ∧
    (Tendsto (fun T : ℝ => ∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0))

/-- The two horizontal edges are conjugate, so vanishing of one is equivalent to vanishing
of the other. -/
theorem horizontalEdgeVanishing_iff_plus :
    HorizontalEdgeVanishing ↔ HorizontalEdgeVanishingPlus := by
  constructor
  · intro h g hg c hc
    exact (h g hg c hc).2
  · intro h g hg c hc
    refine ⟨?_, h g hg c hc⟩
    have hc' := h g hg c hc
    have hconj : Tendsto (fun T : ℝ => starRingEnd ℂ (∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I))) atTop (𝓝 0) := by
      have h' := (Complex.continuous_conj.tendsto 0).comp hc'
      have hlim : starRingEnd ℂ (0 : ℂ) = 0 := by simp
      rw [hlim] at h'
      refine h'.congr ?_
      intro T
      simp only [Function.comp_def]
    refine hconj.congr ?_
    intro T
    exact (horizontal_minus_eq_conj_plus g (by linarith : (1 / 2 : ℝ) ≤ c)).symm

/-- Vanishing of both horizontal edges follows from any uniform polynomial growth bound
on `ζ'/ζ` in the closed strip `1/2 ≤ Re s ≤ c`. -/
theorem horizontalEdgeVanishing_of_poly_bound
    (h : ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ,
      ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ c →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A) :
    HorizontalEdgeVanishing := by
  rw [horizontalEdgeVanishing_iff_plus]
  intro g hg c hc
  obtain ⟨C, hC, A, hA⟩ := h c hc
  exact tendsto_horizontal_plus_of_poly_bound (C := C) (A := A) hg
    (by linarith : (1 / 2 : ℝ) ≤ c) hC
    (fun T hT σ h1 h2 => hA T hT σ h1 h2)

/-- Norm symmetry of `ζ'/ζ` at `σ + iT` and `σ - iT`. -/
lemma norm_logDeriv_riemannZeta_conj_arg (σ T : ℝ) :
    ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ =
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ := by
  have h : ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) =
      starRingEnd ℂ ((σ : ℂ) + (T : ℂ) * I) := by
    simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [h, logDeriv_riemannZeta_conj', norm_conj]

/-- Version of the preceding corollary with the `-T` bound. -/
theorem horizontalEdgeVanishing_of_poly_bound_minus
    (h : ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ,
      ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ c →
        ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ C * T ^ A) :
    HorizontalEdgeVanishing := by
  rw [horizontalEdgeVanishing_iff_plus]
  intro g hg c hc
  obtain ⟨C, hC, A, hA⟩ := h c hc
  refine tendsto_horizontal_plus_of_poly_bound (C := C) (A := A) hg
    (by linarith : (1 / 2 : ℝ) ≤ c) hC ?_
  intro T hT σ h1 h2
  rw [norm_logDeriv_riemannZeta_conj_arg]
  exact hA T hT σ h1 h2

end WeilFourier
