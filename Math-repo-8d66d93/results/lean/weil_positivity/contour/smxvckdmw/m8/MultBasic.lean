import Contour
import ZeroCounting

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- All nontrivial zeros of `ζ` are simple. -/
def SimpleNontrivialZeros : Prop :=
  ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → analyticOrderNatAt riemannZeta ρ = 1

/-- Multiplicity of a zero, viewed as a complex coefficient. -/
noncomputable def zeroMult (ρ : ℂ) : ℂ :=
  (analyticOrderNatAt riemannZeta ρ : ℂ)

/-- Multiplicity-weighted Riemann–von Mangoldt zero-counting bound:
the sum of multiplicities of nontrivial zeros in the ball `|ρ| ≤ T` is `O(T log T)`. -/
def MultZeroCountingBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ((∑ ρ ∈ zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ C * T * Real.log T

/-- Simplicity of zeros implies that the multiplicity-weighted zero count is the cardinality. -/
lemma multZeroCountingBound_of_zeroCounting_of_simple
    (hN : WeilZeroConv.ZeroCountingBound) (hS : SimpleNontrivialZeros) :
    MultZeroCountingBound := by
  obtain ⟨C, hCpos, hN⟩ := hN
  refine ⟨C, hCpos, fun T hT => ?_⟩
  have hsum : (∑ ρ ∈ zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) =
      (zeroSet T).card := by
    calc (∑ ρ ∈ zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ)
        = ∑ _ρ ∈ zeroSet T, 1 := by
          refine Finset.sum_congr rfl ?_
          intro ρ hρ
          exact hS ρ (mem_zeroSet.mp hρ).2
      _ = (zeroSet T).card := by simp
  rw [hsum]
  exact hN T hT

/-- A multiplicity-weighted variant of `BallStripAgreement` (useful for contour shifts whose
residue sum carries multiplicities). -/
def BallStripAgreementMult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ =>
      (∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
        (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) atTop (𝓝 0)

end WeilCritLineRe
