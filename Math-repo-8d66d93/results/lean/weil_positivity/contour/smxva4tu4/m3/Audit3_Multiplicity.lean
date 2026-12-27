import Audit2_CritLine

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff

open Classical

namespace WeilAudit

open WeilEF WeilContour

section MultiplicityAudit

/-- The missing extra hypothesis for the literal distinct-zero formula: simplicity of all
nontrivial zeros of `ζ`. -/
def SimpleNontrivialZeros : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → zetaZeroMult ρ = 1

/-- The multiplicity-weighted zero side of the explicit formula (3.1):
each distinct nontrivial zero `ρ` in the ball `|ρ| ≤ T` is repeated according to its
order of vanishing `zetaZeroMult ρ`. -/
noncomputable def zeroSide31Mult (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  Phi g 1 + Phi g 0 -
    ∑ ρ ∈ zeroSet T, (zetaZeroMult ρ : ℂ) * Phi g ρ

/-- The **multiplicity-corrected** explicit formula (3.1): this is what the residue
theorem / Hadamard product actually yields, because the residue of `-ζ'/ζ` at a zero
`ρ` is its multiplicity. -/
def ExplicitFormula31Mult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => zeroSide31Mult g T) atTop
      (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ))

/-- The multiplicity defect of the literal zero side: the difference between the
multiplicity-weighted sum and the distinct-zero sum. -/
noncomputable def multiplicityDefect (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ zeroSet T, ((zetaZeroMult ρ : ℂ) - 1) * Phi g ρ

lemma zeroSide31Mult_eq_zeroSide31_sub_defect (g : ℝ → ℝ) (T : ℝ) :
    zeroSide31Mult g T = zeroSide31 g T - multiplicityDefect g T := by
  unfold zeroSide31Mult zeroSide31 multiplicityDefect
  have h : ∑ ρ ∈ zeroSet T, (zetaZeroMult ρ : ℂ) * Phi g ρ =
      ∑ ρ ∈ zeroSet T, Phi g ρ +
        ∑ ρ ∈ zeroSet T, ((zetaZeroMult ρ : ℂ) - 1) * Phi g ρ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro ρ _
    ring
  rw [h]
  ring

/-- If all nontrivial zeros are simple, the literal (distinct-zero) zero side and the
multiplicity-weighted zero side coincide at every truncation `T`. -/
lemma zeroSide31Mult_eq_zeroSide31_of_simple (g : ℝ → ℝ) (T : ℝ)
    (hsimple : ∀ ρ : ℂ, NontrivialZero ρ → zetaZeroMult ρ = 1) :
    zeroSide31Mult g T = zeroSide31 g T := by
  unfold zeroSide31Mult zeroSide31
  congr 1
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  rw [mem_zeroSet] at hρ
  rw [hsimple ρ hρ.2]
  simp

/-- The literal explicit formula follows from the multiplicity-corrected formula plus
simplicity of all nontrivial zeros. -/
theorem explicitFormula31_of_simple_of_mult (hMult : ExplicitFormula31Mult)
    (hsimple : ∀ ρ : ℂ, NontrivialZero ρ → zetaZeroMult ρ = 1) :
    ExplicitFormula31 := by
  intro g hg
  have h := hMult g hg
  have hfun : (fun T : ℝ => zeroSide31Mult g T) = fun T : ℝ => zeroSide31 g T := by
    funext T
    exact zeroSide31Mult_eq_zeroSide31_of_simple g T hsimple
  rw [hfun] at h
  exact h

/-- Conversely, simplicity turns the literal formula into the multiplicity-corrected
formula. -/
theorem explicitFormula31Mult_of_simple (h : ExplicitFormula31)
    (hsimple : ∀ ρ : ℂ, NontrivialZero ρ → zetaZeroMult ρ = 1) :
    ExplicitFormula31Mult := by
  intro g hg
  have hfun : (fun T : ℝ => zeroSide31Mult g T) = fun T : ℝ => zeroSide31 g T := by
    funext T
    exact zeroSide31Mult_eq_zeroSide31_of_simple g T hsimple
  rw [hfun]
  exact h g hg

/-- The literal explicit formula follows from the multiplicity-corrected formula together
with vanishing of the multiplicity defect. -/
theorem explicitFormula31_of_mult_of_defect (hMult : ExplicitFormula31Mult)
    (hdefect : ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => multiplicityDefect g T) atTop (𝓝 0)) :
    ExplicitFormula31 := by
  intro g hg
  have h := (hMult g hg).add (hdefect g hg)
  have hfun : (fun T : ℝ => zeroSide31Mult g T + multiplicityDefect g T) =
      fun T : ℝ => zeroSide31 g T := by
    funext T
    rw [zeroSide31Mult_eq_zeroSide31_sub_defect]
    ring
  rw [hfun] at h
  simpa using h

/-- Conversely, vanishing of the multiplicity defect upgrades the literal formula to the
multiplicity-corrected one. -/
theorem explicitFormula31Mult_of_defect (h : ExplicitFormula31)
    (hdefect : ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => multiplicityDefect g T) atTop (𝓝 0)) :
    ExplicitFormula31Mult := by
  intro g hg
  have h1 := (h g hg).sub (hdefect g hg)
  have hfun : (fun T : ℝ => zeroSide31 g T - multiplicityDefect g T) =
      fun T : ℝ => zeroSide31Mult g T := by
    funext T
    rw [zeroSide31Mult_eq_zeroSide31_sub_defect]
  rw [hfun] at h1
  simpa using h1

/-- Package: the literal formula is equivalent to the multiplicity-corrected formula
modulo vanishing of the defect. -/
theorem explicitFormula31_iff_mult_of_defect
    (hdefect : ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => multiplicityDefect g T) atTop (𝓝 0)) :
    ExplicitFormula31 ↔ ExplicitFormula31Mult :=
  ⟨fun h => explicitFormula31Mult_of_defect h hdefect, fun h => explicitFormula31_of_mult_of_defect h hdefect⟩

end MultiplicityAudit

end WeilAudit
