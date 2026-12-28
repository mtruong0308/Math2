/-
  ==============================================================================
  B08_01_Prop43.lean

  Swarm smy6knuxp, member m1 (direction d3).

  Self-contained Lean 4 formalization (import Mathlib only) of the algebraic
  content of paper Proposition 4.3 (B08-01):

    In the momentum-space convention with a symmetric bilinear vertex
    V_{ij}(p,q), G_0(p) ≠ 0, G_0(q) ≠ 0, G_1(p) = -α G_0(p)^2,
    G_1(q) = -α G_0(q)^2 and
      A0_j = (p_j G_0(p) + q_j G_0(q)) / (G_0(p) G_0(q)),
    the linearized Ward equation
      (p+q)^i V^(1)_{ij}(p,q) G_0(p)G_0(q)
        = p_j G_1(p) + q_j G_1(q)
          - A0_j (G_1(p)G_0(q) + G_0(p)G_1(q))
    reduces to
      A1_j := (p+q)^i V^(1)_{ij}(p,q) = α (p_j + q_j),
    and the momentum-independent pure-trace particular solution
    V^(1)_{ij} = α δ_{ij} has precisely this Ward source.

  Both statements are formalized in dimension 3.  The remaining prose claims
  ("local mass/φ² sector", "no traceless local operator is selected") are
  interpretational and are not formal statements.
  ==============================================================================
-/
import Mathlib
set_option maxHeartbeats 800000

namespace B0801Prop43

open Finset

/-- The tree-level Ward source `A0_j = (p_j G0(p) + q_j G0(q))/(G0(p)G0(q))`. -/
noncomputable def A0 (p q : Fin 3 → ℝ) (G0p G0q : ℝ) (j : Fin 3) : ℝ :=
  (p j * G0p + q j * G0q) / (G0p * G0q)

/-- The right-hand side of the linearized Ward equation at first order. -/
noncomputable def WardRHS (p q : Fin 3 → ℝ) (α G0p G0q : ℝ) (j : Fin 3) : ℝ :=
  p j * (-α * G0p ^ 2) + q j * (-α * G0q ^ 2)
    - A0 p q G0p G0q j *
        ((-α * G0p ^ 2) * G0q + G0p * (-α * G0q ^ 2))

/-- Proposition 4.3 core: the linearized Ward RHS divided by `G0(p)G0(q)` is
`α(p_j + q_j)`. -/
theorem prop_4_3_ward_source (p q : Fin 3 → ℝ) (α G0p G0q : ℝ)
    (hGp : G0p ≠ 0) (hGq : G0q ≠ 0) (j : Fin 3) :
    WardRHS p q α G0p G0q j / (G0p * G0q) = α * (p j + q j) := by
  unfold WardRHS A0
  field_simp [hGp, hGq]
  ring

/-- The pure-trace particular solution `V^{(1)}_{ij} = α δ_{ij}` has Ward source
`(p+q)^i V^{(1)}_{ij} = α(p_j + q_j)`. -/
theorem prop_4_3_pure_trace_solution (p q : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) :
    (∑ i : Fin 3, (p i + q i) * (if i = j then α else 0)) = α * (p j + q j) := by
  simp
  ring

end B0801Prop43

/-! ## Axiom audit -/
#print axioms B0801Prop43.prop_4_3_ward_source
#print axioms B0801Prop43.prop_4_3_pure_trace_solution
