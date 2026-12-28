/-
  Paper C, "Quantum channels on Krein spaces": the finite-dimensional core of §4–§6.

  Model.  On `Fin p ⊕ Fin q` (index `Sum.inl i` = `+`, `Sum.inr j` = `−`) put the Krein form
  `η = diag(1_p, −1_q) = fromBlocks 1 0 0 (−1)`.  A block matrix `D = fromBlocks A B C D'`
  represents a density candidate whose `+`–`+` block is `A` and `−`–`−` block is `D'`; the
  paper's `Tr(P₋ D)` is `Tr D'`.

  Main results.
  * `trace_eta_blocks`  :  `Tr(η D) = Tr A − Tr D'`.
  * `ghost_content`     :  `Tr(η D) = 1 → Tr D − 1 = 2 Tr D'`   (`= 2 Tr(P₋ D)`).
  * `ghost_content_nonneg`     :  `A, D' ⪰ 0 → 0 ≤ Tr D − 1`.
  * `ghost_content_eq_zero_iff`:  `A, D' ⪰ 0, Tr(η D) = 1 → (Tr D = 1 ↔ D' = 0)`
                                  (equality iff no negative-norm component).
  * `no_maximally_mixed`       :  `p = q → ¬ ∃ c, Tr(η (c • 1)) = 1`.
  * `no_positive_maximally_mixed` : `p ≤ q → ¬ ∃ c > 0, Tr(η (c • 1)) = 1`.
  * `maximally_mixed_exists`   :  `q < p → Tr(η ((p−q)⁻¹ • 1)) = 1`.

  Everything is over `ℝ`: `Matrix.PosSemidef` needs a `PartialOrder` on the scalar and `ℂ` has
  none in this Mathlib version, so the formalisation is in the real (symmetric) sector.  The
  trace identities themselves need no symmetry of `D` and are stated for arbitrary real blocks.
-/
import Mathlib

set_option autoImplicit false

noncomputable section

namespace KreinChannels

open Matrix

variable {p q : ℕ}

/-! ## The Krein form and the block trace -/

/-- The Krein form of signature `(p,q)`: `η = diag(1_p, -1_q)` on `Fin p ⊕ Fin q`. -/
def eta (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- The trace of a block matrix is the sum of the traces of its two diagonal blocks. -/
theorem trace_fromBlocks {l m : Type*} [Fintype l] [Fintype m]
    (A : Matrix l l ℝ) (B : Matrix l m ℝ) (C : Matrix m l ℝ) (D : Matrix m m ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- `Tr η = p − q`. -/
theorem trace_eta (p q : ℕ) : (eta p q).trace = (p : ℝ) - (q : ℝ) := by
  rw [eta, trace_fromBlocks]
  simp
  ring

/-- **Target 1** (paper C §6): for `D = fromBlocks A B C D'`,
`Tr(η D) = Tr A − Tr D'`.  No symmetry of `D` is needed. -/
theorem trace_eta_blocks (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin p) ℝ) (D' : Matrix (Fin q) (Fin q) ℝ) :
    (eta p q * Matrix.fromBlocks A B C D').trace = A.trace - D'.trace := by
  rw [eta, Matrix.fromBlocks_multiply]
  rw [trace_fromBlocks]
  simp [sub_eq_add_neg]

/-! ## Ghost content -/

/-- **Target 2** (paper C §6, `rem:normalisation`): a Krein state `Tr(η D) = 1` has
ghost content `Tr D − 1 = 2 Tr(P₋ D)`, here `Tr(P₋ D) = Tr D'`. -/
theorem ghost_content (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin p) ℝ) (D' : Matrix (Fin q) (Fin q) ℝ)
    (h : (eta p q * Matrix.fromBlocks A B C D').trace = 1) :
    (Matrix.fromBlocks A B C D').trace - 1 = 2 * D'.trace := by
  have h1 : (Matrix.fromBlocks A B C D').trace = A.trace + D'.trace := trace_fromBlocks A B C D'
  have h2 : (eta p q * Matrix.fromBlocks A B C D').trace = A.trace - D'.trace :=
    trace_eta_blocks A B C D'
  linarith

/-- **Target 3** (paper C §6, `rem:normalisation`): for a state whose diagonal blocks are
positive semidefinite the ghost content is nonnegative, `0 ≤ Tr D − 1 = 2 Tr D'`.
(The hypothesis `A ⪰ 0` is part of the physical setting; the inequality itself only uses
`D' ⪰ 0`.) -/
theorem ghost_content_nonneg (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin p) ℝ) (D' : Matrix (Fin q) (Fin q) ℝ)
    (h : (eta p q * Matrix.fromBlocks A B C D').trace = 1)
    (_hA : A.PosSemidef) (hD : D'.PosSemidef) :
    0 ≤ (Matrix.fromBlocks A B C D').trace - 1 := by
  rw [ghost_content A B C D' h]
  have htr : 0 ≤ D'.trace := hD.trace_nonneg
  linarith

/-- The equality case of `rem:normalisation`: for a state with `D' ⪰ 0`, `Tr D = 1` holds
exactly when the negative-norm block vanishes (`Tr(P₋ D) = 0 ↔ P₋ D = 0`). -/
theorem ghost_content_eq_zero_iff (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin p) ℝ) (D' : Matrix (Fin q) (Fin q) ℝ)
    (h : (eta p q * Matrix.fromBlocks A B C D').trace = 1) (hD : D'.PosSemidef) :
    (Matrix.fromBlocks A B C D').trace = 1 ↔ D' = 0 := by
  have h2 : (Matrix.fromBlocks A B C D').trace - 1 = 2 * D'.trace := ghost_content A B C D' h
  constructor
  · intro h1
    have htr : D'.trace = 0 := by linarith
    exact hD.trace_eq_zero_iff.mp htr
  · intro h0
    have htr : D'.trace = 0 := by rw [h0, Matrix.trace_zero]
    linarith

/-- For a genuine Krein state with `D' ⪰ 0`, the positive-norm block carries trace
`Tr A = 1 + Tr D' ≥ 1` (the block form of the `(1,1)` margin of paper E §2). -/
theorem trace_A_ge_one (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin p) ℝ) (D' : Matrix (Fin q) (Fin q) ℝ)
    (h : (eta p q * Matrix.fromBlocks A B C D').trace = 1) (hD : D'.PosSemidef) :
    1 ≤ A.trace := by
  have h2 : (eta p q * Matrix.fromBlocks A B C D').trace = A.trace - D'.trace :=
    trace_eta_blocks A B C D'
  have htr : 0 ≤ D'.trace := hD.trace_nonneg
  linarith

/-! ## The maximally mixed state -/

/-- `Tr(η (c • 1)) = c (p − q)`: the Krein trace of a scalar multiple of the identity. -/
theorem trace_eta_smul_one (c : ℝ) :
    (eta p q * (c • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ))).trace
      = c * ((p : ℝ) - (q : ℝ)) := by
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_one, trace_eta]

/-- **Target 4** (paper C, `rem:nomaxmixed`): for `p = q` there is no `c : ℝ` with
`Tr(η (c • 1)) = 1`; the Krein trace is always `c (p − q) = 0`. -/
theorem no_maximally_mixed (hpq : p = q) :
    ¬ ∃ c : ℝ, (eta p q * (c • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ))).trace = 1 := by
  rintro ⟨c, hc⟩
  rw [trace_eta_smul_one] at hc
  have hzero : (p : ℝ) - (q : ℝ) = 0 := by rw [hpq]; ring
  rw [hzero, mul_zero] at hc
  exact zero_ne_one hc

/-- `rem:nomaxmixed`, the form in which the paper states it: for `p ≤ q` there is no maximally
mixed Krein state — no *positive* `c` with `Tr(η (c • 1)) = 1`, a state needing `c > 0`. -/
theorem no_positive_maximally_mixed (hpq : p ≤ q) :
    ¬ ∃ c : ℝ, 0 < c ∧
      (eta p q * (c • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ))).trace = 1 := by
  rintro ⟨c, hcpos, hc⟩
  rw [trace_eta_smul_one] at hc
  have hcast : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  have hle : c * ((p : ℝ) - (q : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcpos) (by linarith)
  linarith

/-- **Target 5** (paper C, `rem:nomaxmixed`): for `q < p` the value `c = 1/(p − q)` normalises
the maximally mixed candidate, `Tr(η (c • 1)) = 1`. -/
theorem maximally_mixed_exists (hqp : q < p) :
    (eta p q * ((((p : ℝ) - (q : ℝ))⁻¹) •
      (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ))).trace = 1 := by
  rw [trace_eta_smul_one]
  have hcast : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
  have hne : (p : ℝ) - (q : ℝ) ≠ 0 := by linarith
  field_simp

/-- Existence form of Target 5: for `q < p` some `c` normalises `c • 1`. -/
theorem maximally_mixed_exists' (hqp : q < p) :
    ∃ c : ℝ, (eta p q * (c • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ))).trace = 1 :=
  ⟨_, maximally_mixed_exists hqp⟩

/-- The normalising constant `c = 1/(p − q)` is positive when `q < p`. -/
theorem maximally_mixed_pos (hqp : q < p) : 0 < ((p : ℝ) - (q : ℝ))⁻¹ := by
  have hcast : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
  have hne : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by linarith
  exact inv_pos.mpr hne

/-- For `q < p`, `D = c • 1` with `c = 1/(p − q)` is positive semidefinite, hence a legitimate
Krein state `Tr(η D) = 1`. -/
theorem maximally_mixed_posSemidef (hqp : q < p) :
    ((((p : ℝ) - (q : ℝ))⁻¹) •
      (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (le_of_lt (maximally_mixed_pos hqp))

/-- For `q < p` the normalisation of a maximally mixed state is unique: `Tr(η (c • 1)) = 1`
forces `c = 1/(p − q)`. -/
theorem maximally_mixed_unique (hqp : q < p) (c : ℝ)
    (hc : (eta p q * (c • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ))).trace = 1) :
    c = ((p : ℝ) - (q : ℝ))⁻¹ := by
  rw [trace_eta_smul_one] at hc
  have hcast : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
  have hne : (p : ℝ) - (q : ℝ) ≠ 0 := by linarith
  field_simp at hc ⊢
  linarith

/-! ## The Krein structure itself, and rank-one states -/

/-- `η` is an involution, `η * η = 1`: this is what makes `η` a Krein structure. -/
theorem eta_mul_eta (p q : ℕ) : eta p q * eta p q = 1 := by
  rw [eta, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- `η` is symmetric, `ηᵀ = η`. -/
theorem eta_transpose (p q : ℕ) : (eta p q)ᵀ = eta p q := by
  rw [eta, Matrix.fromBlocks_transpose]
  simp

/-- Paper C, `lem:modulus`: for a state `ρ = η D` with `D ⪰ 0` (real symmetric), the ordinary
adjoint satisfies `ρᵀ ρ = D η² D = D²`. -/
theorem modulus (D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (hD : D.PosSemidef) :
    (eta p q * D)ᵀ * (eta p q * D) = D * D := by
  have hsym : Dᵀ = D := by
    ext i j
    simpa using hD.isHermitian.apply i j
  calc (eta p q * D)ᵀ * (eta p q * D) = (Dᵀ * (eta p q)ᵀ) * (eta p q * D) := by
        rw [Matrix.transpose_mul]
    _ = (D * eta p q) * (eta p q * D) := by rw [hsym, eta_transpose]
    _ = D * (eta p q * eta p q) * D := by simp only [Matrix.mul_assoc]
    _ = D * 1 * D := by rw [eta_mul_eta]
    _ = D * D := by rw [Matrix.mul_one]

/-- A state `ρ = η D` with `D ⪰ 0` is Krein-self-adjoint: `η ρᵀ η = ρ`
(paper C, the cone lemma behind `thm:states`). -/
theorem krein_selfAdjoint (D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (hD : D.PosSemidef) :
    eta p q * (eta p q * D)ᵀ * eta p q = eta p q * D := by
  have hsym : Dᵀ = D := by
    ext i j
    simpa using hD.isHermitian.apply i j
  rw [Matrix.transpose_mul, eta_transpose, hsym]
  simp only [Matrix.mul_assoc]
  rw [eta_mul_eta, Matrix.mul_one]

/-- The Krein trace of the rank-one matrix `|v⟩⟨v|` is the Krein norm `[v,v] = vᵀ η v`. -/
theorem trace_eta_vecMulVec (v : Fin p ⊕ Fin q → ℝ) :
    (eta p q * Matrix.vecMulVec v v).trace = v ⬝ᵥ (eta p q *ᵥ v) := by
  rw [Matrix.trace_mul_comm, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  have h : v ᵥ* eta p q = eta p q *ᵥ v := by
    conv_lhs => rw [← eta_transpose]
    rw [Matrix.vecMul_transpose]
  rw [h]

/-- Paper C, `thm:states`: every `η|v⟩⟨v|` with `[v,v] = 1` is a Krein state
(`D = |v⟩⟨v| ⪰ 0` and `Tr(η D) = 1`). -/
theorem vec_state (v : Fin p ⊕ Fin q → ℝ) (hv : v ⬝ᵥ (eta p q *ᵥ v) = 1) :
    (Matrix.vecMulVec v v).PosSemidef ∧ (eta p q * Matrix.vecMulVec v v).trace = 1 := by
  refine ⟨?_, ?_⟩
  · simpa using Matrix.posSemidef_vecMulVec_self_star v
  · rw [trace_eta_vecMulVec, hv]

/-! ## Convexity and non-emptiness of the state set -/

/-- Paper C, `thm:states`: the set of Krein states is convex. -/
theorem states_convex (D₁ D₂ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h1 : D₁.PosSemidef) (h2 : D₂.PosSemidef)
    (htr1 : (eta p q * D₁).trace = 1) (htr2 : (eta p q * D₂).trace = 1) :
    (t • D₁ + (1 - t) • D₂).PosSemidef ∧
      (eta p q * (t • D₁ + (1 - t) • D₂)).trace = 1 := by
  constructor
  · exact (h1.smul ht0).add (h2.smul (by linarith))
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, htr1, htr2, smul_eq_mul, smul_eq_mul]
    ring

/-- A diagonal matrix written in block form. -/
theorem diagonal_eq_fromBlocks (d : Fin p ⊕ Fin q → ℝ) :
    Matrix.diagonal d
      = Matrix.fromBlocks (Matrix.diagonal fun i => d (Sum.inl i)) 0 0
          (Matrix.diagonal fun j => d (Sum.inr j)) := by
  rw [Matrix.fromBlocks_diagonal]
  congr 1
  funext k
  cases k <;> rfl

/-- `Tr(η D)` for a diagonal `D = diag d`:
`∑_{i} d(+,i) − ∑_{j} d(−,j)`. -/
theorem trace_eta_diagonal (d : Fin p ⊕ Fin q → ℝ) :
    (eta p q * Matrix.diagonal d).trace
      = (∑ i, d (Sum.inl i)) - (∑ j, d (Sum.inr j)) := by
  rw [diagonal_eq_fromBlocks, trace_eta_blocks, Matrix.trace_diagonal, Matrix.trace_diagonal]

/-- Paper C, `thm:states`: the state set is non-empty whenever `d₊ = p ≥ 1`; explicitly,
`D = |e₊⟩⟨e₊|` for a single `+` index is a state. -/
theorem states_nonempty (hp : 0 < p) :
    ∃ D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ,
      D.PosSemidef ∧ (eta p q * D).trace = 1 := by
  classical
  obtain ⟨i₀⟩ : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  refine ⟨Matrix.diagonal (fun k => if k = Sum.inl i₀ then (1 : ℝ) else 0), ?_, ?_⟩
  · refine Matrix.PosSemidef.diagonal fun k => ?_
    split_ifs <;> norm_num
  · rw [trace_eta_diagonal]
    have h₁ : (∑ i : Fin p,
        (if (Sum.inl i : Fin p ⊕ Fin q) = Sum.inl i₀ then (1 : ℝ) else 0)) = 1 := by
      simp
    have h₂ : (∑ j : Fin q,
        (if (Sum.inr j : Fin p ⊕ Fin q) = Sum.inl i₀ then (1 : ℝ) else 0)) = 0 := by
      simp
    rw [h₁, h₂]
    ring

/-- Paper C, `thm:states`: if `d₊ = 0` there is no state — `Tr(η D) = −Tr D' ≤ 0` for a state
with `D' ⪰ 0`. -/
theorem no_state_fin_zero (A : Matrix (Fin 0) (Fin 0) ℝ) (B : Matrix (Fin 0) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin 0) ℝ) (D' : Matrix (Fin q) (Fin q) ℝ) (hD : D'.PosSemidef) :
    ¬ (eta 0 q * Matrix.fromBlocks A B C D').trace = 1 := by
  rw [trace_eta_blocks]
  have h0 : A.trace = 0 := by simp
  have hle : 0 ≤ D'.trace := hD.trace_nonneg
  intro h
  rw [h0] at h
  linarith

end KreinChannels

/-! ## Axiom audit -/

#print axioms KreinChannels.trace_fromBlocks
#print axioms KreinChannels.trace_eta
#print axioms KreinChannels.trace_eta_blocks
#print axioms KreinChannels.ghost_content
#print axioms KreinChannels.ghost_content_nonneg
#print axioms KreinChannels.ghost_content_eq_zero_iff
#print axioms KreinChannels.trace_A_ge_one
#print axioms KreinChannels.trace_eta_smul_one
#print axioms KreinChannels.no_maximally_mixed
#print axioms KreinChannels.no_positive_maximally_mixed
#print axioms KreinChannels.maximally_mixed_exists
#print axioms KreinChannels.maximally_mixed_exists'
#print axioms KreinChannels.maximally_mixed_pos
#print axioms KreinChannels.maximally_mixed_posSemidef
#print axioms KreinChannels.maximally_mixed_unique
#print axioms KreinChannels.eta_mul_eta
#print axioms KreinChannels.eta_transpose
#print axioms KreinChannels.modulus
#print axioms KreinChannels.krein_selfAdjoint
#print axioms KreinChannels.trace_eta_vecMulVec
#print axioms KreinChannels.vec_state
#print axioms KreinChannels.states_convex
#print axioms KreinChannels.diagonal_eq_fromBlocks
#print axioms KreinChannels.trace_eta_diagonal
#print axioms KreinChannels.states_nonempty
#print axioms KreinChannels.no_state_fin_zero
