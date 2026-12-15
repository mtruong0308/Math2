import Mathlib

/-!
# Paper C (`krein-channels.tex`), Lemma 1.3: the `η`-positive cone is the twist of the PSD cone

The paper's statement (`lem:cone`, printed 1.3):

> `{A : A^# = A, A ≥_η 0} = {η D : D ≥ 0, D = D*}`, and the map `D ↦ η D` is a linear
> bijection of the PSD cone onto it,

where `A^# = η A* η` is the `η`-adjoint and `A ≥_η 0` means `⟨x, η A x⟩ ≥ 0` for every `x`,
equivalently `η A ≥ 0` in the ordinary Hilbert sense.

Formalisation sector: real symmetric matrices.  This is a choice of witness, not a limit of
Mathlib: `ℂ` does carry a `PartialOrder` (`Complex.partialOrder`, and `open scoped
ComplexOrder` makes it a `StarOrderedRing`), so `Matrix.PosSemidef` can be stated over `ℂ`.
The statement below is made over `ℝ`, where `A* = Aᵀ`, because every witness in the paper is
a real symmetric matrix, so nothing in the statement of Lemma 1.3 is lost.  `η` is taken to be any real matrix with `ηᵀ = η` and
`η * η = 1` (a fundamental symmetry); the paper's `η = diag(1_p, -1_q)` is the instance at
the end of the file.

Contents:

* `etaAdjoint`, `EtaSelfAdjoint`, `EtaNonneg` — the paper's `A^#`, the condition `A^# = A`,
  and the relation `A ≥_η 0`.
* `etaSelfAdjoint_of_posSemidef` — the paper's remark that `η A ≥ 0` already forces
  `A^# = A` for a fundamental symmetry, so the self-adjointness clause in `A ≥_η 0` is
  implied by the positivity clause.
* `twist_etaSelfAdjoint`, `twist_posSemidef` — the two halves of the forward inclusion.
* `etaNonneg_iff_exists` — Lemma 1.3 as one equivalence.
* `etaCone_eq_twist` — Lemma 1.3 as the equality of sets.
* `twist_bijOn` — the "linear bijection" half, as `Set.BijOn (D ↦ η * D) {D | D ⪰ 0}
  {A | A^# = A ∧ A ≥_η 0}`.
* `transpose_eq_of_etaSelfAdjoint`, `twist_symm_bijOn` — the linear-algebra core with
  positivity dropped: `D ↦ η D` is a bijection from symmetric matrices onto
  `η`-self-adjoint ones.
* `etaPQ`, `etaPQ_transpose`, `etaPQ_mul_self`, `lemma13_PQ`, `lemma13_PQ_bijOn` — Lemma 1.3
  and the bijection for the paper's own `η = diag(1_p, -1_q)` on `Fin p ⊕ Fin q`.

Axioms of every theorem below are audited at the end of the file.
-/

open Matrix

namespace KreinCone

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The definitions -/

/-- The `η`-adjoint `A^# = η Aᵀ η` (the real form of the paper's `η A* η`). -/
def etaAdjoint (η A : Matrix n n ℝ) : Matrix n n ℝ := η * Aᵀ * η

/-- `A` is `η`-self-adjoint, `A^# = A`. -/
def EtaSelfAdjoint (η A : Matrix n n ℝ) : Prop := etaAdjoint η A = A

/-- `A ≥_η 0`: `A` is `η`-self-adjoint and `η A` is positive semidefinite (the paper's
"`⟨x, η A x⟩ ≥ 0` for every `x`", which for self-adjoint `η A` is `η A ≥ 0`). -/
def EtaNonneg (η A : Matrix n n ℝ) : Prop := EtaSelfAdjoint η A ∧ (η * A).PosSemidef

/-- The `η`-positive cone `{A : A^# = A, A ≥_η 0}`. -/
def etaCone (η : Matrix n n ℝ) : Set (Matrix n n ℝ) := {A | EtaNonneg η A}

/-- The ordinary PSD cone. -/
def psdCone (n : Type*) : Set (Matrix n n ℝ) := {D | D.PosSemidef}

/-- The twist `D ↦ η D`. -/
def twist (η : Matrix n n ℝ) : Matrix n n ℝ → Matrix n n ℝ := fun D => η * D

/-! ## Positivity already gives `η`-self-adjointness

The paper says of `A ≥_η 0`: "Since `η A` is then self-adjoint, this is equivalent to
`η A ≥ 0`".  That step, for a fundamental symmetry `η`: `(η A).PosSemidef` alone implies
`η Aᵀ η = A`. -/

/-- `η A ⪰ 0` implies `A^# = A`, for `η` a fundamental symmetry. -/
theorem etaSelfAdjoint_of_posSemidef {η A : Matrix n n ℝ}
    (hηT : ηᵀ = η) (hη2 : η * η = 1) (h : (η * A).PosSemidef) :
    EtaSelfAdjoint η A := by
  have hsym : (η * A)ᵀ = η * A := by
    ext i j
    simpa using h.isHermitian.apply i j
  rw [Matrix.transpose_mul, hηT] at hsym
  unfold EtaSelfAdjoint etaAdjoint
  calc η * Aᵀ * η = η * (Aᵀ * η) := by rw [Matrix.mul_assoc]
    _ = η * (η * A) := by rw [hsym]
    _ = A := by rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]

/-- An `η`-self-adjoint `A` satisfies `Aᵀ = η A η` (the paper's `A* = η A η`). -/
theorem transpose_eq_of_etaSelfAdjoint {η A : Matrix n n ℝ}
    (hη2 : η * η = 1) (hA : EtaSelfAdjoint η A) :
    Aᵀ = η * A * η := by
  unfold EtaSelfAdjoint etaAdjoint at hA
  have h1 : η * Aᵀ = A * η := by
    have h := congrArg (fun M => M * η) hA
    have hL : (η * Aᵀ * η) * η = η * Aᵀ := by
      rw [Matrix.mul_assoc (η * Aᵀ) η η, hη2, Matrix.mul_one]
    rw [hL] at h
    exact h
  have h2 : Aᵀ = η * A * η := by
    have h := congrArg (fun M => η * M) h1
    have hL : η * (η * Aᵀ) = Aᵀ := by
      rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]
    have hR : η * (A * η) = η * A * η := by
      rw [Matrix.mul_assoc]
    rw [hL, hR] at h
    exact h
  exact h2

/-! ## Faithfulness to the paper's primitive definition

The paper defines `A ≥_η 0` primitively, by `[x, A x] = ⟨x, η A x⟩ ≥ 0` for every `x`, and
observes that this is equivalent to `η A ≥ 0` because `η A` is then self-adjoint.  The next
two results check that observation, so that `EtaNonneg` is the paper's relation and not a
replacement for it. -/

/-- The paper's primitive relation: `A` is `η`-self-adjoint and `[x, A x] = x ⬝ᵥ (η A x) ≥ 0`
for every `x`. -/
def EtaNonnegForm (η A : Matrix n n ℝ) : Prop :=
  EtaSelfAdjoint η A ∧ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ ((η * A) *ᵥ x)

/-- The paper's observation: for a fundamental symmetry `η`, `[x, A x] ≥ 0` for all `x` is
equivalent to `η A ⪰ 0`. -/
theorem etaNonnegForm_iff {η : Matrix n n ℝ} (hηT : ηᵀ = η) (hη2 : η * η = 1)
    (A : Matrix n n ℝ) : EtaNonnegForm η A ↔ EtaNonneg η A := by
  unfold EtaNonnegForm EtaNonneg
  constructor
  · rintro ⟨hsa, hq⟩
    refine ⟨hsa, ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · have hAt : Aᵀ = η * A * η := transpose_eq_of_etaSelfAdjoint hη2 hsa
      have hsym : (η * A)ᵀ = η * A := by
        calc (η * A)ᵀ = Aᵀ * ηᵀ := Matrix.transpose_mul η A
          _ = Aᵀ * η := by rw [hηT]
          _ = (η * A * η) * η := by rw [hAt]
          _ = η * A := by rw [Matrix.mul_assoc, hη2, Matrix.mul_one]
      show (η * A).IsSymm
      exact hsym
    · intro x
      simpa using hq x
  · rintro ⟨hsa, hpos⟩
    refine ⟨hsa, ?_⟩
    intro x
    simpa using hpos.dotProduct_mulVec_nonneg x

/-! ## The two halves of Lemma 1.3 -/

/-- Forward half: if `D` is symmetric then `η D` is `η`-self-adjoint. -/
theorem twist_etaSelfAdjoint {η D : Matrix n n ℝ} (hηT : ηᵀ = η) (hη2 : η * η = 1)
    (hD : Dᵀ = D) : EtaSelfAdjoint η (η * D) := by
  unfold EtaSelfAdjoint etaAdjoint
  rw [Matrix.transpose_mul, hD, hηT]
  rw [← Matrix.mul_assoc η D η, Matrix.mul_assoc (η * D) η η, hη2, Matrix.mul_one]

/-- Forward half: `η (η D) = D`, so `A = η D` is `η`-positive whenever `D ⪰ 0`. -/
theorem twist_posSemidef {η D : Matrix n n ℝ} (hη2 : η * η = 1) (hD : D.PosSemidef) :
    (η * (η * D)).PosSemidef := by
  rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]
  exact hD

/-- Lemma 1.3, as an equivalence: `A` is `η`-self-adjoint and `η`-positive iff `A = η D`
with `D` positive semidefinite. -/
theorem etaNonneg_iff_exists {η : Matrix n n ℝ} (hηT : ηᵀ = η) (hη2 : η * η = 1)
    (A : Matrix n n ℝ) :
    EtaNonneg η A ↔ ∃ D : Matrix n n ℝ, D.PosSemidef ∧ A = η * D := by
  constructor
  · rintro ⟨-, hpos⟩
    refine ⟨η * A, hpos, ?_⟩
    rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]
  · rintro ⟨D, hD, rfl⟩
    refine ⟨?_, ?_⟩
    · exact twist_etaSelfAdjoint hηT hη2 (by
        ext i j
        simpa using hD.isHermitian.apply i j)
    · exact twist_posSemidef hη2 hD

/-- Lemma 1.3: `{A : A^# = A, A ≥_η 0} = {η D : D ≥ 0, D = D*}`. -/
theorem etaCone_eq_twist {η : Matrix n n ℝ} (hηT : ηᵀ = η) (hη2 : η * η = 1) :
    etaCone η = twist η '' psdCone n := by
  ext A
  simp only [etaCone, psdCone, twist, Set.mem_ofPred_eq, Set.mem_image]
  rw [etaNonneg_iff_exists hηT hη2]
  constructor <;> rintro ⟨D, hD, h⟩ <;> exact ⟨D, hD, h.symm⟩

/-- The "linear bijection" half of Lemma 1.3: `D ↦ η D` maps the PSD cone bijectively onto
the `η`-positive cone. -/
theorem twist_bijOn {η : Matrix n n ℝ} (hηT : ηᵀ = η) (hη2 : η * η = 1) :
    Set.BijOn (twist η) (psdCone n) (etaCone η) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D hD
    rw [etaCone, Set.mem_ofPred_eq, etaNonneg_iff_exists hηT hη2]
    exact ⟨D, hD, rfl⟩
  · intro D₁ _ D₂ _ h
    have h' : η * D₁ = η * D₂ := h
    calc D₁ = η * (η * D₁) := by rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]
      _ = η * (η * D₂) := by rw [h']
      _ = D₂ := by rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]
  · intro A hA
    rw [etaCone, Set.mem_ofPred_eq, etaNonneg_iff_exists hηT hη2] at hA
    obtain ⟨D, hD, hAD⟩ := hA
    exact ⟨D, hD, hAD.symm⟩

/-- The linear-algebra core of Lemma 1.3 with positivity dropped: the twist `D ↦ η D` is a
bijection from symmetric matrices onto `η`-self-adjoint ones. -/
theorem twist_symm_bijOn {η : Matrix n n ℝ} (hηT : ηᵀ = η) (hη2 : η * η = 1) :
    Set.BijOn (twist η) {D : Matrix n n ℝ | Dᵀ = D}
      {A : Matrix n n ℝ | EtaSelfAdjoint η A} := by
  refine ⟨?_, ?_, ?_⟩
  · intro D hD
    exact twist_etaSelfAdjoint hηT hη2 hD
  · intro D₁ _ D₂ _ h
    have h' : η * D₁ = η * D₂ := h
    calc D₁ = η * (η * D₁) := by rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]
      _ = η * (η * D₂) := by rw [h']
      _ = D₂ := by rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]
  · intro A hA
    refine ⟨η * A, ?_, ?_⟩
    · have hAt : Aᵀ = η * A * η := transpose_eq_of_etaSelfAdjoint hη2 hA
      calc (η * A)ᵀ = Aᵀ * ηᵀ := Matrix.transpose_mul η A
        _ = Aᵀ * η := by rw [hηT]
        _ = (η * A * η) * η := by rw [hAt]
        _ = η * A := by rw [Matrix.mul_assoc, hη2, Matrix.mul_one]
    · rw [twist, ← Matrix.mul_assoc, hη2, Matrix.one_mul]

/-! ## The paper's own `η = diag(1_p, -1_q)` -/

/-- The Krein form of signature `(p,q)`: `η = diag(1_p, -1_q)` on `Fin p ⊕ Fin q`. -/
def etaPQ (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem etaPQ_transpose (p q : ℕ) : (etaPQ p q)ᵀ = etaPQ p q := by
  rw [etaPQ, Matrix.fromBlocks_transpose]
  simp

theorem etaPQ_mul_self (p q : ℕ) : etaPQ p q * etaPQ p q = 1 := by
  rw [etaPQ, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- Lemma 1.3 for `η = diag(1_p, -1_q)`: the `η`-positive cone is the twist of the PSD cone. -/
theorem lemma13_PQ (p q : ℕ) :
    etaCone (etaPQ p q) = twist (etaPQ p q) '' psdCone (Fin p ⊕ Fin q) :=
  etaCone_eq_twist (etaPQ_transpose p q) (etaPQ_mul_self p q)

/-- Lemma 1.3 for `η = diag(1_p, -1_q)`, the bijection: `D ↦ η D` carries the PSD cone
bijectively onto the `η`-positive cone. -/
theorem lemma13_PQ_bijOn (p q : ℕ) :
    Set.BijOn (twist (etaPQ p q)) (psdCone (Fin p ⊕ Fin q)) (etaCone (etaPQ p q)) :=
  twist_bijOn (etaPQ_transpose p q) (etaPQ_mul_self p q)

omit [DecidableEq n] in
/-- The twist is additive (the "linear" in "linear bijection"). -/
theorem twist_add (η : Matrix n n ℝ) (D₁ D₂ : Matrix n n ℝ) :
    twist η (D₁ + D₂) = twist η D₁ + twist η D₂ := by
  simp [twist, Matrix.mul_add]

/-- The twist is homogeneous (the "linear" in "linear bijection"). -/
theorem twist_smul (η : Matrix n n ℝ) (c : ℝ) (D : Matrix n n ℝ) :
    twist η (c • D) = c • twist η D := by
  simp [twist]

/-- The twist is injective on the whole matrix space (the "linear bijection" is a bijection
because `η` is invertible with `η⁻¹ = η`). -/
theorem twist_injective {η : Matrix n n ℝ} (hη2 : η * η = 1) : Function.Injective (twist η) := by
  intro D₁ D₂ h
  have h' : η * D₁ = η * D₂ := h
  calc D₁ = η * (η * D₁) := by rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]
    _ = η * (η * D₂) := by rw [h']
    _ = D₂ := by rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]

end KreinCone

/-! ## Axiom audit -/

#print axioms KreinCone.etaSelfAdjoint_of_posSemidef
#print axioms KreinCone.etaNonnegForm_iff
#print axioms KreinCone.transpose_eq_of_etaSelfAdjoint
#print axioms KreinCone.twist_etaSelfAdjoint
#print axioms KreinCone.twist_posSemidef
#print axioms KreinCone.etaNonneg_iff_exists
#print axioms KreinCone.etaCone_eq_twist
#print axioms KreinCone.twist_bijOn
#print axioms KreinCone.twist_symm_bijOn
#print axioms KreinCone.etaPQ_transpose
#print axioms KreinCone.etaPQ_mul_self
#print axioms KreinCone.lemma13_PQ
#print axioms KreinCone.lemma13_PQ_bijOn
#print axioms KreinCone.twist_add
#print axioms KreinCone.twist_smul
#print axioms KreinCone.twist_injective
