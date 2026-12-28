import Mathlib

/-!
# The margin lemma on a Krein factor of signature (1,1)

Paper E, §2, Corollary 2.3 and Remark 2.5: on a factor of signature (1,1), every Krein state
satisfies `D ≥ η` in the ordinary (Loewner) order, hence `ρ₊₊ = D₊₊ ≥ 1`.

Formalisation note.  Everything is stated over `ℝ`, i.e. in the *real symmetric sector*.
This is a choice of witness, not a limit of Mathlib: `ℂ` does carry a `PartialOrder`
(`Complex.partialOrder`) and is a `StarOrderedRing` under `open scoped ComplexOrder`, so
`Matrix.PosSemidef` can be stated over `ℂ` --- `krein_entanglement_diag.lean` proves this very
margin over `ℂ`.  The paper's witnesses are real symmetric matrices, so nothing is lost.

Notation.  `η = diag(1,-1)` on a factor of signature (1,1); a *Krein state* on the factor is a
real matrix `D` with `D.PosSemidef` and `Matrix.trace (η * D) = 1`; the state itself is
`ρ = η * D`.

Contents.
* `trace_eta_mul`         : `trace (η * D) = D 0 0 - D 1 1`.
* `krein_margin_entry`    : `D ⪰ 0`, `trace (η * D) = 1` ⟹ `1 ≤ D 0 0`.
* `krein_margin_operator` : `D ⪰ 0`, `trace (η * D) = 1` ⟹ `(D - η) ⪰ 0`.
* `krein_margin_loewner`  : the same, as `η ≤ D` in the Loewner order.
* `krein_margin_rho`      : `1 ≤ (η * D) 0 0`.
* `margin_attained`       : `D = diag(1,0)` is a Krein state with `D₊₊ = 1`: the bound is sharp.
* `product_posSemidef`, `product_trace_neg_one`, `product_entry`, `krein_margin_product`,
  `no_single_factor_counterexample` : the *attempted* counterexample `D = diag(0,1)`.

**The last group records a corrected statement.**  The literal target
`trace (η * !![0,0;0,1]) = 1` is *false*: that trace equals `-1`.  Consequently the naive
"product counterexample on a single (1,1) factor" does not exist at all, which is exactly what
the margin lemma says (`no_single_factor_counterexample`).  The genuine failure of `D₊₊ ≥ 1` on
a *product* of two factors is a different, two-factor statement (paper E, Theorem 3.2) and is
not in this file.
-/

namespace KreinMargin

/-- `η` on a factor of signature (1,1). -/
def eta11 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- (1) The Krein trace of `D` is `D₊₊ - D₋₋`, i.e. `trace (η * D) = D 0 0 - D 1 1`. -/
theorem trace_eta_mul (D : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (eta11 * D) = D 0 0 - D 1 1 := by
  have h0 : (eta11 * D) 0 0 = D 0 0 := by
    simp [eta11, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : (eta11 * D) 1 1 = -D 1 1 := by
    simp [eta11, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Matrix.trace_fin_two, h0, h1]
  ring

/-- (2) The margin entry: a Krein state on a `(1,1)` factor satisfies `1 ≤ D₊₊`.
(Paper E, Corollary 2.3.)  Immediate from `D₋₋ ≥ 0` and `D₊₊ - D₋₋ = 1`. -/
theorem krein_margin_entry {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.PosSemidef)
    (htr : Matrix.trace (eta11 * D) = 1) : 1 ≤ D 0 0 := by
  have h11 : 0 ≤ D 1 1 := hD.diag_nonneg
  have h := trace_eta_mul D
  linarith

/-- A real symmetric `2 × 2` matrix with nonnegative determinant and positive trace is positive
semidefinite.  Completing the square,
`(a+d) · xᵀ M x = (a x₀ + b x₁)² + (d x₁ + b x₀)² + det(M) · (x₀² + x₁²) ≥ 0`,
and then divide by the positive trace `a + d`. -/
theorem posSemidef_fin_two_of {a b c d : ℝ} (hbc : b = c) (hsum : 0 < a + d)
    (hdet : 0 ≤ a * d - b * c) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hbc]
  · intro x
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    have key : (a + d) * (x 0 * (a * x 0 + b * x 1) + x 1 * (c * x 0 + d * x 1))
        = (a * x 0 + b * x 1) ^ 2 + (d * x 1 + b * x 0) ^ 2
          + (a * d - b * c) * ((x 0) ^ 2 + (x 1) ^ 2) := by
      rw [hbc]; ring
    have hpos : 0 ≤ (a + d) *
        (x 0 * (a * x 0 + b * x 1) + x 1 * (c * x 0 + d * x 1)) := by
      rw [key]
      exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg hdet (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact nonneg_of_mul_nonneg_right hpos hsum

/-- (3) The operator form of the margin: `(D - η) ⪰ 0`.  (Paper E, Remark 2.5.)

In coordinates `D = !![1 + d, b; b, d]` with `d = D₁₁ ≥ 0` and `b² ≤ (1+d)·d` (from
`D ⪰ 0`), so `D - η = !![d, b; b, 1 + d]` has determinant `d² + d - b² ≥ 0` and positive
`(2,2)` entry; `posSemidef_fin_two_of` finishes. -/
theorem krein_margin_operator {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.PosSemidef)
    (htr : Matrix.trace (eta11 * D) = 1) : (D - eta11).PosSemidef := by
  have h00 : D 0 0 = D 1 1 + 1 := by
    have h := trace_eta_mul D
    linarith
  have hsymm : D 0 1 = D 1 0 := by
    have h := hD.isHermitian.apply (0 : Fin 2) (1 : Fin 2)
    simpa using h.symm
  have hdetD : 0 ≤ D 0 0 * D 1 1 - D 0 1 * D 1 0 := by
    have h := hD.det_nonneg
    rwa [Matrix.det_fin_two] at h
  have hd : 0 < D 1 1 + (D 1 1 + 1) := by
    have h : 0 ≤ D 1 1 := hD.diag_nonneg
    linarith
  have hentry : D - eta11 = !![D 1 1, D 0 1; D 1 0, D 1 1 + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eta11, h00]
  rw [hentry]
  exact posSemidef_fin_two_of hsymm hd (by nlinarith)

/-- Consistency of (2) and (3): the operator form implies the entry form directly, by
`PosSemidef.diag_nonneg` applied to `D - η`. -/
theorem one_le_entry_of_margin {D : Matrix (Fin 2) (Fin 2) ℝ}
    (h : (D - eta11).PosSemidef) : 1 ≤ D 0 0 := by
  have h := h.diag_nonneg (i := (0 : Fin 2))
  simpa [eta11] using h

open scoped MatrixOrder in
/-- (3) in the paper's own form: `D ≥ η` in the Loewner order on real matrices. -/
theorem krein_margin_loewner {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.PosSemidef)
    (htr : Matrix.trace (eta11 * D) = 1) : eta11 ≤ D := by
  rw [Matrix.le_iff]
  exact krein_margin_operator hD htr

/-- The `++`-entry of the state `ρ = η * D` is `D₊₊`: multiplying by `η` on the left does not
change the `(0,0)` entry. -/
theorem rho_plusplus (D : Matrix (Fin 2) (Fin 2) ℝ) : (eta11 * D) 0 0 = D 0 0 := by
  simp [eta11, Matrix.mul_apply, Fin.sum_univ_two]

/-- The margin in the paper's `ρ` notation: `ρ₊₊ ≥ 1`. -/
theorem krein_margin_rho {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.PosSemidef)
    (htr : Matrix.trace (eta11 * D) = 1) : 1 ≤ (eta11 * D) 0 0 := by
  rw [rho_plusplus]
  exact krein_margin_entry hD htr

/-- The bound is attained on the `(1,1)` factor: `D = diag(1,0)` is a Krein state with
`D₊₊ = 1`.  (So `1 ≤ D₊₊` cannot be improved on a single factor.) -/
theorem margin_attained :
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      Matrix.trace (eta11 * !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact posSemidef_fin_two_of rfl (by norm_num) (by norm_num)
  · rw [trace_eta_mul]; norm_num
  · rfl

/-- Equality case of the margin: `D₊₊ = 1` forces `D = diag(1,0) = |e₊⟩⟨e₊|`.  So the bound
`D₊₊ ≥ 1` is attained only by the pure `+` state. -/
theorem margin_eq_of_entry_one {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.PosSemidef)
    (htr : Matrix.trace (eta11 * D) = 1) (h00 : D 0 0 = 1) :
    D = !![1, 0; 0, 0] := by
  have hsum : D 0 0 = D 1 1 + 1 := by
    have h := trace_eta_mul D
    linarith
  have h11 : D 1 1 = 0 := by linarith
  have hsymm : D 0 1 = D 1 0 := by
    have h := hD.isHermitian.apply (0 : Fin 2) (1 : Fin 2)
    simpa using h.symm
  have hdetD : 0 ≤ D 0 0 * D 1 1 - D 0 1 * D 1 0 := by
    have h := hD.det_nonneg
    rwa [Matrix.det_fin_two] at h
  have h01 : D 0 1 = 0 := by
    nlinarith [sq_nonneg (D 0 1), sq_nonneg (D 1 0)]
  have h10 : D 1 0 = 0 := by rw [← hsymm]; exact h01
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]

/-- The mirror normalization: a positive semidefinite `D` with Krein trace `-1` (a "ghost"
normalisation) satisfies `D₋₋ ≥ 1`.  (Same two lines as the margin, with the roles of `+` and
`-` exchanged.) -/
theorem krein_margin_entry_neg {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.PosSemidef)
    (htr : Matrix.trace (eta11 * D) = -1) : 1 ≤ D 1 1 := by
  have h00 : 0 ≤ D 0 0 := hD.diag_nonneg
  have h := trace_eta_mul D
  linarith

/-! ### The attempted "product" counterexample

`D = diag(0,1)` is positive semidefinite with vanishing `++`-entry — it is the rank-one state of
the vector `e₋` of negative norm.  Its Krein trace is `-1`, **not** `1`: it is not a Krein
state.  This is not an accident: on a single `(1,1)` factor no counterexample to `D₊₊ ≥ 1`
exists, as `no_single_factor_counterexample` records. -/

/-- `!![0,0;0,1]` is positive semidefinite. -/
theorem product_posSemidef :
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  posSemidef_fin_two_of rfl (by norm_num) (by norm_num)

/-- **Corrected arithmetic.** The Krein trace of `!![0,0;0,1]` is `-1` (not `1`): the
`--`-entry is `1`, so `trace (η * D) = 0 - 1 = -1`. -/
theorem product_trace_neg_one :
    Matrix.trace (eta11 * !![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  rw [trace_eta_mul]
  norm_num

/-- Its `++`-entry vanishes. -/
theorem product_entry :
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := rfl

/-- The honest summary of the `diag(0,1)` computation: it is positive semidefinite with
`++`-entry `0`, and its Krein trace is `-1`, so it is *not* a Krein state. -/
theorem krein_margin_product :
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      Matrix.trace (eta11 * !![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = -1 ∧
      (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 ∧
      ¬ (1 ≤ (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0) := by
  refine ⟨product_posSemidef, product_trace_neg_one, product_entry, ?_⟩
  rw [product_entry]
  exact not_le.mpr (by norm_num)

/-- **The requested single-factor counterexample does not exist**: there is no positive
semidefinite `D : Matrix (Fin 2) (Fin 2) ℝ` with `trace (η * D) = 1` and `D₊₊ = 0`.
This is the operator form of `krein_margin_entry`, and it is the precise sense in which the
margin lemma is *not* refutable on one `(1,1)` factor. -/
theorem no_single_factor_counterexample :
    ¬ ∃ D : Matrix (Fin 2) (Fin 2) ℝ,
        D.PosSemidef ∧ Matrix.trace (eta11 * D) = 1 ∧ D 0 0 = 0 := by
  rintro ⟨D, hD, htr, h00⟩
  have h := krein_margin_entry hD htr
  rw [h00] at h
  norm_num at h

/-- **Where the bound genuinely fails: on a positive-definite sector.**  If the form on the
two-dimensional sector is the identity (`η = 1`) instead of `diag(1,-1)`, then `D = diag(0,1)`
is a state with `trace D = 1` and `D₊₊ = 0`.  This is exactly the shape a *product* of the two
negative-norm directions has: `⟨e₋⊗e₋, e₋⊗e₋⟩ = (-1)·(-1) = +1`, so on the sector spanned by
`e₊⊗e₊` and `e₋⊗e₋` the Krein form restricts to the identity, and a single product mode
`|e₋e₋⟩⟨e₋e₋|` has vanishing `++`-entry.  (The full two-factor statement, with `η ⊗ η` on
`Fin 2 × Fin 2`, is paper E, Theorem 3.2; this theorem is only the two-dimensional
positive-sector shadow of it, stated here because the `diag(1,-1)` version is refuted by
`no_single_factor_counterexample`.) -/
theorem no_margin_on_positive_sector :
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      Matrix.trace (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 ∧
      ¬ (1 ≤ (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0) := by
  refine ⟨product_posSemidef, ?_, product_entry, ?_⟩
  · rw [Matrix.trace_fin_two]; norm_num
  · rw [product_entry]
    exact not_le.mpr (by norm_num)

end KreinMargin

#print axioms KreinMargin.trace_eta_mul
#print axioms KreinMargin.krein_margin_entry
#print axioms KreinMargin.posSemidef_fin_two_of
#print axioms KreinMargin.krein_margin_operator
#print axioms KreinMargin.one_le_entry_of_margin
#print axioms KreinMargin.krein_margin_loewner
#print axioms KreinMargin.rho_plusplus
#print axioms KreinMargin.krein_margin_rho
#print axioms KreinMargin.margin_attained
#print axioms KreinMargin.margin_eq_of_entry_one
#print axioms KreinMargin.krein_margin_entry_neg
#print axioms KreinMargin.product_posSemidef
#print axioms KreinMargin.product_trace_neg_one
#print axioms KreinMargin.product_entry
#print axioms KreinMargin.krein_margin_product
#print axioms KreinMargin.no_single_factor_counterexample
#print axioms KreinMargin.no_margin_on_positive_sector
