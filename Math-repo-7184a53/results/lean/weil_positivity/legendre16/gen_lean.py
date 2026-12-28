from fractions import Fraction
from pathlib import Path

def read_L(name):
    lines = Path(name).read_text().strip().splitlines()
    rows=[]
    for line in lines[1:]:
        rows.append([Fraction(x) for x in line.split()])
    assert len(rows)==16 and all(len(r)==16 for r in rows)
    return rows

def fmt(fr):
    if fr == 0:
        return "0"
    if fr.denominator == 1:
        return str(fr.numerator)
    return f"({fr.numerator} : ℚ) / {fr.denominator}"

def mat_lean(rows):
    lines=[]
    for r in rows:
        lines.append("    " + ", ".join(fmt(x) for x in r))
    return "!![\n" + ";\n".join(lines) + "\n  ]"

L05=read_L('cert_0_5.txt')
L08=read_L('cert_0_8.txt')

header = r'''/-
  Finite-dimensional 16-mode Legendre positivity certificate (Task B, note R9 / §5).

  This file is *independent* of the analytic zero sum.  It proves the
  finite-dimensional linear-algebra core of the numerical certificate in
  `results/kk-weil-explicit-formula.md` §5 (Table 5.1):

    If `A : Matrix (Fin 16) (Fin 16) ℝ` is Hermitian and entrywise within
    `η` of the explicitly given rational matrix
        B = Lᴴ L + c • 1
    and `16 * η < c`, then `A` is positive definite.

  The rational matrices `L05`, `L08` below are the lower-triangular Cholesky
  factors (rounded to 12 and 20 decimal digits) of `A^(L) - c I`, where `A^(L)`
  is the 16x16 matrix of the polarized Weil form in the even Legendre basis
  with `L = 0.5` and `L = 0.8` from note Table 5.1, computed in
  `verify_legendre16.py` at 100-digit precision (compare 50-digit run:
  max entry difference < 3.3e-32 for both L).  The external script verifies
  |A^(L)_{ij} - B_{ij}| ≤ η.  The analytic identification of A^(L) with the
  note's Q relies on the prime-only explicit formula (4.7), which is a named
  hypothesis in the note/audit (F6) and is not formalised in Mathlib; it is
  NOT proved here.

  Everything proved in this file is kernel-checked (no unfinished proofs) and uses only
  [propext, Classical.choice, Quot.sound].
-/
import Mathlib

open Matrix
open scoped BigOperators

namespace WeilFinite16

/-! ## General finite-dimensional perturbation lemmas -/

/-- Chebyshev/Cauchy–Schwarz for `Fin n`. -/
lemma sq_sum_abs_le_card_mul_sum_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    (∑ i, |x i|) ^ 2 ≤ (Fintype.card n : ℝ) * ∑ i, (x i) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|)
  simpa [Finset.card_univ, sq_abs] using h

/-- The entrywise perturbation bound for quadratic forms. -/
lemma abs_quad_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hclose : ∀ i j, |A i j - B i j| ≤ η) (x : n → ℝ) :
    |x ⬝ᵥ ((A - B) *ᵥ x)| ≤ η * (Fintype.card n : ℝ) * (x ⬝ᵥ x) := by
  have hsum : x ⬝ᵥ ((A - B) *ᵥ x) =
      ∑ i, ∑ j, x i * (A i j - B i j) * x j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  have hstep1 : |∑ i, ∑ j, x i * (A i j - B i j) * x j|
      ≤ ∑ i, ∑ j, |x i| * η * |x j| := by
    calc |∑ i, ∑ j, x i * (A i j - B i j) * x j|
        ≤ ∑ i, |∑ j, x i * (A i j - B i j) * x j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |x i * (A i j - B i j) * x j| := by
          refine Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |x i| * η * |x j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |x i| * |A i j - B i j| ≤ |x i| * η :=
            mul_le_mul_of_nonneg_left (hclose i j) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hsum2 : (∑ i, ∑ j, |x i| * η * |x j|)
      = η * (∑ i, |x i|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcs := sq_sum_abs_le_card_mul_sum_sq x
  have hx2 : (∑ i, (x i) ^ 2) = x ⬝ᵥ x := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  calc |∑ i, ∑ j, x i * (A i j - B i j) * x j|
      ≤ ∑ i, ∑ j, |x i| * η * |x j| := hstep1
    _ = η * (∑ i, |x i|) ^ 2 := hsum2
    _ ≤ η * ((Fintype.card n : ℝ) * ∑ i, (x i) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hη
    _ = η * (Fintype.card n : ℝ) * (x ⬝ᵥ x) := by rw [hx2]; ring

/-- Quantitative lower bound for `B = Lᴴ L + c • 1`. -/
lemma bound_conjTranspose_mul_self_add {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℝ) (c : ℝ) (_hc : 0 < c) :
    ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (((Lᴴ * L) + c • (1 : Matrix n n ℝ)) *ᵥ x) := by
  intro x
  have hpsd : 0 ≤ x ⬝ᵥ ((Lᴴ * L) *ᵥ x) := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self L).dotProduct_mulVec_nonneg x
    simpa using h
  have hsplit : x ⬝ᵥ (((Lᴴ * L) + c • (1 : Matrix n n ℝ)) *ᵥ x)
      = x ⬝ᵥ ((Lᴴ * L) *ᵥ x) + x ⬝ᵥ ((c • (1 : Matrix n n ℝ)) *ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  have hone : x ⬝ᵥ ((c • (1 : Matrix n n ℝ)) *ᵥ x) = c * (x ⬝ᵥ x) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    simp [smul_eq_mul]
  rw [hsplit, hone]
  linarith

/-- Perturbation lemma: if `B` has quadratic form at least `c ‖x‖²` and `A`
is entrywise within `η` of `B`, then `A` is positive definite once
`card n * η < c`. -/
theorem posDef_of_entrywise_close {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (c η : ℝ) (_hc : 0 < c) (hη : 0 ≤ η)
    (hB : ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x))
    (hclose : ∀ i j, |A i j - B i j| ≤ η)
    (hsmall : (Fintype.card n : ℝ) * η < c)
    (hA : A.IsHermitian) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA ?_
  intro x hx
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hxx_ne : x ⬝ᵥ x ≠ 0 := by
    intro h0
    exact hx (dotProduct_self_eq_zero.mp h0)
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne hxx_nonneg (Ne.symm hxx_ne)
  have hdiff : x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x) + x ⬝ᵥ ((A - B) *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hE := abs_quad_sub_le A B η hη hclose x
  have hE' := abs_le.mp hE
  have hBx := hB x
  have hpos : 0 < c - (Fintype.card n : ℝ) * η := by linarith
  have hmul : 0 < (c - (Fintype.card n : ℝ) * η) * (x ⬝ᵥ x) := mul_pos hpos hxx
  have h1 : x ⬝ᵥ (A *ᵥ x) ≥ c * (x ⬝ᵥ x) - η * (Fintype.card n : ℝ) * (x ⬝ᵥ x) := by
    rw [hdiff]
    linarith [hBx, hE'.1]
  have h2 : c * (x ⬝ᵥ x) - η * (Fintype.card n : ℝ) * (x ⬝ᵥ x)
      = (c - (Fintype.card n : ℝ) * η) * (x ⬝ᵥ x) := by ring
  rw [h2] at h1
  exact lt_of_lt_of_le hmul h1

/-! ## The two concrete rational Cholesky certificates -/

/-- Rounded lower Cholesky factor of `A^(0.5) - 10^{-8} I`
(denominator `10^12`). -/
def L05 : Matrix (Fin 16) (Fin 16) ℚ :=
'''

mid = r'''

def c05 : ℚ := 1 / 100000000
def eta05 : ℚ := 1 / 100000000000

noncomputable def L05R : Matrix (Fin 16) (Fin 16) ℝ := L05.map (algebraMap ℚ ℝ)

/-- The rational certificate matrix `B05 = L05ᴴ L05 + c05 • 1`. -/
noncomputable def B05 : Matrix (Fin 16) (Fin 16) ℝ :=
  L05Rᴴ * L05R + (c05 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ)

theorem bound_L05 : ∀ x : Fin 16 → ℝ,
    (c05 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B05 *ᵥ x) :=
  bound_conjTranspose_mul_self_add L05R (c05 : ℝ) (by norm_num [c05])

theorem B05_isHermitian : B05.IsHermitian := by
  unfold B05
  refine IsHermitian.add (Matrix.isHermitian_conjTranspose_mul_self L05R) ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

/-- The concrete rational certificate matrix `B05` is positive definite. -/
theorem B05_posDef : B05.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos B05_isHermitian ?_
  intro x hx
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hxx_ne : x ⬝ᵥ x ≠ 0 := by
    intro h0
    exact hx (dotProduct_self_eq_zero.mp h0)
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne hxx_nonneg (Ne.symm hxx_ne)
  have hc : (0 : ℝ) < (c05 : ℝ) := by norm_num [c05]
  have h := bound_L05 x
  have hlt : 0 < x ⬝ᵥ (B05 *ᵥ x) := lt_of_lt_of_le (mul_pos hc hxx) h
  simpa using hlt

/-- **Finite-dimensional 16-mode positivity certificate, L = 0.5.**
Any Hermitian 16x16 real matrix entrywise within `10^{-11}` of `B05` is
positive definite. -/
theorem legendre16_L05_posDef_of_entrywise_bound
    (A : Matrix (Fin 16) (Fin 16) ℝ) (hA : A.IsHermitian)
    (hclose : ∀ i j : Fin 16, |A i j - B05 i j| ≤ (eta05 : ℝ)) :
    A.PosDef :=
  posDef_of_entrywise_close A B05 (c05 : ℝ) (eta05 : ℝ)
    (by norm_num [c05]) (by norm_num [eta05])
    bound_L05 hclose (by norm_num [c05, eta05]) hA

/-- Rounded lower Cholesky factor of `A^(0.8) - 2·10^{-16} I`
(denominator `10^20`). -/
def L08 : Matrix (Fin 16) (Fin 16) ℚ :=
'''

tail = r'''

def c08 : ℚ := 1 / 5000000000000000
def eta08 : ℚ := 1 / 10000000000000000000

noncomputable def L08R : Matrix (Fin 16) (Fin 16) ℝ := L08.map (algebraMap ℚ ℝ)

/-- The rational certificate matrix `B08 = L08ᴴ L08 + c08 • 1`. -/
noncomputable def B08 : Matrix (Fin 16) (Fin 16) ℝ :=
  L08Rᴴ * L08R + (c08 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ)

theorem bound_L08 : ∀ x : Fin 16 → ℝ,
    (c08 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B08 *ᵥ x) :=
  bound_conjTranspose_mul_self_add L08R (c08 : ℝ) (by norm_num [c08])

theorem B08_isHermitian : B08.IsHermitian := by
  unfold B08
  refine IsHermitian.add (Matrix.isHermitian_conjTranspose_mul_self L08R) ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

/-- The concrete rational certificate matrix `B08` is positive definite. -/
theorem B08_posDef : B08.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos B08_isHermitian ?_
  intro x hx
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hxx_ne : x ⬝ᵥ x ≠ 0 := by
    intro h0
    exact hx (dotProduct_self_eq_zero.mp h0)
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne hxx_nonneg (Ne.symm hxx_ne)
  have hc : (0 : ℝ) < (c08 : ℝ) := by norm_num [c08]
  have h := bound_L08 x
  have hlt : 0 < x ⬝ᵥ (B08 *ᵥ x) := lt_of_lt_of_le (mul_pos hc hxx) h
  simpa using hlt

/-- **Finite-dimensional 16-mode positivity certificate, L = 0.8.**
Any Hermitian 16x16 real matrix entrywise within `10^{-19}` of `B08` is
positive definite. -/
theorem legendre16_L08_posDef_of_entrywise_bound
    (A : Matrix (Fin 16) (Fin 16) ℝ) (hA : A.IsHermitian)
    (hclose : ∀ i j : Fin 16, |A i j - B08 i j| ≤ (eta08 : ℝ)) :
    A.PosDef :=
  posDef_of_entrywise_close A B08 (c08 : ℝ) (eta08 : ℝ)
    (by norm_num [c08]) (by norm_num [eta08])
    bound_L08 hclose (by norm_num [c08, eta08]) hA

end WeilFinite16

#print axioms WeilFinite16.sq_sum_abs_le_card_mul_sum_sq
#print axioms WeilFinite16.abs_quad_sub_le
#print axioms WeilFinite16.bound_conjTranspose_mul_self_add
#print axioms WeilFinite16.posDef_of_entrywise_close
#print axioms WeilFinite16.bound_L05
#print axioms WeilFinite16.B05_isHermitian
#print axioms WeilFinite16.B05_posDef
#print axioms WeilFinite16.legendre16_L05_posDef_of_entrywise_bound
#print axioms WeilFinite16.bound_L08
#print axioms WeilFinite16.B08_isHermitian
#print axioms WeilFinite16.B08_posDef
#print axioms WeilFinite16.legendre16_L08_posDef_of_entrywise_bound
'''

out = header + mat_lean(L05) + mid + mat_lean(L08) + tail
Path('Legendre16.lean').write_text(out)
print('written', len(out), 'bytes')
