import Mathlib

/-!
  Paper B, Theorem `thm:r18` and Appendix A.8 (`app:r18`): explicit
  isometry matrix certificate for the rank-18 lattice `L = R + Z h`.
-/

set_option maxHeartbeats 0
set_option linter.unusedVariables false

open Matrix
open scoped BigOperators

namespace PaperB.R18Cert

/-! ### Fast finite sums and matrix multiplication lemmas -/

def sumFin {R : Type*} [AddCommMonoid R] : (n : ℕ) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f i.succ)

lemma sumFin_eq_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Fin n → R) :
    sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
      simp only [sumFin, Fin.sum_univ_succ]
      rw [ih]

lemma mul_apply_sumFin18 {R : Type*} [Semiring R]
    (A B : Matrix (Fin 18) (Fin 18) R) (i j : Fin 18) :
    (A * B) i j = sumFin 18 (fun k => A i k * B k j) := by
  rw [Matrix.mul_apply, ← sumFin_eq_sum]

lemma mul_apply_sumFin9 {R : Type*} [Semiring R]
    (A B : Matrix (Fin 9) (Fin 9) R) (i j : Fin 9) :
    (A * B) i j = sumFin 9 (fun k => A i k * B k j) := by
  rw [Matrix.mul_apply, ← sumFin_eq_sum]

lemma mulVec_apply_sumFin18 {R : Type*} [Semiring R]
    (A : Matrix (Fin 18) (Fin 18) R) (v : Fin 18 → R) (i : Fin 18) :
    (A *ᵥ v) i = sumFin 18 (fun j => A i j * v j) := by
  rw [Matrix.mulVec, dotProduct, ← sumFin_eq_sum]

lemma dotProduct_eq_sumFin18 (u v : Fin 18 → ℤ) :
    u ⬝ᵥ v = sumFin 18 (fun i => u i * v i) := by
  rw [dotProduct, ← sumFin_eq_sum]

/-! ### The matrices -/

def GRm : Matrix (Fin 18) (Fin 18) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

def GLm : Matrix (Fin 18) (Fin 18) ℤ :=
  !![4, 0, 0, 1, -1, 0, 0, 0, 1, 0, 1, -1, 1, -1, 0, 1, -1, 1;
     0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

def Cmatm : Matrix (Fin 18) (Fin 18) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     4, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     3, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0;
     4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0;
     3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0;
     2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0;
     4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0;
     3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]

def PC1m : Matrix (Fin 18) (Fin 18) ℤ :=
  !![0, 0, 0, 5, -5, 0, 0, 0, 5, 0, 5, -5, 5, -5, 0, 5, -5, 5;
     -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -5, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 10, -5, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10]

def PC2m : Matrix (Fin 18) (Fin 18) ℤ :=
  !![100, 0, 0, 25, -25, 0, 0, 0, 25, 0, 25, -25, 25, -25, 0, 25, -25, 25;
     0, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     25, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -25, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     25, 0, 0, 0, 0, 0, 0, -25, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 50, -25, 0, 0, 0, 0, 0, 0, 0;
     25, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0;
     -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0;
     25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0;
     -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0;
     25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0;
     -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25;
     25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50]

def M4m : Matrix (Fin 18) (Fin 18) ℤ :=
  !![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -3;
     -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -4;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -3;
     -2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -4;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2;
     -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2;
     -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
     -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -3]

def PM1m : Matrix (Fin 18) (Fin 18) ℤ :=
  !![2, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2;
     1, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def M4sqm : Matrix (Fin 18) (Fin 18) ℤ :=
  !![4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -2, 0, 0, 0, 0, 0, 1, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -3, 0, 0, 0, 0, 1, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -2, 1, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -3, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     -3, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -2, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -3, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -2, 0, 0, 0, 0, 0, 0, 0, -3, 1, 0, 0, 0, 0, 0, 0, 0, 0]


def hInt : Fin 18 → ℤ := ![1, 2, 3, 4, 0, 1, 2, 3, 4, 2, 4, 1, 3, 0, 2, 4, 1, 3]

def wInt : Fin 18 → ℤ := ![0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 1, -1, 1, -1, 0, 1, -1, 1]


def sigList : Fin 18 → Fin 18 := ![0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 8, 7, 6, 5, 4, 3, 2, 1]

def tauList : Fin 18 → Fin 18 := ![0, 17, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

def A2m : Matrix (Fin 2) (Fin 2) ℤ :=
  !![ 3, 5;
     -1, -2]

def C2m : Matrix (Fin 16) (Fin 2) ℤ :=
  !![ -2, -4;
     0, -1;
     -1, -3;
     0, 0;
     -1, -2;
     -2, -4;
     0, -1;
     -1, -3;
     -2, -4;
     -1, -3;
     -1, -2;
     0, -1;
     0, 0;
     -2, -4;
     -1, -3;
     -1, -2]


/-! ### Determinant of the A_9 Cartan matrix -/

def A9int : Matrix (Fin 9) (Fin 9) ℤ :=
  !![ 2, -1, 0, 0, 0, 0, 0, 0, 0;
      -1, 2, -1, 0, 0, 0, 0, 0, 0;
      0, -1, 2, -1, 0, 0, 0, 0, 0;
      0, 0, -1, 2, -1, 0, 0, 0, 0;
      0, 0, 0, -1, 2, -1, 0, 0, 0;
      0, 0, 0, 0, -1, 2, -1, 0, 0;
      0, 0, 0, 0, 0, -1, 2, -1, 0;
      0, 0, 0, 0, 0, 0, -1, 2, -1;
      0, 0, 0, 0, 0, 0, 0, -1, 2]

def L9int : Matrix (Fin 9) (Fin 9) ℤ :=
  !![ 2520, 0, 0, 0, 0, 0, 0, 0, 0;
      -1260, 2520, 0, 0, 0, 0, 0, 0, 0;
      0, -1680, 2520, 0, 0, 0, 0, 0, 0;
      0, 0, -1890, 2520, 0, 0, 0, 0, 0;
      0, 0, 0, -2016, 2520, 0, 0, 0, 0;
      0, 0, 0, 0, -2100, 2520, 0, 0, 0;
      0, 0, 0, 0, 0, -2160, 2520, 0, 0;
      0, 0, 0, 0, 0, 0, -2205, 2520, 0;
      0, 0, 0, 0, 0, 0, 0, -2240, 2520]

def U9int : Matrix (Fin 9) (Fin 9) ℤ :=
  !![ 5040, -2520, 0, 0, 0, 0, 0, 0, 0;
      0, 3780, -2520, 0, 0, 0, 0, 0, 0;
      0, 0, 3360, -2520, 0, 0, 0, 0, 0;
      0, 0, 0, 3150, -2520, 0, 0, 0, 0;
      0, 0, 0, 0, 3024, -2520, 0, 0, 0;
      0, 0, 0, 0, 0, 2940, -2520, 0, 0;
      0, 0, 0, 0, 0, 0, 2880, -2520, 0;
      0, 0, 0, 0, 0, 0, 0, 2835, -2520;
      0, 0, 0, 0, 0, 0, 0, 0, 2800]

lemma L9U9 : L9int * U9int = (2520 ^ 2 : ℤ) • A9int := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin9, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> decide

lemma L9int_lower : L9int.IsLowerTriangular := by decide

lemma U9int_upper : U9int.IsUpperTriangular := by decide

lemma det_L9int : L9int.det = 2520 ^ 9 := by
  rw [Matrix.det_of_isLowerTriangular L9int L9int_lower]
  simp [L9int, Fin.prod_univ_succ]

lemma det_U9int : U9int.det = 10 * 2520 ^ 9 := by
  rw [Matrix.det_of_isUpperTriangular U9int_upper]
  simp [U9int, Fin.prod_univ_succ]

lemma det_A9int : A9int.det = 10 := by
  have h := congrArg Matrix.det L9U9
  rw [Matrix.det_mul, Matrix.det_smul, det_L9int, det_U9int] at h
  simp only [Fintype.card_fin] at h
  norm_num at h
  omega

/-! ### Permutations reducing M4m to block form -/

def sigPerm : Equiv.Perm (Fin 18) :=
  Equiv.swap 1 17 * Equiv.swap 1 9 *
  Equiv.swap 2 16 * Equiv.swap 2 8 * Equiv.swap 2 10 *
  Equiv.swap 3 15 * Equiv.swap 3 7 * Equiv.swap 3 11 *
  Equiv.swap 4 14 * Equiv.swap 4 6 * Equiv.swap 4 12 *
  Equiv.swap 5 13

def tauPerm : Equiv.Perm (Fin 18) :=
  Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 1 4 * Equiv.swap 1 5 *
  Equiv.swap 1 6 * Equiv.swap 1 7 * Equiv.swap 1 8 * Equiv.swap 1 9 *
  Equiv.swap 1 10 * Equiv.swap 1 11 * Equiv.swap 1 12 * Equiv.swap 1 13 *
  Equiv.swap 1 14 * Equiv.swap 1 15 * Equiv.swap 1 16 * Equiv.swap 1 17

lemma sigPerm_apply (i : Fin 18) : sigPerm i = sigList i := by
  fin_cases i <;> decide

lemma tauPerm_apply (i : Fin 18) : tauPerm i = tauList i := by
  fin_cases i <;> decide

lemma sign_sigPerm : Equiv.Perm.sign sigPerm = 1 := by
  simp [sigPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']

lemma sign_tauPerm : Equiv.Perm.sign tauPerm = 1 := by
  simp [tauPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']

def Bblock : Matrix (Fin 2 ⊕ Fin 16) (Fin 2 ⊕ Fin 16) ℤ :=
  Matrix.fromBlocks A2m 0 C2m 1

def e18 : Fin 18 ≃ Fin 2 ⊕ Fin 16 := (finSumFinEquiv (m := 2) (n := 16)).symm

lemma block_eq : M4m.submatrix sigPerm tauPerm = Bblock.submatrix e18 e18 := by
  refine Matrix.ext ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, Bblock, Matrix.fromBlocks, e18, finSumFinEquiv,
      sigPerm_apply, tauPerm_apply, sigList, tauList, A2m, C2m, M4m]
  all_goals decide

lemma det_block : (M4m.submatrix sigPerm tauPerm).det = -1 := by
  rw [block_eq, Matrix.det_submatrix_equiv_self e18 Bblock]
  simp [Bblock, Matrix.det_fromBlocks_zero₁₂, A2m, Matrix.det_fin_two]

lemma det_M4 : M4m.det = -1 := by
  have hsub : M4m.submatrix sigPerm tauPerm =
      (M4m.submatrix sigPerm id).submatrix id tauPerm := by
    ext i j; simp [Matrix.submatrix]
  have h := congrArg Matrix.det hsub
  rw [Matrix.det_permute' tauPerm (M4m.submatrix sigPerm id),
      Matrix.det_permute sigPerm M4m] at h
  rw [sign_tauPerm, sign_sigPerm] at h
  simp at h
  rw [det_block] at h
  exact h.symm

/-! ### The lattice basis and the Gram matrix G_L -/

lemma PC1_eq : PC1m = Cmatmᵀ * GRm := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> decide

lemma PC2_eq : PC2m = PC1m * Cmatm := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18]
  fin_cases i <;> fin_cases j <;> decide

lemma PC2_scaled : PC2m = (25 : ℤ) • GLm := by
  refine Matrix.ext ?_
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> decide

lemma C_gram : Cmatmᵀ * GRm * Cmatm = (25 : ℤ) • GLm := by
  calc Cmatmᵀ * GRm * Cmatm = PC1m * Cmatm := by rw [← PC1_eq]
    _ = PC2m := by rw [← PC2_eq]
    _ = (25 : ℤ) • GLm := PC2_scaled

lemma GR_mulVec_hInt : GRm *ᵥ hInt = (5 : ℤ) • wInt := by
  ext i
  simp only [mulVec_apply_sumFin18, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> decide

lemma h_mem_dual : ∃ w : Fin 18 → ℤ, GRm *ᵥ hInt = (5 : ℤ) • w :=
  ⟨wInt, GR_mulVec_hInt⟩

lemma h_q : hInt ⬝ᵥ (GRm *ᵥ hInt) = 100 := by
  rw [dotProduct_eq_sumFin18]
  simp only [mulVec_apply_sumFin18]
  decide

/-- The glue vector `h = hInt / 5` is not integral (its first coordinate is `1/5`). -/
lemma hVec_not_mem_R : ¬ ∃ v : Fin 18 → ℤ, ∀ i, (hInt i : ℚ) / 5 = (v i : ℚ) := by
  rintro ⟨v, hv⟩
  have h0 := hv 0
  simp [hInt] at h0
  have h1 : ((1 : ℤ) : ℚ) = ((5 * v 0 : ℤ) : ℚ) := by
    push_cast
    linarith
  have h2 : (1 : ℤ) = 5 * v 0 := by exact_mod_cast h1
  omega

/-! ### Determinants of G_R and G_L -/

def e9 : Fin 18 ≃ Fin 9 ⊕ Fin 9 := (finSumFinEquiv (m := 9) (n := 9)).symm

lemma GR_block :
    GRm = (Matrix.fromBlocks A9int 0 0 A9int).submatrix e9 e9 := by
  refine Matrix.ext ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, Matrix.fromBlocks, e9, finSumFinEquiv, GRm, A9int]
  all_goals decide

lemma det_GR : GRm.det = 100 := by
  rw [GR_block, Matrix.det_submatrix_equiv_self e9 (Matrix.fromBlocks A9int 0 0 A9int)]
  simp [Matrix.det_fromBlocks_zero₂₁, det_A9int]

lemma Cmat_lower : Cmatm.IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := by simpa using hij
  fin_cases i <;> fin_cases j <;> simp_all [Cmatm]

lemma det_Cmat : Cmatm.det = 5 ^ 17 := by
  rw [Matrix.det_of_isLowerTriangular Cmatm Cmat_lower]
  simp [Cmatm, Fin.prod_univ_succ]

lemma det_GL : GLm.det = 4 := by
  have h := congrArg Matrix.det C_gram
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_smul, det_Cmat, det_GR] at h
  simp only [Fintype.card_fin] at h
  norm_num at h
  omega

/-! ### M4m is an isometry of G_L of order 4 -/

lemma PM1_eq : PM1m = M4mᵀ * GLm := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> decide

lemma M4_iso : M4mᵀ * GLm * M4m = GLm := by
  rw [← PM1_eq]
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18]
  fin_cases i <;> fin_cases j <;> decide

lemma M4_sq : M4m * M4m = M4sqm := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18]
  fin_cases i <;> fin_cases j <;> decide

lemma M4sq_sq : M4sqm * M4sqm = 1 := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> decide

lemma M4_pow4 : M4m ^ 4 = 1 := by
  have h : M4m ^ 4 = (M4m * M4m) * (M4m * M4m) := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, pow_two]
  rw [h, M4_sq, M4sq_sq]

lemma M4sq_00 : M4sqm 0 0 = 4 := by decide

lemma M4sq_ne_one : M4sqm ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [M4sq_00] at h00
  norm_num at h00

lemma M4_sq_ne_one : M4m ^ 2 ≠ 1 := by
  intro h
  refine M4sq_ne_one ?_
  rw [← M4_sq]
  simpa [pow_two] using h

lemma GL_symm : GLmᵀ = GLm := by
  refine Matrix.ext ?_
  intro i j
  fin_cases i <;> fin_cases j <;> decide

lemma GL_even : ∀ i : Fin 18, Even (GLm i i) := by
  intro i
  fin_cases i <;> decide

/-- Paper B, Theorem 7.5 (`thm:r18`) / Appendix A.8: the explicit order-4 isometry
certificate for the rank-18 lattice `L`. -/
theorem main_certificate :
    M4m.det = -1 ∧ M4m ^ 4 = 1 ∧ M4m ^ 2 ≠ 1 ∧ M4mᵀ * GLm * M4m = GLm ∧
    GLm.det = 4 ∧ Cmatmᵀ * GRm * Cmatm = (25 : ℤ) • GLm ∧ GRm.det = 100 ∧
    A9int.det = 10 ∧ hInt ⬝ᵥ (GRm *ᵥ hInt) = 100 :=
  ⟨det_M4, M4_pow4, M4_sq_ne_one, M4_iso, det_GL, C_gram, det_GR, det_A9int, h_q⟩

#print axioms det_M4
#print axioms det_GL
#print axioms M4_iso
#print axioms M4_pow4
#print axioms M4_sq_ne_one
#print axioms C_gram
#print axioms h_mem_dual
#print axioms h_q
#print axioms hVec_not_mem_R
#print axioms GL_symm
#print axioms GL_even
#print axioms main_certificate

end PaperB.R18Cert
