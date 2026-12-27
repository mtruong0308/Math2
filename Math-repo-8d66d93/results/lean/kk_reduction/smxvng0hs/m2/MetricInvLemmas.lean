import Mathlib

/-! ===== generic jet algebra over a commutative ring ===== -/

/-!
# Truncated degree-≤2 jets over a general commutative ring

This is the generic version of `Jet.lean`, used for symbolic (polynomial identity)
proofs of the Kaluza–Klein Ricci identities.  A `JetG d R` is
  `c + ∑ i, l i * x i + ∑ i j, q i j * x i * x j`
with `c, l, q : R`, multiplication truncated at total degree 2.
-/

namespace KK

/-- Degree-≤2 truncated jets over a commutative ring `R` in `d` variables. -/
@[ext] structure JetG (d : ℕ) (R : Type*) [CommRing R] where
  c : R
  l : Fin d → R
  q : Fin d → Fin d → R

namespace JetG

variable {d : ℕ} {R : Type*} [CommRing R]

def zero : JetG d R := ⟨0, fun _ => 0, fun _ _ => 0⟩
def add (a b : JetG d R) : JetG d R :=
  ⟨a.c + b.c, fun i => a.l i + b.l i, fun i j => a.q i j + b.q i j⟩
def neg (a : JetG d R) : JetG d R :=
  ⟨-a.c, fun i => -a.l i, fun i j => -a.q i j⟩
def sub (a b : JetG d R) : JetG d R :=
  ⟨a.c - b.c, fun i => a.l i - b.l i, fun i j => a.q i j - b.q i j⟩
def mul (a b : JetG d R) : JetG d R :=
  ⟨a.c * b.c,
   fun i => a.c * b.l i + b.c * a.l i,
   fun i j => a.c * b.q i j + b.c * a.q i j + a.l i * b.l j⟩
def deriv (i : Fin d) (a : JetG d R) : JetG d R :=
  ⟨a.l i, fun j => a.q i j + a.q j i, fun _ _ => 0⟩
def ofR (r : R) : JetG d R := ⟨r, fun _ => 0, fun _ _ => 0⟩
def ofInt (n : ℤ) : JetG d R := ⟨(n : R), fun _ => 0, fun _ _ => 0⟩

instance : Zero (JetG d R) := ⟨zero⟩
instance : Add (JetG d R) := ⟨add⟩
instance : Neg (JetG d R) := ⟨neg⟩
instance : Sub (JetG d R) := ⟨sub⟩
instance : Mul (JetG d R) := ⟨mul⟩

@[simp] theorem add_c (a b : JetG d R) : (a + b).c = a.c + b.c := rfl
@[simp] theorem add_l (a b : JetG d R) (i : Fin d) : (a + b).l i = a.l i + b.l i := rfl
@[simp] theorem add_q (a b : JetG d R) (i j : Fin d) :
    (a + b).q i j = a.q i j + b.q i j := rfl
@[simp] theorem zero_c : (0 : JetG d R).c = 0 := rfl
@[simp] theorem zero_l (i : Fin d) : (0 : JetG d R).l i = 0 := rfl
@[simp] theorem zero_q (i j : Fin d) : (0 : JetG d R).q i j = 0 := rfl
@[simp] theorem mul_c (a b : JetG d R) : (a * b).c = a.c * b.c := rfl
@[simp] theorem mul_l (a b : JetG d R) (i : Fin d) :
    (a * b).l i = a.c * b.l i + b.c * a.l i := rfl
@[simp] theorem mul_q (a b : JetG d R) (i j : Fin d) :
    (a * b).q i j = a.c * b.q i j + b.c * a.q i j + a.l i * b.l j := rfl
@[simp] theorem sub_c (a b : JetG d R) : (a - b).c = a.c - b.c := rfl
@[simp] theorem sub_l (a b : JetG d R) (i : Fin d) :
    (a - b).l i = a.l i - b.l i := rfl
@[simp] theorem sub_q (a b : JetG d R) (i j : Fin d) :
    (a - b).q i j = a.q i j - b.q i j := rfl
@[simp] theorem neg_c (a : JetG d R) : (-a).c = -a.c := rfl
@[simp] theorem neg_l (a : JetG d R) (i : Fin d) : (-a).l i = -a.l i := rfl
@[simp] theorem neg_q (a : JetG d R) (i j : Fin d) : (-a).q i j = -a.q i j := rfl
@[simp] theorem ofR_c (r : R) : (ofR r : JetG d R).c = r := rfl
@[simp] theorem ofR_l (r : R) (i : Fin d) : (ofR r : JetG d R).l i = 0 := rfl
@[simp] theorem ofR_q (r : R) (i j : Fin d) : (ofR r : JetG d R).q i j = 0 := rfl
@[simp] theorem ofInt_c (n : ℤ) : (ofInt n : JetG d R).c = (n : R) := rfl
@[simp] theorem ofInt_l (n : ℤ) (i : Fin d) : (ofInt n : JetG d R).l i = 0 := rfl
@[simp] theorem ofInt_q (n : ℤ) (i j : Fin d) : (ofInt n : JetG d R).q i j = 0 := rfl
@[simp] theorem deriv_c (i : Fin d) (a : JetG d R) : (deriv i a).c = a.l i := rfl
@[simp] theorem deriv_l (i : Fin d) (a : JetG d R) (j : Fin d) :
    (deriv i a).l j = a.q i j + a.q j i := rfl
@[simp] theorem deriv_q (i : Fin d) (a : JetG d R) (j k : Fin d) :
    (deriv i a).q j k = 0 := rfl

/-- Sum over `Fin N`, by structural recursion. -/
def sumFin {α : Type*} [Zero α] [Add α] : (N : ℕ) → (Fin N → α) → α
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

@[simp] theorem sumFin_zero {α : Type*} [Zero α] [Add α] (f : Fin 0 → α) :
    sumFin 0 f = 0 := rfl
@[simp] theorem sumFin_succ {α : Type*} [Zero α] [Add α] (n : ℕ) (f : Fin (n + 1) → α) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) + f (Fin.last n) := rfl

@[simp] theorem sumFin_c {N : ℕ} (f : Fin N → JetG d R) :
    (sumFin N f).c = sumFin N (fun i => (f i).c) := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

@[simp] theorem sumFin_l {N : ℕ} (f : Fin N → JetG d R) (i : Fin d) :
    (sumFin N f).l i = sumFin N (fun k => (f k).l i) := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

@[simp] theorem sumFin_q {N : ℕ} (f : Fin N → JetG d R) (i j : Fin d) :
    (sumFin N f).q i j = sumFin N (fun k => (f k).q i j) := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

def matMul {N : ℕ} (A B : Fin N → Fin N → JetG d R) : Fin N → Fin N → JetG d R :=
  fun i j => sumFin N (fun k => A i k * B k j)

def matAdd {N : ℕ} (A B : Fin N → Fin N → JetG d R) : Fin N → Fin N → JetG d R :=
  fun i j => A i j + B i j

def matSub {N : ℕ} (A B : Fin N → Fin N → JetG d R) : Fin N → Fin N → JetG d R :=
  fun i j => A i j - B i j

def exp2 (p : JetG d R) : JetG d R :=
  ofInt 1 + ofInt 2 * p + ofInt 2 * (p * p)

def diagInv {N : ℕ} (d : ℕ) (eps : ℤ) : Fin N → Fin N → JetG d R :=
  fun i j => if i = j then (if i.val < d then ofInt 1 else ofInt eps) else ofInt 0

def metricInv {N : ℕ} (d : ℕ) (eps : ℤ) (G : Fin N → Fin N → JetG d R) :
    Fin N → Fin N → JetG d R :=
  let C0 := diagInv (R := R) d (N := N) eps
  let dG := matSub G C0
  matAdd (matSub C0 (matMul (matMul C0 dG) C0))
         (matMul (matMul (matMul (matMul C0 dG) C0) dG) C0)

def dBase (d : ℕ) {N : ℕ} (i : Fin N) (a : JetG d R) : JetG d R :=
  if h : i.val < d then deriv ⟨i.val, h⟩ a else 0

def christoffel2 {N : ℕ} (d : ℕ) (G Ginv : Fin N → Fin N → JetG d R) :
    Fin N → Fin N → Fin N → JetG d R :=
  fun a b c =>
    sumFin N (fun e =>
      Ginv a e *
        (dBase d c (G e b) + dBase d b (G e c) - dBase d e (G b c)))

def ricci4 {N : ℕ} (d : ℕ) (G Ginv : Fin N → Fin N → JetG d R) :
    Fin N → Fin N → JetG d R :=
  fun b dd =>
    let Γ₂ := christoffel2 d G Ginv
    sumFin N (fun a =>
      ofInt 2 * dBase d a (Γ₂ a b dd)
      - ofInt 2 * dBase d dd (Γ₂ a a b)
      + sumFin N (fun e => Γ₂ a a e * Γ₂ e b dd - Γ₂ a dd e * Γ₂ e b a))

def ricciScalar4 {N : ℕ} (d : ℕ) (eps : ℤ) (G : Fin N → Fin N → JetG d R) : R :=
  let Ginv := metricInv d eps G
  sumFin N (fun b => sumFin N (fun dd => (Ginv b dd).c * (ricci4 d G Ginv b dd).c))

/-- Base index from an index of `Fin (d+n)` known to be `< d`. -/
def baseIx {d n : ℕ} (i : Fin (d + n)) (h : i.val < d) : Fin d := ⟨i.val, h⟩

/-- Internal index from an index of `Fin (d+n)` known to be `≥ d`. -/
def intIx {d n : ℕ} (i : Fin (d + n)) (h : ¬ i.val < d) : Fin n :=
  ⟨i.val - d, by omega⟩

/-- The `n = 1` Kaluza–Klein metric jet. -/
def metricN1 (d : ℕ) (eps : ℤ) (g : Fin d → Fin d → JetG d R) (σ : JetG d R)
    (A : Fin d → JetG d R) : Fin (d + 1) → Fin (d + 1) → JetG d R :=
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then
        g ⟨i.val, hi⟩ ⟨j.val, hj⟩
          + ofInt eps * exp2 σ * A ⟨i.val, hi⟩ * A ⟨j.val, hj⟩
      else
        ofInt eps * exp2 σ * A ⟨i.val, hi⟩
    else
      if hj : j.val < d then
        ofInt eps * exp2 σ * A ⟨j.val, hj⟩
      else
        ofInt eps * exp2 σ

def box0 (d : ℕ) (σ : JetG d R) : R :=
  sumFin d (fun a => (deriv a (deriv a σ)).c)

def grad20 (d : ℕ) (σ : JetG d R) : R :=
  sumFin d (fun a => (σ.l a) * (σ.l a))

def F0 {d : ℕ} (A : Fin d → JetG d R) (μ ν : Fin d) : R :=
  (A ν).l μ - (A μ).l ν

def F20 (d : ℕ) (A : Fin d → JetG d R) : R :=
  sumFin d (fun μ => sumFin d (fun ν => (F0 A μ ν) * (F0 A μ ν)))

def residualN1_4 (d : ℕ) (eps : ℤ) (g : Fin d → Fin d → JetG d R)
    (σ : JetG d R) (A : Fin d → JetG d R) : R :=
  ricciScalar4 d eps (metricN1 d eps g σ A)
    - (ricciScalar4 d eps g
        - 8 * box0 d σ - 8 * grad20 d σ - (eps : R) * F20 d A)

/-- The general `(d,n)` Kaluza–Klein metric jet. -/
def metricGen (d n : ℕ) (eps : ℤ) (g : Fin d → Fin d → JetG d R) (σ : JetG d R)
    (gbar : Fin n → Fin n → JetG d R) (A : Fin n → Fin d → JetG d R) :
    Fin (d + n) → Fin (d + n) → JetG d R :=
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then
        g (baseIx i hi) (baseIx j hj)
          + sumFin n (fun a => sumFin n (fun b =>
              ofInt eps * exp2 σ * gbar a b *
                A a (baseIx i hi) * A b (baseIx j hj)))
      else
        sumFin n (fun b =>
          ofInt eps * exp2 σ * gbar b (intIx j hj) * A b (baseIx i hi))
    else
      if hj : j.val < d then
        sumFin n (fun a =>
          ofInt eps * exp2 σ * gbar a (intIx i hi) * A a (baseIx j hj))
      else
        ofInt eps * exp2 σ * gbar (intIx i hi) (intIx j hj)

def traceTerm0 (d n : ℕ) (gbar : Fin n → Fin n → JetG d R) : R :=
  sumFin d (fun μ => sumFin n (fun a => sumFin n (fun b =>
    (gbar a b).l μ * (gbar b a).l μ)))

def gaugeTerm0 (d n : ℕ) (gbar : Fin n → Fin n → JetG d R)
    (A : Fin n → Fin d → JetG d R) : R :=
  sumFin n (fun a => sumFin n (fun b =>
    (gbar a b).c * sumFin d (fun μ => sumFin d (fun ν =>
      F0 (A a) μ ν * F0 (A b) μ ν))))

def residualGen_4 (d n : ℕ) (eps : ℤ) (g : Fin d → Fin d → JetG d R) (σ : JetG d R)
    (gbar : Fin n → Fin n → JetG d R) (A : Fin n → Fin d → JetG d R) : R :=
  ricciScalar4 d eps (metricGen d n eps g σ gbar A)
    - (ricciScalar4 d eps g
        - 8 * (n : R) * box0 d σ
        - 4 * (n : R) * ((n : R) + 1) * grad20 d σ
        - traceTerm0 d n gbar - (eps : R) * gaugeTerm0 d n gbar A)

end JetG

end KK

/-! ===== matrix-inverse jet formula at d = 2, N = 3 ===== -/

open KK

noncomputable section

namespace KKFormula

variable {R : Type*} [CommRing R]

@[simp] theorem diagInv_c (d N : ℕ) (eps : ℤ) (i j : Fin N) :
    (JetG.diagInv (R := R) d (N := N) eps i j).c =
      if i = j then (if i.val < d then (1 : R) else (eps : R)) else 0 := by
  by_cases h : i = j
  · simp only [JetG.diagInv, h, if_true]
    split <;> simp
  · simp [JetG.diagInv, h]

@[simp] theorem diagInv_l (d N : ℕ) (eps : ℤ) (i j : Fin N) (k : Fin d) :
    (JetG.diagInv (R := R) d (N := N) eps i j).l k = 0 := by
  by_cases h : i = j
  · simp only [JetG.diagInv, h, if_true]
    split <;> simp
  · simp [JetG.diagInv, h]

@[simp] theorem diagInv_q (d N : ℕ) (eps : ℤ) (i j : Fin N) (k m : Fin d) :
    (JetG.diagInv (R := R) d (N := N) eps i j).q k m = 0 := by
  by_cases h : i = j
  · simp only [JetG.diagInv, h, if_true]
    split <;> simp
  · simp [JetG.diagInv, h]

theorem metricInv_c (eps : ℤ) (G : Fin 3 → Fin 3 → JetG 2 R)
    (hG : ∀ i j, (G i j).c = (JetG.diagInv (R := R) 2 (N := 3) eps i j).c) :
    ∀ i j, (JetG.metricInv 2 eps G i j).c = (JetG.diagInv (R := R) 2 (N := 3) eps i j).c := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [JetG.metricInv, JetG.matAdd, JetG.matSub, JetG.matMul, JetG.diagInv,
      JetG.sumFin, JetG.add_c, JetG.sub_c, JetG.mul_c, JetG.zero_c, JetG.ofInt_c, hG]

theorem metricInv_l (eps : ℤ) (G : Fin 3 → Fin 3 → JetG 2 R)
    (hG : ∀ i j, (G i j).c = (JetG.diagInv (R := R) 2 (N := 3) eps i j).c) :
    ∀ (i j : Fin 3) (k : Fin 2),
      (JetG.metricInv 2 eps G i j).l k =
        - JetG.sumFin 3 (fun a => JetG.sumFin 3 (fun b =>
            (JetG.diagInv (R := R) 2 (N := 3) eps i a).c * (G a b).l k *
              (JetG.diagInv (R := R) 2 (N := 3) eps b j).c)) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [JetG.metricInv, JetG.matAdd, JetG.matSub, JetG.matMul, JetG.diagInv,
      JetG.sumFin, JetG.add_c, JetG.add_l, JetG.sub_c, JetG.sub_l, JetG.mul_c, JetG.mul_l,
      JetG.zero_c, JetG.zero_l, JetG.ofInt_c, JetG.ofInt_l, hG] <;> ring

end KKFormula
