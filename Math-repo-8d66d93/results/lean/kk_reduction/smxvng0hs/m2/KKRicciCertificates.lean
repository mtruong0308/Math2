import Mathlib


/-! ===== from `Jet.lean` ===== -/

/-!
# Truncated degree-≤2 jets over ℤ

A `Jet d` represents the 2-jet at `0` of a function on `ℚ^d` (or `ℝ^d`), stored as
  `c + ∑ i, l i * x i + ∑ i j, q i j * x i * x j`.
We use the non-symmetric convention for `q` (so `q i j` and `q j i` both record the
coefficient of `x i * x j` in the double sum).  Multiplication truncates at total
degree 2, which is the only part needed for second derivatives at the origin.

All arithmetic is exact integer arithmetic, mirroring `results/kk_classical.py`
(which clears denominators by working with `4 * residual`).
-/

namespace KK

/-- Degree-≤2 truncated jets over `ℤ` in `d` variables. -/
@[ext] structure Jet (d : ℕ) where
  c : ℤ
  l : Fin d → ℤ
  q : Fin d → Fin d → ℤ

namespace Jet

variable {d : ℕ}

/-- The zero jet. -/
def zero : Jet d := ⟨0, fun _ => 0, fun _ _ => 0⟩

/-- Addition of jets. -/
def add (a b : Jet d) : Jet d :=
  ⟨a.c + b.c, fun i => a.l i + b.l i, fun i j => a.q i j + b.q i j⟩

/-- Negation of jets. -/
def neg (a : Jet d) : Jet d :=
  ⟨-a.c, fun i => -a.l i, fun i j => -a.q i j⟩

/-- Subtraction of jets. -/
def sub (a b : Jet d) : Jet d :=
  ⟨a.c - b.c, fun i => a.l i - b.l i, fun i j => a.q i j - b.q i j⟩

/-- Truncated product of jets (terms of total degree > 2 are discarded). -/
def mul (a b : Jet d) : Jet d :=
  ⟨a.c * b.c,
   fun i => a.c * b.l i + b.c * a.l i,
   fun i j => a.c * b.q i j + b.c * a.q i j + a.l i * b.l j⟩

/-- Partial derivative `∂_i` of a jet (truncated at degree 2). -/
def deriv (i : Fin d) (a : Jet d) : Jet d :=
  ⟨a.l i, fun j => a.q i j + a.q j i, fun _ _ => 0⟩

/-- Constant jet. -/
def ofInt (n : ℤ) : Jet d := ⟨n, fun _ => 0, fun _ _ => 0⟩

/-- Coordinate jet `x_i`. -/
def var (i : Fin d) : Jet d :=
  ⟨0, fun j => if j = i then 1 else 0, fun _ _ => 0⟩

/-- Evaluation at the origin (constant coefficient). -/
def eval0 (a : Jet d) : ℤ := a.c

instance : Zero (Jet d) := ⟨zero⟩
instance : Add (Jet d) := ⟨add⟩
instance : Neg (Jet d) := ⟨neg⟩
instance : Sub (Jet d) := ⟨sub⟩
instance : Mul (Jet d) := ⟨mul⟩

@[simp] theorem add_c (a b : Jet d) : (a + b).c = a.c + b.c := rfl
@[simp] theorem add_l (a b : Jet d) (i : Fin d) : (a + b).l i = a.l i + b.l i := rfl
@[simp] theorem add_q (a b : Jet d) (i j : Fin d) : (a + b).q i j = a.q i j + b.q i j := rfl
@[simp] theorem zero_c : (0 : Jet d).c = 0 := rfl
@[simp] theorem mul_c (a b : Jet d) : (a * b).c = a.c * b.c := rfl
@[simp] theorem sub_c (a b : Jet d) : (a - b).c = a.c - b.c := rfl
@[simp] theorem neg_c (a : Jet d) : (-a).c = -a.c := rfl
@[simp] theorem ofInt_c (n : ℤ) : (ofInt n : Jet d).c = n := rfl
@[simp] theorem deriv_c (i : Fin d) (a : Jet d) : (deriv i a).c = a.l i := rfl
/-- Sum of a family of jets over `Fin N`, by structural recursion on `N`. -/
def sumFin {α : Type*} [Zero α] [Add α] : (N : ℕ) → (Fin N → α) → α
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

@[simp] theorem sumFin_zero {α : Type*} [Zero α] [Add α] (f : Fin 0 → α) :
    sumFin 0 f = 0 := rfl

@[simp] theorem sumFin_succ {α : Type*} [Zero α] [Add α] (n : ℕ) (f : Fin (n + 1) → α) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) + f (Fin.last n) := rfl

/-- Matrix product over `Fin N` with jet entries. -/
def matMul {N : ℕ} (A B : Fin N → Fin N → Jet d) : Fin N → Fin N → Jet d :=
  fun i j => sumFin N (fun k => A i k * B k j)

/-- Matrix addition over `Fin N`. -/
def matAdd {N : ℕ} (A B : Fin N → Fin N → Jet d) : Fin N → Fin N → Jet d :=
  fun i j => A i j + B i j

/-- Matrix subtraction over `Fin N`. -/
def matSub {N : ℕ} (A B : Fin N → Fin N → Jet d) : Fin N → Fin N → Jet d :=
  fun i j => A i j - B i j

/-- `exp(2 * p)` truncated at degree 2, for a jet `p` with zero constant term:
    `e^{2p} = 1 + 2p + (2p)^2/2 = 1 + 2p + 2p^2`. -/
def exp2 (p : Jet d) : Jet d :=
  ofInt 1 + (ofInt 2) * p + (ofInt 2) * (p * p)

/-- The diagonal matrix with entries `1` on base indices `< d`, `eps` on the
    remaining internal indices.  Here `N = d + n`, and `eps ∈ {+1, -1}`. -/
def diagInv {N : ℕ} (d : ℕ) (eps : ℤ) : Fin N → Fin N → Jet d :=
  fun i j => if i = j then (if i.val < d then ofInt 1 else ofInt eps) else ofInt 0

/-- Jet matrix inverse at the origin, expanded to degree 2 in the normal-form
    situation where `G(0)` is diagonal with entries `1,...,1,eps`:
    `Ginv = C0 - C0 (G - C0) C0 + C0 (G - C0) C0 (G - C0) C0`. -/
def metricInv {N : ℕ} (d : ℕ) (eps : ℤ) (G : Fin N → Fin N → Jet d) :
    Fin N → Fin N → Jet d :=
  let C0 := diagInv d (N := N) eps
  let dG := matSub G C0
  matAdd (matSub C0 (matMul (matMul C0 dG) C0))
         (matMul (matMul (matMul (matMul C0 dG) C0) dG) C0)

/-- Partial derivative with respect to base coordinate `i`; zero for internal
    indices `i.val ≥ d`. -/
def dBase (d : ℕ) {N : ℕ} (i : Fin N) (a : Jet d) : Jet d :=
  if h : i.val < d then deriv ⟨i.val, h⟩ a else 0

/-- Twice the Christoffel symbols `2 Γ^A_{BC}` of a jet metric `G`,
    with inverse jet `Ginv`. -/
def christoffel2 {N : ℕ} (d : ℕ) (G Ginv : Fin N → Fin N → Jet d) :
    Fin N → Fin N → Fin N → Jet d :=
  fun a b c =>
    sumFin N (fun e =>
      Ginv a e *
        (dBase d c (G e b) + dBase d b (G e c) - dBase d e (G b c)))

/-- `4` times the Ricci tensor at the origin, as a matrix of jets (only its
    value at the origin is used).  The formula is
    `4 R_{bd} = 2(∂_a Γ₂^a_{bd} - ∂_d Γ₂^a_{ab}) + Γ₂^a_{ae} Γ₂^e_{bd} - Γ₂^a_{de} Γ₂^e_{ba}`. -/
def ricci4 {N : ℕ} (d : ℕ) (G Ginv : Fin N → Fin N → Jet d) :
    Fin N → Fin N → Jet d :=
  fun b dd =>
    let Γ₂ := christoffel2 d G Ginv
    sumFin N (fun a =>
      (ofInt 2) * dBase d a (Γ₂ a b dd)
      - (ofInt 2) * dBase d dd (Γ₂ a a b)
      + sumFin N (fun e => Γ₂ a a e * Γ₂ e b dd - Γ₂ a dd e * Γ₂ e b a))

/-- `4 R[G](0)` for a jet metric `G` with `G(0) = diag(1,...,1,eps)`. -/
def ricciScalar4 {N : ℕ} (d : ℕ) (eps : ℤ) (G : Fin N → Fin N → Jet d) : ℤ :=
  let Ginv := metricInv d eps G
  sumFin N (fun b => sumFin N (fun dd => (Ginv b dd).c * (ricci4 d G Ginv b dd).c))

end Jet

end KK



/-! ===== from `KKN1.lean` ===== -/

namespace KK

open Jet

/-- The `n = 1` Kaluza–Klein metric jet
`ĝ = g_{μν} dx^μ dx^ν + ε e^{2σ} (dz + A_μ dx^μ)^2`
on `Fin d ⊕ Fin 1` (represented on `Fin (d+1)` with `d` the z index). -/
def metricN1 (d : ℕ) (eps : ℤ) (g : Fin d → Fin d → Jet d) (σ : Jet d) (A : Fin d → Jet d) :
    Fin (d + 1) → Fin (d + 1) → Jet d :=
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then
        g ⟨i.val, hi⟩ ⟨j.val, hj⟩
          + Jet.ofInt eps * Jet.exp2 σ * A ⟨i.val, hi⟩ * A ⟨j.val, hj⟩
      else
        Jet.ofInt eps * Jet.exp2 σ * A ⟨i.val, hi⟩
    else
      if hj : j.val < d then
        Jet.ofInt eps * Jet.exp2 σ * A ⟨j.val, hj⟩
      else
        Jet.ofInt eps * Jet.exp2 σ

/-- `□_g σ = g^{μν} ∂_μ ∂_ν σ` evaluated at the origin (with `g(0) = 1`). -/
def box0 (d : ℕ) (σ : Jet d) : ℤ :=
  sumFin d (fun a => (Jet.deriv a (Jet.deriv a σ)).c)

/-- `(∂σ)_g^2 = g^{μν} ∂_μ σ ∂_ν σ` evaluated at the origin (with `g(0) = 1`). -/
def grad20 (d : ℕ) (σ : Jet d) : ℤ :=
  sumFin d (fun a => (σ.l a) * (σ.l a))

/-- `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` at the origin. -/
def F0 {d : ℕ} (A : Fin d → Jet d) (μ ν : Fin d) : ℤ :=
  (A ν).l μ - (A μ).l ν

/-- `F_{μν} F^{μν}` evaluated at the origin (with `g(0) = 1`). -/
def F20 (d : ℕ) (A : Fin d → Jet d) : ℤ :=
  sumFin d (fun μ => sumFin d (fun ν => (F0 A μ ν) * (F0 A μ ν)))

/-- Four times the residual of the `n = 1` Ricci identity of Lemma 2.1:
`4 * (R̂ - (R[g] - 2 □σ - 2 (∂σ)^2 - (ε/4) F^2))`
for a metric jet in normal form at the origin (`g(0) = 1`, `∂g(0) = 0`,
`σ(0) = 0`, `A(0) = 0`). -/
def residualN1_4 (d : ℕ) (eps : ℤ) (g : Fin d → Fin d → Jet d)
    (σ : Jet d) (A : Fin d → Jet d) : ℤ :=
  Jet.ricciScalar4 d eps (metricN1 d eps g σ A)
    - (Jet.ricciScalar4 d eps g
        - 8 * box0 d σ - 8 * grad20 d σ - eps * F20 d A)

/-! ### Deterministic pseudo-random normal-form jets for certificates -/

/-- A small deterministic integer in `{-3,...,3}` from a seed and an index. -/
def coeff (seed idx : ℕ) : ℤ :=
  (Int.ofNat ((seed * 37 + idx * 101 + idx * idx * 13 + 7) % 7)) - 3

/-- Normal-form base metric jet: `g_{μν}(0) = δ_{μν}`, `∂g(0) = 0`,
quadratic coefficients symmetric in `μν`. -/
def baseMetricJet (d : ℕ) (seed : ℕ) : Fin d → Fin d → Jet d :=
  fun μ ν =>
    { c := if μ = ν then (1 : ℤ) else 0
      l := fun _ => 0
      q := fun a b =>
        let i := min μ.val ν.val
        let j := max μ.val ν.val
        let a' := min a.val b.val
        let b' := max a.val b.val
        coeff seed (i * d * d * d + j * d * d + a' * d + b') }

/-- Normal-form jet with zero constant term: random linear and quadratic parts. -/
def linQuadJet (d : ℕ) (seed : ℕ) : Jet d :=
  { c := 0
    l := fun a => coeff seed (1000 + a.val)
    q := fun a b =>
      let a' := min a.val b.val
      let b' := max a.val b.val
      coeff seed (2000 + a' * d + b') }

/-- Normal-form sigma jet (zero constant term). -/
def sigmaJet (d : ℕ) (seed : ℕ) : Jet d := linQuadJet d seed

/-- Normal-form gauge field jets `A^a_μ` (zero constant term). -/
def AJet (d : ℕ) (seed : ℕ) : Fin d → Jet d :=
  fun μ => linQuadJet d (seed + 100 * (μ.val + 1))

/-- The residual for a deterministic seed. -/
def testResidualN1 (d : ℕ) (eps : ℤ) (seed : ℕ) : ℤ :=
  residualN1_4 d eps (baseMetricJet d seed) (sigmaJet d (seed + 1))
    (AJet d (seed + 2))

end KK



/-! ===== from `KKNgen.lean` ===== -/

namespace KK

open Jet

/-- Base index from an index of `Fin (d+n)` known to be `< d`. -/
def baseIx {d n : ℕ} (i : Fin (d + n)) (h : i.val < d) : Fin d := ⟨i.val, h⟩

/-- Internal index from an index of `Fin (d+n)` known to be `≥ d`. -/
def intIx {d n : ℕ} (i : Fin (d + n)) (h : ¬ i.val < d) : Fin n :=
  ⟨i.val - d, by omega⟩

/-- The general `(d,n)` Kaluza–Klein metric jet in normal form
`ĝ_{μν} = g_{μν} + γ_{ab} A^a_μ A^b_ν`, `ĝ_{μa} = γ_{ab} A^b_μ`,
`ĝ_{ab} = γ_{ab}`, with `γ_{ab} = ε e^{2σ} γ̄_{ab}`. -/
def metricGen (d n : ℕ) (eps : ℤ) (g : Fin d → Fin d → Jet d) (σ : Jet d)
    (gbar : Fin n → Fin n → Jet d) (A : Fin n → Fin d → Jet d) :
    Fin (d + n) → Fin (d + n) → Jet d :=
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then
        g (baseIx i hi) (baseIx j hj)
          + sumFin n (fun a => sumFin n (fun b =>
              Jet.ofInt eps * Jet.exp2 σ * gbar a b *
                A a (baseIx i hi) * A b (baseIx j hj)))
      else
        sumFin n (fun b =>
          Jet.ofInt eps * Jet.exp2 σ * gbar b (intIx j hj) * A b (baseIx i hi))
    else
      if hj : j.val < d then
        sumFin n (fun a =>
          Jet.ofInt eps * Jet.exp2 σ * gbar a (intIx i hi) * A a (baseIx j hj))
      else
        Jet.ofInt eps * Jet.exp2 σ * gbar (intIx i hi) (intIx j hj)

/-- The trace term `Tr(γ̄^{-1} ∂_μ γ̄ γ̄^{-1} ∂^μ γ̄)` at the origin
(with `γ̄(0) = 1` and `g(0) = 1`). -/
def traceTerm0 (d n : ℕ) (gbar : Fin n → Fin n → Jet d) : ℤ :=
  sumFin d (fun μ => sumFin n (fun a => sumFin n (fun b =>
    (gbar a b).l μ * (gbar b a).l μ)))

/-- The gauge kinetic term `γ̄_{ab}(0) F^a_{μν} F^{b μν}` at the origin
(with `g(0) = 1`). -/
def gaugeTerm0 (d n : ℕ) (gbar : Fin n → Fin n → Jet d)
    (A : Fin n → Fin d → Jet d) : ℤ :=
  sumFin n (fun a => sumFin n (fun b =>
    (gbar a b).c * sumFin d (fun μ => sumFin d (fun ν =>
      F0 (A a) μ ν * F0 (A b) μ ν))))

/-- Four times the residual of the general-`n` Ricci identity (Theorem 1.2 of
`kk-classical-reduction.md`, Theorem 2.2 of the paper, including the trace term):
`4 * (R̂ - (R[g] - 2n □σ - n(n+1)(∂σ)^2 - (1/4)Tr(γ̄^{-1}∂γ̄)^2
          - (ε/4) γ̄_{ab} F^a F^b))`
for normal-form jets at the origin. -/
def residualGen_4 (d n : ℕ) (eps : ℤ) (g : Fin d → Fin d → Jet d) (σ : Jet d)
    (gbar : Fin n → Fin n → Jet d) (A : Fin n → Fin d → Jet d) : ℤ :=
  Jet.ricciScalar4 d eps (metricGen d n eps g σ gbar A)
    - (Jet.ricciScalar4 d eps g
        - 8 * (n : ℤ) * box0 d σ - 4 * (n : ℤ) * ((n : ℤ) + 1) * grad20 d σ
        - traceTerm0 d n gbar - eps * gaugeTerm0 d n gbar A)

/-! ### Deterministic pseudo-random seeds for `n = 2` and `n = 3` -/

/-- `n = 2` unimodular internal metric jet
`γ̄ = [[1+da, bb], [bb, (1+bb²)/(1+da)]]`, with `da, bb` of zero constant term. -/
def gbar2 (d : ℕ) (seed : ℕ) : Fin 2 → Fin 2 → Jet d :=
  let da := linQuadJet d (seed + 11)
  let bb := linQuadJet d (seed + 23)
  let ainv := Jet.ofInt 1 - da + da * da
  let c22 := (Jet.ofInt 1 + bb * bb) * ainv
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then Jet.ofInt 1 + da
    else if i.val = 0 ∧ j.val = 1 then bb
    else if i.val = 1 ∧ j.val = 0 then bb
    else c22

/-- `n = 3` unimodular internal metric jet `γ̄ = L D Lᵀ` with `L` unit lower
triangular and `D = diag(1+D1, 1+D2, 1/((1+D1)(1+D2)))`. -/
def gbar3 (d : ℕ) (seed : ℕ) : Fin 3 → Fin 3 → Jet d :=
  let l21 := linQuadJet d (seed + 31)
  let l31 := linQuadJet d (seed + 37)
  let l32 := linQuadJet d (seed + 41)
  let D1 := linQuadJet d (seed + 43)
  let D2 := linQuadJet d (seed + 47)
  let d3 := (Jet.ofInt 1 - D1 + D1 * D1) * (Jet.ofInt 1 - D2 + D2 * D2)
  let L : Fin 3 → Fin 3 → Jet d := fun i a =>
    if i.val = a.val then Jet.ofInt 1
    else if i.val = 1 ∧ a.val = 0 then l21
    else if i.val = 2 ∧ a.val = 0 then l31
    else if i.val = 2 ∧ a.val = 1 then l32
    else Jet.ofInt 0
  let D : Fin 3 → Jet d := fun a =>
    if a.val = 0 then Jet.ofInt 1 + D1
    else if a.val = 1 then Jet.ofInt 1 + D2
    else d3
  fun i j => sumFin 3 (fun a => L i a * D a * L j a)

/-- Internal gauge field jets `A^a_μ` for `n` internal directions. -/
def AGen (d n : ℕ) (seed : ℕ) : Fin n → Fin d → Jet d :=
  fun a μ => linQuadJet d (seed + 100 * (a.val + 1) + 7 * (μ.val + 1))

/-- The residual for deterministic `n = 2` seeds. -/
def testResidualN2 (d : ℕ) (eps : ℤ) (seed : ℕ) : ℤ :=
  residualGen_4 d 2 eps (baseMetricJet d seed) (sigmaJet d (seed + 1))
    (gbar2 d seed) (AGen d 2 (seed + 2))

/-- The residual for deterministic `n = 3` seeds. -/
def testResidualN3 (d : ℕ) (eps : ℤ) (seed : ℕ) : ℤ :=
  residualGen_4 d 3 eps (baseMetricJet d seed) (sigmaJet d (seed + 1))
    (gbar3 d seed) (AGen d 3 (seed + 2))

end KK



/-! ===== from `Statement.lean` ===== -/

/-!
# Named statements for §2 of the KK deep-dive (Ricci identities)

The coordinate computation of the Ricci scalar of a truncated 2-jet metric is
defined in `Jet.lean` (`Jet.christoffel2`, `Jet.ricci4`, `Jet.ricciScalar4`,
which compute `4 * R` cleared of denominators).  The Kaluza–Klein metrics and
the residuals of Lemma 2.1 / Theorem 2.2 (note Theorem 1.2) are in `KKN1.lean`
and `KKNgen.lean`.

The two `Prop`s below are the universal jet identities corresponding to the
paper/note statements, in normal form at the evaluation point (`g(0) = 1`,
`∂g(0) = 0`, `σ(0) = 0`, `A(0) = 0`, `γ̄(0) = 1`).  Their exact rational jet
certificates (finitely many seeds, mirroring `results/kk_classical.py`) are
proved in `Certificates.lean`.  A full universal proof over all jets is not
formalised here; the certificate reduces the universal statement to the
evaluation of the explicit integer jet computation at generic rational points.
-/

namespace KK

/-- Normal-form hypotheses at the origin for the `n = 1` jet certificate
(matching `results/kk_classical.py`, `check_n1`). -/
def NormalFormN1 (d : ℕ) (g : Fin d → Fin d → Jet d) (σ : Jet d)
    (A : Fin d → Jet d) : Prop :=
  (∀ μ ν, (g μ ν).c = if μ = ν then 1 else 0) ∧
  (∀ μ ν k, (g μ ν).l k = 0) ∧
  σ.c = 0 ∧ (∀ μ, (A μ).c = 0)

/-- Normal-form hypotheses at the origin for the general-`n` jet certificate
(matching `results/kk_classical.py`, `check_n2`, `check_n3`). -/
def NormalFormGen (d n : ℕ) (g : Fin d → Fin d → Jet d) (σ : Jet d)
    (gbar : Fin n → Fin n → Jet d) (A : Fin n → Fin d → Jet d) : Prop :=
  (∀ μ ν, (g μ ν).c = if μ = ν then 1 else 0) ∧
  (∀ μ ν k, (g μ ν).l k = 0) ∧
  σ.c = 0 ∧
  (∀ a b, (gbar a b).c = if a = b then 1 else 0) ∧
  (∀ a μ, (A a μ).c = 0)

/-- Universal jet statement of Lemma 2.1 (note Lemma 1.1), with `ε² = 1`:
`4 * (R̂ − (R[g] − 2□σ − 2(∂σ)² − (ε/4)F²)) = 0`.
(The factor 4 clears the denominators in the Christoffel/Ricci formula; it is
invertible in `ℚ`.) -/
def Lemma21JetIdentity : Prop :=
  ∀ (d : ℕ) (eps : ℤ), eps ^ 2 = 1 → ∀ g σ A,
    NormalFormN1 d g σ A → residualN1_4 d eps g σ A = 0

/-- Universal jet statement of Theorem 2.2 (note Theorem 1.2), including the
trace term `−¼ Tr(γ̄⁻¹ ∂γ̄ γ̄⁻¹ ∂γ̄)` which is present in the note and in
`kk_classical.py` (it vanishes when `γ̄` is constant):
`4 * (R̂ − (R[g] − 2n□σ − n(n+1)(∂σ)² − ¼Tr(γ̄⁻¹∂γ̄)² − (ε/4)γ̄_ab F^a F^b)) = 0`. -/
def Theorem22JetIdentity : Prop :=
  ∀ (d n : ℕ) (eps : ℤ), eps ^ 2 = 1 → ∀ g σ gbar A,
    NormalFormGen d n g σ gbar A → residualGen_4 d n eps g σ gbar A = 0

/-! ### The deterministic seeds used in `Certificates.lean` are in normal form -/

theorem normalFormN1_seed (d seed : ℕ) :
    NormalFormN1 d (baseMetricJet d seed) (sigmaJet d (seed + 1))
      (AJet d (seed + 2)) := by
  simp [NormalFormN1, baseMetricJet, sigmaJet, linQuadJet, AJet]

theorem normalFormN2_seed (d seed : ℕ) :
    NormalFormGen d 2 (baseMetricJet d seed) (sigmaJet d (seed + 1))
      (gbar2 d seed) (AGen d 2 (seed + 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν; simp [baseMetricJet]
  · intro μ ν k; simp [baseMetricJet]
  · simp [sigmaJet, linQuadJet]
  · intro a b; fin_cases a <;> fin_cases b <;>
      simp [gbar2, linQuadJet, Jet.ofInt_c, Jet.add_c, Jet.sub_c, Jet.mul_c]
  · intro a μ; simp [AGen, linQuadJet]

theorem normalFormN3_seed (d seed : ℕ) :
    NormalFormGen d 3 (baseMetricJet d seed) (sigmaJet d (seed + 1))
      (gbar3 d seed) (AGen d 3 (seed + 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν; simp [baseMetricJet]
  · intro μ ν k; simp [baseMetricJet]
  · simp [sigmaJet, linQuadJet]
  · intro a b; fin_cases a <;> fin_cases b <;>
      simp [gbar3, linQuadJet, Jet.ofInt_c, Jet.add_c, Jet.sub_c, Jet.mul_c, Jet.sumFin]
  · intro a μ; simp [AGen, linQuadJet]

end KK



/-! ===== from `Certificates.lean` ===== -/

open KK

/-!
# Exact rational jet certificates for the KK Ricci identities

Mirrors `results/kk_classical.py` sections [1], [2], [2b] in Lean 4.
All residuals are computed in exact integer arithmetic after clearing
denominators: `residualN1_4 = 4 * residual_Q` and
`residualGen_4 = 4 * residual_Q` (see `Jet.lean` / `KKN1.lean` / `KKNgen.lean`).
-/

namespace KKCert

/-! ## n = 1 (Lemma 2.1), `d = 2, 3, 4`, `eps = ±1`, three seeds each -/

theorem n1_d2_epsp_s0 : testResidualN1 2 (1) 1368 = 0 := by decide
theorem n1_d2_epsp_s1 : testResidualN1 2 (1) 1369 = 0 := by decide
theorem n1_d2_epsp_s2 : testResidualN1 2 (1) 1370 = 0 := by decide
theorem n1_d2_epsm_s0 : testResidualN1 2 (-1) 1168 = 0 := by decide
theorem n1_d2_epsm_s1 : testResidualN1 2 (-1) 1169 = 0 := by decide
theorem n1_d2_epsm_s2 : testResidualN1 2 (-1) 1170 = 0 := by decide

theorem n1_d3_epsp_s0 : testResidualN1 3 (1) 1385 = 0 := by decide
theorem n1_d3_epsp_s1 : testResidualN1 3 (1) 1386 = 0 := by decide
theorem n1_d3_epsp_s2 : testResidualN1 3 (1) 1387 = 0 := by decide
theorem n1_d3_epsm_s0 : testResidualN1 3 (-1) 1185 = 0 := by decide
theorem n1_d3_epsm_s1 : testResidualN1 3 (-1) 1186 = 0 := by decide
theorem n1_d3_epsm_s2 : testResidualN1 3 (-1) 1187 = 0 := by decide

theorem n1_d4_epsp_s0 : testResidualN1 4 (1) 1402 = 0 := by decide
theorem n1_d4_epsp_s1 : testResidualN1 4 (1) 1403 = 0 := by decide
theorem n1_d4_epsp_s2 : testResidualN1 4 (1) 1404 = 0 := by decide
theorem n1_d4_epsm_s0 : testResidualN1 4 (-1) 1202 = 0 := by decide
theorem n1_d4_epsm_s1 : testResidualN1 4 (-1) 1203 = 0 := by decide
theorem n1_d4_epsm_s2 : testResidualN1 4 (-1) 1204 = 0 := by decide

/-! ## n = 2 (Theorem 2.2 / note Theorem 1.2, including the trace term), `d = 2, 4`, `eps = ±1`, three seeds each -/

theorem n2_d2_epsp_s0 : testResidualN2 2 (1) 853 = 0 := by decide
theorem n2_d2_epsp_s1 : testResidualN2 2 (1) 854 = 0 := by decide
theorem n2_d2_epsp_s2 : testResidualN2 2 (1) 855 = 0 := by decide
theorem n2_d2_epsm_s0 : testResidualN2 2 (-1) 753 = 0 := by decide
theorem n2_d2_epsm_s1 : testResidualN2 2 (-1) 754 = 0 := by decide
theorem n2_d2_epsm_s2 : testResidualN2 2 (-1) 755 = 0 := by decide

theorem n2_d4_epsp_s0 : testResidualN2 4 (1) 879 = 0 := by decide
theorem n2_d4_epsp_s1 : testResidualN2 4 (1) 880 = 0 := by decide
theorem n2_d4_epsp_s2 : testResidualN2 4 (1) 881 = 0 := by decide
theorem n2_d4_epsm_s0 : testResidualN2 4 (-1) 779 = 0 := by decide
theorem n2_d4_epsm_s1 : testResidualN2 4 (-1) 780 = 0 := by decide
theorem n2_d4_epsm_s2 : testResidualN2 4 (-1) 781 = 0 := by decide

/-! ## n = 3 (Theorem 2.2 / note Theorem 1.2, including the trace term), `d = 2, 3`, `eps = ±1`, three seeds each -/

theorem n3_d2_epsp_s0 : testResidualN3 2 (1) 962 = 0 := by decide
theorem n3_d2_epsp_s1 : testResidualN3 2 (1) 963 = 0 := by decide
theorem n3_d2_epsp_s2 : testResidualN3 2 (1) 964 = 0 := by decide
theorem n3_d2_epsm_s0 : testResidualN3 2 (-1) 882 = 0 := by decide
theorem n3_d2_epsm_s1 : testResidualN3 2 (-1) 883 = 0 := by decide
theorem n3_d2_epsm_s2 : testResidualN3 2 (-1) 884 = 0 := by decide

theorem n3_d3_epsp_s0 : testResidualN3 3 (1) 973 = 0 := by decide
theorem n3_d3_epsp_s1 : testResidualN3 3 (1) 974 = 0 := by decide
theorem n3_d3_epsp_s2 : testResidualN3 3 (1) 975 = 0 := by decide
theorem n3_d3_epsm_s0 : testResidualN3 3 (-1) 893 = 0 := by decide
theorem n3_d3_epsm_s1 : testResidualN3 3 (-1) 894 = 0 := by decide
theorem n3_d3_epsm_s2 : testResidualN3 3 (-1) 895 = 0 := by decide

end KKCert

#print axioms KKCert.n1_d2_epsp_s0
#print axioms KKCert.n1_d2_epsp_s1
#print axioms KKCert.n1_d2_epsp_s2
#print axioms KKCert.n1_d2_epsm_s0
#print axioms KKCert.n1_d2_epsm_s1
#print axioms KKCert.n1_d2_epsm_s2
#print axioms KKCert.n1_d3_epsp_s0
#print axioms KKCert.n1_d3_epsp_s1
#print axioms KKCert.n1_d3_epsp_s2
#print axioms KKCert.n1_d3_epsm_s0
#print axioms KKCert.n1_d3_epsm_s1
#print axioms KKCert.n1_d3_epsm_s2
#print axioms KKCert.n1_d4_epsp_s0
#print axioms KKCert.n1_d4_epsp_s1
#print axioms KKCert.n1_d4_epsp_s2
#print axioms KKCert.n1_d4_epsm_s0
#print axioms KKCert.n1_d4_epsm_s1
#print axioms KKCert.n1_d4_epsm_s2
#print axioms KKCert.n2_d2_epsp_s0
#print axioms KKCert.n2_d2_epsp_s1
#print axioms KKCert.n2_d2_epsp_s2
#print axioms KKCert.n2_d2_epsm_s0
#print axioms KKCert.n2_d2_epsm_s1
#print axioms KKCert.n2_d2_epsm_s2
#print axioms KKCert.n2_d4_epsp_s0
#print axioms KKCert.n2_d4_epsp_s1
#print axioms KKCert.n2_d4_epsp_s2
#print axioms KKCert.n2_d4_epsm_s0
#print axioms KKCert.n2_d4_epsm_s1
#print axioms KKCert.n2_d4_epsm_s2
#print axioms KKCert.n3_d2_epsp_s0
#print axioms KKCert.n3_d2_epsp_s1
#print axioms KKCert.n3_d2_epsp_s2
#print axioms KKCert.n3_d2_epsm_s0
#print axioms KKCert.n3_d2_epsm_s1
#print axioms KKCert.n3_d2_epsm_s2
#print axioms KKCert.n3_d3_epsp_s0
#print axioms KKCert.n3_d3_epsp_s1
#print axioms KKCert.n3_d3_epsp_s2
#print axioms KKCert.n3_d3_epsm_s0
#print axioms KKCert.n3_d3_epsm_s1
#print axioms KKCert.n3_d3_epsm_s2

