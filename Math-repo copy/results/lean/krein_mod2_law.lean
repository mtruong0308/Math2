/-
  Batch m4 of the second Krein-space formalisation batch: **the mod-2 law**
  (paper "Krein entanglement", §8.2–8.3).

  Conventions, as in `results/lean/krein_ppt_witness.lean` and
  `results/lean/moment_identities.lean`: on a single factor of signature `(1,1)` the index
  `0 : Fin 2` is `+` and `1 : Fin 2` is `−`; `η = eta11`, and the indefinite pairing of two
  vectors `x y : Fin 2 → ℝ` is `[x,y] = ∑ a b, η a b * x a * y b`, so `[x,x] = normSingle x`.
  On a product the signature is `eta4 p q = η p.1 q.1 * η p.2 q.2` and the Kronecker product
  of matrices is `kron A B p q = A p.1 q.1 * B p.2 q.2`.  A *Krein state* on a factor is
  `D ⪰ 0` with `trace (η * D) = 1`; its state is `ρ = ηD`.

  Items:
  * `pure_power_sign` / `pure_power_sign_neg_iff` — Corollary 8.6 in algebraic form: a ghost
    of norm `-a²` has `n`-fold Kronecker power of norm `(-1)ⁿ a^{2n}`.
  * `two_ghost_square_separable` — Theorem 8.5 at `n = 2`: the square of a single ghost atom
    is, after regrouping `(A₁B₁)|(A₂B₂) → (A₁A₂)|(B₁B₂)`, the product of two Krein states,
    both factors exhibited together with their normalisations.
  * `persistent_diagonal_indefinite` — Theorem 8.7 at `n = 2`: `M_A(ρ_w^{⊗2})` is
    `2⁻² diag((-1)^{|ε|})_{ε ∈ {±}²}`, which has diagonal entries `±1/4` and so is indefinite.
-/
import Mathlib

-- some paper hypotheses are kept verbatim even where the proof does not use them
set_option linter.unusedVariables false

open Matrix

namespace KreinModTwo

/-! ## The single-factor data -/

/-- `η` on a factor of signature `(1,1)`: index `0` is `+`, index `1` is `−`. -/
def eta11 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

lemma eta11_zero_zero : eta11 0 0 = 1 := by simp [eta11]
lemma eta11_zero_one : eta11 0 1 = 0 := by simp [eta11]
lemma eta11_one_zero : eta11 1 0 = 0 := by simp [eta11]
lemma eta11_one_one : eta11 1 1 = -1 := by simp [eta11]

/-- The indefinite pairing of a single vector with itself, `[x,x] = ∑ a b, η a b * x a * x b`. -/
def normSingle (u : Fin 2 → ℝ) : ℝ := ∑ a, ∑ b, eta11 a b * u a * u b

/-! ## Item m4.1 — `pure_power_sign` (Corollary 8.6)

Mathlib has no generic tensor power, so the `n`-fold Kronecker power is built on the index
type `Fin n → Fin 2`: the vector `u^{⊗n}` has entries `∏ i, u (ε i)` and the signature on the
power is `∏ i, η (ε i) (ε' i)`.  The norm of a power is computed by the factorisation lemma
`sum_prod_pi₂`. -/

/-- Sums over a function space factorise: `∑ ε, ∏ i, f i (ε i) = ∏ i, ∑ a, f i a`. -/
theorem sum_prod_pi (n : ℕ) (f : Fin n → Fin 2 → ℝ) :
    (∑ ε : Fin n → Fin 2, ∏ i, f i (ε i)) = ∏ i, ∑ a, f i a := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
    (fun i a => f i a)
  rw [Fintype.piFinset_univ] at h
  exact h.symm

/-- The two-variable form of `sum_prod_pi`. -/
theorem sum_prod_pi₂ (n : ℕ) (g : Fin n → Fin 2 → Fin 2 → ℝ) :
    (∑ ε : Fin n → Fin 2, ∑ ε' : Fin n → Fin 2, ∏ i, g i (ε i) (ε' i))
      = ∏ i, ∑ a, ∑ b, g i a b := by
  have h1 : ∀ ε : Fin n → Fin 2, (∑ ε' : Fin n → Fin 2, ∏ i, g i (ε i) (ε' i))
      = ∏ i, ∑ b, g i (ε i) b := fun ε => sum_prod_pi n (fun i b => g i (ε i) b)
  calc (∑ ε : Fin n → Fin 2, ∑ ε' : Fin n → Fin 2, ∏ i, g i (ε i) (ε' i))
      = ∑ ε : Fin n → Fin 2, ∏ i, ∑ b, g i (ε i) b := Finset.sum_congr rfl (fun ε _ => h1 ε)
    _ = ∏ i, ∑ a, ∑ b, g i a b := sum_prod_pi n (fun i a => ∑ b, g i a b)

/-- The `n`-fold Kronecker power of a vector, indexed by `Fin n → Fin 2`. -/
def vecPow (u : Fin 2 → ℝ) (n : ℕ) : (Fin n → Fin 2) → ℝ := fun ε => ∏ i, u (ε i)

/-- The signature of the `n`-fold Kronecker power: `η^{⊗n} (ε, ε') = ∏ i, η (ε i) (ε' i)`. -/
def etaPow (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ :=
  fun ε ε' => ∏ i, eta11 (ε i) (ε' i)

/-- The indefinite norm of the `n`-fold Kronecker power of `u`. -/
def normPow (u : Fin 2 → ℝ) (n : ℕ) : ℝ :=
  ∑ ε, ∑ ε', etaPow n ε ε' * vecPow u n ε * vecPow u n ε'

/-- **The indefinite norm is multiplicative under Kronecker powers**: the norm of the `n`-fold
power is the `n`-th power of the norm.  This is the identity behind Corollary 8.6. -/
theorem normPow_eq (u : Fin 2 → ℝ) (n : ℕ) : normPow u n = (normSingle u) ^ n := by
  have key : ∀ ε ε' : Fin n → Fin 2,
      etaPow n ε ε' * vecPow u n ε * vecPow u n ε'
        = ∏ i, (eta11 (ε i) (ε' i) * u (ε i) * u (ε' i)) := by
    intro ε ε'
    simp only [etaPow, vecPow, Finset.prod_mul_distrib]
  calc normPow u n
      = ∑ ε : Fin n → Fin 2, ∑ ε' : Fin n → Fin 2,
          ∏ i, (eta11 (ε i) (ε' i) * u (ε i) * u (ε' i)) := by
        simp only [normPow]
        exact Finset.sum_congr rfl (fun ε _ => Finset.sum_congr rfl (fun ε' _ => key ε ε'))
    _ = ∏ _i : Fin n, ∑ a, ∑ b, eta11 a b * u a * u b :=
        sum_prod_pi₂ n (fun _ a b => eta11 a b * u a * u b)
    _ = (normSingle u) ^ n := by
        simp only [normSingle]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Item m4.1, `pure_power_sign` (Corollary 8.6, algebraic form).**  If `u` is a ghost,
`[u,u] = -a²` with `a > 0`, then its `n`-fold Kronecker power has `[u^{⊗n}, u^{⊗n}] = (-1)ⁿ a^{2n}`:
negative for odd `n`, positive for even `n`. -/
theorem pure_power_sign (u : Fin 2 → ℝ) (a : ℝ) (ha : 0 < a) (hu : normSingle u = -(a ^ 2))
    (n : ℕ) : normPow u n = (-1) ^ n * a ^ (2 * n) := by
  rw [normPow_eq, hu, neg_pow]
  congr 1
  exact (pow_mul a 2 n).symm

/-- The parity form of `pure_power_sign`: the `n`-th power of a ghost is again a ghost exactly
for odd `n` and is double-positive exactly for even `n` — the mod-2 law. -/
theorem pure_power_sign_neg_iff (u : Fin 2 → ℝ) (a : ℝ) (ha : 0 < a)
    (hu : normSingle u = -(a ^ 2)) (n : ℕ) :
    (normPow u n < 0 ↔ Odd n) ∧ (0 < normPow u n ↔ Even n) := by
  have hpos : 0 < a ^ (2 * n) := pow_pos ha _
  have h := pure_power_sign u a ha hu n
  constructor
  · rw [h]
    constructor
    · intro hlt
      rcases Nat.even_or_odd n with he | ho
      · rw [he.neg_one_pow] at hlt
        nlinarith
      · exact ho
    · intro ho
      rw [ho.neg_one_pow]
      nlinarith
  · rw [h]
    constructor
    · intro hlt
      rcases Nat.even_or_odd n with he | ho
      · exact he
      · rw [ho.neg_one_pow] at hlt
        nlinarith
    · intro he
      rw [he.neg_one_pow]
      simpa using hpos

/-- **Corollary 8.6 for a two-ghost vector.**  If `u` and `w` are ghosts with
`[u,u] = -a²`, `[w,w] = -b²` and `a²b² = 1` (so that `[u⊗w, u⊗w] = 1`), then the `A`-factor of
the `n`-th power has norm `(-1)ⁿ a^{2n}` and the two factor norms multiply to `1`.  The power is
therefore a ghost on the `A` side for odd `n` and double-positive for even `n` — the sign datum
of Corollary 7.3 doubles under the tensor product. -/
theorem pure_power_pair (u w : Fin 2 → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : normSingle u = -(a ^ 2)) (hw : normSingle w = -(b ^ 2)) (hab : a ^ 2 * b ^ 2 = 1)
    (n : ℕ) :
    normPow u n = (-1) ^ n * a ^ (2 * n) ∧ normPow u n * normPow w n = 1 := by
  refine ⟨pure_power_sign u a ha hu n, ?_⟩
  rw [pure_power_sign u a ha hu n, pure_power_sign w b hb hw n]
  have e1 : ((-1 : ℝ) ^ n * a ^ (2 * n)) * ((-1 : ℝ) ^ n * b ^ (2 * n))
      = ((-1 : ℝ) ^ n) ^ 2 * (a ^ (2 * n) * b ^ (2 * n)) := by ring
  rw [e1]
  have e2 : a ^ (2 * n) * b ^ (2 * n) = (a ^ 2 * b ^ 2) ^ n := by
    rw [pow_mul, pow_mul, ← mul_pow]
  rw [e2, hab, one_pow, mul_one]
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow]
    norm_num
  · rw [ho.neg_one_pow]
    norm_num

/-! ## The two-factor data -/

/-- `η` on two factors: `η (a,b) (a',b') = η a a' * η b b'`, as in
`results/lean/krein_ppt_witness.lean`. -/
def eta4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun p q => eta11 p.1 q.1 * eta11 p.2 q.2

/-- The Kronecker product of two single-factor matrices,
`kron A B (a,b) (a',b') = A a a' * B b b'`. -/
def kron (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- The indefinite norm of a vector on two factors, `[x,x] = ∑ p q, η₄ p q x p x q`. -/
def normSingle4 (x : Fin 2 × Fin 2 → ℝ) : ℝ := ∑ p, ∑ q, eta4 p q * x p * x q

/-- The four-fold sum of a product of two single-factor functions factorises. -/
theorem sum4_factor (F G : Fin 2 → Fin 2 → ℝ) :
    (∑ p₁ : Fin 2, ∑ p₂ : Fin 2, ∑ q₁ : Fin 2, ∑ q₂ : Fin 2, F p₁ q₁ * G p₂ q₂)
      = (∑ p₁ : Fin 2, ∑ q₁ : Fin 2, F p₁ q₁) * (∑ p₂ : Fin 2, ∑ q₂ : Fin 2, G p₂ q₂) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ => ?_))
  exact (Finset.sum_mul_sum (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    (fun q₁ => F p₁ q₁) (fun q₂ => G p₂ q₂)).symm

/-- **The indefinite norm is multiplicative**: `[x ⊗ y, x ⊗ y] = [x,x] [y,y]`. -/
theorem norm_tensor (x y : Fin 2 → ℝ) :
    normSingle4 (fun p : Fin 2 × Fin 2 => x p.1 * y p.2) = normSingle x * normSingle y := by
  simp only [normSingle4, normSingle, eta4, Fintype.sum_prod_type]
  have hring : ∀ a b c d : Fin 2,
      eta11 a c * eta11 b d * (x a * y b) * (x c * y d)
        = (eta11 a c * x a * x c) * (eta11 b d * y b * y d) := by
    intro a b c d
    ring
  simp_rw [hring]
  exact sum4_factor (fun a c => eta11 a c * x a * x c) (fun b d => eta11 b d * y b * y d)

/-- Consistency of the `Fin n → Fin 2` model of the Kronecker power: for `n = 1` it is the
vector itself, and for `n = 2` it is the two-factor Kronecker product `u ⊗ u` of `normSingle4`
(so `normPow` really is the norm of the iterated Kronecker product). -/
theorem normPow_one (u : Fin 2 → ℝ) : normPow u 1 = normSingle u := by
  rw [normPow_eq, pow_one]

theorem normPow_two (u : Fin 2 → ℝ) :
    normPow u 2 = normSingle4 (fun p : Fin 2 × Fin 2 => u p.1 * u p.2) := by
  rw [normPow_eq, pow_two, ← norm_tensor u u]

/-- `trace (η * |x⟩⟨x|) = [x,x]` on a single factor. -/
theorem trace_eta_mul_vecMulVec (x : Fin 2 → ℝ) :
    Matrix.trace (eta11 * Matrix.vecMulVec x x) = normSingle x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, normSingle]
  exact Finset.sum_congr rfl (fun a _ =>
    Finset.sum_congr rfl (fun b _ => by ring))

/-- `trace (η₄ * |X⟩⟨X|) = [X,X]` on two factors. -/
theorem trace_eta4_mul_vecMulVec (X : Fin 2 × Fin 2 → ℝ) :
    Matrix.trace (eta4 * Matrix.vecMulVec X X) = normSingle4 X := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, normSingle4]
  exact Finset.sum_congr rfl (fun p _ =>
    Finset.sum_congr rfl (fun q _ => by ring))

lemma posSemidef_vecMulVec (x : Fin 2 → ℝ) : (Matrix.vecMulVec x x).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star x

lemma posSemidef_vecMulVec4 (X : Fin 2 × Fin 2 → ℝ) :
    (Matrix.vecMulVec X X).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star X

/-! ## Item m4.2 — `two_ghost_square_separable` (Theorem 8.5 at `n = 2`)

A single ghost atom: `D = |u ⊗ v⟩⟨u ⊗ v|` with `[u,u] = -a² < 0`, `[v,v] = -b² < 0` and
`[u,u][v,v] = 1`, i.e. `a²b² = 1`.  Its square, regrouped as `(A₁A₂)|(B₁B₂)`, is
`|u⊗u⟩⟨u⊗u| ⊗ |v⊗v⟩⟨v⊗v|`; the two factors have norms `a⁴` and `b⁴`, and dividing the first
by `a⁴` and the second by `b⁴` (with `a⁴b⁴ = 1`) gives a product of two Krein states.  Writing
`1/a⁴ = b⁴` and `1/b⁴ = a⁴` keeps the factors free of division. -/

/-- The rank-one atom `|u ⊗ v⟩⟨u ⊗ v|` on the two-factor space: the D-picture of the pure
state with vector `u ⊗ v`.  It is a Krein state exactly when `[u,u][v,v] = 1`. -/
def atomD (u v : Fin 2 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.vecMulVec (fun p => u p.1 * v p.2) (fun p => u p.1 * v p.2)

/-- The square `|u⊗v⟩⟨u⊗v| ⊗ |u⊗v⟩⟨u⊗v|`, on the two copies `(A₁B₁)` and `(A₂B₂)`. -/
noncomputable def atomSquare (u v : Fin 2 → ℝ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ :=
  fun P Q => atomD u v P.1 Q.1 * atomD u v P.2 Q.2

/-- Regrouping `(A₁B₁)|(A₂B₂) → (A₁A₂)|(B₁B₂)`: the permutation that carries the mode
`((a₁,b₁),(a₂,b₂))` to `((a₁,a₂),(b₁,b₂))`. -/
noncomputable def regroup2
    (S : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ :=
  fun P Q => S ((P.1.1, P.2.1), (P.1.2, P.2.2)) ((Q.1.1, Q.2.1), (Q.1.2, Q.2.2))

/-- The Kronecker product of two block matrices: `A` acts on the `A₁A₂` index, `B` on `B₁B₂`. -/
def kronAB (X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ :=
  fun P Q => X P.1 Q.1 * Y P.2 Q.2

/-- The `A`-factor of the square, normalised: `|u⊗u⟩⟨u⊗u| / a⁴` written as `b⁴ • |u⊗u⟩⟨u⊗u|`
using `a⁴b⁴ = 1`. -/
def ghostA (u : Fin 2 → ℝ) (b : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (b ^ 4) • Matrix.vecMulVec (fun p => u p.1 * u p.2) (fun p => u p.1 * u p.2)

/-- The `B`-factor of the square, normalised: `|v⊗v⟩⟨v⊗v| / b⁴` written as `a⁴ • |v⊗v⟩⟨v⊗v|`. -/
def ghostB (v : Fin 2 → ℝ) (a : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (a ^ 4) • Matrix.vecMulVec (fun p => v p.1 * v p.2) (fun p => v p.1 * v p.2)

lemma ghostA_posSemidef (u : Fin 2 → ℝ) (b : ℝ) (hb : 0 < b) :
    (ghostA u b).PosSemidef :=
  Matrix.PosSemidef.smul (posSemidef_vecMulVec4 _) (by positivity)

lemma ghostB_posSemidef (v : Fin 2 → ℝ) (a : ℝ) (ha : 0 < a) :
    (ghostB v a).PosSemidef :=
  Matrix.PosSemidef.smul (posSemidef_vecMulVec4 _) (by positivity)

/-- The two-ghost atom `|u⊗v⟩⟨u⊗v|` is a Krein state: `trace (η₄ D) = [u,u][v,v] = 1`. -/
theorem atomD_krein (u v : Fin 2 → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : normSingle u = -(a ^ 2)) (hv : normSingle v = -(b ^ 2)) (hab : a ^ 2 * b ^ 2 = 1) :
    (atomD u v).PosSemidef ∧ Matrix.trace (eta4 * atomD u v) = 1 := by
  refine ⟨posSemidef_vecMulVec4 _, ?_⟩
  rw [atomD, trace_eta4_mul_vecMulVec, norm_tensor, hu, hv]
  nlinarith [hab]

lemma a4b4 (a b : ℝ) (hab : a ^ 2 * b ^ 2 = 1) : a ^ 4 * b ^ 4 = 1 := by
  have : a ^ 4 * b ^ 4 = (a ^ 2 * b ^ 2) ^ 2 := by ring
  rw [this, hab]
  norm_num

/-- **The `A`-factor is a Krein state**: `trace (η₄ * ghostA u b) = b⁴ [u⊗u, u⊗u] = b⁴ a⁴ = 1`. -/
theorem ghostA_krein (u : Fin 2 → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : normSingle u = -(a ^ 2)) (hab : a ^ 2 * b ^ 2 = 1) :
    (ghostA u b).PosSemidef ∧ Matrix.trace (eta4 * ghostA u b) = 1 := by
  refine ⟨ghostA_posSemidef u b hb, ?_⟩
  rw [ghostA, Matrix.mul_smul, Matrix.trace_smul, trace_eta4_mul_vecMulVec, norm_tensor, hu,
    smul_eq_mul]
  have h4 : a ^ 4 * b ^ 4 = 1 := a4b4 a b hab
  have e : b ^ 4 * (-(a ^ 2) * -(a ^ 2)) = a ^ 4 * b ^ 4 := by ring
  rw [e, h4]

/-- **The `B`-factor is a Krein state**: `trace (η₄ * ghostB v a) = a⁴ [v⊗v, v⊗v] = a⁴ b⁴ = 1`. -/
theorem ghostB_krein (v : Fin 2 → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hv : normSingle v = -(b ^ 2)) (hab : a ^ 2 * b ^ 2 = 1) :
    (ghostB v a).PosSemidef ∧ Matrix.trace (eta4 * ghostB v a) = 1 := by
  refine ⟨ghostB_posSemidef v a ha, ?_⟩
  rw [ghostB, Matrix.mul_smul, Matrix.trace_smul, trace_eta4_mul_vecMulVec, norm_tensor, hv,
    smul_eq_mul]
  have h4 : a ^ 4 * b ^ 4 = 1 := a4b4 a b hab
  have e : a ^ 4 * (-(b ^ 2) * -(b ^ 2)) = a ^ 4 * b ^ 4 := by ring
  rw [e, h4]

/-- The entrywise form of the regrouping identity. -/
theorem square_eq_kron_apply (u v : Fin 2 → ℝ) (a b : ℝ) (hab : a ^ 2 * b ^ 2 = 1)
    (P Q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    regroup2 (atomSquare u v) P Q = kronAB (ghostA u b) (ghostB v a) P Q := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := P
  obtain ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩⟩ := Q
  simp only [regroup2, atomSquare, kronAB, ghostA, ghostB, atomD, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  have h4 : a ^ 4 * b ^ 4 = 1 := a4b4 a b hab
  have e : (b ^ 4 * (u a1 * u a2 * (u a1' * u a2'))) * (a ^ 4 * (v b1 * v b2 * (v b1' * v b2')))
      = (a ^ 4 * b ^ 4) * (u a1 * v b1 * (u a1' * v b1') * ((u a2 * v b2) * (u a2' * v b2'))) := by
    ring
  rw [e, h4, one_mul]

/-- **Item m4.2, `two_ghost_square_separable` (Theorem 8.5 at `n = 2`).**  A single ghost
atom with `[u,u] = -a²`, `[v,v] = -b²`, `a²b² = 1` is a Krein state; the two factors
`ghostA u b = |u⊗u⟩⟨u⊗u|/a⁴` and `ghostB v a = |v⊗v⟩⟨v⊗v|/b⁴` are Krein states on the
regrouped factors `A₁A₂` and `B₁B₂`; and the regrouped square `D^{⊗2}` is their product. -/
theorem two_ghost_square_separable (u v : Fin 2 → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : normSingle u = -(a ^ 2)) (hv : normSingle v = -(b ^ 2)) (hab : a ^ 2 * b ^ 2 = 1) :
    (atomD u v).PosSemidef ∧ Matrix.trace (eta4 * atomD u v) = 1 ∧
    (ghostA u b).PosSemidef ∧ Matrix.trace (eta4 * ghostA u b) = 1 ∧
    (ghostB v a).PosSemidef ∧ Matrix.trace (eta4 * ghostB v a) = 1 ∧
    regroup2 (atomSquare u v) = kronAB (ghostA u b) (ghostB v a) := by
  have h1 := atomD_krein u v a b ha hb hu hv hab
  have h2 := ghostA_krein u a b ha hb hu hab
  have h3 := ghostB_krein v a b ha hb hv hab
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
    funext fun P => funext fun Q => square_eq_kron_apply u v a b hab P Q⟩

/-- The signature on the regrouped `(A₁A₂)|(B₁B₂)` picture: `η` on the `A`-pair times `η` on
the `B`-pair. -/
def etaPair (P Q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℝ := eta4 P.1 Q.1 * eta4 P.2 Q.2

/-- **The state picture of the same identity**: `ρ_w^{⊗2} = (η_A D_A) ⊗ (η_B D_B)`, a product of
two Krein states, because `η` factors over the regrouping. -/
theorem state_two_ghost_square (u v : Fin 2 → ℝ) (a b : ℝ) (hab : a ^ 2 * b ^ 2 = 1)
    (P Q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    etaPair P Q * regroup2 (atomSquare u v) P Q
      = kronAB (fun P Q => eta4 P Q * ghostA u b P Q)
          (fun P Q => eta4 P Q * ghostB v a P Q) P Q := by
  rw [square_eq_kron_apply u v a b hab]
  simp only [kronAB, etaPair]
  ring

/-! ## Item m4.3 — `persistent_diagonal_indefinite` (Theorem 8.7 at `n = 2`)

`D_w = ½ diag(1,0,0,1)` in the mode order `(++),(+-),(-+),(--)`.  Its square has the four
diagonal modes `((++),(++)), ((++),(--)), ((--),(++)), ((--),(--))`, each with weight `1/4`.
Regrouping to `(A₁A₂)|(B₁B₂)` and applying the charge `M_A(D) = Tr_B((1 ⊗ η_B) D)` of
Definition 8.1 gives `M_A(D_w^{⊗2}) = 4⁻¹ diag(η (a₁,a₁) η (a₂,a₂))`, i.e. entries `±1/4`:
`2⁻² diag((-1)^{|ε|})`.  Note that this *is* the permutation regrouping, not the interleaving:
`((a₁,b₁),(a₂,b₂)) ↦ ((a₁,a₂),(b₁,b₂))`. -/

/-- The diagonal of the one-copy witness `D_w = ½ diag(1,0,0,1)`, in the mode order
`(++),(+-),(-+),(--)`. -/
noncomputable def dwEntry : Fin 2 × Fin 2 → ℝ :=
  fun p => if p = ((0, 0) : Fin 2 × Fin 2) ∨ p = ((1, 1) : Fin 2 × Fin 2) then 1 / 2 else 0

/-- The diagonal witness `D_w = ½(|e₊e₊⟩⟨e₊e₊| + |e₋e₋⟩⟨e₋e₋|)` of Theorem 3.2, one copy. -/
noncomputable def Dw : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.diagonal dwEntry

/-- `D_w^{⊗2}`, on the two copies `(A₁B₁)` and `(A₂B₂)`. -/
noncomputable def DwSquare :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ :=
  fun P Q => Dw P.1 Q.1 * Dw P.2 Q.2

/-- The `B`-side signature on a pair of `B`-modes: `η_B (b,b') = η b₁ b'₁ * η b₂ b'₂`. -/
def etaB (b b' : Fin 2 × Fin 2) : ℝ := eta11 b.1 b'.1 * eta11 b.2 b'.2

/-- `trace (η₄ * diagonal d) = Σ p, η₄ p p * d p`. -/
theorem trace_eta4_diagonal (d : Fin 2 × Fin 2 → ℝ) :
    Matrix.trace (eta4 * Matrix.diagonal d) = ∑ p, eta4 p p * d p := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    have h2 : ¬ (q = p) := hq
    simp [h2]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- `D_w` is positive semidefinite. -/
theorem Dw_posSemidef : Dw.PosSemidef := by
  refine Matrix.PosSemidef.diagonal (fun p => ?_)
  simp only [dwEntry]
  split_ifs <;> norm_num

/-- `D_w` is a Krein state: `trace (η₄ D_w) = ½ + ½ = 1`. -/
theorem trace_eta4_Dw : Matrix.trace (eta4 * Dw) = 1 := by
  rw [Dw, trace_eta4_diagonal]
  simp only [eta4, eta11, dwEntry, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- **Definition 8.1's operator charge** `M_A(D) = Tr_B((1 ⊗ η_B) D)` in the `(A₁A₂)|(B₁B₂)`
picture: `M_A(D) a a' = Σ_b Σ_b', η_B b b' * D((a,b'),(a',b))`.  The `B`-side signature is
inserted *before* the partial trace; this is the convention of the entanglement paper (the
tower paper's charge differs by signs). -/
noncomputable def MA
    (S : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun a a' => ∑ b : Fin 2 × Fin 2, ∑ b' : Fin 2 × Fin 2, etaB b b' * S (a, b') (a', b)

/-- The ordinary partial trace over the `B`-pair: `Tr_B(S) a a' = Σ_b S (a,b) (a',b)`. -/
noncomputable def TrB
    (S : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun a a' => ∑ b : Fin 2 × Fin 2, S (a, b) (a', b)

/-- `1 ⊗ η_B` on the regrouped `(A₁A₂)|(B₁B₂)` picture. -/
def oneEtaB : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ :=
  fun P Q => if P.1 = Q.1 then etaB P.2 Q.2 else 0

/-- **`MA` is Definition 8.1**: `M_A(D) = Tr_B((1 ⊗ η_B) D)`, with `η_B` inserted on the `B`
side *before* the partial trace.  This pins down the sign convention of the paper. -/
theorem MA_eq_TrB
    (S : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ) :
    MA S = TrB (oneEtaB * S) := by
  ext a a'
  simp only [MA, TrB, Matrix.mul_apply, oneEtaB]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have key : (∑ R : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        (if a = R.1 then etaB b R.2 else 0) * S R (a', b))
      = ∑ b' : Fin 2 × Fin 2, etaB b b' * S (a, b') (a', b) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      have h2 : ¬ (a = x) := fun h => hx h.symm
      simp [h2]
    · intro h
      exact absurd (Finset.mem_univ a) h
  exact key.symm

/-- **The charge of the square of the witness**: `M_A(ρ_w^{⊗2})` is diagonal with entries
`4⁻¹ η a₁ a₁ η a₂ a₂ = 2⁻² (-1)^{|ε|}`, `|ε|` the number of minus signs in `a`. -/
theorem MA_DwSquare (a a' : Fin 2 × Fin 2) :
    MA (regroup2 DwSquare) a a' =
      if a = a' then (1 / 4) * (eta11 a.1 a.1 * eta11 a.2 a.2) else 0 := by
  simp only [MA, regroup2, DwSquare, Dw, Matrix.diagonal_apply, etaB, eta11, dwEntry]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨a1', a2'⟩ := a'
  fin_cases a1 <;> fin_cases a2 <;> fin_cases a1' <;> fin_cases a2' <;>
    simp [Fintype.sum_prod_type] <;> norm_num

/-- **Item m4.3, `persistent_diagonal_indefinite` (Theorem 8.7 at `n = 2`).**  The charge
`M_A` of the square of the diagonal witness has diagonal entries `+1/4` at `(++)`, `−1/4` at
`(+-)` and `(-+)`, `+1/4` at `(--)`: the four-dimensional `A`-picture is
`4⁻¹ diag(1,-1,-1,1)`, which is indefinite.  (A diagonal entry is the value of the quadratic
form on a basis vector, so a matrix with both signs on the diagonal is indefinite.) -/
theorem persistent_diagonal_indefinite :
    MA (regroup2 DwSquare) ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = 1 / 4 ∧
    MA (regroup2 DwSquare) ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = -1 / 4 ∧
    MA (regroup2 DwSquare) ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = -1 / 4 ∧
    MA (regroup2 DwSquare) ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [MA_DwSquare] <;> norm_num [eta11]

/-- The same statement in "there is a positive and a negative diagonal entry" form. -/
theorem persistent_diagonal_indefinite' :
    (∃ p : Fin 2 × Fin 2, 0 < MA (regroup2 DwSquare) p p) ∧
    (∃ p : Fin 2 × Fin 2, MA (regroup2 DwSquare) p p < 0) :=
  ⟨⟨(0, 0), by rw [persistent_diagonal_indefinite.1]; norm_num⟩,
   ⟨(0, 1), by rw [persistent_diagonal_indefinite.2.1]; norm_num⟩⟩

/-! ## Axiom audit -/

#print axioms KreinModTwo.normPow_eq
#print axioms KreinModTwo.pure_power_sign
#print axioms KreinModTwo.pure_power_sign_neg_iff
#print axioms KreinModTwo.pure_power_pair
#print axioms KreinModTwo.norm_tensor
#print axioms KreinModTwo.normPow_one
#print axioms KreinModTwo.normPow_two
#print axioms KreinModTwo.atomD_krein
#print axioms KreinModTwo.ghostA_krein
#print axioms KreinModTwo.ghostB_krein
#print axioms KreinModTwo.two_ghost_square_separable
#print axioms KreinModTwo.state_two_ghost_square
#print axioms KreinModTwo.MA_eq_TrB
#print axioms KreinModTwo.Dw_posSemidef
#print axioms KreinModTwo.trace_eta4_Dw
#print axioms KreinModTwo.MA_DwSquare
#print axioms KreinModTwo.persistent_diagonal_indefinite
#print axioms KreinModTwo.persistent_diagonal_indefinite'

end KreinModTwo
