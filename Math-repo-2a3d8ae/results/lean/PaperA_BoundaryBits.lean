/-
  Paper A (`results/tex/signature-mod8.tex`) §4 boundary bits.

  This file formalises the combinatorial/arithmetic layer of the boundary bits
  `ε^σ_ℓ(A)` defined in §4 of Paper A.

  A finite metric group is presented by its block decomposition data: a list of
  2-adic blocks `C r t`, `E r`, `F r` and a list of odd-prime blocks
  `O(p,k,u)`.  On such block data we define the paper's invariants

  * `ell`, the length `ℓ(A) = max_p ℓ_p(A_p)`;
  * `cd`, the phase `c(A,q) ∈ Z/8` read off from the block values of §2;
  * `eps s D`, the boundary bit `ε^σ_ℓ(A)` for `s = σ ∈ {1,-1}`,
    defined by the determinant conditions of §4:
      - at each odd prime `p` with `ℓ_p(A_p) = ℓ(A)`,
        `χ_p(|A_{p'}|) = χ_p(σ ∏ 2u)`;
      - if `ℓ_2(A_2) = ℓ(A)` and there is no `C_1` block,
        `|A_{2'}| ≡ ± U_2(A) (mod 8)`.

  MAIN RESULTS (all proved, no axioms beyond Mathlib's):
  * `eps_scale`: for `n ≥ 1` and `σ = ±1`,
      `ε^σ_{nℓ}(nA) = ε^σ_ℓ(A)` if `n` is odd,
      `ε^σ_{nℓ}(nA) = ε^{σ,even}_ℓ(A)` if `n` is even, where for `σ = +1`
      the even value is always `1`; for `σ = -1` it is the condition
      `χ_p(-1) = 1` at the active odd primes.  In particular
      `eps_one_scale : ε^+_{nℓ}(nA) = 1` for even `n` and `= ε^+_ℓ(A)` for odd `n`.
  * `eps_singleC`, `eps_singleE`, `eps_singleF`, `eps_singleO`: the explicit
    evaluation of the determinant conditions on each block.
  * `eps_C1_pow`: `ε^σ_{n}(C_1(t)^{⊕n}) = 1` for every odd `t`, every `n ≥ 1`
    and both signs `σ = ±1`; in particular for `C_1(1)^{⊕8}` and
    `C_1(1)^{⊕16}` (the `ε^+_ℓ = 1` assertion of Theorem 6.2(ii)).
  * `eps_Cr5_pow`: for `r ≥ 2`, `ε^σ_{n}(C_r(5)^{⊕n}) = 1` iff `n` is even
    (so the odd-`n` boundary obstruction of `C_r(5)` persists under powers).
  * `eps_F_pow`, `eps_E_pow`: `ε^σ_{n}(F_r^{⊕n}) = 1` iff `n` even;
    `ε^σ_{n}(E_r^{⊕n}) = 1` for all `n ≥ 1`.
  * `cd_scale`: the block phase `c` scales as `c(nA) = n c(A)` mod 8.

  NOT formalised here: existence/uniqueness of the block decomposition
  (proved separately for finite metric groups), and the analytic inputs
  (Milgram's congruence and Nikulin's existence criterion) which identify
  these explicit determinant bits with the semantic `epsPD`/`epsBoundary`
  of `PaperA_Section45Ext.lean`.  Every statement in this file is a direct
  computation from the definitions in Paper A §4.
-/

import Mathlib

open scoped BigOperators

namespace PaperA

/-! ## Block data for finite metric groups -/

/-- The 2-adic Wall--Durfee blocks `C_r(t)`, `E_r`, `F_r` of Paper A §2. -/
inductive Block2 where
  | C (r : ℕ) (t : ℤ)
  | E (r : ℕ)
  | F (r : ℕ)
  deriving Repr, DecidableEq

/-- An odd-prime cyclic block `O(p,k,u)` on `Z/p^k`. -/
structure OddBlock where
  p : ℕ
  k : ℕ
  u : ℤ
  deriving Repr, DecidableEq

/-- A finite metric group presented as an orthogonal sum of blocks. -/
structure BlockData where
  b2 : List Block2
  bo : List OddBlock
  deriving Repr, DecidableEq

def Block2.Valid : Block2 → Prop
  | .C r t => 0 < r ∧ t % 2 = 1
  | .E r => 0 < r
  | .F r => 0 < r

/-- Admissibility of an odd block: `p` is an odd prime, `k > 0`, `p ∤ u`. -/
def OddBlock.Valid (b : OddBlock) : Prop :=
  b.p.Prime ∧ b.p % 2 = 1 ∧ 0 < b.k ∧ ¬ (b.p : ℤ) ∣ b.u

def BlockData.Valid (D : BlockData) : Prop :=
  (∀ b ∈ D.b2, b.Valid) ∧ (∀ b ∈ D.bo, b.Valid)

/-! ## Cardinalities and lengths -/

def Block2.card : Block2 → ℕ
  | .C r _ => 2 ^ r
  | .E r => 2 ^ (2 * r)
  | .F r => 2 ^ (2 * r)

def OddBlock.card (b : OddBlock) : ℕ := b.p ^ b.k

def Block2.len : Block2 → ℕ
  | .C _ _ => 1
  | .E _ => 2
  | .F _ => 2

def ell2 (D : BlockData) : ℕ := (D.b2.map Block2.len).sum

/-- `ℓ_p(A)` for an odd prime `p`: number of `O(p,k,u)` blocks. -/
def ellOdd (D : BlockData) (p : ℕ) : ℕ :=
  D.bo.countP (fun b => decide (b.p = p))

/-- `ℓ(A) = max(ℓ_2(A), sup_p ℓ_p(A))`. -/
def ell (D : BlockData) : ℕ :=
  D.bo.foldr (fun b acc => max (ellOdd D b.p) acc) (ell2 D)

/-! ## The character `χ_p` and block phases -/

/-- The Legendre symbol `χ_p(a)`, extended by `0` when `p` is not prime. -/
noncomputable def chi (p : ℕ) (a : ℤ) : ℤ :=
  if h : p.Prime then @legendreSym p ⟨h⟩ a else 0

lemma chi_of_prime {p : ℕ} (hp : p.Prime) (a : ℤ) :
    chi p a = @legendreSym p ⟨hp⟩ a := by
  unfold chi
  rw [dif_pos hp]

lemma chi_mul {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    chi p (a * b) = chi p a * chi p b := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [chi_of_prime hp, chi_of_prime hp, chi_of_prime hp]
  exact legendreSym.mul p a b

lemma chi_one {p : ℕ} (hp : p.Prime) : chi p 1 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [chi_of_prime hp]
  exact legendreSym.at_one p

lemma chi_sq_one {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    chi p a ^ 2 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [chi_of_prime hp]
  exact legendreSym.sq_one (p := p) ha

lemma chi_pow {p : ℕ} (hp : p.Prime) (a : ℤ) (n : ℕ) :
    chi p (a ^ n) = (chi p a) ^ n := by
  induction n with
  | zero => simp [chi_one hp]
  | succ n ih =>
      rw [pow_succ, pow_succ, chi_mul hp, ih]

/-- The sign `ε(t) ∈ {0,1}` of Paper A §2, encoded in `ZMod 8`. -/
def epsT (t : ℤ) : ZMod 8 :=
  if (t : ZMod 8) = 1 ∨ (t : ZMod 8) = 7 then 0 else 1

noncomputable def Block2.phase : Block2 → ZMod 8
  | .C r t => (t : ZMod 8) + 4 * (r : ZMod 8) * epsT t
  | .E _ => 0
  | .F r => 4 * (r : ZMod 8)

noncomputable def OddBlock.phase (b : OddBlock) : ZMod 8 :=
  if b.k % 2 = 0 then 0
  else if b.p % 4 = 3 then 2 * (chi b.p b.u : ZMod 8)
  else if chi b.p b.u = 1 then 0 else 4

/-- The phase `c(A,q) ∈ Z/8` read off from the block values of §2. -/
noncomputable def cd (D : BlockData) : ZMod 8 :=
  (D.b2.map Block2.phase).sum + (D.bo.map OddBlock.phase).sum

/-! ## The explicit boundary conditions -/

def cardOdd (D : BlockData) : ℕ :=
  (D.bo.map OddBlock.card).prod

/-- `|A_{p'}|` for an odd prime `p` (all 2-primary and odd blocks of prime ≠ p). -/
def cardNotP (D : BlockData) (p : ℕ) : ℕ :=
  (D.b2.map Block2.card).prod *
    (D.bo.map (fun b => if b.p = p then 1 else b.p ^ b.k)).prod

/-- The product `∏_{O(p,k,u) at p} 2u`. -/
def prodU (D : BlockData) (p : ℕ) : ℤ :=
  (D.bo.map (fun b => if b.p = p then 2 * b.u else 1)).prod

def countC1 (D : BlockData) : ℕ :=
  D.b2.countP (fun b => match b with
    | .C r _ => decide (r = 1)
    | _ => false)

def countE (D : BlockData) : ℕ :=
  D.b2.countP (fun b => match b with
    | .E _ => true
    | _ => false)

def countF (D : BlockData) : ℕ :=
  D.b2.countP (fun b => match b with
    | .F _ => true
    | _ => false)

/-- The `C_r(t)` product over `r ≥ 2` in `U_2(A)`. -/
def prodCt (D : BlockData) : ZMod 8 :=
  (D.b2.map (fun b => match b with
    | .C r t => if 2 ≤ r then (t : ZMod 8) else 1
    | _ => 1)).prod

/-- `U_2(A) = ∏_{C_r(t), r≥2} t · (-1)^{#E} · 3^{#F} (mod 8)`. -/
def U2 (D : BlockData) : ZMod 8 :=
  prodCt D * (-1 : ZMod 8) ^ countE D * (3 : ZMod 8) ^ countF D

/-- The 2-adic determinant condition of §4. -/
def eps2Cond (D : BlockData) : Bool :=
  if ell2 D = ell D ∧ countC1 D = 0 then
    decide ((cardOdd D : ZMod 8) = U2 D ∨ (cardOdd D : ZMod 8) = -U2 D)
  else true

/-- The contribution of one odd block to the odd-prime determinant conditions. -/
noncomputable def oddCondAt (s : ℤ) (D : BlockData) (b : OddBlock) : Bool :=
  if ellOdd D b.p = ell D then
    decide (chi b.p (cardNotP D b.p : ℤ) = chi b.p (s * prodU D b.p))
  else true

/-- The odd-prime determinant conditions for signature sign `σ = s`. -/
noncomputable def epsOddCond (s : ℤ) (D : BlockData) : Bool :=
  D.bo.all (oddCondAt s D)

/-- The boundary bit `ε^σ_ℓ(A)` for `σ = s ∈ {1,-1}`. -/
noncomputable def eps (s : ℤ) (D : BlockData) : Bool :=
  eps2Cond D && epsOddCond s D

/-- The odd-prime condition in the even-scaling case. -/
noncomputable def epsOddEvenCond (s : ℤ) (D : BlockData) : Bool :=
  D.bo.all (fun b =>
    if ellOdd D b.p = ell D then decide ((1 : ℤ) = chi b.p s) else true)

/-! ## Elementary `ZMod 8` and `ℤ` power lemmas -/

lemma zmod8_pow_even_of_sq_one {x : ZMod 8} (hx : x ^ 2 = 1) {n : ℕ}
    (hn : n % 2 = 0) : x ^ n = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk, pow_mul, hx, one_pow]

lemma zmod8_pow_odd_of_sq_one {x : ZMod 8} (hx : x ^ 2 = 1) {n : ℕ}
    (hn : n % 2 = 1) : x ^ n = x := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [hk, pow_add, pow_mul, hx, one_pow, one_mul, pow_one]

lemma int_pow_even_of_sq_one {x : ℤ} (hx : x ^ 2 = 1) {n : ℕ}
    (hn : n % 2 = 0) : x ^ n = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk, pow_mul, hx, one_pow]

lemma int_pow_odd_of_sq_one {x : ℤ} (hx : x ^ 2 = 1) {n : ℕ}
    (hn : n % 2 = 1) : x ^ n = x := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [hk, pow_add, pow_mul, hx, one_pow, one_mul, pow_one]

lemma zmod8_sq_one_mul {x y : ZMod 8} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    (x * y) ^ 2 = 1 := by
  rw [mul_pow, hx, hy, mul_one]

lemma zmod8_sq_one_pow {x : ZMod 8} (hx : x ^ 2 = 1) (n : ℕ) :
    (x ^ n) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul, hx, one_pow]

lemma zmod8_sq_one_prod {l : List (ZMod 8)} (h : ∀ x ∈ l, x ^ 2 = 1) :
    l.prod ^ 2 = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.prod_cons]
      exact zmod8_sq_one_mul (h a (by simp))
        (ih (fun x hx => h x (by simp [hx])))

lemma zmod8_nat_sq_eq_one {m : ℕ} (hm : m % 2 = 1) :
    ((m : ZMod 8)) ^ 2 = 1 := by
  have h8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  rw [← ZMod.natCast_mod m 8]
  rcases h8 with h | h | h | h <;> rw [h] <;> decide

lemma zmod8_int_sq_eq_one {t : ℤ} (ht : t % 2 = 1) :
    ((t : ZMod 8)) ^ 2 = 1 := by
  have h8 : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
  have hcast : (t : ZMod 8) = ((t % 8 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff']
    omega
  rw [hcast]
  rcases h8 with h | h | h | h <;> rw [h] <;> decide

/-! ## List scaling lemmas -/

lemma countP_flatMap_replicate {α : Type*} (P : α → Bool) (l : List α) (n : ℕ) :
    (l.flatMap (fun a => List.replicate n a)).countP P = n * l.countP P := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.flatMap_cons, List.countP_append, List.countP_replicate, ih]
      by_cases h : P a = true
      · simp [h, Nat.mul_add, add_comm]
      · simp [h]

lemma sum_map_flatMap_replicate {α M : Type*} [AddCommMonoid M]
    (f : α → M) (l : List α) (n : ℕ) :
    ((l.flatMap (fun a => List.replicate n a)).map f).sum = n • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, ih, List.map_cons, List.sum_cons, nsmul_add]

lemma prod_map_flatMap_replicate {α M : Type*} [CommMonoid M]
    (f : α → M) (l : List α) (n : ℕ) :
    ((l.flatMap (fun a => List.replicate n a)).map f).prod = (l.map f).prod ^ n := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
          List.prod_replicate, ih, List.map_cons, List.prod_cons, mul_pow]

lemma all_replicate_of_pos {α : Type*} (P : α → Bool) (a : α) {n : ℕ}
    (hn : 0 < n) : (List.replicate n a).all P = P a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show List.replicate (m + 1 + 1) a = a :: List.replicate (m + 1) a from
        List.replicate_succ, List.all_cons, ih]
      cases P a <;> simp

lemma all_flatMap_replicate {α : Type*} (P : α → Bool) (l : List α) (n : ℕ)
    (hn : 0 < n) :
    (l.flatMap (fun a => List.replicate n a)).all P = l.all P := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.flatMap_cons, List.all_append, ih, all_replicate_of_pos P a hn,
          List.all_cons]

lemma foldr_max_const_replicate {α : Type*} (c : α → ℕ) (a : α) (init n : ℕ)
    (hn : 0 < n) :
    (List.replicate n a).foldr (fun x acc => max (c x) acc) init = max (c a) init := by
  cases n with
  | zero => omega
  | succ m =>
      clear hn
      induction m with
      | zero => simp
      | succ m ih =>
          rw [show List.replicate (m + 1 + 1) a = a :: List.replicate (m + 1) a from
            List.replicate_succ, List.foldr_cons, ih]
          simp [max_assoc]

/-! ## Scaling by `n` -/

def BlockData.scale (n : ℕ) (D : BlockData) : BlockData :=
  { b2 := D.b2.flatMap (fun b => List.replicate n b)
    bo := D.bo.flatMap (fun b => List.replicate n b) }

lemma ell2_scale (n : ℕ) (D : BlockData) :
    ell2 (D.scale n) = n * ell2 D := by
  unfold ell2 BlockData.scale
  simpa [nsmul_eq_mul] using sum_map_flatMap_replicate Block2.len D.b2 n

lemma ellOdd_scale (n : ℕ) (D : BlockData) (p : ℕ) :
    ellOdd (D.scale n) p = n * ellOdd D p := by
  unfold ellOdd BlockData.scale
  exact countP_flatMap_replicate (fun b : OddBlock => decide (b.p = p)) D.bo n

lemma foldr_max_flatMap_scale (D : BlockData) (n : ℕ) (hn : 0 < n) :
    (D.bo.flatMap (fun b => List.replicate n b)).foldr
        (fun b acc => max (n * ellOdd D b.p) acc) (n * ell2 D)
      = n * D.bo.foldr (fun b acc => max (ellOdd D b.p) acc) (ell2 D) := by
  induction D.bo with
  | nil => simp
  | cons b t ih =>
      rw [List.flatMap_cons, List.foldr_append,
          foldr_max_const_replicate (fun x : OddBlock => n * ellOdd D x.p) b
            ((t.flatMap (fun b => List.replicate n b)).foldr
              (fun b acc => max (n * ellOdd D b.p) acc) (n * ell2 D)) n hn,
          ih, List.foldr_cons]
      rcases le_total (ellOdd D b.p)
          (t.foldr (fun b acc => max (ellOdd D b.p) acc) (ell2 D)) with h | h
      · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left n h)]
      · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left n h)]

lemma ell_scale (n : ℕ) (hn : 0 < n) (D : BlockData) :
    ell (D.scale n) = n * ell D := by
  unfold ell
  change (D.bo.flatMap (fun b => List.replicate n b)).foldr
      (fun b acc => max (ellOdd (D.scale n) b.p) acc) (ell2 (D.scale n))
    = n * D.bo.foldr (fun b acc => max (ellOdd D b.p) acc) (ell2 D)
  rw [ell2_scale]
  simp only [ellOdd_scale]
  exact foldr_max_flatMap_scale D n hn

lemma countC1_scale (n : ℕ) (D : BlockData) :
    countC1 (D.scale n) = n * countC1 D := by
  unfold countC1 BlockData.scale
  exact countP_flatMap_replicate (fun b : Block2 => match b with
    | .C r _ => decide (r = 1)
    | _ => false) D.b2 n

lemma countE_scale (n : ℕ) (D : BlockData) :
    countE (D.scale n) = n * countE D := by
  unfold countE BlockData.scale
  exact countP_flatMap_replicate (fun b : Block2 => match b with
    | .E _ => true
    | _ => false) D.b2 n

lemma countF_scale (n : ℕ) (D : BlockData) :
    countF (D.scale n) = n * countF D := by
  unfold countF BlockData.scale
  exact countP_flatMap_replicate (fun b : Block2 => match b with
    | .F _ => true
    | _ => false) D.b2 n

lemma cardOdd_scale (n : ℕ) (D : BlockData) :
    cardOdd (D.scale n) = (cardOdd D) ^ n := by
  unfold cardOdd BlockData.scale OddBlock.card
  simpa using prod_map_flatMap_replicate (fun b : OddBlock => b.p ^ b.k) D.bo n

lemma cardNotP_scale (n : ℕ) (D : BlockData) (p : ℕ) :
    cardNotP (D.scale n) p = (cardNotP D p) ^ n := by
  unfold cardNotP BlockData.scale
  rw [prod_map_flatMap_replicate (fun b : Block2 => b.card) D.b2 n,
      prod_map_flatMap_replicate
        (fun b : OddBlock => if b.p = p then 1 else b.p ^ b.k) D.bo n,
      mul_pow]

lemma prodU_scale (n : ℕ) (D : BlockData) (p : ℕ) :
    prodU (D.scale n) p = (prodU D p) ^ n := by
  unfold prodU BlockData.scale
  exact prod_map_flatMap_replicate
    (fun b : OddBlock => if b.p = p then 2 * b.u else 1) D.bo n

lemma prodCt_scale (n : ℕ) (D : BlockData) :
    prodCt (D.scale n) = (prodCt D) ^ n := by
  unfold prodCt BlockData.scale
  exact prod_map_flatMap_replicate (fun b : Block2 => match b with
    | .C r t => if 2 ≤ r then (t : ZMod 8) else 1
    | _ => 1) D.b2 n

lemma U2_scale (n : ℕ) (D : BlockData) :
    U2 (D.scale n) = (U2 D) ^ n := by
  unfold U2
  rw [prodCt_scale, countE_scale, countF_scale]
  rw [mul_pow, mul_pow]
  have hE : (-1 : ZMod 8) ^ (n * countE D) =
      ((-1 : ZMod 8) ^ countE D) ^ n := by
    rw [Nat.mul_comm n (countE D), pow_mul]
  have hF : (3 : ZMod 8) ^ (n * countF D) =
      ((3 : ZMod 8) ^ countF D) ^ n := by
    rw [Nat.mul_comm n (countF D), pow_mul]
  rw [hE, hF]

lemma cd_scale (n : ℕ) (D : BlockData) :
    cd (D.scale n) = (n : ZMod 8) * cd D := by
  unfold cd BlockData.scale
  rw [sum_map_flatMap_replicate Block2.phase D.b2 n,
      sum_map_flatMap_replicate OddBlock.phase D.bo n, ← smul_add]
  simp [nsmul_eq_mul, mul_add]

/-! ## Multiplicativity of the character values needed for scaling -/

lemma zmod_natCast_ne_zero_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : p ≠ q) : (q : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ q := (CharP.cast_eq_zero_iff (ZMod p) p q).mp h
  rcases hq.eq_one_or_self_of_dvd p hdvd with h1 | hpq
  · exact hp.ne_one h1
  · exact hqp hpq

lemma zmod_nat_prod_ne_zero {p : ℕ} [Fact p.Prime] (l : List ℕ)
    (h : ∀ a ∈ l, (a : ZMod p) ≠ 0) : ((l.prod : ℕ) : ZMod p) ≠ 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.prod_cons, Nat.cast_mul]
      exact mul_ne_zero (h a (by simp))
        (ih (fun b hb => h b (by simp [hb])))

lemma card_notP_zmod_ne_zero {D : BlockData} (hD : D.Valid) {p : ℕ}
    (hp : p.Prime) (hp2 : p % 2 = 1) :
    ((cardNotP D p : ℕ) : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold cardNotP
  rw [Nat.cast_mul]
  apply mul_ne_zero
  · apply zmod_nat_prod_ne_zero
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have h2 : (2 : ZMod p) ≠ 0 := by
      have hne : p ≠ 2 := by omega
      have := zmod_natCast_ne_zero_of_prime_ne hp Nat.prime_two hne
      simpa using this
    cases b with
    | C r t =>
        simp only [Block2.card]
        rw [Nat.cast_pow]
        exact pow_ne_zero _ h2
    | E r =>
        simp only [Block2.card]
        rw [Nat.cast_pow]
        exact pow_ne_zero _ h2
    | F r =>
        simp only [Block2.card]
        rw [Nat.cast_pow]
        exact pow_ne_zero _ h2
  · apply zmod_nat_prod_ne_zero
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    by_cases hbp : b.p = p
    · simp [hbp]
    · simp only [if_neg hbp]
      have hbvalid := hD.2 b hb
      have hqprime : b.p.Prime := hbvalid.1
      have hne : p ≠ b.p := by omega
      have hq : (b.p : ZMod p) ≠ 0 :=
        zmod_natCast_ne_zero_of_prime_ne hp hqprime hne
      rw [Nat.cast_pow]
      exact pow_ne_zero _ hq

lemma chi_cardNotP_sq_one {D : BlockData} (hD : D.Valid) {p : ℕ}
    (hp : p.Prime) (hp2 : p % 2 = 1) :
    chi p (cardNotP D p : ℤ) ^ 2 = 1 := by
  apply chi_sq_one hp
  simpa using card_notP_zmod_ne_zero hD hp hp2

lemma prod_cond_ne_zero {p : ℕ} [Fact p.Prime] (l : List OddBlock)
    (hvalid : ∀ b ∈ l, b.Valid) (hp : p.Prime) (hp2 : p % 2 = 1) :
    (((l.map (fun b => if b.p = p then 2 * b.u else 1)).prod : ℤ) : ZMod p) ≠ 0 := by
  induction l with
  | nil => simp
  | cons b t ih =>
      rw [List.map_cons, List.prod_cons, Int.cast_mul]
      apply mul_ne_zero
      · by_cases hbp : b.p = p
        · simp only [if_pos hbp]
          have hb := hvalid b (by simp)
          have hu : (b.u : ZMod p) ≠ 0 := by
            intro h
            have hdvd : (p : ℤ) ∣ b.u :=
              (CharP.intCast_eq_zero_iff (ZMod p) p b.u).mp h
            have hdvd' : (b.p : ℤ) ∣ b.u := by
              rw [hbp]
              exact hdvd
            exact hb.2.2.2 hdvd'
          have h2 : (2 : ZMod p) ≠ 0 := by
            have hne : p ≠ 2 := by omega
            have := zmod_natCast_ne_zero_of_prime_ne hp Nat.prime_two hne
            simpa using this
          simpa [Int.cast_mul] using mul_ne_zero h2 hu
        · simp [hbp]
      · exact ih (fun x hx => hvalid x (by simp [hx]))

lemma prodU_zmod_ne_zero {D : BlockData} (hD : D.Valid) {p : ℕ}
    (hp : p.Prime) (hp2 : p % 2 = 1) :
    ((prodU D p : ℤ) : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold prodU
  exact prod_cond_ne_zero D.bo hD.2 hp hp2

lemma chi_prodU_sq_one {D : BlockData} (hD : D.Valid) {p : ℕ}
    (hp : p.Prime) (hp2 : p % 2 = 1) :
    chi p (prodU D p) ^ 2 = 1 := by
  apply chi_sq_one hp
  exact prodU_zmod_ne_zero hD hp hp2

lemma chi_sq_one_of_pm_one {p : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : chi p s ^ 2 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  rcases hs with rfl | rfl
  · rw [chi_one hp]
    norm_num
  · apply chi_sq_one hp
    intro h
    have h1 : ((1 : ℤ) : ZMod p) = 0 := by
      have hneg : (((-1 : ℤ) : ZMod p)) = -(((1 : ℤ) : ZMod p)) := by simp
      rw [hneg] at h
      exact neg_eq_zero.mp h
    simp at h1

/-! ## The 2-adic condition under scaling -/

lemma prodCt_sq_one {D : BlockData} (hD : D.Valid) : (prodCt D) ^ 2 = 1 := by
  unfold prodCt
  apply zmod8_sq_one_prod
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  cases b with
  | C r t =>
      by_cases h : 2 ≤ r
      · simp only [if_pos h]
        exact zmod8_int_sq_eq_one (hD.1 _ hb).2
      · simp [h]
  | E r => simp
  | F r => simp

lemma cardOdd_sq_one {D : BlockData} (hD : D.Valid) :
    ((cardOdd D : ℕ) : ZMod 8) ^ 2 = 1 := by
  unfold cardOdd
  have hcast : ((((D.bo.map OddBlock.card).prod : ℕ)) : ZMod 8)
      = (D.bo.map (fun b => ((OddBlock.card b : ℕ) : ZMod 8))).prod := by
    induction D.bo with
    | nil => simp
    | cons b t ih =>
        simp [List.map_cons, List.prod_cons, Nat.cast_mul, ih]
  rw [hcast]
  apply zmod8_sq_one_prod
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  unfold OddBlock.card
  rw [Nat.cast_pow]
  have hbval := hD.2 b hb
  have hp2 : ((b.p : ZMod 8)) ^ 2 = 1 := zmod8_nat_sq_eq_one hbval.2.1
  rw [← pow_mul, Nat.mul_comm b.k 2, pow_mul, hp2, one_pow]

lemma U2_sq_one {D : BlockData} (hD : D.Valid) : (U2 D) ^ 2 = 1 := by
  unfold U2
  have hp := prodCt_sq_one hD
  have hneg : (((-1 : ZMod 8) ^ countE D) ^ 2) = 1 := by
    rw [zmod8_sq_one_pow (by decide : ((-1 : ZMod 8) ^ 2) = 1) (countE D)]
  have hthree : (((3 : ZMod 8) ^ countF D) ^ 2) = 1 := by
    rw [zmod8_sq_one_pow (by decide : ((3 : ZMod 8) ^ 2) = 1) (countF D)]
  exact zmod8_sq_one_mul (zmod8_sq_one_mul hp hneg) hthree

lemma eps2Cond_scale (D : BlockData) (hD : D.Valid) (n : ℕ) (hn : 0 < n) :
    eps2Cond (D.scale n) = if n % 2 = 0 then true else eps2Cond D := by
  by_cases hpar : n % 2 = 0
  · rw [if_pos hpar]
    unfold eps2Cond
    rw [ell2_scale, ell_scale n hn D, countC1_scale]
    split_ifs with hc
    · have h2 : (cardOdd (D.scale n) : ZMod 8) = 1 := by
        rw [cardOdd_scale, Nat.cast_pow]
        exact zmod8_pow_even_of_sq_one (cardOdd_sq_one hD) hpar
      have hu : U2 (D.scale n) = 1 := by
        rw [U2_scale]
        exact zmod8_pow_even_of_sq_one (U2_sq_one hD) hpar
      rw [h2, hu]
      simp
    · rfl
  · rw [if_neg hpar]
    have hodd : n % 2 = 1 := by omega
    have hmul_iff : n * ell2 D = n * ell D ↔ ell2 D = ell D := by
      constructor
      · intro h; exact Nat.eq_of_mul_eq_mul_left hn h
      · intro h; rw [h]
    have hmul0 : n * countC1 D = 0 ↔ countC1 D = 0 := by
      constructor
      · intro h
        rcases Nat.mul_eq_zero.mp h with h1 | h2
        · omega
        · exact h2
      · intro h; rw [h, Nat.mul_zero]
    have h2 : (cardOdd (D.scale n) : ZMod 8) = (cardOdd D : ZMod 8) := by
      rw [cardOdd_scale, Nat.cast_pow]
      exact zmod8_pow_odd_of_sq_one (cardOdd_sq_one hD) hodd
    have hu : U2 (D.scale n) = U2 D := by
      rw [U2_scale]
      exact zmod8_pow_odd_of_sq_one (U2_sq_one hD) hodd
    unfold eps2Cond
    rw [ell2_scale, ell_scale n hn D, countC1_scale]
    by_cases hc : ell2 D = ell D ∧ countC1 D = 0
    · have hc' : n * ell2 D = n * ell D ∧ n * countC1 D = 0 :=
        ⟨hmul_iff.mpr hc.1, hmul0.mpr hc.2⟩
      rw [if_pos hc', if_pos hc, h2, hu]
    · have hc' : ¬ (n * ell2 D = n * ell D ∧ n * countC1 D = 0) :=
        fun h => hc ⟨hmul_iff.mp h.1, hmul0.mp h.2⟩
      rw [if_neg hc', if_neg hc]
/-! ## The odd-prime conditions under scaling -/

lemma list_all_congr {α : Type*} {P Q : α → Bool} :
    ∀ (l : List α), (∀ a ∈ l, P a = Q a) → l.all P = l.all Q
  | [], _ => rfl
  | a :: t, h => by
      simp only [List.all_cons]
      rw [h a (by simp), list_all_congr t (fun x hx => h x (by simp [hx]))]

lemma oddCondAt_scale_odd {D : BlockData} (hD : D.Valid) {s : ℤ}
    (hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1) (n : ℕ) (hn : 0 < n)
    (hodd : n % 2 = 1) {b : OddBlock} (hb : b ∈ D.bo) :
    oddCondAt s (D.scale n) b = oddCondAt s D b := by
  unfold oddCondAt
  rw [ell_scale n hn D, ellOdd_scale n D b.p]
  have hmul : n * ellOdd D b.p = n * ell D ↔ ellOdd D b.p = ell D := by
    constructor
    · intro h; exact Nat.eq_of_mul_eq_mul_left hn h
    · intro h; rw [h]
  by_cases hc : ellOdd D b.p = ell D
  · have hc' : n * ellOdd D b.p = n * ell D := by rw [hc]
    simp only [hc, hc', if_true]
    have hbval := hD.2 b hb
    have hp : b.p.Prime := hbval.1
    have hp2 : b.p % 2 = 1 := hbval.2.1
    have hcard := chi_cardNotP_sq_one hD hp hp2
    have hprod := chi_prodU_sq_one hD hp hp2
    have hcardn : chi b.p ((cardNotP (D.scale n) b.p : ℕ) : ℤ) =
        chi b.p (cardNotP D b.p : ℤ) := by
      have hcn : ((cardNotP (D.scale n) b.p : ℕ) : ℤ) =
          ((cardNotP D b.p : ℤ)) ^ n := by
        rw [cardNotP_scale]
        push_cast
        ring
      rw [hcn, chi_pow hp, int_pow_odd_of_sq_one hcard hodd]
    have hprodn : chi b.p (s * prodU (D.scale n) b.p) =
        chi b.p (s * prodU D b.p) := by
      rw [prodU_scale, chi_mul hp, chi_pow hp, int_pow_odd_of_sq_one hprod hodd]
      rw [chi_mul hp]
    rw [hcardn, hprodn]
  · have hc' : ¬ (n * ellOdd D b.p = n * ell D) := fun h => hc (hmul.mp h)
    simp only [hc, hc', if_false]

lemma oddCondAt_scale_even {D : BlockData} (hD : D.Valid) {s : ℤ}
    (hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1) (n : ℕ) (hn : 0 < n)
    (heven : n % 2 = 0) {b : OddBlock} (hb : b ∈ D.bo) :
    oddCondAt s (D.scale n) b =
      (if ellOdd D b.p = ell D then decide ((1 : ℤ) = chi b.p s) else true) := by
  unfold oddCondAt
  rw [ell_scale n hn D, ellOdd_scale n D b.p]
  have hmul : n * ellOdd D b.p = n * ell D ↔ ellOdd D b.p = ell D := by
    constructor
    · intro h; exact Nat.eq_of_mul_eq_mul_left hn h
    · intro h; rw [h]
  by_cases hc : ellOdd D b.p = ell D
  · have hc' : n * ellOdd D b.p = n * ell D := by rw [hc]
    simp only [hc, hc', if_true]
    have hbval := hD.2 b hb
    have hp : b.p.Prime := hbval.1
    have hp2 : b.p % 2 = 1 := hbval.2.1
    have hcard := chi_cardNotP_sq_one hD hp hp2
    have hprod := chi_prodU_sq_one hD hp hp2
    have hcardn : chi b.p ((cardNotP (D.scale n) b.p : ℕ) : ℤ) = 1 := by
      have hcn : ((cardNotP (D.scale n) b.p : ℕ) : ℤ) =
          ((cardNotP D b.p : ℤ)) ^ n := by
        rw [cardNotP_scale]
        push_cast
        ring
      rw [hcn, chi_pow hp, int_pow_even_of_sq_one hcard heven]
    have hprodn : chi b.p (s * prodU (D.scale n) b.p) = chi b.p s := by
      rw [prodU_scale, chi_mul hp, chi_pow hp, int_pow_even_of_sq_one hprod heven, mul_one]
    rw [hcardn, hprodn]
  · have hc' : ¬ (n * ellOdd D b.p = n * ell D) := fun h => hc (hmul.mp h)
    simp only [hc, hc', if_false]

lemma epsOddCond_scale_odd {D : BlockData} (hD : D.Valid) {s : ℤ}
    (hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1) (n : ℕ) (hn : 0 < n)
    (hodd : n % 2 = 1) :
    epsOddCond s (D.scale n) = epsOddCond s D := by
  unfold epsOddCond
  rw [show (D.scale n).bo = D.bo.flatMap (fun b => List.replicate n b) from rfl]
  rw [all_flatMap_replicate (oddCondAt s (D.scale n)) D.bo n hn]
  apply list_all_congr
  intro b hb
  exact oddCondAt_scale_odd hD hsq n hn hodd hb

lemma epsOddCond_scale_even {D : BlockData} (hD : D.Valid) {s : ℤ}
    (hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1) (n : ℕ) (hn : 0 < n)
    (heven : n % 2 = 0) :
    epsOddCond s (D.scale n) = epsOddEvenCond s D := by
  unfold epsOddCond epsOddEvenCond
  rw [show (D.scale n).bo = D.bo.flatMap (fun b => List.replicate n b) from rfl]
  rw [all_flatMap_replicate (oddCondAt s (D.scale n)) D.bo n hn]
  apply list_all_congr
  intro b hb
  exact oddCondAt_scale_even hD hsq n hn heven hb

/-! ## Main scaling theorem for the boundary bit -/

theorem eps_scale {s : ℤ}
    (hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1)
    {D : BlockData} (hD : D.Valid) {n : ℕ} (hn : 0 < n) :
    eps s (D.scale n) =
      if n % 2 = 0 then epsOddEvenCond s D else eps s D := by
  by_cases hpar : n % 2 = 0
  · rw [if_pos hpar]
    have h2 := eps2Cond_scale D hD n hn
    rw [if_pos hpar] at h2
    unfold eps
    rw [h2, epsOddCond_scale_even hD hsq n hn hpar]
    simp
  · have hodd : n % 2 = 1 := by omega
    rw [if_neg hpar]
    have h2 := eps2Cond_scale D hD n hn
    rw [if_neg hpar] at h2
    unfold eps
    rw [h2, epsOddCond_scale_odd hD hsq n hn hodd]

lemma epsOddEvenCond_one {D : BlockData} (hD : D.Valid) :
    epsOddEvenCond (1 : ℤ) D = true := by
  unfold epsOddEvenCond
  rw [List.all_eq_true]
  intro b hb
  by_cases hc : ellOdd D b.p = ell D
  · simp only [hc, if_true]
    have hp : b.p.Prime := (hD.2 b hb).1
    rw [chi_one hp]
    simp
  · simp [hc]

theorem eps_one_scale {D : BlockData} (hD : D.Valid) {n : ℕ} (hn : 0 < n) :
    eps (1 : ℤ) (D.scale n) = if n % 2 = 0 then true else eps (1 : ℤ) D := by
  have hsq : ∀ p, p.Prime → p % 2 = 1 → chi p (1 : ℤ) ^ 2 = 1 := by
    intro p hp hp2
    rw [chi_one hp]
    norm_num
  rw [eps_scale hsq hD hn]
  by_cases hpar : n % 2 = 0
  · rw [if_pos hpar, if_pos hpar, epsOddEvenCond_one hD]
  · rw [if_neg hpar, if_neg hpar]

theorem eps_neg_one_scale {D : BlockData} (hD : D.Valid) {n : ℕ} (hn : 0 < n) :
    eps (-1 : ℤ) (D.scale n) =
      if n % 2 = 0 then epsOddEvenCond (-1 : ℤ) D else eps (-1 : ℤ) D := by
  apply eps_scale ?_ hD hn
  intro p hp hp2
  exact chi_sq_one_of_pm_one hp hp2 (Or.inr rfl)

/-! ## Single-block evaluations of the boundary bit -/

def singleC (r : ℕ) (t : ℤ) : BlockData := ⟨[Block2.C r t], []⟩
def singleE (r : ℕ) : BlockData := ⟨[Block2.E r], []⟩
def singleF (r : ℕ) : BlockData := ⟨[Block2.F r], []⟩
def singleO (b : OddBlock) : BlockData := ⟨[], [b]⟩

lemma singleC_valid {r : ℕ} {t : ℤ} (hr : 0 < r) (ht : t % 2 = 1) :
    (singleC r t).Valid := by
  constructor
  · intro b hb
    simp [singleC] at hb
    subst hb
    exact ⟨hr, ht⟩
  · intro b hb
    simp [singleC] at hb

lemma singleE_valid {r : ℕ} (hr : 0 < r) : (singleE r).Valid := by
  constructor
  · intro b hb
    simp [singleE] at hb
    subst hb
    exact hr
  · intro b hb
    simp [singleE] at hb

lemma singleF_valid {r : ℕ} (hr : 0 < r) : (singleF r).Valid := by
  constructor
  · intro b hb
    simp [singleF] at hb
    subst hb
    exact hr
  · intro b hb
    simp [singleF] at hb

lemma singleO_valid {b : OddBlock} (hb : b.Valid) : (singleO b).Valid := by
  constructor
  · intro x hx
    simp [singleO] at hx
  · intro x hx
    simp [singleO] at hx
    subst hx
    exact hb

theorem eps_singleC (s : ℤ) {r : ℕ} (hr : 0 < r) (t : ℤ) :
    eps s (singleC r t) =
      if r = 1 then true
      else decide ((1 : ZMod 8) = (t : ZMod 8) ∨ (1 : ZMod 8) = -(t : ZMod 8)) := by
  by_cases hr1 : r = 1
  · subst hr1
    simp [eps, eps2Cond, epsOddCond, singleC, ell2, ell, ellOdd, countC1,
      cardOdd, U2, prodCt, countE, countF]
  · have hr2 : 2 ≤ r := by omega
    rw [if_neg hr1]
    simp [eps, eps2Cond, epsOddCond, singleC, ell2, ell, ellOdd, countC1,
      cardOdd, U2, prodCt, countE, countF, hr1, hr2]

theorem eps_singleE (s : ℤ) {r : ℕ} (hr : 0 < r) :
    eps s (singleE r) = true := by
  simp [eps, eps2Cond, epsOddCond, singleE, ell2, ell, ellOdd, countC1,
    cardOdd, U2, prodCt, countE, countF]

theorem eps_singleF (s : ℤ) {r : ℕ} (hr : 0 < r) :
    eps s (singleF r) = false := by
  simp [eps, eps2Cond, epsOddCond, singleF, ell2, ell, ellOdd, countC1,
    cardOdd, U2, prodCt, countE, countF]
  decide

theorem eps_singleO (s : ℤ) (b : OddBlock) (hb : b.Valid) :
    eps s (singleO b) = decide (chi b.p 1 = chi b.p (s * (2 * b.u))) := by
  unfold eps eps2Cond epsOddCond oddCondAt singleO
  simp [ell2, ell, ellOdd, countC1, cardOdd, U2, prodCt, countE, countF,
    cardNotP, prodU]

/-! ## Consequences: powers of the basic blocks -/

theorem eps_E_pow {s : ℤ} (hs : s = 1 ∨ s = -1) {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    eps s (BlockData.scale n (singleE r)) = true := by
  have hD := singleE_valid hr
  have hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1 :=
    fun p hp hp2 => chi_sq_one_of_pm_one hp hp2 hs
  rw [eps_scale hsq hD hn]
  by_cases hpar : n % 2 = 0
  · simp [hpar, epsOddEvenCond, singleE]
  · simp [hpar, eps_singleE s hr]

theorem eps_F_pow {s : ℤ} (hs : s = 1 ∨ s = -1) {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    eps s (BlockData.scale n (singleF r)) = decide (n % 2 = 0) := by
  have hD := singleF_valid hr
  have hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1 :=
    fun p hp hp2 => chi_sq_one_of_pm_one hp hp2 hs
  rw [eps_scale hsq hD hn]
  by_cases hpar : n % 2 = 0
  · simp [hpar, epsOddEvenCond, singleF]
  · simp [hpar, eps_singleF s hr]

theorem eps_C1_pow {s : ℤ} (hs : s = 1 ∨ s = -1) {t : ℤ} (ht : t % 2 = 1)
    {n : ℕ} (hn : 0 < n) :
    eps s (BlockData.scale n (singleC 1 t)) = true := by
  have hD : (singleC 1 t).Valid := singleC_valid (r := 1) (t := t) (by norm_num) ht
  have hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1 :=
    fun p hp hp2 => chi_sq_one_of_pm_one hp hp2 hs
  rw [eps_scale hsq hD hn]
  by_cases hpar : n % 2 = 0
  · simp [hpar, epsOddEvenCond, singleC]
  · rw [if_neg hpar]
    simpa using eps_singleC (s := s) (r := 1) (by norm_num : 0 < 1) t

theorem eps_Cr5_pow {s : ℤ} (hs : s = 1 ∨ s = -1) {r n : ℕ} (hr : 2 ≤ r)
    (hn : 0 < n) :
    eps s (BlockData.scale n (singleC r 5)) = decide (n % 2 = 0) := by
  have hD : (singleC r 5).Valid :=
    singleC_valid (r := r) (t := 5) (by omega : 0 < r) (by norm_num : (5 : ℤ) % 2 = 1)
  have hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1 :=
    fun p hp hp2 => chi_sq_one_of_pm_one hp hp2 hs
  rw [eps_scale hsq hD hn]
  by_cases hpar : n % 2 = 0
  · simp [hpar, epsOddEvenCond, singleC]
  · rw [if_neg hpar]
    have hr1 : r ≠ 1 := by omega
    have h := eps_singleC s (by omega : 0 < r) 5
    rw [if_neg hr1] at h
    have hdec : ¬ ((1 : ZMod 8) = (5 : ZMod 8) ∨
        (1 : ZMod 8) = -(5 : ZMod 8)) := by decide
    have hfalse : eps s (singleC r 5) = false := by
      rw [h]
      simp [hdec]
    rw [hfalse]
    simp [hpar]

theorem eps_Cr1_pow {s : ℤ} (hs : s = 1 ∨ s = -1) {r n : ℕ} (hr : 0 < r)
    (hn : 0 < n) :
    eps s (BlockData.scale n (singleC r 1)) = true := by
  have hD : (singleC r 1).Valid :=
    singleC_valid (r := r) (t := 1) hr (by norm_num : (1 : ℤ) % 2 = 1)
  have hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1 :=
    fun p hp hp2 => chi_sq_one_of_pm_one hp hp2 hs
  rw [eps_scale hsq hD hn]
  by_cases hpar : n % 2 = 0
  · simp [hpar, epsOddEvenCond, singleC]
  · rw [if_neg hpar]
    have h := eps_singleC s hr 1
    by_cases hr1 : r = 1
    · rw [h, if_pos hr1]
    · rw [h, if_neg hr1]
      simp

theorem eps_Cr7_pow {s : ℤ} (hs : s = 1 ∨ s = -1) {r n : ℕ} (hr : 2 ≤ r)
    (hn : 0 < n) :
    eps s (BlockData.scale n (singleC r 7)) = true := by
  have hD : (singleC r 7).Valid :=
    singleC_valid (r := r) (t := 7) (by omega : 0 < r) (by norm_num : (7 : ℤ) % 2 = 1)
  have hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1 :=
    fun p hp hp2 => chi_sq_one_of_pm_one hp hp2 hs
  rw [eps_scale hsq hD hn]
  by_cases hpar : n % 2 = 0
  · simp [hpar, epsOddEvenCond, singleC]
  · rw [if_neg hpar]
    have h := eps_singleC s (by omega : 0 < r) 7
    have hr1 : r ≠ 1 := by omega
    rw [h, if_neg hr1]
    have htrue : ((1 : ZMod 8) = (7 : ZMod 8) ∨
        (1 : ZMod 8) = -(7 : ZMod 8)) := by decide
    simp [htrue]

lemma epsOddEvenCond_singleO (s : ℤ) (b : OddBlock) (hb : b.Valid) :
    epsOddEvenCond s (singleO b) = decide ((1 : ℤ) = chi b.p s) := by
  unfold epsOddEvenCond singleO
  simp [ell2, ell, ellOdd]

theorem eps_O_pow {s : ℤ} (hs : s = 1 ∨ s = -1) (b : OddBlock) (hb : b.Valid)
    {n : ℕ} (hn : 0 < n) :
    eps s (BlockData.scale n (singleO b)) =
      if n % 2 = 0 then decide ((1 : ℤ) = chi b.p s)
      else decide (chi b.p 1 = chi b.p (s * (2 * b.u))) := by
  have hD := singleO_valid hb
  have hsq : ∀ p, p.Prime → p % 2 = 1 → chi p s ^ 2 = 1 :=
    fun p hp hp2 => chi_sq_one_of_pm_one hp hp2 hs
  rw [eps_scale hsq hD hn]
  by_cases hpar : n % 2 = 0
  · simp [hpar, epsOddEvenCond_singleO s b hb]
  · simp [hpar, eps_singleO s b hb]

theorem eps_C1_pow_eight : eps (1 : ℤ) (BlockData.scale 8 (singleC 1 1)) = true := by
  simpa using eps_C1_pow (s := 1) (Or.inl rfl) (t := (1 : ℤ))
    (by norm_num) (n := 8) (by norm_num)

theorem eps_C1_pow_sixteen : eps (1 : ℤ) (BlockData.scale 16 (singleC 1 1)) = true := by
  simpa using eps_C1_pow (s := 1) (Or.inl rfl) (t := (1 : ℤ))
    (by norm_num) (n := 16) (by norm_num)

lemma ell_singleC (r : ℕ) (t : ℤ) : ell (singleC r t) = 1 := by
  simp [ell, ell2, singleC, Block2.len]

lemma cd_singleC_one : cd (singleC 1 1) = 1 := by
  simp [cd, singleC, Block2.phase, epsT]

/-- The complete block data of `C_1(1)^{⊕n}`: `ℓ = n`, `c = n mod 8`, `ε^+ = 1`. -/
theorem C1_pow_data {n : ℕ} (hn : 0 < n) :
    ell (BlockData.scale n (singleC 1 1)) = n ∧
    cd (BlockData.scale n (singleC 1 1)) = (n : ZMod 8) ∧
    eps (1 : ℤ) (BlockData.scale n (singleC 1 1)) = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ell_scale n hn (singleC 1 1), ell_singleC, Nat.mul_one]
  · rw [cd_scale, cd_singleC_one, mul_one]
  · exact eps_C1_pow (s := 1) (Or.inl rfl) (t := (1 : ℤ))
      (by norm_num) (n := n) hn

#print axioms PaperA.eps_scale
#print axioms PaperA.eps_one_scale
#print axioms PaperA.eps_neg_one_scale
#print axioms PaperA.eps_singleC
#print axioms PaperA.eps_singleE
#print axioms PaperA.eps_singleF
#print axioms PaperA.eps_singleO
#print axioms PaperA.eps_C1_pow
#print axioms PaperA.eps_C1_pow_eight
#print axioms PaperA.eps_C1_pow_sixteen
#print axioms PaperA.eps_Cr5_pow
#print axioms PaperA.eps_Cr1_pow
#print axioms PaperA.eps_Cr7_pow
#print axioms PaperA.eps_O_pow
#print axioms PaperA.eps_F_pow
#print axioms PaperA.eps_E_pow
#print axioms PaperA.cd_scale
#print axioms PaperA.C1_pow_data

end PaperA
