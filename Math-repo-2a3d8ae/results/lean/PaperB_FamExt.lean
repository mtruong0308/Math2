import Mathlib

/-!
  Paper B, Appendix A.4, family 4: `R_n = A_1^2 ⊕ E_7 ⊕ D_n`,
  `h = (1/2, 0, 0, sp_n)`, for `n ≡ 6 (mod 8)`.

  This file formalises the self-contained lattice slice of the family:

  * `E_7` is realised through its simple roots in `ℚ^8` (the standard
    embedding into `E_8`), so its quadratic form is positive semidefinite by
    construction;
  * `R_n = ℤ^2 × ℤ^7 × D_n` with `D_n = {v ∈ ℤ^n : ∑ v_i` even}`;
  * `hvec n = (1/2, 0, 0, (1/2,...,1/2))` is in the dual lattice of `R_n`
    (its pairings with `R_n` are integers), has order `2` modulo `R_n`
    (`2 • h ∈ R_n`, `h ∉ R_n`), and `Q (h) = (n+2)/4`, so
    `q(h) = Q(h)/2 = (n+2)/8 mod 1` vanishes when `n ≡ 6 (mod 8)`;
  * the glue coset `h + R_n` has minimum `(n+2)/4`: for `n ≥ 14` it is
    `≥ 4`, so it contains no roots (norm squared `2`), while for `n = 6`
    the vector `h` itself has norm squared `2` and is a root in the glue
    coset.

  Not formalised here: the root count formula for `R_n`, the triviality of
  `Stab_{Out(R_n)}(H)`, the triviality of `π(O(L))`, and the identification
  of the discriminant form `A_L` with `Δ_3^2`.
-/

namespace PaperB.FamExt

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The `8 × 7` matrix whose columns are the simple roots of `E_7` inside
`ℚ^8` (the first seven simple roots of `E_8` in Bourbaki numbering). -/
def E7Emb : Matrix (Fin 8) (Fin 7) ℚ :=
  !![ (1/2 : ℚ), 1, -1, 0, 0, 0, 0;
     (-1/2 : ℚ), 1, 1, -1, 0, 0, 0;
     (-1/2 : ℚ), 0, 0, 1, -1, 0, 0;
     (-1/2 : ℚ), 0, 0, 0, 1, -1, 0;
     (-1/2 : ℚ), 0, 0, 0, 0, 1, -1;
     (-1/2 : ℚ), 0, 0, 0, 0, 0, 1;
     (-1/2 : ℚ), 0, 0, 0, 0, 0, 0;
     (1/2 : ℚ), 0, 0, 0, 0, 0, 0]

/-- The Gram matrix of the `E_7` simple roots. -/
def E7Gram : Matrix (Fin 7) (Fin 7) ℚ := E7Embᵀ * E7Emb

/-- The `E_7` quadratic form in the simple-root basis. -/
def e7q (b : Fin 7 → ℚ) : ℚ :=
  ∑ k : Fin 8, (∑ i : Fin 7, E7Emb k i * b i) ^ 2

lemma e7q_nonneg (b : Fin 7 → ℚ) : 0 ≤ e7q b :=
  Finset.sum_nonneg fun k _ => sq_nonneg _

/-- Ambient space `ℚ^2 × ℚ^7 × ℚ^n` for `A_1^2 × E_7 × D_n`. -/
abbrev Vec (n : ℕ) := (Fin 2 → ℚ) × (Fin 7 → ℚ) × (Fin n → ℚ)

/-- The quadratic form of `R_n = A_1^2 ⊕ E_7 ⊕ D_n`, where `D_n ⊂ ℚ^n`
carries the standard Euclidean form. -/
def Q (n : ℕ) (x : Vec n) : ℚ :=
  (∑ i : Fin 2, 2 * (x.1 i) ^ 2) + e7q x.2.1 + (∑ i : Fin n, (x.2.2 i) ^ 2)

/-- The polar bilinear form of `Q`. -/
def B (n : ℕ) (x y : Vec n) : ℚ :=
  (∑ i : Fin 2, 2 * x.1 i * y.1 i)
    + (∑ k : Fin 8, (∑ i : Fin 7, E7Emb k i * x.2.1 i) *
        (∑ i : Fin 7, E7Emb k i * y.2.1 i))
    + (∑ i : Fin n, x.2.2 i * y.2.2 i)

lemma Q_eq_B (n : ℕ) (x : Vec n) : Q n x = B n x x := by
  simp only [Q, B, e7q, sq, mul_assoc]

/-- The lattice `R_n = A_1^2 ⊕ E_7 ⊕ D_n` inside `Vec n`; the `D_n` component
is the even-sum sublattice of `ℤ^n`. -/
def lat (n : ℕ) : Set (Vec n) :=
  {x | ∃ (a : Fin 2 → ℤ) (b : Fin 7 → ℤ) (c : Fin n → ℤ),
        (∃ m : ℤ, (∑ i, c i) = 2 * m) ∧
        x = (fun i => (a i : ℚ), fun i => (b i : ℚ), fun i => (c i : ℚ))}

/-- The glue vector `h = (1/2, 0, 0, sp_n)` of Appendix A.4, family 4. -/
def hvec (n : ℕ) : Vec n :=
  (fun i : Fin 2 => if i = 0 then (1/2 : ℚ) else 0,
   fun _ => 0,
   fun _ : Fin n => (1/2 : ℚ))

/-! ## Elementary inequality for half-integers -/

lemma one_le_sq_two_mul_add_one (z : ℤ) : (1 : ℤ) ≤ (2 * z + 1) ^ 2 := by
  by_cases hz : (0 : ℤ) ≤ z
  · have h1 : (1 : ℤ) ≤ 2 * z + 1 := by omega
    nlinarith
  · have h1 : 2 * z + 1 ≤ -1 := by omega
    nlinarith

lemma sq_add_half_ge (z : ℤ) : (1 / 4 : ℚ) ≤ ((z : ℚ) + 1 / 2) ^ 2 := by
  have h := one_le_sq_two_mul_add_one z
  have h' : (1 : ℚ) ≤ ((2 * z + 1 : ℤ) : ℚ) ^ 2 := by exact_mod_cast h
  have h2 : ((z : ℚ) + 1 / 2) ^ 2 = (((2 * z + 1 : ℤ) : ℚ) ^ 2) / 4 := by
    push_cast
    ring
  rw [h2]
  linarith

/-! ## The glue vector `hvec n` -/

/-- `h ∈ R_n^∨`: all its pairings with `R_n` are integers. -/
theorem hvec_mem_dual (n : ℕ) :
    ∀ r ∈ lat n, ∃ z : ℤ, B n (hvec n) r = z := by
  rintro r ⟨a, b, c, ⟨m, hm⟩, rfl⟩
  refine ⟨a 0 + m, ?_⟩
  have hA : (∑ i : Fin 2, 2 * (hvec n).1 i * (a i : ℚ)) = (a 0 : ℚ) := by
    simp [Fin.sum_univ_two, hvec]
  have hE : (∑ k : Fin 8, (∑ i : Fin 7, E7Emb k i * (hvec n).2.1 i) *
      (∑ i : Fin 7, E7Emb k i * (b i : ℚ))) = 0 := by
    simp [hvec]
  have hD : (∑ i : Fin n, (hvec n).2.2 i * (c i : ℚ)) = (m : ℚ) := by
    have hsum : (∑ i : Fin n, (hvec n).2.2 i * (c i : ℚ))
        = (1 / 2 : ℚ) * (∑ i : Fin n, (c i : ℚ)) := by
      simp only [hvec]
      rw [Finset.mul_sum]
    have hcast : (∑ i : Fin n, (c i : ℚ)) = ((∑ i : Fin n, c i : ℤ) : ℚ) := by
      push_cast
      rfl
    rw [hsum, hcast, hm]
    push_cast
    ring
  simp only [B]
  rw [hA, hE, hD]
  push_cast
  ring

/-- The class of `h` in `R_n^∨ / R_n` has order `2`: `2 h ∈ R_n`. -/
theorem two_hvec_mem_lat (n : ℕ) (hn : Even n) :
    (2 : ℚ) • hvec n ∈ lat n := by
  obtain ⟨k, hk⟩ := hn
  refine ⟨fun i : Fin 2 => if i = 0 then 1 else 0, fun _ => 0, fun _ : Fin n => 1,
    ⟨(k : ℤ), ?_⟩, ?_⟩
  · have hnk : (n : ℤ) = 2 * (k : ℤ) := by omega
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hnk
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvec]
      fin_cases i <;> norm_num
    · funext i
      simp [hvec]
    · funext i
      simp [hvec]

/-- `h ∉ R_n`. -/
theorem hvec_not_mem_lat (n : ℕ) : hvec n ∉ lat n := by
  rintro ⟨a, b, c, _, hx⟩
  have h0 : (1 / 2 : ℚ) = (a 0 : ℚ) := by
    have h := congrFun (congrArg Prod.fst hx) 0
    simpa [hvec] using h
  have h' : ((1 : ℤ) : ℚ) = ((2 * a 0 : ℤ) : ℚ) := by
    push_cast
    linarith
  have h2 : (1 : ℤ) = 2 * a 0 := by exact_mod_cast h'
  omega

/-- The norm squared of `h`: `Q(h) = (n+2)/4`. -/
theorem Q_hvec (n : ℕ) : Q n (hvec n) = ((n : ℚ) + 2) / 4 := by
  simp only [Q, hvec]
  have h1 : (∑ i : Fin 2, 2 * (if i = 0 then (1 / 2 : ℚ) else 0) ^ 2) = 1 / 2 := by
    simp [Fin.sum_univ_two]
    norm_num
  have h2 : e7q (fun _ : Fin 7 => (0 : ℚ)) = 0 := by
    simp [e7q]
  have h3 : (∑ i : Fin n, ((1 / 2 : ℚ)) ^ 2) = (n : ℚ) / 4 := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h1, h2, h3]
  ring

/-- `q(h) = Q(h)/2 = (n+2)/8`. -/
theorem Q_hvec_div_two (n : ℕ) : Q n (hvec n) / 2 = ((n : ℚ) + 2) / 8 := by
  rw [Q_hvec]
  ring

/-- For `n = 8k+6`, `q(h) = k+1` is an integer, so `q(h) = 0` in `ℚ/ℤ`. -/
theorem Q_hvec_div_two_int (k : ℕ) :
    Q (8 * k + 6) (hvec (8 * k + 6)) / 2 = ((k : ℚ) + 1) := by
  rw [Q_hvec_div_two]
  push_cast
  ring

/-! ## The glue-coset minimum -/

lemma coset_D_sum_ge (n : ℕ) (c : Fin n → ℤ) :
    (n : ℚ) / 4 ≤ ∑ i : Fin n, ((c i : ℚ) + 1 / 2) ^ 2 := by
  calc (n : ℚ) / 4 = ∑ i : Fin n, (1 / 4 : ℚ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ i : Fin n, ((c i : ℚ) + 1 / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ => sq_add_half_ge (c i)

/-- Every vector of the glue coset `h + R_n` has norm squared at least
`(n+2)/4`. -/
theorem coset_lower_bound (n : ℕ) (hn : Even n) :
    ∀ r ∈ lat n, ((n : ℚ) + 2) / 4 ≤ Q n (hvec n + r) := by
  rintro r ⟨a, b, c, ⟨m, hm⟩, rfl⟩
  have hA : (∑ i : Fin 2, 2 * ((hvec n).1 i + (a i : ℚ)) ^ 2)
      = 2 * ((1 / 2 : ℚ) + (a 0 : ℚ)) ^ 2 + 2 * (a 1 : ℚ) ^ 2 := by
    simp [Fin.sum_univ_two, hvec]
  have hA_ge : (1 / 2 : ℚ) ≤
      ∑ i : Fin 2, 2 * ((hvec n).1 i + (a i : ℚ)) ^ 2 := by
    rw [hA]
    have h0 : (1 / 4 : ℚ) ≤ ((a 0 : ℚ) + 1 / 2) ^ 2 := sq_add_half_ge (a 0)
    have h0' : ((1 / 2 : ℚ) + (a 0 : ℚ)) ^ 2 = ((a 0 : ℚ) + 1 / 2) ^ 2 := by ring
    have h1 : (0 : ℚ) ≤ (a 1 : ℚ) ^ 2 := sq_nonneg _
    nlinarith
  have hE : (0 : ℚ) ≤ e7q (fun i : Fin 7 => (b i : ℚ)) := e7q_nonneg _
  have hD : (n : ℚ) / 4 ≤
      ∑ i : Fin n, ((hvec n).2.2 i + (c i : ℚ)) ^ 2 := by
    have hc : (∑ i : Fin n, ((hvec n).2.2 i + (c i : ℚ)) ^ 2)
        = ∑ i : Fin n, ((c i : ℚ) + 1 / 2) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hvec]
      ring
    rw [hc]
    exact coset_D_sum_ge n c
  have hQ : Q n (hvec n + (fun i => (a i : ℚ), fun i => (b i : ℚ), fun i => (c i : ℚ)))
      = (∑ i : Fin 2, 2 * ((hvec n).1 i + (a i : ℚ)) ^ 2)
        + e7q (fun i : Fin 7 => (b i : ℚ))
        + ∑ i : Fin n, ((hvec n).2.2 i + (c i : ℚ)) ^ 2 := by
    have hzero : ((fun _ : Fin 7 => (0 : ℚ)) + (fun i : Fin 7 => (b i : ℚ)))
        = (fun i : Fin 7 => (b i : ℚ)) := by
      funext i; simp
    simp only [Q, hvec, Prod.fst_add, Prod.snd_add, Pi.add_apply, hzero, zero_add]
  rw [hQ]
  linarith

/-- For `n ≥ 14`, the glue coset `h + R_n` has minimum at least `4`. -/
theorem coset_ge_four (n : ℕ) (hn : Even n) (hn14 : 14 ≤ n) :
    ∀ r ∈ lat n, (4 : ℚ) ≤ Q n (hvec n + r) := by
  intro r hr
  have h := coset_lower_bound n hn r hr
  have hn14' : (14 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn14
  linarith

/-- For `n ≥ 14` the glue coset contains no roots (vectors of norm squared `2`). -/
theorem no_roots_in_glue_coset (n : ℕ) (hn : Even n) (hn14 : 14 ≤ n) :
    ∀ r ∈ lat n, Q n (hvec n + r) ≠ 2 := by
  intro r hr h
  have h4 := coset_ge_four n hn hn14 r hr
  linarith

/-- At `n = 6`, `h` itself has norm squared `2`, so the glue coset contains
a root (and `R_6 + ℤ h` has strictly more roots than `R_6`). -/
theorem hvec_six_norm_sq : Q 6 (hvec 6) = 2 := by
  rw [Q_hvec]
  norm_num

/-- Bundled statement of the slice for family 4. -/
theorem family4_glue (n : ℕ) (hn : Even n) :
    (∀ r ∈ lat n, ∃ z : ℤ, B n (hvec n) r = z) ∧
    (2 : ℚ) • hvec n ∈ lat n ∧ hvec n ∉ lat n ∧
    Q n (hvec n) = ((n : ℚ) + 2) / 4 ∧
    (∀ r ∈ lat n, ((n : ℚ) + 2) / 4 ≤ Q n (hvec n + r)) := by
  refine ⟨hvec_mem_dual n, two_hvec_mem_lat n hn, hvec_not_mem_lat n,
    Q_hvec n, coset_lower_bound n hn⟩

/-- For `n = 8k+6`, `q(h) = k+1` is an integer, so `q(h) = 0` in `ℚ/ℤ`. -/
theorem Q_hvec_div_two_mem_int (k : ℕ) :
    ∃ m : ℤ, Q (8 * k + 6) (hvec (8 * k + 6)) / 2 = (m : ℚ) :=
  ⟨(k : ℤ) + 1, by
    rw [Q_hvec_div_two_int]
    push_cast
    ring⟩

/-- In the two certified ranks of Appendix A.4 family 4 the glue vector norms
are `Q(h) = 4` (rank `23`, `n = 14`) and `Q(h) = 6` (rank `31`, `n = 22`). -/
theorem Q_hvec_14 : Q 14 (hvec 14) = 4 := by
  rw [Q_hvec]; norm_num

theorem Q_hvec_22 : Q 22 (hvec 22) = 6 := by
  rw [Q_hvec]; norm_num

/-- For `n ≥ 14`, the root set of the overlattice `L = R_n + ℤ h` agrees with
that of `R_n`: a norm-`2` vector of `L` lies in `R_n` (the nontrivial coset
`h + R_n` has norm at least `4`). -/
theorem root_set_overlattice (n : ℕ) (hn : Even n) (hn14 : 14 ≤ n) :
    ∀ x : Vec n, Q n x = 2 →
      (x ∈ lat n ∨ ∃ r ∈ lat n, x = hvec n + r) → x ∈ lat n := by
  intro x hx hmem
  rcases hmem with hxR | ⟨r, hr, rfl⟩
  · exact hxR
  · have h4 := coset_ge_four n hn hn14 r hr
    linarith

/-- At `n = 6` the glue vector lies in `R_6^∨`, has order `2` modulo `R_6`
and norm squared `2`; hence the glue coset `h + R_6` contains a root, i.e.
`R_6 + ℤ h` has strictly more roots than `R_6`. -/
theorem n6_glue_coset_contains_root :
    Q 6 (hvec 6) = 2 ∧ hvec 6 ∉ lat 6 ∧ (2 : ℚ) • hvec 6 ∈ lat 6 ∧
      (∀ r ∈ lat 6, ∃ z : ℤ, B 6 (hvec 6) r = z) :=
  ⟨hvec_six_norm_sq, hvec_not_mem_lat 6, two_hvec_mem_lat 6 ⟨3, by ring⟩, hvec_mem_dual 6⟩

/-- The family `n = 14 + 8j` (`j ≥ 0`): the glue coset minimum is at least `4`. -/
theorem family4_param (j : ℕ) :
    Even (14 + 8 * j) ∧
    (∀ r ∈ lat (14 + 8 * j), ∃ z : ℤ, B (14 + 8 * j) (hvec (14 + 8 * j)) r = z) ∧
    (2 : ℚ) • hvec (14 + 8 * j) ∈ lat (14 + 8 * j) ∧
    hvec (14 + 8 * j) ∉ lat (14 + 8 * j) ∧
    Q (14 + 8 * j) (hvec (14 + 8 * j)) = ((14 + 8 * j : ℚ) + 2) / 4 ∧
    (∀ r ∈ lat (14 + 8 * j), (4 : ℚ) ≤ Q (14 + 8 * j) (hvec (14 + 8 * j) + r)) := by
  have hev : Even (14 + 8 * j) := ⟨7 + 4 * j, by ring⟩
  refine ⟨hev, hvec_mem_dual _, two_hvec_mem_lat _ hev, hvec_not_mem_lat _, ?_, ?_⟩
  · rw [Q_hvec]
    push_cast
    ring
  · exact coset_ge_four _ hev (by omega)

#print axioms family4_glue
#print axioms hvec_mem_dual
#print axioms two_hvec_mem_lat
#print axioms hvec_not_mem_lat
#print axioms Q_hvec
#print axioms Q_hvec_div_two
#print axioms Q_hvec_div_two_int
#print axioms Q_hvec_div_two_mem_int
#print axioms coset_lower_bound
#print axioms coset_ge_four
#print axioms no_roots_in_glue_coset
#print axioms hvec_six_norm_sq
#print axioms n6_glue_coset_contains_root
#print axioms root_set_overlattice
#print axioms family4_param

end

end PaperB.FamExt
