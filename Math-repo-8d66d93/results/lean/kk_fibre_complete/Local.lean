import Compare

open Classical
open Filter Real
namespace FibreGlue
open Fibre GoldenStep5 GoldenAmplitude

/-! ## 3. Geometric / parity sums -/

theorem chi5_pow (n : ℕ) : ∀ j : ℕ,
    GoldenStep5.chi5 (n ^ j) = (GoldenStep5.chi5 n) ^ j
  | 0 => by simp [GoldenStep5.chi5_one]
  | j + 1 => by
      rw [pow_succ, GoldenStep5.chi5_mul, chi5_pow n j, pow_succ]

theorem sum_range_zero_pow (a : ℕ) :
    (∑ j ∈ Finset.range (a + 1), (0 : ℤ) ^ j) = 1 := by
  induction a with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp

theorem sum_range_one_pow (a : ℕ) :
    (∑ j ∈ Finset.range (a + 1), (1 : ℤ) ^ j) = (a : ℤ) + 1 := by
  simp

theorem sum_range_neg_one (a : ℕ) :
    (∑ j ∈ Finset.range (a + 1), (-1 : ℤ) ^ j) = if Even a then 1 else 0 := by
  induction a with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : Even n
      · have h1 : ¬ Even (n + 1) := by
          rcases h with ⟨k, hk⟩
          intro h2
          rcases h2 with ⟨m, hm⟩
          omega
        rw [if_pos h, if_neg h1]
        have hneg : (-1 : ℤ) ^ (n + 1) = -1 := by
          rw [pow_succ, h.neg_one_pow]
          ring
        rw [hneg]
        ring
      · have h1 : Even (n + 1) := by
          rw [Nat.even_iff] at h ⊢
          have hlt := Nat.mod_lt n (by norm_num : 0 < 2)
          omega
        rw [if_neg h, if_pos h1]
        have hneg : (-1 : ℤ) ^ (n + 1) = 1 := h1.neg_one_pow
        rw [hneg]
        ring

theorem sum_parity_weight (a : ℕ) :
    (∑ j ∈ Finset.range (a + 1),
      if Even (a - j) then (if j = 0 then (1 : ℤ) else 2) else 0) = (a : ℤ) + 1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 => simp
    | 1 => decide
    | k + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hcongr : (∑ j ∈ Finset.range (k + 1),
            (if Even (k + 2 - j) then (if j = 0 then (1 : ℤ) else 2) else 0))
          = (∑ j ∈ Finset.range (k + 1),
            (if Even (k - j) then (if j = 0 then (1 : ℤ) else 2) else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have he : Even (k + 2 - j) ↔ Even (k - j) := by
          have h2 : k + 2 - j = (k - j) + 2 := by omega
          rw [h2]
          constructor
          · rintro ⟨m, hm⟩
            exact ⟨m - 1, by omega⟩
          · rintro ⟨m, hm⟩
            exact ⟨m + 1, by omega⟩
        simp only [he]
      have h1 : (if Even (k + 2 - (k + 1)) then (if k + 1 = 0 then (1 : ℤ) else 2) else 0) = 0 := by
        have hk : k + 2 - (k + 1) = 1 := by omega
        simp [hk]
      have h2 : (if Even (k + 2 - (k + 2)) then (if k + 2 = 0 then (1 : ℤ) else 2) else 0) = 2 := by
        have hk : k + 2 - (k + 2) = 0 := by omega
        simp [hk]
      rw [h1, h2, hcongr, ih k (by omega)]
      push_cast
      ring

/-! ## 4. Prime-power evaluation of the two sums -/

theorem fibreCount_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    GoldenStep5.fibreCount (p ^ a)
      = ∑ j ∈ Finset.range (a + 1), (GoldenStep5.chi5 p) ^ j := by
  unfold GoldenStep5.fibreCount
  rw [Nat.sum_divisors_prime_pow (f := GoldenStep5.chi5) hp]
  apply Finset.sum_congr rfl
  intro j hj
  exact chi5_pow p j

theorem squareDivSum_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    Fibre.squareDivSum (p ^ a)
      = ∑ j ∈ Finset.range (a + 1),
          if Even (a - j) then Fibre.rho (p ^ j) else 0 := by
  unfold Fibre.squareDivSum
  rw [Nat.sum_divisors_prime_pow
    (f := fun u => if IsSquare (p ^ a / u) then Fibre.rho u else 0) hp]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.pow_div hjle hp.pos]
  have hiff := prime_pow_isSquare_iff hp (a - j)
  by_cases he : Even (a - j)
  · rw [if_pos (hiff.mpr he), if_pos he]
  · rw [if_neg (fun h => he (hiff.mp h)), if_neg he]

theorem squareDivSum_prime_pow_cast {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (Fibre.squareDivSum (p ^ a) : ℤ)
      = ∑ j ∈ Finset.range (a + 1),
          if Even (a - j) then (Fibre.rho (p ^ j) : ℤ) else 0 := by
  rw [squareDivSum_prime_pow hp a]
  push_cast
  rfl

/-- Local prime-power values of `ρ` sufficient to compare the two multiplicative
functions.  (These are the facts proved on the arithmetic side.) -/
def LocalValues : Prop :=
  (∀ a : ℕ, 1 ≤ a → Fibre.rho (2 ^ a) = 0) ∧
  Fibre.rho 5 = 1 ∧
  (∀ a : ℕ, 2 ≤ a → Fibre.rho (5 ^ a) = 0) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → GoldenStep5.chi5 p = 1 →
      ∀ a : ℕ, 1 ≤ a → Fibre.rho (p ^ a) = 2) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → GoldenStep5.chi5 p = -1 →
      ∀ a : ℕ, 1 ≤ a → Fibre.rho (p ^ a) = 0)

theorem local_two (h2 : ∀ a : ℕ, 1 ≤ a → Fibre.rho (2 ^ a) = 0) (a : ℕ) :
    (Fibre.squareDivSum (2 ^ a) : ℤ) = GoldenStep5.fibreCount (2 ^ a) := by
  rw [squareDivSum_prime_pow_cast Nat.prime_two a, fibreCount_prime_pow Nat.prime_two a]
  have hchi : GoldenStep5.chi5 2 = -1 := by norm_num [GoldenStep5.chi5]
  rw [hchi, sum_range_neg_one]
  have hL : (∑ j ∈ Finset.range (a + 1),
      if Even (a - j) then (Fibre.rho (2 ^ j) : ℤ) else 0) = if Even a then 1 else 0 := by
    rw [Finset.sum_eq_single 0]
    · by_cases h : Even (a - 0)
      · have h' : Even a := by simpa using h
        simp [h, h', Fibre.rho_one]
      · have h' : ¬ Even a := by simpa using h
        simp [h, h']
    · intro j hj hj0
      have hj1 : 1 ≤ j := by omega
      simp [h2 j hj1]
    · intro h0
      exact absurd (by simp) h0
  rw [hL]

theorem local_five (h5 : Fibre.rho 5 = 1)
    (h5a : ∀ a : ℕ, 2 ≤ a → Fibre.rho (5 ^ a) = 0) (a : ℕ) :
    (Fibre.squareDivSum (5 ^ a) : ℤ) = GoldenStep5.fibreCount (5 ^ a) := by
  have hp5 : Nat.Prime 5 := by norm_num
  rw [squareDivSum_prime_pow_cast hp5 a, fibreCount_prime_pow hp5 a]
  have hchi : GoldenStep5.chi5 5 = 0 := GoldenStep5.chi5_five
  rw [hchi, sum_range_zero_pow]
  by_cases ha : a = 0
  · subst ha
    simp [Fibre.rho_one]
  · have ha1 : 1 ≤ a := by omega
    have hsplit := Finset.sum_range_add
      (fun j : ℕ => if Even (a - j) then (Fibre.rho (5 ^ j) : ℤ) else 0) 2 (a - 1)
    rw [show 2 + (a - 1) = a + 1 by omega] at hsplit
    rw [hsplit]
    have htail : (∑ x ∈ Finset.range (a - 1),
        (if Even (a - (2 + x)) then (Fibre.rho (5 ^ (2 + x)) : ℤ) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have h2x : 2 ≤ 2 + x := by omega
      simp [h5a (2 + x) h2x]
    rw [htail, add_zero]
    have h0 : (if Even (a - 0) then (Fibre.rho (5 ^ 0) : ℤ) else 0)
        = if Even a then 1 else 0 := by
      by_cases h : Even a
      · simp [h, Fibre.rho_one]
      · simp [h]
    have h1 : (if Even (a - 1) then (Fibre.rho (5 ^ 1) : ℤ) else 0)
        = if Even (a - 1) then 1 else 0 := by
      by_cases h : Even (a - 1) <;> simp [h, h5]
    have h2sum : (∑ x ∈ Finset.range 2,
        (if Even (a - x) then (Fibre.rho (5 ^ x) : ℤ) else 0))
        = (if Even (a - 0) then (Fibre.rho (5 ^ 0) : ℤ) else 0)
          + (if Even (a - 1) then (Fibre.rho (5 ^ 1) : ℤ) else 0) := by
      simp [Finset.sum_range_succ]
    rw [h2sum, h0, h1]
    have hev : Even (a - 1) ↔ ¬ Even a := by
      rw [Nat.even_sub ha1]
      have h1 : ¬ Even 1 := by rintro ⟨k, hk⟩; omega
      simp [h1]
    by_cases h : Even a
    · have h' : ¬ Even (a - 1) := fun hh => (hev.mp hh) h
      simp [h, h']
    · have h' : Even (a - 1) := hev.mpr h
      simp [h, h']

theorem local_inert {p : ℕ} (hp : p.Prime) (hchi : GoldenStep5.chi5 p = -1)
    (hrho : ∀ a : ℕ, 1 ≤ a → Fibre.rho (p ^ a) = 0) (a : ℕ) :
    (Fibre.squareDivSum (p ^ a) : ℤ) = GoldenStep5.fibreCount (p ^ a) := by
  rw [squareDivSum_prime_pow_cast hp a, fibreCount_prime_pow hp a, hchi, sum_range_neg_one]
  have hL : (∑ j ∈ Finset.range (a + 1),
      if Even (a - j) then (Fibre.rho (p ^ j) : ℤ) else 0) = if Even a then 1 else 0 := by
    rw [Finset.sum_eq_single 0]
    · by_cases h : Even (a - 0)
      · have h' : Even a := by simpa using h
        simp [h, h', Fibre.rho_one]
      · have h' : ¬ Even a := by simpa using h
        simp [h, h']
    · intro j hj hj0
      have hj1 : 1 ≤ j := by omega
      simp [hrho j hj1]
    · intro h0
      exact absurd (by simp) h0
  rw [hL]

theorem local_split {p : ℕ} (hp : p.Prime) (hchi : GoldenStep5.chi5 p = 1)
    (hrho : ∀ a : ℕ, 1 ≤ a → Fibre.rho (p ^ a) = 2) (a : ℕ) :
    (Fibre.squareDivSum (p ^ a) : ℤ) = GoldenStep5.fibreCount (p ^ a) := by
  rw [squareDivSum_prime_pow_cast hp a, fibreCount_prime_pow hp a, hchi, sum_range_one_pow]
  have hL : (∑ j ∈ Finset.range (a + 1),
        if Even (a - j) then (Fibre.rho (p ^ j) : ℤ) else 0)
      = ∑ j ∈ Finset.range (a + 1),
        if Even (a - j) then (if j = 0 then (1 : ℤ) else 2) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : Even (a - j)
    · by_cases hj0 : j = 0
      · subst hj0
        simp [h, Fibre.rho_one]
      · have hj1 : 1 ≤ j := by omega
        simp [h, hj0, hrho j hj1]
    · simp [h]
  rw [hL, sum_parity_weight]

theorem local_eq (hv : LocalValues) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (Fibre.squareDivSum (p ^ a) : ℤ) = GoldenStep5.fibreCount (p ^ a) := by
  rcases hv with ⟨h2, h5, h5a, hsplit, hinert⟩
  by_cases hp2 : p = 2
  · subst hp2
    exact local_two h2 a
  by_cases hp5 : p = 5
  · subst hp5
    exact local_five h5 h5a a
  rcases GoldenStep5.chi5_eq_or p with h0 | h1 | hm1
  · exfalso
    have hdvd : 5 ∣ p := (GoldenStep5.chi5_eq_zero_iff p).mp h0
    have := (Nat.dvd_prime hp).mp hdvd
    rcases this with h | h
    · norm_num at h
    · exact hp5 h.symm
  · exact local_split hp h1 (hsplit p hp hp2 hp5 h1) a
  · exact local_inert hp hm1 (hinert p hp hp2 hp5 hm1) a

end FibreGlue
