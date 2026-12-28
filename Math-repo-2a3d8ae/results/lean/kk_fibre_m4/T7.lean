import T6

open PhiOrbit

namespace FibreLocal

lemma ind_two {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (hstep : ∀ i, P i → P (i+2)) : ∀ i, P i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | _ | i
    · exact h0
    · exact h1
    · exact hstep i (ih i (by omega))

lemma even_add_two (j : ℕ) : Even (j + 2) ↔ Even j := by
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩

theorem rho_pow_eq (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) (k : ℕ) :
    Fibre.rho (p^(k+1)) = Fibre.rho p := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have h := rho_pow_succ p hp5 (k+1) (by omega)
      rw [h, ih]

theorem rho_prime_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (k : ℕ) :
    Fibre.rho (p^(k+1)) = (1 + GoldenStep5.chi5 p).toNat := by
  rw [rho_pow_eq p hp5 k, rho_prime p hp2 hp5]

lemma sqDS_zero (p : ℕ) (hp : p.Prime) : Fibre.squareDivSum (p^0) = 1 := by
  rw [squareDivSum_prime_pow_formula p hp 0]
  simp [Fibre.rho_one]

lemma sqDS_one (p : ℕ) (hp : p.Prime) : Fibre.squareDivSum (p^1) = Fibre.rho p := by
  rw [squareDivSum_prime_pow_formula p hp 1, Finset.sum_range_succ, Finset.sum_range_succ]
  simp

lemma fc_zero (p : ℕ) (hp : p.Prime) : GoldenStep5.fibreCount (p^0) = 1 := by
  rw [fibreCount_prime_pow_formula p hp 0]
  simp

lemma fc_one (p : ℕ) (hp : p.Prime) :
    GoldenStep5.fibreCount (p^1) = 1 + GoldenStep5.chi5 p := by
  rw [fibreCount_prime_pow_formula p hp 1, Finset.sum_range_succ, Finset.sum_range_succ]
  simp [add_comm]

theorem local_two_sqDS : ∀ i : ℕ,
    (Fibre.squareDivSum (2 ^ i) : ℤ) = (if Even i then 1 else 0) := by
  have hp2 : Nat.Prime 2 := by norm_num
  apply ind_two
  · rw [sqDS_zero 2 hp2]; simp
  · rw [sqDS_one 2 hp2, rho_two]; norm_num
  · intro j hj
    rw [sqDS_step 2 hp2 j, rho_two_pow (j+2) (by omega)]
    simp only [even_add_two]
    push_cast at hj ⊢
    rw [hj]; ring

theorem local_two_fc : ∀ i : ℕ, GoldenStep5.fibreCount (2 ^ i) = (if Even i then 1 else 0) := by
  have hp2 : Nat.Prime 2 := by norm_num
  have hchi : GoldenStep5.chi5 2 = -1 := by norm_num [GoldenStep5.chi5]
  apply ind_two
  · rw [fc_zero 2 hp2]; simp
  · rw [fc_one 2 hp2, hchi]; norm_num
  · intro j hj
    rw [fibreCount_step 2 hp2 j, hchi]
    have h1 : (-1 : ℤ) ^ (j + 2) = -((-1) ^ (j + 1)) := by rw [pow_succ]; ring
    simp only [even_add_two]
    rw [hj, h1]; ring

theorem local_five_sqDS : ∀ i : ℕ, (Fibre.squareDivSum (5 ^ i) : ℤ) = 1 := by
  have hp5 : Nat.Prime 5 := by norm_num
  apply ind_two
  · rw [sqDS_zero 5 hp5]; norm_num
  · rw [sqDS_one 5 hp5, rho_five]; norm_num
  · intro j hj
    rw [sqDS_step 5 hp5 j, rho_five_pow (j+2) (by omega)]
    simpa using hj

theorem local_five_fc : ∀ i : ℕ, GoldenStep5.fibreCount (5 ^ i) = 1 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hchi : GoldenStep5.chi5 5 = 0 := GoldenStep5.chi5_five
  apply ind_two
  · rw [fc_zero 5 hp5]
  · rw [fc_one 5 hp5, hchi]; norm_num
  · intro j hj
    rw [fibreCount_step 5 hp5 j, hchi]
    simp [hj]

end FibreLocal
