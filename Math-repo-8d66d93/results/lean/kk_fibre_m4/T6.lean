import T5

open PhiOrbit

namespace FibreLocal

lemma isSquare_prime_pow_iff {p : ℕ} (hp : p.Prime) (m : ℕ) : IsSquare (p ^ m) ↔ Even m := by
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (p ^ m).factorization p = m := by
      rw [Nat.factorization_pow]
      simp [Finsupp.smul_apply, hp.factorization_self]
    rw [hk, ← sq, Nat.factorization_pow] at h1
    have h2 : ((2 : ℕ) • k.factorization) p = 2 * k.factorization p := by
      simp [Finsupp.smul_apply, nsmul_eq_mul]
    rw [h2] at h1
    exact ⟨k.factorization p, by omega⟩
  · rintro ⟨j, hj⟩
    exact ⟨p ^ j, by rw [hj, pow_add]⟩

lemma squareDivSum_prime_pow_formula (p : ℕ) (hp : p.Prime) (i : ℕ) :
    Fibre.squareDivSum (p ^ i)
      = ∑ k ∈ Finset.range (i + 1), if Even (i - k) then Fibre.rho (p ^ k) else 0 := by
  rw [Fibre.squareDivSum, Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hp2 : 2 ≤ p := hp.two_le
  have hdiv : p ^ i / p ^ k = p ^ (i - k) := Nat.pow_div (by omega) (by omega)
  rw [hdiv]
  by_cases h : Even (i - k)
  · rw [if_pos ((isSquare_prime_pow_iff hp _).mpr h), if_pos h]
  · rw [if_neg (by rwa [isSquare_prime_pow_iff hp]), if_neg h]

lemma sqDS_step (p : ℕ) (hp : p.Prime) (i : ℕ) :
    Fibre.squareDivSum (p ^ (i + 2)) = Fibre.squareDivSum (p ^ i) + Fibre.rho (p ^ (i + 2)) := by
  rw [squareDivSum_prime_pow_formula p hp (i+2), squareDivSum_prime_pow_formula p hp i]
  have h1 : i + 2 + 1 = (i + 1) + 1 + 1 := by omega
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
  have h2 : ∀ k ∈ Finset.range (i + 1),
      (if Even (i + 2 - k) then Fibre.rho (p ^ k) else 0)
        = (if Even (i - k) then Fibre.rho (p ^ k) else 0) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have heq : i + 2 - k = (i - k) + 2 := by omega
    rw [heq]
    have hk' : k ≤ i := by omega
    have : Even ((i - k) + 2) ↔ Even (i - k) := by
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j - 1, by omega⟩
      · rintro ⟨j, hj⟩
        exact ⟨j + 1, by omega⟩
    simp [this]
  rw [Finset.sum_congr rfl h2]
  have h3 : ¬ Even (i + 2 - (i + 1)) := by
    have : i + 2 - (i + 1) = 1 := by omega
    rw [this]; simp
  have h4 : Even (i + 2 - (i + 1 + 1)) := by
    have : i + 2 - (i + 1 + 1) = 0 := by omega
    rw [this]; exact ⟨0, rfl⟩
  rw [if_neg h3, if_pos h4]
  ring

lemma chi5_pow (p j : ℕ) : GoldenStep5.chi5 (p ^ j) = (GoldenStep5.chi5 p) ^ j := by
  induction j with
  | zero => simp [GoldenStep5.chi5_one]
  | succ j ih => rw [pow_succ, GoldenStep5.chi5_mul, ih, pow_succ]

lemma fibreCount_prime_pow_formula (p : ℕ) (hp : p.Prime) (i : ℕ) :
    GoldenStep5.fibreCount (p ^ i)
      = ∑ j ∈ Finset.range (i + 1), (GoldenStep5.chi5 p) ^ j := by
  rw [GoldenStep5.fibreCount, Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro j hj
  exact chi5_pow p j

lemma fibreCount_step (p : ℕ) (hp : p.Prime) (i : ℕ) :
    GoldenStep5.fibreCount (p ^ (i + 2))
      = GoldenStep5.fibreCount (p ^ i) + (GoldenStep5.chi5 p) ^ (i+1) + (GoldenStep5.chi5 p) ^ (i+2) := by
  rw [fibreCount_prime_pow_formula p hp (i+2), fibreCount_prime_pow_formula p hp i]
  have h1 : i + 2 + 1 = (i + 1) + 1 + 1 := by omega
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]

end FibreLocal
