import T1

open PhiOrbit

namespace FibreLocal

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma legendreSym_five_two : legendreSym 5 2 = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

lemma legendreSym_five_three : legendreSym 5 3 = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

lemma legendreSym_five_four : legendreSym 5 4 = 1 := by
  have h : (4:ℤ) = 2 ^ 2 := by norm_num
  rw [h, legendreSym.sq_one' (p := 5) (a := 2) (by decide)]

/-- The character evaluation `(5/p) = chi5(p)` for odd primes `p ≠ 5`. -/
theorem legendreSym_five_eq_chi5 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    legendreSym p 5 = GoldenStep5.chi5 p := by
  have hrec0 := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  have hrec : legendreSym p (5:ℤ) = legendreSym 5 (p:ℤ) := by simpa using hrec0
  rw [hrec, legendreSym.mod (p := 5) (a := (p:ℤ)), GoldenStep5.chi5_eq_chi5_mod p]
  rw [show ((p:ℤ) % ((5:ℕ) : ℤ)) = ((p % 5 : ℕ) : ℤ) from (Int.natCast_mod p 5).symm]
  have hne : p % 5 ≠ 0 := by
    intro h
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    exact hp5 (((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left (by norm_num)).symm
  have hcases : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    have := Nat.mod_lt p (by norm_num : 0 < 5); omega
  rcases hcases with h | h | h | h
  · rw [h]; norm_num [GoldenStep5.chi5, legendreSym.at_one]
  · rw [h]; norm_num [GoldenStep5.chi5, legendreSym_five_two]
  · rw [h]; norm_num [GoldenStep5.chi5, legendreSym_five_three]
  · rw [h]; norm_num [GoldenStep5.chi5, legendreSym_five_four]

/-- `rho p = 1 + chi5 p` for primes `p ∉ {2, 5}`. -/
theorem rho_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Fibre.rho p = (1 + GoldenStep5.chi5 p).toNat := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  rw [rho_eq_card_sqrt5 hodd, card_sqrt5_eq p hp2, legendreSym_five_eq_chi5 p hp2 hp5, add_comm]

end FibreLocal
