import Glue

open Classical
open Filter Real
namespace FibreGlue
open Fibre GoldenStep5 GoldenAmplitude

/-! ## 1. Elementary square criteria -/

theorem isSquare_iff_factorization_even (n : ℕ) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, hr⟩ p
    subst hr
    rw [← pow_two, Nat.factorization_pow]
    refine ⟨r.factorization p, ?_⟩
    simp [two_mul]
  · intro h
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, by simp⟩
    · let r : ℕ := n.factorization.prod (fun p e => p ^ (e / 2))
      have hsq : r * r = n := by
        have h1 : r * r = n.factorization.prod
            (fun p e => p ^ (e / 2) * p ^ (e / 2)) := by
          rw [Finsupp.prod_mul]
        calc r * r = n.factorization.prod
              (fun p e => p ^ (e / 2) * p ^ (e / 2)) := h1
          _ = n.factorization.prod (fun p e => p ^ e) := by
              apply Finsupp.prod_congr
              intro p hp
              rw [← pow_add]
              congr 1
              rcases h p with ⟨k, hk⟩
              omega
          _ = n := Nat.prod_factorization_pow_eq_self hn
      exact ⟨r, hsq.symm⟩

theorem isSquare_mul_iff_of_coprime {x y : ℕ} (h : x.Coprime y) :
    IsSquare (x * y) ↔ IsSquare x ∧ IsSquare y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 1 := (Nat.coprime_zero_left y).mp h
    subst hy
    simp
  by_cases hy : y = 0
  · subst hy
    have hx1 : x = 1 := (Nat.coprime_zero_right x).mp h
    subst hx1
    simp
  rw [isSquare_iff_factorization_even, isSquare_iff_factorization_even,
    isSquare_iff_factorization_even]
  constructor
  · intro hxy
    constructor
    · intro p
      have hp := hxy p
      rw [Nat.factorization_mul hx hy, Finsupp.add_apply] at hp
      by_cases hpp : p.Prime
      · by_cases hpx : p ∣ x
        · have hpy : ¬ p ∣ y := by
            intro hd
            have hg : x.gcd y = 1 := h.gcd_eq_one
            have hdvd : p ∣ x.gcd y := Nat.dvd_gcd hpx hd
            rw [hg] at hdvd
            exact hpp.not_dvd_one hdvd
          have h0 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpy
          simpa [h0] using hp
        · have h0 : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpx
          simpa [h0] using hp
      · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
    · intro p
      have hp := hxy p
      rw [Nat.factorization_mul hx hy, Finsupp.add_apply] at hp
      by_cases hpp : p.Prime
      · by_cases hpy : p ∣ y
        · have hpx : ¬ p ∣ x := by
            intro hd
            have hg : x.gcd y = 1 := h.gcd_eq_one
            have hdvd : p ∣ x.gcd y := Nat.dvd_gcd hd hpy
            rw [hg] at hdvd
            exact hpp.not_dvd_one hdvd
          have h0 : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpx
          simpa [h0] using hp
        · have h0 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpy
          simpa [h0, add_comm] using hp
      · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
  · rintro ⟨hx', hy'⟩ p
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
    exact (hx' p).add (hy' p)

theorem prime_pow_isSquare_iff {p : ℕ} (hp : p.Prime) (e : ℕ) :
    IsSquare (p ^ e) ↔ Even e := by
  rw [isSquare_iff_factorization_even]
  constructor
  · intro h
    have := h p
    rwa [hp.factorization_pow, Finsupp.single_eq_same] at this
  · intro he q
    by_cases hq : q = p
    · subst hq
      simp [hp.factorization_pow, he]
    · rw [hp.factorization_pow, Finsupp.single_eq_of_ne hq]
      exact ⟨0, by simp⟩

end FibreGlue

namespace FibreGlue
open Fibre GoldenStep5 GoldenAmplitude

/-! ## 2. Multiplicativity of the two functions -/

theorem squareDivSum_zero : Fibre.squareDivSum 0 = 0 := by
  simp [Fibre.squareDivSum]

theorem squareDivSum_one : Fibre.squareDivSum 1 = 1 := by
  simp [Fibre.squareDivSum, Fibre.rho_one]

theorem squareDivSum_mul_coprime {m n : ℕ} (h : m.Coprime n) :
    Fibre.squareDivSum (m * n)
      = Fibre.squareDivSum m * Fibre.squareDivSum n := by
  by_cases hm : m = 0
  · subst hm
    have hn : n = 1 := (Nat.coprime_zero_left n).mp h
    subst hn
    simp [Fibre.squareDivSum]
  by_cases hn : n = 0
  · subst hn
    have hm1 : m = 1 := (Nat.coprime_zero_right m).mp h
    subst hm1
    simp [Fibre.squareDivSum]
  unfold Fibre.squareDivSum
  rw [Nat.Coprime.divisors_mul h, Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
      (if IsSquare (m * n / (((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).1 *
         ((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).2)) then
        Fibre.rho (((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).1 *
         ((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).2) else 0)) = _
  rw [Finset.sum_attach (s := m.divisors ×ˢ n.divisors)
    (f := fun p : ℕ × ℕ => if IsSquare (m * n / (p.1 * p.2)) then Fibre.rho (p.1 * p.2) else 0)]
  rw [Finset.sum_product]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have ha' : a ∣ m := (Nat.mem_divisors.mp ha).1
  have hb' : b ∣ n := (Nat.mem_divisors.mp hb).1
  have hapos : 0 < a := Nat.pos_of_mem_divisors ha
  have hbpos : 0 < b := Nat.pos_of_mem_divisors hb
  have hdiv_eq : (m * n) / (a * b) = (m / a) * (n / b) := by
    have hEq : (a * b) * ((m / a) * (n / b)) = m * n := by
      calc (a * b) * ((m / a) * (n / b))
          = (a * (m / a)) * (b * (n / b)) := by ring
        _ = m * n := by rw [Nat.mul_div_cancel' ha', Nat.mul_div_cancel' hb']
    rw [← hEq, Nat.mul_div_cancel_left _ (Nat.mul_pos hapos hbpos)]
  have hcop_ab : a.Coprime b :=
    Nat.Coprime.of_dvd ha' hb' h
  have hcop_div : (m / a).Coprime (n / b) :=
    Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd ha') (Nat.div_dvd_of_dvd hb') h
  have hsq := isSquare_mul_iff_of_coprime hcop_div
  have hrho : Fibre.rho (a * b) = Fibre.rho a * Fibre.rho b :=
    Fibre.rho_mul (by omega) (by omega) hcop_ab
  rw [hdiv_eq]
  by_cases hsa : IsSquare (m / a) <;> by_cases hsb : IsSquare (n / b)
  · have hs : IsSquare ((m / a) * (n / b)) := hsq.mpr ⟨hsa, hsb⟩
    simp only [hs, hsa, hsb, if_true, hrho]
  · have hs : ¬ IsSquare ((m / a) * (n / b)) := fun hh => hsb (hsq.mp hh).2
    simp only [hs, hsa, hsb, if_true, if_false, hrho, mul_zero]
  · have hs : ¬ IsSquare ((m / a) * (n / b)) := fun hh => hsa (hsq.mp hh).1
    simp only [hs, hsa, hsb, if_true, if_false, hrho, zero_mul]
  · have hs : ¬ IsSquare ((m / a) * (n / b)) := fun hh => hsa (hsq.mp hh).1
    simp only [hs, hsa, hsb, if_true, if_false, hrho, mul_zero]

theorem fibreCount_mul_coprime {m n : ℕ} (h : m.Coprime n) :
    GoldenStep5.fibreCount (m * n)
      = GoldenStep5.fibreCount m * GoldenStep5.fibreCount n := by
  by_cases hm : m = 0
  · subst hm
    have hn : n = 1 := (Nat.coprime_zero_left n).mp h
    subst hn
    simp [GoldenStep5.fibreCount]
  by_cases hn : n = 0
  · subst hn
    have hm1 : m = 1 := (Nat.coprime_zero_right m).mp h
    subst hm1
    simp [GoldenStep5.fibreCount]
  unfold GoldenStep5.fibreCount
  rw [Nat.Coprime.divisors_mul h, Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
      GoldenStep5.chi5 (((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).1 *
         ((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).2)) = _
  rw [Finset.sum_attach (s := m.divisors ×ˢ n.divisors)
    (f := fun p : ℕ × ℕ => GoldenStep5.chi5 (p.1 * p.2))]
  rw [Finset.sum_product]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  exact GoldenStep5.chi5_mul a b

end FibreGlue
