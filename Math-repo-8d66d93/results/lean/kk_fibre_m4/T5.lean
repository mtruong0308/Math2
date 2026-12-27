import T4

open PhiOrbit

namespace FibreLocal

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

theorem rho_zero : Fibre.rho 0 = 0 := by
  rw [Fibre.rho, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨v, hv⟩ => ?_⟩
  have h : ((2 : ZMod 0) * v - 1) ^ 2 = 5 := by linear_combination 4 * hv
  have hφ := congr_arg (ZMod.castHom (dvd_refl 0) ℤ) h
  simp only [map_pow, map_sub, map_mul, map_one, map_ofNat] at hφ
  set w : ℤ := 2 * (ZMod.castHom (dvd_refl 0) ℤ v) - 1 with hw
  have hw2 : w ^ 2 = 5 := hφ
  have hle : w ≤ 2 := by nlinarith [sq_nonneg (w - 2)]
  have hge : -2 ≤ w := by nlinarith [sq_nonneg (w + 2)]
  interval_cases w <;> norm_num at hw2

lemma sq_of_even_fac {a : ℕ} (ha0 : a ≠ 0)
    (h : ∀ p, a.factorization p = 2 * (a.factorization p / 2)) : IsSquare a := by
  have hprod : ∏ p ∈ a.primeFactors, p ^ (a.factorization p) = a := by
    rw [← Nat.support_factorization a]
    simpa only [Finsupp.prod] using Nat.prod_factorization_pow_eq_self ha0
  have key : (∏ p ∈ a.primeFactors, p ^ (a.factorization p / 2)) ^ 2
      = ∏ p ∈ a.primeFactors, p ^ (a.factorization p) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_mul, mul_comm, ← h p]
  refine ⟨∏ p ∈ a.primeFactors, p ^ (a.factorization p / 2), ?_⟩
  rw [← sq, key, hprod]

lemma isSquare_mul_coprime_iff {m n : ℕ} (hcop : m.Coprime n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    by_cases hm0 : m = 0
    · subst hm0
      have hn : n = 1 := (Nat.coprime_zero_left n).mp hcop
      subst hn
      exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
    by_cases hn0 : n = 0
    · subst hn0
      have hm : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst hm
      exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    have hboth : ∀ p, m.factorization p = 2 * (m.factorization p / 2) ∧
        n.factorization p = 2 * (n.factorization p / 2) := by
      intro p
      have h1 : (m * n).factorization p = 2 * k.factorization p := by
        rw [hk, ← sq, Nat.factorization_pow]
        simp [Finsupp.smul_apply]
      have h2 : (m * n).factorization p = m.factorization p + n.factorization p :=
        Nat.factorization_mul_apply_of_coprime hcop
      rw [h2] at h1
      have h3 : m.factorization p = 0 ∨ n.factorization p = 0 := by
        by_contra hcon
        rw [not_or] at hcon
        obtain ⟨hp1, hp2⟩ := hcon
        have hpm : p ∣ m := Nat.dvd_of_factorization_pos hp1
        have hpn : p ∣ n := Nat.dvd_of_factorization_pos hp2
        have hg : p ∣ 1 := by
          rw [← hcop.gcd_eq_one]
          exact Nat.dvd_gcd hpm hpn
        have hprim : ¬ Nat.Prime p := by
          intro hp
          have h2 := hp.two_le
          have h3 := Nat.le_of_dvd (by norm_num) hg
          omega
        exact hp1 (Nat.factorization_eq_zero_of_not_prime m hprim)
      rcases h3 with h | h <;> constructor <;> omega
    exact ⟨sq_of_even_fac hm0 (fun p => (hboth p).1), sq_of_even_fac hn0 (fun p => (hboth p).2)⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a * b, by rw [ha, hb]; ring⟩

theorem rho_two : Fibre.rho 2 = 0 := by
  rw [Fibre.rho, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨v, hv⟩ => ?_⟩
  fin_cases v <;> revert hv <;> decide

theorem rho_two_pow : ∀ a : ℕ, 1 ≤ a → Fibre.rho (2 ^ a) = 0 := by
  intro a ha
  induction a with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simpa using rho_two
    · rw [rho_pow_succ 2 (by norm_num) k hk]
      exact ih (by omega)

lemma no_root_25 : ∀ x : ℤ, ¬ ((25 : ℤ) ∣ x ^ 2 - x - 1) := by
  intro x hx
  have h1 : (25 : ℤ) ∣ (2 * x - 1) ^ 2 - 5 := by
    have heq : (2 * x - 1) ^ 2 - 5 = 4 * (x ^ 2 - x - 1) := by ring
    rw [heq]
    exact dvd_mul_of_dvd_right hx 4
  have h2 : (5 : ℤ) ∣ (2 * x - 1) ^ 2 := by
    have h5 : (5 : ℤ) ∣ 25 := by norm_num
    have h3 : (5 : ℤ) ∣ (2 * x - 1) ^ 2 - 5 := dvd_trans h5 h1
    have h4 : (5 : ℤ) ∣ 5 := dvd_refl 5
    have := dvd_add h3 h4
    simpa using this
  have h3 : (5 : ℤ) ∣ (2 * x - 1) := by
    have hp : Prime (5 : ℤ) := by norm_num
    exact hp.dvd_of_dvd_pow h2
  have h4 : (25 : ℤ) ∣ (2 * x - 1) ^ 2 := by
    obtain ⟨m, hm⟩ := h3
    exact ⟨m ^ 2, by rw [hm]; ring⟩
  have h5 : (25 : ℤ) ∣ 5 := by
    have := dvd_sub h4 h1
    have heq : (2 * x - 1) ^ 2 - ((2 * x - 1) ^ 2 - 5) = 5 := by ring
    rwa [heq] at this
  omega

theorem rho_five : Fibre.rho 5 = 1 := by
  rw [Fibre.rho, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  refine ⟨⟨3, by decide⟩, ?_⟩
  rintro ⟨v, hv⟩
  apply Subtype.ext
  fin_cases v <;> revert hv <;> decide

theorem rho_five_pow : ∀ a : ℕ, 2 ≤ a → Fibre.rho (5 ^ a) = 0 := by
  intro a ha
  rw [Fibre.rho, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨v, hv⟩ => ?_⟩
  have h : (((v.val : ℕ) : ZMod (5 ^ a))) = v := ZMod.natCast_zmod_val v
  have hv' : ((v.val : ℕ) : ZMod (5 ^ a)) ^ 2 - ((v.val : ℕ) : ZMod (5 ^ a)) - 1 = 0 := by
    rw [h]; exact hv
  have hdvd : ((5 ^ a : ℕ) : ℤ) ∣ ((v.val : ℕ) : ℤ) ^ 2 - ((v.val : ℕ) : ℤ) - 1 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ a)).mp ?_
    push_cast
    exact hv'
  have h25 : (25 : ℤ) ∣ ((5 ^ a : ℕ) : ℤ) := by
    have hh : (5 ^ 2 : ℕ) ∣ 5 ^ a := Nat.pow_dvd_pow 5 ha
    have h' : ((5 ^ 2 : ℕ) : ℤ) ∣ ((5 ^ a : ℕ) : ℤ) := by exact_mod_cast hh
    simpa using h'
  exact no_root_25 _ (dvd_trans h25 hdvd)

end FibreLocal
