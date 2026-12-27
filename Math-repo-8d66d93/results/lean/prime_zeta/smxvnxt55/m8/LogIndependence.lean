import Mathlib

/-!
# Rational linear independence of `{log p : p prime}`

We prove that the logarithms of the primes are `ℚ`-linearly independent, using unique
factorisation.  The proof clears denominators, exponentiates an integer relation into an
equality of products of powers of primes, and compares prime divisors.
-/

open Classical

namespace KKPrimeZeta

/-- An integer linear relation between the logarithms of primes is trivial. -/
theorem log_primes_int_relation_zero (S : Finset Nat.Primes) (c : Nat.Primes → ℤ)
    (h : ∑ p ∈ S, (c p : ℝ) * Real.log (p : ℝ) = 0) :
    ∀ p ∈ S, c p = 0 := by
  classical
  let P : Finset Nat.Primes := S.filter (fun p => 0 < c p)
  let N : Finset Nat.Primes := S.filter (fun p => c p < 0)
  have hPsub : P ⊆ S := Finset.filter_subset _ _
  have hNsub : N ⊆ S := Finset.filter_subset _ _
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_filter]
    intro x _ hpx hnx
    omega
  have hsplit : (∑ p ∈ S, (c p : ℝ) * Real.log (p : ℝ))
      = (∑ p ∈ P, (c p : ℝ) * Real.log (p : ℝ))
        + ∑ p ∈ N, (c p : ℝ) * Real.log (p : ℝ) := by
    symm
    have hzero : ∀ x ∈ S, x ∉ P ∪ N → (c x : ℝ) * Real.log (x : ℝ) = 0 := by
      intro x hx hxnot
      have hxP : ¬ 0 < c x := by
        intro hpos
        exact hxnot (Finset.mem_union_left N (by simp [P, hx, hpos]))
      have hxN : ¬ c x < 0 := by
        intro hneg
        exact hxnot (Finset.mem_union_right P (by simp [N, hx, hneg]))
      have hc0 : c x = 0 := by omega
      simp [hc0]
    have hsub := Finset.sum_subset (s₁ := P ∪ N) (s₂ := S)
      (f := fun p : Nat.Primes => (c p : ℝ) * Real.log (p : ℝ))
      (Finset.union_subset hPsub hNsub) hzero
    rw [← hsub, Finset.sum_union hdisj]
  rw [hsplit] at h
  have hP_eq : (∑ p ∈ P, (c p : ℝ) * Real.log (p : ℝ))
      = ∑ p ∈ N, ((-(c p) : ℤ) : ℝ) * Real.log (p : ℝ) := by
    have hneg : (∑ p ∈ N, ((-(c p) : ℤ) : ℝ) * Real.log (p : ℝ))
        = -∑ p ∈ N, (c p : ℝ) * Real.log (p : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      push_cast
      ring
    rw [hneg]
    linarith
  have hprod : ∀ (T : Finset Nat.Primes), T ⊆ S → ∀ (d : Nat.Primes → ℤ),
      Real.exp (∑ p ∈ T, (d p : ℝ) * Real.log (p : ℝ))
        = ∏ p ∈ T, ((p : ℝ) ^ (d p)) := by
    intro T _ d
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpos : 0 < (p : ℝ) := by exact_mod_cast p.2.pos
    rw [mul_comm, Real.exp_mul, Real.exp_log hpos, Real.rpow_intCast]
  have hexp := congrArg Real.exp hP_eq
  rw [hprod P hPsub c, hprod N hNsub (fun p => -(c p))] at hexp
  let A : ℕ := ∏ p ∈ P, (p : ℕ) ^ (c p).toNat
  let B : ℕ := ∏ p ∈ N, (p : ℕ) ^ (-(c p)).toNat
  have hcastA : (A : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ (c p)) := by
    simp only [A, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_pow]
    have hnon : 0 ≤ c p := le_of_lt (Finset.mem_filter.mp hp).2
    rw [← zpow_natCast, Int.toNat_of_nonneg hnon]
  have hcastB : (B : ℝ) = ∏ p ∈ N, ((p : ℝ) ^ (-(c p))) := by
    simp only [B, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_pow]
    have hneg : c p < 0 := (Finset.mem_filter.mp hp).2
    have hnon : 0 ≤ -(c p) := by omega
    rw [← zpow_natCast, Int.toNat_of_nonneg hnon]
  have hABreal : (A : ℝ) = (B : ℝ) := by
    rw [hcastA, hcastB]
    exact hexp
  have hAB : A = B := Nat.cast_injective hABreal
  have hPempty : P = ∅ := by
    by_contra hne
    obtain ⟨q, hqP⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hqpos : 0 < c q := (Finset.mem_filter.mp hqP).2
    have hnq : (c q).toNat ≠ 0 := by
      intro hzero
      have hle : c q ≤ 0 := Int.toNat_eq_zero.mp hzero
      omega
    have hqA : (q : ℕ) ∣ A := by
      simp only [A]
      refine dvd_trans (dvd_pow_self (q : ℕ) hnq) ?_
      exact Finset.dvd_prod_of_mem (fun p : Nat.Primes => (p : ℕ) ^ (c p).toNat) hqP
    have hqB : (q : ℕ) ∣ B := by
      rw [← hAB]
      exact hqA
    simp only [B] at hqB
    rw [Prime.dvd_finsetProd_iff q.2.prime] at hqB
    obtain ⟨p, hpN, hqp⟩ := hqB
    have hqp' : (q : ℕ) ∣ (p : ℕ) := q.2.dvd_of_dvd_pow hqp
    have heq : (q : ℕ) = (p : ℕ) := (Nat.prime_dvd_prime_iff_eq q.2 p.2).mp hqp'
    have hqpSub : q = p := Subtype.ext heq
    have hpneg : c p < 0 := (Finset.mem_filter.mp hpN).2
    rw [← hqpSub] at hpneg
    omega
  have hB_one : B = 1 := by
    rw [← hAB]
    simp [A, hPempty]
  have hNempty : N = ∅ := by
    by_contra hne
    obtain ⟨q, hqN⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hqneg : c q < 0 := (Finset.mem_filter.mp hqN).2
    have hqone : 1 < (q : ℕ) ^ (-(c q)).toNat := by
      have hn : (-(c q)).toNat ≠ 0 := by
        intro hzero
        have hle : -(c q) ≤ 0 := Int.toNat_eq_zero.mp hzero
        omega
      exact Nat.one_lt_pow hn q.2.one_lt
    have hfac : (q : ℕ) ^ (-(c q)).toNat = 1 := by
      have hB := hB_one
      simp only [B] at hB
      exact (Finset.prod_eq_one_iff.mp hB) q hqN
    omega
  intro p hp
  by_contra hc
  have hcases : c p < 0 ∨ 0 < c p := by omega
  rcases hcases with hneg | hpos
  · have hmem : p ∈ N := by simp [N, hp, hneg]
    rw [hNempty] at hmem
    simp at hmem
  · have hmem : p ∈ P := by simp [P, hp, hpos]
    rw [hPempty] at hmem
    simp at hmem

/-- A rational linear relation between the logarithms of primes is trivial. -/
theorem log_primes_rat_relation_zero (S : Finset Nat.Primes) (q : Nat.Primes → ℚ)
    (h : ∑ p ∈ S, (q p : ℝ) * Real.log (p : ℝ) = 0) :
    ∀ p ∈ S, q p = 0 := by
  classical
  let D : ℕ := ∏ p ∈ S, (q p).den
  have hDpos : 0 < D := Finset.prod_pos (fun p _ => (q p).den_pos)
  let z : Nat.Primes → ℤ := fun p => (q p).num * ((D / (q p).den : ℕ) : ℤ)
  have hzq : ∀ p ∈ S, (z p : ℚ) = (q p) * (D : ℚ) := by
    intro p hp
    have hdvd : (q p).den ∣ D := Finset.dvd_prod_of_mem (fun p => (q p).den) hp
    have hD_eq : (D : ℚ) = ((q p).den : ℚ) * ((D / (q p).den : ℕ) : ℚ) := by
      have hnat : (q p).den * (D / (q p).den) = D := Nat.mul_div_cancel' hdvd
      have := congrArg (fun n : ℕ => (n : ℚ)) hnat
      simpa [Nat.cast_mul] using this.symm
    calc (z p : ℚ) = ((q p).num : ℚ) * ((D / (q p).den : ℕ) : ℚ) := by
          simp only [z, Int.cast_mul, Int.cast_natCast]
      _ = ((q p) * ((q p).den : ℚ)) * ((D / (q p).den : ℕ) : ℚ) := by
          rw [Rat.mul_den_eq_num (q p)]
      _ = (q p) * (((q p).den : ℚ) * ((D / (q p).den : ℕ) : ℚ)) := by ring
      _ = (q p) * (D : ℚ) := by rw [hD_eq]
  have hzreal : ∀ p ∈ S, (z p : ℝ) = (q p : ℝ) * (D : ℝ) := by
    intro p hp
    have hdvd : (q p).den ∣ D := Finset.dvd_prod_of_mem (fun p => (q p).den) hp
    have hD_eqR : (D : ℝ) = ((q p).den : ℝ) * ((D / (q p).den : ℕ) : ℝ) := by
      have hnat : (q p).den * (D / (q p).den) = D := Nat.mul_div_cancel' hdvd
      exact_mod_cast hnat.symm
    have hdenR : ((q p).den : ℝ) ≠ 0 := by exact_mod_cast (q p).den_nz
    have hqden : (q p : ℝ) * ((q p).den : ℝ) = ((q p).num : ℝ) := by
      rw [Rat.cast_def]
      exact div_mul_cancel₀ _ hdenR
    calc (z p : ℝ) = ((q p).num : ℝ) * ((D / (q p).den : ℕ) : ℝ) := by
          simp only [z, Int.cast_mul, Int.cast_natCast]
      _ = ((q p : ℝ) * ((q p).den : ℝ)) * ((D / (q p).den : ℕ) : ℝ) := by rw [hqden]
      _ = (q p : ℝ) * (((q p).den : ℝ) * ((D / (q p).den : ℕ) : ℝ)) := by ring
      _ = (q p : ℝ) * (D : ℝ) := by rw [hD_eqR]
  have hzsum : ∑ p ∈ S, (z p : ℝ) * Real.log (p : ℝ) = 0 := by
    calc ∑ p ∈ S, (z p : ℝ) * Real.log (p : ℝ)
        = ∑ p ∈ S, ((q p : ℝ) * (D : ℝ)) * Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl (fun p hp => by rw [hzreal p hp])
      _ = (D : ℝ) * ∑ p ∈ S, (q p : ℝ) * Real.log (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p hp => by ring)
      _ = 0 := by rw [h, mul_zero]
  have hz0 := log_primes_int_relation_zero S z hzsum
  intro p hp
  have hzp : z p = 0 := hz0 p hp
  have hqmul : (q p) * (D : ℚ) = 0 := by
    rw [← hzq p hp, hzp]
    simp
  have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  exact (mul_eq_zero.mp hqmul).resolve_right hDne

/-- Integer combinations of the logarithms of primes have unique coefficients. -/
theorem log_primes_int_combination_eq {S : Finset Nat.Primes} {c d : Nat.Primes → ℤ}
    (h : ∑ p ∈ S, (c p : ℝ) * Real.log (p : ℝ)
      = ∑ p ∈ S, (d p : ℝ) * Real.log (p : ℝ)) :
    ∀ p ∈ S, c p = d p := by
  have hzero : ∑ p ∈ S, (((c p - d p : ℤ) : ℝ)) * Real.log (p : ℝ) = 0 := by
    have h₁ : (∑ p ∈ S, (((c p - d p : ℤ) : ℝ)) * Real.log (p : ℝ))
        = (∑ p ∈ S, (c p : ℝ) * Real.log (p : ℝ))
          - ∑ p ∈ S, (d p : ℝ) * Real.log (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      push_cast
      ring
    rw [h₁, h, sub_self]
  have hzero' := log_primes_int_relation_zero S (fun p => c p - d p) hzero
  intro p hp
  have := hzero' p hp
  omega

/-- The logarithms of the primes are `ℚ`-linearly independent. -/
theorem log_primes_linearIndependent :
    LinearIndependent ℚ (fun p : Nat.Primes => (Real.log (p : ℝ) : ℝ)) := by
  rw [linearIndependent_iff']
  intro S g hg
  have hg' : ∑ p ∈ S, (g p : ℝ) * Real.log (p : ℝ) = 0 := by
    simpa [Rat.smul_def] using hg
  exact log_primes_rat_relation_zero S g hg'

end KKPrimeZeta
