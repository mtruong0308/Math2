import T3

open PhiOrbit

namespace FibreLocal

lemma pow_cast_pos (p k : ℕ) (hp : 2 ≤ p) : (0:ℤ) < ((p^k : ℕ) : ℤ) := by
  have : 0 < p^k := pow_pos (by omega) k
  exact_mod_cast this

/-- The reduction map `VSet (p^{k+1}) → VSet (p^k)`. -/
noncomputable def redVSet (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Fibre.VSet (p^(k+1)) → Fibre.VSet (p^k) := fun x =>
  ⟨x.1 % ((p^k : ℕ) : ℤ), by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hPpos : (0:ℤ) < ((p^k : ℕ) : ℤ) := pow_cast_pos p k hp2
    refine ⟨Int.emod_nonneg _ (ne_of_gt hPpos), Int.emod_lt_of_pos _ hPpos, ?_⟩
    obtain ⟨hx0, hxlt, hxdvd⟩ := x.2
    have hpk : ((p^k : ℕ) : ℤ) ∣ x.1 ^ 2 - x.1 - 1 :=
      dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ k)) hxdvd
    have hxr : ((p^k : ℕ) : ℤ) ∣ (x.1 - x.1 % ((p^k : ℕ) : ℤ)) := by
      have h := Int.emod_add_mul_ediv x.1 ((p^k : ℕ) : ℤ)
      exact ⟨x.1 / ((p^k : ℕ) : ℤ), by linarith [h]⟩
    have hdiffs : ((p^k : ℕ) : ℤ) ∣ (x.1 ^ 2 - x.1 - 1) -
        ((x.1 % ((p^k : ℕ) : ℤ)) ^ 2 - x.1 % ((p^k : ℕ) : ℤ) - 1) := by
      have heq : (x.1 ^ 2 - x.1 - 1) - ((x.1 % ((p^k : ℕ) : ℤ)) ^ 2 - x.1 % ((p^k : ℕ) : ℤ) - 1)
          = (x.1 - x.1 % ((p^k : ℕ) : ℤ)) * (x.1 + x.1 % ((p^k : ℕ) : ℤ) - 1) := by ring
      rw [heq]
      exact dvd_mul_of_dvd_left hxr _
    have h := dvd_sub hpk hdiffs
    have heq : (x.1 ^ 2 - x.1 - 1) - ((x.1 ^ 2 - x.1 - 1) -
        ((x.1 % ((p^k : ℕ) : ℤ)) ^ 2 - x.1 % ((p^k : ℕ) : ℤ) - 1))
        = ((x.1 % ((p^k : ℕ) : ℤ)) ^ 2 - x.1 % ((p^k : ℕ) : ℤ) - 1) := by ring
    rwa [heq] at h⟩

/-- The lift map `VSet (p^k) → VSet (p^{k+1})`, choosing the unique lift. -/
noncomputable def liftVSet (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) (k : ℕ) (hk : 1 ≤ k) :
    Fibre.VSet (p^k) → Fibre.VSet (p^(k+1)) := fun y =>
  ⟨y.1 + (Classical.choose (lift_exists_unique p hp5 k hk y.1 y.2.2.2)) * ((p^k : ℕ) : ℤ), by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hPpos : (0:ℤ) < ((p^k : ℕ) : ℤ) := pow_cast_pos p k hp2
    obtain ⟨⟨h0, hlt, hdvd⟩, -⟩ := Classical.choose_spec (lift_exists_unique p hp5 k hk y.1 y.2.2.2)
    obtain ⟨hy0, hylt, -⟩ := y.2
    have hQ : ((p^(k+1) : ℕ) : ℤ) = ((p^k : ℕ) : ℤ) * p := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_pow]
    have hbound : y.1 + (Classical.choose (lift_exists_unique p hp5 k hk y.1 y.2.2.2)) * ((p^k : ℕ) : ℤ)
        < ((p^(k+1) : ℕ) : ℤ) := by
      have htp : (Classical.choose (lift_exists_unique p hp5 k hk y.1 y.2.2.2)) + 1 ≤ p := by linarith
      calc y.1 + (Classical.choose (lift_exists_unique p hp5 k hk y.1 y.2.2.2)) * ((p^k : ℕ) : ℤ)
          < ((p^k : ℕ) : ℤ) + (Classical.choose (lift_exists_unique p hp5 k hk y.1 y.2.2.2)) * ((p^k : ℕ) : ℤ) := by linarith
        _ = ((Classical.choose (lift_exists_unique p hp5 k hk y.1 y.2.2.2)) + 1) * ((p^k : ℕ) : ℤ) := by ring
        _ ≤ p * ((p^k : ℕ) : ℤ) := by nlinarith
        _ = ((p^(k+1) : ℕ) : ℤ) := by rw [hQ]; ring
    exact ⟨by nlinarith, hbound, hdvd⟩⟩

theorem redVSet_liftVSet (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) (k : ℕ) (hk : 1 ≤ k)
    (y : Fibre.VSet (p^k)) : redVSet p k (liftVSet p hp5 k hk y) = y := by
  apply Subtype.ext
  show (y.1 + (Classical.choose (lift_exists_unique p hp5 k hk y.1 y.2.2.2)) * ((p^k : ℕ) : ℤ)) % ((p^k : ℕ) : ℤ) = y.1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hPpos : (0:ℤ) < ((p^k : ℕ) : ℤ) := pow_cast_pos p k hp2
  have hy : y.1 % ((p^k : ℕ) : ℤ) = y.1 := Int.emod_eq_of_lt y.2.1 y.2.2.1
  rw [Int.add_mul_emod_self_right, hy]

theorem liftVSet_redVSet (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) (k : ℕ) (hk : 1 ≤ k)
    (x : Fibre.VSet (p^(k+1))) : liftVSet p hp5 k hk (redVSet p k x) = x := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hPpos : 0 < ((p^k : ℕ) : ℤ) := pow_cast_pos p k hp2
  set P : ℤ := ((p^k : ℕ) : ℤ) with hPdef
  set r : ℤ := x.1 % P with hr
  set q : ℤ := x.1 / P with hq
  have hxeq : x.1 = r + q * P := by
    have h := Int.emod_add_mul_ediv x.1 P
    rw [← hr, ← hq] at h
    linarith [h]
  have hred1 : (redVSet p k x).1 = r := rfl
  have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ (ne_of_gt hPpos)
  have hrlt : r < P := by rw [hr]; exact Int.emod_lt_of_pos _ hPpos
  have hq0 : 0 ≤ q := by
    have h := Int.emod_add_mul_ediv x.1 P
    rw [← hr, ← hq] at h
    nlinarith [x.2.1]
  have hqlt : q < p := by
    have hQ : ((p^(k+1) : ℕ) : ℤ) = P * p := by rw [hPdef, pow_succ, Nat.cast_mul, Nat.cast_pow]
    have hxlt : x.1 < P * p := by rw [← hQ]; exact x.2.2.1
    have hp0 : (0:ℤ) < p := by exact_mod_cast (show 0 < p by omega)
    nlinarith
  have hqprop : 0 ≤ q ∧ q < p ∧ ((p^(k+1) : ℕ) : ℤ) ∣ (r + q * P) ^ 2 - (r + q * P) - 1 := by
    refine ⟨hq0, hqlt, ?_⟩
    rw [← hxeq]; exact x.2.2.2
  obtain ⟨⟨h0, hlt, hdvd⟩, huniq⟩ :=
    Classical.choose_spec (lift_exists_unique p hp5 k hk (redVSet p k x).1 (redVSet p k x).2.2.2)
  have hq_eq : q = Classical.choose (lift_exists_unique p hp5 k hk (redVSet p k x).1 (redVSet p k x).2.2.2) := by
    apply huniq
    exact hqprop
  apply Subtype.ext
  show r + Classical.choose (lift_exists_unique p hp5 k hk (redVSet p k x).1 (redVSet p k x).2.2.2) * P = x.1
  rw [← hq_eq, hxeq]

/-- The bijection `VSet (p^{k+1}) ≃ VSet (p^k)`. -/
noncomputable def vsetEquiv (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) (k : ℕ) (hk : 1 ≤ k) :
    Fibre.VSet (p^(k+1)) ≃ Fibre.VSet (p^k) :=
  { toFun := redVSet p k
    invFun := liftVSet p hp5 k hk
    left_inv := liftVSet_redVSet p hp5 k hk
    right_inv := redVSet_liftVSet p hp5 k hk }

/-- `rho (p^{k+1}) = rho (p^k)` for primes `p ≠ 5` and `k ≥ 1`. -/
theorem rho_pow_succ (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) (k : ℕ) (hk : 1 ≤ k) :
    Fibre.rho (p^(k+1)) = Fibre.rho (p^k) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : 1 ≤ p^(k+1) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ p^k := Nat.one_le_pow _ _ (by omega)
  rw [← Fibre.rho_eq_rhoZ (p^(k+1)) h1, ← Fibre.rho_eq_rhoZ (p^k) h2]
  exact Nat.card_congr (vsetEquiv p hp5 k hk)

end FibreLocal
