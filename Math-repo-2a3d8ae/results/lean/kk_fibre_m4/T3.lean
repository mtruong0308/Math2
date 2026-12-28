import T2

open PhiOrbit

namespace FibreLocal

/-- **Hensel step (existence and uniqueness of the lift)**: if `v` is a root of
`X² - X - 1` modulo `p^k` and `p` is prime, `p ≠ 5`, then there is a unique
`t ∈ [0, p)` such that `v + t·p^k` is a root modulo `p^{k+1}`. -/
theorem lift_exists_unique (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) (k : ℕ) (hk : 1 ≤ k) (v : ℤ)
    (hv : ((p^k : ℕ) : ℤ) ∣ v ^ 2 - v - 1) :
    ∃! t : ℤ, 0 ≤ t ∧ t < p ∧
      ((p^(k+1) : ℕ) : ℤ) ∣ (v + t * (p^k : ℕ)) ^ 2 - (v + t * (p^k : ℕ)) - 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set P : ℤ := ((p^k : ℕ) : ℤ) with hPdef
  set g : ℤ := 2 * v - 1 with hgdef
  have hPpos : 0 < P := by
    rw [hPdef]
    have : 0 < p ^ k := pow_pos (by omega) k
    exact_mod_cast this
  have hPne : P ≠ 0 := ne_of_gt hPpos
  have hQ : ((p^(k+1) : ℕ) : ℤ) = P * p := by
    rw [hPdef, pow_succ, Nat.cast_mul, Nat.cast_pow]
  obtain ⟨c, hc⟩ := hv
  have hpv : (p : ℤ) ∣ v ^ 2 - v - 1 := by
    have hd : (p : ℤ) ∣ P := by
      rw [hPdef]
      have h := Nat.pow_dvd_pow p hk
      rw [pow_one] at h
      exact_mod_cast h
    exact dvd_trans hd ⟨c, by rw [hc]⟩
  -- `g = 2v−1` is a unit mod `p`
  have hgne : ((g : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ g := (ZMod.intCast_zmod_eq_zero_iff_dvd g p).mp h0
    have hsq : g ^ 2 = 4 * (v ^ 2 - v - 1) + 5 := by rw [hgdef]; ring
    have h5 : (p : ℤ) ∣ 5 := by
      have h1 : (p : ℤ) ∣ g ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hdvd g
      have h2 : (p : ℤ) ∣ 4 * (v ^ 2 - v - 1) := dvd_mul_of_dvd_right hpv 4
      have h3 : (p : ℤ) ∣ g ^ 2 - 4 * (v ^ 2 - v - 1) := dvd_sub h1 h2
      rw [hsq] at h3
      have h5eq : 4 * (v ^ 2 - v - 1) + 5 - 4 * (v ^ 2 - v - 1) = 5 := by ring
      rwa [h5eq] at h3
    have h5' : p ∣ 5 := by exact_mod_cast h5
    have := (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h5'
    omega
  -- the identity
  have hid : ∀ t : ℤ, (v + t * P) ^ 2 - (v + t * P) - 1 = P * (c + t * g) + t ^ 2 * P ^ 2 := by
    intro t
    have h1 : P * (c + t * g) + t ^ 2 * P ^ 2 = P * c + t * P * g + t ^ 2 * P ^ 2 := by ring
    rw [h1, ← hc, hgdef]; ring
  -- `p^{k+1} ∣ P²`
  have hQdvdP2 : ((p^(k+1) : ℕ) : ℤ) ∣ P ^ 2 := by
    have h2 : P ^ 2 = ((p^(2*k) : ℕ) : ℤ) := by
      rw [hPdef, ← Nat.cast_pow]
      congr 1
      rw [sq, ← pow_add, two_mul]
    rw [h2]
    have hle : k + 1 ≤ 2 * k := by omega
    exact_mod_cast Nat.pow_dvd_pow p hle
  -- candidate `t₀`
  set t0z : ZMod p := (-((c : ℤ) : ZMod p)) * ((g : ℤ) : ZMod p)⁻¹ with ht0z
  have hzero : ((c + (t0z.val : ℤ) * g : ℤ) : ZMod p) = 0 := by
    have hval : ((t0z.val : ℕ) : ZMod p) = t0z := ZMod.natCast_zmod_val t0z
    push_cast
    rw [hval, ht0z]
    rw [show -((c:ℤ):ZMod p) * ((g:ℤ):ZMod p)⁻¹ * ((g:ℤ):ZMod p)
        = -((c:ℤ):ZMod p) * (((g:ℤ):ZMod p)⁻¹ * ((g:ℤ):ZMod p)) by ring]
    rw [inv_mul_cancel₀ hgne, mul_one, add_neg_cancel]
  have hpdvd : (p : ℤ) ∣ c + (t0z.val : ℤ) * g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  refine ⟨(t0z.val : ℤ), ⟨by positivity, by exact_mod_cast ZMod.val_lt t0z, ?_⟩, ?_⟩
  · rw [hid]
    have h1 : ((p^(k+1) : ℕ) : ℤ) ∣ P * (c + (t0z.val : ℤ) * g) := by
      obtain ⟨m, hm⟩ := hpdvd
      refine ⟨m, ?_⟩
      rw [hQ, hm]; ring
    have h2 : ((p^(k+1) : ℕ) : ℤ) ∣ (t0z.val : ℤ) ^ 2 * P ^ 2 := by
      obtain ⟨m, hm⟩ := hQdvdP2
      refine ⟨(t0z.val : ℤ) ^ 2 * m, ?_⟩
      rw [hm]; ring
    exact dvd_add h1 h2
  · intro t ht
    obtain ⟨ht0, htlp, htdvd⟩ := ht
    -- reduce to `p ∣ c + t*g`
    have h1 : ((p^(k+1) : ℕ) : ℤ) ∣ P * (c + t * g) := by
      have h2 : ((p^(k+1) : ℕ) : ℤ) ∣ t ^ 2 * P ^ 2 := by
        obtain ⟨m, hm⟩ := hQdvdP2
        exact ⟨t ^ 2 * m, by rw [hm]; ring⟩
      have h3 := dvd_sub (by rwa [← hid] : ((p^(k+1) : ℕ) : ℤ) ∣ P * (c + t * g) + t^2 * P^2) h2
      simpa using h3
    have hpdvdt : (p : ℤ) ∣ c + t * g := by
      rw [hQ] at h1
      rw [mul_comm P p] at h1
      exact (Int.mul_dvd_mul_iff_left hPne).mp (by rwa [mul_comm] at h1)
    -- subtract
    have hsub : (p : ℤ) ∣ (t - (t0z.val : ℤ)) * g := by
      have h4 := dvd_sub hpdvdt hpdvd
      have heq : (c + t * g) - (c + (t0z.val : ℤ) * g) = (t - (t0z.val : ℤ)) * g := by ring
      rwa [heq] at h4
    have htz : (p : ℤ) ∣ t - (t0z.val : ℤ) := by
      have hcast : (((t - (t0z.val : ℤ)) : ℤ) : ZMod p) * ((g : ℤ) : ZMod p) = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((t - (t0z.val : ℤ)) * g) p).mpr hsub
        rwa [Int.cast_mul] at h
      rcases mul_eq_zero.mp hcast with h | h
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
      · exact absurd h hgne
    -- conclude `t = t₀.val`
    have hlt : (t - (t0z.val : ℤ)) = 0 := by
      obtain ⟨m, hm⟩ := htz
      have hp0 : (0:ℤ) < p := by exact_mod_cast (show 0 < p by omega)
      have hv0 : (0:ℤ) ≤ (t0z.val : ℤ) := by positivity
      have hvlt : (t0z.val : ℤ) < p := by exact_mod_cast ZMod.val_lt t0z
      have hb1 : -(p:ℤ) < t - (t0z.val : ℤ) := by linarith
      have hb2 : t - (t0z.val : ℤ) < p := by linarith
      have hm1 : m < 1 := by nlinarith [hm, hb2, hp0]
      have hm2 : -1 < m := by nlinarith [hm, hb1, hp0]
      rw [hm, show m = 0 by omega, mul_zero]
    omega

end FibreLocal
