import LegendreA
open PhiOrbit

namespace Fibre

/-! ## Hensel lifting for roots of `X² - X - 1` modulo powers of a prime `p ≠ 2, 5` -/

lemma four_mul_f (v : ℤ) : (2 * v - 1) ^ 2 - 5 = 4 * (v ^ 2 - v - 1) := by ring

lemma p_dvd_pow (p k : ℕ) (hk : 1 ≤ k) : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
  rw [Nat.cast_pow]
  simpa using pow_dvd_pow (p : ℤ) hk

lemma not_dvd_two_mul_sub_one (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (k : ℕ) (hk : 1 ≤ k)
    (v : ℤ) (hdiv : ((p ^ k : ℕ) : ℤ) ∣ v ^ 2 - v - 1) :
    ¬ ((p : ℤ) ∣ 2 * v - 1) := by
  intro h
  have hpP : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := p_dvd_pow p k hk
  have hpf : (p : ℤ) ∣ v ^ 2 - v - 1 := dvd_trans hpP hdiv
  have hsq : (p : ℤ) ∣ (2 * v - 1) ^ 2 := by
    have := dvd_mul_of_dvd_left h (2 * v - 1)
    simpa [sq] using this
  have hsub : (p : ℤ) ∣ (2 * v - 1) ^ 2 - 5 := by
    have h4 : (p : ℤ) ∣ 4 * (v ^ 2 - v - 1) := dvd_mul_of_dvd_right hpf 4
    rwa [← four_mul_f] at h4
  have h5 : (p : ℤ) ∣ 5 := by
    have := dvd_sub hsq hsub
    simpa using this
  have h5nat : p ∣ 5 := by exact_mod_cast h5
  have h5prime : Nat.Prime 5 := by norm_num
  have hp_eq5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp h5prime).mp h5nat
  exact hp5 hp_eq5

lemma P_pos (p k : ℕ) (hp : p.Prime) : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by
  have : 0 < p ^ k := pow_pos hp.pos k
  exact_mod_cast this

lemma P_ne_zero (p k : ℕ) (hp : p.Prime) : ((p ^ k : ℕ) : ℤ) ≠ 0 :=
  ne_of_gt (P_pos p k hp)

lemma Q_eq (p k : ℕ) : ((p ^ (k + 1) : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) * (p : ℤ) := by
  rw [pow_succ, Nat.cast_mul]

/-- Existence of a Hensel lift of a root of `X²-X-1` modulo `p^k` to a root modulo `p^(k+1)`. -/
lemma hens_exists (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (k : ℕ) (hk : 1 ≤ k)
    (v : ℤ) (hdiv : ((p ^ k : ℕ) : ℤ) ∣ v ^ 2 - v - 1) :
    ∃ t : ℕ, t < p ∧
      ((p ^ (k + 1) : ℕ) : ℤ) ∣
        (v + (t : ℤ) * ((p ^ k : ℕ) : ℤ)) ^ 2 - (v + (t : ℤ) * ((p ^ k : ℕ) : ℤ)) - 1 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set P : ℤ := ((p ^ k : ℕ) : ℤ) with hPdef
  obtain ⟨m, hm⟩ := hdiv
  have hPpos : 0 < P := P_pos p k hp
  have hnd := not_dvd_two_mul_sub_one p hp hp5 k hk v ⟨m, hm⟩
  let u : ZMod p := ((2 * v - 1 : ℤ) : ZMod p)
  have hu : u ≠ 0 := by
    intro hu0
    exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * v - 1) p).mp hu0)
  let tz : ZMod p := -(m : ZMod p) * u⁻¹
  let t : ℕ := tz.val
  have ht_lt : t < p := ZMod.val_lt tz
  have ht_cast : (t : ZMod p) = tz := ZMod.natCast_zmod_val tz
  have hzero : (m : ZMod p) + (t : ZMod p) * ((2 * v - 1 : ℤ) : ZMod p) = 0 := by
    rw [ht_cast]
    dsimp only [tz, u]
    have hunit : IsUnit ((2 * v - 1 : ℤ) : ZMod p) := isUnit_iff_ne_zero.mpr hu
    have h1 : ((2 * v - 1 : ℤ) : ZMod p) * ((2 * v - 1 : ℤ) : ZMod p)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hunit
    have h2 : ((2 * v - 1 : ℤ) : ZMod p)⁻¹ * ((2 * v - 1 : ℤ) : ZMod p) = 1 := by
      rw [mul_comm]; exact h1
    calc (m : ZMod p) + (-(m : ZMod p) * ((2 * v - 1 : ℤ) : ZMod p)⁻¹) * ((2 * v - 1 : ℤ) : ZMod p)
        = (m : ZMod p) - (m : ZMod p) * (((2 * v - 1 : ℤ) : ZMod p)⁻¹ * ((2 * v - 1 : ℤ) : ZMod p)) := by ring
      _ = (m : ZMod p) - (m : ZMod p) * 1 := by rw [h2]
      _ = 0 := by ring
  have hdvd_nat : (p : ℤ) ∣ m + (t : ℤ) * (2 * v - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    push_cast at hzero
    exact hzero
  refine ⟨t, ht_lt, ?_⟩
  have hQeq := Q_eq p k
  have hfactor : (v + (t : ℤ) * P) ^ 2 - (v + (t : ℤ) * P) - 1
      = P * (m + (t : ℤ) * (2 * v - 1) + (t : ℤ) ^ 2 * P) := by
    have hfac : (v + (t : ℤ) * P) ^ 2 - (v + (t : ℤ) * P) - 1
        = (v ^ 2 - v - 1) + (t : ℤ) * P * (2 * v - 1) + ((t : ℤ) * P) ^ 2 := by ring
    rw [hfac, hm]
    ring
  rw [show ((p ^ (k + 1) : ℕ) : ℤ) = P * (p : ℤ) from Q_eq p k]
  rw [hfactor]
  apply mul_dvd_mul_left P
  have hpP : (p : ℤ) ∣ P := p_dvd_pow p k hk
  exact dvd_add hdvd_nat (dvd_mul_of_dvd_right hpP ((t : ℤ) ^ 2))

/-- Uniqueness of the Hensel lift. -/
lemma hens_unique (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (k : ℕ) (hk : 1 ≤ k)
    (v : ℤ) (hdiv : ((p ^ k : ℕ) : ℤ) ∣ v ^ 2 - v - 1)
    {t₁ t₂ : ℕ} (ht₁ : t₁ < p) (ht₂ : t₂ < p)
    (h₁ : ((p ^ (k + 1) : ℕ) : ℤ) ∣
        (v + (t₁ : ℤ) * ((p ^ k : ℕ) : ℤ)) ^ 2 - (v + (t₁ : ℤ) * ((p ^ k : ℕ) : ℤ)) - 1)
    (h₂ : ((p ^ (k + 1) : ℕ) : ℤ) ∣
        (v + (t₂ : ℤ) * ((p ^ k : ℕ) : ℤ)) ^ 2 - (v + (t₂ : ℤ) * ((p ^ k : ℕ) : ℤ)) - 1) :
    t₁ = t₂ := by
  classical
  set P : ℤ := ((p ^ k : ℕ) : ℤ) with hPdef
  have hPpos : 0 < P := P_pos p k hp
  have hPne : P ≠ 0 := ne_of_gt hPpos
  have hnd := not_dvd_two_mul_sub_one p hp hp5 k hk v hdiv
  have hdiff_dvd : P * (p : ℤ) ∣
      ((v + (t₁ : ℤ) * P) ^ 2 - (v + (t₁ : ℤ) * P) - 1)
        - ((v + (t₂ : ℤ) * P) ^ 2 - (v + (t₂ : ℤ) * P) - 1) := by
    rw [← Q_eq p k]
    exact dvd_sub h₁ h₂
  have hdiff : ((v + (t₁ : ℤ) * P) ^ 2 - (v + (t₁ : ℤ) * P) - 1)
      - ((v + (t₂ : ℤ) * P) ^ 2 - (v + (t₂ : ℤ) * P) - 1)
      = P * (((t₁ : ℤ) - (t₂ : ℤ)) * (2 * v - 1 + ((t₁ : ℤ) + (t₂ : ℤ)) * P)) := by
    ring
  rw [hdiff] at hdiff_dvd
  have hpdvd_mul : (p : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ)) * (2 * v - 1 + ((t₁ : ℤ) + (t₂ : ℤ)) * P) :=
    (Int.mul_dvd_mul_iff_left hPne).mp hdiff_dvd
  have hpP : (p : ℤ) ∣ P := p_dvd_pow p k hk
  have hC : ¬ ((p : ℤ) ∣ (2 * v - 1 + ((t₁ : ℤ) + (t₂ : ℤ)) * P)) := by
    intro hc
    have h2 : (p : ℤ) ∣ ((t₁ : ℤ) + (t₂ : ℤ)) * P := dvd_mul_of_dvd_right hpP _
    have h3 : (p : ℤ) ∣ 2 * v - 1 := by
      have := dvd_sub hc h2
      simpa using this
    exact hnd h3
  have hpdvd : (p : ℤ) ∣ (t₁ : ℤ) - (t₂ : ℤ) := by
    rcases ((Nat.prime_iff_prime_int.mp hp).dvd_mul).mp hpdvd_mul with h | h
    · exact h
    · exact absurd h hC
  have hmod : (t₁ : ZMod p) = (t₂ : ZMod p) := by
    have h0 : (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff t₁ t₂ p).mp hmod) ht₁ ht₂

/-- Reduction of a root modulo `p^(k+1)` to a root modulo `p^k`. -/
noncomputable def redV (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    VSet (p ^ (k + 1)) → VSet (p ^ k) := by
  intro v
  set P : ℤ := ((p ^ k : ℕ) : ℤ) with hPdef
  have hPpos : 0 < P := P_pos p k hp
  refine ⟨v.1 % P, ?_, ?_, ?_⟩
  · exact Int.emod_nonneg v.1 (ne_of_gt hPpos)
  · exact Int.emod_lt_of_pos v.1 hPpos
  · have hv : P ∣ v.1 - v.1 % P := by
      refine ⟨v.1 / P, ?_⟩
      have h := Int.ediv_mul_add_emod v.1 P
      linarith
    have hPQ : P ∣ ((p ^ (k + 1) : ℕ) : ℤ) := by
      rw [hPdef, Nat.cast_pow, Nat.cast_pow]
      exact pow_dvd_pow (p : ℤ) (Nat.le_succ k)
    have hvfull : P ∣ v.1 ^ 2 - v.1 - 1 := dvd_trans hPQ v.2.2.2
    have hpoly : (v.1 % P) ^ 2 - v.1 % P - 1
        = (v.1 ^ 2 - v.1 - 1) - (v.1 - v.1 % P) * (v.1 + v.1 % P - 1) := by
      ring
    rw [hpoly]
    exact dvd_sub hvfull (dvd_mul_of_dvd_left hv (v.1 + v.1 % P - 1))

/-- The chosen Hensel lift, as a map on root sets. -/
noncomputable def liftV (p k : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (hk : 1 ≤ k) :
    VSet (p ^ k) → VSet (p ^ (k + 1)) := by
  classical
  intro v
  set P : ℤ := ((p ^ k : ℕ) : ℤ) with hPdef
  have hPpos : 0 < P := P_pos p k hp
  let t : ℕ := Classical.choose (hens_exists p hp hp5 k hk v.1 v.2.2.2)
  have ht := Classical.choose_spec (hens_exists p hp hp5 k hk v.1 v.2.2.2)
  refine ⟨v.1 + (t : ℤ) * P, ?_, ?_, ?_⟩
  · have hv0 : 0 ≤ v.1 := v.2.1
    have ht0 : 0 ≤ (t : ℤ) := by positivity
    have hP0 : 0 ≤ P := le_of_lt hPpos
    nlinarith [mul_nonneg ht0 hP0]
  · have hvlt : v.1 < P := v.2.2.1
    have htle : (t : ℤ) ≤ (p : ℤ) - 1 := by
      have : t < p := ht.1
      omega
    have hbound : (t : ℤ) * P ≤ ((p : ℤ) - 1) * P :=
      mul_le_mul_of_nonneg_right htle (le_of_lt hPpos)
    have hQ : ((p ^ (k + 1) : ℕ) : ℤ) = P * (p : ℤ) := Q_eq p k
    rw [hQ]
    nlinarith
  · exact ht.2

theorem redV_liftV (p k : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (hk : 1 ≤ k)
    (v : VSet (p ^ k)) :
    redV p k hp hk (liftV p k hp hp5 hk v) = v := by
  apply Subtype.ext
  simp only [redV, liftV, Subtype.coe_mk]
  rw [mul_comm ((Classical.choose (hens_exists p hp hp5 k hk v.1 v.2.2.2) : ℕ) : ℤ) (((p ^ k : ℕ) : ℤ))]
  rw [Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt v.2.1 v.2.2.1

theorem liftV_redV (p k : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (hk : 1 ≤ k)
    (w : VSet (p ^ (k + 1))) :
    liftV p k hp hp5 hk (redV p k hp hk w) = w := by
  classical
  apply Subtype.ext
  set P : ℤ := ((p ^ k : ℕ) : ℤ) with hPdef
  have hPpos : 0 < P := P_pos p k hp
  have hQeq : ((p ^ (k + 1) : ℕ) : ℤ) = P * (p : ℤ) := Q_eq p k
  let v : ℤ := w.1 % P
  have hv0 : 0 ≤ v := Int.emod_nonneg w.1 (ne_of_gt hPpos)
  have hvP : v < P := Int.emod_lt_of_pos w.1 hPpos
  have hred : (redV p k hp hk w).1 = v := rfl
  have hred_div : P ∣ v ^ 2 - v - 1 := (redV p k hp hk w).2.2.2
  let q : ℤ := w.1 / P
  have hq0 : 0 ≤ q := Int.ediv_nonneg w.2.1 (le_of_lt hPpos)
  have hq_lt : q < (p : ℤ) := by
    have hw : w.1 < (p : ℤ) * P := by
      rw [mul_comm, ← hQeq]
      exact w.2.2.1
    exact (Int.ediv_lt_iff_lt_mul hPpos).mpr hw
  let qn : ℕ := q.toNat
  have hqn_cast : (qn : ℤ) = q := Int.toNat_of_nonneg hq0
  have hqn_lt : qn < p := by
    have : (qn : ℤ) < (p : ℤ) := by simpa [hqn_cast] using hq_lt
    exact_mod_cast this
  -- w.1 = v + q*P
  have hw_eq : w.1 = v + q * P := by
    have h := Int.ediv_mul_add_emod w.1 P
    have h' : q * P + v = w.1 := h
    linarith
  -- the chosen t satisfies the divisibility for v
  have hlift_spec : liftV p k hp hp5 hk (redV p k hp hk w)
      = liftV p k hp hp5 hk (redV p k hp hk w) := rfl
  -- compare t with qn by uniqueness
  set t : ℕ := Classical.choose (hens_exists p hp hp5 k hk v hred_div)
  have ht := Classical.choose_spec (hens_exists p hp hp5 k hk v hred_div)
  have hq_div : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (v + (qn : ℤ) * P) ^ 2 - (v + (qn : ℤ) * P) - 1 := by
    have : v + (qn : ℤ) * P = w.1 := by rw [hw_eq]; simp [hqn_cast]
    rw [this]
    exact w.2.2.2
  have huniq : t = qn := hens_unique p hp hp5 k hk v hred_div ht.1 hqn_lt ht.2 hq_div
  -- conclude
  have hlift_coe : (liftV p k hp hp5 hk (redV p k hp hk w)).1 = v + (t : ℤ) * P := by
    simp only [liftV, redV, Subtype.coe_mk]
    rfl
  rw [hlift_coe]
  rw [huniq, hqn_cast]
  exact hw_eq.symm

noncomputable def vsetEquivSucc (p k : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (hk : 1 ≤ k) :
    VSet (p ^ (k + 1)) ≃ VSet (p ^ k) :=
  { toFun := redV p k hp hk
    invFun := liftV p k hp hp5 hk
    left_inv := liftV_redV p k hp hp5 hk
    right_inv := redV_liftV p k hp hp5 hk }

theorem card_VSet_pow_eq (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (a : ℕ) (ha : 1 ≤ a) :
    Nat.card (VSet (p ^ a)) = Nat.card (VSet p) := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
      have hk : 1 ≤ n + 1 := by omega
      calc Nat.card (VSet (p ^ (n + 1 + 1)))
          = Nat.card (VSet (p ^ (n + 1))) :=
            Nat.card_congr (vsetEquivSucc p (n + 1) hp hp5 hk)
        _ = Nat.card (VSet p) := ih (by omega)

theorem rho_pow_eq (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (a : ℕ) (ha : 1 ≤ a) :
    rho (p ^ a) = rho p := by
  have hp1 : 1 ≤ p := hp.one_le
  have hpa1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  rw [← rho_eq_rhoZ (p ^ a) hpa1, ← rho_eq_rhoZ p hp1]
  exact card_VSet_pow_eq p hp hp5 a ha

end Fibre
