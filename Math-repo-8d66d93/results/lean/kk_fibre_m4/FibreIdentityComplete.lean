/-
  COMPLETE UNCONDITIONAL PROOF OF THE FIBRE IDENTITY (12.6) AND THE r = phi AMPLITUDE THEOREM.

  This single file proves `GoldenAmplitude.FibreIdentity`
      forall N : Nat, #{d in D : N(d) = N} = sum_{e | N} chi5(e)
  unconditionally (all axioms are within propext, Classical.choice, Quot.sound),
  hence the headline corollaries with no hypothesis:
    * FibreLocal.amplitude_phi_Phi_unconditional
        Tendsto (fun T : Real => 2 * (GoldenAmplitude.Phi T / T)) atTop (N (GoldenAmplitude.aEtaPhi))
    * FibreLocal.Phi_div_tendsto_aEtaPhi_unconditional
    * FibreLocal.orbitZ_eq_zetaL_unconditional, FibreLocal.orbitZ_eq_re_unconditional
    * FibreLocal.step4_closed_paper_unconditional, FibreLocal.Ssum_asymptotic_zetaL_unconditional
    * FibreLocal.amplitude_summary_unconditional

  Dependencies (both copied next to this file / on LEAN_PATH):
    - results/lean/kk_fibre/*.lean   (modules Euclid .. SigmaCount, namespace PhiOrbit / Fibre; `import Arith` pulls them in)
    - results/lean/AmplitudePhi.lean (namespace GoldenAmplitude / GoldenStep5; provides Phi, aEtaPhi, FibreIdentity,
      and the conditional theorems amplitude_phi_Phi, Phi_div_tendsto_aEtaPhi, amplitude_summary, ...)

  Compile:  LEAN_PATH="$PWD:$LEAN_PATH" lean -o FibreIdentityComplete.olean FibreIdentityComplete.lean
  (after compiling Euclid, HNF, GenLat, Bijection, Count, TripleCount, SigmaCount, Arith and AmplitudePhi to .olean).

  No sorry, no admit, no native_decide, no new axioms.
-/
import Arith
import AmplitudePhi

open PhiOrbit Filter
open scoped Topology goldenRatio

namespace FibreLocal

/-! ======================== from T1.lean ======================== -/


lemma two_mul_half {u : ℕ} (hu : Odd u) :
    (2 : ZMod u) * (((u + 1) / 2 : ℕ) : ZMod u) = 1 := by
  have h2 : 2 * ((u + 1) / 2) = u + 1 := by
    obtain ⟨k, hk⟩ := hu
    omega
  have hcast : (((2 * ((u + 1) / 2) : ℕ)) : ZMod u) = (((u + 1 : ℕ)) : ZMod u) := by rw [h2]
  have h3 : (((u + 1 : ℕ)) : ZMod u) = 1 := by
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
  rw [hcast, h3]

/-- For odd `u`, `v ↦ 2v - 1` is a bijection from roots of `X² - X - 1` in `ZMod u`
to square roots of `5`. -/
noncomputable def rootEquivSqrt5 (u : ℕ) (hu : Odd u) :
    {v : ZMod u // v ^ 2 - v - 1 = 0} ≃ {y : ZMod u // y ^ 2 = 5} where
  toFun v := ⟨2 * v.1 - 1, by linear_combination 4 * v.2⟩
  invFun y := ⟨(y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u), by
    have hh := two_mul_half hu
    have h2v : (2 : ZMod u) * ((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) = y.1 + 1 := by
      rw [← mul_assoc, mul_comm (2 : ZMod u) (y.1 + 1), mul_assoc, hh, mul_one]
    have h4 : (4 : ZMod u) * (((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) ^ 2 -
        ((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) - 1) = 0 := by
      have e1 : (4 : ZMod u) * (((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) ^ 2 -
          ((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) - 1)
          = ((2 : ZMod u) * ((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u))) ^ 2
            - 2 * ((2 : ZMod u) * ((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u))) - 4 := by ring
      rw [e1, h2v]
      linear_combination y.2
    have hunit : (4 : ZMod u) * ((((u + 1) / 2 : ℕ) : ZMod u) * (((u + 1) / 2 : ℕ) : ZMod u)) = 1 := by
      calc (4 : ZMod u) * ((((u + 1) / 2 : ℕ) : ZMod u) * (((u + 1) / 2 : ℕ) : ZMod u))
          = ((2 : ZMod u) * (((u + 1) / 2 : ℕ) : ZMod u)) *
              ((2 : ZMod u) * (((u + 1) / 2 : ℕ) : ZMod u)) := by ring
        _ = 1 := by rw [hh]; ring
    calc ((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) ^ 2 -
          ((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) - 1
        = 1 * (((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) ^ 2 -
          ((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) - 1) := (one_mul _).symm
      _ = ((4 : ZMod u) * ((((u + 1) / 2 : ℕ) : ZMod u) * (((u + 1) / 2 : ℕ) : ZMod u))) *
            (((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) ^ 2 -
          ((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) - 1) := by rw [hunit]
      _ = ((((u + 1) / 2 : ℕ) : ZMod u) * (((u + 1) / 2 : ℕ) : ZMod u)) *
            ((4 : ZMod u) * (((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) ^ 2 -
          ((y.1 + 1) * (((u + 1) / 2 : ℕ) : ZMod u)) - 1)) := by ring
      _ = 0 := by rw [h4, mul_zero]⟩
  left_inv v := by
    apply Subtype.ext
    simp only
    have hh := two_mul_half hu
    rw [show (2 * v.1 - 1) + 1 = 2 * v.1 by ring, mul_comm (2 : ZMod u) v.1, mul_assoc, hh, mul_one]
  right_inv y := by
    apply Subtype.ext
    simp only
    have hh := two_mul_half hu
    rw [← mul_assoc, mul_comm (2 : ZMod u) (y.1 + 1), mul_assoc, hh, mul_one, add_sub_cancel_right]

theorem rho_eq_card_sqrt5 {u : ℕ} (hu : Odd u) :
    Fibre.rho u = Nat.card {y : ZMod u // y ^ 2 = 5} := by
  rw [Fibre.rho]
  exact Nat.card_congr (rootEquivSqrt5 u hu)

theorem card_sqrt5_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card {y : ZMod p // y ^ 2 = 5} = (legendreSym p 5 + 1).toNat := by
  have h := legendreSym.card_sqrts (p := p) hp2 5
  have hfive : ((5:ℤ) : ZMod p) = (5 : ZMod p) := by norm_num
  have h2 : Nat.card {y : ZMod p // y ^ 2 = 5}
      = ({x : ZMod p | x ^ 2 = ((5:ℤ) : ZMod p)}.toFinset).card := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
    simp only [hfive]
    rfl
  rw [h2]
  have h3 : (({x : ZMod p | x ^ 2 = ((5:ℤ) : ZMod p)}.toFinset).card : ℤ) = legendreSym p 5 + 1 := h
  omega

/-! ======================== from T2.lean ======================== -/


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

/-! ======================== from T3.lean ======================== -/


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

/-! ======================== from T4.lean ======================== -/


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

/-! ======================== from T5.lean ======================== -/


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

/-! ======================== from T6.lean ======================== -/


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

/-! ======================== from T7.lean ======================== -/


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

/-! ======================== from T8.lean ======================== -/


theorem local_other (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    ∀ i : ℕ, (Fibre.squareDivSum (p ^ i) : ℤ) = GoldenStep5.fibreCount (p ^ i) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h5dvd : ¬ (5 ∣ p) := by
    intro hd
    exact hp5 (((Nat.dvd_prime hp).mp hd).resolve_left (by norm_num)).symm
  have hchi : GoldenStep5.chi5 p = 1 ∨ GoldenStep5.chi5 p = -1 := by
    rcases GoldenStep5.chi5_eq_or p with h | h | h
    · exact absurd ((GoldenStep5.chi5_eq_zero_iff p).mp h) h5dvd
    · exact Or.inl h
    · exact Or.inr h
  rcases hchi with h1 | hm1
  · have hsq : ∀ i : ℕ, (Fibre.squareDivSum (p ^ i) : ℤ) = (i : ℤ) + 1 := by
      apply ind_two
      · rw [sqDS_zero p hp]; norm_num
      · rw [sqDS_one p hp, rho_prime p hp2 hp5, h1]; norm_num
      · intro j hj
        rw [sqDS_step p hp j, rho_prime_pow (p := p) hp2 hp5 (j+1), h1]
        norm_num
        push_cast
        rw [hj]; ring
    have hfc : ∀ i : ℕ, GoldenStep5.fibreCount (p ^ i) = (i : ℤ) + 1 := by
      apply ind_two
      · rw [fc_zero p hp]; norm_num
      · rw [fc_one p hp, h1]; norm_num
      · intro j hj
        rw [fibreCount_step p hp j, h1]
        push_cast
        rw [hj]; ring
    intro i
    rw [hsq i, hfc i]
  · have hsq : ∀ i : ℕ, (Fibre.squareDivSum (p ^ i) : ℤ) = (if Even i then 1 else 0) := by
      apply ind_two
      · rw [sqDS_zero p hp]; norm_num
      · rw [sqDS_one p hp, rho_prime p hp2 hp5, hm1]; norm_num
      · intro j hj
        rw [sqDS_step p hp j, rho_prime_pow (p := p) hp2 hp5 (j+1), hm1]
        norm_num
        simp only [even_add_two]
        exact hj
    have hfc : ∀ i : ℕ, GoldenStep5.fibreCount (p ^ i) = (if Even i then 1 else 0) := by
      apply ind_two
      · rw [fc_zero p hp]; norm_num
      · rw [fc_one p hp, hm1]; norm_num
      · intro j hj
        rw [fibreCount_step p hp j, hm1]
        have h2 : (-1 : ℤ) ^ (j + 2) = -((-1) ^ (j + 1)) := by rw [pow_succ]; ring
        simp only [even_add_two]
        rw [hj, h2]; ring
    intro i
    rw [hsq i, hfc i]

theorem local_prime_pow (p : ℕ) (hp : p.Prime) (i : ℕ) (hi : 1 ≤ i) :
    (Fibre.squareDivSum (p ^ i) : ℤ) = GoldenStep5.fibreCount (p ^ i) := by
  rcases eq_or_ne p 2 with h2 | hp2
  · rw [h2, local_two_sqDS i, local_two_fc i]
  rcases eq_or_ne p 5 with h5 | hp5
  · rw [h5, local_five_sqDS i, local_five_fc i]
  · exact local_other p hp hp2 hp5 i

noncomputable def rhoZ : ArithmeticFunction ℤ :=
  ⟨fun n => (Fibre.rho n : ℤ), by simp [rho_zero]⟩

noncomputable def sqZ : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else if IsSquare n then 1 else 0, by simp⟩

noncomputable def chi5Z : ArithmeticFunction ℤ :=
  ⟨GoldenStep5.chi5, by unfold GoldenStep5.chi5; norm_num⟩

lemma rhoZ_mult : rhoZ.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [rhoZ, Fibre.rho_one]
  · intro m n hcop
    change (Fibre.rho (m * n) : ℤ) = (Fibre.rho m : ℤ) * (Fibre.rho n : ℤ)
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · subst hm0
      have hn : n = 1 := (Nat.coprime_zero_left n).mp hcop
      subst hn
      simp [Fibre.rho_one]
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst hm1
      simp [Fibre.rho_one]
    · rw [Fibre.rho_mul hm hn hcop]
      push_cast
      ring

lemma sqZ_mult : sqZ.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · change (if (1:ℕ) = 0 then (0:ℤ) else if IsSquare 1 then 1 else 0) = 1
    norm_num
  · intro m n hcop
    change (if m * n = 0 then (0:ℤ) else if IsSquare (m * n) then 1 else 0)
      = (if m = 0 then 0 else if IsSquare m then 1 else 0)
        * (if n = 0 then 0 else if IsSquare n then 1 else 0)
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · subst hm0
      have hn : n = 1 := (Nat.coprime_zero_left n).mp hcop
      subst hn
      norm_num
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst hm1
      norm_num
    · have hmn : m * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      have hm' : m ≠ 0 := by omega
      have hn' : n ≠ 0 := by omega
      simp only [hmn, hm', hn', if_false]
      by_cases h1 : IsSquare m <;> by_cases h2 : IsSquare n
      · simp [h1, h2, (isSquare_mul_coprime_iff hcop).mpr ⟨h1, h2⟩]
      · simp [h1, h2, mt (isSquare_mul_coprime_iff hcop).mp]
      · simp [h1, h2, mt (isSquare_mul_coprime_iff hcop).mp]
      · simp [h1, h2, mt (isSquare_mul_coprime_iff hcop).mp]

lemma chi5Z_mult : chi5Z.IsMultiplicative := by
  refine ⟨by change GoldenStep5.chi5 1 = 1; exact GoldenStep5.chi5_one, ?_⟩
  intro m n hcop
  change GoldenStep5.chi5 (m * n) = GoldenStep5.chi5 m * GoldenStep5.chi5 n
  rw [GoldenStep5.chi5_mul]

theorem squareDivSum_eq_conv (N : ℕ) :
    (Fibre.squareDivSum N : ℤ) = (rhoZ * sqZ) N := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => rhoZ i * sqZ j)]
  rw [Fibre.squareDivSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨hdvd, hN0⟩ := Nat.mem_divisors.mp hu
  obtain ⟨k, hk⟩ := hdvd
  have hu0 : 0 < u := Nat.pos_of_mem_divisors hu
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    exact hN0 hk
  have hdiv : N / u = k := by rw [hk, Nat.mul_div_cancel_left _ hu0]
  have hsqk : sqZ k = (if k = 0 then 0 else if IsSquare k then 1 else 0) := rfl
  have hrhou : rhoZ u = (Fibre.rho u : ℤ) := rfl
  rw [hdiv, hsqk, if_neg hk0, hrhou]
  push_cast
  by_cases h : IsSquare k
  · simp only [if_pos h, mul_one]
  · simp only [if_neg h, mul_zero]

theorem fibreCount_eq_conv (N : ℕ) :
    GoldenStep5.fibreCount N = (ArithmeticFunction.zeta * chi5Z) N := by
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  rfl

/-- **The divisor-sum comparison**: `squareDivSum N = fibreCount N` for `N ≥ 1`. -/
theorem squareDivSum_eq_fibreCount (N : ℕ) (hN : 1 ≤ N) :
    (Fibre.squareDivSum N : ℤ) = GoldenStep5.fibreCount N := by
  have hmult1 : (rhoZ * sqZ).IsMultiplicative := rhoZ_mult.mul sqZ_mult
  have hzeta : (ArithmeticFunction.zeta : ArithmeticFunction ℤ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  have hmult2 : (ArithmeticFunction.zeta * chi5Z).IsMultiplicative := hzeta.mul chi5Z_mult
  have heq : rhoZ * sqZ = ArithmeticFunction.zeta * chi5Z := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmult1 _ hmult2]
    intro p i hp
    rcases Nat.eq_zero_or_pos i with hi0 | hi
    · subst hi0
      rw [pow_zero, hmult1.map_one, hmult2.map_one]
    · calc (rhoZ * sqZ) (p ^ i) = (Fibre.squareDivSum (p ^ i) : ℤ) := (squareDivSum_eq_conv _).symm
        _ = GoldenStep5.fibreCount (p ^ i) := local_prime_pow p hp i hi
        _ = (ArithmeticFunction.zeta * chi5Z) (p ^ i) := fibreCount_eq_conv _
  rw [fibreCount_eq_conv, ← heq, squareDivSum_eq_conv]

/-- The integer form of the fibre identity (12.6) for `N ≥ 1`. -/
theorem card_fibre_eq (N : ℕ) (hN : 1 ≤ N) :
    Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (N : ℤ)} = Fibre.squareDivSum N := by
  rw [Nat.card_congr (Fibre.fibreEquivTriple N), Nat.card_congr (Fibre.tripleEquivData N)]
  exact Fibre.card_tripleData_eq N hN

theorem card_fibre_eq_fibreCount (N : ℕ) (hN : 1 ≤ N) :
    (Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (N : ℤ)} : ℤ)
      = GoldenStep5.fibreCount N := by
  rw [card_fibre_eq N hN]
  exact squareDivSum_eq_fibreCount N hN

/-- The fibre at `N = 0` is empty. -/
theorem card_fibre_zero :
    Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (0 : ℤ)} = 0 := by
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨d, hd, hN⟩ => ?_⟩
  have hpos := PhiOrbit.Fund.Nform_pos hd
  rw [hN] at hpos
  omega

theorem fibreCount_zero : GoldenStep5.fibreCount 0 = 0 := by
  simp [GoldenStep5.fibreCount]

/-! ======================== from Unconditional.lean ======================== -/


/-- **The fibre identity (12.6) of the paper, unconditional**:
`#{d ∈ D : N(d) = N} = Σ_{e | N} χ₅(e)` for every `N : ℕ`. -/
theorem fibreIdentity : GoldenAmplitude.FibreIdentity := by
  rw [GoldenAmplitude.fibreIdentity_iff_int]
  intro N
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [fibreCount_zero]
    have h0 : Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
        GoldenAmplitude.Nform d = ((0 : ℕ) : ℤ)} = 0 := card_fibre_zero
    rw [h0]
    simp
  · exact_mod_cast card_fibre_eq_fibreCount N hN

/-- **The headline theorem** (`kk-phi-lean.md` §4; `kk-rphi-cone-sums.md` Theorem 5 at
`r = φ`), with **no hypothesis**: `2 Φ(T)/T → a_η(φ)`. -/
theorem amplitude_phi_Phi_unconditional :
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) :=
  GoldenAmplitude.amplitude_phi_Phi fibreIdentity

theorem Phi_div_tendsto_aEtaPhi_unconditional :
    Tendsto (fun T : ℝ => GoldenAmplitude.Phi T / T) atTop
      (𝓝 (GoldenAmplitude.aEtaPhi / 2)) :=
  GoldenAmplitude.Phi_div_tendsto_aEtaPhi fibreIdentity

theorem amplitude_phi_Phi_re_unconditional :
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        ((riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5))) :=
  GoldenAmplitude.amplitude_phi_Phi_re fibreIdentity

theorem orbitZ_eq_zetaL_unconditional :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 :=
  GoldenAmplitude.orbitZ_eq_zetaL fibreIdentity

theorem orbitZ_eq_re_unconditional :
    GoldenAmplitude.orbitZ = (riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5 :=
  GoldenAmplitude.orbitZ_eq_re fibreIdentity

theorem step4_closed_paper_unconditional :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) *
          (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀ :=
  GoldenAmplitude.step4_closed_paper fibreIdentity

theorem Ssum_asymptotic_zetaL_unconditional :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |GoldenAmplitude.Ssum k - (Real.pi ^ 6 / 945 +
        GoldenAmplitude.aEtaCoeff * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) *
          GoldenAmplitude.Tcoef k)| ≤ C :=
  GoldenAmplitude.Ssum_asymptotic_zetaL fibreIdentity

/-- **Summary**: every form of the `r = φ` amplitude theorem proved in
`AmplitudePhi.lean`, now with no hypothesis. -/
theorem amplitude_summary_unconditional :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) *
          (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀) ∧
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |GoldenAmplitude.Ssum k - (Real.pi ^ 6 / 945 + GoldenAmplitude.aEtaPhi *
        GoldenAmplitude.Tcoef k)| ≤ C) :=
  GoldenAmplitude.amplitude_summary fibreIdentity

#print axioms fibreIdentity
#print axioms amplitude_phi_Phi_unconditional
#print axioms Phi_div_tendsto_aEtaPhi_unconditional
#print axioms amplitude_phi_Phi_re_unconditional
#print axioms orbitZ_eq_zetaL_unconditional
#print axioms orbitZ_eq_re_unconditional
#print axioms step4_closed_paper_unconditional
#print axioms Ssum_asymptotic_zetaL_unconditional
#print axioms amplitude_summary_unconditional


end FibreLocal
