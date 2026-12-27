/-
  Paper B, Theorem 5.1 (rank-1 even lattices) — the root-set counting that
  underlies the order formula for `Q = {u mod N : u² ≡ 1 (mod 2N)}`.

  Formalised:
  * `RootSet n = {x : ZMod n // x^2 = 1}` and `zmod_sq_eq_one_iff_modEq`:
    `(r : ZMod n)^2 = 1 ↔ r^2 ≡ 1 [MOD n]`;
  * `odd_prime_pow_sq_eq_one`: for an odd prime `p` and `a ≥ 1` the solutions of
    `x² ≡ 1 (mod p^a)` are `±1`, and `rootSet_odd_prime_pow_card`:
    `#RootSet (p^a) = 2`;
  * `two_pow_sq_eq_one`: for `e ≥ 2` every solution of `x² ≡ 1 (mod 2^e)` is one
    of `1, -1, 2^(e-1)+1, 2^(e-1)-1`, and `rootSet_two_pow_card_ge_three`:
    `#RootSet (2^e) = 4` for `e ≥ 3` (the four roots being distinct).

  Not formalised here: the isometry group `Q` of `⟨N⟩` and its order as a
  function of `N`, the image order of `O(⟨N⟩) = {±1}`, and the surjectivity
  criterion and first failures of Theorem 5.1.
-/
import Mathlib

namespace PaperB

/-! ## Roots of `1` in `ZMod n` -/

/-- The set of solutions of `x² = 1` in `ZMod n`. -/
abbrev RootSet (n : ℕ) [NeZero n] : Type := {x : ZMod n // x ^ 2 = 1}

instance (n : ℕ) [NeZero n] : Fintype (RootSet n) := by
  unfold RootSet; infer_instance

lemma zmod_sq_eq_one_iff_modEq {n r : ℕ} :
    (r : ZMod n) ^ 2 = 1 ↔ r ^ 2 ≡ 1 [MOD n] := by
  constructor
  · intro h
    have h' : ((r ^ 2 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      simpa [Nat.cast_pow] using h
    exact (ZMod.natCast_eq_natCast_iff (r ^ 2) 1 n).mp h'
  · intro h
    have h' : ((r ^ 2 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff (r ^ 2) 1 n).mpr h
    simpa [Nat.cast_pow] using h'

lemma odd_prime_pow_sq_eq_one {p a r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (hr : r < p ^ a) (h : r ^ 2 ≡ 1 [MOD p ^ a]) :
    r = 1 ∨ r = p ^ a - 1 := by
  have hpa1 : 1 < p ^ a := by
    have hle : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp.pos ha
    have hp2' : 2 ≤ p := hp.two_le
    exact lt_of_lt_of_le (by norm_num : 1 < 2) (le_trans hp2' hle)
  have hr0 : r ≠ 0 := by
    intro h0
    subst r
    have h' : 0 ^ 2 ≡ 1 [MOD p ^ a] := h
    rw [Nat.ModEq] at h'
    simp only [zero_pow two_ne_zero, Nat.zero_mod] at h'
    have h1 : 1 % (p ^ a) = 1 := Nat.mod_eq_of_lt hpa1
    rw [h1] at h'
    omega
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
  have hsub : r ^ 2 - 1 = (r - 1) * (r + 1) := by
    have hsq : r ^ 2 - 1 ^ 2 = (r + 1) * (r - 1) := sq_tsub_sq r 1
    simpa [mul_comm] using hsq
  have hdvd : p ^ a ∣ (r - 1) * (r + 1) := by
    have hle : 1 ≤ r ^ 2 := by nlinarith
    have : p ^ a ∣ r ^ 2 - 1 := by
      have := h.symm.dvd'
      simpa using this
    rwa [hsub] at this
  by_cases hp1 : p ∣ r - 1
  · left
    have hp2' : ¬ p ∣ r + 1 := by
      intro hdiv
      have hd2 : p ∣ (r + 1) - (r - 1) := Nat.dvd_sub hdiv hp1
      have h2 : (r + 1) - (r - 1) = 2 := by omega
      rw [h2] at hd2
      have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2
      exact hp2 hpeq
    have hcop : Nat.Coprime (p ^ a) (r + 1) := by
      rw [Nat.coprime_comm]
      exact hp.coprime_pow_of_not_dvd hp2'
    have hdiv : p ^ a ∣ r - 1 := hcop.dvd_of_dvd_mul_right hdvd
    have hlt : r - 1 < p ^ a := by omega
    have hzero : r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hlt
    omega
  · right
    have hcop : Nat.Coprime (p ^ a) (r - 1) := by
      rw [Nat.coprime_comm]
      exact hp.coprime_pow_of_not_dvd hp1
    have hdiv : p ^ a ∣ r + 1 := hcop.dvd_of_dvd_mul_left hdvd
    have hle : r + 1 ≤ p ^ a := by omega
    have hpos : 0 < r + 1 := by omega
    have hge : p ^ a ≤ r + 1 := Nat.le_of_dvd hpos hdiv
    have heq : r + 1 = p ^ a := le_antisymm hle hge
    omega

lemma two_pow_sq_eq_one {e r : ℕ} (he : 2 ≤ e) (hr : r < 2 ^ e)
    (h : r ^ 2 ≡ 1 [MOD 2 ^ e]) :
    r = 1 ∨ r = 2 ^ e - 1 ∨ r = 2 ^ (e - 1) + 1 ∨ r = 2 ^ (e - 1) - 1 := by
  have hmod2 : r ^ 2 ≡ 1 [MOD 2] :=
    Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega : e ≠ 0)) h
  have hrodd : Odd r := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    rw [even_iff_two_dvd] at hev
    have hdiv2 : 2 ∣ r ^ 2 := by
      rcases hev with ⟨k, rfl⟩
      exact ⟨2 * k ^ 2, by ring⟩
    have h0 : r ^ 2 % 2 = 0 := Nat.mod_eq_zero_of_dvd hdiv2
    have h1 : r ^ 2 % 2 = 1 := by simpa [Nat.ModEq] using hmod2
    omega
  rcases hrodd with ⟨k, rfl⟩
  have hk : k < 2 ^ (e - 1) := by
    have hr' : 2 * k + 1 < 2 ^ e := by simpa [two_mul] using hr
    have hpow : 2 ^ e = 2 * 2 ^ (e - 1) := by
      nth_rewrite 1 [show e = (e - 1) + 1 by omega]
      rw [pow_succ]
      ring
    omega
  have hdiv : 2 ^ e ∣ (2 * k + 1) ^ 2 - 1 := by
    have hle : 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
    have := h.symm.dvd'
    simpa using this
  have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [hsq, Nat.add_sub_cancel] at hdiv
  have h4 : 2 ^ e = 4 * 2 ^ (e - 2) := by
    have he' : e = (e - 2) + 2 := by omega
    nth_rewrite 1 [he']
    rw [pow_add]
    ring
  rw [h4] at hdiv
  have hdivk : 2 ^ (e - 2) ∣ k * (k + 1) :=
    Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) hdiv
  have hcop : Nat.Coprime k (k + 1) := by
    simpa using (Nat.coprime_self_add_right (m := k) (n := 1))
  have hpow2 : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
    nth_rewrite 1 [show e - 1 = (e - 2) + 1 by omega]
    rw [pow_succ]
    ring
  have hdpos : 0 < 2 ^ (e - 2) := pow_pos (by norm_num) _
  by_cases hk0 : 2 ^ (e - 2) ∣ k
  · have hq2 : ∃ q < 2, k = 2 ^ (e - 2) * q := by
      rcases hk0 with ⟨q, rfl⟩
      refine ⟨q, ?_, rfl⟩
      nlinarith
    rcases hq2 with ⟨q, hq, hkq⟩
    interval_cases q
    · left
      rw [hkq]
      simp
    · right; right; left
      rw [hkq]
      omega
  · have he3 : 3 ≤ e := by
      by_contra hlt
      have he2 : e = 2 := by omega
      subst e
      apply hk0
      simp
    have hpp : IsPrimePow (2 ^ (e - 2)) := by
      rw [isPrimePow_nat_iff]
      exact ⟨2, e - 2, Nat.prime_two, by omega, rfl⟩
    have hor := (hcop.isPrimePow_dvd_mul hpp).mp hdivk
    rcases hor with hd | hd
    · exact absurd hd hk0
    · have hq2 : ∃ q, 1 ≤ q ∧ q ≤ 2 ∧ k + 1 = 2 ^ (e - 2) * q := by
        rcases hd with ⟨q, hq⟩
        refine ⟨q, ?_, ?_, hq⟩
        · by_contra hq0
          have hqeq : q = 0 := by omega
          rw [hqeq] at hq
          simp at hq
        · have hk1le : k + 1 ≤ 2 ^ (e - 1) := by omega
          nlinarith
      rcases hq2 with ⟨q, hq1, hq2, hkq⟩
      interval_cases q
      · right; right; right
        omega
      · right; left
        omega


/-! ## Counting roots modulo prime powers -/

lemma natCast_pred_eq_neg_one (n : ℕ) [NeZero n] :
    ((n - 1 : ℕ) : ZMod n) = -1 := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Nat.cast_sub hn]
  simp

lemma zmod_natCast_inj_of_lt {n a b : ℕ} [NeZero n] (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hm : a ≡ b [MOD n] := (ZMod.natCast_eq_natCast_iff a b n).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hm ha hb

/-- The element `1` of `RootSet n`. -/
def rootOne (n : ℕ) [NeZero n] : RootSet n := ⟨1, by simp⟩

/-- The element `-1` of `RootSet n`. -/
def rootNegOne (n : ℕ) [NeZero n] : RootSet n := ⟨-1, by simp⟩

/-- `r` as an element of `RootSet n`, given `r < n` and `r² ≡ 1 (mod n)`. -/
def rootOfNat (n r : ℕ) [NeZero n] (hr : r < n) (h : r ^ 2 ≡ 1 [MOD n]) : RootSet n :=
  ⟨(r : ZMod n), by
    rw [zmod_sq_eq_one_iff_modEq]
    exact h⟩

lemma rootOfNat_ne_of_ne {n r s : ℕ} [NeZero n] (hr : r < n) (hs : s < n)
    (h1 : r ^ 2 ≡ 1 [MOD n]) (h2 : s ^ 2 ≡ 1 [MOD n]) (hne : r ≠ s) :
    rootOfNat n r hr h1 ≠ rootOfNat n s hs h2 := by
  intro heq
  apply hne
  apply zmod_natCast_inj_of_lt hr hs
  exact congrArg Subtype.val heq

lemma rootOne_ne_rootNegOne {n : ℕ} [NeZero n] (hn : 2 < n) :
    rootOne n ≠ rootNegOne n := by
  intro h
  have hval : (1 : ZMod n) = -1 := congrArg Subtype.val h
  have hsum := congrArg (fun z : ZMod n => z + 1) hval
  have htwo : (2 : ZMod n) = 0 := by
    calc (2 : ZMod n) = 1 + 1 := by norm_num
      _ = 0 := by simpa using hsum
  have hm : 2 ≡ 0 [MOD n] := by
    have htwo' : ((2 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by simpa using htwo
    exact (ZMod.natCast_eq_natCast_iff 2 0 n).mp htwo'
  have hdvd : n ∣ 2 := by
    have := hm.symm.dvd'
    simpa using this
  have hle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

lemma rootSet_odd_prime_pow_card {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    [NeZero (p ^ a)] : Fintype.card (RootSet (p ^ a)) = 2 := by
  have hpa2 : 2 < p ^ a := by
    have hle : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp.pos ha
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    exact lt_of_lt_of_le (by norm_num : 2 < 3) (le_trans hp3 hle)
  let z1 := rootOne (p ^ a)
  let zm := rootNegOne (p ^ a)
  have hset : (Finset.univ : Finset (RootSet (p ^ a))) = {z1, zm} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hxmod : x.1.val ^ 2 ≡ 1 [MOD p ^ a] := by
      apply (zmod_sq_eq_one_iff_modEq).mp
      have hx := ZMod.natCast_zmod_val x.1
      rw [hx]
      exact x.2
    have hxlt : x.1.val < p ^ a := ZMod.val_lt x.1
    rcases odd_prime_pow_sq_eq_one hp hp2 ha hxlt hxmod with h1 | h2
    · left
      apply Subtype.ext
      have hx := ZMod.natCast_zmod_val x.1
      rw [← hx, h1]
      simp [z1, rootOne]
    · right
      apply Subtype.ext
      have hx := ZMod.natCast_zmod_val x.1
      rw [← hx, h2, natCast_pred_eq_neg_one]
      simp [zm, rootNegOne]
  rw [← Finset.card_univ, hset, Finset.card_pair (rootOne_ne_rootNegOne hpa2)]

lemma two_pow_mul_eq_zero (e : ℕ) (he : 2 ≤ e) :
    (2 : ZMod (2 ^ e)) * ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) = 0 := by
  have hcast : (2 : ZMod (2 ^ e)) * ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) =
      (((2 * 2 ^ (e - 1) : ℕ)) : ZMod (2 ^ e)) := by
    push_cast
    ring
  rw [hcast, ZMod.natCast_eq_zero_iff]
  have h : 2 * 2 ^ (e - 1) = 2 ^ e := by
    nth_rewrite 2 [show e = (e - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [h]

lemma two_pow_half_sq_eq_zero (e : ℕ) (he : 3 ≤ e) :
    ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) ^ 2 = 0 := by
  rw [← Nat.cast_pow]
  rw [ZMod.natCast_eq_zero_iff]
  rw [← pow_mul]
  exact pow_dvd_pow 2 (by omega)

lemma rootSet_two_pow_card_ge_three {e : ℕ} (he : 3 ≤ e) [NeZero (2 ^ e)] :
    Fintype.card (RootSet (2 ^ e)) = 4 := by
  have he2 : 2 ≤ e := by omega
  have hn : 1 < 2 ^ e := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) he
    norm_num at this ⊢
    omega
  have hhalf_lt : 2 ^ (e - 1) < 2 ^ e := by
    have hpow : 2 ^ e = 2 * 2 ^ (e - 1) := by
      nth_rewrite 1 [show e = (e - 1) + 1 by omega]
      rw [pow_succ]
      ring
    have hpos : 0 < 2 ^ (e - 1) := pow_pos (by norm_num) _
    omega
  have hhalf_ge : 4 ≤ 2 ^ (e - 1) := by
    have hle : 2 ^ 2 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using hle
  have hhalf_pos : 0 < 2 ^ (e - 1) := pow_pos (by norm_num) _
  have hpow2 : 2 ^ e = 2 * 2 ^ (e - 1) := by
    nth_rewrite 1 [show e = (e - 1) + 1 by omega]
    rw [pow_succ]
    ring
  let z1 := rootOfNat (2 ^ e) 1 (by omega) (by
    rw [← zmod_sq_eq_one_iff_modEq]
    simp)
  let ztop := rootOfNat (2 ^ e) (2 ^ e - 1) (by omega) (by
    rw [← zmod_sq_eq_one_iff_modEq]
    rw [natCast_pred_eq_neg_one]
    ring)
  let zplus := rootOfNat (2 ^ e) (2 ^ (e - 1) + 1) (by omega) (by
    rw [← zmod_sq_eq_one_iff_modEq]
    have hcast : ((2 ^ (e - 1) + 1 : ℕ) : ZMod (2 ^ e)) =
        ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) + 1 := by norm_num [Nat.cast_add]
    rw [hcast]
    have hsq := two_pow_half_sq_eq_zero e he
    have hlin : 2 * ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) = 0 := by
      simpa [mul_comm] using two_pow_mul_eq_zero e he2
    calc (((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) + 1) ^ 2
        = ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) ^ 2
            + 2 * ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) + 1 := by ring
      _ = 1 := by rw [hsq, hlin]; ring)
  let zminus := rootOfNat (2 ^ e) (2 ^ (e - 1) - 1) (by omega) (by
    rw [← zmod_sq_eq_one_iff_modEq]
    have hcast : ((2 ^ (e - 1) - 1 : ℕ) : ZMod (2 ^ e)) =
        ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (e - 1))]
      norm_num
    rw [hcast]
    have hsq := two_pow_half_sq_eq_zero e he
    have hlin : 2 * ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) = 0 := by
      simpa [mul_comm] using two_pow_mul_eq_zero e he2
    calc (((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) - 1) ^ 2
        = ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) ^ 2
            - 2 * ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) + 1 := by ring
      _ = 1 := by rw [hsq, hlin]; ring)
  have hset : (Finset.univ : Finset (RootSet (2 ^ e))) = {z1, ztop, zplus, zminus} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hxmod : x.1.val ^ 2 ≡ 1 [MOD 2 ^ e] := by
      apply (zmod_sq_eq_one_iff_modEq).mp
      have hx := ZMod.natCast_zmod_val x.1
      rw [hx]
      exact x.2
    have hxlt : x.1.val < 2 ^ e := ZMod.val_lt x.1
    rcases two_pow_sq_eq_one he2 hxlt hxmod with h1 | h2 | h3 | h4
    · left
      apply Subtype.ext
      have hx := ZMod.natCast_zmod_val x.1
      rw [← hx, h1]
      simp [z1, rootOfNat]
    · right; left
      apply Subtype.ext
      have hx := ZMod.natCast_zmod_val x.1
      rw [← hx, h2]
      rfl
    · right; right; left
      apply Subtype.ext
      have hx := ZMod.natCast_zmod_val x.1
      rw [← hx, h3]
      rfl
    · right; right; right
      apply Subtype.ext
      have hx := ZMod.natCast_zmod_val x.1
      rw [← hx, h4]
      rfl
  have h12 : z1 ≠ ztop := by
    apply rootOfNat_ne_of_ne (by omega) (by omega) _ _ (by omega)
  have h13 : z1 ≠ zplus := by
    apply rootOfNat_ne_of_ne (by omega) (by omega) _ _ (by omega)
  have h14 : z1 ≠ zminus := by
    apply rootOfNat_ne_of_ne (by omega) (by omega) _ _ (by omega)
  have h23 : ztop ≠ zplus := by
    apply rootOfNat_ne_of_ne (by omega) (by omega) _ _ (by omega)
  have h24 : ztop ≠ zminus := by
    apply rootOfNat_ne_of_ne (by omega) (by omega) _ _ (by omega)
  have h34 : zplus ≠ zminus := by
    apply rootOfNat_ne_of_ne (by omega) (by omega) _ _ (by omega)
  rw [← Finset.card_univ, hset]
  exact (Finset.card_eq_four).mpr ⟨z1, ztop, zplus, zminus, h12, h13, h14, h23, h24, h34, rfl⟩

end PaperB

/-! ## Axiom audit -/

#print axioms PaperB.zmod_sq_eq_one_iff_modEq
#print axioms PaperB.odd_prime_pow_sq_eq_one
#print axioms PaperB.two_pow_sq_eq_one
#print axioms PaperB.rootSet_odd_prime_pow_card
#print axioms PaperB.rootSet_two_pow_card_ge_three
#print axioms PaperB.rootOne_ne_rootNegOne
