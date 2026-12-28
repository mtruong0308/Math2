/-
  Paper B, Theorem 5.1 (rank-one even lattices ⟨N⟩).

  This file is a self-contained formalisation (importing Mathlib only) of
  Theorem 5.1 of "Splitting the Aut-lift for even lattices".

  Model.  The rank-one lattice `L = ⟨N⟩` is modelled concretely as `ℤ` with
  bilinear form `b(x,y) = N x y`; its dual is `L^∨ = {x ∈ ℚ : N x ∈ ℤ}`, and
  its discriminant group is `A_L = L^∨/ℤ`.  The additive isomorphism
  `discEquiv : A_L ≃+ ZMod N` and the compatibility `qL_eq_qN_discEquiv`
  identify `(A_L, q_L)` with `(ZMod N, qN)` where `qN(x) = x²/(2N) mod 1`.

  Formalised clauses of Theorem 5.1:
  * `discEquiv`, `qL_eq_qN_discEquiv` — `A_L ≅ ℤ/N` as finite quadratic forms;
  * `QUnits`, `QAutEquivQUnits` — `Q = {u ∈ (ℤ/N)^× : u² ≡ 1 (mod 2N)}`;
  * `OL_eq_zero_or_negI`, `OL_card`, `range_piRank1_ncard` — `O(⟨N⟩) = {±1}`
    and the image of `O(⟨N⟩)` in `Q` has order 1 for `N = 2` and 2 for `N > 2`;
  * `rank1_Q_card` — for `N = 2^a r` with `r` odd and `a ≥ 1`,
    `|Q| = 2^{ω(r)}` if `a = 1`, and `2^{ω(r)+1}` if `a ≥ 2`;
  * `rank1_pi_surjective_iff`, `rank1_pi_surjective_iff_card`,
    `rank1_section_unique` — `π` is surjective (and then the section is unique)
    iff `|Q| ≤ 2`;
  * `rank1_first_failures` — for even `0 < N ≤ 30`, `π` is not surjective iff
    `N ∈ {12,20,24,28,30}`, and for these `N` one has `|Q| = 4` and image of
    index 2; `rank1_surjective_of_lt_twelve` records minimality.

  No clause of Theorem 5.1 is omitted.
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


/-! ## Small 2-power cases -/

lemma rootSet_two_card : Fintype.card (RootSet 2) = 1 := by
  have hset : (Finset.univ : Finset (RootSet 2)) = {rootOne 2} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    have hv : x.1.val = 1 := by
      have hlt := ZMod.val_lt x.1
      have hne0 : x.1.val ≠ 0 := by
        intro h0
        have hx0 : x.1 = 0 := by
          rw [← ZMod.natCast_zmod_val x.1, h0]
          simp
        have hsq := x.2
        rw [hx0] at hsq
        have h01 : (0 : ZMod 2) ^ 2 = 0 := by norm_num
        rw [h01] at hsq
        exact zero_ne_one hsq
      omega
    apply Subtype.ext
    rw [← ZMod.natCast_zmod_val x.1, hv]
    simp [rootOne]
  rw [← Finset.card_univ, hset, Finset.card_singleton]

lemma rootSet_four_card : Fintype.card (RootSet 4) = 2 := by
  have hset : (Finset.univ : Finset (RootSet 4)) = {rootOne 4, rootNegOne 4} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hxmod : x.1.val ^ 2 ≡ 1 [MOD 4] := by
      apply (zmod_sq_eq_one_iff_modEq).mp
      have hx := ZMod.natCast_zmod_val x.1
      rw [hx]
      exact x.2
    have hxlt : x.1.val < 4 := ZMod.val_lt x.1
    have hcases := two_pow_sq_eq_one (e := 2) (r := x.1.val) (by norm_num) hxlt hxmod
    have hval : x.1.val = 1 ∨ x.1.val = 3 := by
      rcases hcases with h | h | h | h <;> omega
    rcases hval with h | h
    · left
      apply Subtype.ext
      rw [← ZMod.natCast_zmod_val x.1, h]
      simp [rootOne]
    · right
      apply Subtype.ext
      rw [← ZMod.natCast_zmod_val x.1, h]
      have hpred : ((4 - 1 : ℕ) : ZMod 4) = -1 := natCast_pred_eq_neg_one 4
      simpa [rootNegOne] using hpred
  have hne : rootOne 4 ≠ rootNegOne 4 := rootOne_ne_rootNegOne (by norm_num)
  rw [← Finset.card_univ, hset, Finset.card_pair hne]

/-! ## Multiplicativity of the root set under coprime products -/

noncomputable def rootSetMulEquiv (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    RootSet (m * n) ≃ RootSet m × RootSet n := by
  haveI : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let e := ZMod.chineseRemainder h
  refine
    { toFun := fun x =>
        (⟨(e x.1).1, ?_⟩, ⟨(e x.1).2, ?_⟩)
      invFun := fun y =>
        ⟨e.symm (y.1.1, y.2.1), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hsq : (e x.1).1 ^ 2 = 1 := by
      have h := congrArg (fun z => (e z).1) x.2
      simpa [map_pow] using h
    exact hsq
  · have hsq : (e x.1).2 ^ 2 = 1 := by
      have h := congrArg (fun z => (e z).2) x.2
      simpa [map_pow] using h
    exact hsq
  · apply e.injective
    rw [map_pow, e.apply_symm_apply, map_one]
    ext <;> simp [y.1.2, y.2.2]
  · intro x
    apply Subtype.ext
    simp [e]
  · intro y
    ext <;> simp [e]

lemma rootSet_mul_card (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    Fintype.card (RootSet (m * n)) =
      Fintype.card (RootSet m) * Fintype.card (RootSet n) := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [Fintype.card_congr (rootSetMulEquiv m n h), Fintype.card_prod]

/-! ## Product formula over prime powers -/

noncomputable def rootSetEquivPi (n : ℕ) [NeZero n] :
    RootSet n ≃
      ∀ p : n.primeFactors,
        @RootSet (p.1 ^ n.factorization p.1)
          ⟨pow_ne_zero _ (Nat.Prime.ne_zero (Nat.prime_of_mem_primeFactors p.2))⟩ := by
  let e := ZMod.equivPi n (NeZero.ne n)
  refine
    { toFun := fun x p => ⟨(e x.1) p, ?_⟩
      invFun := fun y => ⟨e.symm (fun p => (y p).1), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := congrArg (fun z => (e z) p) x.2
    simpa [map_pow] using h
  · apply e.injective
    rw [map_pow, e.apply_symm_apply, map_one]
    funext p
    exact (y p).2
  · intro x
    apply Subtype.ext
    simp
  · intro y
    funext p
    apply Subtype.ext
    simp

lemma rootSet_card_eq_prod (n : ℕ) [NeZero n] :
    Fintype.card (RootSet n) =
      ∏ p : n.primeFactors,
        Fintype.card (@RootSet (p.1 ^ n.factorization p.1)
          ⟨pow_ne_zero _ (Nat.Prime.ne_zero (Nat.prime_of_mem_primeFactors p.2))⟩) := by
  rw [Fintype.card_congr (rootSetEquivPi n)]
  rw [Fintype.card_pi]

lemma rootSet_odd_card {r : ℕ} (_hr : Odd r) [NeZero r] :
    Fintype.card (RootSet r) = 2 ^ r.primeFactors.card := by
  rw [rootSet_card_eq_prod]
  have hconst : ∀ p : r.primeFactors,
      Fintype.card (@RootSet (p.1 ^ r.factorization p.1)
        ⟨pow_ne_zero _ (Nat.Prime.ne_zero (Nat.prime_of_mem_primeFactors p.2))⟩) = 2 := by
    intro p
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hdvd : p.1 ∣ r := (Nat.mem_primeFactors.mp p.2).2.1
    have hp2 : p.1 ≠ 2 := by
      intro hp2
      rw [hp2] at hdvd
      exact _hr.not_two_dvd_nat hdvd
    have hpos : 0 < r.factorization p.1 :=
      hp.factorization_pos_of_dvd (NeZero.ne r) hdvd
    haveI : NeZero (p.1 ^ r.factorization p.1) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact rootSet_odd_prime_pow_card hp hp2 hpos
  simp only [hconst]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]


/-! ## The solution set `{u ∈ ZMod N : u² ≡ 1 (mod 2N)}` -/

/-- For even `N`, the set of residues `u mod N` satisfying `u² ≡ 1 (mod 2N)`.
This is the explicit form of `Q = Aut(A_L, q_L)` for `L = ⟨N⟩` in Theorem 5.1. -/
def Qset (N : ℕ) [NeZero N] : Type :=
  {u : ZMod N // u.val ^ 2 ≡ 1 [MOD 2 * N]}

instance (N : ℕ) [NeZero N] : Fintype (Qset N) := by
  unfold Qset
  infer_instance

lemma zmod_castHom_val {m n : ℕ} [NeZero m] [NeZero n] (h : n ∣ m) (x : ZMod m) :
    (ZMod.castHom h (ZMod n) x).val = x.val % n := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

lemma natCast_N_sq_eq_zero {N : ℕ} [NeZero N] (hN : Even N) :
    ((N : ZMod (2 * N))) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  rw [even_iff_two_dvd] at hN
  obtain ⟨k, rfl⟩ := hN
  refine ⟨k, ?_⟩
  ring

lemma add_N_sq_modEq {N u : ℕ} [NeZero N] (hN : Even N) (hu : u ^ 2 ≡ 1 [MOD 2 * N]) :
    (u + N) ^ 2 ≡ 1 [MOD 2 * N] := by
  apply (zmod_sq_eq_one_iff_modEq).mp
  have hu' : ((u : ZMod (2 * N))) ^ 2 = 1 := (zmod_sq_eq_one_iff_modEq).mpr hu
  have hcast : ((u + N : ℕ) : ZMod (2 * N)) = (u : ZMod (2 * N)) + (N : ZMod (2 * N)) := by
    push_cast; ring
  rw [hcast]
  calc ((u : ZMod (2 * N)) + (N : ZMod (2 * N))) ^ 2
      = (u : ZMod (2 * N)) ^ 2 + 2 * (u : ZMod (2 * N)) * (N : ZMod (2 * N))
          + (N : ZMod (2 * N)) ^ 2 := by ring
    _ = 1 := by
      have h2 : 2 * (u : ZMod (2 * N)) * (N : ZMod (2 * N)) = 0 := by
        calc 2 * (u : ZMod (2 * N)) * (N : ZMod (2 * N))
            = (u : ZMod (2 * N)) * ((2 * N : ℕ) : ZMod (2 * N)) := by push_cast; ring
          _ = 0 := by rw [ZMod.natCast_self]; ring
      rw [hu', h2, natCast_N_sq_eq_zero hN]; ring

lemma root_mod_N {N r : ℕ} [NeZero N] (hN : Even N) (hr : r < 2 * N)
    (h : r ^ 2 ≡ 1 [MOD 2 * N]) : (r % N) ^ 2 ≡ 1 [MOD 2 * N] := by
  by_cases hrN : r < N
  · rw [Nat.mod_eq_of_lt hrN]; exact h
  · have hge : N ≤ r := le_of_not_gt hrN
    have hmod : r % N = r - N := by
      rw [Nat.mod_eq_sub_mod hge]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    apply (zmod_sq_eq_one_iff_modEq).mp
    have h' : ((r : ZMod (2 * N))) ^ 2 = 1 := (zmod_sq_eq_one_iff_modEq).mpr h
    have hcast : ((r - N : ℕ) : ZMod (2 * N)) = (r : ZMod (2 * N)) - (N : ZMod (2 * N)) := by
      rw [Nat.cast_sub hge]
    rw [hcast]
    calc ((r : ZMod (2 * N)) - (N : ZMod (2 * N))) ^ 2
        = (r : ZMod (2 * N)) ^ 2 - 2 * (r : ZMod (2 * N)) * (N : ZMod (2 * N))
            + (N : ZMod (2 * N)) ^ 2 := by ring
      _ = 1 := by
        have h2 : 2 * (r : ZMod (2 * N)) * (N : ZMod (2 * N)) = 0 := by
          calc 2 * (r : ZMod (2 * N)) * (N : ZMod (2 * N))
              = (r : ZMod (2 * N)) * ((2 * N : ℕ) : ZMod (2 * N)) := by push_cast; ring
            _ = 0 := by rw [ZMod.natCast_self]; ring
        rw [h', h2, natCast_N_sq_eq_zero hN]; ring

/-- The two-to-one map from the roots of `1` modulo `2N` to `Qset N`: each `u`
has the two lifts `u` and `u + N` modulo `2N`. -/
noncomputable def rootSetEquivQsetProd (N : ℕ) [NeZero N] (hN : Even N) :
    RootSet (2 * N) ≃ Qset N × Bool := by
  haveI : NeZero (2 * N) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne N)⟩
  let hdvd : N ∣ 2 * N := dvd_mul_left N 2
  let toQ : RootSet (2 * N) → Qset N := fun x =>
    ⟨ZMod.castHom hdvd (ZMod N) x.1, by
      rw [zmod_castHom_val hdvd]
      have hx2 : (((x.1.val : ℕ) : ZMod (2 * N))) ^ 2 = 1 := by
        rw [ZMod.natCast_zmod_val x.1]
        exact x.2
      exact root_mod_N hN (ZMod.val_lt x.1)
        ((zmod_sq_eq_one_iff_modEq (n := 2 * N) (r := x.1.val)).mp hx2)⟩
  let fromQ : Qset N × Bool → RootSet (2 * N) := fun p =>
    if p.2 then
      ⟨(((p.1).1.val : ℕ) : ZMod (2 * N)), by
        have h : ((((p.1).1.val : ℕ) : ZMod (2 * N))) ^ 2 = 1 :=
          (zmod_sq_eq_one_iff_modEq (n := 2 * N) (r := (p.1).1.val)).mpr (p.1).2
        exact h⟩
    else
      ⟨((((p.1).1.val + N : ℕ)) : ZMod (2 * N)), by
        have h : (((((p.1).1.val + N : ℕ)) : ZMod (2 * N))) ^ 2 = 1 :=
          (zmod_sq_eq_one_iff_modEq (n := 2 * N) (r := (p.1).1.val + N)).mpr
            (add_N_sq_modEq hN (p.1).2)
        exact h⟩
  refine
    { toFun := fun x => (toQ x, decide (x.1.val < N))
      invFun := fromQ
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    by_cases hr : x.1.val < N
    · have hval : (ZMod.castHom hdvd (ZMod N) x.1).val = x.1.val := by
        rw [zmod_castHom_val hdvd]
        exact Nat.mod_eq_of_lt hr
      apply Subtype.ext
      have hdec : decide (x.1.val < N) = true := decide_eq_true hr
      change (fromQ (toQ x, decide (x.1.val < N))).1 = x.1
      dsimp only [fromQ]
      rw [if_pos (by simp [hdec])]
      change (((ZMod.castHom hdvd (ZMod N) x.1).val : ℕ) : ZMod (2 * N)) = x.1
      rw [hval]
      exact ZMod.natCast_zmod_val x.1
    · have hge : N ≤ x.1.val := le_of_not_gt hr
      have hval : (ZMod.castHom hdvd (ZMod N) x.1).val = x.1.val - N := by
        rw [zmod_castHom_val hdvd, Nat.mod_eq_sub_mod hge]
        exact Nat.mod_eq_of_lt (by have := ZMod.val_lt x.1; omega)
      apply Subtype.ext
      have hdec : decide (x.1.val < N) = false := decide_eq_false hr
      change (fromQ (toQ x, decide (x.1.val < N))).1 = x.1
      dsimp only [fromQ]
      rw [if_neg (by simp [hdec])]
      change (((ZMod.castHom hdvd (ZMod N) x.1).val + N : ℕ) : ZMod (2 * N)) = x.1
      rw [hval, show x.1.val - N + N = x.1.val by omega]
      exact ZMod.natCast_zmod_val x.1
  · rintro ⟨u, b⟩
    cases b
    · refine Prod.ext ?_ ?_
      · apply Subtype.ext
        dsimp only [fromQ, toQ, Bool.false_eq_true, if_false]
        change ZMod.castHom hdvd (ZMod N) (((u.1.val + N : ℕ) : ZMod (2 * N))) = u.1
        rw [map_natCast]
        push_cast
        rw [ZMod.natCast_self, add_zero]
        exact ZMod.natCast_zmod_val u.1
      · dsimp only [fromQ, Bool.false_eq_true, if_false]
        have hlt : u.1.val + N < 2 * N := by have := ZMod.val_lt u.1; omega
        have hge : ¬ (u.1.val + N) % (2 * N) < N := by
          rw [Nat.mod_eq_of_lt hlt]; omega
        change decide (((((u.1.val + N : ℕ)) : ZMod (2 * N))).val < N) = false
        rw [ZMod.val_natCast]
        simp [hge]
    · refine Prod.ext ?_ ?_
      · apply Subtype.ext
        dsimp only [fromQ, toQ, if_true]
        change ZMod.castHom hdvd (ZMod N) (((u.1.val : ℕ) : ZMod (2 * N))) = u.1
        rw [map_natCast]
        exact ZMod.natCast_zmod_val u.1
      · dsimp only [fromQ, if_true]
        have hlt : u.1.val < 2 * N := by have := ZMod.val_lt u.1; omega
        have hltN : u.1.val < N := ZMod.val_lt u.1
        have hval : ((((u.1.val : ℕ)) : ZMod (2 * N))).val = u.1.val := by
          rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt hlt
        change decide (((((u.1.val : ℕ)) : ZMod (2 * N))).val < N) = true
        rw [hval]; simp [hltN]

lemma card_rootSet_two_mul (N : ℕ) [NeZero N] (hN : Even N) :
    Fintype.card (RootSet (2 * N)) = 2 * Fintype.card (Qset N) := by
  haveI : NeZero (2 * N) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne N)⟩
  rw [Fintype.card_congr (rootSetEquivQsetProd N hN), Fintype.card_prod, Fintype.card_bool]
  ring


/-- `ℚ/ℤ`. -/
abbrev QZ : Type := AddCircle (1 : ℚ)

/-! ## The rank-one even lattice `⟨N⟩` and its discriminant form -/

/-- The bilinear form `b(x,y) = N x y` of the rank-one lattice `⟨N⟩` on `ℤ`. -/
def bilinRank1 (N : ℕ) (x y : ℤ) : ℤ := N * x * y

/-- The dual lattice `L^∨ = {x ∈ ℚ : N x ∈ ℤ}` of `L = ⟨N⟩`. -/
def dualL (N : ℕ) : AddSubgroup ℚ where
  carrier := {x | ∃ m : ℤ, (N : ℚ) * x = (m : ℚ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [mul_add, hm, hn]
    push_cast
    ring
  neg_mem' := by
    rintro x ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rw [mul_neg, hm]
    push_cast
    ring

/-- The lattice `ℤ` embedded in the ambient space `ℚ`. -/
def intL : AddSubgroup ℚ where
  carrier := {x | ∃ m : ℤ, x = (m : ℚ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m + n, ?_⟩
    push_cast
    ring
  neg_mem' := by
    rintro x ⟨m, rfl⟩
    refine ⟨-m, ?_⟩
    push_cast
    ring

lemma intL_le_dualL (N : ℕ) : intL ≤ dualL N := by
  rintro x ⟨m, rfl⟩
  refine ⟨N * m, ?_⟩
  push_cast
  ring

/-- The subgroup `L ⊂ L^∨`. -/
def intSub (N : ℕ) : AddSubgroup (dualL N) :=
  intL.comap (dualL N).subtype

/-- The discriminant group `A_L = L^∨ / L` of `L = ⟨N⟩`. -/
abbrev AL (N : ℕ) : Type := dualL N ⧸ intSub N

/-- The class in `A_L` of a vector `x ∈ L^∨`. -/
def mkAL (N : ℕ) (x : ℚ) (hx : x ∈ dualL N) : AL N :=
  QuotientAddGroup.mk ⟨x, hx⟩

lemma intSub_iff {N : ℕ} {x : dualL N} : x ∈ intSub N ↔ x.1 ∈ intL := Iff.rfl

/-- The integer coordinate `m` of `x = m / N ∈ L^∨`. -/
noncomputable def dualCoord (N : ℕ) (x : dualL N) : ℤ := Classical.choose x.2

lemma dualCoord_spec (N : ℕ) (x : dualL N) :
    (N : ℚ) * x.1 = (dualCoord N x : ℚ) := Classical.choose_spec x.2

lemma dualCoord_add (N : ℕ) (x y : dualL N) :
    dualCoord N (x + y) = dualCoord N x + dualCoord N y := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add, ← dualCoord_spec N (x + y), ← dualCoord_spec N x, ← dualCoord_spec N y]
  change (N : ℚ) * (x.1 + y.1) = (N : ℚ) * x.1 + (N : ℚ) * y.1
  ring

lemma dualCoord_zero (N : ℕ) : dualCoord N 0 = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, ← dualCoord_spec N 0]
  change (N : ℚ) * (0 : ℚ) = 0
  ring

lemma dualCoord_neg (N : ℕ) (x : dualL N) : dualCoord N (-x) = -dualCoord N x := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_neg, ← dualCoord_spec N (-x), ← dualCoord_spec N x]
  change (N : ℚ) * (-x.1) = -((N : ℚ) * x.1)
  ring

noncomputable def dualCoordHom (N : ℕ) : dualL N →+ ℤ where
  toFun := dualCoord N
  map_zero' := dualCoord_zero N
  map_add' := dualCoord_add N

noncomputable def toZModHom (N : ℕ) : dualL N →+ ZMod N :=
  (Int.castAddHom (ZMod N)).comp (dualCoordHom N)

lemma toZModHom_apply (N : ℕ) (x : dualL N) :
    toZModHom N x = (dualCoord N x : ZMod N) := rfl

lemma toZModHom_eq_zero_iff (N : ℕ) [NeZero N] (x : dualL N) :
    toZModHom N x = 0 ↔ x ∈ intSub N := by
  constructor
  · intro h
    change ((dualCoord N x : ℤ) : ZMod N) = 0 at h
    have hdvd : (N : ℤ) ∣ dualCoord N x :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (dualCoord N x) N).mp h
    obtain ⟨k, hk⟩ := hdvd
    have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    have hxeq : x.1 = (k : ℚ) := by
      have hspec := dualCoord_spec N x
      rw [hk] at hspec
      have hmul : (N : ℚ) * x.1 = (N : ℚ) * (k : ℚ) := by
        rw [hspec]
        push_cast
        ring
      exact mul_left_cancel₀ hNq hmul
    change x.1 ∈ intL
    exact ⟨k, hxeq⟩
  · intro hx
    change x.1 ∈ intL at hx
    obtain ⟨k, hk⟩ := hx
    change ((dualCoord N x : ℤ) : ZMod N) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (dualCoord N x) N).mpr
    have hspec := dualCoord_spec N x
    rw [hk] at hspec
    refine ⟨k, ?_⟩
    have hcast : (dualCoord N x : ℚ) = ((N * k : ℤ) : ℚ) := by
      rw [← hspec]
      push_cast
      ring
    exact_mod_cast hcast

noncomputable def toZMod (N : ℕ) [NeZero N] : AL N →+ ZMod N :=
  QuotientAddGroup.lift (intSub N) (toZModHom N)
    (by
      intro x hx
      exact (toZModHom_eq_zero_iff N x).mpr hx)

lemma toZMod_mk (N : ℕ) [NeZero N] (x : dualL N) :
    toZMod N (QuotientAddGroup.mk x) = toZModHom N x := by
  unfold toZMod
  exact QuotientAddGroup.lift_mk (intSub N) _ x

lemma toZMod_surjective (N : ℕ) [NeZero N] : Function.Surjective (toZMod N) := by
  intro k
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  let x0 : ℚ := (k.val : ℚ) / (N : ℚ)
  have hx0 : x0 ∈ dualL N := by
    refine ⟨(k.val : ℤ), ?_⟩
    change (N : ℚ) * ((k.val : ℚ) / (N : ℚ)) = (k.val : ℚ)
    field_simp [hNq]
  refine ⟨QuotientAddGroup.mk ⟨x0, hx0⟩, ?_⟩
  rw [toZMod_mk]
  change ((dualCoord N ⟨x0, hx0⟩ : ℤ) : ZMod N) = k
  have hcoord : dualCoord N ⟨x0, hx0⟩ = (k.val : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [← dualCoord_spec N ⟨x0, hx0⟩]
    change (N : ℚ) * ((k.val : ℚ) / (N : ℚ)) = ((k.val : ℤ) : ℚ)
    field_simp [hNq]
    push_cast
    ring
  rw [hcoord]
  simpa using ZMod.natCast_zmod_val k

lemma toZMod_injective (N : ℕ) [NeZero N] : Function.Injective (toZMod N) := by
  intro a b h
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    induction b using QuotientAddGroup.induction_on with
    | H y =>
      have h' : toZModHom N x = toZModHom N y := by
        rw [← toZMod_mk, ← toZMod_mk]
        exact h
      have hzero : toZModHom N (x - y) = 0 := by
        rw [map_sub, h']
        simp
      have hmem : x - y ∈ intSub N := (toZModHom_eq_zero_iff N (x - y)).mp hzero
      exact QuotientAddGroup.eq_iff_sub_mem.mpr hmem

/-- The additive isomorphism `A_L ≅ ℤ/N` for `L = ⟨N⟩`. -/
noncomputable def discEquiv (N : ℕ) [NeZero N] : AL N ≃+ ZMod N :=
  AddEquiv.ofBijective (toZMod N) ⟨toZMod_injective N, toZMod_surjective N⟩

lemma addCircle_eq_of_sub_int {a b : ℚ} (m : ℤ) (h : a - b = (m : ℚ)) :
    (a : QZ) = (b : QZ) := by
  have h0 : ((a - b : ℚ) : QZ) = 0 := by
    rw [h]
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨m, by simp⟩
  rwa [AddCircle.coe_sub, sub_eq_zero] at h0

/-- The discriminant quadratic form `q_L` of `L = ⟨N⟩` (`N` even):
`q_L(x) = N x² / 2 mod 1` on `A_L = L^∨/L`. -/
noncomputable def qL (N : ℕ) [NeZero N] (hN : Even N) : AL N → QZ :=
  Quotient.lift
    (fun x : dualL N => (((N : ℚ) * x.1 * x.1 / 2 : ℚ) : QZ))
    (by
      intro x y hxy
      have hmem : -x + y ∈ intSub N := QuotientAddGroup.leftRel_apply.mp hxy
      have hint : (-x + y).1 ∈ intL := hmem
      obtain ⟨m, hm⟩ := hint
      have hxy' : y.1 = x.1 + (m : ℚ) := by
        have h' : (-x + y).1 = (m : ℚ) := hm
        simp at h'
        linarith
      obtain ⟨k, hk⟩ := hN
      have hkq : (N : ℚ) / 2 = (k : ℚ) := by
        rw [hk]
        push_cast
        ring
      have hdiff : (N : ℚ) * y.1 * y.1 / 2 - (N : ℚ) * x.1 * x.1 / 2
          = ((dualCoord N x * m + k * m ^ 2 : ℤ) : ℚ) := by
        rw [hxy']
        have hspec := dualCoord_spec N x
        calc (N : ℚ) * (x.1 + (m : ℚ)) * (x.1 + (m : ℚ)) / 2
              - (N : ℚ) * x.1 * x.1 / 2
            = ((N : ℚ) * x.1) * (m : ℚ) + ((N : ℚ) / 2) * (m : ℚ) ^ 2 := by ring
          _ = (dualCoord N x : ℚ) * (m : ℚ) + (k : ℚ) * (m : ℚ) ^ 2 := by
            rw [hspec, hkq]
          _ = ((dualCoord N x * m + k * m ^ 2 : ℤ) : ℚ) := by push_cast; ring
      exact (addCircle_eq_of_sub_int _ hdiff).symm)

lemma qL_apply_mk (N : ℕ) [NeZero N] (hN : Even N) (x : dualL N) :
    qL N hN (QuotientAddGroup.mk x) = (((N : ℚ) * x.1 * x.1 / 2 : ℚ) : QZ) := rfl

/-- The transported quadratic form `q_N(x) = x²/(2N) mod 1` on `ℤ/N`. -/
noncomputable def qN (N : ℕ) [NeZero N] (x : ZMod N) : QZ :=
  ((((x.val : ℚ) ^ 2) / (2 * (N : ℚ)) : ℚ) : QZ)

lemma qL_eq_qN_discEquiv (N : ℕ) [NeZero N] (hN : Even N) (a : AL N) :
    qL N hN a = qN N (discEquiv N a) := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    rw [qL_apply_mk]
    have hcoord : discEquiv N (QuotientAddGroup.mk x) = (dualCoord N x : ZMod N) := by
      change toZMod N (QuotientAddGroup.mk x) = _
      rw [toZMod_mk]
      rfl
    rw [hcoord]
    unfold qN
    set aZ : ℤ := dualCoord N x
    set bZ : ℤ := (((aZ : ZMod N).val : ℕ) : ℤ)
    have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    have hxeq : x.1 = (aZ : ℚ) / (N : ℚ) := by
      rw [eq_div_iff hNq, mul_comm]
      exact dualCoord_spec N x
    have hb : (aZ : ZMod N) = (bZ : ZMod N) := by
      have h := ZMod.natCast_zmod_val (aZ : ZMod N)
      have hb' : ((bZ : ℤ) : ZMod N) = ((aZ : ZMod N).val : ZMod N) := by
        simp [bZ]
      rw [hb']
      exact h.symm
    obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub aZ bZ N).mp hb
    -- hl : (N : ℤ) ∣ bZ - aZ
    obtain ⟨k, hk⟩ := hN
    have hN_even : (N : ℤ) = 2 * (k : ℤ) := by
      rw [hk]
      push_cast
      ring
    have hd : aZ - bZ = (N : ℤ) * (-l) := by
      rw [hN_even] at hl ⊢
      linarith
    have hsum : ∃ m2 : ℤ, aZ + bZ = 2 * m2 := by
      refine ⟨bZ + (k : ℤ) * (-l), ?_⟩
      have hd' := hd
      rw [hN_even] at hd'
      nlinarith
    obtain ⟨m2, hm2⟩ := hsum
    have hdiff : (N : ℚ) * x.1 * x.1 / 2
        - ((((aZ : ZMod N).val : ℚ) ^ 2) / (2 * (N : ℚ)))
        = (((-l) * m2 : ℤ) : ℚ) := by
      have hcast_b : ((((aZ : ZMod N).val : ℚ) ^ 2) / (2 * (N : ℚ))) =
          ((bZ : ℚ) ^ 2) / (2 * (N : ℚ)) := by
        simp [bZ]
      rw [hcast_b]
      have hNq2 : (2 : ℚ) * (N : ℚ) ≠ 0 := by positivity
      have hdQ : (aZ : ℚ) - (bZ : ℚ) = (N : ℚ) * ((-l : ℤ) : ℚ) := by
        exact_mod_cast hd
      have hsumQ : (aZ : ℚ) + (bZ : ℚ) = 2 * (m2 : ℚ) := by
        exact_mod_cast hm2
      calc (N : ℚ) * x.1 * x.1 / 2
            - (bZ : ℚ) ^ 2 / (2 * (N : ℚ))
          = (aZ : ℚ) ^ 2 / (2 * (N : ℚ)) - (bZ : ℚ) ^ 2 / (2 * (N : ℚ)) := by
            rw [hxeq]
            field_simp [hNq]
        _ = ((aZ : ℚ) - (bZ : ℚ)) * ((aZ : ℚ) + (bZ : ℚ)) / (2 * (N : ℚ)) := by ring
        _ = ((N : ℚ) * ((-l : ℤ) : ℚ)) * (2 * (m2 : ℚ)) / (2 * (N : ℚ)) := by
            rw [hdQ, hsumQ]
        _ = (((-l) * m2 : ℤ) : ℚ) := by
            field_simp [hNq]
            push_cast
            ring
    exact addCircle_eq_of_sub_int ((-l) * m2) hdiff


lemma addCircle_rat_eq_iff {a b : ℚ} :
    (a : QZ) = (b : QZ) ↔ ∃ m : ℤ, a - b = (m : ℚ) := by
  constructor
  · intro h
    have h0 : ((a - b : ℚ) : QZ) = 0 := by
      rw [AddCircle.coe_sub, h, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    exact ⟨m, by simpa using hm.symm⟩
  · rintro ⟨m, hm⟩
    exact addCircle_eq_of_sub_int m hm

lemma qN_eq_iff {N : ℕ} [NeZero N] {x y : ZMod N} :
    qN N x = qN N y ↔ x.val ^ 2 ≡ y.val ^ 2 [MOD 2 * N] := by
  rw [qN, qN, addCircle_rat_eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    have hratio : (x.val : ℚ) ^ 2 - (y.val : ℚ) ^ 2 = (m : ℚ) * (2 * (N : ℚ)) := by
      have h := congrArg (fun t : ℚ => t * (2 * (N : ℚ))) hm
      field_simp [hNq] at h
      linarith
    have hint : ((x.val ^ 2 : ℕ) : ℤ) - ((y.val ^ 2 : ℕ) : ℤ) = m * (2 * N) := by
      have h2 : ((x.val ^ 2 : ℕ) : ℚ) - ((y.val ^ 2 : ℕ) : ℚ) =
          (m : ℚ) * ((2 * N : ℕ) : ℚ) := by
        push_cast
        simpa [mul_comm, mul_left_comm, mul_assoc] using hratio
      exact_mod_cast h2
    rw [Nat.modEq_iff_dvd]
    refine ⟨-m, ?_⟩
    have h2N : ((2 * N : ℕ) : ℤ) = 2 * (N : ℤ) := by push_cast; ring
    rw [h2N]
    calc ((y.val ^ 2 : ℕ) : ℤ) - ((x.val ^ 2 : ℕ) : ℤ)
        = -(((x.val ^ 2 : ℕ) : ℤ) - ((y.val ^ 2 : ℕ) : ℤ)) := by ring
      _ = -(m * (2 * (N : ℤ))) := by rw [hint]
      _ = (2 * (N : ℤ)) * (-m) := by ring
  · intro h
    rw [Nat.modEq_iff_dvd] at h
    obtain ⟨q, hq⟩ := h
    have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    refine ⟨-q, ?_⟩
    have hqQ : (y.val : ℚ) ^ 2 - (x.val : ℚ) ^ 2 =
        ((2 * N : ℕ) : ℚ) * (q : ℚ) := by
      push_cast at hq ⊢
      exact_mod_cast hq
    push_cast
    field_simp [hNq]
    have h2N : ((2 * N : ℕ) : ℚ) = 2 * (N : ℚ) := by push_cast; ring
    rw [h2N] at hqQ
    linarith

lemma sq_modEq_of_modEq_even {N a b : ℕ} (hN : Even N) (h : a ≡ b [MOD N]) :
    a ^ 2 ≡ b ^ 2 [MOD 2 * N] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  obtain ⟨q, hq⟩ := h
  obtain ⟨k, hk⟩ := hN
  have hN_int : (N : ℤ) = 2 * (k : ℤ) := by
    rw [hk]
    push_cast
    ring
  have hb : (b : ℤ) = (a : ℤ) + 2 * (k : ℤ) * q := by
    rw [hN_int] at hq
    linarith
  refine ⟨q * ((a : ℤ) + (k : ℤ) * q), ?_⟩
  push_cast
  rw [hb, hN_int]
  ring

lemma qN_mul_unit_iff {N : ℕ} [NeZero N] (hN : Even N) (u : (ZMod N)ˣ) :
    (∀ x : ZMod N, qN N ((u : ZMod N) * x) = qN N x) ↔
      ((u : ZMod N).val) ^ 2 ≡ 1 [MOD 2 * N] := by
  constructor
  · intro h
    have h1 := h 1
    simp only [mul_one] at h1
    have h2 := (qN_eq_iff).mp h1
    have hNne1 : N ≠ 1 := by
      obtain ⟨k, hk⟩ := hN
      by_contra hN1
      rw [hN1] at hk
      omega
    have hval1 : (1 : ZMod N).val = 1 := by
      haveI : NeZero N := inferInstance
      exact ZMod.val_one'' hNne1
    simpa [hval1] using h2
  · intro hu x
    rw [qN_eq_iff]
    set c : ℕ := (u : ZMod N).val
    set xv : ℕ := x.val
    set r : ℕ := ((u : ZMod N) * x).val
    have hmodN : r ≡ c * xv [MOD N] := by
      have hcast : ((u : ZMod N) * x) = ((c * xv : ℕ) : ZMod N) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hv : (r : ZMod N) = ((c * xv : ℕ) : ZMod N) := by
        change (((((u : ZMod N) * x).val : ℕ) : ZMod N)) = ((c * xv : ℕ) : ZMod N)
        rw [ZMod.natCast_zmod_val]
        exact hcast
      exact (ZMod.natCast_eq_natCast_iff r (c * xv) N).mp hv
    have h1 : r ^ 2 ≡ (c * xv) ^ 2 [MOD 2 * N] :=
      sq_modEq_of_modEq_even hN hmodN
    have h2 : (c * xv) ^ 2 ≡ xv ^ 2 [MOD 2 * N] := by
      have hmul := hu.mul (Nat.ModEq.refl (xv ^ 2))
      -- hmul : c^2 * xv^2 ≡ 1 * xv^2
      have hc : c ^ 2 * xv ^ 2 = (c * xv) ^ 2 := by ring
      simpa [hc] using hmul
    exact h1.trans h2


/-! ## The automorphism group `Q = Aut(A,q)` -/

/-- An additive automorphism is an isometry of a quadratic form `q`. -/
def IsQIsometry {A : Type*} [AddCommGroup A] (q : A → QZ) (e : AddAut A) : Prop :=
  ∀ x, q (e x) = q x

/-- The automorphism group `Q = Aut(A,q)` as an additive subgroup of `AddAut A`. -/
def QAut {A : Type*} [AddCommGroup A] (q : A → QZ) : AddSubgroup (AddAut A) where
  carrier := {e | IsQIsometry q e}
  zero_mem' := by
    intro x
    simp
  add_mem' := by
    intro e f he hf x
    simp only [AddAut.add_apply]
    rw [he, hf]
  neg_mem' := by
    intro e he x
    simp only [AddAut.neg_apply]
    have h := he (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h.symm

/-! ## Isometries of `q_N` and roots modulo `2N` -/

lemma AddAut_eq_mul {N : ℕ} (e : AddAut (ZMod N)) (x : ZMod N) :
    e x = e 1 * x := by
  rw [mul_comm, ← x.intCast_zmod_cast, ← zsmul_eq_mul, ← map_zsmul, zsmul_one]

lemma AddAutEquivUnits_toMul_val {N : ℕ} (e : AddAut (ZMod N)) :
    ((ZMod.AddAutEquivUnits N e).toMul : ZMod N) = e 1 := by
  rw [ZMod.AddAutEquivUnits_apply]
  rfl

lemma AddAut_apply_eq_units_mul {N : ℕ} (e : AddAut (ZMod N)) (x : ZMod N) :
    e x = ((ZMod.AddAutEquivUnits N e).toMul : ZMod N) * x := by
  rw [AddAutEquivUnits_toMul_val, ← AddAut_eq_mul]

noncomputable def QAutZToQset (N : ℕ) [NeZero N] (hN : Even N) :
    QAut (qN N) → Qset N := fun e =>
  ⟨((ZMod.AddAutEquivUnits N e.1).toMul : ZMod N), by
    refine (qN_mul_unit_iff hN (ZMod.AddAutEquivUnits N e.1).toMul).mp ?_
    intro x
    rw [← AddAut_apply_eq_units_mul]
    exact e.2 x⟩

noncomputable def QsetToQAutZ (N : ℕ) [NeZero N] (hN : Even N) :
    Qset N → QAut (qN N) := fun q =>
  have hNdiv : N ∣ 2 * N := dvd_mul_left N 2
  have hmodN : q.1.val ^ 2 ≡ 1 [MOD N] := Nat.ModEq.of_dvd hNdiv q.2
  have hsq : q.1 * q.1 = 1 := by
    have hsq2 : q.1 ^ 2 = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (q.1.val ^ 2) 1 N).mpr hmodN
      simpa [ZMod.natCast_zmod_val] using h
    simpa [pow_two] using hsq2
  let u : (ZMod N)ˣ := Units.mkOfMulEqOne q.1 q.1 hsq
  let e : AddAut (ZMod N) :=
    (ZMod.AddAutEquivUnits N).symm (Additive.ofMul u)
  ⟨e, by
    have hu : ((u : ZMod N).val) ^ 2 ≡ 1 [MOD 2 * N] := by
      change q.1.val ^ 2 ≡ 1 [MOD 2 * N]
      exact q.2
    have hiso := (qN_mul_unit_iff hN u).mpr hu
    intro x
    have he : e x = (u : ZMod N) * x := by
      have hval : ((ZMod.AddAutEquivUnits N e).toMul : (ZMod N)ˣ) = u := by
        change (ZMod.AddAutEquivUnits N ((ZMod.AddAutEquivUnits N).symm (Additive.ofMul u))).toMul = u
        rw [AddEquiv.apply_symm_apply]
        rfl
      rw [AddAut_apply_eq_units_mul, hval]
    rw [he]
    exact hiso x⟩

lemma QAutEquivQset_left_inv (N : ℕ) [NeZero N] (hN : Even N) (e : QAut (qN N)) :
    QsetToQAutZ N hN (QAutZToQset N hN e) = e := by
  apply Subtype.ext
  apply (ZMod.AddAutEquivUnits N).injective
  apply Additive.toMul.injective
  apply Units.ext
  dsimp [QsetToQAutZ, QAutZToQset]
  rw [AddEquiv.apply_symm_apply]
  rfl

lemma QAutEquivQset_right_inv (N : ℕ) [NeZero N] (hN : Even N) (q : Qset N) :
    QAutZToQset N hN (QsetToQAutZ N hN q) = q := by
  apply Subtype.ext
  dsimp [QAutZToQset, QsetToQAutZ]
  rw [AddEquiv.apply_symm_apply]
  rfl

noncomputable def QAutEquivQset (N : ℕ) [NeZero N] (hN : Even N) :
    QAut (qN N) ≃ Qset N where
  toFun := QAutZToQset N hN
  invFun := QsetToQAutZ N hN
  left_inv := QAutEquivQset_left_inv N hN
  right_inv := QAutEquivQset_right_inv N hN


/-! ## Transporting `QAut` across an isometry -/

noncomputable def QAutCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (qA : A → QZ) (qB : B → QZ) (h : ∀ a, qA a = qB (e a)) :
    QAut qA ≃ QAut qB where
  toFun g :=
    ⟨e.symm.trans (g.1.trans e), by
      intro b
      change qB (e (g.1 (e.symm b))) = qB b
      calc qB (e (g.1 (e.symm b))) = qA (g.1 (e.symm b)) := (h _).symm
        _ = qA (e.symm b) := g.2 _
        _ = qB (e (e.symm b)) := h _
        _ = qB b := by rw [e.apply_symm_apply]⟩
  invFun g :=
    ⟨e.trans (g.1.trans e.symm), by
      intro a
      change qA (e.symm (g.1 (e a))) = qA a
      calc qA (e.symm (g.1 (e a))) = qB (e (e.symm (g.1 (e a)))) := h _
        _ = qB (g.1 (e a)) := by rw [e.apply_symm_apply]
        _ = qB (e a) := g.2 _
        _ = qA a := (h a).symm⟩
  left_inv g := by
    apply Subtype.ext
    ext a
    simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    ext b
    simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

lemma card_QAut_qL (N : ℕ) [NeZero N] (hN : Even N) :
    Nat.card (QAut (qL N hN)) = Fintype.card (Qset N) := by
  have e1 : QAut (qL N hN) ≃ QAut (qN N) :=
    QAutCongr (discEquiv N) (qL N hN) (qN N) (qL_eq_qN_discEquiv N hN)
  have e2 : QAut (qN N) ≃ Qset N := QAutEquivQset N hN
  rw [Nat.card_congr e1, Nat.card_congr e2, Nat.card_eq_fintype_card]

/-! ## The rank-one orthogonal group `O(⟨N⟩) = {±1}` and `π` -/

/-- The bilinear form `b(x,y) = N x y` of `⟨N⟩` on `ℤ`. -/
def bZ (N : ℕ) (x y : ℤ) : ℤ := N * x * y

/-- The orthogonal group `O(⟨N⟩)` as a subgroup of `AddAut ℤ`. -/
def OL (N : ℕ) : AddSubgroup (AddAut ℤ) where
  carrier := {e | ∀ x y : ℤ, bZ N (e x) (e y) = bZ N x y}
  zero_mem' := by
    intro x y
    simp [bZ]
  add_mem' := by
    intro e f he hf x y
    simp only [AddAut.add_apply]
    rw [he, hf]
  neg_mem' := by
    intro e he x y
    simp only [AddAut.neg_apply]
    have h := he (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    exact h.symm

/-- Every additive automorphism of `ℤ` is multiplication by an integer `u`:
`e x = x * e 1`. -/
lemma addAut_int_apply (e : AddAut ℤ) (x : ℤ) : e x = x * e 1 := by
  have h : x = x • (1 : ℤ) := by simp
  conv_lhs => rw [h]
  rw [map_zsmul]
  simp [zsmul_eq_mul]

/-- The only additive automorphisms of `ℤ` are `±1`. -/
lemma addAut_int_eq (e : AddAut ℤ) : e = 0 ∨ e = AddEquiv.neg ℤ := by
  have hv : e 1 = 1 ∨ e 1 = -1 := by
    have h1 : e (e.symm 1) = 1 := e.apply_symm_apply 1
    rw [addAut_int_apply] at h1
    have h2 : e 1 * e.symm 1 = 1 := by rw [mul_comm]; exact h1
    exact Int.eq_one_or_neg_one_of_mul_eq_one h2
  rcases hv with h | h
  · left
    ext x
    rw [addAut_int_apply, h]
    simp
  · right
    ext x
    rw [addAut_int_apply, h]
    simp [AddEquiv.neg_apply]

/-- The element `-I` of `O(⟨N⟩)`. -/
def negI (N : ℕ) : OL N :=
  ⟨AddEquiv.neg ℤ, by
    intro x y
    simp [bZ, AddEquiv.neg_apply]⟩

lemma OL_eq_zero_or_negI (N : ℕ) (e : OL N) : e = 0 ∨ e = negI N := by
  rcases addAut_int_eq e.1 with h | h
  · left
    apply Subtype.ext
    exact h
  · right
    apply Subtype.ext
    exact h

/-- The sign action of `O(⟨N⟩)` on `ℤ/N`. -/
noncomputable def signAutZMod (N : ℕ) (e : OL N) : AddAut (ZMod N) :=
  if e.1 1 = 1 then 0 else AddEquiv.neg (ZMod N)

lemma negAutZMod_add_self (N : ℕ) :
    AddEquiv.neg (ZMod N) + AddEquiv.neg (ZMod N) = 0 := by
  ext x
  simp [AddAut.add_apply, AddEquiv.neg_apply]

lemma signAutZMod_zero (N : ℕ) : signAutZMod N 0 = 0 := by
  simp [signAutZMod]

lemma signAutZMod_negI (N : ℕ) : signAutZMod N (negI N) = AddEquiv.neg (ZMod N) := by
  unfold signAutZMod negI
  simp [AddEquiv.neg_apply]

lemma signAutZMod_add (N : ℕ) (e f : OL N) :
    signAutZMod N (e + f) = signAutZMod N e + signAutZMod N f := by
  rcases OL_eq_zero_or_negI N e with rfl | rfl <;>
    rcases OL_eq_zero_or_negI N f with rfl | rfl
  · simp [signAutZMod_zero]
  · simp [signAutZMod_zero]
  · simp [signAutZMod_zero]
  · rw [show negI N + negI N = 0 from ?_]
    · simp [signAutZMod_zero, signAutZMod_negI, negAutZMod_add_self]
    · apply Subtype.ext
      change (AddEquiv.neg ℤ : AddAut ℤ) + AddEquiv.neg ℤ = 0
      ext x
      simp [AddAut.add_apply, AddEquiv.neg_apply]

lemma qN_neg {N : ℕ} [NeZero N] (hN : Even N) (x : ZMod N) : qN N (-x) = qN N x := by
  rw [qN_eq_iff]
  by_cases hx : x = 0
  · subst hx
    simp only [neg_zero, ZMod.val_zero, ne_eq, not_true_eq_false, zero_pow two_ne_zero]
    exact Nat.ModEq.refl 0
  · rw [ZMod.neg_val, if_neg hx]
    have hle : x.val ≤ N := le_of_lt (ZMod.val_lt x)
    have hsq : (((N - x.val : ℕ) : ZMod (2 * N)) ^ 2 =
        ((x.val : ℕ) : ZMod (2 * N)) ^ 2) := by
      rw [Nat.cast_sub hle]
      have hN2 := natCast_N_sq_eq_zero (N := N) hN
      have h2N : (2 : ZMod (2 * N)) * (N : ZMod (2 * N)) = 0 := by
        calc (2 : ZMod (2 * N)) * (N : ZMod (2 * N))
            = ((2 * N : ℕ) : ZMod (2 * N)) := by push_cast; ring
          _ = 0 := ZMod.natCast_self _
      calc (((N : ZMod (2 * N)) - (x.val : ZMod (2 * N))) ^ 2)
          = (N : ZMod (2 * N)) ^ 2
              - 2 * (N : ZMod (2 * N)) * (x.val : ZMod (2 * N))
              + (x.val : ZMod (2 * N)) ^ 2 := by ring
        _ = (x.val : ZMod (2 * N)) ^ 2 := by
            have hcross : 2 * (N : ZMod (2 * N)) * (x.val : ZMod (2 * N)) = 0 := by
              calc 2 * (N : ZMod (2 * N)) * (x.val : ZMod (2 * N))
                  = (2 * (N : ZMod (2 * N))) * (x.val : ZMod (2 * N)) := by ring
                _ = 0 := by rw [h2N, zero_mul]
            rw [hN2, hcross]
            ring
    exact (ZMod.natCast_eq_natCast_iff ((N - x.val) ^ 2) (x.val ^ 2) (2 * N)).mp
      (by push_cast; exact hsq)

/-- The action of `O(⟨N⟩)` on `A_L = ℤ/N`. -/
noncomputable def rank1AutAL (N : ℕ) [NeZero N] (e : OL N) : AddAut (AL N) :=
  (discEquiv N).trans ((signAutZMod N e).trans (discEquiv N).symm)

lemma rank1AutAL_add (N : ℕ) [NeZero N] (e f : OL N) :
    rank1AutAL N (e + f) = rank1AutAL N e + rank1AutAL N f := by
  ext a
  simp only [rank1AutAL, AddEquiv.trans_apply, AddAut.add_apply, signAutZMod_add,
    AddEquiv.apply_symm_apply]

lemma rank1AutAL_zero (N : ℕ) [NeZero N] : rank1AutAL N (0 : OL N) = 0 := by
  ext a
  simp only [rank1AutAL, AddEquiv.trans_apply, AddAut.zero_apply, signAutZMod_zero]
  exact (discEquiv N).symm_apply_apply a

lemma rank1AutAL_isometry (N : ℕ) [NeZero N] (hN : Even N) (e : OL N) :
    IsQIsometry (qL N hN) (rank1AutAL N e) := by
  intro a
  rw [qL_eq_qN_discEquiv, qL_eq_qN_discEquiv]
  have hd : discEquiv N (rank1AutAL N e a) = signAutZMod N e (discEquiv N a) := by
    simp [rank1AutAL, AddEquiv.trans_apply]
  rw [hd]
  -- unfold signAutZMod and use parity
  unfold signAutZMod
  split_ifs with h
  · simp
  · exact qN_neg hN _

/-- The natural homomorphism `π : O(⟨N⟩) → Q = Aut(A_L, q_L)`. -/
noncomputable def piRank1 (N : ℕ) [NeZero N] (hN : Even N) :
    OL N →+ QAut (qL N hN) where
  toFun e := ⟨rank1AutAL N e, rank1AutAL_isometry N hN e⟩
  map_zero' := by
    apply Subtype.ext
    exact rank1AutAL_zero N
  map_add' := by
    intro e f
    apply Subtype.ext
    exact rank1AutAL_add N e f




noncomputable def rootSetCongr {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) :
    RootSet m ≃ RootSet n := by
  subst h
  exact Equiv.refl _

lemma card_rootSet_two_pow_pred {a : ℕ} (ha : 1 ≤ a) [NeZero (2 ^ (a + 1))] :
    Fintype.card (RootSet (2 ^ (a + 1))) = if a = 1 then 2 else 4 := by
  by_cases h : a = 1
  · subst a
    rw [if_pos rfl]
    exact rootSet_four_card
  · rw [if_neg h]
    exact rootSet_two_pow_card_ge_three (by omega : 3 ≤ a + 1)

lemma card_Qset_formula {N a r : ℕ} [NeZero N] (hN : Even N) (ha : 1 ≤ a) (hr : Odd r)
    (hNr : N = 2 ^ a * r) :
    Fintype.card (Qset N) =
      if a = 1 then 2 ^ r.primeFactors.card else 2 ^ (r.primeFactors.card + 1) := by
  haveI : NeZero r := ⟨by
    intro hr0
    apply NeZero.ne N
    rw [hNr, hr0, mul_zero]⟩
  haveI : NeZero (2 ^ (a + 1)) := ⟨pow_ne_zero _ (by norm_num)⟩
  have h2N : 2 * N = 2 ^ (a + 1) * r := by
    rw [hNr, pow_succ]
    ring
  have hcop : Nat.Coprime (2 ^ (a + 1)) r := by
    rw [Nat.coprime_pow_left_iff (by omega : 0 < a + 1), Nat.coprime_two_left]
    exact hr
  have hroot := card_rootSet_two_mul N hN
  have hcard2N : Fintype.card (RootSet (2 * N)) =
      Fintype.card (RootSet (2 ^ (a + 1) * r)) :=
    Fintype.card_congr (rootSetCongr h2N)
  have hroot2 : Fintype.card (RootSet (2 ^ (a + 1) * r)) =
      2 * Fintype.card (Qset N) := by
    rw [← hcard2N]
    exact hroot
  have hroot3 : Fintype.card (RootSet (2 ^ (a + 1))) * Fintype.card (RootSet r) =
      2 * Fintype.card (Qset N) := by
    rw [← rootSet_mul_card (2 ^ (a + 1)) r hcop]
    exact hroot2
  rw [card_rootSet_two_pow_pred ha, rootSet_odd_card hr] at hroot3
  by_cases ha1 : a = 1
  · rw [if_pos ha1] at hroot3 ⊢
    have hroot' : 2 * 2 ^ r.primeFactors.card = 2 * Fintype.card (Qset N) := by
      simpa using hroot3
    exact (Nat.mul_left_cancel (by norm_num : 0 < 2) hroot').symm
  · rw [if_neg ha1] at hroot3 ⊢
    have hroot' : 2 * (2 * 2 ^ r.primeFactors.card) = 2 * Fintype.card (Qset N) := by
      rw [← hroot3]
      ring
    rw [show 2 ^ (r.primeFactors.card + 1) = 2 * 2 ^ r.primeFactors.card by rw [pow_succ']]
    exact (Nat.mul_left_cancel (by norm_num : 0 < 2) hroot').symm


/-! ## Image and surjectivity of `π` for rank-one lattices -/

lemma negAutZMod_eq_zero_iff {N : ℕ} [NeZero N] (hN : Even N) :
    AddEquiv.neg (ZMod N) = 0 ↔ N = 2 := by
  constructor
  · intro h
    have h1 : (-1 : ZMod N) = 1 := by
      have := congrArg (fun e : AddAut (ZMod N) => e 1) h
      simpa [AddEquiv.neg_apply] using this
    have h2 : (2 : ZMod N) = 0 := by
      have h' : (1 : ZMod N) + 1 = 0 := by
        calc (1 : ZMod N) + 1 = (-1) + 1 := by rw [h1]
          _ = 0 := by ring
      have h2' : (2 : ZMod N) = (1 : ZMod N) + 1 := by norm_num
      rw [h2']; exact h'
    have hdvd : N ∣ 2 := by
      apply (ZMod.natCast_eq_zero_iff 2 N).mp
      simpa using h2
    have h2dvd : 2 ∣ N := even_iff_two_dvd.mp hN
    exact Nat.dvd_antisymm hdvd h2dvd
  · intro hN2
    subst hN2
    ext x
    simp only [AddEquiv.neg_apply, AddAut.zero_apply]
    rw [ZMod.neg_eq_self_iff]
    have hv := ZMod.val_lt x
    by_cases hx : x = 0
    · left; exact hx
    · right
      have hvne : x.val ≠ 0 := by
        intro h0
        apply hx
        rw [← ZMod.natCast_zmod_val x, h0]
        simp
      omega

lemma rank1AutAL_eq_zero_iff (N : ℕ) [NeZero N] (e : OL N) :
    rank1AutAL N e = 0 ↔ signAutZMod N e = 0 := by
  constructor
  · intro h
    ext z
    have h' := congrArg (fun g : AddAut (AL N) => g ((discEquiv N).symm z)) h
    simp only [rank1AutAL, AddEquiv.trans_apply, AddAut.zero_apply] at h'
    rw [AddEquiv.apply_symm_apply] at h'
    have h'' := congrArg (discEquiv N) h'
    simpa [AddEquiv.apply_symm_apply] using h''
  · intro h
    ext a
    simp only [rank1AutAL, AddEquiv.trans_apply, AddAut.zero_apply]
    rw [h]
    exact (discEquiv N).symm_apply_apply a

lemma piRank1_negI_eq_zero_iff (N : ℕ) [NeZero N] (hN : Even N) :
    piRank1 N hN (negI N) = 0 ↔ N = 2 := by
  constructor
  · intro h
    have h' : rank1AutAL N (negI N) = 0 := by
      have := congrArg Subtype.val h
      simpa [piRank1] using this
    have hs : signAutZMod N (negI N) = 0 :=
      (rank1AutAL_eq_zero_iff N (negI N)).mp h'
    rw [signAutZMod_negI] at hs
    exact (negAutZMod_eq_zero_iff hN).mp hs
  · intro h2
    apply Subtype.ext
    have hs : signAutZMod N (negI N) = 0 := by
      rw [signAutZMod_negI]
      exact (negAutZMod_eq_zero_iff hN).mpr h2
    exact (rank1AutAL_eq_zero_iff N (negI N)).mpr hs

lemma negI_ne_zero (N : ℕ) : negI N ≠ 0 := by
  intro h
  have h1 : (negI N).1 1 = (0 : OL N).1 1 := by rw [h]
  change (AddEquiv.neg ℤ) 1 = (0 : AddAut ℤ) 1 at h1
  simp [AddEquiv.neg_apply] at h1

noncomputable instance OL_fintype (N : ℕ) : Fintype (OL N) := by
  classical
  refine Fintype.ofFinset ({(0 : AddAut ℤ), (negI N : AddAut ℤ)} : Finset (AddAut ℤ)) ?_
  intro x
  constructor
  · intro hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (OL N).zero_mem
    · exact (negI N).2
  · intro hx
    have hx' := OL_eq_zero_or_negI N ⟨x, hx⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hx' with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h

lemma OL_card (N : ℕ) : Fintype.card (OL N) = 2 := by
  classical
  have hset : (Finset.univ : Finset (OL N)) = {0, negI N} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact OL_eq_zero_or_negI N e
  rw [← Finset.card_univ, hset, Finset.card_pair (Ne.symm (negI_ne_zero N))]

lemma range_piRank1 (N : ℕ) [NeZero N] (hN : Even N) :
    Set.range (piRank1 N hN) = {0, piRank1 N hN (negI N)} := by
  ext g
  constructor
  · rintro ⟨e, rfl⟩
    rcases OL_eq_zero_or_negI N e with rfl | rfl
    · simp [map_zero]
    · simp
  · intro hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨negI N, rfl⟩

lemma range_piRank1_ncard (N : ℕ) [NeZero N] (hN : Even N) :
    (Set.range (piRank1 N hN)).ncard = if N = 2 then 1 else 2 := by
  rw [range_piRank1]
  by_cases h2 : N = 2
  · have h0 := (piRank1_negI_eq_zero_iff N hN).mpr h2
    rw [h0]
    simp [h2]
  · have hne : piRank1 N hN (negI N) ≠ 0 := by
      intro h
      exact h2 ((piRank1_negI_eq_zero_iff N hN).mp h)
    rw [if_neg h2, Set.ncard_pair (Ne.symm hne)]

noncomputable def QEquivQset (N : ℕ) [NeZero N] (hN : Even N) :
    QAut (qL N hN) ≃ Qset N :=
  (QAutCongr (discEquiv N) (qL N hN) (qN N) (qL_eq_qN_discEquiv N hN)).trans
    (QAutEquivQset N hN)

theorem rank1_pi_surjective_iff (N : ℕ) [NeZero N] (hN : Even N) :
    Function.Surjective (piRank1 N hN) ↔ Fintype.card (Qset N) ≤ 2 := by
  haveI : Finite (QAut (qL N hN)) := by
    exact Finite.of_equiv (Qset N) (QEquivQset N hN).symm
  have hcard : Nat.card (QAut (qL N hN)) = Fintype.card (Qset N) :=
    card_QAut_qL N hN
  rw [← Set.range_eq_univ, Set.eq_univ_iff_ncard, hcard]
  have hrange := range_piRank1_ncard N hN
  by_cases h2 : N = 2
  · rw [if_pos h2] at hrange
    have hc1 : Fintype.card (Qset N) = 1 := by
      subst h2
      have h := card_Qset_formula (N := 2) (a := 1) (r := 1)
        (by decide) (by norm_num) (by decide) (by norm_num)
      simpa using h
    rw [hrange, hc1]
    omega
  · rw [if_neg h2] at hrange
    have hge : 2 ≤ Fintype.card (Qset N) := by
      have hle := Set.ncard_le_ncard (Set.subset_univ (Set.range (piRank1 N hN)))
      rw [hrange, Set.ncard_univ, hcard] at hle
      exact hle
    rw [hrange]
    constructor <;> intro h <;> omega

theorem rank1_section_unique (N : ℕ) [NeZero N] (hN : Even N)
    (hsurj : Function.Surjective (piRank1 N hN))
    (s t : QAut (qL N hN) →+ OL N)
    (hs : (piRank1 N hN).comp s = AddMonoidHom.id _)
    (ht : (piRank1 N hN).comp t = AddMonoidHom.id _) : s = t := by
  have hse : ∀ x, piRank1 N hN (s x) = x := by
    intro x
    have := (AddMonoidHom.ext_iff.mp hs) x
    simpa [AddMonoidHom.comp_apply] using this
  have hte : ∀ x, piRank1 N hN (t x) = x := by
    intro x
    have := (AddMonoidHom.ext_iff.mp ht) x
    simpa [AddMonoidHom.comp_apply] using this
  ext q
  obtain ⟨e, rfl⟩ := hsurj q
  rcases OL_eq_zero_or_negI N e with rfl | rfl
  · simp
  · rcases OL_eq_zero_or_negI N (s (piRank1 N hN (negI N))) with hs0 | hsn
    · have hq0 : piRank1 N hN (negI N) = 0 := by
        have := hse (piRank1 N hN (negI N))
        rw [hs0, map_zero] at this
        exact this.symm
      rw [hq0, map_zero, map_zero]
    · rcases OL_eq_zero_or_negI N (t (piRank1 N hN (negI N))) with ht0 | htn
      · have hq0 : piRank1 N hN (negI N) = 0 := by
          have := hte (piRank1 N hN (negI N))
          rw [ht0, map_zero] at this
          exact this.symm
        rw [hq0, map_zero, map_zero]
      · rw [hsn, htn]

theorem rank1_Q_card {N a r : ℕ} [NeZero N] (hN : Even N) (ha : 1 ≤ a) (hr : Odd r)
    (hNr : N = 2 ^ a * r) :
    Nat.card (QAut (qL N hN)) =
      if a = 1 then 2 ^ r.primeFactors.card else 2 ^ (r.primeFactors.card + 1) := by
  rw [card_QAut_qL]
  exact card_Qset_formula hN ha hr hNr



/-! ## The unit-group description of `Q` -/

/-- The set `Q = {u ∈ (ℤ/N)^× : u² ≡ 1 (mod 2N)}` of Theorem 5.1. -/
def QUnits (N : ℕ) [NeZero N] : Type :=
  {u : (ZMod N)ˣ // ((u : ZMod N).val) ^ 2 ≡ 1 [MOD 2 * N]}

instance (N : ℕ) [NeZero N] : Fintype (QUnits N) := by
  unfold QUnits
  infer_instance

lemma Qset_sq_eq_one {N : ℕ} [NeZero N] (q : Qset N) : q.1 * q.1 = 1 := by
  have hmodN : q.1.val ^ 2 ≡ 1 [MOD N] :=
    Nat.ModEq.of_dvd (dvd_mul_left N 2) q.2
  have hsq2 : q.1 ^ 2 = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (q.1.val ^ 2) 1 N).mpr hmodN
    simpa [ZMod.natCast_zmod_val] using h
  simpa [pow_two] using hsq2

noncomputable def QUnitsEquivQset (N : ℕ) [NeZero N] : QUnits N ≃ Qset N where
  toFun u := ⟨(u.1 : ZMod N), u.2⟩
  invFun q :=
    ⟨Units.mkOfMulEqOne q.1 q.1 (Qset_sq_eq_one q), by
      change q.1.val ^ 2 ≡ 1 [MOD 2 * N]
      exact q.2⟩
  left_inv u := by
    apply Subtype.ext
    apply Units.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

noncomputable def QAutEquivQUnits (N : ℕ) [NeZero N] (hN : Even N) :
    QAut (qL N hN) ≃ QUnits N :=
  (QEquivQset N hN).trans (QUnitsEquivQset N).symm

/-! ## Explicit order values and the first failures -/

lemma primeFactors_card_prime {p : ℕ} (hp : p.Prime) : p.primeFactors.card = 1 := by
  rw [hp.primeFactors]
  simp

lemma primeFactors_card_nine : (9 : ℕ).primeFactors.card = 1 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_pow 3 (by norm_num),
    primeFactors_card_prime (by norm_num)]

lemma primeFactors_card_fifteen : (15 : ℕ).primeFactors.card = 2 := by
  rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 3),
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
  simp

lemma Qcard_2 : Fintype.card (Qset 2) = 1 := by
  have h := card_Qset_formula (N := 2) (a := 1) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

lemma Qcard_4 : Fintype.card (Qset 4) = 2 := by
  have h := card_Qset_formula (N := 4) (a := 2) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

lemma Qcard_6 : Fintype.card (Qset 6) = 2 := by
  have h := card_Qset_formula (N := 6) (a := 1) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeFactors_card_prime (by norm_num : Nat.Prime 3)] at h
  simpa using h

lemma Qcard_8 : Fintype.card (Qset 8) = 2 := by
  have h := card_Qset_formula (N := 8) (a := 3) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

lemma Qcard_10 : Fintype.card (Qset 10) = 2 := by
  have h := card_Qset_formula (N := 10) (a := 1) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeFactors_card_prime (by norm_num : Nat.Prime 5)] at h
  simpa using h

lemma Qcard_12 : Fintype.card (Qset 12) = 4 := by
  have h := card_Qset_formula (N := 12) (a := 2) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeFactors_card_prime (by norm_num : Nat.Prime 3)] at h
  simpa using h

lemma Qcard_14 : Fintype.card (Qset 14) = 2 := by
  have h := card_Qset_formula (N := 14) (a := 1) (r := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeFactors_card_prime (by norm_num : Nat.Prime 7)] at h
  simpa using h

lemma Qcard_16 : Fintype.card (Qset 16) = 2 := by
  have h := card_Qset_formula (N := 16) (a := 4) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

lemma Qcard_18 : Fintype.card (Qset 18) = 2 := by
  have h := card_Qset_formula (N := 18) (a := 1) (r := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeFactors_card_nine] at h
  simpa using h

lemma Qcard_20 : Fintype.card (Qset 20) = 4 := by
  have h := card_Qset_formula (N := 20) (a := 2) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeFactors_card_prime (by norm_num : Nat.Prime 5)] at h
  simpa using h

lemma Qcard_22 : Fintype.card (Qset 22) = 2 := by
  have h := card_Qset_formula (N := 22) (a := 1) (r := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeFactors_card_prime (by norm_num : Nat.Prime 11)] at h
  simpa using h

lemma Qcard_24 : Fintype.card (Qset 24) = 4 := by
  have h := card_Qset_formula (N := 24) (a := 3) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeFactors_card_prime (by norm_num : Nat.Prime 3)] at h
  simpa using h

lemma Qcard_26 : Fintype.card (Qset 26) = 2 := by
  have h := card_Qset_formula (N := 26) (a := 1) (r := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeFactors_card_prime (by norm_num : Nat.Prime 13)] at h
  simpa using h

lemma Qcard_28 : Fintype.card (Qset 28) = 4 := by
  have h := card_Qset_formula (N := 28) (a := 2) (r := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeFactors_card_prime (by norm_num : Nat.Prime 7)] at h
  simpa using h

lemma Qcard_30 : Fintype.card (Qset 30) = 4 := by
  have h := card_Qset_formula (N := 30) (a := 1) (r := 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeFactors_card_fifteen] at h
  simpa using h

lemma Qcard_le30 (n : ℕ) [NeZero n] (hn : n ≤ 30) (hE : Even n) :
    Fintype.card (Qset n) =
      if n ∈ ({12, 20, 24, 28, 30} : Finset ℕ) then 4 else if n = 2 then 1 else 2 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  interval_cases n
  · norm_num at hE
  · simpa using Qcard_2
  · norm_num at hE
  · simpa using Qcard_4
  · norm_num at hE
  · simpa using Qcard_6
  · norm_num at hE
  · simpa using Qcard_8
  · norm_num at hE
  · simpa using Qcard_10
  · norm_num at hE
  · simpa using Qcard_12
  · norm_num at hE
  · simpa using Qcard_14
  · norm_num at hE
  · simpa using Qcard_16
  · norm_num at hE
  · simpa using Qcard_18
  · norm_num at hE
  · simpa using Qcard_20
  · norm_num at hE
  · simpa using Qcard_22
  · norm_num at hE
  · simpa using Qcard_24
  · norm_num at hE
  · simpa using Qcard_26
  · norm_num at hE
  · simpa using Qcard_28
  · norm_num at hE
  · simpa using Qcard_30

/-- Paper B, Theorem 5.1: the first positive definite rank-one failures are
`⟨12⟩, ⟨20⟩, ⟨24⟩, ⟨28⟩, ⟨30⟩`, each with `|Q| = 4`, image of order `2` (index `2`). -/
theorem rank1_first_failures (N : ℕ) [NeZero N] (hN : Even N) (hN30 : N ≤ 30) :
    (¬ Function.Surjective (piRank1 N hN) ↔
        N ∈ ({12, 20, 24, 28, 30} : Finset ℕ)) ∧
      (N ∈ ({12, 20, 24, 28, 30} : Finset ℕ) →
        Nat.card (QAut (qL N hN)) = 4 ∧ (Set.range (piRank1 N hN)).ncard = 2) := by
  have hcard := Qcard_le30 N hN30 hN
  have hsurj := rank1_pi_surjective_iff N hN
  constructor
  · rw [hsurj, hcard]
    by_cases hmem : N ∈ ({12, 20, 24, 28, 30} : Finset ℕ)
    · rw [if_pos hmem]
      exact ⟨fun _ => hmem, fun _ => by norm_num⟩
    · rw [if_neg hmem]
      have hle : (if N = 2 then 1 else 2) ≤ 2 := by split_ifs <;> omega
      exact ⟨fun h => absurd hle h, fun h => absurd h hmem⟩
  · intro hmem
    have hc := hcard
    rw [if_pos hmem] at hc
    refine ⟨?_, ?_⟩
    · rw [card_QAut_qL]
      exact hc
    · have hN2 : N ≠ 2 := by
        intro h
        rw [h] at hmem
        norm_num at hmem
      rw [range_piRank1_ncard N hN, if_neg hN2]

theorem rank1_surjective_of_lt_twelve (N : ℕ) [NeZero N] (hN : Even N) (hN12 : N < 12) :
    Function.Surjective (piRank1 N hN) := by
  by_contra h
  have hmem := (rank1_first_failures N hN (by omega)).1.mp h
  simp at hmem
  omega


/-- Theorem 5.1, surjectivity criterion in terms of `|Q| = |Aut(A_L,q_L)|`. -/
theorem rank1_pi_surjective_iff_card (N : ℕ) [NeZero N] (hN : Even N) :
    Function.Surjective (piRank1 N hN) ↔ Nat.card (QAut (qL N hN)) ≤ 2 := by
  rw [rank1_pi_surjective_iff, card_QAut_qL]

/-- The five first failures have `|Q| = 4` and image of index 2. -/
theorem rank1_first_failures_index (N : ℕ) [NeZero N] (hN : Even N)
    (hmem : N ∈ ({12, 20, 24, 28, 30} : Finset ℕ)) :
    Nat.card (QAut (qL N hN)) = 4 ∧
      (Set.range (piRank1 N hN)).ncard = 2 ∧
      Nat.card (QAut (qL N hN)) / (Set.range (piRank1 N hN)).ncard = 2 := by
  have hle : N ≤ 30 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h := (rank1_first_failures N hN hle).2 hmem
  exact ⟨h.1, h.2, by rw [h.1, h.2]⟩

end PaperB

/-! ## Axiom audit -/

#print axioms PaperB.zmod_sq_eq_one_iff_modEq
#print axioms PaperB.odd_prime_pow_sq_eq_one
#print axioms PaperB.two_pow_sq_eq_one
#print axioms PaperB.rootSet_odd_prime_pow_card
#print axioms PaperB.rootSet_two_pow_card_ge_three
#print axioms PaperB.rootSet_mul_card
#print axioms PaperB.rootSet_odd_card
#print axioms PaperB.card_Qset_formula
#print axioms PaperB.discEquiv
#print axioms PaperB.qL_eq_qN_discEquiv
#print axioms PaperB.qN_eq_iff
#print axioms PaperB.qN_mul_unit_iff
#print axioms PaperB.QAutEquivQset
#print axioms PaperB.QAutCongr
#print axioms PaperB.card_QAut_qL
#print axioms PaperB.OL_card
#print axioms PaperB.piRank1
#print axioms PaperB.range_piRank1_ncard
#print axioms PaperB.rank1_Q_card
#print axioms PaperB.QAutEquivQUnits
#print axioms PaperB.rank1_pi_surjective_iff
#print axioms PaperB.rank1_pi_surjective_iff_card
#print axioms PaperB.rank1_section_unique
#print axioms PaperB.rank1_first_failures
#print axioms PaperB.rank1_first_failures_index
#print axioms PaperB.rank1_surjective_of_lt_twelve
