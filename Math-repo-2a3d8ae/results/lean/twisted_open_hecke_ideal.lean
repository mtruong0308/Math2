import Mathlib

set_option maxHeartbeats 1000000

/-!
# The amplitude at `φ` (twisted-open §7): `thm:phi1` — the exact ladder decomposition

This file begins the formalisation of `results/tex/twisted-open.tex` §7 (`thm:phi1`–`thm:phi4`).

Coordinates: `v = (n₄, n₀) : ℤ × ℤ`, the norm form of the maximal order `ℤ[φ]` is
`N_R(n) = n₄² + n₄ n₀ − n₀²` (`Nf`), and `M = [[1,1],[1,2]]` on `(n₄, n₀)` is multiplication
by `φ² = φ + 1` (`Mact`).  `M` conserves `N_R` and multiplies `n₄ + φ n₀` by `φ²`.

## What is proved here

* `phi1` (Theorem 7.1 at the paper's strength, with the chamber hypothesis made precise):
  every `n` with `0 < Nf n`, `0 < n₀`, `0 < n₄` is **uniquely** `m M^k d` with `m ≥ 1`, `k ≥ 0`
  and `d` primitive reduced (`0 < d₀ ≤ d₄`, `gcd(d₄,d₀) = 1`).
* `phi1_literal_false`: the literal hypothesis `N_R(n) > 0, n₀ > 0` of the printed statement is
  **not** sufficient: `n = (−10, 1)` has `N_R(n) = 89 > 0`, `n₀ = 1 > 0`, and is not `m M^k d`
  with `d` reduced (all such have `n₄ > 0`).  The missing condition is `n₄ > 0` (equivalently
  `ϑ(n) > 0`), i.e. `n` in the positive cone of the chamber `{N_R > 0, ϑ > 0}`.
- `reduced_rapidity`: for primitive reduced `d`, `0 < ϑ(d) ≤ Δ_φ = 2 log φ`, and
  `ϑ(M n) = ϑ(n) + Δ_φ`.
-/

namespace PhiAtPhi

noncomputable section

open Real Filter
open scoped Topology
open Classical

/-! ## 0. The norm form and the unit action on `ℤ²` -/

abbrev V := ℤ × ℤ

/-- The norm form `N_R(n) = N(n₄ + φ n₀) = n₄² + n₄n₀ − n₀²` of the maximal order `ℤ[φ]`. -/
def Nf (v : V) : ℤ := v.1 ^ 2 + v.1 * v.2 - v.2 ^ 2

/-- `M = [[1,1],[1,2]]` on `(n₄, n₀)`: multiplication by `φ² = φ + 1`. -/
def Mact (v : V) : V := (v.1 + v.2, v.1 + 2 * v.2)

/-- `M⁻¹ = [[2,-1],[-1,1]]` on `(n₄, n₀)`. -/
def Minv (v : V) : V := (2 * v.1 - v.2, v.2 - v.1)

/-- Integer scaling of a vector. -/
def smulZ (m : ℤ) (v : V) : V := (m * v.1, m * v.2)

@[simp] theorem Mact_fst (v : V) : (Mact v).1 = v.1 + v.2 := rfl
@[simp] theorem Mact_snd (v : V) : (Mact v).2 = v.1 + 2 * v.2 := rfl
@[simp] theorem Minv_fst (v : V) : (Minv v).1 = 2 * v.1 - v.2 := rfl
@[simp] theorem Minv_snd (v : V) : (Minv v).2 = v.2 - v.1 := rfl
@[simp] theorem smulZ_fst (m : ℤ) (v : V) : (smulZ m v).1 = m * v.1 := rfl
@[simp] theorem smulZ_snd (m : ℤ) (v : V) : (smulZ m v).2 = m * v.2 := rfl

theorem Minv_Mact (v : V) : Minv (Mact v) = v := by
  ext <;> simp [Minv] <;> ring

theorem Mact_Minv (v : V) : Mact (Minv v) = v := by
  ext <;> simp [Mact] <;> ring

theorem Nf_Mact (v : V) : Nf (Mact v) = Nf v := by
  simp only [Nf, Mact_fst, Mact_snd]; ring

theorem Nf_Minv (v : V) : Nf (Minv v) = Nf v := by
  simp only [Nf, Minv_fst, Minv_snd]; ring

theorem Nf_smulZ (m : ℤ) (v : V) : Nf (smulZ m v) = m ^ 2 * Nf v := by
  simp only [Nf, smulZ_fst, smulZ_snd]; ring

theorem Mact_smulZ (m : ℤ) (v : V) : Mact (smulZ m v) = smulZ m (Mact v) := by
  ext <;> simp [smulZ] <;> ring

theorem Minv_smulZ (m : ℤ) (v : V) : Minv (smulZ m v) = smulZ m (Minv v) := by
  ext <;> simp [smulZ] <;> ring

theorem Nf_Mact_iter (k : ℕ) (v : V) : Nf (Mact^[k] v) = Nf v := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Nf_Mact, ih]

theorem Minv_iter_Mact_iter (k : ℕ) (v : V) : Minv^[k] (Mact^[k] v) = v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply Minv, Function.iterate_succ_apply' Mact,
        Minv_Mact]
      exact ih v

theorem Minv_iter_smulZ (k : ℕ) (m : ℤ) (v : V) :
    Minv^[k] (smulZ m v) = smulZ m (Minv^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Minv_smulZ]

theorem Mact_iter_smulZ (k : ℕ) (m : ℤ) (v : V) :
    Mact^[k] (smulZ m v) = smulZ m (Mact^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Mact_smulZ]

theorem Minv_iter_Mact_iter_add (k j : ℕ) (v : V) :
    Minv^[k] (Mact^[j + k] v) = Mact^[j] v := by
  rw [Nat.add_comm j k, Function.iterate_add_apply, Minv_iter_Mact_iter]

/-- The positive cone `C⁺` of the chamber: `n₄ > 0`, `n₀ > 0`, `N_R(n) > 0`. -/
def Cplus (v : V) : Prop := 0 < v.2 ∧ 0 < v.1 ∧ 0 < Nf v

/-- Reduced: `0 < d₀ ≤ d₄`. -/
def Reduced (v : V) : Prop := 0 < v.2 ∧ v.2 ≤ v.1

/-- Primitive: `gcd(d₄, d₀) = 1`. -/
def Primitive (v : V) : Prop := Int.gcd v.1 v.2 = 1

/-! ## 1. Elementary inequalities -/

/-- In the positive cone, `2 n₄ > n₀`. -/
theorem two_mul_gt {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hN : 0 < a ^ 2 + a * b - b ^ 2) : b < 2 * a := by
  by_contra h
  have hle : 2 * a ≤ b := by omega
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hN' : (0 : ℝ) < (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) - (b : ℝ) ^ 2 := by
    exact_mod_cast hN
  have hle' : 2 * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
  have h4 : 4 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) - (b : ℝ) ^ 2)
      = (2 * (a : ℝ) + (b : ℝ)) ^ 2 - 5 * (b : ℝ) ^ 2 := by ring
  have hX0 : 0 ≤ 2 * (a : ℝ) + (b : ℝ) := by linarith
  have hXY : 2 * (a : ℝ) + (b : ℝ) ≤ 2 * (b : ℝ) := by linarith
  have hsq : (2 * (a : ℝ) + (b : ℝ)) ^ 2 ≤ (2 * (b : ℝ)) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * (b : ℝ) - (2 * (a : ℝ) + (b : ℝ)))
      (by linarith : 0 ≤ 2 * (b : ℝ) + (2 * (a : ℝ) + (b : ℝ)))]
  nlinarith [sq_nonneg (b : ℝ)]

/-- Reduced points lie in the positive cone. -/
theorem Cplus_of_reduced {d : V} (hd : Reduced d) : Cplus d := by
  obtain ⟨h2, h21⟩ := hd
  have h1 : 0 < d.1 := lt_of_lt_of_le h2 h21
  refine ⟨h2, h1, ?_⟩
  show 0 < d.1 ^ 2 + d.1 * d.2 - d.2 ^ 2
  have h3 : 0 ≤ d.1 * d.2 - d.2 ^ 2 := by
    nlinarith [mul_nonneg (le_of_lt h2) (by omega : (0:ℤ) ≤ d.1 - d.2)]
  nlinarith [pow_pos h1 2]

theorem Mact_Cplus {v : V} (h : Cplus v) : Cplus (Mact v) := by
  obtain ⟨h2, h1, hN⟩ := h
  refine ⟨by simp only [Mact_snd]; omega, by simp only [Mact_fst]; omega, ?_⟩
  rw [Nf_Mact]; exact hN

theorem Mact_iter_Cplus {v : V} (h : Cplus v) (k : ℕ) : Cplus (Mact^[k] v) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact Mact_Cplus ih

/-- Steps of the descent: if `n ∈ C⁺` and `n₀ > n₄` then `M⁻¹ n ∈ C⁺` and `(M⁻¹ n)₀ < n₀`. -/
theorem Minv_Cplus {v : V} (h : Cplus v) (hlt : v.1 < v.2) :
    Cplus (Minv v) ∧ (Minv v).2 < v.2 := by
  obtain ⟨h2, h1, hN⟩ := h
  have h2a : v.2 < 2 * v.1 := two_mul_gt h1 h2 hN
  have hN' : 0 < Nf (Minv v) := by rw [Nf_Minv]; exact hN
  refine ⟨⟨by simp only [Minv_snd]; omega, by simp only [Minv_fst]; omega, hN'⟩, ?_⟩
  simp only [Minv_snd]; omega

/-! ## 2. The descent: every point of `C⁺` is `M^k d` with `d` reduced -/

theorem exists_iter_reduced (n : ℕ) :
    ∀ v : V, Cplus v → v.2.toNat ≤ n →
      ∃ (k : ℕ) (d : V), Cplus d ∧ Reduced d ∧ v = Mact^[k] d := by
  induction n with
  | zero =>
      intro v hv hle
      have h2 : 0 < v.2 := hv.1
      have : 1 ≤ v.2.toNat := by omega
      omega
  | succ n ih =>
      intro v hv hle
      by_cases hba : v.2 ≤ v.1
      · exact ⟨0, v, hv, ⟨hv.1, hba⟩, rfl⟩
      · have hlt : v.1 < v.2 := by omega
        have hstep := Minv_Cplus hv hlt
        have hlt2 : (Minv v).2.toNat < v.2.toNat := by
          have h2 : 0 < v.2 := hv.1
          have h2' : 0 < (Minv v).2 := hstep.1.1
          have hlt2' : (Minv v).2 < v.2 := hstep.2
          omega
        obtain ⟨k, d, hdC, hdR, heq⟩ := ih (Minv v) hstep.1 (by omega)
        refine ⟨k + 1, d, hdC, hdR, ?_⟩
        rw [Function.iterate_succ_apply' Mact, ← heq, Mact_Minv]

/-! ## 3. Separating the content: `n = m · d` with `d` primitive -/

theorem nat_gcd_div_gcd_div_gcd (A B : ℕ) (h : 0 < Nat.gcd A B) :
    Nat.gcd (A / Nat.gcd A B) (B / Nat.gcd A B) = 1 := by
  set g := Nat.gcd A B with hgdef
  have hgA : g ∣ A := Nat.gcd_dvd_left A B
  have hgB : g ∣ B := Nat.gcd_dvd_right A B
  have hA : A = g * (A / g) := (Nat.mul_div_cancel' hgA).symm
  have hB : B = g * (B / g) := (Nat.mul_div_cancel' hgB).symm
  set q := Nat.gcd (A / g) (B / g) with hqdef
  have hqA : q ∣ A / g := Nat.gcd_dvd_left _ _
  have hqB : q ∣ B / g := Nat.gcd_dvd_right _ _
  have h1 : q * g ∣ A := by
    obtain ⟨u, hu⟩ := hqA
    refine ⟨u, ?_⟩
    rw [hA, hu]; ring
  have h2 : q * g ∣ B := by
    obtain ⟨u, hu⟩ := hqB
    refine ⟨u, ?_⟩
    rw [hB, hu]; ring
  have h3 : q * g ∣ g := Nat.dvd_gcd h1 h2
  have hle : q * g ≤ g := Nat.le_of_dvd h h3
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · exfalso
      rw [hqdef] at h0
      have ha : A / g = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
      have hb : B / g = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
      have hA0 : A = 0 := by rw [hA, ha, mul_zero]
      have hB0 : B = 0 := by rw [hB, hb, mul_zero]
      have hg0 : g = 0 := by rw [hgdef, hA0, hB0]; simp
      omega
    · exact hpos
  nlinarith

/-- Every point of the positive cone is a positive multiple of a primitive point, and the
multiple is unique. -/
theorem exists_primitive_decomp {v : V} (hv : Cplus v) :
    ∃ (m : ℕ) (k : ℕ) (d : V), 1 ≤ m ∧ Cplus d ∧ Reduced d ∧ Primitive d ∧
      v = smulZ (m : ℤ) (Mact^[k] d) := by
  obtain ⟨k, d₀, hd₀C, hd₀R, hvk⟩ := exists_iter_reduced v.2.toNat v hv (le_refl _)
  obtain ⟨h2, h21⟩ := hd₀R
  have h1 : 0 < d₀.1 := lt_of_lt_of_le h2 h21
  set m := Nat.gcd d₀.1.natAbs d₀.2.natAbs with hm
  have hmpos : 0 < m := Nat.gcd_pos_of_pos_right _ (by omega)
  set a : ℕ := d₀.1.natAbs / m with ha
  set b : ℕ := d₀.2.natAbs / m with hb
  have hva : d₀.1 = (m : ℤ) * (a : ℤ) := by
    have hdm : m ∣ d₀.1.natAbs := Nat.gcd_dvd_left _ _
    have hnat : d₀.1.natAbs = m * a := (Nat.mul_div_cancel' hdm).symm
    have h1' : (d₀.1.natAbs : ℤ) = d₀.1 := Int.natAbs_of_nonneg (le_of_lt h1)
    calc d₀.1 = (d₀.1.natAbs : ℤ) := h1'.symm
      _ = ((m * a : ℕ) : ℤ) := by rw [hnat]
      _ = (m : ℤ) * (a : ℤ) := by push_cast; ring
  have hvb : d₀.2 = (m : ℤ) * (b : ℤ) := by
    have hdm : m ∣ d₀.2.natAbs := Nat.gcd_dvd_right _ _
    have hnat : d₀.2.natAbs = m * b := (Nat.mul_div_cancel' hdm).symm
    have h2' : (d₀.2.natAbs : ℤ) = d₀.2 := Int.natAbs_of_nonneg (le_of_lt h2)
    calc d₀.2 = (d₀.2.natAbs : ℤ) := h2'.symm
      _ = ((m * b : ℕ) : ℤ) := by rw [hnat]
      _ = (m : ℤ) * (b : ℤ) := by push_cast; ring
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · exfalso; rw [h0] at hva; simp at hva; omega
    · exact hpos
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · exfalso; rw [h0] at hvb; simp at hvb; omega
    · exact hpos
  have hle : b ≤ a := by
    have hdm : m ∣ d₀.1.natAbs := Nat.gcd_dvd_left _ _
    have hdn : m ∣ d₀.2.natAbs := Nat.gcd_dvd_right _ _
    have h1n : d₀.1.natAbs = m * a := (Nat.mul_div_cancel' hdm).symm
    have h2n : d₀.2.natAbs = m * b := (Nat.mul_div_cancel' hdn).symm
    have h21' : d₀.2.natAbs ≤ d₀.1.natAbs := by omega
    rw [h1n, h2n] at h21'
    exact Nat.le_of_mul_le_mul_left h21' hmpos
  refine ⟨m, k, ((a : ℤ), (b : ℤ)), by omega, ?_, ?_, ?_, ?_⟩
  · exact Cplus_of_reduced ⟨by simpa using hbpos, by simpa using (show b ≤ a from hle)⟩
  · exact ⟨by simpa using hbpos, by simpa using hle⟩
  · simp only [Primitive]
    rw [Int.gcd_def]
    have ha' : ((a : ℤ)).natAbs = a := Int.natAbs_natCast a
    have hb' : ((b : ℤ)).natAbs = b := Int.natAbs_natCast b
    rw [ha', hb']
    exact nat_gcd_div_gcd_div_gcd d₀.1.natAbs d₀.2.natAbs hmpos
  · have hd₀eq : d₀ = smulZ (m : ℤ) ((a : ℤ), (b : ℤ)) := by
      ext <;> simp [smulZ, hva, hvb]
    rw [hvk, hd₀eq, Mact_iter_smulZ]

/-! ## 4. Uniqueness -/

theorem Mact_iter_gt {d : V} (hd : Cplus d) (j : ℕ) (hj : 0 < j) :
    (Mact^[j] d).1 < (Mact^[j] d).2 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  have hC : Cplus (Mact^[j'] d) := Mact_iter_Cplus hd j'
  have h2 : 0 < (Mact^[j'] d).2 := hC.1
  show (Mact^[j'] d).1 + (Mact^[j'] d).2 < (Mact^[j'] d).1 + 2 * (Mact^[j'] d).2
  omega

theorem decomp_unique {m₁ m₂ : ℕ} {k₁ k₂ : ℕ} {d₁ d₂ : V}
    (hm₂ : 1 ≤ m₂) (hd₁ : Reduced d₁) (hd₂ : Reduced d₂)
    (hp₁ : Primitive d₁) (hp₂ : Primitive d₂)
    (h : smulZ (m₁ : ℤ) (Mact^[k₁] d₁) = smulZ (m₂ : ℤ) (Mact^[k₂] d₂)) :
    m₁ = m₂ ∧ k₁ = k₂ ∧ d₁ = d₂ := by
  have hm₁ : 1 ≤ m₁ := by
    rcases Nat.eq_zero_or_pos m₁ with h0 | hpos
    · exfalso
      have : smulZ (m₁ : ℤ) (Mact^[k₁] d₁) = (0, 0) := by
        rw [h0]; ext <;> simp [smulZ]
      rw [this] at h
      have h2 := congrArg Prod.snd h
      simp only [smulZ_snd] at h2
      have hC : Cplus (Mact^[k₂] d₂) := Mact_iter_Cplus (Cplus_of_reduced hd₂) k₂
      have hb : 0 < (m₂ : ℤ) * (Mact^[k₂] d₂).2 :=
        mul_pos (by exact_mod_cast hm₂) hC.1
      rw [← h2] at hb
      simp at hb
    · exact hpos
  have hC₁ : Cplus (Mact^[k₁] d₁) := Mact_iter_Cplus (Cplus_of_reduced hd₁) k₁
  have hC₂ : Cplus (Mact^[k₂] d₂) := Mact_iter_Cplus (Cplus_of_reduced hd₂) k₂
  -- reduce to a comparison of the exponents
  have hk : k₁ = k₂ := by
    rcases le_total k₂ k₁ with hle | hle
    · -- k₁ ≥ k₂
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
      have h' := congrArg (Minv^[k₂]) h
      rw [Minv_iter_smulZ, Minv_iter_smulZ] at h'
      rw [show k₁ = j + k₂ by omega, Minv_iter_Mact_iter_add, Minv_iter_Mact_iter] at h'
      -- h' : smulZ m₁ (Mact^[j] d₁) = smulZ m₂ d₂
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · rw [hj0] at hj; omega
      · exfalso
        have hgt : (Mact^[j] d₁).1 < (Mact^[j] d₁).2 := Mact_iter_gt (Cplus_of_reduced hd₁) j hjpos
        have h2 := congrArg Prod.snd h'
        have h1 := congrArg Prod.fst h'
        simp only [smulZ_snd, smulZ_fst] at h2 h1
        have hm₁' : (0 : ℤ) < (m₁ : ℤ) := by exact_mod_cast hm₁
        have hlt : (m₁ : ℤ) * (Mact^[j] d₁).1 < (m₁ : ℤ) * (Mact^[j] d₁).2 :=
          mul_lt_mul_of_pos_left hgt hm₁'
        have hd₂le : d₂.2 ≤ d₂.1 := hd₂.2
        have hm₂' : (0 : ℤ) < (m₂ : ℤ) := by exact_mod_cast hm₂
        have hle2 : (m₂ : ℤ) * d₂.2 ≤ (m₂ : ℤ) * d₂.1 :=
          mul_le_mul_of_nonneg_left hd₂le (le_of_lt hm₂')
        rw [← h2, ← h1] at hle2
        omega
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
      have h' := congrArg (Minv^[k₁]) h
      rw [Minv_iter_smulZ, Minv_iter_smulZ] at h'
      rw [show k₂ = j + k₁ by omega, Minv_iter_Mact_iter_add, Minv_iter_Mact_iter] at h'
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · rw [hj0] at hj; omega
      · exfalso
        have hgt : (Mact^[j] d₂).1 < (Mact^[j] d₂).2 := Mact_iter_gt (Cplus_of_reduced hd₂) j hjpos
        have h2 := congrArg Prod.snd h'
        have h1 := congrArg Prod.fst h'
        simp only [smulZ_snd, smulZ_fst] at h2 h1
        have hm₂' : (0 : ℤ) < (m₂ : ℤ) := by exact_mod_cast hm₂
        have hlt : (m₂ : ℤ) * (Mact^[j] d₂).1 < (m₂ : ℤ) * (Mact^[j] d₂).2 :=
          mul_lt_mul_of_pos_left hgt hm₂'
        have hd₁le : d₁.2 ≤ d₁.1 := hd₁.2
        have hm₁' : (0 : ℤ) < (m₁ : ℤ) := by exact_mod_cast hm₁
        have hle2 : (m₁ : ℤ) * d₁.2 ≤ (m₁ : ℤ) * d₁.1 :=
          mul_le_mul_of_nonneg_left hd₁le (le_of_lt hm₁')
        rw [h2, h1] at hle2
        omega
  subst hk
  -- now k₁ = k₂, cancel `M^k`
  have hmul : smulZ (m₁ : ℤ) d₁ = smulZ (m₂ : ℤ) d₂ := by
    have := congrArg (Minv^[k₁]) h
    simpa [Minv_iter_smulZ, Minv_iter_Mact_iter] using this
  have hm_eq : m₁ = m₂ := by
    -- m₂ ∣ m₁ and m₁ ∣ m₂
    have hd1 := congrArg Prod.fst hmul
    have hd2 := congrArg Prod.snd hmul
    simp only [smulZ_fst, smulZ_snd] at hd1 hd2
    have hbez := Int.gcd_eq_gcd_ab d₁.1 d₁.2
    rw [hp₁] at hbez
    have hbez' : d₁.1 * Int.gcdA d₁.1 d₁.2 + d₁.2 * Int.gcdB d₁.1 d₁.2 = 1 := by
      rw [← hbez]; norm_num
    have hdiv : (m₂ : ℤ) ∣ (m₁ : ℤ) := by
      have : (m₁ : ℤ) = (m₂ : ℤ) * d₂.1 * Int.gcdA d₁.1 d₁.2
          + (m₂ : ℤ) * d₂.2 * Int.gcdB d₁.1 d₁.2 := by
        have h1 : (m₁ : ℤ) * d₁.1 = (m₂ : ℤ) * d₂.1 := hd1
        have h2 : (m₁ : ℤ) * d₁.2 = (m₂ : ℤ) * d₂.2 := hd2
        calc (m₁ : ℤ) = (m₁ : ℤ) * (d₁.1 * Int.gcdA d₁.1 d₁.2 + d₁.2 * Int.gcdB d₁.1 d₁.2) := by
              rw [hbez']; ring
          _ = (m₁ : ℤ) * d₁.1 * Int.gcdA d₁.1 d₁.2 + (m₁ : ℤ) * d₁.2 * Int.gcdB d₁.1 d₁.2 := by ring
          _ = (m₂ : ℤ) * d₂.1 * Int.gcdA d₁.1 d₁.2 + (m₂ : ℤ) * d₂.2 * Int.gcdB d₁.1 d₁.2 := by
              rw [h1, h2]
      rw [this]
      exact ⟨d₂.1 * Int.gcdA d₁.1 d₁.2 + d₂.2 * Int.gcdB d₁.1 d₁.2, by ring⟩
    have hbez2 := Int.gcd_eq_gcd_ab d₂.1 d₂.2
    rw [hp₂] at hbez2
    have hbez2' : d₂.1 * Int.gcdA d₂.1 d₂.2 + d₂.2 * Int.gcdB d₂.1 d₂.2 = 1 := by
      rw [← hbez2]; norm_num
    have hdiv' : (m₁ : ℤ) ∣ (m₂ : ℤ) := by
      have : (m₂ : ℤ) = (m₁ : ℤ) * d₁.1 * Int.gcdA d₂.1 d₂.2
          + (m₁ : ℤ) * d₁.2 * Int.gcdB d₂.1 d₂.2 := by
        have h1 : (m₂ : ℤ) * d₂.1 = (m₁ : ℤ) * d₁.1 := hd1.symm
        have h2 : (m₂ : ℤ) * d₂.2 = (m₁ : ℤ) * d₁.2 := hd2.symm
        calc (m₂ : ℤ) = (m₂ : ℤ) * (d₂.1 * Int.gcdA d₂.1 d₂.2 + d₂.2 * Int.gcdB d₂.1 d₂.2) := by
              rw [hbez2']; ring
          _ = (m₂ : ℤ) * d₂.1 * Int.gcdA d₂.1 d₂.2 + (m₂ : ℤ) * d₂.2 * Int.gcdB d₂.1 d₂.2 := by ring
          _ = (m₁ : ℤ) * d₁.1 * Int.gcdA d₂.1 d₂.2 + (m₁ : ℤ) * d₁.2 * Int.gcdB d₂.1 d₂.2 := by
              rw [h1, h2]
      rw [this]
      exact ⟨d₁.1 * Int.gcdA d₂.1 d₂.2 + d₁.2 * Int.gcdB d₂.1 d₂.2, by ring⟩
    obtain ⟨u, hu⟩ := hdiv
    obtain ⟨v', hv'⟩ := hdiv'
    have hm1 : (0 : ℤ) < (m₁ : ℤ) := by exact_mod_cast hm₁
    have hm2 : (0 : ℤ) < (m₂ : ℤ) := by exact_mod_cast hm₂
    have hu_pos : 0 < u := by nlinarith [hu, hm1, hm2]
    have hv_pos : 0 < v' := by nlinarith [hv', hm1, hm2]
    have huv : (u : ℤ) * (v' : ℤ) = 1 := by
      have hstep : (m₁ : ℤ) = (u : ℤ) * ((v' : ℤ) * (m₁ : ℤ)) := by
        calc (m₁ : ℤ) = (m₂ : ℤ) * u := hu
          _ = ((m₁ : ℤ) * v') * u := by rw [hv']
          _ = u * (v' * (m₁ : ℤ)) := by ring
      have h2 : (m₁ : ℤ) * (1 - (u : ℤ) * (v' : ℤ)) = 0 := by linarith [hstep]
      have hne : (m₁ : ℤ) ≠ 0 := ne_of_gt hm1
      have := (mul_eq_zero.mp h2).resolve_left hne
      omega
    have hu_le : u ≤ 1 := by nlinarith [huv, hu_pos, hv_pos]
    have hu1 : u = 1 := by omega
    have hmcast : (m₁ : ℤ) = (m₂ : ℤ) := by rw [hu, hu1]; ring
    exact_mod_cast hmcast
  subst hm_eq
  have hd_eq : d₁ = d₂ := by
    have := hmul
    rw [show (m₁ : ℤ) = ((m₁ : ℕ) : ℤ) from rfl] at this
    ext
    · have := congrArg Prod.fst hmul
      simp only [smulZ_fst] at this
      have hm1 : (m₁ : ℤ) ≠ 0 := by exact_mod_cast (show m₁ ≠ 0 by omega)
      exact mul_left_cancel₀ hm1 this
    · have := congrArg Prod.snd hmul
      simp only [smulZ_snd] at this
      have hm1 : (m₁ : ℤ) ≠ 0 := by exact_mod_cast (show m₁ ≠ 0 by omega)
      exact mul_left_cancel₀ hm1 this
  exact ⟨rfl, rfl, hd_eq⟩

/-! ## 5. Theorem 7.1 (`thm:phi1`) -/

/-- **Theorem 7.1 (`thm:phi1`), corrected chamber hypothesis.**
Every `n` in the positive cone (`N_R(n) > 0`, `n₄ > 0`, `n₀ > 0`) is uniquely `m M^k d` with
`m ≥ 1`, `k ≥ 0` and `d` primitive reduced (`0 < d₀ ≤ d₄`, `gcd(d₄,d₀) = 1`). -/
theorem phi1 (n : V) (hn : Cplus n) :
    ∃ (m : ℕ) (k : ℕ) (d : V), 1 ≤ m ∧ Reduced d ∧ Primitive d ∧
      n = smulZ (m : ℤ) (Mact^[k] d) ∧
      ∀ (m' : ℕ) (k' : ℕ) (d' : V), 1 ≤ m' → Reduced d' → Primitive d' →
        n = smulZ (m' : ℤ) (Mact^[k'] d') → m' = m ∧ k' = k ∧ d' = d := by
  obtain ⟨m, k, d, hm, _, hdR, hp, hEq⟩ := exists_primitive_decomp hn
  refine ⟨m, k, d, hm, hdR, hp, hEq, ?_⟩
  intro m' k' d' hm' hd' hp' h'
  obtain ⟨h1, h2, h3⟩ := decomp_unique (m₁ := m) (k₁ := k) (d₁ := d) (m₂ := m') (k₂ := k')
    (d₂ := d') hm' hdR hd' hp hp' (hEq.symm.trans h')
  exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- The literal hypothesis `N_R(n) > 0, n₀ > 0` of the printed `thm:phi1` is not sufficient:
`n = (−10, 1)` has `N_R(n) = 89 > 0` and `n₀ = 1 > 0`, but is not `m M^k d` with `d` reduced. -/
theorem phi1_literal_false :
    ∃ n : V, 0 < Nf n ∧ 0 < n.2 ∧
      ¬ ∃ (m : ℕ) (k : ℕ) (d : V), 1 ≤ m ∧ Reduced d ∧ n = smulZ (m : ℤ) (Mact^[k] d) := by
  refine ⟨(-10, 1), by norm_num [Nf], by norm_num, ?_⟩
  rintro ⟨m, k, d, hm, hd, hEq⟩
  have hC : Cplus d := Cplus_of_reduced hd
  have hCp : Cplus (Mact^[k] d) := Mact_iter_Cplus hC k
  have hpos : 0 < (smulZ (m : ℤ) (Mact^[k] d)).1 := by
    simp only [smulZ_fst]
    have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    exact mul_pos hm' hCp.2.1
  rw [← hEq] at hpos
  norm_num at hpos

/-! ## 6. The rapidity at `φ`, and the chamber -/

/-- `φ`, the golden ratio. -/
noncomputable def ph : ℝ := goldenRatio

/-- `φ' = 1 − φ = −1/φ`, the conjugate of `φ`. -/
noncomputable def phc : ℝ := 1 - ph

/-- `Δ_φ = 2 log φ`, the logarithm of the fundamental totally positive unit `φ²`. -/
noncomputable def Delta : ℝ := 2 * Real.log ph

theorem ph_sq : ph ^ 2 = ph + 1 := goldenRatio_sq

theorem phc_eq : phc = 1 - ph := rfl

theorem ph_pos : 0 < ph := goldenRatio_pos

theorem ph_gt_one : 1 < ph := one_lt_goldenRatio

theorem phc_neg : phc < 0 := by rw [phc_eq]; have := ph_gt_one; linarith

theorem phc_lt_ph : phc < ph := by rw [phc_eq]; have := ph_gt_one; linarith

theorem ph_mul_phc : ph * phc = -1 := by rw [phc_eq]; nlinarith [ph_sq]

theorem phc_sq : phc ^ 2 = phc + 1 := by rw [phc_eq]; nlinarith [ph_sq]

theorem Delta_pos : 0 < Delta := by
  unfold Delta; have := Real.log_pos ph_gt_one; linarith

theorem phc_sq_eq_inv : phc ^ 2 = 1 / ph ^ 2 := by
  have h := ph_mul_phc
  have hp : ph ≠ 0 := ne_of_gt ph_pos
  field_simp
  nlinarith [h]

/-- The two embeddings `n₄ + φ n₀` and `n₄ + φ' n₀` multiply to `N_R(n)`. -/
theorem Nf_cast (v : V) :
    ((Nf v : ℤ) : ℝ) = ((v.1 : ℝ) + ph * v.2) * ((v.1 : ℝ) + phc * v.2) := by
  have h : ph ^ 2 = ph + 1 := ph_sq
  simp only [Nf, phc_eq]
  push_cast
  nlinarith [h]

theorem phc_irrational : Irrational phc := by
  intro h
  obtain ⟨q, hq⟩ := h
  apply goldenRatio_irrational
  rw [phc_eq] at hq
  have hq' : ph = 1 - (q : ℝ) := by linarith
  refine ⟨1 - q, ?_⟩
  show ((1 - q : ℚ) : ℝ) = ph
  rw [hq']
  push_cast
  ring

theorem emb_ne_zero_gen {x : ℝ} (hx : Irrational x) {a b : ℤ} (h : (a : ℝ) + x * b = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    apply hx
    refine ⟨-(a : ℚ) / (b : ℚ), ?_⟩
    have hx' : x = -((a : ℝ)) / (b : ℝ) := by
      field_simp
      linarith
    rw [hx']
    push_cast
    ring
  subst hb
  simpa using h

theorem emb_ne_zero {a b : ℤ} (h : (a : ℝ) + ph * b = 0) : a = 0 ∧ b = 0 :=
  emb_ne_zero_gen goldenRatio_irrational h

theorem embc_ne_zero {a b : ℤ} (h : (a : ℝ) + phc * b = 0) : a = 0 ∧ b = 0 :=
  emb_ne_zero_gen phc_irrational h

/-- The rapidity `ϑ(n) = ½ log((n₄ + φ n₀)/(n₄ + φ' n₀))`. -/
noncomputable def rap (v : V) : ℝ :=
  (1 / 2) * Real.log (((v.1 : ℝ) + ph * v.2) / ((v.1 : ℝ) + phc * v.2))

theorem rap_neg (v : V) : rap (-v.1, -v.2) = rap v := by
  unfold rap
  have h1 : ((-v.1 : ℤ) : ℝ) + ph * ((-v.2 : ℤ) : ℝ) = -((v.1 : ℝ) + ph * v.2) := by
    push_cast; ring
  have h2 : ((-v.1 : ℤ) : ℝ) + phc * ((-v.2 : ℤ) : ℝ) = -((v.1 : ℝ) + phc * v.2) := by
    push_cast; ring
  rw [h1, h2, neg_div_neg_eq]

theorem Nf_neg (v : V) : Nf (-v.1, -v.2) = Nf v := by
  simp only [Nf]; ring

/-- The numerator and denominator of the rapidity ratio are positive in `C⁺`. -/
theorem emb_pos_of_Cplus {v : V} (h : Cplus v) :
    0 < (v.1 : ℝ) + ph * v.2 ∧ 0 < (v.1 : ℝ) + phc * v.2 := by
  obtain ⟨h2, h1, hN⟩ := h
  have hN' : 0 < ((v.1 : ℝ) + ph * v.2) * ((v.1 : ℝ) + phc * v.2) := by
    rw [← Nf_cast]; exact_mod_cast hN
  have h1' : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast h1
  have h2' : (0 : ℝ) < (v.2 : ℝ) := by exact_mod_cast h2
  have hnum : 0 < (v.1 : ℝ) + ph * v.2 := by nlinarith [ph_pos]
  have hden : 0 < (v.1 : ℝ) + phc * v.2 := by
    rcases lt_trichotomy ((v.1 : ℝ) + phc * v.2) 0 with hlt | heq | hgt
    · nlinarith [hN', hnum, hlt]
    · rw [heq] at hN'; simp at hN'
    · exact hgt
  exact ⟨hnum, hden⟩

/-- `ϑ(M n) = ϑ(n) + Δ_φ` (on the cone `N_R > 0`). -/
theorem rap_Mact (v : V) (hN : 0 < Nf v) : rap (Mact v) = rap v + Delta := by
  have hN' : 0 < ((v.1 : ℝ) + ph * v.2) * ((v.1 : ℝ) + phc * v.2) := by
    rw [← Nf_cast]; exact_mod_cast hN
  have hnum : ((v.1 : ℝ) + ph * v.2) ≠ 0 := fun h0 => by
    obtain ⟨ha, hb⟩ := emb_ne_zero h0
    have hz : Nf v = 0 := by simp [Nf, ha, hb]
    rw [hz] at hN; exact lt_irrefl _ hN
  have hden : ((v.1 : ℝ) + phc * v.2) ≠ 0 := fun h0 => by
    obtain ⟨ha, hb⟩ := embc_ne_zero h0
    have hz : Nf v = 0 := by simp [Nf, ha, hb]
    rw [hz] at hN; exact lt_irrefl _ hN
  have hratio_ne : ((v.1 : ℝ) + ph * v.2) / ((v.1 : ℝ) + phc * v.2) ≠ 0 :=
    div_ne_zero hnum hden
  have h3 : ph ^ 3 = 2 * ph + 1 := by
    calc ph ^ 3 = ph * ph ^ 2 := by ring
      _ = ph * (ph + 1) := by rw [ph_sq]
      _ = 2 * ph + 1 := by nlinarith [ph_sq]
  have h3c : phc ^ 3 = 2 * phc + 1 := by
    calc phc ^ 3 = phc * phc ^ 2 := by ring
      _ = phc * (phc + 1) := by rw [phc_sq]
      _ = 2 * phc + 1 := by nlinarith [phc_sq]
  have h1 : ((Mact v).1 : ℝ) + ph * (Mact v).2 = ph ^ 2 * ((v.1 : ℝ) + ph * v.2) := by
    simp only [Mact_fst, Mact_snd]; push_cast
    linear_combination (-(v.1 : ℝ)) * ph_sq + (-(v.2 : ℝ)) * h3
  have h2 : ((Mact v).1 : ℝ) + phc * (Mact v).2 = phc ^ 2 * ((v.1 : ℝ) + phc * v.2) := by
    simp only [Mact_fst, Mact_snd]; push_cast
    linear_combination (-(v.1 : ℝ)) * phc_sq + (-(v.2 : ℝ)) * h3c
  have hpc2 : phc ^ 2 = 1 / ph ^ 2 := phc_sq_eq_inv
  have hph2 : ph ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ph_pos)
  have hstep : (ph ^ 2 * ((v.1 : ℝ) + ph * v.2)) / (phc ^ 2 * ((v.1 : ℝ) + phc * v.2))
      = ph ^ 4 * (((v.1 : ℝ) + ph * v.2) / ((v.1 : ℝ) + phc * v.2)) := by
    rw [hpc2]
    field_simp
  unfold rap Delta
  rw [h1, h2, hstep, Real.log_mul (pow_ne_zero 4 (ne_of_gt ph_pos)) hratio_ne,
    Real.log_pow]
  ring

/-- In `C⁺` the rapidity is positive. -/
theorem rap_pos_of_Cplus {v : V} (h : Cplus v) : 0 < rap v := by
  obtain ⟨hnum, hden⟩ := emb_pos_of_Cplus h
  unfold rap
  apply mul_pos (by norm_num)
  apply Real.log_pos
  rw [one_lt_div hden]
  have h2 : (0 : ℝ) < (v.2 : ℝ) := by exact_mod_cast h.1
  have hp := phc_lt_ph
  nlinarith

/-- From a positive half-log of a positive number, that number exceeds `1`. -/
theorem one_lt_of_half_log_pos {x : ℝ} (hx : 0 < x) (h : 0 < (1 / 2) * Real.log x) : 1 < x := by
  have h1 : 0 < Real.log x := by linarith
  exact (Real.log_pos_iff (le_of_lt hx)).1 h1

/-- `ϑ(d) ≤ Δ_φ ↔ d₀ ≤ d₄` in the positive cone. -/
theorem rap_le_Delta_iff {v : V} (h : Cplus v) : rap v ≤ Delta ↔ v.2 ≤ v.1 := by
  obtain ⟨hnum, hden⟩ := emb_pos_of_Cplus h
  have hp := ph_pos
  have hph4 : ph ^ 4 = 3 * ph + 2 := by nlinarith [ph_sq]
  have hD : Delta = (1 / 2) * Real.log (ph ^ 4) := by
    unfold Delta; rw [Real.log_pow]; ring
  have hrpos : 0 < ((v.1 : ℝ) + ph * v.2) / ((v.1 : ℝ) + phc * v.2) := div_pos hnum hden
  have hkey : rap v ≤ Delta ↔ ((v.1 : ℝ) + ph * v.2) / ((v.1 : ℝ) + phc * v.2) ≤ ph ^ 4 := by
    rw [hD]
    unfold rap
    constructor
    · intro hle
      have h1 : Real.log (((v.1 : ℝ) + ph * v.2) / ((v.1 : ℝ) + phc * v.2))
          ≤ Real.log (ph ^ 4) := by linarith
      exact (Real.log_le_log_iff hrpos (pow_pos ph_pos 4)).1 h1
    · intro hle
      have h1 := (Real.log_le_log_iff hrpos (pow_pos ph_pos 4)).2 hle
      linarith
  rw [hkey, div_le_iff₀ hden, hph4]
  have hrhs : (3 * ph + 2) * ((v.1 : ℝ) + phc * v.2)
      = (3 * ph + 2) * (v.1 : ℝ) - (2 * ph + 1) * (v.2 : ℝ) := by
    rw [phc_eq]
    linear_combination (-3 * (v.2 : ℝ)) * ph_sq
  rw [hrhs]
  constructor
  · intro hle
    have h3 : (0 : ℝ) < 3 * ph + 1 := by linarith
    have hfac : (3 * ph + 1) * ((v.2 : ℝ) - (v.1 : ℝ)) ≤ 0 := by nlinarith
    have hvv : (v.2 : ℝ) ≤ (v.1 : ℝ) := by nlinarith
    exact_mod_cast hvv
  · intro hle
    have hvv : (v.2 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hle
    have : (0 : ℝ) < 3 * ph + 1 := by linarith
    nlinarith

/-- Reduced directions have `0 < ϑ(d) ≤ Δ_φ`. -/
theorem reduced_rapidity {d : V} (hd : Reduced d) : 0 < rap d ∧ rap d ≤ Delta :=
  ⟨rap_pos_of_Cplus (Cplus_of_reduced hd),
    (rap_le_Delta_iff (Cplus_of_reduced hd)).2 hd.2⟩

/-- The chamber `{N_R > 0, ϑ > 0}` is the disjoint union of the positive cone `C⁺` and its
mirror `−C⁺`. -/
theorem chamber_iff (v : V) :
    (0 < Nf v ∧ 0 < rap v) ↔ Cplus v ∨ Cplus (-v.1, -v.2) := by
  constructor
  · rintro ⟨hN, hrap⟩
    have hN' : 0 < ((v.1 : ℝ) + ph * v.2) * ((v.1 : ℝ) + phc * v.2) := by
      rw [← Nf_cast]; exact_mod_cast hN
    have hnum : ((v.1 : ℝ) + ph * v.2) ≠ 0 := fun h0 => by
      obtain ⟨ha, hb⟩ := emb_ne_zero h0
      have hz : Nf v = 0 := by simp [Nf, ha, hb]
      rw [hz] at hN; exact lt_irrefl _ hN
    have hden : ((v.1 : ℝ) + phc * v.2) ≠ 0 := fun h0 => by
      obtain ⟨ha, hb⟩ := embc_ne_zero h0
      have hz : Nf v = 0 := by simp [Nf, ha, hb]
      rw [hz] at hN; exact lt_irrefl _ hN
    have hrpos : 0 < ((v.1 : ℝ) + ph * v.2) / ((v.1 : ℝ) + phc * v.2) := by
      rcases lt_or_gt_of_ne hnum with h | h
      · have hd : (v.1 : ℝ) + phc * v.2 < 0 := by nlinarith [hN', h]
        rw [← neg_div_neg_eq]; exact div_pos (by linarith) (by linarith)
      · have hd : (0 : ℝ) < (v.1 : ℝ) + phc * v.2 := by nlinarith [hN', h]
        exact div_pos h hd
    have hgt1 : 1 < ((v.1 : ℝ) + ph * v.2) / ((v.1 : ℝ) + phc * v.2) := by
      apply one_lt_of_half_log_pos hrpos
      unfold rap at hrap
      exact hrap
    rcases lt_or_gt_of_ne hnum with hneg | hpos
    · right
      have hdenneg : (v.1 : ℝ) + phc * v.2 < 0 := by nlinarith [hN', hneg]
      have hv : (v.1 : ℝ) + ph * v.2 < (v.1 : ℝ) + phc * v.2 := by
        have := mul_lt_mul_of_neg_right hgt1 hdenneg
        rw [div_mul_cancel₀ _ (ne_of_lt hdenneg), one_mul] at this
        exact this
      have hb : (v.2 : ℝ) < 0 := by nlinarith [phc_lt_ph]
      have ha : (v.1 : ℝ) < 0 := by
        have : (0 : ℝ) < phc * (v.2 : ℝ) := mul_pos_of_neg_of_neg phc_neg hb
        linarith
      refine ⟨?_, ?_, ?_⟩
      · have : (0 : ℝ) < -(v.2 : ℝ) := by linarith
        push_cast; exact_mod_cast this
      · have : (0 : ℝ) < -(v.1 : ℝ) := by linarith
        push_cast; exact_mod_cast this
      · rw [Nf_neg]; exact hN
    · left
      have hdenpos : (0 : ℝ) < (v.1 : ℝ) + phc * v.2 := by nlinarith [hN', hpos]
      have hv : (v.1 : ℝ) + phc * v.2 < (v.1 : ℝ) + ph * v.2 := by
        have := mul_lt_mul_of_pos_right hgt1 hdenpos
        rw [div_mul_cancel₀ _ (ne_of_gt hdenpos), one_mul] at this
        exact this
      have hb : (0 : ℝ) < (v.2 : ℝ) := by nlinarith [phc_lt_ph]
      have ha : (0 : ℝ) < (v.1 : ℝ) := by
        have : phc * (v.2 : ℝ) < 0 := mul_neg_of_neg_of_pos phc_neg hb
        linarith
      exact ⟨by exact_mod_cast hb, by exact_mod_cast ha, hN⟩
  · rintro (h | h)
    · exact ⟨h.2.2, rap_pos_of_Cplus h⟩
    · refine ⟨by rw [← Nf_neg]; exact h.2.2, ?_⟩
      rw [← rap_neg]; exact rap_pos_of_Cplus h

/-! ## 7. The `m`-sums: `∑_{m even} m⁻⁶ = 2⁻⁶ ζ(6)` -/

/-- `ζ(6) = ∑_{m ≥ 1} m⁻⁶` (the real series; the `m = 0` term is `0`). -/
noncomputable def zeta6 : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ)

theorem summable_pow6 : Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) := by
  have h : Summable (fun m : ℕ => ((m : ℝ) ^ 6)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  exact h.congr (fun m => by
    rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast])

theorem one_le_zeta6 : 1 ≤ zeta6 := by
  unfold zeta6
  have h := Summable.sum_le_tsum (f := fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) {1}
    (fun i hi => by positivity) summable_pow6
  simpa using h

theorem zeta6_pos : 0 < zeta6 := lt_of_lt_of_le one_pos one_le_zeta6

theorem zeta6_ne_zero : zeta6 ≠ 0 := ne_of_gt zeta6_pos

/-- `ℕ ≃ {m | q ∣ m}` via `j ↦ q * j`. -/
def dvdEquiv (q : ℕ) (hq : 0 < q) : ℕ ≃ ↥{m : ℕ | q ∣ m} where
  toFun j := ⟨q * j, dvd_mul_right q j⟩
  invFun m := m.1 / q
  left_inv j := Nat.mul_div_cancel_left j hq
  right_inv m := by
    apply Subtype.ext
    show q * (m.1 / q) = m.1
    exact Nat.mul_div_cancel' m.2

/-- The divisibility reindexing `∑_{q ∣ m} f m = ∑_j f (q j)`, for any `f`. -/
theorem tsum_dvd_indicator (q : ℕ) (hq : 0 < q) (f : ℕ → ℝ) :
    (∑' m : ℕ, if q ∣ m then f m else 0) = ∑' j : ℕ, f (q * j) := by
  have hset : (∑' m : ℕ, if q ∣ m then f m else 0)
      = ∑' m : ↥{m : ℕ | q ∣ m}, f (m : ℕ) := by
    rw [tsum_subtype (s := {m : ℕ | q ∣ m}) (f := f)]
    exact tsum_congr (fun m => by simp [Set.indicator_apply])
  rw [hset, ← Equiv.tsum_eq (dvdEquiv q hq) (fun b => f (b : ℕ))]
  exact tsum_congr (fun j => rfl)

/-- The multiples law `∑_{q ∣ m} m⁻⁶ = q⁻⁶ ζ(6)`. -/
theorem multiples_law (q : ℕ) (hq : 0 < q) :
    (∑' m : ℕ, if q ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0)
      = (q : ℝ) ^ (-6 : ℤ) * zeta6 := by
  rw [tsum_dvd_indicator q hq]
  have hpoint : ∀ j : ℕ,
      ((q * j : ℕ) : ℝ) ^ (-6 : ℤ) = (q : ℝ) ^ (-6 : ℤ) * ((j : ℝ) ^ (-6 : ℤ)) := by
    intro j
    rw [Nat.cast_mul, mul_zpow]
  calc (∑' j : ℕ, ((q * j : ℕ) : ℝ) ^ (-6 : ℤ))
      = ∑' j : ℕ, (q : ℝ) ^ (-6 : ℤ) * ((j : ℝ) ^ (-6 : ℤ)) := tsum_congr hpoint
    _ = (q : ℝ) ^ (-6 : ℤ) * zeta6 := tsum_mul_left

theorem summable_even : Summable (fun m : ℕ => if 2 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0) :=
  Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
    (fun m => by split_ifs <;> [exact le_rfl; positivity]) summable_pow6

theorem even_mass : (∑' m : ℕ, if 2 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0) = (1 / 64) * zeta6 := by
  rw [multiples_law 2 (by norm_num)]
  norm_num

theorem odd_mass :
    (∑' m : ℕ, if ¬ (2 ∣ m) then (m : ℝ) ^ (-6 : ℤ) else 0) = (63 / 64) * zeta6 := by
  have hsub := summable_pow6.tsum_sub summable_even
  have hpoint : (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) - (if 2 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0))
      = (fun m : ℕ => if ¬ (2 ∣ m) then (m : ℝ) ^ (-6 : ℤ) else 0) := by
    funext m; by_cases h : 2 ∣ m <;> simp [h]
  rw [hpoint, even_mass] at hsub
  change (∑' m : ℕ, if ¬ (2 ∣ m) then (m : ℝ) ^ (-6 : ℤ) else 0)
    = zeta6 - (1 / 64) * zeta6 at hsub
  linarith

/-! ## 8. Characters mod 2, the ladder mean `−1/3`, the four-atom law, `ρ` -/

abbrev G2 := ZMod 2 × ZMod 2

/-- `M mod 2 = [[1,1],[1,0]]` on `(n₄, n₀)`. -/
def Mcls (g : G2) : G2 := (g.1 + g.2, g.1)

/-- The class of an integer vector mod 2. -/
def classOf (v : V) : G2 := ((v.1 : ZMod 2), (v.2 : ZMod 2))

/-- The character `χ_a(x) = (−1)^{a·x}` of `(ℤ/2)²`. -/
def chi (a g : G2) : ℝ := if a.1 * g.1 + a.2 * g.2 = 0 then 1 else -1

/-- `(−1)^{N_R(n)}` on classes mod 2 (the twist `(−1)^{Q_0}` of `cor:phi`). -/
def Q0 (g : G2) : ℝ := if g.1 * g.1 + g.1 * g.2 + g.2 * g.2 = 0 then 1 else -1

theorem classOf_zero : classOf (0, 0) = 0 := by decide

theorem classOf_Mact (v : V) : classOf (Mact v) = Mcls (classOf v) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext
  · show ((v.1 + v.2 : ℤ) : ZMod 2) = (v.1 : ZMod 2) + (v.2 : ZMod 2)
    push_cast; ring
  · show ((v.1 + 2 * v.2 : ℤ) : ZMod 2) = (v.1 : ZMod 2)
    push_cast
    rw [h2]; ring

theorem classOf_Mact_iter (k : ℕ) (v : V) :
    classOf (Mact^[k] v) = Mcls^[k] (classOf v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', classOf_Mact, ih]

theorem classOf_smulZ_even {m : ℤ} (hm : (2 : ℤ) ∣ m) (v : V) : classOf (smulZ m v) = 0 := by
  obtain ⟨q, rfl⟩ := hm
  ext
  · show (((2 * q * v.1 : ℤ) : ZMod 2)) = 0
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2]; ring
  · show (((2 * q * v.2 : ℤ) : ZMod 2)) = 0
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2]; ring

theorem classOf_smulZ_odd {m : ℤ} (hm : ¬ (2 : ℤ) ∣ m) (v : V) :
    classOf (smulZ m v) = classOf v := by
  have h : m = 2 * (m / 2) + 1 := by omega
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext
  · show (((m * v.1 : ℤ) : ZMod 2)) = ((v.1 : ℤ) : ZMod 2)
    rw [h]; push_cast; rw [h2]; ring
  · show (((m * v.2 : ℤ) : ZMod 2)) = ((v.2 : ℤ) : ZMod 2)
    rw [h]; push_cast; rw [h2]; ring

theorem Mcls_zero : Mcls 0 = 0 := by decide

theorem Mcls_cube (g : G2) : Mcls (Mcls (Mcls g)) = g := by
  revert g; decide

theorem Mcls_iter_three (g : G2) : Mcls^[3] g = g := by
  show Mcls (Mcls (Mcls g)) = g
  exact Mcls_cube g

theorem Mcls_iter_mul_three (q : ℕ) (g : G2) : Mcls^[3 * q] g = g := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [show 3 * (q + 1) = 3 * q + 3 by ring, Function.iterate_add_apply,
        Mcls_iter_three, ih]

theorem Mcls_cube_ne_zero {g : G2} (hg : g ≠ 0) : Mcls g ≠ 0 := by
  intro h
  apply hg
  have := Mcls_cube g
  rw [← this, h]
  decide

theorem Mcls_cube2_ne_zero {g : G2} (hg : g ≠ 0) : Mcls (Mcls g) ≠ 0 := by
  intro h
  apply hg
  have := Mcls_cube g
  rw [← this, h, Mcls_zero]

theorem ne_zero_cases {g : G2} (hg : g ≠ 0) : g = (1, 0) ∨ g = (0, 1) ∨ g = (1, 1) := by
  revert g
  decide

theorem chi_of_dot_zero {a g : G2} (h : a.1 * g.1 + a.2 * g.2 = 0) : chi a g = 1 := by
  simp [chi, h]

theorem chi_of_dot_ne {a g : G2} (h : a.1 * g.1 + a.2 * g.2 ≠ 0) : chi a g = -1 := by
  simp [chi, h]

/-- For `a ≠ 0`, the only nonzero class orthogonal to `a` is `(a₂, a₁)`. -/
theorem dot_zero_iff (a g : G2) (ha : a ≠ 0) (hg : g ≠ 0) :
    (a.1 * g.1 + a.2 * g.2 = 0) ↔ g = (a.2, a.1) := by
  revert a g
  decide

theorem sum_chi_nonzero (a : G2) (ha : a ≠ 0) :
    chi a (1, 0) + chi a (0, 1) + chi a (1, 1) = -1 := by
  obtain rfl | rfl | rfl := ne_zero_cases ha
  · rw [chi_of_dot_ne (a := (1, 0)) (g := (1, 0)) (by decide),
      chi_of_dot_zero (a := (1, 0)) (g := (0, 1)) (by decide),
      chi_of_dot_ne (a := (1, 0)) (g := (1, 1)) (by decide)]
    norm_num
  · rw [chi_of_dot_zero (a := (0, 1)) (g := (1, 0)) (by decide),
      chi_of_dot_ne (a := (0, 1)) (g := (0, 1)) (by decide),
      chi_of_dot_ne (a := (0, 1)) (g := (1, 1)) (by decide)]
    norm_num
  · rw [chi_of_dot_ne (a := (1, 1)) (g := (1, 0)) (by decide),
      chi_of_dot_ne (a := (1, 1)) (g := (0, 1)) (by decide),
      chi_of_dot_zero (a := (1, 1)) (g := (1, 1)) (by decide)]
    norm_num

/-- **The ladder mean of a nontrivial character at `φ` is `−1/3`** (class-level form:
one period of `M` on the three nonzero classes sums to `−1`). -/
theorem sum_chi_triple {a g : G2} (ha : a ≠ 0) (hg : g ≠ 0) :
    chi a g + chi a (Mcls g) + chi a (Mcls (Mcls g)) = -1 := by
  have h1 : chi a g + chi a (Mcls g) + chi a (Mcls (Mcls g))
      = chi a (1, 0) + chi a (0, 1) + chi a (1, 1) := by
    obtain rfl | rfl | rfl := ne_zero_cases hg
    · have hA : Mcls (1, 0) = (1, 1) := by decide
      have hB : Mcls (1, 1) = (0, 1) := by decide
      rw [hA, hB]; ring
    · have hA : Mcls (0, 1) = (1, 0) := by decide
      have hB : Mcls (1, 0) = (1, 1) := by decide
      rw [hA, hB]; ring
    · have hA : Mcls (1, 1) = (0, 1) := by decide
      have hB : Mcls (0, 1) = (1, 0) := by decide
      rw [hA, hB]; ring
  rw [h1]
  exact sum_chi_nonzero a ha

theorem chi_zero_right (a : G2) : chi a 0 = 1 := by
  simp [chi]

theorem phi_rho_character_values {a g : G2} (ha : a ≠ 0) (hg : g ≠ 0) :
    (1 / 3 : ℝ) * (chi a g + chi a (Mcls g) + chi a (Mcls (Mcls g))) = -1 / 3 := by
  rw [sum_chi_triple ha hg]; norm_num

theorem Q0_zero : Q0 0 = 1 := by norm_num [Q0]

theorem Q0_ne_zero {g : G2} (hg : g ≠ 0) : Q0 g = -1 := by
  obtain rfl | rfl | rfl := ne_zero_cases hg
  · have h : ¬ ((1 : ZMod 2) * 1 + 1 * 0 + 0 * 0 = 0) := by decide
    unfold Q0; rw [if_neg h]
  · have h : ¬ ((0 : ZMod 2) * 0 + 0 * 1 + 1 * 1 = 0) := by decide
    unfold Q0; rw [if_neg h]
  · have h : ¬ ((1 : ZMod 2) * 1 + 1 * 1 + 1 * 1 = 0) := by decide
    unfold Q0; rw [if_neg h]

theorem avg_orbit_eq (f : G2 → ℝ) {g : G2} (hg : g ≠ 0) :
    (1 / 3 : ℝ) * (f g + f (Mcls g) + f (Mcls (Mcls g)))
      = (1 / 3 : ℝ) * (f (1, 0) + f (0, 1) + f (1, 1)) := by
  obtain rfl | rfl | rfl := ne_zero_cases hg
  · have h1 : Mcls (1, 0) = (1, 1) := by decide
    have h2 : Mcls (1, 1) = (0, 1) := by decide
    rw [h1, h2]; ring
  · have h1 : Mcls (0, 1) = (1, 0) := by decide
    have h2 : Mcls (1, 0) = (1, 1) := by decide
    rw [h1, h2]; ring
  · have h1 : Mcls (1, 1) = (0, 1) := by decide
    have h2 : Mcls (0, 1) = (1, 0) := by decide
    rw [h1, h2]; ring

/-- **The `m`-weighted ladder average of a class-mod-2 twist.**
For a class function `f` and a primitive direction `d` (nonzero class), the `m`-average over
the ladder, averaged over one period `j < 3` of `M`, is `(1/64) f(0) + (63/64) q(f)`, where
`q(f) = (1/3) ∑_{j<3} f(M^j g)`. -/
theorem ladder_twist_average (f : G2 → ℝ) {d : V} (_hd : classOf d ≠ 0) :
    (1 / zeta6) * (∑' m : ℕ, ((m : ℝ) ^ (-6 : ℤ)) *
        ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (classOf (smulZ (m : ℤ) (Mact^[j] d)))))
      = (1 / 64) * f 0
        + (63 / 64) * ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (Mcls^[j] (classOf d))) := by
  set g := classOf d with hgdef
  set B := (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (Mcls^[j] g) with hBdef
  -- pointwise split by the parity of `m`
  have hval : ∀ m : ℕ,
      ((m : ℝ) ^ (-6 : ℤ)) * ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
          f (classOf (smulZ (m : ℤ) (Mact^[j] d))))
        = (if 2 ∣ m then ((m : ℝ) ^ (-6 : ℤ)) * f 0 else 0)
          + (if ¬ (2 ∣ m) then ((m : ℝ) ^ (-6 : ℤ)) * B else 0) := by
    intro m
    have hclass : ∀ j : ℕ, classOf (smulZ (m : ℤ) (Mact^[j] d))
        = if 2 ∣ m then 0 else Mcls^[j] g := by
      intro j
      by_cases h2 : 2 ∣ m
      · have h2' : (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h2
        rw [if_pos h2, classOf_smulZ_even h2']
      · have h2' : ¬ ((2 : ℤ) ∣ (m : ℤ)) := by exact_mod_cast h2
        rw [if_neg h2, classOf_smulZ_odd h2', classOf_Mact_iter, hgdef]
    by_cases h2 : 2 ∣ m
    · rw [if_pos h2, if_neg (by simp [h2]), add_zero]
      have hsum : ∑ j ∈ Finset.range 3, f (classOf (smulZ (m : ℤ) (Mact^[j] d)))
          = 3 * f 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero]
        simp only [hclass, if_pos h2]
        ring
      rw [hsum]; ring
    · rw [if_neg h2, if_pos (by simp [h2]), zero_add]
      have hsum : ∑ j ∈ Finset.range 3, f (classOf (smulZ (m : ℤ) (Mact^[j] d)))
          = ∑ j ∈ Finset.range 3, f (Mcls^[j] g) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hclass j, if_neg h2]
      rw [hsum, hBdef]
  have hsummableA : Summable (fun m : ℕ =>
      if 2 ∣ m then ((m : ℝ) ^ (-6 : ℤ)) * f 0 else 0) := by
    have : (fun m : ℕ => if 2 ∣ m then ((m : ℝ) ^ (-6 : ℤ)) * f 0 else 0)
        = (fun m : ℕ => f 0 * (if 2 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0)) := by
      funext m; split_ifs <;> ring
    rw [this]
    exact summable_even.mul_left _
  have hsummableC : Summable (fun m : ℕ =>
      if ¬ (2 ∣ m) then ((m : ℝ) ^ (-6 : ℤ)) * B else 0) := by
    have hodd : Summable (fun m : ℕ => if ¬ (2 ∣ m) then (m : ℝ) ^ (-6 : ℤ) else 0) := by
      have h := summable_pow6.sub summable_even
      refine h.congr (fun m => ?_)
      by_cases h2 : 2 ∣ m <;> simp [h2]
    have : (fun m : ℕ => if ¬ (2 ∣ m) then ((m : ℝ) ^ (-6 : ℤ)) * B else 0)
        = (fun m : ℕ => B * (if ¬ (2 ∣ m) then (m : ℝ) ^ (-6 : ℤ) else 0)) := by
      funext m; split_ifs <;> ring
    rw [this]
    exact hodd.mul_left _
  have htsum : (∑' m : ℕ, ((m : ℝ) ^ (-6 : ℤ)) * ((1 / 3 : ℝ) *
      ∑ j ∈ Finset.range 3, f (classOf (smulZ (m : ℤ) (Mact^[j] d)))))
      = (∑' m : ℕ, if 2 ∣ m then ((m : ℝ) ^ (-6 : ℤ)) * f 0 else 0)
        + (∑' m : ℕ, if ¬ (2 ∣ m) then ((m : ℝ) ^ (-6 : ℤ)) * B else 0) := by
    rw [← hsummableA.tsum_add hsummableC]
    exact tsum_congr hval
  rw [htsum]
  have hA : (∑' m : ℕ, if 2 ∣ m then ((m : ℝ) ^ (-6 : ℤ)) * f 0 else 0)
      = (1 / 64) * zeta6 * f 0 := by
    have : (∑' m : ℕ, if 2 ∣ m then ((m : ℝ) ^ (-6 : ℤ)) * f 0 else 0)
        = f 0 * (∑' m : ℕ, if 2 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0) := by
      rw [← tsum_mul_left]
      exact tsum_congr (fun m => by split_ifs <;> ring)
    rw [this, even_mass]; ring
  have hC : (∑' m : ℕ, if ¬ (2 ∣ m) then ((m : ℝ) ^ (-6 : ℤ)) * B else 0)
      = (63 / 64) * zeta6 * B := by
    have : (∑' m : ℕ, if ¬ (2 ∣ m) then ((m : ℝ) ^ (-6 : ℤ)) * B else 0)
        = B * (∑' m : ℕ, if ¬ (2 ∣ m) then (m : ℝ) ^ (-6 : ℤ) else 0) := by
      rw [← tsum_mul_left]
      exact tsum_congr (fun m => by split_ifs <;> ring)
    rw [this, odd_mass]; ring
  rw [hA, hC]
  field_simp [zeta6_ne_zero]

/-- **The ladder mean at `φ` is `−1/3`.** For a nontrivial character `χ_a` and a primitive
direction `d` (nonzero class mod 2), the partial sums over `k < N` satisfy
`∑_{k<N} χ_a(classOf(M^k d)) = −N/3 + O(1)`; hence `(1/N) ∑_{k<N} → −1/3`. -/
theorem ladderSum_chi_block (a : G2) (ha : a ≠ 0) {d : V} (hd : classOf d ≠ 0) (q : ℕ) :
    ∑ k ∈ Finset.range (3 * q), chi a (classOf (Mact^[k] d)) = -(q : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hsplit : Finset.range (3 * (q + 1))
          = Finset.range (3 * q) ∪ Finset.Ico (3 * q) (3 * q + 3) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union (by
        simp only [Finset.disjoint_left, Finset.mem_range, Finset.mem_Ico]; omega), ih]
      have hIco : Finset.Ico (3 * q) (3 * q + 3) = {3 * q, 3 * q + 1, 3 * q + 2} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]
      have h3q : classOf (Mact^[3 * q] d) = classOf d := by
        rw [classOf_Mact_iter]; exact Mcls_iter_mul_three q _
      have h3q1 : classOf (Mact^[3 * q + 1] d) = Mcls (classOf d) := by
        rw [classOf_Mact_iter, show 3 * q + 1 = 1 + 3 * q by omega,
          Function.iterate_add_apply, Mcls_iter_mul_three]
        rfl
      have h3q2 : classOf (Mact^[3 * q + 2] d) = Mcls (Mcls (classOf d)) := by
        rw [classOf_Mact_iter, show 3 * q + 2 = 2 + 3 * q by omega,
          Function.iterate_add_apply, Mcls_iter_mul_three]
        rfl
      rw [h3q, h3q1, h3q2]
      have h := sum_chi_triple ha hd
      push_cast
      linarith

/-- The ladder mean of a nontrivial character at `φ`: `(1/N) ∑_{k<N} → −1/3`. -/
theorem ladderMean_chi (a : G2) (ha : a ≠ 0) {d : V} (hd : classOf d ≠ 0) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range N, chi a (classOf (Mact^[k] d)))
      atTop (𝓝 (-1 / 3)) := by
  set f : ℕ → ℝ := fun k => chi a (classOf (Mact^[k] d)) with hf
  -- each term is `±1`
  have hterm : ∀ k : ℕ, |f k| = 1 := by
    intro k
    simp only [hf, chi]
    split_ifs <;> norm_num
  -- the tail of a block of three is bounded by `2`
  have hrem2 : ∀ r : ℕ, r ≤ 2 → |∑ k ∈ Finset.range r, f k| ≤ 2 := by
    intro r hr
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr' with rfl | rfl | rfl
    · norm_num
    · rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h := hterm 0
      rw [h]; norm_num
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h0 := hterm 0
      have h1 := hterm 1
      calc |f 0 + f 1| ≤ |f 0| + |f 1| := abs_add_le _ _
        _ = 2 := by rw [h0, h1]; norm_num
  -- periodicity: `f (3 q + j) = f j`
  have hper : ∀ q j : ℕ, f (3 * q + j) = f j := by
    intro q j
    simp only [hf]
    have hclass : classOf (Mact^[3 * q + j] d) = classOf (Mact^[j] d) := by
      rw [classOf_Mact_iter, classOf_Mact_iter, show 3 * q + j = j + 3 * q by omega,
        Function.iterate_add_apply, Mcls_iter_mul_three]
    rw [hclass]
  -- the decomposition `∑_{k < 3q + r} = −q + ∑_{k < r}`
  have hdecomp : ∀ N : ℕ, ∑ k ∈ Finset.range N, f k
      = -((N / 3 : ℕ) : ℝ) + ∑ k ∈ Finset.range (N % 3), f k := by
    intro N
    have hN : N = 3 * (N / 3) + N % 3 := by omega
    conv_lhs => rw [hN]
    rw [Finset.sum_range_add, ladderSum_chi_block a ha hd (N / 3)]
    congr 1
    exact Finset.sum_congr rfl (fun x _ => hper (N / 3) x)
  -- the quantitative bound
  have key : ∀ N : ℕ, 1 ≤ N →
      |(1 / (N : ℝ)) * (∑ k ∈ Finset.range N, f k) + 1 / 3| ≤ 3 / (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hcast : (N : ℝ) = 3 * ((N / 3 : ℕ) : ℝ) + ((N % 3 : ℕ) : ℝ) := by
      exact_mod_cast (show N = 3 * (N / 3) + N % 3 by omega)
    have hR : |∑ k ∈ Finset.range (N % 3), f k| ≤ 2 := hrem2 _ (by omega)
    set R := ∑ k ∈ Finset.range (N % 3), f k with hRdef
    have hrle : ((N % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show N % 3 ≤ 2 by omega)
    have hrnn : (0 : ℝ) ≤ ((N % 3 : ℕ) : ℝ) := by positivity
    have hform : (1 / (N : ℝ)) * (∑ k ∈ Finset.range N, f k) + 1 / 3
        = (3 * R + ((N % 3 : ℕ) : ℝ)) / (3 * (N : ℝ)) := by
      rw [hdecomp N, hRdef]
      have hq : ((N / 3 : ℕ) : ℝ) = ((N : ℝ) - ((N % 3 : ℕ) : ℝ)) / 3 := by linarith
      rw [hq]
      field_simp
      ring
    rw [hform, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (N : ℝ))]
    have hnum : |3 * R + ((N % 3 : ℕ) : ℝ)| ≤ 8 := by
      calc |3 * R + ((N % 3 : ℕ) : ℝ)| ≤ |3 * R| + |((N % 3 : ℕ) : ℝ)| := abs_add_le _ _
        _ = 3 * |R| + |((N % 3 : ℕ) : ℝ)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        _ ≤ 3 * 2 + 2 := by
            rw [abs_of_nonneg hrnn]; nlinarith
        _ = 8 := by norm_num
    calc |3 * R + ((N % 3 : ℕ) : ℝ)| / (3 * (N : ℝ)) ≤ 8 / (3 * (N : ℝ)) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 3 / (N : ℝ) := by
          have h1 : 8 / (3 * (N : ℝ)) = (8 / 3) / (N : ℝ) := by field_simp
          rw [h1]
          exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hNpos)
  -- squeeze
  have hlim : Tendsto (fun N : ℕ => (3 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 3
  have ht1 : Tendsto (fun N : ℕ => -1 / 3 + 3 / (N : ℝ)) atTop (𝓝 (-1 / 3)) := by
    simpa using tendsto_const_nhds.add hlim
  have ht2 : Tendsto (fun N : ℕ => -1 / 3 - 3 / (N : ℝ)) atTop (𝓝 (-1 / 3)) := by
    simpa using tendsto_const_nhds.sub hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht2 ht1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have := (abs_le.mp (key N hN)).1
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have := (abs_le.mp (key N hN)).2
    linarith

/-! ### The four-atom weight `c = (1/64, 21/64, 21/64, 21/64)` and `ρ` -/

/-- The atom weight of `cor:phi`: `c(0) = 1/64`, `c(g) = 21/64` for `g ≠ 0`. -/
noncomputable def atomC (g : G2) : ℝ := if g = 0 then 1 / 64 else 21 / 64

theorem atomC_zero : atomC 0 = 1 / 64 := by simp [atomC]

theorem atomC_ne_zero {g : G2} (hg : g ≠ 0) : atomC g = 21 / 64 := by simp [atomC, hg]

theorem atomC_10 : atomC (1, 0) = 21 / 64 := atomC_ne_zero (by decide)

theorem atomC_01 : atomC (0, 1) = 21 / 64 := atomC_ne_zero (by decide)

theorem atomC_11 : atomC (1, 1) = 21 / 64 := atomC_ne_zero (by decide)

theorem atomC_nonneg (g : G2) : 0 ≤ atomC g := by
  unfold atomC; split_ifs <;> norm_num

theorem sum_univ_G2 (f : G2 → ℝ) :
    ∑ g : G2, f g = f 0 + f (1, 0) + f (0, 1) + f (1, 1) := by
  have h : (Finset.univ : Finset G2) = {0, (1, 0), (0, 1), (1, 1)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem atomC_sum : ∑ g : G2, atomC g = 1 := by
  rw [sum_univ_G2]
  simp [atomC_zero, atomC_10, atomC_01, atomC_11]
  norm_num

/-- The Birkhoff average `q(g) = (1/3) ∑_{j<3} p(M^j g)` of a primitive-ladder density `p`. -/
noncomputable def qavg (p : G2 → ℝ) (g : G2) : ℝ :=
  (p g + p (Mcls g) + p (Mcls (Mcls g))) / 3

theorem qavg_zero_of_p0 (p : G2 → ℝ) (hp0 : p 0 = 0) : qavg p 0 = 0 := by
  simp [qavg, hp0, Mcls_zero]

theorem qavg_ne_zero_of_prob (p : G2 → ℝ) (hp0 : p 0 = 0)
    (hsum : ∑ g : G2, p g = 1) {g : G2} (hg : g ≠ 0) : qavg p g = 1 / 3 := by
  have hsum' : p 0 + p (1, 0) + p (0, 1) + p (1, 1) = 1 := by
    rw [← sum_univ_G2]; exact hsum
  have hp : p 0 = 0 := hp0
  obtain rfl | rfl | rfl := ne_zero_cases hg
  · have h1 : Mcls (1, 0) = (1, 1) := by decide
    have h2 : Mcls (1, 1) = (0, 1) := by decide
    simp only [qavg, h1, h2]; linarith
  · have h1 : Mcls (0, 1) = (1, 0) := by decide
    have h2 : Mcls (1, 0) = (1, 1) := by decide
    simp only [qavg, h1, h2]; linarith
  · have h1 : Mcls (1, 1) = (0, 1) := by decide
    have h2 : Mcls (0, 1) = (1, 0) := by decide
    simp only [qavg, h1, h2]; linarith

/-- `c(g) = δ_{g0}/64 + (63/64) q(g)` is the atom weight `(1/64, 21/64, 21/64, 21/64)`. -/
theorem atomC_eq_of_qavg (p : G2 → ℝ) (hp0 : p 0 = 0)
    (hsum : ∑ g : G2, p g = 1) (g : G2) :
    (if g = 0 then (1 / 64 : ℝ) else 0) + (63 / 64) * qavg p g = atomC g := by
  by_cases hg : g = 0
  · subst hg; rw [if_pos rfl, qavg_zero_of_p0 p hp0, atomC_zero]; norm_num
  · rw [if_neg hg, qavg_ne_zero_of_prob p hp0 hsum hg, atomC_ne_zero hg]; norm_num

theorem sum_range_three (f : G2 → ℝ) (g : G2) :
    ∑ j ∈ Finset.range 3, f (Mcls^[j] g) = f g + f (Mcls g) + f (Mcls (Mcls g)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  have h0 : Mcls^[0] g = g := rfl
  have h1 : Mcls^[1] g = Mcls g := rfl
  have h2 : Mcls^[2] g = Mcls (Mcls g) := by
    show Mcls^[1 + 1] g = Mcls (Mcls g)
    rw [Function.iterate_succ_apply']
    rfl
  rw [h0, h1, h2]
  ring

/-- The `m`-averaged ladder value of a class twist is the atom sum `∑_g c(g) f(g)`. -/
theorem ladder_twist_average_atom (f : G2 → ℝ) {d : V} (hd : classOf d ≠ 0) :
    (1 / zeta6) * (∑' m : ℕ, ((m : ℝ) ^ (-6 : ℤ)) *
        ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (classOf (smulZ (m : ℤ) (Mact^[j] d)))))
      = ∑ g : G2, atomC g * f g := by
  rw [ladder_twist_average f hd, sum_range_three f (classOf d)]
  rw [avg_orbit_eq f (g := classOf d) hd]
  rw [sum_univ_G2 (fun g => atomC g * f g)]
  simp only [atomC_zero, atomC_10, atomC_01, atomC_11]
  ring

theorem chi_comm (a g : G2) : chi a g = chi g a := by
  simp only [chi, mul_comm]

/-- **`ρ(χ_e) = −5/16`** for each of the three nontrivial characters (atom-sum form). -/
theorem rho_chi_atomsum (a : G2) (ha : a ≠ 0) :
    ∑ g : G2, atomC g * chi a g = -5 / 16 := by
  rw [sum_univ_G2]
  simp only [atomC_zero, atomC_10, atomC_01, atomC_11]
  have h := sum_chi_nonzero a ha
  have h0 : chi a 0 = 1 := chi_zero_right a
  rw [h0]
  linarith

/-- **`ρ(χ_e) = −5/16`** in the ladder-average form. -/
theorem rho_chi (a : G2) (ha : a ≠ 0) {d : V} (hd : classOf d ≠ 0) :
    (1 / zeta6) * (∑' m : ℕ, ((m : ℝ) ^ (-6 : ℤ)) *
        ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
          chi a (classOf (smulZ (m : ℤ) (Mact^[j] d))))) = -5 / 16 := by
  rw [ladder_twist_average_atom (chi a) hd]
  exact rho_chi_atomsum a ha

/-- **`ρ(1) = 1`** (the trivial character). -/
theorem rho_trivial (fun1 : G2 → ℝ) (h1 : ∀ g, fun1 g = 1) :
    ∑ g : G2, atomC g * fun1 g = 1 := by
  rw [← atomC_sum]
  exact Finset.sum_congr rfl (fun g _ => by rw [h1 g, mul_one])

/-- The identity `(−1)^{Q_0} = ½(χ₁₁ + χ₀₁ + χ₁₀ − 1)` of `cor:phi`. -/
theorem Q0_eq_char_combo (g : G2) :
    Q0 g = (chi (1, 1) g + chi (0, 1) g + chi (1, 0) g - 1) / 2 := by
  by_cases hg : g = 0
  · subst hg
    rw [Q0_zero]
    simp [chi_zero_right]
  · rw [Q0_ne_zero hg]
    have h := sum_chi_nonzero g hg
    have hcomm : chi (1, 1) g + chi (0, 1) g + chi (1, 0) g = -1 := by
      rw [chi_comm (1, 1) g, chi_comm (0, 1) g, chi_comm (1, 0) g]
      linarith [h]
    rw [hcomm]; norm_num

theorem Q0_10 : Q0 (1, 0) = -1 := Q0_ne_zero (by decide)

theorem Q0_01 : Q0 (0, 1) = -1 := Q0_ne_zero (by decide)

theorem Q0_11 : Q0 (1, 1) = -1 := Q0_ne_zero (by decide)

/-- **`ρ((−1)^{Q_0}) = −31/32`** (atom-sum form). -/
theorem rho_Q0_atomsum : ∑ g : G2, atomC g * Q0 g = -31 / 32 := by
  rw [sum_univ_G2]
  simp only [atomC_zero, atomC_10, atomC_01, atomC_11]
  rw [Q0_zero, Q0_10, Q0_01, Q0_11]
  norm_num

/-- **`ρ((−1)^{Q_0}) = −31/32`** in the ladder-average form. -/
theorem rho_Q0 {d : V} (hd : classOf d ≠ 0) :
    (1 / zeta6) * (∑' m : ℕ, ((m : ℝ) ^ (-6 : ℤ)) *
        ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
          Q0 (classOf (smulZ (m : ℤ) (Mact^[j] d))))) = -31 / 32 := by
  rw [ladder_twist_average_atom Q0 hd]
  exact rho_Q0_atomsum

/-! ## 9. The amplitude at `φ`: the exact staircase and `a_η(φ) = 2 ζ(6) W / Δ_φ` -/

/-- The weight `Q^{-3} = N_R(n)^{-3}` of a direction. -/
noncomputable def wt (v : V) : ℝ := ((Nf v : ℤ) : ℝ) ^ (-3 : ℤ)

theorem wt_pos {v : V} (h : 0 < Nf v) : 0 < wt v := by
  unfold wt
  have h' : (0 : ℝ) < ((Nf v : ℤ) : ℝ) := by exact_mod_cast h
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  positivity

theorem wt_neg (v : V) : wt (-v.1, -v.2) = wt v := by
  simp only [wt, Nf_neg]

theorem wt_smulZ (m : ℤ) (v : V) :
    wt (smulZ m v) = ((m : ℝ) ^ (-6 : ℤ)) * wt v := by
  unfold wt
  rw [Nf_smulZ]
  have h1 : (((m ^ 2 * Nf v : ℤ)) : ℝ) = (m : ℝ) ^ 2 * ((Nf v : ℤ) : ℝ) := by push_cast; ring
  rw [h1, mul_zpow]
  have h2 : ((m : ℝ) ^ 2) ^ (-3 : ℤ) = (m : ℝ) ^ (-6 : ℤ) := by
    rw [← zpow_natCast (m : ℝ) 2, ← zpow_mul]
    norm_num
  rw [h2]

/-- The set of primitive reduced directions `D = {d : 0 < d₀ ≤ d₄, gcd = 1}`. -/
abbrev D := {d : V // Reduced d ∧ Primitive d}

theorem Cplus_smulZ {m : ℤ} (hm : 0 < m) {v : V} (hv : Cplus v) : Cplus (smulZ m v) := by
  obtain ⟨h2, h1, hN⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · simp only [smulZ_snd]; exact mul_pos hm h2
  · simp only [smulZ_fst]; exact mul_pos hm h1
  · rw [Nf_smulZ]; exact mul_pos (pow_pos hm 2) hN

/-- The ladder decomposition as a map `ℕ × (ℕ × D) → C⁺`, `(m, (k, d)) ↦ (m+1) M^k d`. -/
noncomputable def decompFun (p : ℕ × (ℕ × D)) : {n : V // Cplus n} :=
  ⟨smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[p.2.1] p.2.2.1),
    Cplus_smulZ (by positivity) (Mact_iter_Cplus (Cplus_of_reduced p.2.2.2.1) _)⟩

theorem decompFun_injective : Function.Injective decompFun := by
  intro p q h
  have h' : smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[p.2.1] p.2.2.1)
      = smulZ ((q.1 + 1 : ℕ) : ℤ) (Mact^[q.2.1] q.2.2.1) := congrArg Subtype.val h
  obtain ⟨hm, hk, hd⟩ := decomp_unique (m₁ := p.1 + 1) (m₂ := q.1 + 1) (k₁ := p.2.1)
    (k₂ := q.2.1) (d₁ := p.2.2.1) (d₂ := q.2.2.1) (by omega) p.2.2.2.1 q.2.2.2.1
    p.2.2.2.2 q.2.2.2.2 h'
  have h1 : p.1 = q.1 := by omega
  have hd' : p.2.2 = q.2.2 := Subtype.ext hd
  exact Prod.ext h1 (Prod.ext hk hd')

theorem decompFun_surjective : Function.Surjective decompFun := by
  rintro ⟨n, hn⟩
  obtain ⟨m, k, d, hm, hdR, hp, hEq, _⟩ := phi1 n hn
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine ⟨(m', (k, ⟨d, hdR, hp⟩)), ?_⟩
  apply Subtype.ext
  show smulZ ((m' + 1 : ℕ) : ℤ) (Mact^[k] d) = n
  have hcast : ((m' + 1 : ℕ) : ℤ) = (m : ℤ) := by rw [hm']
  rw [hcast]
  exact hEq.symm

/-- The ladder decomposition of `C⁺` as an equivalence. -/
noncomputable def decompEquiv : (ℕ × (ℕ × D)) ≃ {n : V // Cplus n} :=
  Equiv.ofBijective decompFun ⟨decompFun_injective, decompFun_surjective⟩

theorem rap_Mact_iter (v : V) (hN : 0 < Nf v) (k : ℕ) :
    rap (Mact^[k] v) = rap v + k * Delta := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', rap_Mact _ (by rw [Nf_Mact_iter]; exact hN), ih]
      push_cast; ring

/-! ### Summability of the ladder weight `W = ∑_d N_R(d)^{-3}` -/

theorem summable_pow3 : Summable (fun n : ℕ => (n : ℝ) ^ (-3 : ℤ)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)
  exact h.congr (fun n => by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast])

theorem tsum_pow3_nonneg : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 : ℤ) :=
  tsum_nonneg (fun n => by positivity)

theorem Nf_ge_mul {d : V} (hd : Reduced d) : d.1 * d.2 ≤ Nf d := by
  simp only [Nf]
  obtain ⟨h2, h21⟩ := hd
  nlinarith [mul_nonneg (le_of_lt (show 0 < d.2 by omega)) (by omega : (0:ℤ) ≤ d.1 - d.2)]

theorem wt_le_mul {d : V} (hd : Reduced d) :
    wt d ≤ ((d.1 : ℝ) ^ (-3 : ℤ)) * ((d.2 : ℝ) ^ (-3 : ℤ)) := by
  unfold wt
  have h2 : 0 < d.2 := hd.1
  have h1 : 0 < d.1 := lt_of_lt_of_le h2 hd.2
  have h1' : (0 : ℝ) < (d.1 : ℝ) := by exact_mod_cast h1
  have h2' : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast h2
  have hpos : (0 : ℝ) < (d.1 : ℝ) * (d.2 : ℝ) := mul_pos h1' h2'
  have hge : (d.1 : ℝ) * (d.2 : ℝ) ≤ ((Nf d : ℤ) : ℝ) := by
    have h := Nf_ge_mul hd
    have h' : ((d.1 * d.2 : ℤ) : ℝ) ≤ ((Nf d : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h'; exact h'
  have hcube : ((Nf d : ℤ) : ℝ) ^ (-3 : ℤ) ≤ ((d.1 : ℝ) * (d.2 : ℝ)) ^ (-3 : ℤ) := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast]
    exact inv_anti₀ (pow_pos hpos 3) (pow_le_pow_left₀ (le_of_lt hpos) hge 3)
  calc ((Nf d : ℤ) : ℝ) ^ (-3 : ℤ) ≤ ((d.1 : ℝ) * (d.2 : ℝ)) ^ (-3 : ℤ) := hcube
    _ = ((d.1 : ℝ) ^ (-3 : ℤ)) * ((d.2 : ℝ) ^ (-3 : ℤ)) := mul_zpow _ _ _

/-- The ladder weight sum converges. -/
theorem W_summable : Summable (fun d : D => wt d.1) := by
  refine summable_of_sum_le (c := (∑' n : ℕ, (n : ℝ) ^ (-3 : ℤ)) ^ 2) ?_ ?_
  · intro d
    exact le_of_lt (wt_pos (Cplus_of_reduced d.2.1).2.2)
  · intro u
    set F : ℕ × ℕ → ℝ := fun p => ((p.1 : ℝ) ^ (-3 : ℤ)) * ((p.2 : ℝ) ^ (-3 : ℤ)) with hF
    set e : D → ℕ × ℕ := fun d => (d.1.1.toNat, d.1.2.toNat) with he
    have he_inj : Function.Injective e := by
      intro d₁ d₂ h
      have h1 : d₁.1.1.toNat = d₂.1.1.toNat := congrArg Prod.fst h
      have h2 : d₁.1.2.toNat = d₂.1.2.toNat := congrArg Prod.snd h
      have hd1 : 0 < d₁.1.2 := d₁.2.1.1
      have hd2 : 0 < d₂.1.2 := d₂.2.1.1
      have ha1 : 0 < d₁.1.1 := lt_of_lt_of_le hd1 d₁.2.1.2
      have ha2 : 0 < d₂.1.1 := lt_of_lt_of_le hd2 d₂.2.1.2
      have e1 : d₁.1.1 = d₂.1.1 := by
        have hh : ((d₁.1.1.toNat : ℕ) : ℤ) = ((d₂.1.1.toNat : ℕ) : ℤ) := by rw [h1]
        rwa [Int.toNat_of_nonneg (le_of_lt ha1),
          Int.toNat_of_nonneg (le_of_lt ha2)] at hh
      have e2 : d₁.1.2 = d₂.1.2 := by
        have hh : ((d₁.1.2.toNat : ℕ) : ℤ) = ((d₂.1.2.toNat : ℕ) : ℤ) := by rw [h2]
        rwa [Int.toNat_of_nonneg (le_of_lt hd1),
          Int.toNat_of_nonneg (le_of_lt hd2)] at hh
      exact Subtype.ext (Prod.ext e1 e2)
    have hFe : ∀ d : D, F (e d) = ((d.1.1 : ℝ) ^ (-3 : ℤ)) * ((d.1.2 : ℝ) ^ (-3 : ℤ)) := by
      intro d
      have hn1 : 0 ≤ d.1.1 := le_of_lt (lt_of_lt_of_le d.2.1.1 d.2.1.2)
      have hn2 : 0 ≤ d.1.2 := le_of_lt d.2.1.1
      have hc1 : ((d.1.1.toNat : ℕ) : ℝ) = (d.1.1 : ℝ) := by
        have : ((d.1.1.toNat : ℕ) : ℤ) = d.1.1 := Int.toNat_of_nonneg hn1
        exact_mod_cast this
      have hc2 : ((d.1.2.toNat : ℕ) : ℝ) = (d.1.2 : ℝ) := by
        have : ((d.1.2.toNat : ℕ) : ℤ) = d.1.2 := Int.toNat_of_nonneg hn2
        exact_mod_cast this
      simp only [F, e, hc1, hc2]
    have hpush : ∑ d ∈ u, wt d.1 ≤ ∑ p ∈ u.image e, F p := by
      have h1 : ∑ d ∈ u, wt d.1 ≤ ∑ d ∈ u, F (e d) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [hFe d]
        exact wt_le_mul d.2.1
      rw [← Finset.sum_image (fun x _ y _ hxy => he_inj hxy)] at h1
      exact h1
    set E := u.image e with hE
    set E1 := E.image Prod.fst with hE1
    set E2 := E.image Prod.snd with hE2
    have hsub : E ⊆ E1 ×ˢ E2 := by
      intro p hp
      simp only [Finset.mem_product, hE1, hE2, Finset.mem_image]
      exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    have hbox : ∑ p ∈ E, F p ≤ ∑ p ∈ E1 ×ˢ E2, F p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _; simp only [F]; positivity
    have hprod : ∑ p ∈ E1 ×ˢ E2, F p
        = (∑ n ∈ E1, (n : ℝ) ^ (-3 : ℤ)) * (∑ m ∈ E2, (m : ℝ) ^ (-3 : ℤ)) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    have h1 : ∑ n ∈ E1, (n : ℝ) ^ (-3 : ℤ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 : ℤ) :=
      summable_pow3.sum_le_tsum E1 (fun n _ => by positivity)
    have h2 : ∑ m ∈ E2, (m : ℝ) ^ (-3 : ℤ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 : ℤ) :=
      summable_pow3.sum_le_tsum E2 (fun n _ => by positivity)
    have hL := tsum_pow3_nonneg
    calc ∑ d ∈ u, wt d.1
        ≤ ∑ p ∈ E, F p := hpush
      _ ≤ ∑ p ∈ E1 ×ˢ E2, F p := hbox
      _ = (∑ n ∈ E1, (n : ℝ) ^ (-3 : ℤ)) * (∑ m ∈ E2, (m : ℝ) ^ (-3 : ℤ)) := hprod
      _ ≤ (∑' n : ℕ, (n : ℝ) ^ (-3 : ℤ)) * (∑' n : ℕ, (n : ℝ) ^ (-3 : ℤ)) := by
          apply mul_le_mul h1 h2 (by positivity) hL
      _ = (∑' n : ℕ, (n : ℝ) ^ (-3 : ℤ)) ^ 2 := by ring

/-- `W = ∑_{d reduced primitive} N_R(d)^{-3}`. -/
noncomputable def W : ℝ := ∑' d : D, wt d.1

theorem W_nonneg : 0 ≤ W := by
  apply tsum_nonneg
  intro d
  exact le_of_lt (wt_pos (Cplus_of_reduced d.2.1).2.2)

/-! ### The chamber sum `Φ_φ(T)` and its reduction to the ladder staircase -/

/-- The chamber sum `Φ_φ(T) = ∑_{n ∈ C, ϑ(n) < T} N_R(n)^{-3}`, where
`C = {N_R > 0, ϑ > 0}` is the chamber of `twisted-open` §7. -/
noncomputable def Phi (T : ℝ) : ℝ :=
  ∑' v : V, if 0 < Nf v ∧ 0 < rap v ∧ rap v < T then wt v else 0

theorem rap_smulZ {c : ℤ} (hc : 0 < c) {v : V} (hN : 0 < Nf v) :
    rap (smulZ c v) = rap v := by
  have hN' : 0 < ((v.1 : ℝ) + ph * v.2) * ((v.1 : ℝ) + phc * v.2) := by
    rw [← Nf_cast]; exact_mod_cast hN
  have hnum : ((v.1 : ℝ) + ph * v.2) ≠ 0 := fun h0 => by
    obtain ⟨ha, hb⟩ := emb_ne_zero h0
    have hz : Nf v = 0 := by simp [Nf, ha, hb]
    rw [hz] at hN; exact lt_irrefl _ hN
  have hden : ((v.1 : ℝ) + phc * v.2) ≠ 0 := fun h0 => by
    obtain ⟨ha, hb⟩ := embc_ne_zero h0
    have hz : Nf v = 0 := by simp [Nf, ha, hb]
    rw [hz] at hN; exact lt_irrefl _ hN
  unfold rap
  have h1 : (((smulZ c v).1 : ℤ) : ℝ) + ph * (((smulZ c v).2 : ℤ) : ℝ)
      = (c : ℝ) * ((v.1 : ℝ) + ph * v.2) := by
    simp only [smulZ_fst, smulZ_snd]; push_cast; ring
  have h2 : (((smulZ c v).1 : ℤ) : ℝ) + phc * (((smulZ c v).2 : ℤ) : ℝ)
      = (c : ℝ) * ((v.1 : ℝ) + phc * v.2) := by
    simp only [smulZ_fst, smulZ_snd]; push_cast; ring
  rw [h1, h2]
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  rw [mul_div_mul_left _ _ hc']

theorem wt_Mact (v : V) : wt (Mact v) = wt v := by simp [wt, Nf_Mact]

theorem wt_Mact_iter (k : ℕ) (v : V) : wt (Mact^[k] v) = wt v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', wt_Mact, ih]

/-- The summand of the half-chamber sum on the decomposition coordinates `(m, k, d)`. -/
theorem h_decomp (T : ℝ) (p : ℕ × (ℕ × D)) :
    (if rap (decompEquiv p).1 < T then wt (decompEquiv p).1 else 0)
      = if rap p.2.2.1 + p.2.1 * Delta < T then
          (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.2.1 else 0 := by
  have hval : (decompEquiv p).1 = smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[p.2.1] p.2.2.1) := rfl
  rw [hval]
  have hNv : 0 < Nf (Mact^[p.2.1] p.2.2.1) := by
    rw [Nf_Mact_iter]; exact (Cplus_of_reduced p.2.2.2.1).2.2
  have hc : (0 : ℤ) < ((p.1 + 1 : ℕ) : ℤ) := by positivity
  rw [rap_smulZ hc hNv, wt_smulZ,
    rap_Mact_iter p.2.2.1 (Cplus_of_reduced p.2.2.2.1).2.2 p.2.1, wt_Mact_iter]
  have hcast : ((((p.1 + 1 : ℕ) : ℤ) : ℝ)) = ((p.1 + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]

theorem wtD_nonneg (d : D) : 0 ≤ wt d.1 :=
  le_of_lt (wt_pos (Cplus_of_reduced d.2.1).2.2)

theorem ceil_mul_Delta {T : ℝ} (hT : 0 < T) : T ≤ ((Nat.ceil (T / Delta) : ℕ) : ℝ) * Delta := by
  have hD : 0 < Delta := Delta_pos
  have h1 : T / Delta ≤ (Nat.ceil (T / Delta) : ℝ) := Nat.le_ceil _
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hD)
  rwa [div_mul_cancel₀ T (ne_of_gt hD)] at h2

/-- Summability of the triple majorant `(m+1)^{-6} N_R(d)^{-3}` restricted to `k < K`. -/
theorem summable_triple_major (T : ℝ) (hT : 0 < T) :
    Summable (fun p : ℕ × (ℕ × D) =>
      if p.2.1 < Nat.ceil (T / Delta) then
        (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.2.1 else 0) := by
  have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hBnn : ∀ q : ℕ × D,
      (0 : ℝ) ≤ (if q.1 < Nat.ceil (T / Delta) then wt q.2.1 else 0) := by
    intro q; split_ifs
    · exact wtD_nonneg q.2
    · exact le_refl 0
  have hB : Summable (fun q : ℕ × D => if q.1 < Nat.ceil (T / Delta) then wt q.2.1 else 0) := by
    rw [summable_prod_of_nonneg (f := fun q : ℕ × D =>
      if q.1 < Nat.ceil (T / Delta) then wt q.2.1 else 0) hBnn]
    constructor
    · intro k
      by_cases hk : k < Nat.ceil (T / Delta)
      · have hfun : (fun d : D => (if k < Nat.ceil (T / Delta) then wt d.1 else 0))
            = (fun d : D => wt d.1) := by funext d; rw [if_pos hk]
        rw [hfun]; exact W_summable
      · have hfun : (fun d : D => (if k < Nat.ceil (T / Delta) then wt d.1 else 0))
            = (fun _ : D => (0 : ℝ)) := by funext d; rw [if_neg hk]
        rw [hfun]; exact summable_zero
    · have hsupp : ∀ k ∉ Finset.range (Nat.ceil (T / Delta)),
          (∑' d : D, if k < Nat.ceil (T / Delta) then wt d.1 else 0) = 0 := by
        intro k hk
        simp only [Finset.mem_range, not_lt] at hk
        have h0 : ∀ d : D, (if k < Nat.ceil (T / Delta) then wt d.1 else 0) = 0 :=
          fun d => if_neg (not_lt.mpr hk)
        rw [tsum_congr h0, tsum_zero]
      exact summable_of_ne_finset_zero hsupp
  have hAmul : Summable (fun p : ℕ × (ℕ × D) =>
      (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (if p.2.1 < Nat.ceil (T / Delta) then wt p.2.2.1 else 0)) :=
    hA.mul_of_nonneg hB (fun m => by positivity) hBnn
  refine hAmul.congr (fun p => ?_)
  split_ifs <;> ring

/-- Summability of the triple summand of the staircase. -/
theorem summable_triple (T : ℝ) (hT : 0 < T) :
    Summable (fun p : ℕ × (ℕ × D) =>
      if rap p.2.2.1 + p.2.1 * Delta < T then
        (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.2.1 else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_triple_major T hT)
  · intro p
    split_ifs
    · exact mul_nonneg (by positivity) (wtD_nonneg _)
    · exact le_refl 0
  · intro p
    by_cases hcond : rap p.2.2.1 + p.2.1 * Delta < T
    · have hklt : p.2.1 < Nat.ceil (T / Delta) := by
        by_contra hge
        push_neg at hge
        have hKD := ceil_mul_Delta hT
        have hkd : ((Nat.ceil (T / Delta) : ℕ) : ℝ) * Delta ≤ (p.2.1 : ℝ) * Delta :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hge) (le_of_lt Delta_pos)
        have hrp : 0 < rap p.2.2.1 := rap_pos_of_Cplus (Cplus_of_reduced p.2.2.2.1)
        nlinarith
      rw [if_pos hcond, if_pos hklt]
    · rw [if_neg hcond]
      split_ifs
      · exact mul_nonneg (by positivity) (wtD_nonneg _)
      · exact le_refl 0

/-- The half-chamber sum `∑_{n ∈ C⁺, ϑ(n) < T} N_R(n)^{-3}` is summable for `T > 0`. -/
theorem summable_half (T : ℝ) (hT : 0 < T) :
    Summable (fun v : V => if Cplus v ∧ rap v < T then wt v else 0) := by
  have hcomp : Summable (fun p : ℕ × (ℕ × D) =>
      if rap (decompEquiv p).1 < T then wt (decompEquiv p).1 else 0) := by
    refine (summable_triple T hT).congr (fun p => ?_)
    exact (h_decomp T p).symm
  have h1 : Summable (fun n : {n : V // Cplus n} => if rap n.1 < T then wt n.1 else 0) :=
    (Equiv.summable_iff decompEquiv
      (f := fun n : {n : V // Cplus n} => if rap n.1 < T then wt n.1 else 0)).1 hcomp
  have hind : Summable (Set.indicator {v : V | Cplus v} (fun v => if rap v < T then wt v else 0)) := by
    rw [← summable_subtype_iff_indicator (f := fun v : V => if rap v < T then wt v else 0)
      (s := {v : V | Cplus v})]
    exact h1
  refine hind.congr (fun v => ?_)
  simp only [Set.indicator_apply, Set.mem_setOf_eq]
  by_cases hC : Cplus v <;> simp [hC]

/-- The number of ladder steps `k ≥ 0` with `ϑ(d) + k Δ_φ < T`. -/
noncomputable def Kc (T : ℝ) (d : D) : ℕ :=
  ((Finset.range (Nat.ceil (T / Delta))).filter
    (fun k : ℕ => rap d.1 + (k : ℝ) * Delta < T)).card

theorem Phi_eq_two_half (T : ℝ) (hT : 0 < T) :
    Phi T = 2 * ∑' v : V, (if Cplus v ∧ rap v < T then wt v else 0) := by
  have hpt : ∀ v : V, (if 0 < Nf v ∧ 0 < rap v ∧ rap v < T then wt v else 0)
      = (if Cplus v ∧ rap v < T then wt v else 0)
        + (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then wt (-v.1, -v.2) else 0) := by
    intro v
    by_cases hC : Cplus v
    · have hrp : 0 < rap v := rap_pos_of_Cplus hC
      have hnot : ¬ Cplus (-v.1, -v.2) := by
        intro h; have h1 := h.2.1; have h2 := hC.2.1; simp at h1 h2; linarith
      by_cases hT' : rap v < T
      · rw [if_pos ⟨hC.2.2, hrp, hT'⟩, if_pos ⟨hC, hT'⟩, if_neg (by simp [hnot])]; ring
      · rw [if_neg (by simp [hT']), if_neg (by simp [hT']), if_neg (by simp [hnot])]; ring
    · by_cases hC' : Cplus (-v.1, -v.2)
      · have hN : 0 < Nf v := by rw [← Nf_neg]; exact hC'.2.2
        have hrp : 0 < rap v := by rw [← rap_neg]; exact rap_pos_of_Cplus hC'
        have hrap' : rap (-v.1, -v.2) = rap v := rap_neg v
        by_cases hT' : rap v < T
        · rw [if_pos ⟨hN, hrp, hT'⟩, if_neg (by simp [hC]), if_pos ⟨hC', by linarith⟩, wt_neg]
          ring
        · rw [if_neg (by simp [hT']), if_neg (by simp [hC]), if_neg (by simp [hrap', hT'])]
          ring
      · have hnot : ¬ (0 < Nf v ∧ 0 < rap v ∧ rap v < T) := by
          intro h
          rcases (chamber_iff v).1 ⟨h.1, h.2.1⟩ with hc | hc
          · exact hC hc
          · exact hC' hc
        rw [if_neg hnot, if_neg (by simp [hC]), if_neg (by simp [hC'])]; ring
  have hg : Summable (fun v : V => if Cplus v ∧ rap v < T then wt v else 0) := summable_half T hT
  have hgneg : Summable (fun v : V =>
      (fun v : V => if Cplus v ∧ rap v < T then wt v else 0) (-v.1, -v.2)) := by
    apply hg.comp_injective
    intro a b h
    have h1 : -a.1 = -b.1 := congrArg Prod.fst h
    have h2 : -a.2 = -b.2 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  calc Phi T = ∑' v : V, ((if Cplus v ∧ rap v < T then wt v else 0)
        + (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then wt (-v.1, -v.2) else 0)) :=
        tsum_congr hpt
    _ = ∑' v : V, (if Cplus v ∧ rap v < T then wt v else 0)
        + ∑' v : V, (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
            wt (-v.1, -v.2) else 0) := hg.tsum_add hgneg
    _ = 2 * ∑' v : V, (if Cplus v ∧ rap v < T then wt v else 0) := by
        have heq : ∑' v : V, (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
              wt (-v.1, -v.2) else 0)
            = ∑' v : V, (if Cplus v ∧ rap v < T then wt v else 0) :=
          Equiv.tsum_eq (Equiv.neg V) (fun v : V => if Cplus v ∧ rap v < T then wt v else 0)
        rw [heq]; ring

theorem summable_triple' (T : ℝ) (hT : 0 < T) :
    Summable (fun p : ℕ × (ℕ × D) =>
      (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
        (if rap p.2.2.1 + p.2.1 * Delta < T then wt p.2.2.1 else 0)) := by
  refine (summable_triple T hT).congr (fun p => ?_)
  split_ifs <;> ring

theorem summable_B (T : ℝ) (hT : 0 < T) :
    Summable (fun q : ℕ × D => if rap q.2.1 + q.1 * Delta < T then wt q.2.1 else 0) := by
  have hprod := summable_triple' T hT
  have h1 := hprod.prod_factor 0
  have hA0 : (((0 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) = 1 := by norm_num
  refine h1.congr (fun q => ?_)
  rw [hA0]; ring

theorem tsum_shift_pow6 : (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) = zeta6 := by
  have h := summable_pow6.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at h
  have h0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) = 0 := by norm_num
  rw [h0, zero_add] at h
  rw [h]
  rfl

/-- **The exact staircase at `φ`.**
`Φ_φ(T) = 2 ζ(6) ∑_{d reduced primitive} N_R(d)^{-3} · #{k ≥ 0 : ϑ(d) + k Δ_φ < T}`. -/
theorem Phi_eq_staircase (T : ℝ) (hT : 0 < T) :
    Phi T = 2 * zeta6 * ∑' d : D, wt d.1 * ((Kc T d : ℕ) : ℝ) := by
  have hG : ∑' v : V, (if Cplus v ∧ rap v < T then wt v else 0)
      = zeta6 * ∑' d : D, wt d.1 * ((Kc T d : ℕ) : ℝ) := by
    -- restriction to the subtype `C⁺`
    have hp : ∀ v : V, (if Cplus v ∧ rap v < T then wt v else 0)
        = {v : V | Cplus v}.indicator (fun v => if rap v < T then wt v else 0) v := by
      intro v
      by_cases hC : Cplus v
      · have hv : v ∈ {v : V | Cplus v} := hC
        rw [Set.indicator_of_mem hv]
        simp [hC]
      · have hv : v ∉ {v : V | Cplus v} := hC
        rw [Set.indicator_of_notMem hv]
        simp [hC]
    have h1 : ∑' v : V, (if Cplus v ∧ rap v < T then wt v else 0)
        = ∑' n : {n : V // Cplus n}, (if rap n.1 < T then wt n.1 else 0) := by
      rw [tsum_congr hp, ← tsum_subtype]
      rfl
    have h2 : (∑' n : {n : V // Cplus n}, (if rap n.1 < T then wt n.1 else 0))
        = ∑' p : ℕ × (ℕ × D),
            (if rap (decompEquiv p).1 < T then wt (decompEquiv p).1 else 0) :=
      (Equiv.tsum_eq decompEquiv
        (fun n : {n : V // Cplus n} => if rap n.1 < T then wt n.1 else 0)).symm
    rw [h1, h2]
    -- factorise the summand
    have hsummand : (fun p : ℕ × (ℕ × D) =>
        (if rap (decompEquiv p).1 < T then wt (decompEquiv p).1 else 0))
        = fun p : ℕ × (ℕ × D) => (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
            (if rap p.2.2.1 + p.2.1 * Delta < T then wt p.2.2.1 else 0) := by
      funext p; rw [h_decomp T p]; split_ifs <;> ring
    rw [hsummand]
    have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
      have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hB := summable_B T hT
    have hAnorm : Summable (fun m : ℕ => ‖(((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))‖) := by
      refine hA.congr (fun m => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hBnorm : Summable (fun q : ℕ × D =>
        ‖(if rap q.2.1 + q.1 * Delta < T then wt q.2.1 else 0)‖) := by
      refine hB.congr (fun q => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg]
      split_ifs
      · exact wtD_nonneg _
      · exact le_refl 0
    rw [← tsum_mul_tsum_of_summable_norm hAnorm hBnorm]
    rw [tsum_shift_pow6]
    congr 1
    -- evaluate the `(k, d)` sum
    rw [hB.tsum_prod]
    set K := Nat.ceil (T / Delta) with hK
    have hsupp : ∀ k ∉ Finset.range K,
        (∑' d : D, (if rap d.1 + k * Delta < T then wt d.1 else 0)) = 0 := by
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      have hrow : ∀ d : D, (if rap d.1 + k * Delta < T then wt d.1 else 0) = 0 := by
        intro d
        rw [if_neg]
        have h1 : T ≤ (K : ℝ) * Delta := ceil_mul_Delta hT
        have h2 : (K : ℝ) * Delta ≤ (k : ℝ) * Delta :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (le_of_lt Delta_pos)
        have hrp : 0 < rap d.1 := rap_pos_of_Cplus (Cplus_of_reduced d.2.1)
        nlinarith
      rw [tsum_congr hrow, tsum_zero]
    rw [tsum_eq_sum hsupp]
    -- exchange the finite `k`-sum with the `d`-tsum
    have hswap : ∀ s : Finset ℕ, (∀ k ∈ s, Summable (fun d : D =>
        if rap d.1 + k * Delta < T then wt d.1 else 0)) →
        ∑ k ∈ s, (∑' d : D, (if rap d.1 + k * Delta < T then wt d.1 else 0))
          = ∑' d : D, ∑ k ∈ s, (if rap d.1 + k * Delta < T then wt d.1 else 0) := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert a s ha ih =>
          intro hs
          have hfa : Summable (fun d : D => if rap d.1 + a * Delta < T then wt d.1 else 0) :=
            hs a (Finset.mem_insert_self a s)
          have hfs : ∀ k ∈ s, Summable (fun d : D =>
              if rap d.1 + k * Delta < T then wt d.1 else 0) :=
            fun k hk => hs k (Finset.mem_insert_of_mem hk)
          simp only [Finset.sum_insert ha]
          rw [hfa.tsum_add (summable_sum hfs), ← ih hfs]
    have hrowsum : ∀ k ∈ Finset.range K, Summable (fun d : D =>
        if rap d.1 + k * Delta < T then wt d.1 else 0) := by
      intro k hk
      refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) W_summable
      · split_ifs
        · exact wtD_nonneg d
        · exact le_refl 0
      · split_ifs
        · exact le_refl _
        · exact wtD_nonneg d
    rw [hswap _ hrowsum]
    refine tsum_congr (fun d => ?_)
    rw [← Finset.sum_filter (s := Finset.range K)
      (p := fun k => rap d.1 + k * Delta < T) (f := fun _ => wt d.1)]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
  rw [Phi_eq_two_half T hT, hG]
  ring

/-- The counting bound for the staircase: `|Kc T d − T/Δ_φ| ≤ 1` for `T ≥ Δ_φ`. -/
theorem Kc_bounds (T : ℝ) (hT : Delta ≤ T) (d : D) :
    |(Kc T d : ℝ) - T / Delta| ≤ 1 := by
  have hD : 0 < Delta := Delta_pos
  have hTpos : 0 < T := lt_of_lt_of_le hD hT
  have hTn : (0 : ℝ) ≤ T / Delta := by positivity
  set q := Nat.ceil (T / Delta) with hq
  have hle_ceil : T / Delta ≤ (q : ℝ) := by rw [hq]; exact Nat.le_ceil _
  have hceil_lt : (q : ℝ) < T / Delta + 1 := by rw [hq]; exact Nat.ceil_lt_add_one hTn
  have hq1 : 1 ≤ q := by
    have h2 : (1 : ℝ) ≤ T / Delta := by rw [le_div_iff₀ hD]; linarith
    have h3 : (1 : ℝ) ≤ (q : ℝ) := le_trans h2 hle_ceil
    exact_mod_cast h3
  have hKc : Kc T d = ((Finset.range q).filter (fun k : ℕ => rap d.1 + (k : ℝ) * Delta < T)).card := by
    simp only [Kc, hq]
  have hqup : Kc T d ≤ q := by
    rw [hKc]
    calc ((Finset.range q).filter (fun k : ℕ => rap d.1 + (k : ℝ) * Delta < T)).card
        ≤ (Finset.range q).card := Finset.card_filter_le _ _
      _ = q := Finset.card_range q
  have hlo : q - 1 ≤ Kc T d := by
    rw [hKc]
    have hsub : Finset.range (q - 1) ⊆
        (Finset.range q).filter (fun k : ℕ => rap d.1 + (k : ℝ) * Delta < T) := by
      intro k hk
      simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢
      refine ⟨by omega, ?_⟩
      have hkle : ((k : ℝ) + 1) ≤ ((q : ℝ) - 1) := by
        have h1 : k + 1 ≤ q - 1 := by omega
        have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        have h3 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq1]; norm_num
        rw [h3] at h2
        push_cast at h2
        linarith
      have hlt : ((k : ℝ) + 1) < T / Delta := lt_of_le_of_lt hkle (by linarith)
      have hmul : ((k : ℝ) + 1) * Delta < T := by
        rw [lt_div_iff₀ hD] at hlt; linarith
      have hrap : rap d.1 ≤ Delta := (reduced_rapidity d.2.1).2
      nlinarith
    calc q - 1 = (Finset.range (q - 1)).card := (Finset.card_range (q - 1)).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcast1 : ((Kc T d : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqup
  have hcast2 : ((q : ℝ) - 1) ≤ ((Kc T d : ℕ) : ℝ) := by
    have h2 : ((q - 1 : ℕ) : ℝ) ≤ ((Kc T d : ℕ) : ℝ) := by exact_mod_cast hlo
    have h3 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq1]; norm_num
    rwa [h3] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **The asymptotic of the chamber sum at `φ`.** -/
theorem Phi_asymptotic (T : ℝ) (hT : Delta ≤ T) :
    |Phi T / T - 2 * zeta6 * W / Delta| ≤ 2 * zeta6 * W / T := by
  have hD : 0 < Delta := Delta_pos
  have hTpos : 0 < T := lt_of_lt_of_le hD hT
  rw [Phi_eq_staircase T hTpos]
  set S : ℝ := ∑' d : D, wt d.1 * ((Kc T d : ℕ) : ℝ) with hSdef
  have hKc_le : ∀ d : D, ((Kc T d : ℕ) : ℝ) ≤ ((Nat.ceil (T / Delta) : ℕ) : ℝ) + 1 := by
    intro d
    have h1 := (abs_le.mp (Kc_bounds T hT d)).2
    have h2 : T / Delta ≤ ((Nat.ceil (T / Delta) : ℕ) : ℝ) := Nat.le_ceil _
    linarith
  have hSsum : Summable (fun d : D => wt d.1 * ((Kc T d : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun d => mul_nonneg (wtD_nonneg d) (by positivity))
      (fun d => mul_le_mul_of_nonneg_left (hKc_le d) (wtD_nonneg d))
      (W_summable.mul_right (((Nat.ceil (T / Delta) : ℕ) : ℝ) + 1))
  have hdiff : S - (T / Delta) * W
      = ∑' d : D, wt d.1 * (((Kc T d : ℕ) : ℝ) - T / Delta) := by
    rw [hSdef, W, ← tsum_mul_left (a := T / Delta) (f := fun d : D => wt d.1)]
    rw [← hSsum.tsum_sub (W_summable.mul_left (T / Delta))]
    exact tsum_congr (fun d => by ring)
  have hbound : ∀ d : D, ‖wt d.1 * (((Kc T d : ℕ) : ℝ) - T / Delta)‖ ≤ wt d.1 := by
    intro d
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wtD_nonneg d)]
    exact mul_le_of_le_one_right (wtD_nonneg d) (Kc_bounds T hT d)
  have hfsum : Summable (fun d : D => wt d.1 * (((Kc T d : ℕ) : ℝ) - T / Delta)) :=
    Summable.of_norm_bounded W_summable hbound
  have hle : |S - (T / Delta) * W| ≤ W := by
    rw [hdiff]
    have h1 : ‖∑' d : D, wt d.1 * (((Kc T d : ℕ) : ℝ) - T / Delta)‖
        ≤ ∑' d : D, ‖wt d.1 * (((Kc T d : ℕ) : ℝ) - T / Delta)‖ :=
      norm_tsum_le_tsum_norm hfsum.norm
    rw [Real.norm_eq_abs] at h1
    refine le_trans h1 ?_
    have h2 : ∑' d : D, ‖wt d.1 * (((Kc T d : ℕ) : ℝ) - T / Delta)‖ ≤ ∑' d : D, wt d.1 :=
      Summable.tsum_le_tsum hbound hfsum.norm W_summable
    exact h2
  have hz : 0 < zeta6 := zeta6_pos
  have hnn : (0 : ℝ) ≤ 2 * zeta6 / T := div_nonneg (by linarith) (le_of_lt hTpos)
  have hstep : 2 * zeta6 * S / T - 2 * zeta6 * W / Delta
      = (2 * zeta6 / T) * (S - (T / Delta) * W) := by
    field_simp
  rw [hstep, abs_mul, abs_of_nonneg hnn]
  calc (2 * zeta6 / T) * |S - (T / Delta) * W| ≤ (2 * zeta6 / T) * W :=
        mul_le_mul_of_nonneg_left hle hnn
    _ = 2 * zeta6 * W / T := by ring

/-- **`a_η(φ) = lim_{T→∞} Φ_φ(T)/T = 2 ζ(6) W / Δ_φ`** where
`W = ∑_{d reduced primitive} N_R(d)^{-3}`.  This is the analytic half of Theorem 7.2. -/
theorem aEtaPhi_limit :
    Tendsto (fun T : ℝ => Phi T / T) atTop (𝓝 (2 * zeta6 * W / Delta)) := by
  have hlim : Tendsto (fun T : ℝ => 2 * zeta6 * W / T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (2 * zeta6 * W) * T⁻¹) atTop (𝓝 ((2 * zeta6 * W) * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h1
    refine h1.congr (fun T => ?_)
    rw [div_eq_mul_inv]
  have ht1 : Tendsto (fun T : ℝ => 2 * zeta6 * W / Delta + 2 * zeta6 * W / T) atTop
      (𝓝 (2 * zeta6 * W / Delta)) := by
    simpa using tendsto_const_nhds.add hlim
  have ht2 : Tendsto (fun T : ℝ => 2 * zeta6 * W / Delta - 2 * zeta6 * W / T) atTop
      (𝓝 (2 * zeta6 * W / Delta)) := by
    simpa using tendsto_const_nhds.sub hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht2 ht1 ?_ ?_
  · filter_upwards [eventually_ge_atTop Delta] with T hT
    have h := (abs_le.mp (Phi_asymptotic T hT)).1
    linarith
  · filter_upwards [eventually_ge_atTop Delta] with T hT
    have h := (abs_le.mp (Phi_asymptotic T hT)).2
    linarith

/-! ## 10. The value at `φ`: `L(3, χ_5)` and the conditional form of `thm:phi2` -/

/-- `ζ(3) = ∑_{n ≥ 1} n^{-3}`. -/
noncomputable def zeta3 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-3 : ℤ)

/-- The quadratic Dirichlet character `χ_5` mod `5` (`1, -1, -1, 1, 0` on residues `1,2,3,4,0`). -/
def chi5 (n : ℕ) : ℝ :=
  if 5 ∣ n then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

/-- `L(3, χ_5) = ∑_{n ≥ 1} χ_5(n) n^{-3}` (the absolutely convergent Dirichlet series). -/
noncomputable def Lchi5 : ℝ := ∑' n : ℕ, chi5 n * (n : ℝ) ^ (-3 : ℤ)

theorem chi5_one : chi5 1 = 1 := by norm_num [chi5]

theorem chi5_values (n : ℕ) (hn : ¬ (5 ∣ n)) :
    chi5 n = if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1 := by
  simp [chi5, hn]

/-- `χ_5(m²) = 0` if `5 ∣ m` and `= 1` otherwise (so `∑_m χ_5(m²) m^{-6} = (1 − 5^{-6}) ζ(6)`). -/
theorem chi5_sq (m : ℕ) : chi5 (m * m) = if 5 ∣ m then 0 else 1 := by
  by_cases h5 : 5 ∣ m
  · have h25 : 5 ∣ m * m := dvd_mul_of_dvd_left h5 m
    simp [chi5, h25, h5]
  · have h25 : ¬ (5 ∣ m * m) := by
      intro h
      have hp : Nat.Prime 5 := by norm_num
      rcases hp.dvd_mul.mp h with h' | h'
      · exact h5 h'
      · exact h5 h'
    have hmod : (m * m) % 5 = 1 ∨ (m * m) % 5 = 4 := by
      have h1 : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
      rcases h1 with h | h | h | h <;> rw [Nat.mul_mod, h] <;> decide
    simp [chi5, h25, h5, hmod]

theorem tsum_chi5_sq_mass :
    (∑' m : ℕ, chi5 (m * m) * (m : ℝ) ^ (-6 : ℤ)) = (1 - (5 : ℝ) ^ (-6 : ℤ)) * zeta6 := by
  have hmass : (∑' m : ℕ, if (5 : ℕ) ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0)
      = (5 : ℝ) ^ (-6 : ℤ) * zeta6 := multiples_law 5 (by norm_num)
  have hpt : ∀ m : ℕ, chi5 (m * m) * (m : ℝ) ^ (-6 : ℤ)
      = (m : ℝ) ^ (-6 : ℤ) - (if (5 : ℕ) ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0) := by
    intro m
    rw [chi5_sq m]
    by_cases h5 : 5 ∣ m
    · rw [if_pos h5, if_pos h5]; ring
    · rw [if_neg h5, if_neg h5]; ring
  rw [tsum_congr hpt, summable_pow6.tsum_sub (by
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> [exact le_rfl; positivity]) summable_pow6), hmass]
  simp only [zeta6]
  ring

/-- **Theorem 7.2 (`thm:phi2`), conditional form.**  If the arithmetic identity
`ζ(6) W = ζ(3) L(3, χ_5)` holds (equivalently `ζ_{ℤ[φ]}(3) = ζ(3) L(3, χ_5)`), then the
amplitude at `φ` is `ζ(3) L(3, χ_5) / log φ`. -/
theorem thm_phi2_conditional (hZ : zeta6 * W = zeta3 * Lchi5) :
    Tendsto (fun T : ℝ => Phi T / T) atTop (𝓝 (zeta3 * Lchi5 / Real.log ph)) := by
  have hlog : Real.log ph ≠ 0 := ne_of_gt (Real.log_pos ph_gt_one)
  have h : 2 * zeta6 * W / Delta = zeta3 * Lchi5 / Real.log ph := by
    unfold Delta
    rw [show 2 * zeta6 * W = 2 * (zeta6 * W) by ring, hZ]
    field_simp
  rw [← h]
  exact aEtaPhi_limit

/-! ## 11. The twist `χ_5 ∘ N_R`: the analytic half of `thm:phi4` -/

theorem chi5_mod (n : ℕ) : chi5 (n % 5) = chi5 n := by
  have h1 : (n % 5) % 5 = n % 5 := Nat.mod_mod_of_dvd n (dvd_refl 5)
  have hdvd : (5 ∣ n % 5) ↔ 5 ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    rw [h1]
  unfold chi5
  simp only [hdvd]
  rw [h1]

theorem chi5_mul (a b : ℕ) : chi5 (a * b) = chi5 a * chi5 b := by
  have hmul : (a * b) % 5 = ((a % 5) * (b % 5)) % 5 := Nat.mul_mod ..
  rw [← chi5_mod (a * b), hmul, chi5_mod ((a % 5) * (b % 5)), ← chi5_mod a, ← chi5_mod b]
  have ha : a % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hb : b % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases a % 5 <;> interval_cases b % 5 <;> norm_num [chi5]

theorem chi5_abs_le (n : ℕ) : |chi5 n| ≤ 1 := by
  unfold chi5; split_ifs <;> norm_num

/-- `χ_5(N_R(v))` on integer vectors. -/
def chi5V (v : V) : ℝ := chi5 (Nf v).natAbs

theorem chi5V_neg (v : V) : chi5V (-v.1, -v.2) = chi5V v := by
  simp only [chi5V, Nf_neg]

theorem chi5V_Mact (v : V) : chi5V (Mact v) = chi5V v := by
  simp only [chi5V, Nf_Mact]

theorem chi5V_Mact_iter (k : ℕ) (v : V) : chi5V (Mact^[k] v) = chi5V v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', chi5V_Mact, ih]

theorem chi5V_smulZ (m : ℤ) (v : V) :
    chi5V (smulZ m v) = chi5 (Int.natAbs m * Int.natAbs m) * chi5V v := by
  simp only [chi5V, Nf_smulZ]
  have h1 : (m ^ 2 * Nf v).natAbs = Int.natAbs m * Int.natAbs m * (Nf v).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    ring
  rw [h1, chi5_mul]

theorem chi5V_abs_le (v : V) : |chi5V v| ≤ 1 := chi5_abs_le _

/-- The chamber sum with the twist `χ_5 ∘ N_R`. -/
noncomputable def PhiTw (T : ℝ) : ℝ :=
  ∑' v : V, if 0 < Nf v ∧ 0 < rap v ∧ rap v < T then chi5V v * wt v else 0

theorem summable_half_tw (T : ℝ) (hT : 0 < T) :
    Summable (fun v : V => if Cplus v ∧ rap v < T then chi5V v * wt v else 0) := by
  have h0 := summable_half T hT
  refine Summable.of_norm_bounded (f := fun v : V => if Cplus v ∧ rap v < T then chi5V v * wt v else 0)
    h0 (fun v => ?_)
  by_cases hC : Cplus v ∧ rap v < T
  · rw [if_pos hC]
    rw [if_pos hC, Real.norm_eq_abs, abs_mul]
    have h1 : |wt v| = wt v := abs_of_nonneg (le_of_lt (wt_pos hC.1.2.2))
    rw [h1]
    exact mul_le_of_le_one_left (le_of_lt (wt_pos hC.1.2.2)) (chi5V_abs_le v)
  · rw [if_neg hC, if_neg hC, norm_zero]

/-- **The exact staircase for `χ_5 ∘ N_R`.** -/
theorem PhiTw_eq_staircase (T : ℝ) (hT : 0 < T) :
    PhiTw T = 2 * (∑' m : ℕ, chi5 ((m + 1) * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      ∑' d : D, chi5V d.1 * wt d.1 * ((Kc T d : ℕ) : ℝ) := by
  have hG : ∑' v : V, (if Cplus v ∧ rap v < T then chi5V v * wt v else 0)
      = (∑' m : ℕ, chi5 ((m + 1) * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
          ∑' d : D, chi5V d.1 * wt d.1 * ((Kc T d : ℕ) : ℝ) := by
    have hp : ∀ v : V, (if Cplus v ∧ rap v < T then chi5V v * wt v else 0)
        = {v : V | Cplus v}.indicator (fun v => if rap v < T then chi5V v * wt v else 0) v := by
      intro v
      by_cases hC : Cplus v
      · have hv : v ∈ {v : V | Cplus v} := hC
        rw [Set.indicator_of_mem hv]
        simp [hC]
      · have hv : v ∉ {v : V | Cplus v} := hC
        rw [Set.indicator_of_notMem hv]
        simp [hC]
    have h1 : ∑' v : V, (if Cplus v ∧ rap v < T then chi5V v * wt v else 0)
        = ∑' n : {n : V // Cplus n}, (if rap n.1 < T then chi5V n.1 * wt n.1 else 0) := by
      rw [tsum_congr hp, ← tsum_subtype]
      rfl
    have h2 : (∑' n : {n : V // Cplus n}, (if rap n.1 < T then chi5V n.1 * wt n.1 else 0))
        = ∑' p : ℕ × (ℕ × D),
            (if rap (decompEquiv p).1 < T then chi5V (decompEquiv p).1 * wt (decompEquiv p).1
              else 0) :=
      (Equiv.tsum_eq decompEquiv
        (fun n : {n : V // Cplus n} => if rap n.1 < T then chi5V n.1 * wt n.1 else 0)).symm
    rw [h1, h2]
    have hsummand : (fun p : ℕ × (ℕ × D) =>
        (if rap (decompEquiv p).1 < T then chi5V (decompEquiv p).1 * wt (decompEquiv p).1
          else 0))
        = fun p : ℕ × (ℕ × D) =>
            (chi5 ((p.1 + 1) * (p.1 + 1)) * ((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
              (if rap p.2.2.1 + p.2.1 * Delta < T then chi5V p.2.2.1 * wt p.2.2.1 else 0) := by
      funext p
      rcases p with ⟨m, k, d⟩
      have hval : (decompEquiv (m, (k, d))).1 = smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1) := rfl
      rw [hval]
      have hNv : 0 < Nf (Mact^[k] d.1) := by
        rw [Nf_Mact_iter]; exact (Cplus_of_reduced d.2.1).2.2
      have hc : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by positivity
      have hchiv : chi5V (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1))
          = chi5 ((m + 1) * (m + 1)) * chi5V d.1 := by
        rw [chi5V_smulZ, chi5V_Mact_iter, Int.natAbs_natCast]
      have hcast : ((((m + 1 : ℕ) : ℤ) : ℝ)) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hchiv, rap_smulZ hc hNv, wt_smulZ, wt_Mact_iter, hcast,
        rap_Mact_iter d.1 (Cplus_of_reduced d.2.1).2.2 k]
      split_ifs <;> ring
    rw [hsummand]
    -- summability of the two factors
    have hA : Summable (fun m : ℕ => chi5 ((m + 1) * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by
      refine Summable.of_norm_bounded (f := fun m : ℕ => chi5 ((m + 1) * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))
        (g := fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) ?_ (fun m => ?_)
      · have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
        simpa [Nat.cast_add, Nat.cast_one] using h
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 : |chi5 ((m + 1) * (m + 1))| ≤ 1 := chi5_abs_le _
        have h2 : |((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)| = ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ) :=
          abs_of_nonneg (by positivity)
        rw [h2]
        exact mul_le_of_le_one_left (by positivity) h1
    have hB : Summable (fun q : ℕ × D =>
        if rap q.2.1 + q.1 * Delta < T then chi5V q.2.1 * wt q.2.1 else 0) := by
      have h0 := summable_B T hT
      refine Summable.of_norm_bounded (f := fun q : ℕ × D =>
        if rap q.2.1 + q.1 * Delta < T then chi5V q.2.1 * wt q.2.1 else 0) h0 (fun q => ?_)
      by_cases hcond : rap q.2.1 + q.1 * Delta < T
      · rw [if_pos hcond]
        rw [if_pos hcond, Real.norm_eq_abs, abs_mul]
        have h1 : |wt q.2.1| = wt q.2.1 := abs_of_nonneg (wtD_nonneg q.2)
        rw [h1]
        exact mul_le_of_le_one_left (wtD_nonneg q.2) (chi5V_abs_le q.2.1)
      · rw [if_neg hcond, if_neg hcond, norm_zero]
    have hAnorm : Summable (fun m : ℕ => ‖chi5 ((m + 1) * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)‖) := by
      have hshift : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by
        have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
        simpa [Nat.cast_add, Nat.cast_one] using h
      refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hshift
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |chi5 ((m + 1) * (m + 1))| ≤ 1 := chi5_abs_le _
      have h2 : |((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)| = ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ) :=
        abs_of_nonneg (by positivity)
      rw [h2]
      exact mul_le_of_le_one_left (by positivity) h1
    have hBnorm : Summable (fun q : ℕ × D =>
        ‖if rap q.2.1 + q.1 * Delta < T then chi5V q.2.1 * wt q.2.1 else 0‖) := by
      have h0 := summable_B T hT
      refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) h0
      by_cases hcond : rap q.2.1 + q.1 * Delta < T
      · rw [if_pos hcond]
        rw [if_pos hcond, Real.norm_eq_abs, abs_mul]
        have h1 : |wt q.2.1| = wt q.2.1 := abs_of_nonneg (wtD_nonneg q.2)
        rw [h1]
        exact mul_le_of_le_one_left (wtD_nonneg q.2) (chi5V_abs_le q.2.1)
      · rw [if_neg hcond, if_neg hcond, norm_zero]
    rw [← tsum_mul_tsum_of_summable_norm hAnorm hBnorm]
    congr 1
    -- evaluate the `(k, d)` sum
    rw [hB.tsum_prod]
    set K := Nat.ceil (T / Delta) with hK
    have hsupp : ∀ k ∉ Finset.range K,
        (∑' d : D, (if rap d.1 + k * Delta < T then chi5V d.1 * wt d.1 else 0)) = 0 := by
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      have hrow : ∀ d : D,
          (if rap d.1 + k * Delta < T then chi5V d.1 * wt d.1 else 0) = 0 := by
        intro d
        rw [if_neg]
        have h1 : T ≤ (K : ℝ) * Delta := ceil_mul_Delta hT
        have h2 : (K : ℝ) * Delta ≤ (k : ℝ) * Delta :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (le_of_lt Delta_pos)
        have hrp : 0 < rap d.1 := rap_pos_of_Cplus (Cplus_of_reduced d.2.1)
        nlinarith
      rw [tsum_congr hrow, tsum_zero]
    rw [tsum_eq_sum hsupp]
    have hswap : ∀ s : Finset ℕ, (∀ k ∈ s, Summable (fun d : D =>
        if rap d.1 + k * Delta < T then chi5V d.1 * wt d.1 else 0)) →
        ∑ k ∈ s, (∑' d : D, (if rap d.1 + k * Delta < T then chi5V d.1 * wt d.1 else 0))
          = ∑' d : D, ∑ k ∈ s,
              (if rap d.1 + k * Delta < T then chi5V d.1 * wt d.1 else 0) := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert a s ha ih =>
          intro hs
          have hfa : Summable (fun d : D =>
              if rap d.1 + a * Delta < T then chi5V d.1 * wt d.1 else 0) :=
            hs a (Finset.mem_insert_self a s)
          have hfs : ∀ k ∈ s, Summable (fun d : D =>
              if rap d.1 + k * Delta < T then chi5V d.1 * wt d.1 else 0) :=
            fun k hk => hs k (Finset.mem_insert_of_mem hk)
          simp only [Finset.sum_insert ha]
          rw [hfa.tsum_add (summable_sum hfs), ← ih hfs]
    have hrowsum : ∀ k ∈ Finset.range K, Summable (fun d : D =>
        if rap d.1 + k * Delta < T then chi5V d.1 * wt d.1 else 0) := by
      intro k hk
      refine Summable.of_norm_bounded (f := fun d : D =>
        if rap d.1 + k * Delta < T then chi5V d.1 * wt d.1 else 0) (g := fun d : D => wt d.1)
        W_summable (fun d => ?_)
      by_cases hcond : rap d.1 + k * Delta < T
      · rw [if_pos hcond, Real.norm_eq_abs, abs_mul]
        have h1 : |wt d.1| = wt d.1 := abs_of_nonneg (wtD_nonneg d)
        rw [h1]
        have h2 := chi5V_abs_le d.1
        nlinarith [wtD_nonneg d]
      · rw [if_neg hcond, norm_zero]; exact wtD_nonneg d
    rw [hswap _ hrowsum]
    refine tsum_congr (fun d => ?_)
    rw [← Finset.sum_filter (s := Finset.range K)
      (p := fun k => rap d.1 + k * Delta < T) (f := fun _ => chi5V d.1 * wt d.1)]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
  -- the two-sided chamber sum
  have hg : Summable (fun v : V => if Cplus v ∧ rap v < T then chi5V v * wt v else 0) :=
    summable_half_tw T hT
  have hgneg : Summable (fun v : V =>
      (fun v : V => if Cplus v ∧ rap v < T then chi5V v * wt v else 0) (-v.1, -v.2)) := by
    apply hg.comp_injective
    intro a b h
    have h1 : -a.1 = -b.1 := congrArg Prod.fst h
    have h2 : -a.2 = -b.2 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  have hpt : ∀ v : V, (if 0 < Nf v ∧ 0 < rap v ∧ rap v < T then chi5V v * wt v else 0)
      = (if Cplus v ∧ rap v < T then chi5V v * wt v else 0)
        + (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
            chi5V (-v.1, -v.2) * wt (-v.1, -v.2) else 0) := by
    intro v
    by_cases hC : Cplus v
    · have hrp : 0 < rap v := rap_pos_of_Cplus hC
      have hnot : ¬ Cplus (-v.1, -v.2) := by
        intro h; have h1 := h.2.1; have h2 := hC.2.1; simp at h1 h2; linarith
      by_cases hT' : rap v < T
      · rw [if_pos ⟨hC.2.2, hrp, hT'⟩, if_pos ⟨hC, hT'⟩, if_neg (by simp [hnot])]; ring
      · rw [if_neg (by simp [hT']), if_neg (by simp [hT']), if_neg (by simp [hnot])]; ring
    · by_cases hC' : Cplus (-v.1, -v.2)
      · have hN : 0 < Nf v := by rw [← Nf_neg]; exact hC'.2.2
        have hrp : 0 < rap v := by rw [← rap_neg]; exact rap_pos_of_Cplus hC'
        have hrap' : rap (-v.1, -v.2) = rap v := rap_neg v
        by_cases hT' : rap v < T
        · rw [if_pos ⟨hN, hrp, hT'⟩, if_neg (by simp [hC]),
            if_pos ⟨hC', by linarith⟩, chi5V_neg, wt_neg]
          ring
        · rw [if_neg (by simp [hT']), if_neg (by simp [hC]), if_neg (by simp [hrap', hT'])]
          ring
      · have hnot : ¬ (0 < Nf v ∧ 0 < rap v ∧ rap v < T) := by
          intro h
          rcases (chamber_iff v).1 ⟨h.1, h.2.1⟩ with hc | hc
          · exact hC hc
          · exact hC' hc
        rw [if_neg hnot, if_neg (by simp [hC]), if_neg (by simp [hC'])]; ring
  calc PhiTw T = ∑' v : V, ((if Cplus v ∧ rap v < T then chi5V v * wt v else 0)
        + (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
            chi5V (-v.1, -v.2) * wt (-v.1, -v.2) else 0)) := tsum_congr hpt
    _ = ∑' v : V, (if Cplus v ∧ rap v < T then chi5V v * wt v else 0)
        + ∑' v : V, (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
            chi5V (-v.1, -v.2) * wt (-v.1, -v.2) else 0) := hg.tsum_add hgneg
    _ = 2 * ∑' v : V, (if Cplus v ∧ rap v < T then chi5V v * wt v else 0) := by
        have heq : ∑' v : V, (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
              chi5V (-v.1, -v.2) * wt (-v.1, -v.2) else 0)
            = ∑' v : V, (if Cplus v ∧ rap v < T then chi5V v * wt v else 0) :=
          Equiv.tsum_eq (Equiv.neg V)
            (fun v : V => if Cplus v ∧ rap v < T then chi5V v * wt v else 0)
        rw [heq]; ring
    _ = 2 * ((∑' m : ℕ, chi5 ((m + 1) * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
          ∑' d : D, chi5V d.1 * wt d.1 * ((Kc T d : ℕ) : ℝ)) := by rw [hG]
    _ = 2 * (∑' m : ℕ, chi5 ((m + 1) * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
          ∑' d : D, chi5V d.1 * wt d.1 * ((Kc T d : ℕ) : ℝ) := by ring

theorem tsum_twist_shift :
    (∑' m : ℕ, chi5 ((m + 1) * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))
      = (1 - (5 : ℝ) ^ (-6 : ℤ)) * zeta6 := by
  have hsum : Summable (fun n : ℕ => chi5 (n * n) * (n : ℝ) ^ (-6 : ℤ)) := by
    refine Summable.of_norm_bounded (f := fun n : ℕ => chi5 (n * n) * (n : ℝ) ^ (-6 : ℤ))
      (g := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) summable_pow6 (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |chi5 (n * n)| ≤ 1 := chi5_abs_le _
    have h2 : |(n : ℝ) ^ (-6 : ℤ)| = (n : ℝ) ^ (-6 : ℤ) := abs_of_nonneg (by positivity)
    rw [h2]
    exact mul_le_of_le_one_left (by positivity) h1
  have h := hsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at h
  have h0 : chi5 (0 * 0) * ((0 : ℕ) : ℝ) ^ (-6 : ℤ) = 0 := by
    have : chi5 0 = 0 := by norm_num [chi5]
    simp [this]
  rw [h0, zero_add] at h
  rw [h]
  exact tsum_chi5_sq_mass

end

end PhiAtPhi

/-! ## Audit -/

#print axioms PhiAtPhi.phi1
#print axioms PhiAtPhi.phi1_literal_false
#print axioms PhiAtPhi.rap_Mact
#print axioms PhiAtPhi.reduced_rapidity
#print axioms PhiAtPhi.chamber_iff
#print axioms PhiAtPhi.sum_chi_triple
#print axioms PhiAtPhi.ladderMean_chi
#print axioms PhiAtPhi.ladder_twist_average_atom
#print axioms PhiAtPhi.rho_chi
#print axioms PhiAtPhi.rho_Q0
#print axioms PhiAtPhi.Q0_eq_char_combo
#print axioms PhiAtPhi.W_summable
#print axioms PhiAtPhi.Phi_eq_staircase
#print axioms PhiAtPhi.Kc_bounds
#print axioms PhiAtPhi.aEtaPhi_limit
#print axioms PhiAtPhi.thm_phi2_conditional
#print axioms PhiAtPhi.tsum_chi5_sq_mass







/-! ====================================================================== -/


/-!
# T11 additions: character averages at φ and the twisted amplitudes (Theorems 7.3, 7.4)
-/

namespace PhiAtPhi

open Real Filter
open scoped Topology
open Classical

set_option maxHeartbeats 1000000

/-! ## 0. Elementary parity facts -/

theorem pow_neg6_nonneg (m : ℕ) : (0:ℝ) ≤ ((m:ℝ)^(-6:ℤ)) := by
  rw [zpow_neg]; positivity

/-- The class mod 2 of the mirror `−v` equals that of `v`. -/
theorem classOf_neg (v : V) : classOf (-v.1, -v.2) = classOf v := by
  have h1 : ((-v.1 : ℤ) : ZMod 2) = (v.1 : ZMod 2) := by
    have h : (-v.1 : ℤ) = v.1 + (-2) * v.1 := by ring
    rw [h]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2]; ring
  have h2 : ((-v.2 : ℤ) : ZMod 2) = (v.2 : ZMod 2) := by
    have h : (-v.2 : ℤ) = v.2 + (-2) * v.2 := by ring
    rw [h]; push_cast
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20]; ring
  exact Prod.ext h1 h2

/-- The bound `|f (classOf v)| ≤ ∑_g |f g|` for a class function `f` on `G2`. -/
theorem abs_apply_le_sum_abs (f : G2 → ℝ) (g : G2) : |f g| ≤ ∑ h : G2, |f h| :=
  Finset.single_le_sum (fun h _ => abs_nonneg (f h)) (Finset.mem_univ g)

/-! ## 1. Class twists and their chamber sums -/

/-- The atom functional `ρ(f) = ∑_g c(g) f(g)` on class functions, with
`c = (1/64, 21/64, 21/64, 21/64)`. -/
noncomputable def rhoC (f : G2 → ℝ) : ℝ := ∑ g : G2, atomC g * f g

/-- The half-chamber sum with a class twist `f(classOf v)`. -/
noncomputable def PhiClassPlus (f : G2 → ℝ) (T : ℝ) : ℝ :=
  ∑' v : V, if Cplus v ∧ rap v < T then f (classOf v) * wt v else 0

/-- The chamber sum `{N_R > 0, ϑ > 0}` cut at `T`, with a class twist. -/
noncomputable def PhiClass (f : G2 → ℝ) (T : ℝ) : ℝ :=
  ∑' v : V, if 0 < Nf v ∧ 0 < rap v ∧ rap v < T then f (classOf v) * wt v else 0

theorem summable_half_class (f : G2 → ℝ) (T : ℝ) (hT : 0 < T) :
    Summable (fun v : V => if Cplus v ∧ rap v < T then f (classOf v) * wt v else 0) := by
  set C := ∑ h : G2, |f h| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
  refine Summable.of_norm_bounded ((summable_half T hT).mul_left C) (fun v => ?_)
  by_cases h : Cplus v ∧ rap v < T
  · rw [if_pos h, if_pos h, Real.norm_eq_abs, abs_mul]
    have hwt : 0 ≤ wt v := le_of_lt (wt_pos h.1.2.2)
    rw [abs_of_nonneg hwt]
    exact mul_le_mul_of_nonneg_right (abs_apply_le_sum_abs f (classOf v)) hwt
  · rw [if_neg h, if_neg h, norm_zero]
    simp [h]

theorem PhiClass_eq_two_plus (f : G2 → ℝ) (T : ℝ) :
    PhiClass f T = 2 * PhiClassPlus f T := by
  have hpt : ∀ v : V, (if 0 < Nf v ∧ 0 < rap v ∧ rap v < T then f (classOf v) * wt v else 0)
      = (if Cplus v ∧ rap v < T then f (classOf v) * wt v else 0)
        + (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
            f (classOf (-v.1, -v.2)) * wt (-v.1, -v.2) else 0) := by
    intro v
    by_cases hC : Cplus v
    · have hrp : 0 < rap v := rap_pos_of_Cplus hC
      have hnot : ¬ Cplus (-v.1, -v.2) := by
        intro h; have h1 := h.2.1; have h2 := hC.2.1; simp at h1 h2; linarith
      by_cases hT' : rap v < T
      · rw [if_pos ⟨hC.2.2, hrp, hT'⟩, if_pos ⟨hC, hT'⟩, if_neg (by simp [hnot])]; ring
      · rw [if_neg (by simp [hT']), if_neg (by simp [hT']), if_neg (by simp [hnot])]; ring
    · by_cases hC' : Cplus (-v.1, -v.2)
      · have hN : 0 < Nf v := by rw [← Nf_neg]; exact hC'.2.2
        have hrp : 0 < rap v := by rw [← rap_neg]; exact rap_pos_of_Cplus hC'
        have hrap' : rap (-v.1, -v.2) = rap v := rap_neg v
        have hcl : classOf (-v.1, -v.2) = classOf v := classOf_neg v
        have hwt : wt (-v.1, -v.2) = wt v := wt_neg v
        by_cases hT' : rap v < T
        · rw [if_pos ⟨hN, hrp, hT'⟩, if_neg (by simp [hC]), if_pos ⟨hC', by linarith⟩,
            hcl, hwt]
          ring
        · rw [if_neg (by simp [hT']), if_neg (by simp [hC]), if_neg (by simp [hrap', hT'])]
          ring
      · have hnot : ¬ (0 < Nf v ∧ 0 < rap v ∧ rap v < T) := by
          intro h
          rcases (chamber_iff v).1 ⟨h.1, h.2.1⟩ with hc | hc
          · exact hC hc
          · exact hC' hc
        rw [if_neg hnot, if_neg (by simp [hC]), if_neg (by simp [hC'])]; ring
  have hf : Summable (fun v : V => if Cplus v ∧ rap v < T then f (classOf v) * wt v else 0) := by
    by_cases hT : 0 < T
    · exact summable_half_class f T hT
    · refine Summable.of_norm_bounded (g := fun _ : V => (0:ℝ)) summable_zero (fun v => ?_)
      by_cases h : Cplus v ∧ rap v < T
      · have hrp : 0 < rap v := rap_pos_of_Cplus h.1
        linarith
      · rw [if_neg h, norm_zero]
  have hgneg : Summable (fun v : V =>
      (fun v : V => if Cplus v ∧ rap v < T then f (classOf v) * wt v else 0) (-v.1, -v.2)) := by
    apply hf.comp_injective
    intro a b h
    have h1 : -a.1 = -b.1 := congrArg Prod.fst h
    have h2 : -a.2 = -b.2 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  have hneg : ∑' v : V, (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
        f (classOf (-v.1, -v.2)) * wt (-v.1, -v.2) else 0)
      = ∑' v : V, (if Cplus v ∧ rap v < T then f (classOf v) * wt v else 0) := by
    let e : V ≃ V :=
      { toFun := fun v => (-v.1, -v.2)
        invFun := fun v => (-v.1, -v.2)
        left_inv := fun v => by ext <;> simp
        right_inv := fun v => by ext <;> simp }
    have h := Equiv.tsum_eq e
      (fun v : V => if Cplus v ∧ rap v < T then f (classOf v) * wt v else 0)
    -- h : ∑' c, (fun v => ... ) (e c) = ∑' b, (fun v => ...) b
    rw [← h]
    refine tsum_congr (fun v => ?_)
    simp only [e, Equiv.coe_fn_mk, classOf_neg, wt_neg]
  calc PhiClass f T
      = ∑' v : V, ((if Cplus v ∧ rap v < T then f (classOf v) * wt v else 0)
          + (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
              f (classOf (-v.1, -v.2)) * wt (-v.1, -v.2) else 0)) := tsum_congr hpt
    _ = ∑' v : V, (if Cplus v ∧ rap v < T then f (classOf v) * wt v else 0)
          + ∑' v : V, (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
              f (classOf (-v.1, -v.2)) * wt (-v.1, -v.2) else 0) := hf.tsum_add hgneg
    _ = 2 * ∑' v : V, (if Cplus v ∧ rap v < T then f (classOf v) * wt v else 0) := by
        rw [hneg]; ring

/-! ## 2. The ray values and the 3-periodicity in the ladder coordinate -/

/-- The `m`-sum along the ladder through `d` at level `k`:
`rayC f d k = ∑_{m ≥ 1} m⁻⁶ f(classOf(m M^k d))`. -/
noncomputable def rayC (f : G2 → ℝ) (d : D) (k : ℕ) : ℝ :=
  ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
    f (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))

theorem classOf_smulZ_Mact_iter_add (m : ℤ) (v : V) (q j : ℕ) :
    classOf (smulZ m (Mact^[3 * q + j] v)) = classOf (smulZ m (Mact^[j] v)) := by
  by_cases h2 : (2 : ℤ) ∣ m
  · rw [classOf_smulZ_even h2, classOf_smulZ_even h2]
  · rw [classOf_smulZ_odd h2, classOf_smulZ_odd h2]
    rw [classOf_Mact_iter, classOf_Mact_iter]
    rw [show 3 * q + j = j + 3 * q by omega, Function.iterate_add_apply,
      Mcls_iter_mul_three]

theorem rayC_period (f : G2 → ℝ) (d : D) (q j : ℕ) :
    rayC f d (3 * q + j) = rayC f d j := by
  unfold rayC
  refine tsum_congr (fun m => ?_)
  rw [classOf_smulZ_Mact_iter_add]

/-- The unshifted `ℕ`-sum form of `rayC`. -/
theorem rayC_eq_nat (f : G2 → ℝ) (d : D) (k : ℕ) :
    rayC f d k = ∑' m : ℕ, (((m : ℕ) : ℝ) ^ (-6 : ℤ)) *
      f (classOf (smulZ (m : ℤ) (Mact^[k] d.1))) := by
  unfold rayC
  set g : ℕ → ℝ := fun m => (((m : ℕ) : ℝ) ^ (-6 : ℤ)) *
      f (classOf (smulZ (m : ℤ) (Mact^[k] d.1))) with hg
  have hg0 : g 0 = 0 := by simp [g]
  have hpow : Summable (fun m : ℕ => (((m : ℕ) : ℝ) ^ (-6 : ℤ))) := by
    simpa using summable_pow6
  have hsum : Summable g := by
    set C := ∑ h : G2, |f h| with hC
    have hC0 : 0 ≤ C := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
    refine Summable.of_norm_bounded (hpow.mul_left C) (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_neg6_nonneg m)]
    have hf := abs_apply_le_sum_abs f (classOf (smulZ (m : ℤ) (Mact^[k] d.1)))
    calc ((m : ℝ) ^ (-6 : ℤ)) * |f (classOf (smulZ (m : ℤ) (Mact^[k] d.1)))|
        ≤ ((m : ℝ) ^ (-6 : ℤ)) * C := mul_le_mul_of_nonneg_left hf (pow_neg6_nonneg m)
      _ = C * ((m : ℝ) ^ (-6 : ℤ)) := mul_comm _ _
  have h := hsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at h
  rw [hg0, zero_add] at h
  rw [← h]

theorem summable_ray_nat (f : G2 → ℝ) (d : D) (k : ℕ) :
    Summable (fun m : ℕ => (((m : ℕ) : ℝ) ^ (-6 : ℤ)) *
      f (classOf (smulZ (m : ℤ) (Mact^[k] d.1)))) := by
  set C := ∑ h : G2, |f h| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
  have hpow : Summable (fun m : ℕ => (((m : ℕ) : ℝ) ^ (-6 : ℤ))) := by
    simpa using summable_pow6
  refine Summable.of_norm_bounded (hpow.mul_left C) (fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_neg6_nonneg m)]
  have hf := abs_apply_le_sum_abs f (classOf (smulZ (m : ℤ) (Mact^[k] d.1)))
  calc ((m : ℝ) ^ (-6 : ℤ)) * |f (classOf (smulZ (m : ℤ) (Mact^[k] d.1)))|
      ≤ ((m : ℝ) ^ (-6 : ℤ)) * C := mul_le_mul_of_nonneg_left hf (pow_neg6_nonneg m)
    _ = C * ((m : ℝ) ^ (-6 : ℤ)) := mul_comm _ _

/-- The one-block mean identity: a block of three consecutive ladder levels has `m`-averaged
value `zeta6 * rhoC f`. -/
theorem rayC_block (f : G2 → ℝ) (d : D) :
    ∑ j ∈ Finset.range 3, rayC f d j = 3 * (zeta6 * rhoC f) := by
  have hd : classOf d.1 ≠ 0 := by
    rcases d.2 with ⟨hdR, hprim⟩
    intro h0
    have h1 : (d.1.1 : ZMod 2) = 0 := congrArg Prod.fst h0
    have h2 : (d.1.2 : ZMod 2) = 0 := congrArg Prod.snd h0
    have h2a : (2 : ℤ) ∣ d.1.1 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd d.1.1 2).mp h1
      simpa using this
    have h2b : (2 : ℤ) ∣ d.1.2 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd d.1.2 2).mp h2
      simpa using this
    have hg : (2 : ℤ) ∣ (Int.gcd d.1.1 d.1.2 : ℤ) := by
      exact_mod_cast Int.dvd_gcd h2a h2b
    rw [hprim] at hg
    norm_num at hg
  have hsumm : ∀ j : ℕ, Summable (fun m : ℕ => (((m : ℕ) : ℝ) ^ (-6 : ℤ)) *
      f (classOf (smulZ (m : ℤ) (Mact^[j] d.1)))) := fun j => summable_ray_nat f d j
  -- Bring the block sum into the unshifted ℕ-sum form
  have hstep1 : ∑ j ∈ Finset.range 3, rayC f d j
      = ∑ j ∈ Finset.range 3, ∑' m : ℕ, (((m : ℕ) : ℝ) ^ (-6 : ℤ)) *
          f (classOf (smulZ (m : ℤ) (Mact^[j] d.1))) := by
    refine Finset.sum_congr rfl (fun j hj => rayC_eq_nat f d j)
  have hstep2 : ∑ j ∈ Finset.range 3, ∑' m : ℕ, (((m : ℕ) : ℝ) ^ (-6 : ℤ)) *
          f (classOf (smulZ (m : ℤ) (Mact^[j] d.1)))
      = ∑' m : ℕ, ∑ j ∈ Finset.range 3, (((m : ℕ) : ℝ) ^ (-6 : ℤ)) *
          f (classOf (smulZ (m : ℤ) (Mact^[j] d.1))) := by
    rw [Summable.tsum_finsetSum (fun j hj => hsumm j)]
  have hstep3 : ∑' m : ℕ, ∑ j ∈ Finset.range 3, (((m : ℕ) : ℝ) ^ (-6 : ℤ)) *
          f (classOf (smulZ (m : ℤ) (Mact^[j] d.1)))
      = ∑' m : ℕ, (((m : ℕ) : ℝ) ^ (-6 : ℤ)) *
          ∑ j ∈ Finset.range 3, f (classOf (smulZ (m : ℤ) (Mact^[j] d.1))) := by
    refine tsum_congr (fun m => ?_)
    rw [Finset.mul_sum]
  have htarget : ∑' m : ℕ, (((m : ℕ) : ℝ) ^ (-6 : ℤ)) *
          ∑ j ∈ Finset.range 3, f (classOf (smulZ (m : ℤ) (Mact^[j] d.1)))
      = 3 * (zeta6 * rhoC f) := by
    have h := ladder_twist_average_atom f hd
    have hz := zeta6_ne_zero
    set T := ∑' m : ℕ, (((m : ℕ) : ℝ) ^ (-6 : ℤ)) *
          ∑ j ∈ Finset.range 3, f (classOf (smulZ (m : ℤ) (Mact^[j] d.1))) with hT
    have hsplit : (∑' m : ℕ, ((m : ℝ) ^ (-6 : ℤ)) *
          ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (classOf (smulZ (m : ℤ) (Mact^[j] d)))))
        = (1 / 3 : ℝ) * T := by
      rw [hT]
      rw [← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      ring
    rw [hsplit] at h
    -- h : (1/zeta6) * ((1/3) * T) = rhoC f
    have h2 : T = 3 * zeta6 * rhoC f := by
      have hh := congrArg (fun x => zeta6 * x) h
      have h1 : zeta6 * ((1 / zeta6) * ((1 / 3 : ℝ) * T)) = (1 / 3 : ℝ) * T := by
        field_simp [hz]
      rw [h1] at hh
      calc T = 3 * ((1 / 3 : ℝ) * T) := by ring
        _ = 3 * (zeta6 * (∑ g : G2, atomC g * f g)) := by rw [hh]
        _ = 3 * zeta6 * rhoC f := by rw [rhoC]; ring
    rw [h2]; ring
  rw [hstep1, hstep2, hstep3, htarget]

/-! ## 3. The exact staircase for a class twist -/

/-- The summand on the decomposition coordinates `(m, k, d)` with a class factor. -/
noncomputable def Hfun (f : G2 → ℝ) (T : ℝ) (p : ℕ × (ℕ × D)) : ℝ :=
  if rap p.2.2.1 + p.2.1 * Delta < T then
    (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      (f (classOf (smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[p.2.1] p.2.2.1))) * wt p.2.2.1)
  else 0

theorem PhiClassPlus_decomp (f : G2 → ℝ) (T : ℝ) (hT : 0 < T) :
    PhiClassPlus f T = ∑' p : ℕ × (ℕ × D), Hfun f T p := by
  have hp : ∀ v : V, (if Cplus v ∧ rap v < T then f (classOf v) * wt v else 0)
      = {v : V | Cplus v}.indicator
          (fun v => if rap v < T then f (classOf v) * wt v else 0) v := by
    intro v
    by_cases hC : Cplus v
    · have hv : v ∈ {v : V | Cplus v} := hC
      rw [Set.indicator_of_mem hv]; simp [hC]
    · have hv : v ∉ {v : V | Cplus v} := hC
      rw [Set.indicator_of_notMem hv]; simp [hC]
  have h1 : PhiClassPlus f T = ∑' n : {n : V // Cplus n},
      (if rap n.1 < T then f (classOf n.1) * wt n.1 else 0) := by
    unfold PhiClassPlus
    rw [tsum_congr hp, ← tsum_subtype]
    rfl
  have h2 : (∑' n : {n : V // Cplus n},
      (if rap n.1 < T then f (classOf n.1) * wt n.1 else 0))
      = ∑' p : ℕ × (ℕ × D),
          (if rap (decompEquiv p).1 < T then f (classOf (decompEquiv p).1) * wt (decompEquiv p).1
            else 0) :=
    (Equiv.tsum_eq decompEquiv
      (fun n : {n : V // Cplus n} =>
        if rap n.1 < T then f (classOf n.1) * wt n.1 else 0)).symm
  rw [h1, h2]
  refine tsum_congr (fun p => ?_)
  unfold Hfun
  have hval : (decompEquiv p).1 = smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[p.2.1] p.2.2.1) := rfl
  rw [hval]
  have hNv : 0 < Nf (Mact^[p.2.1] p.2.2.1) := by
    rw [Nf_Mact_iter]; exact (Cplus_of_reduced p.2.2.2.1).2.2
  have hc : (0 : ℤ) < ((p.1 + 1 : ℕ) : ℤ) := by positivity
  rw [rap_smulZ hc hNv, wt_smulZ,
    rap_Mact_iter p.2.2.1 (Cplus_of_reduced p.2.2.2.1).2.2 p.2.1, wt_Mact_iter]
  have hcast : ((((p.1 + 1 : ℕ) : ℤ) : ℝ)) = ((p.1 + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  split_ifs <;> ring

theorem summable_Hfun (f : G2 → ℝ) (T : ℝ) (hT : 0 < T) :
    Summable (Hfun f T) := by
  set C := ∑ h : G2, |f h| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
  have hmaj := (summable_triple T hT).mul_left C
  refine Summable.of_norm_bounded hmaj (fun p => ?_)
  unfold Hfun
  by_cases hcond : rap p.2.2.1 + p.2.1 * Delta < T
  · rw [if_pos hcond, if_pos hcond, Real.norm_eq_abs]
    have hm : 0 ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by positivity
    have hwt : 0 ≤ wt p.2.2.1 := wtD_nonneg p.2.2
    rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hwt]
    have hf := abs_apply_le_sum_abs f (classOf (smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[p.2.1] p.2.2.1)))
    calc (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (|f (classOf (smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[p.2.1] p.2.2.1)))| * wt p.2.2.1)
        ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (C * wt p.2.2.1) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hwt) hm
      _ = C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.2.1) := by ring
  · rw [if_neg hcond, if_neg hcond, norm_zero]
    simp

/-- Swapping the `m`-sum with the `d`-sum at fixed `k`. -/
theorem Hfun_fixed_k_summable (f : G2 → ℝ) (T : ℝ) (k : ℕ) :
    Summable (Function.uncurry (fun (m : ℕ) (d : D) => Hfun f T (m, (k, d)))) := by
  set C := ∑ h : G2, |f h| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
  have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hB : Summable (fun d : D => wt d.1) := W_summable
  have hprod : Summable (fun p : ℕ × D => (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) :=
    hA.mul_of_nonneg hB (fun m => by positivity) (fun d => wtD_nonneg d)
  refine Summable.of_norm_bounded (hprod.mul_left C) (fun p => ?_)
  show ‖Hfun f T (p.1, (k, p.2))‖ ≤ C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1)
  unfold Hfun
  by_cases hcond : rap p.2.1 + k * Delta < T
  · rw [if_pos hcond, Real.norm_eq_abs]
    have hm : 0 ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by positivity
    have hwt : 0 ≤ wt p.2.1 := wtD_nonneg p.2
    rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hwt]
    have hf := abs_apply_le_sum_abs f (classOf (smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[k] p.2.1)))
    calc (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (|f (classOf (smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[k] p.2.1)))| * wt p.2.1)
        ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (C * wt p.2.1) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hwt) hm
      _ = C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) := by ring
  · rw [if_neg hcond, norm_zero]
    exact mul_nonneg hC0 (mul_nonneg (by positivity) (wtD_nonneg p.2))

/-- The exact staircase for a class twist. -/
theorem PhiClassPlus_eq_staircase (f : G2 → ℝ) (T : ℝ) (hT : 0 < T) :
    PhiClassPlus f T = ∑' d : D, wt d.1 *
      ∑ k ∈ Finset.range (Nat.ceil (T / Delta)),
        if rap d.1 + k * Delta < T then rayC f d k else 0 := by
  rw [PhiClassPlus_decomp f T hT]
  set K := Nat.ceil (T / Delta) with hK
  have hsumm := summable_Hfun f T hT
  rw [hsumm.tsum_prod]
  set C := ∑ h : G2, |f h| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
  -- zero for k ≥ K
  have hzero_k : ∀ (m : ℕ) (k : ℕ) (d : D), K ≤ k → Hfun f T (m, (k, d)) = 0 := by
    intro m k d hk
    unfold Hfun
    rw [if_neg]
    have h1 : T ≤ (K : ℝ) * Delta := ceil_mul_Delta hT
    have h2 : (K : ℝ) * Delta ≤ (k : ℝ) * Delta :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (le_of_lt Delta_pos)
    have hrp : 0 < rap d.1 := rap_pos_of_Cplus (Cplus_of_reduced d.2.1)
    nlinarith
  -- slice summability in `q = (k,d)` for fixed `m`
  have hqsum : ∀ m : ℕ, Summable (fun q : ℕ × D => Hfun f T (m, q)) := by
    intro m
    set M0 := (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))
    have hM0 : 0 ≤ M0 := by positivity
    refine Summable.of_norm_bounded ((summable_B T hT).mul_left (C * M0)) (fun q => ?_)
    show ‖Hfun f T (m, q)‖ ≤ C * M0 * (if rap q.2.1 + q.1 * Delta < T then wt q.2.1 else 0)
    unfold Hfun
    by_cases hcond : rap q.2.1 + q.1 * Delta < T
    · rw [if_pos hcond, if_pos hcond, Real.norm_eq_abs]
      have hwt : 0 ≤ wt q.2.1 := wtD_nonneg q.2
      rw [abs_mul, abs_mul, abs_of_nonneg hM0, abs_of_nonneg hwt]
      have hf := abs_apply_le_sum_abs f
        (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[q.1] q.2.1)))
      calc M0 * (|f (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[q.1] q.2.1)))| * wt q.2.1)
          ≤ M0 * (C * wt q.2.1) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hwt) hM0
        _ = C * M0 * wt q.2.1 := by ring
    · rw [if_neg hcond, if_neg hcond, norm_zero]
      simp
  -- for each fixed m, evaluate the `(k,d)` sum
  have hinner_m : ∀ m : ℕ,
      (∑' q : ℕ × D, Hfun f T (m, q))
        = ∑' d : D, ∑ k ∈ Finset.range K, Hfun f T (m, (k, d)) := by
    intro m
    have hqs := hqsum m
    rw [hqs.tsum_prod]
    have hsupp : ∀ k ∉ Finset.range K, (∑' d : D, Hfun f T (m, (k, d))) = 0 := by
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [tsum_congr (fun d => hzero_k m k d hk), tsum_zero]
    have hrow : ∀ k ∈ Finset.range K, Summable (fun d : D => Hfun f T (m, (k, d))) := by
      intro k hk
      set M0 := (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))
      have hM0 : 0 ≤ M0 := by positivity
      refine Summable.of_norm_bounded (W_summable.mul_left (C * M0)) (fun d => ?_)
      show ‖Hfun f T (m, (k, d))‖ ≤ C * M0 * wt d.1
      unfold Hfun
      by_cases hcond : rap d.1 + k * Delta < T
      · rw [if_pos hcond, Real.norm_eq_abs]
        have hwt : 0 ≤ wt d.1 := wtD_nonneg d
        rw [abs_mul, abs_mul, abs_of_nonneg hM0, abs_of_nonneg hwt]
        have hf := abs_apply_le_sum_abs f
          (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))
        calc M0 * (|f (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))| * wt d.1)
            ≤ M0 * (C * wt d.1) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hwt) hM0
          _ = C * M0 * wt d.1 := by ring
      · rw [if_neg hcond, norm_zero]
        exact mul_nonneg (mul_nonneg hC0 hM0) (wtD_nonneg d)
    rw [tsum_eq_sum hsupp]
    exact (Summable.tsum_finsetSum hrow).symm
  -- swap the `m` and `d` sums, then evaluate
  have hinner_eq : (∑' m : ℕ, ∑' q : ℕ × D, Hfun f T (m, q))
      = ∑' m : ℕ, ∑' d : D, ∑ k ∈ Finset.range K, Hfun f T (m, (k, d)) :=
    tsum_congr hinner_m
  rw [hinner_eq]
  -- summability of the `m,d` double sum of `S m d = ∑_{k<K} Hfun ...`
  set S : ℕ → D → ℝ := fun m d => ∑ k ∈ Finset.range K, Hfun f T (m, (k, d)) with hSdef
  have hSsum : Summable (Function.uncurry S) := by
    have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
      have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hprod : Summable (fun p : ℕ × D => (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) :=
      hA.mul_of_nonneg W_summable (fun m => by positivity) (fun d => wtD_nonneg d)
    refine Summable.of_norm_bounded (hprod.mul_left ((K : ℝ) * C)) (fun p => ?_)
    show ‖S p.1 p.2‖ ≤ (K : ℝ) * C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1)
    rw [hSdef]
    have hterm : ∀ k ∈ Finset.range K, ‖Hfun f T (p.1, (k, p.2))‖
        ≤ C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) := by
      intro k hk
      unfold Hfun
      by_cases hcond : rap p.2.1 + k * Delta < T
      · rw [if_pos hcond, Real.norm_eq_abs]
        have hm : 0 ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by positivity
        have hwt : 0 ≤ wt p.2.1 := wtD_nonneg p.2
        rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hwt]
        have hf := abs_apply_le_sum_abs f (classOf (smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[k] p.2.1)))
        calc (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (|f (classOf (smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[k] p.2.1)))| * wt p.2.1)
            ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (C * wt p.2.1) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hwt) hm
          _ = C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) := by ring
      · rw [if_neg hcond, norm_zero]
        exact mul_nonneg hC0 (mul_nonneg (pow_neg6_nonneg (p.1 + 1)) (wtD_nonneg p.2))
    calc ‖∑ k ∈ Finset.range K, Hfun f T (p.1, (k, p.2))‖
        ≤ ∑ k ∈ Finset.range K, ‖Hfun f T (p.1, (k, p.2))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range K, C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) :=
          Finset.sum_le_sum hterm
      _ = (K : ℝ) * (C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (K : ℝ) * C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) := by ring
  rw [← hSsum.tsum_comm]
  -- evaluate the `m`-sum at fixed `k, d`
  have hmrow : ∀ (k : ℕ) (d : D), Summable (fun m : ℕ => Hfun f T (m, (k, d))) := by
    intro k d
    set C0 := ∑ h : G2, |f h| with hCC
    refine Summable.of_norm_bounded (by
      have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
        have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
        simpa [Nat.cast_add, Nat.cast_one] using h
      exact hA.mul_left (C0 * wt d.1)) (fun m => ?_)
    show ‖Hfun f T (m, (k, d))‖ ≤ C0 * wt d.1 * (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))
    unfold Hfun
    by_cases hcond : rap d.1 + k * Delta < T
    · rw [if_pos hcond, Real.norm_eq_abs]
      have hm : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by positivity
      have hwt : 0 ≤ wt d.1 := wtD_nonneg d
      rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hwt]
      have hf := abs_apply_le_sum_abs f (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))
      calc (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (|f (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))| * wt d.1)
          ≤ (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (C0 * wt d.1) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hwt) hm
        _ = C0 * wt d.1 * (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by ring
    · rw [if_neg hcond, norm_zero]
      have hC0 : 0 ≤ C0 := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
      exact mul_nonneg (mul_nonneg hC0 (wtD_nonneg d)) (pow_neg6_nonneg (m + 1))
  have hrow_eval : ∀ (d : D) (k : ℕ),
      (∑' m : ℕ, Hfun f T (m, (k, d)))
        = if rap d.1 + k * Delta < T then wt d.1 * rayC f d k else 0 := by
    intro d k
    by_cases hcond : rap d.1 + k * Delta < T
    · rw [if_pos hcond]
      have hpt : ∀ m : ℕ, Hfun f T (m, (k, d)) =
          ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
            f (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))) * wt d.1 := by
        intro m
        unfold Hfun
        rw [if_pos hcond]; ring
      rw [tsum_congr hpt]
      rw [tsum_mul_right]
      unfold rayC
      ring
    · rw [if_neg hcond]
      have hpt : ∀ m : ℕ, Hfun f T (m, (k, d)) = 0 := by
        intro m; unfold Hfun; rw [if_neg hcond]
      rw [tsum_congr hpt, tsum_zero]
  -- finish
  have hswap2 : ∀ d : D,
      (∑' m : ℕ, S m d) = ∑ k ∈ Finset.range K, (∑' m : ℕ, Hfun f T (m, (k, d))) := by
    intro d
    rw [hSdef]
    exact (Summable.tsum_finsetSum (s := Finset.range K)
      (f := fun k m => Hfun f T (m, (k, d))) (fun k hk => hmrow k d))
  refine tsum_congr (fun d => ?_)
  rw [hswap2 d]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [hrow_eval d k]
  by_cases hcond : rap d.1 + k * Delta < T <;> simp [hcond]

/-! ## 4. The asymptotics of the class-twist staircase -/

/-- `|ρ(f)| ≤ ∑_g |f g|`. -/
theorem abs_rhoC_le (f : G2 → ℝ) : |rhoC f| ≤ ∑ g : G2, |f g| := by
  unfold rhoC
  calc |∑ g : G2, atomC g * f g|
      ≤ ∑ g : G2, |atomC g * f g| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ g : G2, atomC g * |f g| := by
        refine Finset.sum_congr rfl (fun g hg => ?_)
        rw [abs_mul, abs_of_nonneg (atomC_nonneg g)]
    _ ≤ ∑ g : G2, |f g| := by
        refine Finset.sum_le_sum (fun g hg => ?_)
        exact mul_le_of_le_one_left (abs_nonneg _) (by
          unfold atomC; split_ifs <;> norm_num)

/-- Summability of `rayC`'s summand. -/
theorem summable_rayC_term (f : G2 → ℝ) (d : D) (k : ℕ) :
    Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      f (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))) := by
  set C := ∑ h : G2, |f h| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
  have hshift : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * C) := by
    have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
      have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
      simpa [Nat.cast_add, Nat.cast_one] using h
    exact hA.mul_right C
  refine Summable.of_norm_bounded hshift (fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_neg6_nonneg (m + 1))]
  exact mul_le_mul_of_nonneg_left (abs_apply_le_sum_abs f _) (pow_neg6_nonneg (m + 1))

theorem abs_rayC_le (f : G2 → ℝ) (d : D) (k : ℕ) :
    |rayC f d k| ≤ zeta6 * ∑ h : G2, |f h| := by
  set C := ∑ h : G2, |f h| with hC
  unfold rayC
  have hshift : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * C) := by
    have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
      have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
      simpa [Nat.cast_add, Nat.cast_one] using h
    exact hA.mul_right C
  have hnorm : Summable (fun m : ℕ => ‖(((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      f (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))‖) := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hshift
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_neg6_nonneg (m + 1))]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_sum_abs f _) (pow_neg6_nonneg (m + 1))
  calc |∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
        f (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))|
      ≤ ∑' m : ℕ, ‖(((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
        f (classOf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * C := by
        refine Summable.tsum_le_tsum (fun m => ?_) hnorm hshift
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_neg6_nonneg (m + 1))]
        exact mul_le_mul_of_nonneg_left (abs_apply_le_sum_abs f _) (pow_neg6_nonneg (m + 1))
    _ = (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) * C := tsum_mul_right
    _ = zeta6 * C := by rw [tsum_shift_pow6]

/-- A 3-periodic function summed over `range (3q)`. -/
theorem sum_range_mul_three (g : ℕ → ℝ) (A : ℝ)
    (hper : ∀ q j : ℕ, g (3 * q + j) = g j)
    (h0 : ∑ j ∈ Finset.range 3, g j = 3 * A) :
    ∀ q : ℕ, ∑ k ∈ Finset.range (3 * q), g k = ((3 * q : ℕ) : ℝ) * A := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
      have h3 : 3 * (q + 1) = 3 * q + 3 := by ring
      rw [h3, Finset.sum_range_add, ih]
      have hlast : ∑ j ∈ Finset.range 3, g (3 * q + j) = 3 * A := by
        calc ∑ j ∈ Finset.range 3, g (3 * q + j)
            = ∑ j ∈ Finset.range 3, g j := by
              refine Finset.sum_congr rfl (fun j hj => hper q j)
          _ = 3 * A := h0
      rw [hlast]
      push_cast
      ring

/-- The partial-sum error of the periodic ray values: at most `4 ζ(6) ‖f‖_1`. -/
theorem rayC_sum_error (f : G2 → ℝ) (d : D) (N : ℕ) :
    |(∑ k ∈ Finset.range N, rayC f d k) - (N : ℝ) * (zeta6 * rhoC f)|
      ≤ 4 * zeta6 * (∑ h : G2, |f h|) := by
  set C := ∑ h : G2, |f h| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
  set A := zeta6 * rhoC f with hA
  have hA_bound : |A| ≤ zeta6 * C := by
    rw [hA, abs_mul, abs_of_nonneg (le_of_lt zeta6_pos)]
    exact mul_le_mul_of_nonneg_left (abs_rhoC_le f) (le_of_lt zeta6_pos)
  obtain ⟨q, r, hr, hN⟩ : ∃ q r : ℕ, r < 3 ∧ N = 3 * q + r :=
    ⟨N / 3, N % 3, by omega, by omega⟩
  have hsplit : ∑ k ∈ Finset.range N, rayC f d k
      = ∑ k ∈ Finset.range (3 * q), rayC f d k + ∑ j ∈ Finset.range r, rayC f d j := by
    rw [hN]
    have hdisj : Disjoint (Finset.range (3 * q)) (Finset.Ico (3 * q) (3 * q + r)) := by
      simp only [Finset.disjoint_left, Finset.mem_range, Finset.mem_Ico]
      omega
    have hu : Finset.range (3 * q + r) = Finset.range (3 * q) ∪ Finset.Ico (3 * q) (3 * q + r) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hu, Finset.sum_union hdisj]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : 3 * q + r - 3 * q = r := by omega
    rw [hsub]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    exact rayC_period f d q j
  have hblock : ∑ k ∈ Finset.range (3 * q), rayC f d k = ((3 * q : ℕ) : ℝ) * A :=
    sum_range_mul_three (fun k => rayC f d k) A (fun q j => rayC_period f d q j)
      (by simpa [hA] using rayC_block f d) q
  have hrem : |∑ j ∈ Finset.range r, rayC f d j| ≤ 2 * zeta6 * C := by
    calc |∑ j ∈ Finset.range r, rayC f d j|
        ≤ ∑ j ∈ Finset.range r, |rayC f d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range r, zeta6 * C := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [hC]; exact abs_rayC_le f d j
      _ = (r : ℝ) * (zeta6 * C) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 2 * (zeta6 * C) := by
          have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast (by omega : r ≤ 2)
          exact mul_le_mul_of_nonneg_right hr2 (mul_nonneg (le_of_lt zeta6_pos) hC0)
      _ = 2 * zeta6 * C := by ring
  have hrA : |(r : ℝ) * A| ≤ 2 * zeta6 * C := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ r)]
    have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast (by omega : r ≤ 2)
    calc (r : ℝ) * |A| ≤ 2 * (zeta6 * C) := by
          exact mul_le_mul hr2 hA_bound (abs_nonneg A) (by norm_num)
      _ = 2 * zeta6 * C := by ring
  rw [hsplit, hN]
  have hNcast : ((3 * q + r : ℕ) : ℝ) = (3 * q : ℝ) + (r : ℝ) := by push_cast; ring
  rw [hNcast, hblock]
  have hred : ((3 * q : ℕ) : ℝ) * A + ∑ j ∈ Finset.range r, rayC f d j
      - ((3 * q : ℝ) + (r : ℝ)) * A = ∑ j ∈ Finset.range r, rayC f d j - (r : ℝ) * A := by
    push_cast
    ring
  rw [hred]
  calc |(∑ j ∈ Finset.range r, rayC f d j) - (r : ℝ) * A|
      ≤ |∑ j ∈ Finset.range r, rayC f d j| + |(r : ℝ) * A| := abs_sub _ _
    _ ≤ 2 * zeta6 * C + 2 * zeta6 * C := add_le_add hrem hrA
    _ = 4 * zeta6 * C := by ring

/-- A monotone predicate on `range K` cuts out an initial segment. -/
theorem filter_range_eq_range_card {K : ℕ} {p : ℕ → Prop} [DecidablePred p]
    (hmono : ∀ j k : ℕ, j ≤ k → k < K → p k → p j) :
    (Finset.range K).filter p = Finset.range (((Finset.range K).filter p).card) := by
  set F := (Finset.range K).filter p with hF
  have hmem : ∀ k, k ∈ F ↔ k < K ∧ p k := by
    intro k; simp [hF]
  ext k
  constructor
  · intro hk
    rw [Finset.mem_range]
    by_contra hge
    push Not at hge
    have hsub : Finset.range (k + 1) ⊆ F := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjk : j ≤ k := by omega
      have hkK : k < K := (hmem k).1 hk |>.1
      rw [hmem]
      exact ⟨by omega, hmono j k hjk hkK ((hmem k).1 hk).2⟩
    have hcard : k + 1 ≤ F.card := by
      have := Finset.card_le_card hsub
      simpa using this
    omega
  · intro hk
    rw [Finset.mem_range] at hk
    by_contra hnot
    have hsub : F ⊆ Finset.range k := by
      intro j hj
      rw [hmem] at hj
      rw [Finset.mem_range]
      by_contra hjk
      push Not at hjk
      exact hnot ((hmem k).2 ⟨by have := hj.1; omega, hmono k j (by omega) hj.1 hj.2⟩)
    have hcard : F.card ≤ k := by
      have := Finset.card_le_card hsub
      simpa using this
    omega

/-- The filtered `k`-sum in the staircase equals the sum over `range (Kc T d)`. -/
theorem sum_filtered_eq_Kc (f : G2 → ℝ) (T : ℝ) (d : D) :
    (∑ k ∈ Finset.range (Nat.ceil (T / Delta)),
        if rap d.1 + k * Delta < T then rayC f d k else 0)
      = ∑ k ∈ Finset.range (Kc T d), rayC f d k := by
  have hmono : ∀ j k : ℕ, j ≤ k → k < Nat.ceil (T / Delta) →
      rap d.1 + k * Delta < T → rap d.1 + j * Delta < T := by
    intro j k hjk hk hcond
    have hΔ : 0 < Delta := Delta_pos
    have hcast : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    nlinarith
  have hF := filter_range_eq_range_card (K := Nat.ceil (T / Delta))
    (p := fun k => rap d.1 + k * Delta < T) hmono
  have hsum : (∑ k ∈ Finset.range (Nat.ceil (T / Delta)),
        if rap d.1 + k * Delta < T then rayC f d k else 0)
      = ∑ k ∈ (Finset.range (Nat.ceil (T / Delta))).filter
          (fun k : ℕ => rap d.1 + k * Delta < T), rayC f d k := by
    rw [Finset.sum_filter]
  rw [hsum, hF]
  rfl

/-- The staircase for `PhiClassPlus`, with the `k`-sum written against `Kc`. -/
theorem PhiClassPlus_eq_staircase_Kc (f : G2 → ℝ) (T : ℝ) (hT : 0 < T) :
    PhiClassPlus f T = ∑' d : D, wt d.1 * ∑ k ∈ Finset.range (Kc T d), rayC f d k := by
  rw [PhiClassPlus_eq_staircase f T hT]
  refine tsum_congr (fun d => ?_)
  rw [sum_filtered_eq_Kc]

/-- Asymptotic bound for the class-twist staircase. -/
theorem PhiClassPlus_asymptotic (f : G2 → ℝ) (T : ℝ) (hT : Delta ≤ T) :
    |PhiClassPlus f T - (zeta6 * rhoC f) * (T / Delta) * W|
      ≤ 5 * zeta6 * (∑ h : G2, |f h|) * W := by
  have hD : 0 < Delta := Delta_pos
  have hTpos : 0 < T := lt_of_lt_of_le hD hT
  rw [PhiClassPlus_eq_staircase_Kc f T hTpos]
  set C := ∑ h : G2, |f h| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
  set A := zeta6 * rhoC f with hA
  have hAb : |A| ≤ zeta6 * C := by
    rw [hA, abs_mul, abs_of_nonneg (le_of_lt zeta6_pos)]
    exact mul_le_mul_of_nonneg_left (abs_rhoC_le f) (le_of_lt zeta6_pos)
  have hKc_le : ∀ d : D, (Kc T d : ℝ) ≤ (Nat.ceil (T / Delta) : ℝ) := by
    intro d
    have h1 : Kc T d ≤ Nat.ceil (T / Delta) := by
      rw [Kc]
      calc ((Finset.range (Nat.ceil (T / Delta))).filter _).card
          ≤ (Finset.range (Nat.ceil (T / Delta))).card := Finset.card_filter_le _ _
        _ = Nat.ceil (T / Delta) := Finset.card_range _
    exact_mod_cast h1
  have hsum1 : Summable (fun d : D => wt d.1 * ∑ k ∈ Finset.range (Kc T d), rayC f d k) := by
    have hbound : ∀ d : D, |∑ k ∈ Finset.range (Kc T d), rayC f d k|
        ≤ (Nat.ceil (T / Delta) : ℝ) * (zeta6 * C) := by
      intro d
      calc |∑ k ∈ Finset.range (Kc T d), rayC f d k|
          ≤ ∑ k ∈ Finset.range (Kc T d), |rayC f d k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (Kc T d), zeta6 * C := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            rw [hC]; exact abs_rayC_le f d k
        _ = (Kc T d : ℝ) * (zeta6 * C) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (Nat.ceil (T / Delta) : ℝ) * (zeta6 * C) := by
            exact mul_le_mul_of_nonneg_right (hKc_le d) (mul_nonneg (le_of_lt zeta6_pos) hC0)
    refine Summable.of_norm_bounded
      (W_summable.mul_left ((Nat.ceil (T / Delta) : ℝ) * (zeta6 * C))) (fun d => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wtD_nonneg d)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left (hbound d) (wtD_nonneg d)
  have hdiff : (∑' d : D, wt d.1 * ∑ k ∈ Finset.range (Kc T d), rayC f d k)
        - A * (T / Delta) * W
      = ∑' d : D, wt d.1 * ((∑ k ∈ Finset.range (Kc T d), rayC f d k) - A * (T / Delta)) := by
    have hW : W = ∑' d : D, wt d.1 := rfl
    have hS2 : Summable (fun d : D => (A * (T / Delta)) * wt d.1) :=
      W_summable.mul_left (A * (T / Delta))
    rw [hW, ← tsum_mul_left (a := A * (T / Delta)) (f := fun d : D => wt d.1)]
    rw [← hsum1.tsum_sub hS2]
    refine tsum_congr (fun d => ?_)
    ring
  rw [hdiff]
  have hbd : ∀ d : D, ‖wt d.1 * ((∑ k ∈ Finset.range (Kc T d), rayC f d k)
        - A * (T / Delta))‖ ≤ (5 * zeta6 * C) * wt d.1 := by
    intro d
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wtD_nonneg d)]
    have h1 : |(∑ k ∈ Finset.range (Kc T d), rayC f d k) - A * (T / Delta)|
        ≤ 5 * zeta6 * C := by
      have hk := rayC_sum_error f d (Kc T d)
      have hk' : |(∑ k ∈ Finset.range (Kc T d), rayC f d k) - (Kc T d : ℝ) * A|
          ≤ 4 * zeta6 * C := by
        rw [hA, hC]; exact rayC_sum_error f d (Kc T d)
      have hKc := Kc_bounds T hT d
      have hAstep : |(Kc T d : ℝ) * A - A * (T / Delta)|
          = |A| * |(Kc T d : ℝ) - T / Delta| := by
        rw [show (Kc T d : ℝ) * A - A * (T / Delta) = A * ((Kc T d : ℝ) - T / Delta) by ring,
          abs_mul]
      have h2 : |(Kc T d : ℝ) * A - A * (T / Delta)| ≤ zeta6 * C := by
        rw [hAstep]
        calc |A| * |(Kc T d : ℝ) - T / Delta|
            ≤ |A| * 1 := mul_le_mul_of_nonneg_left (by simpa using hKc) (abs_nonneg A)
          _ = |A| := mul_one _
          _ ≤ zeta6 * C := hAb
      calc |(∑ k ∈ Finset.range (Kc T d), rayC f d k) - A * (T / Delta)|
          = |((∑ k ∈ Finset.range (Kc T d), rayC f d k) - (Kc T d : ℝ) * A)
              + ((Kc T d : ℝ) * A - A * (T / Delta))| := by ring_nf
        _ ≤ |(∑ k ∈ Finset.range (Kc T d), rayC f d k) - (Kc T d : ℝ) * A|
              + |(Kc T d : ℝ) * A - A * (T / Delta)| := abs_add_le _ _
        _ ≤ 4 * zeta6 * C + zeta6 * C := add_le_add hk' h2
        _ = 5 * zeta6 * C := by ring
    simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left h1 (wtD_nonneg d)
  have hfsum : Summable (fun d : D => wt d.1 * ((∑ k ∈ Finset.range (Kc T d), rayC f d k)
        - A * (T / Delta))) :=
    Summable.of_norm_bounded (W_summable.mul_left (5 * zeta6 * C)) hbd
  have hle : |∑' d : D, wt d.1 * ((∑ k ∈ Finset.range (Kc T d), rayC f d k)
        - A * (T / Delta))| ≤ (5 * zeta6 * C) * W := by
    have h1 : ‖∑' d : D, wt d.1 * ((∑ k ∈ Finset.range (Kc T d), rayC f d k)
        - A * (T / Delta))‖
        ≤ ∑' d : D, ‖wt d.1 * ((∑ k ∈ Finset.range (Kc T d), rayC f d k)
        - A * (T / Delta))‖ := norm_tsum_le_tsum_norm hfsum.norm
    rw [Real.norm_eq_abs] at h1
    refine le_trans h1 ?_
    calc ∑' d : D, ‖wt d.1 * ((∑ k ∈ Finset.range (Kc T d), rayC f d k)
          - A * (T / Delta))‖
        ≤ ∑' d : D, (5 * zeta6 * C) * wt d.1 :=
          Summable.tsum_le_tsum hbd hfsum.norm (W_summable.mul_left (5 * zeta6 * C))
      _ = (5 * zeta6 * C) * W := by rw [tsum_mul_left]; rfl
  exact hle

/-- **The amplitude of any class-mod-2 twist at φ.**  For every `f : (ℤ/2)² → ℝ`,
`Φ_φ(T; f∘classOf)/T → 2 ζ(6) ρ(f) W / Δ_φ`. -/
theorem PhiClass_tendsto (f : G2 → ℝ) :
    Tendsto (fun T : ℝ => PhiClass f T / T) atTop
      (𝓝 (2 * zeta6 * rhoC f * W / Delta)) := by
  have hD : 0 < Delta := Delta_pos
  set C := ∑ h : G2, |f h| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
  have hbound : ∀ T : ℝ, Delta ≤ T →
      |PhiClass f T / T - 2 * zeta6 * rhoC f * W / Delta| ≤ 10 * zeta6 * C * W / T := by
    intro T hT
    have hTpos : 0 < T := lt_of_lt_of_le hD hT
    have hplus := PhiClassPlus_asymptotic f T hT
    have h2 : PhiClass f T = 2 * PhiClassPlus f T := PhiClass_eq_two_plus f T
    have hdiff : PhiClass f T - 2 * zeta6 * rhoC f * W * (T / Delta)
        = 2 * (PhiClassPlus f T - (zeta6 * rhoC f) * (T / Delta) * W) := by
      rw [h2]; ring
    have habs : |PhiClass f T - 2 * zeta6 * rhoC f * W * (T / Delta)|
        ≤ 10 * zeta6 * C * W := by
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      calc 2 * |PhiClassPlus f T - (zeta6 * rhoC f) * (T / Delta) * W|
          ≤ 2 * (5 * zeta6 * C * W) := mul_le_mul_of_nonneg_left hplus (by norm_num)
        _ = 10 * zeta6 * C * W := by ring
    have hdiv : PhiClass f T / T - 2 * zeta6 * rhoC f * W / Delta
        = (PhiClass f T - 2 * zeta6 * rhoC f * W * (T / Delta)) / T := by
      field_simp
    rw [hdiv, abs_div, abs_of_pos hTpos]
    exact div_le_div_of_nonneg_right habs (le_of_lt hTpos)
  have hlim : Tendsto (fun T : ℝ => 10 * zeta6 * C * W / T) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 10 * zeta6 * C * W)).mul tendsto_inv_atTop_zero
    rw [mul_zero] at h
    refine h.congr (fun T => ?_)
    rw [div_eq_mul_inv]
  set L := 2 * zeta6 * rhoC f * W / Delta
  have hup : Tendsto (fun T : ℝ => L + 10 * zeta6 * C * W / T) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.add hlim
  have hlo : Tendsto (fun T : ℝ => L - 10 * zeta6 * C * W / T) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.sub hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_ge_atTop Delta] with T hT
    have := (abs_le.mp (hbound T hT)).1
    linarith
  · filter_upwards [eventually_ge_atTop Delta] with T hT
    have := (abs_le.mp (hbound T hT)).2
    linarith


/-! ## 5. Arbitrary bounded scalar twists at φ -/

/-- The half-chamber sum `∑_{v ∈ C⁺, ϑ(v)<T} ε(v) N_R(v)^{-3}`. -/
noncomputable def PhiScalar (ε : V → ℝ) (T : ℝ) : ℝ :=
  ∑' v : V, if Cplus v ∧ rap v < T then ε v * wt v else 0

/-- The chamber sum `∑_{0<N_R, 0<ϑ<T} ε(v) N_R(v)^{-3}`. -/
noncomputable def PhiScalarFull (ε : V → ℝ) (T : ℝ) : ℝ :=
  ∑' v : V, if 0 < Nf v ∧ 0 < rap v ∧ rap v < T then ε v * wt v else 0

theorem summable_half_scalar (ε : V → ℝ) {C : ℝ} (hε : ∀ v : V, |ε v| ≤ C) (T : ℝ) (hT : 0 < T) :
    Summable (fun v : V => if Cplus v ∧ rap v < T then ε v * wt v else 0) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg (ε (0, 1))) (hε (0, 1))
  refine Summable.of_norm_bounded ((summable_half T hT).mul_left C) (fun v => ?_)
  by_cases h : Cplus v ∧ rap v < T
  · rw [if_pos h, if_pos h, Real.norm_eq_abs, abs_mul]
    have hwt : 0 ≤ wt v := le_of_lt (wt_pos h.1.2.2)
    rw [abs_of_nonneg hwt]
    exact mul_le_mul_of_nonneg_right (hε v) hwt
  · rw [if_neg h, if_neg h, norm_zero]
    simp [h]

theorem PhiScalarFull_eq_two (ε : V → ℝ) {C : ℝ} (hε : ∀ v : V, |ε v| ≤ C)
    (heven : ∀ v : V, ε (-v.1, -v.2) = ε v) (T : ℝ) :
    PhiScalarFull ε T = 2 * PhiScalar ε T := by
  have hpt : ∀ v : V, (if 0 < Nf v ∧ 0 < rap v ∧ rap v < T then ε v * wt v else 0)
      = (if Cplus v ∧ rap v < T then ε v * wt v else 0)
        + (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
            ε (-v.1, -v.2) * wt (-v.1, -v.2) else 0) := by
    intro v
    by_cases hC : Cplus v
    · have hrp : 0 < rap v := rap_pos_of_Cplus hC
      have hnot : ¬ Cplus (-v.1, -v.2) := by
        intro h; have h1 := h.2.1; have h2 := hC.2.1; simp at h1 h2; linarith
      by_cases hT' : rap v < T
      · rw [if_pos ⟨hC.2.2, hrp, hT'⟩, if_pos ⟨hC, hT'⟩, if_neg (by simp [hnot])]; ring
      · rw [if_neg (by simp [hT']), if_neg (by simp [hT']), if_neg (by simp [hnot])]; ring
    · by_cases hC' : Cplus (-v.1, -v.2)
      · have hN : 0 < Nf v := by rw [← Nf_neg]; exact hC'.2.2
        have hrp : 0 < rap v := by rw [← rap_neg]; exact rap_pos_of_Cplus hC'
        have hrap' : rap (-v.1, -v.2) = rap v := rap_neg v
        have hev : ε (-v.1, -v.2) = ε v := heven v
        have hwt : wt (-v.1, -v.2) = wt v := wt_neg v
        by_cases hT' : rap v < T
        · rw [if_pos ⟨hN, hrp, hT'⟩, if_neg (by simp [hC]), if_pos ⟨hC', by linarith⟩,
            hev, hwt]
          ring
        · rw [if_neg (by simp [hT']), if_neg (by simp [hC]), if_neg (by simp [hrap', hT'])]
          ring
      · have hnot : ¬ (0 < Nf v ∧ 0 < rap v ∧ rap v < T) := by
          intro h
          rcases (chamber_iff v).1 ⟨h.1, h.2.1⟩ with hc | hc
          · exact hC hc
          · exact hC' hc
        rw [if_neg hnot, if_neg (by simp [hC]), if_neg (by simp [hC'])]; ring
  have hf : Summable (fun v : V => if Cplus v ∧ rap v < T then ε v * wt v else 0) := by
    by_cases hT : 0 < T
    · exact summable_half_scalar ε hε T hT
    · refine Summable.of_norm_bounded (g := fun _ : V => (0:ℝ)) summable_zero (fun v => ?_)
      by_cases h : Cplus v ∧ rap v < T
      · have hrp : 0 < rap v := rap_pos_of_Cplus h.1
        linarith
      · rw [if_neg h, norm_zero]
  have hgneg : Summable (fun v : V =>
      (fun v : V => if Cplus v ∧ rap v < T then ε v * wt v else 0) (-v.1, -v.2)) := by
    apply hf.comp_injective
    intro a b h
    have h1 : -a.1 = -b.1 := congrArg Prod.fst h
    have h2 : -a.2 = -b.2 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  have hneg : ∑' v : V, (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
        ε (-v.1, -v.2) * wt (-v.1, -v.2) else 0)
      = ∑' v : V, (if Cplus v ∧ rap v < T then ε v * wt v else 0) := by
    let e : V ≃ V :=
      { toFun := fun v => (-v.1, -v.2)
        invFun := fun v => (-v.1, -v.2)
        left_inv := fun v => by ext <;> simp
        right_inv := fun v => by ext <;> simp }
    have h := Equiv.tsum_eq e
      (fun v : V => if Cplus v ∧ rap v < T then ε v * wt v else 0)
    rw [← h]
    refine tsum_congr (fun v => ?_)
    simp only [e, Equiv.coe_fn_mk, heven v, wt_neg]
  calc PhiScalarFull ε T
      = ∑' v : V, ((if Cplus v ∧ rap v < T then ε v * wt v else 0)
          + (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
              ε (-v.1, -v.2) * wt (-v.1, -v.2) else 0)) := tsum_congr hpt
    _ = ∑' v : V, (if Cplus v ∧ rap v < T then ε v * wt v else 0)
          + ∑' v : V, (if Cplus (-v.1, -v.2) ∧ rap (-v.1, -v.2) < T then
              ε (-v.1, -v.2) * wt (-v.1, -v.2) else 0) := hf.tsum_add hgneg
    _ = 2 * ∑' v : V, (if Cplus v ∧ rap v < T then ε v * wt v else 0) := by
        rw [hneg]; ring

/-- The summand of the scalar staircase on the coordinates `(m,k,d)`. -/
noncomputable def HfunS (ε : V → ℝ) (T : ℝ) (p : ℕ × (ℕ × D)) : ℝ :=
  if rap p.2.2.1 + p.2.1 * Delta < T then
    (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      (ε (smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[p.2.1] p.2.2.1)) * wt p.2.2.1)
  else 0

theorem PhiScalar_decomp (ε : V → ℝ) (T : ℝ) (hT : 0 < T) :
    PhiScalar ε T = ∑' p : ℕ × (ℕ × D), HfunS ε T p := by
  have hp : ∀ v : V, (if Cplus v ∧ rap v < T then ε v * wt v else 0)
      = {v : V | Cplus v}.indicator
          (fun v => if rap v < T then ε v * wt v else 0) v := by
    intro v
    by_cases hC : Cplus v
    · have hv : v ∈ {v : V | Cplus v} := hC
      rw [Set.indicator_of_mem hv]; simp [hC]
    · have hv : v ∉ {v : V | Cplus v} := hC
      rw [Set.indicator_of_notMem hv]; simp [hC]
  have h1 : PhiScalar ε T = ∑' n : {n : V // Cplus n},
      (if rap n.1 < T then ε n.1 * wt n.1 else 0) := by
    unfold PhiScalar
    rw [tsum_congr hp, ← tsum_subtype]
    rfl
  have h2 : (∑' n : {n : V // Cplus n}, (if rap n.1 < T then ε n.1 * wt n.1 else 0))
      = ∑' p : ℕ × (ℕ × D),
          (if rap (decompEquiv p).1 < T then ε (decompEquiv p).1 * wt (decompEquiv p).1 else 0) :=
    (Equiv.tsum_eq decompEquiv
      (fun n : {n : V // Cplus n} => if rap n.1 < T then ε n.1 * wt n.1 else 0)).symm
  rw [h1, h2]
  refine tsum_congr (fun p => ?_)
  unfold HfunS
  have hval : (decompEquiv p).1 = smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[p.2.1] p.2.2.1) := rfl
  rw [hval]
  have hNv : 0 < Nf (Mact^[p.2.1] p.2.2.1) := by
    rw [Nf_Mact_iter]; exact (Cplus_of_reduced p.2.2.2.1).2.2
  have hc : (0 : ℤ) < ((p.1 + 1 : ℕ) : ℤ) := by positivity
  rw [rap_smulZ hc hNv, wt_smulZ,
    rap_Mact_iter p.2.2.1 (Cplus_of_reduced p.2.2.2.1).2.2 p.2.1, wt_Mact_iter]
  have hcast : ((((p.1 + 1 : ℕ) : ℤ) : ℝ)) = ((p.1 + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  split_ifs <;> ring

theorem summable_HfunS (ε : V → ℝ) {C : ℝ} (hε : ∀ v : V, |ε v| ≤ C) (T : ℝ) (hT : 0 < T) :
    Summable (HfunS ε T) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg (ε (0, 1))) (hε (0, 1))
  have hmaj := (summable_triple T hT).mul_left C
  refine Summable.of_norm_bounded hmaj (fun p => ?_)
  unfold HfunS
  by_cases hcond : rap p.2.2.1 + p.2.1 * Delta < T
  · rw [if_pos hcond, if_pos hcond, Real.norm_eq_abs]
    have hm : 0 ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by positivity
    have hwt : 0 ≤ wt p.2.2.1 := wtD_nonneg p.2.2
    rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hwt]
    calc (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (|ε (smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[p.2.1] p.2.2.1))| * wt p.2.2.1)
        ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (C * wt p.2.2.1) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hε _) hwt) hm
      _ = C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.2.1) := by ring
  · rw [if_neg hcond, if_neg hcond, norm_zero]
    simp

/-- The scalar staircase in `Kc` form. -/
theorem PhiScalar_eq_staircase_Kc (ε : V → ℝ) {C : ℝ} (hε : ∀ v : V, |ε v| ≤ C)
    (T : ℝ) (hT : 0 < T) :
    PhiScalar ε T = ∑' d : D, wt d.1 *
      ∑ k ∈ Finset.range (Nat.ceil (T / Delta)),
        if rap d.1 + k * Delta < T then
          (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
            ε (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))) else 0 := by
  rw [PhiScalar_decomp ε T hT]
  set K := Nat.ceil (T / Delta) with hK
  have hsumm := summable_HfunS ε hε T hT
  rw [hsumm.tsum_prod]
  have hC : 0 ≤ C := le_trans (abs_nonneg (ε (0, 1))) (hε (0, 1))
  have hzero_k : ∀ (m : ℕ) (k : ℕ) (d : D), K ≤ k → HfunS ε T (m, (k, d)) = 0 := by
    intro m k d hk
    unfold HfunS
    rw [if_neg]
    have h1 : T ≤ (K : ℝ) * Delta := ceil_mul_Delta hT
    have h2 : (K : ℝ) * Delta ≤ (k : ℝ) * Delta :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (le_of_lt Delta_pos)
    have hrp : 0 < rap d.1 := rap_pos_of_Cplus (Cplus_of_reduced d.2.1)
    nlinarith
  have hqsum : ∀ m : ℕ, Summable (fun q : ℕ × D => HfunS ε T (m, q)) := by
    intro m
    set M0 := (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))
    have hM0 : 0 ≤ M0 := by positivity
    refine Summable.of_norm_bounded ((summable_B T hT).mul_left (C * M0)) (fun q => ?_)
    show ‖HfunS ε T (m, q)‖ ≤ C * M0 * (if rap q.2.1 + q.1 * Delta < T then wt q.2.1 else 0)
    unfold HfunS
    by_cases hcond : rap q.2.1 + q.1 * Delta < T
    · rw [if_pos hcond, if_pos hcond, Real.norm_eq_abs]
      have hwt : 0 ≤ wt q.2.1 := wtD_nonneg q.2
      rw [abs_mul, abs_mul, abs_of_nonneg hM0, abs_of_nonneg hwt]
      calc M0 * (|ε (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[q.1] q.2.1))| * wt q.2.1)
          ≤ M0 * (C * wt q.2.1) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hε _) hwt) hM0
        _ = C * M0 * wt q.2.1 := by ring
    · rw [if_neg hcond, if_neg hcond, norm_zero]
      simp
  have hinner_m : ∀ m : ℕ,
      (∑' q : ℕ × D, HfunS ε T (m, q))
        = ∑' d : D, ∑ k ∈ Finset.range K, HfunS ε T (m, (k, d)) := by
    intro m
    have hqs := hqsum m
    rw [hqs.tsum_prod]
    have hsupp : ∀ k ∉ Finset.range K, (∑' d : D, HfunS ε T (m, (k, d))) = 0 := by
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [tsum_congr (fun d => hzero_k m k d hk), tsum_zero]
    have hrow : ∀ k ∈ Finset.range K, Summable (fun d : D => HfunS ε T (m, (k, d))) := by
      intro k hk
      set M0 := (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))
      have hM0 : 0 ≤ M0 := by positivity
      refine Summable.of_norm_bounded (W_summable.mul_left (C * M0)) (fun d => ?_)
      show ‖HfunS ε T (m, (k, d))‖ ≤ C * M0 * wt d.1
      unfold HfunS
      by_cases hcond : rap d.1 + k * Delta < T
      · rw [if_pos hcond, Real.norm_eq_abs]
        have hwt : 0 ≤ wt d.1 := wtD_nonneg d
        rw [abs_mul, abs_mul, abs_of_nonneg hM0, abs_of_nonneg hwt]
        calc M0 * (|ε (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1))| * wt d.1)
            ≤ M0 * (C * wt d.1) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hε _) hwt) hM0
          _ = C * M0 * wt d.1 := by ring
      · rw [if_neg hcond, norm_zero]
        exact mul_nonneg (mul_nonneg hC hM0) (wtD_nonneg d)
    rw [tsum_eq_sum hsupp]
    exact (Summable.tsum_finsetSum (s := Finset.range K)
      (f := fun k d => HfunS ε T (m, (k, d))) (fun k hk => hrow k hk)).symm
  have hinner_eq : (∑' m : ℕ, ∑' q : ℕ × D, HfunS ε T (m, q))
      = ∑' m : ℕ, ∑' d : D, ∑ k ∈ Finset.range K, HfunS ε T (m, (k, d)) :=
    tsum_congr hinner_m
  rw [hinner_eq]
  set S : ℕ → D → ℝ := fun m d => ∑ k ∈ Finset.range K, HfunS ε T (m, (k, d)) with hSdef
  have hSsum : Summable (Function.uncurry S) := by
    have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
      have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hprod : Summable (fun p : ℕ × D => (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) :=
      hA.mul_of_nonneg W_summable (fun m => by positivity) (fun d => wtD_nonneg d)
    refine Summable.of_norm_bounded (hprod.mul_left ((K : ℝ) * C)) (fun p => ?_)
    show ‖S p.1 p.2‖ ≤ (K : ℝ) * C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1)
    rw [hSdef]
    have hC0' : 0 ≤ C := hC
    have hterm : ∀ k ∈ Finset.range K, ‖HfunS ε T (p.1, (k, p.2))‖
        ≤ C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) := by
      intro k hk
      unfold HfunS
      by_cases hcond : rap p.2.1 + k * Delta < T
      · rw [if_pos hcond, Real.norm_eq_abs]
        have hm : 0 ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by positivity
        have hwt : 0 ≤ wt p.2.1 := wtD_nonneg p.2
        rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hwt]
        calc (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (|ε (smulZ ((p.1 + 1 : ℕ) : ℤ) (Mact^[k] p.2.1))| * wt p.2.1)
            ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (C * wt p.2.1) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hε _) hwt) hm
          _ = C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) := by ring
      · rw [if_neg hcond, norm_zero]
        exact mul_nonneg hC0' (mul_nonneg (pow_neg6_nonneg (p.1 + 1)) (wtD_nonneg p.2))
    calc ‖∑ k ∈ Finset.range K, HfunS ε T (p.1, (k, p.2))‖
        ≤ ∑ k ∈ Finset.range K, ‖HfunS ε T (p.1, (k, p.2))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range K, C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) :=
          Finset.sum_le_sum hterm
      _ = (K : ℝ) * (C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (K : ℝ) * C * ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1) := by ring
  rw [← hSsum.tsum_comm]
  have hmrow : ∀ (k : ℕ) (d : D), Summable (fun m : ℕ => HfunS ε T (m, (k, d))) := by
    intro k d
    refine Summable.of_norm_bounded (by
      have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
        have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
        simpa [Nat.cast_add, Nat.cast_one] using h
      exact hA.mul_left (C * wt d.1)) (fun m => ?_)
    show ‖HfunS ε T (m, (k, d))‖ ≤ C * wt d.1 * (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))
    unfold HfunS
    by_cases hcond : rap d.1 + k * Delta < T
    · rw [if_pos hcond, Real.norm_eq_abs]
      have hm : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by positivity
      have hwt : 0 ≤ wt d.1 := wtD_nonneg d
      rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hwt]
      calc (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (|ε (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1))| * wt d.1)
          ≤ (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * (C * wt d.1) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hε _) hwt) hm
        _ = C * wt d.1 * (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by ring
    · rw [if_neg hcond, norm_zero]
      exact mul_nonneg (mul_nonneg hC (wtD_nonneg d)) (pow_neg6_nonneg (m + 1))
  have hrow_eval : ∀ (d : D) (k : ℕ),
      (∑' m : ℕ, HfunS ε T (m, (k, d)))
        = if rap d.1 + k * Delta < T then
            wt d.1 * (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
              ε (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))) else 0 := by
    intro d k
    by_cases hcond : rap d.1 + k * Delta < T
    · rw [if_pos hcond]
      have hpt : ∀ m : ℕ, HfunS ε T (m, (k, d)) =
          ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
            ε (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1))) * wt d.1 := by
        intro m; unfold HfunS; rw [if_pos hcond]; ring
      rw [tsum_congr hpt]
      rw [tsum_mul_right, mul_comm]
    · rw [if_neg hcond]
      have hpt : ∀ m : ℕ, HfunS ε T (m, (k, d)) = 0 := by
        intro m; unfold HfunS; rw [if_neg hcond]
      rw [tsum_congr hpt, tsum_zero]
  have hswap2 : ∀ d : D,
      (∑' m : ℕ, S m d) = ∑ k ∈ Finset.range K, (∑' m : ℕ, HfunS ε T (m, (k, d))) := by
    intro d
    rw [hSdef]
    exact (Summable.tsum_finsetSum (s := Finset.range K)
      (f := fun k m => HfunS ε T (m, (k, d))) (fun k hk => hmrow k d))
  refine tsum_congr (fun d => ?_)
  rw [hswap2 d]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [hrow_eval d k]
  by_cases hcond : rap d.1 + k * Delta < T <;> simp [hcond]


/-! ## 6. Twists `ψ ∘ N_R` for a Dirichlet character `ψ` -/

/-- A real-valued Dirichlet character (multiplicative, periodic, bounded by `1`). -/
structure DirichletChar where
  toFun : ℕ → ℝ
  map_mul : ∀ m n : ℕ, toFun (m * n) = toFun m * toFun n
  map_one : toFun 1 = 1
  map_zero : toFun 0 = 0
  abs_le_one : ∀ n : ℕ, |toFun n| ≤ 1
  periodic : ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, toFun (n + q) = toFun n

/-- The twist `ε(v) = ψ(N_R(v))` (extended by `|N_R|` off the positive cone). -/
noncomputable def epsDir (ψ : DirichletChar) : V → ℝ :=
  fun v => ψ.toFun (Nf v).natAbs

theorem epsDir_abs_le (ψ : DirichletChar) (v : V) : |epsDir ψ v| ≤ 1 := ψ.abs_le_one _

theorem epsDir_neg (ψ : DirichletChar) (v : V) : epsDir ψ (-v.1, -v.2) = epsDir ψ v := by
  unfold epsDir; rw [Nf_neg]

/-- The chamber sum at `φ` twisted by `ψ ∘ N_R`. -/
noncomputable def PhiDir (ψ : DirichletChar) (T : ℝ) : ℝ := PhiScalarFull (epsDir ψ) T

/-- The `m`-sum in the Euler factor at `3`. -/
noncomputable def heckeA (ψ : DirichletChar) : ℝ :=
  ∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * ψ.toFun ((m + 1) * (m + 1)))

/-- The primitive-direction sum at `3`. -/
noncomputable def heckeB (ψ : DirichletChar) : ℝ :=
  ∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1

/-- The value `L_{ℤ[φ]}(3; ψ∘N)` in its class-number-one (principal ideal) form. -/
noncomputable def heckeL (ψ : DirichletChar) : ℝ := heckeA ψ * heckeB ψ

/-- The order zeta value `ζ_{ℤ[φ]}(3) = ζ(6) W`. -/
noncomputable def zetaOrder3 : ℝ := zeta6 * W

theorem sum_filtered_const_Kc (T : ℝ) (d : D) (c : ℝ) :
    (∑ k ∈ Finset.range (Nat.ceil (T / Delta)),
        if rap d.1 + k * Delta < T then c else 0) = c * (Kc T d : ℝ) := by
  have hmono : ∀ j k : ℕ, j ≤ k → k < Nat.ceil (T / Delta) →
      rap d.1 + k * Delta < T → rap d.1 + j * Delta < T := by
    intro j k hjk hk hcond
    have hΔ : 0 < Delta := Delta_pos
    have hcast : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    nlinarith
  have hF := filter_range_eq_range_card (K := Nat.ceil (T / Delta))
    (p := fun k => rap d.1 + k * Delta < T) hmono
  have hsum : (∑ k ∈ Finset.range (Nat.ceil (T / Delta)),
        if rap d.1 + k * Delta < T then c else 0)
      = ∑ k ∈ (Finset.range (Nat.ceil (T / Delta))).filter
          (fun k : ℕ => rap d.1 + k * Delta < T), c := by
    rw [Finset.sum_filter]
  rw [hsum, hF, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  rfl

theorem epsDir_smulZ_Mact (ψ : DirichletChar) (m : ℕ) {d : D} (k : ℕ) :
    epsDir ψ (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1))
      = ψ.toFun ((m + 1) * (m + 1)) * ψ.toFun (Nf d.1).natAbs := by
  unfold epsDir
  rw [Nf_smulZ, Nf_Mact_iter]
  have hpos : 0 < Nf d.1 := (Cplus_of_reduced d.2.1).2.2
  have hnat : ((((m + 1 : ℕ) : ℤ) ^ 2) * Nf d.1).natAbs
      = (m + 1) * (m + 1) * (Nf d.1).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    ring
  rw [hnat, ψ.map_mul]

/-- **Exact staircase for `ψ ∘ N_R` at `φ`.** -/
theorem PhiDir_eq_staircase (ψ : DirichletChar) (T : ℝ) (hT : 0 < T) :
    PhiDir ψ T = 2 * heckeA ψ *
      (∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1 * (Kc T d : ℝ)) := by
  have hfull : PhiDir ψ T = 2 * PhiScalar (epsDir ψ) T :=
    PhiScalarFull_eq_two (epsDir ψ) (epsDir_abs_le ψ) (epsDir_neg ψ) T
  rw [hfull, PhiScalar_eq_staircase_Kc (epsDir ψ) (epsDir_abs_le ψ) T hT]
  -- evaluate the inner `m`-sum
  have hinner : ∀ (d : D) (k : ℕ),
      (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
          epsDir ψ (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1))))
        = heckeA ψ * ψ.toFun (Nf d.1).natAbs := by
    intro d k
    have hpt : ∀ m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
          epsDir ψ (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))
        = ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * ψ.toFun ((m + 1) * (m + 1))) *
            ψ.toFun (Nf d.1).natAbs := by
      intro m
      rw [epsDir_smulZ_Mact ψ m k]
      ring
    rw [tsum_congr hpt, tsum_mul_right]
    rfl
  -- replace the filtered sum by `Kc`
  have hstep : (∑' d : D, wt d.1 *
      ∑ k ∈ Finset.range (Nat.ceil (T / Delta)),
        if rap d.1 + k * Delta < T then
          (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
            epsDir ψ (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))) else 0)
      = ∑' d : D, wt d.1 * (heckeA ψ * ψ.toFun (Nf d.1).natAbs) * (Kc T d : ℝ) := by
    refine tsum_congr (fun d => ?_)
    -- pull out the `k`-independent `Aψ ψ(Nd)`
    have hconst : (∑ k ∈ Finset.range (Nat.ceil (T / Delta)),
        if rap d.1 + k * Delta < T then
          (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
            epsDir ψ (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))) else 0)
        = (heckeA ψ * ψ.toFun (Nf d.1).natAbs) * (Kc T d : ℝ) := by
      have h' : ∀ k : ℕ, (if rap d.1 + k * Delta < T then
          (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
            epsDir ψ (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))) else 0)
          = if rap d.1 + k * Delta < T then
              (heckeA ψ * ψ.toFun (Nf d.1).natAbs) else 0 := by
        intro k; rw [hinner d k]
      rw [Finset.sum_congr rfl (fun k hk => h' k)]
      exact sum_filtered_const_Kc T d _
    rw [hconst]; ring
  rw [hstep]
  have hfac2 : (∑' d : D, wt d.1 * (heckeA ψ * ψ.toFun (Nf d.1).natAbs) * (Kc T d : ℝ))
      = heckeA ψ * ∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1 * (Kc T d : ℝ) := by
    rw [← tsum_mul_left (a := heckeA ψ)]
    refine tsum_congr (fun d => ?_)
    ring
  rw [hfac2]; ring

/-- The asymptotic of the twisted staircase at `φ`. -/
theorem PhiDir_asymptotic (ψ : DirichletChar) (T : ℝ) (hT : Delta ≤ T) :
    |PhiDir ψ T - 2 * heckeL ψ * (T / Delta)| ≤ 2 * |heckeA ψ| * W := by
  have hD : 0 < Delta := Delta_pos
  have hTpos : 0 < T := lt_of_lt_of_le hD hT
  set B := heckeB ψ with hB
  -- summability of the weighted `Kc` sum
  have hKc_le : ∀ d : D, (Kc T d : ℝ) ≤ (Nat.ceil (T / Delta) : ℝ) := by
    intro d
    have h1 : Kc T d ≤ Nat.ceil (T / Delta) := by
      rw [Kc]
      calc ((Finset.range (Nat.ceil (T / Delta))).filter _).card
          ≤ (Finset.range (Nat.ceil (T / Delta))).card := Finset.card_filter_le _ _
        _ = Nat.ceil (T / Delta) := Finset.card_range _
    exact_mod_cast h1
  have hsumB : Summable (fun d : D => ψ.toFun (Nf d.1).natAbs * wt d.1 * (Kc T d : ℝ)) := by
    refine Summable.of_norm_bounded
      (W_summable.mul_left ((Nat.ceil (T / Delta) : ℝ))) (fun d => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (wtD_nonneg d),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (Kc T d : ℝ))]
    have hψ := ψ.abs_le_one (Nf d.1).natAbs
    have hwt := wtD_nonneg d
    have hK := hKc_le d
    have hKc0 : (0 : ℝ) ≤ (Kc T d : ℝ) := by positivity
    have hstep1 : |ψ.toFun (Nf d.1).natAbs| * wt d.1 ≤ 1 * wt d.1 :=
      mul_le_mul_of_nonneg_right hψ hwt
    have hstep2 : |ψ.toFun (Nf d.1).natAbs| * wt d.1 * (Kc T d : ℝ)
        ≤ 1 * wt d.1 * (Nat.ceil (T / Delta) : ℝ) := by
      refine mul_le_mul hstep1 hK hKc0 ?_
      positivity
    calc |ψ.toFun (Nf d.1).natAbs| * wt d.1 * (Kc T d : ℝ)
        ≤ 1 * wt d.1 * (Nat.ceil (T / Delta) : ℝ) := hstep2
      _ = (Nat.ceil (T / Delta) : ℝ) * wt d.1 := by ring
  have hBsum : Summable (fun d : D => ψ.toFun (Nf d.1).natAbs * wt d.1) := by
    refine Summable.of_norm_bounded W_summable (fun d => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wtD_nonneg d)]
    exact mul_le_of_le_one_left (wtD_nonneg d) (ψ.abs_le_one _)
  -- factor out `2 A`
  have hfac : PhiDir ψ T
      = 2 * heckeA ψ * (∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1 * (Kc T d : ℝ)) :=
    PhiDir_eq_staircase ψ T hTpos
  have hdiff : (∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1 * (Kc T d : ℝ))
        - (T / Delta) * B
      = ∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1 * ((Kc T d : ℝ) - T / Delta) := by
    have hW : B = ∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1 := rfl
    have h2 : Summable (fun d : D => (T / Delta) * (ψ.toFun (Nf d.1).natAbs * wt d.1)) :=
      hBsum.mul_left (T / Delta)
    rw [hW, ← tsum_mul_left (a := T / Delta)]
    rw [← hsumB.tsum_sub h2]
    refine tsum_congr (fun d => ?_); ring
  have hbd : ∀ d : D, ‖ψ.toFun (Nf d.1).natAbs * wt d.1 * ((Kc T d : ℝ) - T / Delta)‖
      ≤ wt d.1 := by
    intro d
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (wtD_nonneg d)]
    have hψ := ψ.abs_le_one (Nf d.1).natAbs
    have hKc := Kc_bounds T hT d
    have hwt := wtD_nonneg d
    have hstep : |ψ.toFun (Nf d.1).natAbs| * wt d.1 ≤ 1 * wt d.1 :=
      mul_le_mul_of_nonneg_right hψ hwt
    calc |ψ.toFun (Nf d.1).natAbs| * wt d.1 * |(Kc T d : ℝ) - T / Delta|
        ≤ 1 * wt d.1 * 1 := by
          refine mul_le_mul hstep hKc (abs_nonneg _) (by positivity)
      _ = wt d.1 := by ring
  have hfsum : Summable (fun d : D => ψ.toFun (Nf d.1).natAbs * wt d.1 * ((Kc T d : ℝ) - T / Delta)) :=
    Summable.of_norm_bounded W_summable hbd
  have hle : |(∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1 * (Kc T d : ℝ))
        - (T / Delta) * B| ≤ W := by
    rw [hdiff]
    have h1 : ‖∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1 * ((Kc T d : ℝ) - T / Delta)‖
        ≤ ∑' d : D, ‖ψ.toFun (Nf d.1).natAbs * wt d.1 * ((Kc T d : ℝ) - T / Delta)‖ :=
      norm_tsum_le_tsum_norm hfsum.norm
    rw [Real.norm_eq_abs] at h1
    refine le_trans h1 ?_
    calc ∑' d : D, ‖ψ.toFun (Nf d.1).natAbs * wt d.1 * ((Kc T d : ℝ) - T / Delta)‖
        ≤ ∑' d : D, wt d.1 := Summable.tsum_le_tsum hbd hfsum.norm W_summable
      _ = W := rfl
  -- multiply by `2 A`
  have hrewrite : PhiDir ψ T - 2 * heckeL ψ * (T / Delta)
      = 2 * heckeA ψ * ((∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1 * (Kc T d : ℝ))
          - (T / Delta) * B) := by
    rw [hfac, hB]; unfold heckeL; ring
  rw [hrewrite, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc 2 * |heckeA ψ| * |(∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1 * (Kc T d : ℝ))
          - (T / Delta) * B|
      ≤ 2 * |heckeA ψ| * W := by
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * |heckeA ψ| * W := rfl

/-- The amplitude `a_η(ψ ∘ N_R) = 2 L_{ℤ[φ]}(3; ψ∘N) / Δ_φ`. -/
theorem aEta_psi_tendsto (ψ : DirichletChar) :
    Tendsto (fun T : ℝ => PhiDir ψ T / T) atTop (𝓝 (2 * heckeL ψ / Delta)) := by
  have hD : 0 < Delta := Delta_pos
  have hbound : ∀ T : ℝ, Delta ≤ T →
      |PhiDir ψ T / T - 2 * heckeL ψ / Delta| ≤ 2 * |heckeA ψ| * W / T := by
    intro T hT
    have hTpos : 0 < T := lt_of_lt_of_le hD hT
    have has := PhiDir_asymptotic ψ T hT
    have hdiv : PhiDir ψ T / T - 2 * heckeL ψ / Delta
        = (PhiDir ψ T - 2 * heckeL ψ * (T / Delta)) / T := by
      field_simp
    rw [hdiv, abs_div, abs_of_pos hTpos]
    exact div_le_div_of_nonneg_right has (le_of_lt hTpos)
  have hlim : Tendsto (fun T : ℝ => 2 * |heckeA ψ| * W / T) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2 * |heckeA ψ| * W)).mul tendsto_inv_atTop_zero
    rw [mul_zero] at h
    refine h.congr (fun T => ?_)
    rw [div_eq_mul_inv]
  set L := 2 * heckeL ψ / Delta
  have hup : Tendsto (fun T : ℝ => L + 2 * |heckeA ψ| * W / T) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.add hlim
  have hlo : Tendsto (fun T : ℝ => L - 2 * |heckeA ψ| * W / T) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.sub hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_ge_atTop Delta] with T hT
    have := (abs_le.mp (hbound T hT)).1; linarith
  · filter_upwards [eventually_ge_atTop Delta] with T hT
    have := (abs_le.mp (hbound T hT)).2; linarith

end PhiAtPhi


/-! ====================================================================== -/


namespace PhiAtPhi
open Real Filter
open scoped Topology
open Classical

set_option maxHeartbeats 1000000

/-! ## The arithmetic bijection behind `ρ(χ_5 ∘ N_R) = 125/126` -/

theorem five_dvd_of_dvd_sq {x : ℤ} (h : (5:ℤ) ∣ x^2) : (5:ℤ) ∣ x := by
  have hz : ((x^2 : ℤ) : ZMod 5) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h
  have hx : (x : ZMod 5)^2 = 0 := by simpa using hz
  have hx0 : (x : ZMod 5) = 0 := (by decide : ∀ z : ZMod 5, z^2 = 0 → z = 0) _ hx
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hx0

theorem five_dvd_add_three_mul {v : V} (h5 : (5:ℤ) ∣ Nf v) :
    (5:ℤ) ∣ v.1 + 3 * v.2 := by
  have hsq : (5:ℤ) ∣ (v.1 + 3 * v.2)^2 := by
    have hid : (v.1 + 3 * v.2)^2 = Nf v + 5 * (v.1 * v.2 + 2 * v.2^2) := by
      unfold Nf; ring
    rw [hid]
    exact dvd_add h5 (dvd_mul_right 5 _)
  exact five_dvd_of_dvd_sq hsq

theorem chi5V_eq_zero_of_dvd {v : V} (hpos : 0 < Nf v) (h5 : (5:ℤ) ∣ Nf v) :
    chi5V v = 0 := by
  have hnat : (5:ℕ) ∣ (Nf v).natAbs := by
    have := (Int.natAbs_dvd_natAbs (a := (5:ℤ)) (b := Nf v)).mpr h5
    simpa using this
  unfold chi5V chi5
  rw [if_pos hnat]

theorem chi5V_eq_one_of_not_dvd {v : V} (hpos : 0 < Nf v) (h5 : ¬ (5:ℤ) ∣ Nf v) :
    chi5V v = 1 := by
  set N := Nf v with hN
  set y := v.1 + 3 * v.2 with hy
  have hid : y^2 = N + 5 * (v.1 * v.2 + 2 * v.2^2) := by rw [hN, hy]; unfold Nf; ring
  have hz : ((N : ℤ) : ZMod 5) = (y : ZMod 5)^2 := by
    have hcast : ((y^2 : ℤ) : ZMod 5) = (N : ZMod 5) := by
      rw [hid]; push_cast
      have h5z : (5 : ZMod 5) = 0 := by decide
      rw [h5z]; ring
    rw [← hcast]; push_cast; ring
  have hy0 : (y : ZMod 5) ≠ 0 := by
    intro h0
    apply h5
    have hy2 : (5:ℤ) ∣ y^2 := by
      have hzz : ((y^2 : ℤ) : ZMod 5) = 0 := by
        rw [show (y^2 : ℤ) = ((y : ℤ)^2) by ring]; push_cast; rw [h0]; ring
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y^2) 5).mp hzz
    rcases hy2 with ⟨k, hk⟩
    have hN : N = 5 * (k - (v.1 * v.2 + 2 * v.2^2)) := by
      have : N + 5 * (v.1 * v.2 + 2 * v.2^2) = 5 * k := by rw [← hid]; exact hk
      linarith
    exact ⟨_, hN⟩
  have h14 : (y : ZMod 5)^2 = 1 ∨ (y : ZMod 5)^2 = 4 :=
    (by decide : ∀ z : ZMod 5, z ≠ 0 → z^2 = 1 ∨ z^2 = 4) _ hy0
  have hn14 : (((N.natAbs : ℕ)) : ZMod 5) = 1 ∨ (((N.natAbs : ℕ)) : ZMod 5) = 4 := by
    have hcastN : (((N.natAbs : ℕ)) : ZMod 5) = (N : ZMod 5) := by
      have hcast : ((N.natAbs : ℕ) : ℤ) = N := Int.natAbs_of_nonneg (le_of_lt hpos)
      have := congrArg (fun z : ℤ => (z : ZMod 5)) hcast
      simpa using this
    rw [hcastN, hz]
    exact h14
  unfold chi5V
  rcases hn14 with h1 | h4
  · have hmod : (N.natAbs) % 5 = 1 := by
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_iff 5 N.natAbs 1).mp h1
      have hv : ZMod.val (1 : ZMod 5) = 1 := by decide
      rw [hv] at hk
      omega
    have hndvd : ¬ (5:ℕ) ∣ N.natAbs := by
      rw [Nat.dvd_iff_mod_eq_zero]; omega
    unfold chi5
    rw [if_neg hndvd, if_pos (by omega)]
  · have hmod : (N.natAbs) % 5 = 4 := by
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_iff 5 N.natAbs 4).mp h4
      have hv : ZMod.val (4 : ZMod 5) = 4 := by decide
      rw [hv] at hk
      omega
    have hndvd : ¬ (5:ℕ) ∣ N.natAbs := by
      rw [Nat.dvd_iff_mod_eq_zero]; omega
    unfold chi5
    rw [if_neg hndvd, if_pos (by omega)]


/-- The explicit map from directions with `5 ∤ N_R` to directions with `5 ∣ N_R`,
multiplying by `2 + φ` and reducing by `M^{-1}` if necessary. -/
def upPhi (v : V) : V :=
  if 2 * v.2 ≤ v.1 then (2 * v.1 + v.2, v.1 + 3 * v.2)
  else (3 * v.1 - v.2, 2 * v.2 - v.1)

theorem Nf_upPhi (v : V) : Nf (upPhi v) = 5 * Nf v := by
  unfold upPhi Nf
  split_ifs <;> ring

theorem gcd_eq_one_of_relations {a b A B c1 d1 c2 d2 : ℤ} (hprim : Int.gcd a b = 1)
    (hrel1 : 5 * a = c1 * A + d1 * B) (hrel2 : 5 * b = c2 * A + d2 * B)
    (hN : A^2 + A*B - B^2 = 5 * (a^2 + a*b - b^2))
    (h0 : ¬ (5:ℤ) ∣ (a^2 + a*b - b^2)) : Int.gcd A B = 1 := by
  set g : ℕ := Int.gcd A B with hg
  have hgA : (g : ℤ) ∣ A := Int.gcd_dvd_left A B
  have hgB : (g : ℤ) ∣ B := Int.gcd_dvd_right A B
  have hg5a : (g : ℤ) ∣ 5 * a := by
    rw [hrel1]; exact dvd_add (dvd_mul_of_dvd_right hgA c1) (dvd_mul_of_dvd_right hgB d1)
  have hg5b : (g : ℤ) ∣ 5 * b := by
    rw [hrel2]; exact dvd_add (dvd_mul_of_dvd_right hgA c2) (dvd_mul_of_dvd_right hgB d2)
  have hg5 : (g : ℤ) ∣ 5 := by
    have hbez := Int.gcd_eq_gcd_ab a b
    rw [hprim] at hbez
    have h5eq : (5:ℤ) = (Int.gcdA a b) * (5 * a) + (Int.gcdB a b) * (5 * b) := by
      have h := congrArg (fun x : ℤ => 5 * x) hbez
      norm_num at h
      calc (5:ℤ) = 5 * (a * Int.gcdA a b + b * Int.gcdB a b) := by rw [h]; ring
        _ = (Int.gcdA a b) * (5 * a) + (Int.gcdB a b) * (5 * b) := by ring
    rcases hg5a with ⟨x, hx⟩
    rcases hg5b with ⟨y, hy⟩
    refine ⟨Int.gcdA a b * x + Int.gcdB a b * y, ?_⟩
    rw [h5eq, hx, hy]; ring
  have hg_nat : g ∣ 5 := by
    have := (Int.natAbs_dvd_natAbs (a := (g : ℤ)) (b := (5:ℤ))).mpr hg5
    simpa using this
  have hcases : g = 1 ∨ g = 5 := by
    have hprime : Nat.Prime 5 := by norm_num
    exact (Nat.dvd_prime hprime).mp hg_nat
  rcases hcases with h1 | h5
  · exact h1
  · exfalso
    have hA5 : (5:ℤ) ∣ A := by simpa [h5] using hgA
    have hB5 : (5:ℤ) ∣ B := by simpa [h5] using hgB
    have h25 : (25:ℤ) ∣ A^2 + A*B - B^2 := by
      rcases hA5 with ⟨k, hk⟩
      rcases hB5 with ⟨l, hl⟩
      refine ⟨k^2 + k*l - l^2, ?_⟩
      rw [hk, hl]; ring
    rw [hN] at h25
    rcases h25 with ⟨m, hm⟩
    apply h0
    refine ⟨m, ?_⟩
    omega

theorem upPhi_reduced_primitive {d : D} (h0 : ¬ (5:ℤ) ∣ Nf d.1) :
    Reduced (upPhi d.1) ∧ Primitive (upPhi d.1) := by
  have hred : Reduced d.1 := d.2.1
  have hprim : Primitive d.1 := d.2.2
  have hb_pos : 0 < d.1.2 := hred.1
  have hba : d.1.2 ≤ d.1.1 := hred.2
  have ha_pos : 0 < d.1.1 := lt_of_lt_of_le hb_pos hba
  by_cases hle : 2 * d.1.2 ≤ d.1.1
  · have hval : upPhi d.1 = (2 * d.1.1 + d.1.2, d.1.1 + 3 * d.1.2) := by
      unfold upPhi; rw [if_pos hle]
    rw [hval]
    have hred' : Reduced (2 * d.1.1 + d.1.2, d.1.1 + 3 * d.1.2) := by
      refine ⟨by omega, by omega⟩
    refine ⟨hred', ?_⟩
    rw [Primitive]
    have hN : Nf (2 * d.1.1 + d.1.2, d.1.1 + 3 * d.1.2) = 5 * Nf d.1 := by
      rw [← Nf_upPhi d.1, hval]
    have h0' : ¬ (5:ℤ) ∣ (d.1.1^2 + d.1.1*d.1.2 - d.1.2^2) := by
      simpa [Nf] using h0
    have hN' : (2 * d.1.1 + d.1.2)^2 + (2 * d.1.1 + d.1.2)*(d.1.1 + 3*d.1.2) - (d.1.1 + 3*d.1.2)^2
        = 5 * (d.1.1^2 + d.1.1*d.1.2 - d.1.2^2) := by
      simpa [Nf] using hN
    have hgcd := gcd_eq_one_of_relations (a := d.1.1) (b := d.1.2)
      (A := 2 * d.1.1 + d.1.2) (B := d.1.1 + 3 * d.1.2)
      (c1 := 3) (d1 := -1) (c2 := -1) (d2 := 2) hprim
      (by ring) (by ring) hN' h0'
    simpa [Primitive] using hgcd
  · have hgt : d.1.1 < 2 * d.1.2 := by omega
    have hval : upPhi d.1 = (3 * d.1.1 - d.1.2, 2 * d.1.2 - d.1.1) := by
      unfold upPhi; rw [if_neg hle]
    rw [hval]
    have hred' : Reduced (3 * d.1.1 - d.1.2, 2 * d.1.2 - d.1.1) := by
      refine ⟨by omega, by omega⟩
    refine ⟨hred', ?_⟩
    rw [Primitive]
    have hN : Nf (3 * d.1.1 - d.1.2, 2 * d.1.2 - d.1.1) = 5 * Nf d.1 := by
      rw [← Nf_upPhi d.1, hval]
    have h0' : ¬ (5:ℤ) ∣ (d.1.1^2 + d.1.1*d.1.2 - d.1.2^2) := by
      simpa [Nf] using h0
    have hN' : (3 * d.1.1 - d.1.2)^2 + (3 * d.1.1 - d.1.2)*(2 * d.1.2 - d.1.1)
        - (2 * d.1.2 - d.1.1)^2
        = 5 * (d.1.1^2 + d.1.1*d.1.2 - d.1.2^2) := by
      simpa [Nf] using hN
    have hgcd := gcd_eq_one_of_relations (a := d.1.1) (b := d.1.2)
      (A := 3 * d.1.1 - d.1.2) (B := 2 * d.1.2 - d.1.1)
      (c1 := 2) (d1 := 1) (c2 := 1) (d2 := 3) hprim
      (by ring) (by ring) hN' h0'
    simpa [Primitive] using hgcd

theorem upPhi_dvd_five {v : V} : (5:ℤ) ∣ Nf (upPhi v) := by
  rw [Nf_upPhi]; exact dvd_mul_right 5 _


theorem primitive_not_25_dvd_Nf {v : V} (hprim : Primitive v) : ¬ (25:ℤ) ∣ Nf v := by
  intro h25
  have h5 : (5:ℤ) ∣ Nf v := dvd_trans (by norm_num : (5:ℤ) ∣ 25) h25
  obtain ⟨k, hk⟩ := five_dvd_add_three_mul h5
  have hv1 : v.1 = 5 * k - 3 * v.2 := by omega
  have hN : Nf v = 5 * (5 * k^2 - 5 * k * v.2 + v.2^2) := by
    unfold Nf; rw [hv1]; ring
  rcases h25 with ⟨m, hm⟩
  have hX : 5 * k^2 - 5 * k * v.2 + v.2^2 = 5 * m := by
    have h := hN
    rw [hm] at h
    omega
  have hd : (5:ℤ) ∣ v.2^2 := by
    refine ⟨m - k^2 + k * v.2, ?_⟩
    linarith [hX]
  have hb5 : (5:ℤ) ∣ v.2 := five_dvd_of_dvd_sq hd
  have ha5 : (5:ℤ) ∣ v.1 := by
    rw [hv1]
    exact dvd_sub (dvd_mul_right 5 k) (by
      rcases hb5 with ⟨y, hy⟩
      exact ⟨3 * y, by rw [hy]; ring⟩)
  rcases ha5 with ⟨x, hx⟩
  rcases hb5 with ⟨y, hy⟩
  have hg : (5:ℤ) ∣ (Int.gcd v.1 v.2 : ℤ) := by
    rw [Int.gcd_eq_gcd_ab]
    refine ⟨x * Int.gcdA v.1 v.2 + y * Int.gcdB v.1 v.2, ?_⟩
    rw [hx, hy]; ring
  rw [hprim] at hg
  norm_num at hg

/-- The explicit inverse map (on the `5 ∣ N_R` locus), dividing by `2 + φ`. -/
def downPsi (v : V) : V :=
  if v.1 < 2 * v.2 then ((3 * v.1 - v.2) / 5, (2 * v.2 - v.1) / 5)
  else ((2 * v.1 + v.2) / 5, (v.1 + 3 * v.2) / 5)

theorem downPsi_div_branch1 {v : V} (h5 : (5:ℤ) ∣ Nf v) (hlt : v.1 < 2 * v.2) :
    (5:ℤ) ∣ 3 * v.1 - v.2 ∧ (5:ℤ) ∣ 2 * v.2 - v.1 := by
  obtain ⟨k, hk⟩ := five_dvd_add_three_mul h5
  constructor
  · refine ⟨3 * k - 2 * v.2, ?_⟩
    linarith [hk]
  · refine ⟨v.2 - k, ?_⟩
    linarith [hk]

theorem downPsi_div_branch2 {v : V} (h5 : (5:ℤ) ∣ Nf v) (hge : ¬ v.1 < 2 * v.2) :
    (5:ℤ) ∣ 2 * v.1 + v.2 ∧ (5:ℤ) ∣ v.1 + 3 * v.2 := by
  obtain ⟨k, hk⟩ := five_dvd_add_three_mul h5
  constructor
  · refine ⟨2 * k - v.2, ?_⟩
    linarith [hk]
  · exact ⟨k, hk⟩

theorem upPhi_downPsi {v : V} (h5 : (5:ℤ) ∣ Nf v) (hred : Reduced v) :
    upPhi (downPsi v) = v := by
  obtain ⟨hb_pos, hba⟩ := hred
  by_cases hlt : v.1 < 2 * v.2
  · obtain ⟨hd1, hd2⟩ := downPsi_div_branch1 h5 hlt
    have hdown : downPsi v = ((3 * v.1 - v.2) / 5, (2 * v.2 - v.1) / 5) := by
      unfold downPsi; rw [if_pos hlt]
    set d1 := (3 * v.1 - v.2) / 5
    set d2 := (2 * v.2 - v.1) / 5
    have e1 : 5 * d1 = 3 * v.1 - v.2 := Int.mul_ediv_cancel' hd1
    have e2 : 5 * d2 = 2 * v.2 - v.1 := Int.mul_ediv_cancel' hd2
    have hbranch : 2 * d2 ≤ d1 := by linarith
    have hup : upPhi (downPsi v) = (2 * d1 + d2, d1 + 3 * d2) := by
      rw [hdown]; unfold upPhi; rw [if_pos hbranch]
    have hA : 2 * d1 + d2 = v.1 := by
      have : (5:ℤ) * (2 * d1 + d2) = 5 * v.1 := by linarith
      exact mul_left_cancel₀ (by norm_num : (5:ℤ) ≠ 0) this
    have hB : d1 + 3 * d2 = v.2 := by
      have : (5:ℤ) * (d1 + 3 * d2) = 5 * v.2 := by linarith
      exact mul_left_cancel₀ (by norm_num : (5:ℤ) ≠ 0) this
    rw [hup, hA, hB]
  · have hge : 2 * v.2 ≤ v.1 := by omega
    obtain ⟨hd1, hd2⟩ := downPsi_div_branch2 h5 hlt
    have hdown : downPsi v = ((2 * v.1 + v.2) / 5, (v.1 + 3 * v.2) / 5) := by
      unfold downPsi; rw [if_neg hlt]
    set d1 := (2 * v.1 + v.2) / 5
    set d2 := (v.1 + 3 * v.2) / 5
    have e1 : 5 * d1 = 2 * v.1 + v.2 := Int.mul_ediv_cancel' hd1
    have e2 : 5 * d2 = v.1 + 3 * v.2 := Int.mul_ediv_cancel' hd2
    have hbranch : ¬ 2 * d2 ≤ d1 := by
      have hpos : 0 < 5 * (2 * d2 - d1) := by linarith
      nlinarith
    have hup : upPhi (downPsi v) = (3 * d1 - d2, 2 * d2 - d1) := by
      rw [hdown]; unfold upPhi; rw [if_neg (by omega : ¬ 2 * d2 ≤ d1)]
    have hA : 3 * d1 - d2 = v.1 := by
      have : (5:ℤ) * (3 * d1 - d2) = 5 * v.1 := by linarith
      exact mul_left_cancel₀ (by norm_num : (5:ℤ) ≠ 0) this
    have hB : 2 * d2 - d1 = v.2 := by
      have : (5:ℤ) * (2 * d2 - d1) = 5 * v.2 := by linarith
      exact mul_left_cancel₀ (by norm_num : (5:ℤ) ≠ 0) this
    rw [hup, hA, hB]

theorem downPsi_reduced {v : V} (h5 : (5:ℤ) ∣ Nf v) (hred : Reduced v) :
    Reduced (downPsi v) := by
  obtain ⟨hb_pos, hba⟩ := hred
  by_cases hlt : v.1 < 2 * v.2
  · have hdown : downPsi v = ((3 * v.1 - v.2) / 5, (2 * v.2 - v.1) / 5) := by
      unfold downPsi; rw [if_pos hlt]
    rw [hdown]
    obtain ⟨hd1, hd2⟩ := downPsi_div_branch1 h5 hlt
    have e1 : 5 * ((3 * v.1 - v.2) / 5) = 3 * v.1 - v.2 := Int.mul_ediv_cancel' hd1
    have e2 : 5 * ((2 * v.2 - v.1) / 5) = 2 * v.2 - v.1 := Int.mul_ediv_cancel' hd2
    refine ⟨by omega, by omega⟩
  · have hge : 2 * v.2 ≤ v.1 := by omega
    have hdown : downPsi v = ((2 * v.1 + v.2) / 5, (v.1 + 3 * v.2) / 5) := by
      unfold downPsi; rw [if_neg hlt]
    rw [hdown]
    obtain ⟨hd1, hd2⟩ := downPsi_div_branch2 h5 hlt
    have e1 : 5 * ((2 * v.1 + v.2) / 5) = 2 * v.1 + v.2 := Int.mul_ediv_cancel' hd1
    have e2 : 5 * ((v.1 + 3 * v.2) / 5) = v.1 + 3 * v.2 := Int.mul_ediv_cancel' hd2
    refine ⟨by omega, by omega⟩

theorem downPsi_primitive {v : V} (h5 : (5:ℤ) ∣ Nf v) (hred : Reduced v)
    (hprim : Primitive v) : Primitive (downPsi v) := by
  have heq := upPhi_downPsi h5 hred
  rw [Primitive]
  set g : ℕ := Int.gcd (downPsi v).1 (downPsi v).2
  have hgd1 : (g : ℤ) ∣ (downPsi v).1 := Int.gcd_dvd_left _ _
  have hgd2 : (g : ℤ) ∣ (downPsi v).2 := Int.gcd_dvd_right _ _
  have hge1 : (g : ℤ) ∣ v.1 := by
    rw [← heq]
    unfold upPhi
    split_ifs
    · rcases hgd1 with ⟨x, hx⟩
      rcases hgd2 with ⟨y, hy⟩
      refine ⟨2 * x + y, ?_⟩
      rw [hx, hy]; ring
    · rcases hgd1 with ⟨x, hx⟩
      rcases hgd2 with ⟨y, hy⟩
      refine ⟨3 * x - y, ?_⟩
      rw [hx, hy]; ring
  have hge2 : (g : ℤ) ∣ v.2 := by
    rw [← heq]
    unfold upPhi
    split_ifs
    · rcases hgd1 with ⟨x, hx⟩
      rcases hgd2 with ⟨y, hy⟩
      refine ⟨x + 3 * y, ?_⟩
      rw [hx, hy]; ring
    · rcases hgd1 with ⟨x, hx⟩
      rcases hgd2 with ⟨y, hy⟩
      refine ⟨2 * y - x, ?_⟩
      rw [hx, hy]; ring
  have hg1 : (g : ℤ) ∣ (Int.gcd v.1 v.2 : ℤ) := by
    have hbez := Int.gcd_eq_gcd_ab v.1 v.2
    rw [hbez]
    rcases hge1 with ⟨x, hx⟩
    rcases hge2 with ⟨y, hy⟩
    refine ⟨x * Int.gcdA v.1 v.2 + y * Int.gcdB v.1 v.2, ?_⟩
    rw [hx, hy]; ring
  rw [hprim] at hg1
  have hg_nat : g ∣ 1 := by
    have := (Int.natAbs_dvd_natAbs (a := (g : ℤ)) (b := (1 : ℤ))).mpr hg1
    simpa using this
  exact Nat.eq_one_of_dvd_one hg_nat


theorem downPsi_upPhi {d : D} (h0 : ¬ (5:ℤ) ∣ Nf d.1) :
    downPsi (upPhi d.1) = d.1 := by
  have hred := d.2.1
  obtain ⟨hb, hba⟩ := hred
  have ha : 0 < d.1.1 := lt_of_lt_of_le hb hba
  by_cases h : 2 * d.1.2 ≤ d.1.1
  · have hup : upPhi d.1 = (2 * d.1.1 + d.1.2, d.1.1 + 3 * d.1.2) := by
      unfold upPhi; rw [if_pos h]
    have hlt : (2 * d.1.1 + d.1.2) < 2 * (d.1.1 + 3 * d.1.2) := by omega
    have hdown : downPsi (upPhi d.1) =
        ((3 * (2 * d.1.1 + d.1.2) - (d.1.1 + 3 * d.1.2)) / 5,
         (2 * (d.1.1 + 3 * d.1.2) - (2 * d.1.1 + d.1.2)) / 5) := by
      rw [hup]; unfold downPsi; rw [if_pos hlt]
    rw [hdown]
    have e1 : 3 * (2 * d.1.1 + d.1.2) - (d.1.1 + 3 * d.1.2) = 5 * d.1.1 := by ring
    have e2 : 2 * (d.1.1 + 3 * d.1.2) - (2 * d.1.1 + d.1.2) = 5 * d.1.2 := by ring
    rw [e1, e2]
    ext
    · exact Int.ediv_eq_of_eq_mul_right (by norm_num) (by ring)
    · exact Int.ediv_eq_of_eq_mul_right (by norm_num) (by ring)
  · have hgt : d.1.1 < 2 * d.1.2 := by omega
    have hup : upPhi d.1 = (3 * d.1.1 - d.1.2, 2 * d.1.2 - d.1.1) := by
      unfold upPhi; rw [if_neg h]
    have hge : ¬ (3 * d.1.1 - d.1.2) < 2 * (2 * d.1.2 - d.1.1) := by omega
    have hdown : downPsi (upPhi d.1) =
        ((2 * (3 * d.1.1 - d.1.2) + (2 * d.1.2 - d.1.1)) / 5,
         ((3 * d.1.1 - d.1.2) + 3 * (2 * d.1.2 - d.1.1)) / 5) := by
      rw [hup]; unfold downPsi; rw [if_neg hge]
    rw [hdown]
    have e1 : 2 * (3 * d.1.1 - d.1.2) + (2 * d.1.2 - d.1.1) = 5 * d.1.1 := by ring
    have e2 : (3 * d.1.1 - d.1.2) + 3 * (2 * d.1.2 - d.1.1) = 5 * d.1.2 := by ring
    rw [e1, e2]
    ext
    · exact Int.ediv_eq_of_eq_mul_right (by norm_num) (by ring)
    · exact Int.ediv_eq_of_eq_mul_right (by norm_num) (by ring)

theorem wt_upPhi {v : V} (hpos : 0 < Nf v) :
    wt (upPhi v) = (1 / 125 : ℝ) * wt v := by
  unfold wt
  rw [Nf_upPhi]
  have h1 : (((5 * Nf v : ℤ)) : ℝ) = 5 * ((Nf v : ℤ) : ℝ) := by push_cast; ring
  rw [h1, mul_zpow]
  have h5 : ((5:ℝ) ^ (-3 : ℤ)) = (1/125 : ℝ) := by norm_num
  rw [h5]

/-- Directions with `5 ∤ N_R(d)`. -/
abbrev D0 := {d : D // ¬ (5:ℤ) ∣ Nf d.1}

/-- Directions with `5 ∣ N_R(d)`. -/
abbrev D5 := {d : D // (5:ℤ) ∣ Nf d.1}

theorem downPsi_not_dvd {y : D5} : ¬ (5:ℤ) ∣ Nf (downPsi y.1.1) := by
  intro h5d
  have heq := upPhi_downPsi y.2 y.1.2.1
  have hN : Nf y.1.1 = 5 * Nf (downPsi y.1.1) := by
    calc Nf y.1.1 = Nf (upPhi (downPsi y.1.1)) := by rw [heq]
      _ = 5 * Nf (downPsi y.1.1) := Nf_upPhi _
  have h25 : (25:ℤ) ∣ Nf y.1.1 := by
    rcases h5d with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hN, hk]; ring
  exact primitive_not_25_dvd_Nf y.1.2.2 h25

noncomputable def upEquivFun (x : D0) : D5 :=
  ⟨⟨upPhi x.1.1, (upPhi_reduced_primitive x.2).1, (upPhi_reduced_primitive x.2).2⟩,
    upPhi_dvd_five⟩

noncomputable def downEquivFun (y : D5) : D0 :=
  ⟨⟨downPsi y.1.1, downPsi_reduced y.2 y.1.2.1,
      downPsi_primitive y.2 y.1.2.1 y.1.2.2⟩, downPsi_not_dvd⟩

noncomputable def dEquiv : D0 ≃ D5 where
  toFun := upEquivFun
  invFun := downEquivFun
  left_inv := fun x => by
    apply Subtype.ext; apply Subtype.ext
    exact downPsi_upPhi x.2
  right_inv := fun y => by
    apply Subtype.ext; apply Subtype.ext
    exact upPhi_downPsi y.2 y.1.2.1

theorem wt_equiv (x : D0) : wt (dEquiv x).1.1 = (1 / 125 : ℝ) * wt x.1.1 := by
  exact wt_upPhi (Cplus_of_reduced x.1.2.1).2.2

theorem sum_weight_D0_D5 :
    W = (∑' x : D0, wt x.1.1) + (∑' y : D5, wt y.1.1) := by
  unfold W
  set s : Set D := {d : D | (5:ℤ) ∣ Nf d.1} with hs
  have hsD : Summable (fun d : D => wt d.1) := W_summable
  have h1 : Summable ((fun d : D => wt d.1) ∘ Subtype.val : s → ℝ) :=
    hsD.comp_injective (fun a b h => Subtype.ext h)
  have h2 : Summable ((fun d : D => wt d.1) ∘ Subtype.val : ↥(Set.compl s) → ℝ) :=
    hsD.comp_injective (fun a b h => Subtype.ext h)
  have hsplit := Summable.tsum_add_tsum_compl h1 h2
  let e5 : ↥s ≃ D5 :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun y => by apply Subtype.ext; rfl }
  let e0 : ↥(Set.compl s) ≃ D0 :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun y => by apply Subtype.ext; rfl }
  have hs_eq : (∑' x : ↥s, wt x.1.1) = (∑' y : D5, wt y.1.1) := by
    calc (∑' x : ↥s, wt x.1.1) = (∑' x : ↥s, wt (e5 x).1.1) := by
          refine tsum_congr (fun x => ?_)
          change wt x.1.1 = wt (⟨x.1, x.2⟩ : D5).1.1
          rfl
      _ = (∑' y : D5, wt y.1.1) := Equiv.tsum_eq e5 (fun y : D5 => wt y.1.1)
  have h0_eq : (∑' x : ↥(Set.compl s), wt x.1.1) = (∑' y : D0, wt y.1.1) := by
    calc (∑' x : ↥(Set.compl s), wt x.1.1) = (∑' x : ↥(Set.compl s), wt (e0 x).1.1) := by
          refine tsum_congr (fun x => ?_)
          change wt x.1.1 = wt (⟨x.1, x.2⟩ : D0).1.1
          rfl
      _ = (∑' y : D0, wt y.1.1) := Equiv.tsum_eq e0 (fun y : D0 => wt y.1.1)
  rw [← hsplit]
  change (∑' x : ↥s, wt x.1.1) + (∑' x : ↥(Set.compl s), wt x.1.1) = _
  rw [hs_eq, h0_eq]
  exact add_comm _ _

theorem sum_weight_D5 :
    (∑' y : D5, wt y.1.1) = (1 / 125 : ℝ) * (∑' x : D0, wt x.1.1) := by
  rw [← Equiv.tsum_eq dEquiv (fun y : D5 => wt y.1.1)]
  rw [← tsum_mul_left]
  refine tsum_congr (fun x => ?_)
  exact wt_equiv x

theorem sum_weight_D0 : (∑' x : D0, wt x.1.1) = (125 / 126 : ℝ) * W := by
  have hsplit := sum_weight_D0_D5
  have h5 := sum_weight_D5
  have h126 : (126 / 125 : ℝ) ≠ 0 := by norm_num
  have h1 : W = (126 / 125 : ℝ) * (∑' x : D0, wt x.1.1) := by
    rw [hsplit, h5]; ring
  field_simp [show (126 / 125 : ℝ) ≠ 0 by norm_num] at h1 ⊢
  linarith


theorem tsum_D_split {f : D → ℝ} (hf : Summable f) :
    (∑' d : D, f d) = (∑' x : D0, f x.1) + (∑' y : D5, f y.1) := by
  set s : Set D := {d : D | (5:ℤ) ∣ Nf d.1} with hs
  have h1 : Summable (f ∘ Subtype.val : s → ℝ) :=
    hf.comp_injective (fun a b h => Subtype.ext h)
  have h2 : Summable (f ∘ Subtype.val : ↥(Set.compl s) → ℝ) :=
    hf.comp_injective (fun a b h => Subtype.ext h)
  have hsplit := Summable.tsum_add_tsum_compl h1 h2
  let e5 : ↥s ≃ D5 :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun y => by apply Subtype.ext; rfl }
  let e0 : ↥(Set.compl s) ≃ D0 :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun y => by apply Subtype.ext; rfl }
  have hs_eq : (∑' x : ↥s, f x.1) = (∑' y : D5, f y.1) := by
    calc (∑' x : ↥s, f x.1) = (∑' x : ↥s, f (e5 x).1) := by
          refine tsum_congr (fun x => ?_)
          change f x.1 = f (⟨x.1, x.2⟩ : D5).1
          rfl
      _ = (∑' y : D5, f y.1) := Equiv.tsum_eq e5 (fun y : D5 => f y.1)
  have h0_eq : (∑' x : ↥(Set.compl s), f x.1) = (∑' y : D0, f y.1) := by
    calc (∑' x : ↥(Set.compl s), f x.1) = (∑' x : ↥(Set.compl s), f (e0 x).1) := by
          refine tsum_congr (fun x => ?_)
          change f x.1 = f (⟨x.1, x.2⟩ : D0).1
          rfl
      _ = (∑' y : D0, f y.1) := Equiv.tsum_eq e0 (fun y : D0 => f y.1)
  rw [← hsplit]
  change (∑' x : ↥s, f x.1) + (∑' x : ↥(Set.compl s), f x.1) = _
  rw [hs_eq, h0_eq]
  exact add_comm _ _

theorem chi5V_weight_sum :
    (∑' d : D, chi5V d.1 * wt d.1) = (125 / 126 : ℝ) * W := by
  set f : D → ℝ := fun d => chi5V d.1 * wt d.1 with hfdef
  have hf : Summable f := by
    refine Summable.of_norm_bounded W_summable (fun d => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wtD_nonneg d)]
    exact mul_le_of_le_one_left (wtD_nonneg d) (chi5V_abs_le d.1)
  rw [tsum_D_split hf]
  have hD5 : (∑' y : D5, f y.1) = 0 := by
    have hzero : ∀ y : D5, f y.1 = 0 := by
      intro y
      rw [hfdef]
      simp only
      rw [chi5V_eq_zero_of_dvd (Cplus_of_reduced y.1.2.1).2.2 y.2, zero_mul]
    rw [tsum_congr (fun y => hzero y), tsum_zero]
  have hD0 : (∑' x : D0, f x.1) = (∑' x : D0, wt x.1.1) := by
    refine tsum_congr (fun x => ?_)
    rw [hfdef]
    simp only
    rw [chi5V_eq_one_of_not_dvd (Cplus_of_reduced x.1.2.1).2.2 x.2, one_mul]
  rw [hD5, hD0, add_zero, sum_weight_D0]

end PhiAtPhi


/-! ====================================================================== -/


namespace PhiAtPhi
open Real Filter
open scoped Topology
open Classical

set_option maxHeartbeats 1000000

/-! ## 7. The amplitude and the state `ρ` at `φ` -/

/-- The chamber sum `Φ_φ(T; ε)` at `φ` for an arbitrary real twist `ε`. -/
noncomputable def PhiEps (ε : V → ℝ) (T : ℝ) : ℝ :=
  ∑' v : V, if 0 < Nf v ∧ 0 < rap v ∧ rap v < T then ε v * wt v else 0

theorem PhiEps_eq_ScalarFull (ε : V → ℝ) (T : ℝ) : PhiEps ε T = PhiScalarFull ε T := rfl

/-- `ε` has amplitude `L` at `φ` if `Φ_φ(T; ε)/T → L`. -/
def HasAmplitudePhi (ε : V → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun T : ℝ => PhiEps ε T / T) atTop (𝓝 L)

/-- The value of the amplitude when it exists (and `0` otherwise). -/
noncomputable def aEtaPhiValue (ε : V → ℝ) : ℝ :=
  if h : ∃ L, HasAmplitudePhi ε L then Classical.choose h else 0

theorem aEtaPhiValue_eq {ε : V → ℝ} {L : ℝ} (h : HasAmplitudePhi ε L) :
    aEtaPhiValue ε = L := by
  unfold aEtaPhiValue
  rw [dif_pos ⟨L, h⟩]
  exact tendsto_nhds_unique (Classical.choose_spec ⟨L, h⟩) h

/-- `ρ(ε) = a_η(ε)/a_η(1)` at `φ`, with `a_η(1) = 2 ζ(6) W / Δ_φ`. -/
noncomputable def rhoPhi (ε : V → ℝ) : ℝ :=
  aEtaPhiValue ε / (2 * zeta6 * W / Delta)

theorem PhiEps_one : PhiEps (fun _ : V => (1:ℝ)) = Phi := by
  funext T
  unfold PhiEps Phi
  refine tsum_congr (fun v => ?_)
  split_ifs <;> ring

theorem aEtaPhi_one_has : HasAmplitudePhi (fun _ : V => (1:ℝ)) (2 * zeta6 * W / Delta) := by
  have h : HasAmplitudePhi (fun _ : V => (1:ℝ)) (2 * zeta6 * W / Delta) := by
    unfold HasAmplitudePhi
    have := aEtaPhi_limit
    -- aEtaPhi_limit is about Phi T / T
    refine this.congr (fun T => ?_)
    simp [PhiEps, Phi]
  exact h

theorem aEtaPhiValue_one : aEtaPhiValue (fun _ : V => (1:ℝ)) = 2 * zeta6 * W / Delta :=
  aEtaPhiValue_eq aEtaPhi_one_has

/-- The class twist `f ∘ classOf` has amplitude `2 ζ(6) ρ(f) W / Δ_φ`. -/
theorem hasAmplitude_twistClass (f : G2 → ℝ) :
    HasAmplitudePhi (fun v => f (classOf v)) (2 * zeta6 * rhoC f * W / Delta) := by
  unfold HasAmplitudePhi
  have h := PhiClass_tendsto f
  refine h.congr (fun T => ?_)
  simp [PhiEps, PhiClass]

theorem aEtaPhiValue_twistClass (f : G2 → ℝ) :
    aEtaPhiValue (fun v => f (classOf v)) = 2 * zeta6 * rhoC f * W / Delta :=
  aEtaPhiValue_eq (hasAmplitude_twistClass f)

theorem W_pos : 0 < W := by
  let d0 : D := ⟨(2,1), by norm_num [Reduced], by norm_num [Primitive]⟩
  have hpos : 0 < wt d0.1 := wt_pos (by norm_num [Nf])
  exact W_summable.tsum_pos (fun d => le_of_lt (wt_pos (Cplus_of_reduced d.2.1).2.2)) d0 hpos

theorem rhoPhi_twistClass (f : G2 → ℝ) :
    rhoPhi (fun v => f (classOf v)) = rhoC f := by
  unfold rhoPhi
  rw [aEtaPhiValue_twistClass f]
  have hz : zeta6 ≠ 0 := zeta6_ne_zero
  have hW : W ≠ 0 := ne_of_gt W_pos
  have hD : Delta ≠ 0 := ne_of_gt Delta_pos
  field_simp [hz, hW, hD]


theorem classOf_ne_zero_of_D (d : D) : classOf d.1 ≠ 0 := by
  rcases d.2 with ⟨hdR, hprim⟩
  intro h0
  have h1 : (d.1.1 : ZMod 2) = 0 := congrArg Prod.fst h0
  have h2 : (d.1.2 : ZMod 2) = 0 := congrArg Prod.snd h0
  have h2a : (2 : ℤ) ∣ d.1.1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd d.1.1 2).mp h1
    simpa using this
  have h2b : (2 : ℤ) ∣ d.1.2 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd d.1.2 2).mp h2
    simpa using this
  have hg : (2 : ℤ) ∣ (Int.gcd d.1.1 d.1.2 : ℤ) := by
    exact_mod_cast Int.dvd_gcd h2a h2b
  rw [hprim] at hg
  norm_num at hg

/-- **Theorem 7.3, first clause.**  For every nontrivial character `χ_e` of `(ℤ/2)²`, the
primitive `φ`-ladder mean is `−1/3`. -/
theorem thm_phi3_ladderMean (a : G2) (ha : a ≠ 0) (d : D) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range N, chi a (classOf (Mact^[k] d.1))) atTop (𝓝 (-1 / 3)) :=
  ladderMean_chi a ha (classOf_ne_zero_of_D d)

/-- The full ray/ladder mean (including the `m`-sum) of a class twist is `ρ(f)`. -/
theorem ladderMean_class (f : G2 → ℝ) (d : D) :
    Tendsto (fun K : ℕ => (1 / (K : ℝ)) *
        ∑ k ∈ Finset.range K, (1 / zeta6) * rayC f d k) atTop (𝓝 (rhoC f)) := by
  set C := ∑ h : G2, |f h| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun h _ => abs_nonneg (f h))
  have hz := zeta6_ne_zero
  have hzpos := zeta6_pos
  -- use the quantitative partial-sum error
  have key : ∀ K : ℕ, 1 ≤ K →
      |(1 / (K : ℝ)) * (∑ k ∈ Finset.range K, (1 / zeta6) * rayC f d k) - rhoC f|
        ≤ 4 * C / (K : ℝ) := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
    have herr := rayC_sum_error f d K
    have hrewrite : (1 / (K : ℝ)) * (∑ k ∈ Finset.range K, (1 / zeta6) * rayC f d k) - rhoC f
        = ((∑ k ∈ Finset.range K, rayC f d k) - (K : ℝ) * (zeta6 * rhoC f))
            / ((K : ℝ) * zeta6) := by
      rw [show (∑ k ∈ Finset.range K, (1 / zeta6) * rayC f d k)
          = (1 / zeta6) * ∑ k ∈ Finset.range K, rayC f d k by rw [Finset.mul_sum]]
      field_simp [hKne, hz]
    rw [hrewrite, abs_div, abs_mul, abs_of_pos hKpos, abs_of_pos hzpos]
    have h1 : |(∑ k ∈ Finset.range K, rayC f d k) - (K : ℝ) * (zeta6 * rhoC f)|
        ≤ 4 * zeta6 * C := by
      rw [hC]; exact herr
    calc |(∑ k ∈ Finset.range K, rayC f d k) - (K : ℝ) * (zeta6 * rhoC f)|
          / ((K : ℝ) * zeta6)
        ≤ (4 * zeta6 * C) / ((K : ℝ) * zeta6) := by
          exact div_le_div_of_nonneg_right h1 (by positivity)
      _ = 4 * C / (K : ℝ) := by field_simp [hKne, hz]
  have hlim : Tendsto (fun K : ℕ => 4 * C / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (4 * C)
  -- squeeze
  have hup : Tendsto (fun K : ℕ => rhoC f + 4 * C / (K : ℝ)) atTop (𝓝 (rhoC f)) := by
    simpa using tendsto_const_nhds.add hlim
  have hlo : Tendsto (fun K : ℕ => rhoC f - 4 * C / (K : ℝ)) atTop (𝓝 (rhoC f)) := by
    simpa using tendsto_const_nhds.sub hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have := (abs_le.mp (key K hK)).1; linarith
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have := (abs_le.mp (key K hK)).2; linarith

/-- **Theorem 7.3, `ρ(χ_e) = −5/16`.** -/
theorem thm_phi3_rho_char (a : G2) (ha : a ≠ 0) :
    rhoPhi (fun v => chi a (classOf v)) = -5 / 16 := by
  rw [rhoPhi_twistClass]
  simpa [rhoC] using rho_chi_atomsum a ha

/-- **Theorem 7.3, the four-atom law.** -/
theorem thm_phi3_atom_law :
    atomC 0 = 1 / 64 ∧ atomC (1, 0) = 21 / 64 ∧ atomC (0, 1) = 21 / 64 ∧
      atomC (1, 1) = 21 / 64 ∧ (∀ g : G2, 0 ≤ atomC g) ∧
      (∑ g : G2, atomC g = 1) ∧
      (∀ f : G2 → ℝ, rhoPhi (fun v => f (classOf v)) = ∑ g : G2, atomC g * f g) := by
  refine ⟨atomC_zero, atomC_10, atomC_01, atomC_11, atomC_nonneg, atomC_sum, ?_⟩
  intro f
  rw [rhoPhi_twistClass]
  rfl

/-- **Theorem 7.3, `ρ((−1)^{Q_0}) = −31/32`.** -/
theorem thm_phi3_rho_Q0 :
    rhoPhi (fun v => Q0 (classOf v)) = -31 / 32 := by
  rw [rhoPhi_twistClass]
  simpa [rhoC] using rho_Q0_atomsum

/-! ## 8. Theorem 7.4: Dirichlet-character twists -/

theorem chi5_periodic (n : ℕ) : chi5 (n + 5) = chi5 n := by
  unfold chi5
  have hdvd : (5 ∣ n + 5) ↔ (5 ∣ n) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod_right]
  have hmod : (n + 5) % 5 = n % 5 := Nat.add_mod_right n 5
  by_cases h : (5:ℕ) ∣ n
  · have h' : (5:ℕ) ∣ n + 5 := dvd_add h (dvd_refl 5)
    rw [if_pos h', if_pos h]
  · have h' : ¬ (5:ℕ) ∣ n + 5 := fun hh => h (hdvd.mp hh)
    rw [if_neg h', if_neg h, hmod]

/-- `χ_5` as a `DirichletChar`. -/
noncomputable def chi5Char : DirichletChar where
  toFun := chi5
  map_mul := chi5_mul
  map_one := chi5_one
  map_zero := by norm_num [chi5]
  abs_le_one := chi5_abs_le
  periodic := ⟨5, by norm_num, chi5_periodic⟩

theorem heckeA_chi5 : heckeA chi5Char = (1 - (5 : ℝ) ^ (-6 : ℤ)) * zeta6 := by
  unfold heckeA
  change (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * chi5 ((m + 1) * (m + 1))))
      = (1 - (5 : ℝ) ^ (-6 : ℤ)) * zeta6
  rw [← tsum_twist_shift]
  refine tsum_congr (fun m => ?_)
  ring

theorem heckeB_chi5 : heckeB chi5Char = (125 / 126 : ℝ) * W := by
  unfold heckeB
  change (∑' d : D, chi5 (Nf d.1).natAbs * wt d.1) = (125 / 126 : ℝ) * W
  have h : (∑' d : D, chi5V d.1 * wt d.1) = (125 / 126 : ℝ) * W := chi5V_weight_sum
  simpa [chi5V] using h

theorem hasAmplitude_epsDir (ψ : DirichletChar) :
    HasAmplitudePhi (epsDir ψ) (2 * heckeL ψ / Delta) := by
  unfold HasAmplitudePhi
  have h := aEta_psi_tendsto ψ
  refine h.congr (fun T => ?_)
  simp [PhiEps, PhiDir, PhiScalarFull]

/-- **Theorem 7.4, amplitude formula.** -/
theorem thm_phi4_amplitude (ψ : DirichletChar) :
    aEtaPhiValue (epsDir ψ) = 2 * heckeL ψ / Delta :=
  aEtaPhiValue_eq (hasAmplitude_epsDir ψ)

/-- **Theorem 7.4, normalised value.** -/
theorem thm_phi4_rho (ψ : DirichletChar) :
    rhoPhi (epsDir ψ) = heckeL ψ / zetaOrder3 := by
  unfold rhoPhi
  rw [thm_phi4_amplitude ψ]
  unfold zetaOrder3
  have hζ : zeta6 ≠ 0 := zeta6_ne_zero
  have hW : W ≠ 0 := ne_of_gt W_pos
  have hΔ : Delta ≠ 0 := ne_of_gt Delta_pos
  field_simp [hζ, hW, hΔ]

/-- **Theorem 7.4, the specialization `ρ(χ_5 ∘ N_R) = 1 − 5^{-3} = 124/125`.** -/
theorem thm_phi4_chi5 : rhoPhi (epsDir chi5Char) = 124 / 125 := by
  rw [thm_phi4_rho]
  unfold heckeL zetaOrder3
  rw [heckeA_chi5, heckeB_chi5]
  have hζ : zeta6 ≠ 0 := zeta6_ne_zero
  have hW : W ≠ 0 := ne_of_gt W_pos
  have h5 : (5 : ℝ) ^ (-6 : ℤ) = 1 / 15625 := by norm_num
  rw [h5]
  field_simp [hζ, hW]
  norm_num


/-- The character `(−1)^{N_R}` is the class character `Q_0` mod `2`. -/
theorem Q0_classOf_eq_neg_one_pow (v : V) :
    Q0 (classOf v) = (-1 : ℝ) ^ (Nf v).natAbs := by
  have hz : ((Nf v : ℤ) : ZMod 2) = (classOf v).1 ^ 2 + (classOf v).1 * (classOf v).2 - (classOf v).2 ^ 2 := by
    unfold Nf classOf; push_cast; ring
  have h01 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
  have hodd : ((Nf v : ℤ) : ZMod 2) = 1 → (-1 : ℝ) ^ (Nf v).natAbs = -1 := by
    intro hzv
    have hndvd : ¬ (2:ℤ) ∣ Nf v := by
      intro hd
      have h0 : ((Nf v : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (Nf v) 2).mpr hd
      rw [hzv] at h0
      exact (by decide : (1 : ZMod 2) ≠ 0) h0
    rcases Int.even_or_odd (Nf v) with hev | ho
    · exfalso
      apply hndvd
      rw [Int.even_iff] at hev
      exact (Int.dvd_iff_emod_eq_zero).mpr hev
    · rw [Odd.neg_one_pow (Int.natAbs_odd.mpr ho)]
  rcases h01 (v.1 : ZMod 2) with h1 | h1 <;> rcases h01 (v.2 : ZMod 2) with h2 | h2
  · have hg : classOf v = 0 := by ext <;> simp [classOf, h1, h2]
    rw [hg, Q0_zero]
    have hzv : ((Nf v : ℤ) : ZMod 2) = 0 := by rw [hz]; simp [classOf, h1, h2]
    have h2dvd : (2:ℤ) ∣ Nf v := (ZMod.intCast_zmod_eq_zero_iff_dvd (Nf v) 2).mp hzv
    have hev : Even (Nf v) := by
      rw [Int.even_iff]; exact (Int.dvd_iff_emod_eq_zero).mp h2dvd
    rw [Even.neg_one_pow (Int.natAbs_even.mpr hev)]
  · have hg : classOf v = (0,1) := by ext <;> simp [classOf, h1, h2]
    rw [hg, Q0_01]
    have hzv : ((Nf v : ℤ) : ZMod 2) = 1 := by rw [hz]; simp [classOf, h1, h2]
    exact (hodd hzv).symm
  · have hg : classOf v = (1,0) := by ext <;> simp [classOf, h1, h2]
    rw [hg, Q0_10]
    have hzv : ((Nf v : ℤ) : ZMod 2) = 1 := by rw [hz]; simp [classOf, h1, h2]
    exact (hodd hzv).symm
  · have hg : classOf v = (1,1) := by ext <;> simp [classOf, h1, h2]
    rw [hg, Q0_11]
    have hzv : ((Nf v : ℤ) : ZMod 2) = 1 := by rw [hz]; simp [classOf, h1, h2]
    exact (hodd hzv).symm

/-- **Theorem 7.3, `ρ((−1)^{Q_0}) = −31/32`** in the literal form `(−1)^{N_R}`. -/
theorem thm_phi3_rho_neg_one_pow :
    rhoPhi (fun v => (-1 : ℝ) ^ (Nf v).natAbs) = -31 / 32 := by
  have h : (fun v : V => (-1 : ℝ) ^ (Nf v).natAbs) = fun v => Q0 (classOf v) := by
    funext v
    exact (Q0_classOf_eq_neg_one_pow v).symm
  rw [h]
  exact thm_phi3_rho_Q0

/-- The `m`-sum along a ladder for the twist `ψ ∘ N_R`. -/
noncomputable def rayAvgDir (ψ : DirichletChar) (d : D) (k : ℕ) : ℝ :=
  ∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
    epsDir ψ (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))

theorem rayAvgDir_eq (ψ : DirichletChar) (d : D) (k : ℕ) :
    rayAvgDir ψ d k = heckeA ψ * ψ.toFun (Nf d.1).natAbs := by
  unfold rayAvgDir
  have hpt : ∀ m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      epsDir ψ (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))
      = ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * ψ.toFun ((m + 1) * (m + 1))) *
          ψ.toFun (Nf d.1).natAbs := by
    intro m
    rw [epsDir_smulZ_Mact ψ m k]
    ring
  rw [tsum_congr hpt, tsum_mul_right]
  rfl

/-- The ladder mean of `ψ ∘ N_R` is constant in the ladder and equal to
`ζ(6)^{-1} A_ψ ψ(N_R(d))`. -/
theorem ladderMean_epsDir (ψ : DirichletChar) (d : D) :
    Tendsto (fun K : ℕ => (1 / (K : ℝ)) *
        ∑ k ∈ Finset.range K, (1 / zeta6) * rayAvgDir ψ d k) atTop
      (𝓝 ((1 / zeta6) * (heckeA ψ * ψ.toFun (Nf d.1).natAbs))) := by
  have hconst : ∀ K : ℕ, 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (1 / zeta6) * rayAvgDir ψ d k
        = (1 / zeta6) * (heckeA ψ * ψ.toFun (Nf d.1).natAbs) := by
    intro K hK
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    have hpt : ∀ k ∈ Finset.range K, (1 / zeta6) * rayAvgDir ψ d k
        = (1 / zeta6) * (heckeA ψ * ψ.toFun (Nf d.1).natAbs) := by
      intro k hk; rw [rayAvgDir_eq]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hKne]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  exact (hconst K hK).symm


/-- **Theorem 7.3**, full ray/ladder mean of a nontrivial character. -/
theorem thm_phi3_ladderMean_full_char (a : G2) (ha : a ≠ 0) (d : D) :
    Tendsto (fun K : ℕ => (1 / (K : ℝ)) *
        ∑ k ∈ Finset.range K, (1 / zeta6) * rayC (chi a) d k) atTop (𝓝 (-5 / 16)) := by
  have h := ladderMean_class (chi a) d
  have hr : rhoC (chi a) = -5 / 16 := by
    simpa [rhoC] using rho_chi_atomsum a ha
  rw [hr] at h
  exact h

/-- **Theorem 7.4, the `χ_5` specialization in the form `1 − 5^{-3}`.** -/
theorem thm_phi4_chi5_eq :
    rhoPhi (epsDir chi5Char) = 1 - (5 : ℝ) ^ (-3 : ℤ) := by
  rw [thm_phi4_chi5]
  norm_num


/-- `ρ` as the weighted mean of the ladder means of a class twist. -/
theorem rhoPhi_twistClass_eq_ladderAverage (f : G2 → ℝ) :
    rhoPhi (fun v => f (classOf v)) = W⁻¹ * ∑' d : D, wt d.1 * rhoC f := by
  rw [rhoPhi_twistClass]
  have hW : W ≠ 0 := ne_of_gt W_pos
  have hsum : (∑' d : D, wt d.1 * rhoC f) = W * rhoC f := by
    unfold W
    rw [tsum_mul_right]
  rw [hsum]
  field_simp [hW]

/-- `ρ` as the weighted mean of the constant ladder means of `ψ ∘ N_R`. -/
theorem rhoPhi_epsDir_eq_ladderAverage (ψ : DirichletChar) :
    rhoPhi (epsDir ψ) = W⁻¹ * ∑' d : D, wt d.1 *
      ((1 / zeta6) * (heckeA ψ * ψ.toFun (Nf d.1).natAbs)) := by
  rw [thm_phi4_rho]
  have hW : W ≠ 0 := ne_of_gt W_pos
  have hζ : zeta6 ≠ 0 := zeta6_ne_zero
  have hsum : (∑' d : D, wt d.1 * ((1 / zeta6) * (heckeA ψ * ψ.toFun (Nf d.1).natAbs)))
      = (1 / zeta6) * heckeA ψ * (∑' d : D, wt d.1 * ψ.toFun (Nf d.1).natAbs) := by
    calc (∑' d : D, wt d.1 * ((1 / zeta6) * (heckeA ψ * ψ.toFun (Nf d.1).natAbs)))
        = ∑' d : D, ((1 / zeta6) * heckeA ψ) * (wt d.1 * ψ.toFun (Nf d.1).natAbs) := by
          refine tsum_congr (fun d => ?_); ring
      _ = ((1 / zeta6) * heckeA ψ) * (∑' d : D, wt d.1 * ψ.toFun (Nf d.1).natAbs) :=
          tsum_mul_left
  rw [hsum]
  unfold heckeL zetaOrder3 heckeB
  have hB : (∑' d : D, ψ.toFun (Nf d.1).natAbs * wt d.1)
      = ∑' d : D, wt d.1 * ψ.toFun (Nf d.1).natAbs := by
    refine tsum_congr (fun d => ?_); ring
  rw [hB]
  field_simp [hW, hζ]

end PhiAtPhi


/-! ====================================================================== -/


namespace PhiAtPhi
open Real Filter
open scoped Topology
open Classical

set_option maxHeartbeats 1000000

/-! ## 9. The complex-valued Dirichlet-character case -/

/-- The `m`-sum attached to a bounded function `w : ℕ → ℝ` along the direction `d`. -/
noncomputable def Aw (w : ℕ → ℝ) (d : D) : ℝ :=
  ∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
    w ((m + 1) * (m + 1) * (Nf d.1).natAbs))

theorem summable_Aw (w : ℕ → ℝ) (hw : ∀ n : ℕ, |w n| ≤ 1) (d : D) : Summable (fun m : ℕ =>
    ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      w ((m + 1) * (m + 1) * (Nf d.1).natAbs))) := by
  have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
    simpa [Nat.cast_add, Nat.cast_one] using h
  refine Summable.of_norm_bounded hA (fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_neg6_nonneg (m + 1))]
  exact mul_le_of_le_one_right (pow_neg6_nonneg (m + 1)) (hw _)

theorem abs_Aw_le (w : ℕ → ℝ) (hw : ∀ n : ℕ, |w n| ≤ 1) (d : D) : |Aw w d| ≤ zeta6 := by
  unfold Aw
  have hs := summable_Aw w hw d
  have hnorm : Summable (fun m : ℕ => ‖((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      w ((m + 1) * (m + 1) * (Nf d.1).natAbs))‖) := by
    have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
      have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
      simpa [Nat.cast_add, Nat.cast_one] using h
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hA
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_neg6_nonneg (m + 1))]
    exact mul_le_of_le_one_right (pow_neg6_nonneg (m + 1)) (hw _)
  calc |∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
        w ((m + 1) * (m + 1) * (Nf d.1).natAbs))|
      ≤ ∑' m : ℕ, ‖((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
        w ((m + 1) * (m + 1) * (Nf d.1).natAbs))‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by
        refine Summable.tsum_le_tsum (fun m => ?_) hnorm (by
          have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
          simpa [Nat.cast_add, Nat.cast_one] using h)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_neg6_nonneg (m + 1))]
        exact mul_le_of_le_one_right (pow_neg6_nonneg (m + 1)) (hw _)
    _ = zeta6 := tsum_shift_pow6

theorem natAbs_Nf_smulZ_Mact (m : ℕ) (d : D) (k : ℕ) :
    (Nf (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1))).natAbs
      = (m + 1) * (m + 1) * (Nf d.1).natAbs := by
  rw [Nf_smulZ, Nf_Mact_iter]
  rw [Int.natAbs_mul]
  have h1 : ((((m + 1 : ℕ) : ℤ) ^ 2)).natAbs = (m + 1) * (m + 1) := by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    ring
  rw [h1]

/-- **Amplitude asymptotic for any bounded function of `N_R`.** -/
theorem PhiScalar_w_asymptotic (w : ℕ → ℝ) (hw : ∀ n : ℕ, |w n| ≤ 1) :
    Tendsto (fun T : ℝ => PhiScalarFull (fun v => w (Nf v).natAbs) T / T) atTop
      (𝓝 ((2 / Delta) * (∑' d : D, wt d.1 * Aw w d))) := by
  have hD : 0 < Delta := Delta_pos
  set ε : V → ℝ := fun v => w (Nf v).natAbs with hεdef
  have hε : ∀ v : V, |ε v| ≤ 1 := fun v => hw _
  have heven : ∀ v : V, ε (-v.1, -v.2) = ε v := by
    intro v; simp only [ε, Nf_neg]
  have hbound : ∀ T : ℝ, Delta ≤ T →
      |PhiScalarFull ε T / T - (2 / Delta) * (∑' d : D, wt d.1 * Aw w d)|
        ≤ 2 * zeta6 * W / T := by
    intro T hT
    have hTpos : 0 < T := lt_of_lt_of_le hD hT
    have hstair : PhiScalarFull ε T
        = 2 * (∑' d : D, wt d.1 * (Aw w d * (Kc T d : ℝ))) := by
      rw [PhiScalarFull_eq_two ε hε heven T,
        PhiScalar_eq_staircase_Kc ε hε T hTpos]
      congr 1
      refine tsum_congr (fun d => ?_)
      congr 1
      have hinner : ∀ k : ℕ,
          (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
            ε (smulZ ((m + 1 : ℕ) : ℤ) (Mact^[k] d.1)))) = Aw w d := by
        intro k
        unfold Aw
        refine tsum_congr (fun m => ?_)
        simp only [ε]
        rw [natAbs_Nf_smulZ_Mact]
      rw [Finset.sum_congr rfl (fun k hk => by rw [hinner k])]
      rw [sum_filtered_const_Kc T d (Aw w d)]
    rw [hstair]
    -- summability and error bound
    have hKc_le : ∀ d : D, (Kc T d : ℝ) ≤ (Nat.ceil (T / Delta) : ℝ) := by
      intro d
      have h1 : Kc T d ≤ Nat.ceil (T / Delta) := by
        rw [Kc]
        calc ((Finset.range (Nat.ceil (T / Delta))).filter _).card
            ≤ (Finset.range (Nat.ceil (T / Delta))).card := Finset.card_filter_le _ _
          _ = Nat.ceil (T / Delta) := Finset.card_range _
      exact_mod_cast h1
    have hAw := fun d => abs_Aw_le w hw d
    have hBsum : Summable (fun d : D => wt d.1 * Aw w d) := by
      refine Summable.of_norm_bounded (W_summable.mul_left zeta6) (fun d => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wtD_nonneg d)]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hAw d) (wtD_nonneg d)
    have hsum1 : Summable (fun d : D => wt d.1 * (Aw w d * (Kc T d : ℝ))) := by
      refine Summable.of_norm_bounded
        (W_summable.mul_left (zeta6 * (Nat.ceil (T / Delta) : ℝ))) (fun d => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (wtD_nonneg d),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (Kc T d : ℝ))]
      have h1 : wt d.1 * |Aw w d| ≤ wt d.1 * zeta6 :=
        mul_le_mul_of_nonneg_left (hAw d) (wtD_nonneg d)
      have h2 : (0:ℝ) ≤ wt d.1 * |Aw w d| := mul_nonneg (wtD_nonneg d) (abs_nonneg _)
      calc wt d.1 * (|Aw w d| * (Kc T d : ℝ))
          = (wt d.1 * |Aw w d|) * (Kc T d : ℝ) := by ring
        _ ≤ (wt d.1 * zeta6) * (Nat.ceil (T / Delta) : ℝ) := by
            exact mul_le_mul h1 (hKc_le d) (by positivity)
              (mul_nonneg (wtD_nonneg d) (le_of_lt zeta6_pos))
        _ = (zeta6 * (Nat.ceil (T / Delta) : ℝ)) * wt d.1 := by ring
    have hdiff : 2 * (∑' d : D, wt d.1 * (Aw w d * (Kc T d : ℝ)))
          - 2 * ((T / Delta) * (∑' d : D, wt d.1 * Aw w d))
        = 2 * (∑' d : D, wt d.1 * (Aw w d * ((Kc T d : ℝ) - T / Delta))) := by
      have hsub : Summable (fun d : D => wt d.1 * (Aw w d * ((Kc T d : ℝ) - T / Delta))) := by
        refine Summable.of_norm_bounded (W_summable.mul_left zeta6) (fun d => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (wtD_nonneg d)]
        have hk := Kc_bounds T hT d
        have h1 : wt d.1 * |Aw w d| ≤ wt d.1 * zeta6 :=
          mul_le_mul_of_nonneg_left (hAw d) (wtD_nonneg d)
        calc wt d.1 * (|Aw w d| * |(Kc T d : ℝ) - T / Delta|)
            = (wt d.1 * |Aw w d|) * |(Kc T d : ℝ) - T / Delta| := by ring
          _ ≤ (wt d.1 * zeta6) * 1 := by
              exact mul_le_mul h1 (by simpa using hk) (abs_nonneg _)
                (mul_nonneg (wtD_nonneg d) (le_of_lt zeta6_pos))
          _ = zeta6 * wt d.1 := by ring
      have hS : Summable (fun d : D => (T / Delta) * (wt d.1 * Aw w d)) :=
        hBsum.mul_left (T / Delta)
      have h1 : 2 * (∑' d : D, wt d.1 * (Aw w d * (Kc T d : ℝ)))
            - 2 * ((T / Delta) * (∑' d : D, wt d.1 * Aw w d))
          = 2 * ((∑' d : D, wt d.1 * (Aw w d * (Kc T d : ℝ)))
            - ∑' d : D, (T / Delta) * (wt d.1 * Aw w d)) := by
        rw [tsum_mul_left]; ring
      rw [h1, ← hsum1.tsum_sub hS]
      congr 1
      refine tsum_congr (fun d => ?_); ring
    have hbd : ∀ d : D,
        ‖wt d.1 * (Aw w d * ((Kc T d : ℝ) - T / Delta))‖ ≤ zeta6 * wt d.1 := by
      intro d
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (wtD_nonneg d)]
      have hk := Kc_bounds T hT d
      have h1 : wt d.1 * |Aw w d| ≤ wt d.1 * zeta6 :=
        mul_le_mul_of_nonneg_left (hAw d) (wtD_nonneg d)
      calc wt d.1 * (|Aw w d| * |(Kc T d : ℝ) - T / Delta|)
          = (wt d.1 * |Aw w d|) * |(Kc T d : ℝ) - T / Delta| := by ring
        _ ≤ (wt d.1 * zeta6) * 1 := by
            exact mul_le_mul h1 (by simpa using hk) (abs_nonneg _)
              (mul_nonneg (wtD_nonneg d) (le_of_lt zeta6_pos))
        _ = zeta6 * wt d.1 := by ring
    have hfsum : Summable (fun d : D => wt d.1 * (Aw w d * ((Kc T d : ℝ) - T / Delta))) :=
      Summable.of_norm_bounded (W_summable.mul_left zeta6) hbd
    have hE : |2 * (∑' d : D, wt d.1 * (Aw w d * ((Kc T d : ℝ) - T / Delta)))|
        ≤ 2 * zeta6 * W := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have h1 : ‖∑' d : D, wt d.1 * (Aw w d * ((Kc T d : ℝ) - T / Delta))‖
          ≤ ∑' d : D, ‖wt d.1 * (Aw w d * ((Kc T d : ℝ) - T / Delta))‖ :=
        norm_tsum_le_tsum_norm hfsum.norm
      rw [Real.norm_eq_abs] at h1
      have h2 : ∑' d : D, ‖wt d.1 * (Aw w d * ((Kc T d : ℝ) - T / Delta))‖
          ≤ ∑' d : D, zeta6 * wt d.1 :=
        Summable.tsum_le_tsum hbd hfsum.norm (W_summable.mul_left zeta6)
      have h3 : (∑' d : D, zeta6 * wt d.1) = zeta6 * W := by rw [tsum_mul_left]; rfl
      calc 2 * |∑' d : D, wt d.1 * (Aw w d * ((Kc T d : ℝ) - T / Delta))|
          ≤ 2 * (zeta6 * W) := by
            exact mul_le_mul_of_nonneg_left (le_trans h1 (le_trans h2 (le_of_eq h3))) (by norm_num)
        _ = 2 * zeta6 * W := by ring
    -- put together
    have hrewrite : 2 * (∑' d : D, wt d.1 * (Aw w d * (Kc T d : ℝ))) / T
          - (2 / Delta) * (∑' d : D, wt d.1 * Aw w d)
        = (2 * (∑' d : D, wt d.1 * (Aw w d * ((Kc T d : ℝ) - T / Delta)))) / T := by
      rw [← hdiff]
      field_simp
    rw [hrewrite, abs_div, abs_of_pos hTpos]
    exact div_le_div_of_nonneg_right hE (le_of_lt hTpos)
  have hlim : Tendsto (fun T : ℝ => 2 * zeta6 * W / T) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2 * zeta6 * W)).mul tendsto_inv_atTop_zero
    rw [mul_zero] at h
    refine h.congr (fun T => ?_)
    rw [div_eq_mul_inv]
  set L := (2 / Delta) * (∑' d : D, wt d.1 * Aw w d)
  have hup : Tendsto (fun T : ℝ => L + 2 * zeta6 * W / T) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.add hlim
  have hlo : Tendsto (fun T : ℝ => L - 2 * zeta6 * W / T) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.sub hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_ge_atTop Delta] with T hT
    have := (abs_le.mp (hbound T hT)).1; linarith
  · filter_upwards [eventually_ge_atTop Delta] with T hT
    have := (abs_le.mp (hbound T hT)).2; linarith


/-- A complex-valued Dirichlet character. -/
structure DirichletCharC where
  toFun : ℕ → ℂ
  map_mul : ∀ m n : ℕ, toFun (m * n) = toFun m * toFun n
  map_one : toFun 1 = 1
  map_zero : toFun 0 = 0
  norm_le_one : ∀ n : ℕ, ‖toFun n‖ ≤ 1
  periodic : ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, toFun (n + q) = toFun n

noncomputable def epsDirC (ψ : DirichletCharC) : V → ℂ :=
  fun v => ψ.toFun (Nf v).natAbs

/-- Complex chamber sum at `φ`, defined by its real and imaginary parts. -/
noncomputable def PhiC (ε : V → ℂ) (T : ℝ) : ℂ :=
  (PhiScalarFull (fun v => (ε v).re) T : ℂ) +
    Complex.I * (PhiScalarFull (fun v => (ε v).im) T : ℂ)

def HasAmplitudePhiC (ε : V → ℂ) (L : ℂ) : Prop :=
  Tendsto (fun T : ℝ => PhiC ε T / (T : ℂ)) atTop (𝓝 L)

noncomputable def aEtaPhiValueC (ε : V → ℂ) : ℂ :=
  if h : ∃ L, HasAmplitudePhiC ε L then Classical.choose h else 0

noncomputable def rhoPhiC (ε : V → ℂ) : ℂ :=
  aEtaPhiValueC ε / ((2 * zeta6 * W / Delta : ℝ) : ℂ)

noncomputable def heckeA_C (ψ : DirichletCharC) : ℂ :=
  ∑' m : ℕ, (((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ) : ℝ) : ℂ) * ψ.toFun ((m + 1) * (m + 1)))

noncomputable def heckeB_C (ψ : DirichletCharC) : ℂ :=
  ∑' d : D, ψ.toFun (Nf d.1).natAbs * ((wt d.1 : ℝ) : ℂ)

noncomputable def heckeL_C (ψ : DirichletCharC) : ℂ := heckeA_C ψ * heckeB_C ψ

noncomputable def zetaOrder3C : ℂ := (zetaOrder3 : ℂ)

theorem summable_heckeA_C (ψ : DirichletCharC) :
    Summable (fun m : ℕ => (((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ) : ℝ) : ℂ) *
      ψ.toFun ((m + 1) * (m + 1)))) := by
  have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
    simpa [Nat.cast_add, Nat.cast_one] using h
  refine Summable.of_norm_bounded hA (fun m => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_neg6_nonneg (m + 1))]
  exact mul_le_of_le_one_right (pow_neg6_nonneg (m + 1)) (ψ.norm_le_one _)

theorem summable_heckeB_C (ψ : DirichletCharC) :
    Summable (fun d : D => ψ.toFun (Nf d.1).natAbs * ((wt d.1 : ℝ) : ℂ)) := by
  refine Summable.of_norm_bounded W_summable (fun d => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wtD_nonneg d)]
  exact mul_le_of_le_one_left (wtD_nonneg d) (ψ.norm_le_one _)

theorem heckeA_C_norm_summable (ψ : DirichletCharC) :
    Summable (fun m : ℕ => ‖(((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ) : ℝ) : ℂ) *
      ψ.toFun ((m + 1) * (m + 1)))‖) := by
  have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
    simpa [Nat.cast_add, Nat.cast_one] using h
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hA
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_neg6_nonneg (m + 1))]
  exact mul_le_of_le_one_right (pow_neg6_nonneg (m + 1)) (ψ.norm_le_one _)

theorem heckeB_C_norm_summable (ψ : DirichletCharC) :
    Summable (fun d : D => ‖ψ.toFun (Nf d.1).natAbs * ((wt d.1 : ℝ) : ℂ)‖) := by
  refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) (fun d => ?_) W_summable
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wtD_nonneg d)]
  exact mul_le_of_le_one_left (wtD_nonneg d) (ψ.norm_le_one _)


theorem complex_Aw_sum_eq (ψ : DirichletCharC) :
    ((∑' d : D, wt d.1 * Aw (fun n => (ψ.toFun n).re) d : ℝ) : ℂ)
      + Complex.I * ((∑' d : D, wt d.1 * Aw (fun n => (ψ.toFun n).im) d : ℝ) : ℂ)
      = heckeL_C ψ := by
  set u : ℕ → ℝ := fun n => (ψ.toFun n).re with hu
  set v : ℕ → ℝ := fun n => (ψ.toFun n).im with hv
  set a : ℕ → ℂ := fun m => (((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ) : ℝ) : ℂ) *
    ψ.toFun ((m + 1) * (m + 1))) with ha
  set b : D → ℂ := fun d => ψ.toFun (Nf d.1).natAbs * ((wt d.1 : ℝ) : ℂ) with hb
  -- the product summability
  have ha_norm : Summable (fun m : ℕ => ‖a m‖) := heckeA_C_norm_summable ψ
  have hb_norm : Summable (fun d : D => ‖b d‖) := heckeB_C_norm_summable ψ
  have hprod_norm : Summable (fun p : ℕ × D => ‖a p.1‖ * ‖b p.2‖) := by
    have h := ha_norm.mul_of_nonneg hb_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact h
  have hABsum : Summable (fun p : ℕ × D => a p.1 * b p.2) := by
    refine Summable.of_norm_bounded hprod_norm (fun p => ?_)
    rw [norm_mul]
  have hAB : heckeL_C ψ = ∑' p : ℕ × D, a p.1 * b p.2 := by
    unfold heckeL_C heckeA_C heckeB_C
    change (∑' m, a m) * (∑' d, b d) = _
    exact tsum_mul_tsum_of_summable_norm ha_norm hb_norm
  -- the real summands F and G
  set F : ℕ → D → ℝ := fun m d =>
    (((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt d.1) * u ((m + 1) * (m + 1) * (Nf d.1).natAbs)) with hF
  set G : ℕ → D → ℝ := fun m d =>
    (((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt d.1) * v ((m + 1) * (m + 1) * (Nf d.1).natAbs)) with hG
  have hA : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).2 summable_pow6
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hprod : Summable (fun p : ℕ × D => (((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) * wt p.2.1)) :=
    hA.mul_of_nonneg W_summable (fun _ => by positivity) (fun d => wtD_nonneg d)
  have hFsum : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded hprod (fun p => ?_)
    simp only [Function.uncurry, hF]
    have hnn : (0:ℝ) ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1 :=
      mul_nonneg (pow_neg6_nonneg (p.1 + 1)) (wtD_nonneg p.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    have h1 : |u ((p.1 + 1) * (p.1 + 1) * (Nf p.2.1).natAbs)| ≤ 1 := by
      have := Complex.abs_re_le_norm (ψ.toFun ((p.1 + 1) * (p.1 + 1) * (Nf p.2.1).natAbs))
      exact le_trans this (ψ.norm_le_one _)
    calc (((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) * wt p.2.1) *
          |u ((p.1 + 1) * (p.1 + 1) * (Nf p.2.1).natAbs)|
        ≤ (((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) * wt p.2.1) * 1 := by
          exact mul_le_mul_of_nonneg_left h1 hnn
      _ = ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) * wt p.2.1 := by ring
  have hGsum : Summable (Function.uncurry G) := by
    refine Summable.of_norm_bounded hprod (fun p => ?_)
    simp only [Function.uncurry, hG]
    have hnn : (0:ℝ) ≤ (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1 :=
      mul_nonneg (pow_neg6_nonneg (p.1 + 1)) (wtD_nonneg p.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    have h1 : |v ((p.1 + 1) * (p.1 + 1) * (Nf p.2.1).natAbs)| ≤ 1 := by
      have := Complex.abs_im_le_norm (ψ.toFun ((p.1 + 1) * (p.1 + 1) * (Nf p.2.1).natAbs))
      exact le_trans this (ψ.norm_le_one _)
    calc (((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) * wt p.2.1) *
          |v ((p.1 + 1) * (p.1 + 1) * (Nf p.2.1).natAbs)|
        ≤ (((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) * wt p.2.1) * 1 := by
          exact mul_le_mul_of_nonneg_left h1 hnn
      _ = ((((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) * wt p.2.1 := by ring
  -- pointwise real/imag parts of a*b
  have hpt_re : ∀ m d, (a m * b d).re = F m d := by
    intro m d
    have hprod_eq : (a m * b d) =
        (((((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt d.1) : ℝ) : ℂ) *
          ψ.toFun ((m + 1) * (m + 1) * (Nf d.1).natAbs)) := by
      simp only [ha, hb]
      rw [ψ.map_mul ((m + 1) * (m + 1)) (Nf d.1).natAbs]
      push_cast
      ring
    rw [hprod_eq, Complex.re_ofReal_mul]
  have hpt_im : ∀ m d, (a m * b d).im = G m d := by
    intro m d
    have hprod_eq : (a m * b d) =
        (((((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt d.1) : ℝ) : ℂ) *
          ψ.toFun ((m + 1) * (m + 1) * (Nf d.1).natAbs)) := by
      simp only [ha, hb]
      rw [ψ.map_mul ((m + 1) * (m + 1)) (Nf d.1).natAbs]
      push_cast
      ring
    rw [hprod_eq, Complex.im_ofReal_mul]
  -- evaluate the real sums
  have hSu : (∑' d : D, wt d.1 * Aw u d) = ∑' p : ℕ × D, F p.1 p.2 := by
    have h1 : (∑' d : D, wt d.1 * Aw u d) = ∑' d : D, ∑' m : ℕ, F m d := by
      refine tsum_congr (fun d => ?_)
      unfold Aw
      rw [← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      simp only [hF, hu]
      ring
    rw [h1, hFsum.tsum_comm]
    exact hFsum.tsum_prod.symm ▸ rfl
  have hSv : (∑' d : D, wt d.1 * Aw v d) = ∑' p : ℕ × D, G p.1 p.2 := by
    have h1 : (∑' d : D, wt d.1 * Aw v d) = ∑' d : D, ∑' m : ℕ, G m d := by
      refine tsum_congr (fun d => ?_)
      unfold Aw
      rw [← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      simp only [hG, hv]
      ring
    rw [h1, hGsum.tsum_comm]
    exact hGsum.tsum_prod.symm ▸ rfl
  -- real and imaginary parts of the complex L-value
  have hre : (heckeL_C ψ).re = ∑' d : D, wt d.1 * Aw u d := by
    rw [hAB]
    rw [Complex.re_tsum hABsum]
    have hptfun : (fun p : ℕ × D => (a p.1 * b p.2).re) = fun p => F p.1 p.2 := by
      funext p; exact hpt_re p.1 p.2
    rw [hptfun]
    exact hSu.symm
  have him : (heckeL_C ψ).im = ∑' d : D, wt d.1 * Aw v d := by
    rw [hAB]
    rw [Complex.im_tsum hABsum]
    have hptfun : (fun p : ℕ × D => (a p.1 * b p.2).im) = fun p => G p.1 p.2 := by
      funext p; exact hpt_im p.1 p.2
    rw [hptfun]
    exact hSv.symm
  apply Complex.ext
  · simp [Complex.add_re, Complex.mul_re, hre]
  · simp [Complex.add_im, Complex.mul_im, him]


theorem aEtaPhiValueC_eq {ε : V → ℂ} {L : ℂ} (h : HasAmplitudePhiC ε L) :
    aEtaPhiValueC ε = L := by
  unfold aEtaPhiValueC
  rw [dif_pos ⟨L, h⟩]
  exact tendsto_nhds_unique (Classical.choose_spec ⟨L, h⟩) h

/-- **Theorem 7.4 for complex Dirichlet characters**: amplitude formula. -/
theorem thm_phi4_amplitude_complex (ψ : DirichletCharC) :
    aEtaPhiValueC (epsDirC ψ) = 2 * heckeL_C ψ / (Delta : ℂ) := by
  set u : ℕ → ℝ := fun n => (ψ.toFun n).re with hu
  set v : ℕ → ℝ := fun n => (ψ.toFun n).im with hv
  have hu1 : ∀ n : ℕ, |u n| ≤ 1 := by
    intro n
    exact le_trans (Complex.abs_re_le_norm (ψ.toFun n)) (ψ.norm_le_one n)
  have hv1 : ∀ n : ℕ, |v n| ≤ 1 := by
    intro n
    exact le_trans (Complex.abs_im_le_norm (ψ.toFun n)) (ψ.norm_le_one n)
  have hTu := PhiScalar_w_asymptotic u hu1
  have hTv := PhiScalar_w_asymptotic v hv1
  set Su := ∑' d : D, wt d.1 * Aw u d with hSu
  set Sv := ∑' d : D, wt d.1 * Aw v d with hSv
  have hTu' : Tendsto (fun T : ℝ => PhiScalarFull (fun x : V => u (Nf x).natAbs) T / T)
      atTop (𝓝 ((2 / Delta) * Su)) := hTu
  have hTv' : Tendsto (fun T : ℝ => PhiScalarFull (fun x : V => v (Nf x).natAbs) T / T)
      atTop (𝓝 ((2 / Delta) * Sv)) := hTv
  have hlim : Tendsto (fun T : ℝ => PhiC (epsDirC ψ) T / (T : ℂ)) atTop
      (𝓝 (((2 / Delta) * Su : ℝ) + Complex.I * ((2 / Delta) * Sv : ℝ))) := by
    have hre := hTu'.ofReal
    have him := hTv'.ofReal
    have hsum := hre.add ((tendsto_const_nhds (x := Complex.I)).mul him)
    have hphi_re : (fun x : V => (epsDirC ψ x).re) = fun x => u (Nf x).natAbs := by
      funext x; simp [epsDirC, hu]
    have hphi_im : (fun x : V => (epsDirC ψ x).im) = fun x => v (Nf x).natAbs := by
      funext x; simp [epsDirC, hv]
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hT
    unfold PhiC
    rw [hphi_re, hphi_im]
    rw [Complex.ofReal_div, Complex.ofReal_div]
    field_simp [hTne]
  have hval : aEtaPhiValueC (epsDirC ψ)
      = ((2 / Delta) * Su : ℝ) + Complex.I * ((2 / Delta) * Sv : ℝ) :=
    aEtaPhiValueC_eq hlim
  rw [hval]
  -- identify the real and imaginary sums with `heckeL_C ψ`
  have hS := complex_Aw_sum_eq ψ
  have hΔ : (Delta : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt Delta_pos
  have hrewrite : ((2 / Delta) * Su : ℝ) + Complex.I * ((2 / Delta) * Sv : ℝ)
      = (2 / (Delta : ℂ)) * ((Su : ℂ) + Complex.I * (Sv : ℂ)) := by
    push_cast
    ring
  rw [hrewrite, hS]
  field_simp [hΔ]

theorem thm_phi4_rho_complex (ψ : DirichletCharC) :
    rhoPhiC (epsDirC ψ) = heckeL_C ψ / zetaOrder3C := by
  unfold rhoPhiC
  have hden : ((2 * zeta6 * W / Delta : ℝ) : ℂ)
      = (2 / (Delta : ℂ)) * ((zeta6 : ℂ) * (W : ℂ)) := by
    push_cast; ring
  rw [hden, thm_phi4_amplitude_complex ψ]
  unfold zetaOrder3C zetaOrder3
  have hζ : (zeta6 : ℂ) ≠ 0 := by exact_mod_cast zeta6_ne_zero
  have hW : (W : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt W_pos)
  have hΔ : (Delta : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt Delta_pos
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  field_simp [hζ, hW, hΔ, h2]
  push_cast
  ring

/-- `χ_5` as a complex Dirichlet character. -/
noncomputable def chi5CharC : DirichletCharC where
  toFun := fun n => (chi5 n : ℂ)
  map_mul := fun m n => by
    have := chi5_mul m n
    rw [this]; push_cast; ring
  map_one := by
    have := chi5_one
    rw [this]; norm_num
  map_zero := by
    have h : chi5 0 = 0 := by norm_num [chi5]
    rw [h]; norm_num
  norm_le_one := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact chi5_abs_le n
  periodic := ⟨5, by norm_num, fun n => by
    have := chi5_periodic n
    rw [this]⟩

theorem thm_phi4_chi5_complex : rhoPhiC (epsDirC chi5CharC) = 124 / 125 := by
  rw [thm_phi4_rho_complex]
  -- compare with the real computation
  have hA : heckeA_C chi5CharC = (heckeA chi5Char : ℂ) := by
    unfold heckeA_C heckeA
    rw [Complex.ofReal_tsum]
    congr 1
    funext m
    simp only [chi5CharC, chi5Char]
    push_cast
    ring
  have hB : heckeB_C chi5CharC = (heckeB chi5Char : ℂ) := by
    unfold heckeB_C heckeB
    rw [Complex.ofReal_tsum]
    congr 1
    funext d
    simp only [chi5CharC, chi5Char]
    push_cast
    ring
  unfold heckeL_C zetaOrder3C zetaOrder3
  rw [hA, hB, heckeA_chi5, heckeB_chi5]
  have hζ : (zeta6 : ℂ) ≠ 0 := by exact_mod_cast zeta6_ne_zero
  have hW : (W : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt W_pos)
  have h5 : ((5 : ℂ) ^ (-6 : ℤ)) = (1 / 15625 : ℂ) := by norm_num
  push_cast
  rw [h5]
  field_simp [hζ, hW]
  norm_num

end PhiAtPhi

/-! ## Audit of the main T11 theorems -/

#print axioms PhiAtPhi.thm_phi3_ladderMean
#print axioms PhiAtPhi.thm_phi3_ladderMean_full_char
#print axioms PhiAtPhi.thm_phi3_rho_char
#print axioms PhiAtPhi.thm_phi3_atom_law
#print axioms PhiAtPhi.thm_phi3_rho_Q0
#print axioms PhiAtPhi.thm_phi3_rho_neg_one_pow
#print axioms PhiAtPhi.rhoPhi_twistClass_eq_ladderAverage
#print axioms PhiAtPhi.thm_phi4_amplitude
#print axioms PhiAtPhi.thm_phi4_rho
#print axioms PhiAtPhi.thm_phi4_chi5
#print axioms PhiAtPhi.thm_phi4_chi5_eq
#print axioms PhiAtPhi.rhoPhi_epsDir_eq_ladderAverage
#print axioms PhiAtPhi.thm_phi4_amplitude_complex
#print axioms PhiAtPhi.thm_phi4_rho_complex
#print axioms PhiAtPhi.thm_phi4_chi5_complex
#print axioms PhiAtPhi.chi5V_weight_sum
#print axioms PhiAtPhi.W_pos


set_option maxHeartbeats 1000000

namespace PhiAtPhi
namespace IdealDict

open Classical

/-! ## The ring `ℤ[φ]` as pairs of integers -/

/-- `ℤ[φ]`: elements `re + im * φ` with `φ ^ 2 = φ + 1`. -/
structure Zphi where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

@[ext]
theorem Zphi.ext {x y : Zphi} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

namespace Zphi

/-- Zero in `ℤ[φ]`. -/
def zero : Zphi := ⟨0, 0⟩
/-- One in `ℤ[φ]`. -/
def one : Zphi := ⟨1, 0⟩
/-- Addition in `ℤ[φ]`. -/
def add (x y : Zphi) : Zphi := ⟨x.re + y.re, x.im + y.im⟩
/-- Negation in `ℤ[φ]`. -/
def neg (x : Zphi) : Zphi := ⟨-x.re, -x.im⟩
/-- Subtraction in `ℤ[φ]`. -/
def sub (x y : Zphi) : Zphi := ⟨x.re - y.re, x.im - y.im⟩
/-- Multiplication in `ℤ[φ]`, using `φ ^ 2 = φ + 1`. -/
def mul (x y : Zphi) : Zphi :=
  ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩

instance : Zero Zphi := ⟨zero⟩
instance : One Zphi := ⟨one⟩
instance : Add Zphi := ⟨add⟩
instance : Neg Zphi := ⟨neg⟩
instance : Mul Zphi := ⟨mul⟩

@[simp] theorem re_zero : (0 : Zphi).re = 0 := rfl
@[simp] theorem im_zero : (0 : Zphi).im = 0 := rfl
@[simp] theorem re_one : (1 : Zphi).re = 1 := rfl
@[simp] theorem im_one : (1 : Zphi).im = 0 := rfl
@[simp] theorem re_add (x y : Zphi) : (x + y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : Zphi) : (x + y).im = x.im + y.im := rfl
@[simp] theorem re_neg (x : Zphi) : (-x).re = -x.re := rfl
@[simp] theorem im_neg (x : Zphi) : (-x).im = -x.im := rfl
@[simp] theorem re_mul (x y : Zphi) : (x * y).re = x.re * y.re + x.im * y.im := rfl
@[simp] theorem im_mul (x y : Zphi) : (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl

@[simp] theorem add_def (a b c d : ℤ) : (⟨a, b⟩ : Zphi) + ⟨c, d⟩ = ⟨a + c, b + d⟩ := rfl
@[simp] theorem mul_def (a b c d : ℤ) : (⟨a, b⟩ : Zphi) * ⟨c, d⟩ = ⟨a * c + b * d, a * d + b * c + b * d⟩ := rfl
@[simp] theorem neg_def (a b : ℤ) : -(⟨a, b⟩ : Zphi) = ⟨-a, -b⟩ := rfl

instance addCommGroup : AddCommGroup Zphi := by
  refine
  { sub := fun a b => a + -b
    nsmul := @nsmulRec Zphi ⟨0⟩ ⟨(· + ·)⟩
    zsmul := @zsmulRec Zphi ⟨0⟩ ⟨(· + ·)⟩ ⟨Neg.neg⟩ (@nsmulRec Zphi ⟨0⟩ ⟨(· + ·)⟩)
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    neg_add_cancel := ?_
    add_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp [add_comm, add_left_comm]

instance addGroupWithOne : AddGroupWithOne Zphi :=
  { Zphi.addCommGroup with
    natCast := fun n => ⟨(n : ℤ), 0⟩
    intCast := fun n => ⟨n, 0⟩ }

instance commRing : CommRing Zphi := by
  refine
  { Zphi.addGroupWithOne with
    npow := @npowRec Zphi ⟨1⟩ ⟨(· * ·)⟩,
    add_comm := ?_
    left_distrib := ?_
    right_distrib := ?_
    zero_mul := ?_
    mul_zero := ?_
    mul_assoc := ?_
    one_mul := ?_
    mul_one := ?_
    mul_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp <;>
  ring

@[simp] theorem re_sub (x y : Zphi) : (x - y).re = x.re - y.re := rfl
@[simp] theorem im_sub (x y : Zphi) : (x - y).im = x.im - y.im := rfl
@[simp] theorem sub_def (a b c d : ℤ) : (⟨a, b⟩ : Zphi) - ⟨c, d⟩ = ⟨a - c, b - d⟩ := rfl

@[simp] theorem re_natCast (n : ℕ) : (n : Zphi).re = n := rfl
@[simp] theorem im_natCast (n : ℕ) : (n : Zphi).im = 0 := rfl
@[simp] theorem re_intCast (n : ℤ) : (n : Zphi).re = n := by cases n <;> rfl
@[simp] theorem im_intCast (n : ℤ) : (n : Zphi).im = 0 := by cases n <;> rfl

@[simp] theorem intCast_def (n : ℤ) : (n : Zphi) = ⟨n, 0⟩ := by ext <;> simp

theorem natCast_eq (n : ℕ) : (n : Zphi) = ⟨(n : ℤ), 0⟩ := by ext <;> simp

/-! ### Norm, conjugation, units -/

/-- The norm form `N(re + im φ) = re² + re im − im²`. -/
def normZ (x : Zphi) : ℤ := x.re ^ 2 + x.re * x.im - x.im ^ 2

@[simp] theorem normZ_def (x : Zphi) : normZ x = x.re ^ 2 + x.re * x.im - x.im ^ 2 := rfl

theorem normZ_mk (a b : ℤ) : normZ ⟨a, b⟩ = a ^ 2 + a * b - b ^ 2 := rfl

theorem normZ_mul (x y : Zphi) : normZ (x * y) = normZ x * normZ y := by
  simp only [normZ, re_mul, im_mul]; ring

@[simp] theorem normZ_zero : normZ 0 = 0 := by simp [normZ]
@[simp] theorem normZ_one : normZ 1 = 1 := by simp [normZ]

/-- Conjugation `re + im φ ↦ re + im φ'` with `φ' = 1 − φ`. -/
def conjZ (x : Zphi) : Zphi := ⟨x.re + x.im, -x.im⟩

theorem mul_conjZ (x : Zphi) : x * conjZ x = ⟨normZ x, 0⟩ := by
  ext <;> simp [conjZ, normZ] <;> ring

theorem conjZ_mul (x : Zphi) : conjZ x * x = ⟨normZ x, 0⟩ := by
  rw [mul_comm]; exact mul_conjZ x

/-- The two real embeddings `re + im φ` and `re + im φ'`. -/
noncomputable def emb (x : Zphi) : ℝ := x.re + x.im * ph
noncomputable def embc (x : Zphi) : ℝ := x.re + x.im * phc

theorem emb_mul (x y : Zphi) : emb (x * y) = emb x * emb y := by
  simp only [emb, re_mul, im_mul]
  push_cast
  linear_combination (-(x.im : ℝ) * (y.im : ℝ)) * ph_sq

theorem embc_mul (x y : Zphi) : embc (x * y) = embc x * embc y := by
  simp only [embc, re_mul, im_mul]
  push_cast
  linear_combination (-(x.im : ℝ) * (y.im : ℝ)) * phc_sq

theorem emb_conjZ (x : Zphi) : emb (conjZ x) = embc x := by
  simp only [emb, embc, conjZ, phc_eq]; push_cast; ring

theorem embc_conjZ (x : Zphi) : embc (conjZ x) = emb x := by
  simp only [emb, embc, conjZ, phc_eq]; push_cast; ring

theorem normZ_cast_real (x : Zphi) : ((normZ x : ℤ) : ℝ) = emb x * embc x := by
  have h := ph_mul_phc
  have h3 : ph + phc = 1 := by rw [phc_eq]; ring
  simp only [emb, embc, normZ]
  push_cast
  calc (x.re : ℝ) ^ 2 + x.re * x.im - x.im ^ 2
      = (x.re : ℝ) ^ 2 + x.re * x.im * (ph + phc) + x.im ^ 2 * (ph * phc) := by
        rw [h3, h]; ring
    _ = (x.re + x.im * ph) * (x.re + x.im * phc) := by ring

theorem normZ_eq_zero_iff (x : Zphi) : normZ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hreal : emb x * embc x = 0 := by
      rw [← normZ_cast_real, h]; simp
    rcases mul_eq_zero.mp hreal with h1 | h1
    · have h2 : (x.re : ℝ) + ph * (x.im : ℝ) = 0 := by
        rw [mul_comm]; simpa [emb] using h1
      obtain ⟨ha, hb⟩ := emb_ne_zero h2
      ext <;> simp [ha, hb]
    · have h2 : (x.re : ℝ) + phc * (x.im : ℝ) = 0 := by
        rw [mul_comm]; simpa [embc] using h1
      obtain ⟨ha, hb⟩ := embc_ne_zero h2
      ext <;> simp [ha, hb]
  · intro h; subst h; simp

theorem mul_eq_zero_of {x y : Zphi} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have h' : normZ x * normZ y = 0 := by rw [← normZ_mul, h]; simp
  rcases mul_eq_zero.mp h' with hx | hy
  · exact Or.inl ((normZ_eq_zero_iff x).mp hx)
  · exact Or.inr ((normZ_eq_zero_iff y).mp hy)

instance : IsDomain Zphi where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_left_cancel_of_ne_zero := by
    intro a ha b c h
    change a * b = a * c at h
    have h' : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
    rcases mul_eq_zero_of h' with h0 | h0
    · exact absurd h0 ha
    · exact sub_eq_zero.mp h0
  mul_right_cancel_of_ne_zero := by
    intro a ha b c h
    change b * a = c * a at h
    have h' : (b - c) * a = 0 := by rw [sub_mul, h, sub_self]
    rcases mul_eq_zero_of h' with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 ha

theorem conjZ_mul_eq_one {x : Zphi} (h : normZ x = 1) : x * conjZ x = 1 := by
  rw [mul_conjZ, h]; rfl

theorem mul_conjZ_eq_one {x : Zphi} (h : normZ x = 1) : x * conjZ x = 1 := conjZ_mul_eq_one h

theorem isUnit_iff_normZ (x : Zphi) : IsUnit x ↔ normZ x = 1 ∨ normZ x = -1 := by
  constructor
  · intro hx
    obtain ⟨u, rfl⟩ := hx
    have h : normZ (u : Zphi) * normZ ((u⁻¹ : Zphiˣ) : Zphi) = 1 := by
      rw [← normZ_mul, u.mul_inv]; simp
    have h2 : normZ (u : Zphi) ∣ 1 := ⟨_, h.symm⟩
    have := Int.isUnit_iff.mp (isUnit_of_dvd_one h2)
    simpa using this
  · intro h
    rcases h with h | h
    · refine isUnit_of_dvd_one ⟨conjZ x, ?_⟩
      rw [mul_conjZ, h]; rfl
    · refine isUnit_of_dvd_one ⟨-conjZ x, ?_⟩
      rw [mul_neg, mul_conjZ, h]
      ext <;> simp

end Zphi

open PhiAtPhi

/-! ## Translating between `V = ℤ × ℤ` and `Zphi` -/

/-- The element of `ℤ[φ]` corresponding to the lattice pair `(n₄, n₀)`. -/
def toZ (v : V) : Zphi := ⟨v.1, v.2⟩

/-- The lattice pair of an element of `ℤ[φ]`. -/
def ofZ (x : Zphi) : V := (x.re, x.im)

@[simp] theorem toZ_re (v : V) : (toZ v).re = v.1 := rfl
@[simp] theorem toZ_im (v : V) : (toZ v).im = v.2 := rfl
@[simp] theorem ofZ_re (x : Zphi) : (ofZ x).1 = x.re := rfl
@[simp] theorem ofZ_im (x : Zphi) : (ofZ x).2 = x.im := rfl
@[simp] theorem ofZ_toZ (v : V) : ofZ (toZ v) = v := by ext <;> rfl
@[simp] theorem toZ_ofZ (x : Zphi) : toZ (ofZ x) = x := by ext <;> rfl

@[simp] theorem normZ_toZ (v : V) : Zphi.normZ (toZ v) = Nf v := rfl

theorem toZ_eq_zero_iff (v : V) : toZ v = 0 ↔ v = (0, 0) := by
  constructor
  · intro h
    have h1 := congrArg Zphi.re h
    have h2 := congrArg Zphi.im h
    simp at h1 h2
    ext <;> simp [h1, h2]
  · intro h; subst h; rfl

theorem toZ_ne_zero_iff {v : V} : toZ v ≠ 0 ↔ v ≠ (0, 0) := by
  rw [Ne, toZ_eq_zero_iff]

theorem toZ_neg (v : V) : toZ (-v.1, -v.2) = -toZ v := by ext <;> simp

theorem toZ_smulZ (m : ℤ) (v : V) : toZ (smulZ m v) = (m : Zphi) * toZ v := by
  ext <;> simp [smulZ]

/-- Multiplication by `φ² = 1 + φ` on the lattice. -/
def u2 : Zphi := ⟨1, 1⟩
def uphi : Zphi := ⟨0, 1⟩

theorem normZ_u2 : Zphi.normZ u2 = 1 := by norm_num [Zphi.normZ, u2]
theorem normZ_uphi : Zphi.normZ uphi = -1 := by norm_num [Zphi.normZ, uphi]
theorem isUnit_u2 : IsUnit u2 := (Zphi.isUnit_iff_normZ u2).mpr (Or.inl normZ_u2)
theorem isUnit_uphi : IsUnit uphi := (Zphi.isUnit_iff_normZ uphi).mpr (Or.inr normZ_uphi)

theorem toZ_Mact (v : V) : toZ (Mact v) = u2 * toZ v := by
  ext <;> simp [Mact, u2]
  ring

theorem toZ_Mact_iter (k : ℕ) (v : V) : toZ (Mact^[k] v) = u2 ^ k * toZ v := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', toZ_Mact, ih, pow_succ']
      ring

theorem isUnit_u2_pow (k : ℕ) : IsUnit (u2 ^ k) := isUnit_u2.pow k

lemma euclid_identity (a b c d u v : ℝ) (hN : a ^ 2 + a * b - b ^ 2 ≠ 0)
    (hu : u = ((a + b) * c - b * d) / (a ^ 2 + a * b - b ^ 2))
    (hv : v = (a * d - b * c) / (a ^ 2 + a * b - b ^ 2))
    (m n : ℤ) :
    (c - ((m : ℝ) * a + (n : ℝ) * b)) ^ 2
        + (c - ((m : ℝ) * a + (n : ℝ) * b)) *
            (d - ((m : ℝ) * b + (n : ℝ) * a + (n : ℝ) * b))
        - (d - ((m : ℝ) * b + (n : ℝ) * a + (n : ℝ) * b)) ^ 2
      = (a ^ 2 + a * b - b ^ 2) *
          ((u - (m : ℝ)) ^ 2 + (u - (m : ℝ)) * (v - (n : ℝ)) - (v - (n : ℝ)) ^ 2) := by
  have hN2 : a * (a + b) - b ^ 2 ≠ 0 := by
    intro hh; apply hN; linear_combination hh
  subst hu; subst hv
  field_simp [hN2]
  ring

/-- Euclidean division for `ℤ[φ]`: every `β` is `q α + r` with `|N(r)| < |N(α)|`. -/
theorem euclidean_div (α β : Zphi) (hα : α ≠ 0) :
    ∃ q r : Zphi, β = q * α + r ∧ |Zphi.normZ r| < |Zphi.normZ α| := by
  have hNz : Zphi.normZ α ≠ 0 := by
    intro h; exact hα ((Zphi.normZ_eq_zero_iff α).mp h)
  let a : ℝ := (α.re : ℝ)
  let b : ℝ := (α.im : ℝ)
  let c : ℝ := (β.re : ℝ)
  let d : ℝ := (β.im : ℝ)
  have hNcast : ((Zphi.normZ α : ℤ) : ℝ) = a ^ 2 + a * b - b ^ 2 := by
    simp only [Zphi.normZ, a, b]; push_cast; ring
  have hN : a ^ 2 + a * b - b ^ 2 ≠ 0 := by
    rw [← hNcast]; exact_mod_cast hNz
  let u : ℝ := ((a + b) * c - b * d) / (a ^ 2 + a * b - b ^ 2)
  let v : ℝ := (a * d - b * c) / (a ^ 2 + a * b - b ^ 2)
  have hu : u = ((a + b) * c - b * d) / (a ^ 2 + a * b - b ^ 2) := rfl
  have hv : v = (a * d - b * c) / (a ^ 2 + a * b - b ^ 2) := rfl
  let m : ℤ := round u
  let n : ℤ := round v
  let q : Zphi := ⟨m, n⟩
  let r : Zphi := β - q * α
  refine ⟨q, r, ?_, ?_⟩
  · simp only [r]; ring
  · have hA : |u - (m : ℝ)| ≤ 1 / 2 := by
      have hm : m = round u := rfl
      rw [hm]; exact abs_sub_round u
    have hB : |v - (n : ℝ)| ≤ 1 / 2 := by
      have hn : n = round v := rfl
      rw [hn]; exact abs_sub_round v
    have hQ : |(u - (m : ℝ)) ^ 2 + (u - (m : ℝ)) * (v - (n : ℝ)) - (v - (n : ℝ)) ^ 2| ≤ 3 / 4 := by
      set A := u - (m : ℝ)
      set B := v - (n : ℝ)
      have hA' : |A| ≤ 1 / 2 := by simpa [A] using hA
      have hB' : |B| ≤ 1 / 2 := by simpa [B] using hB
      have step1 : |A ^ 2 + A * B - B ^ 2| ≤ |A ^ 2| + |A * B| + |B ^ 2| := by
        calc |A ^ 2 + A * B - B ^ 2| = |(A ^ 2 + A * B) + (-(B ^ 2))| := by ring_nf
          _ ≤ |A ^ 2 + A * B| + |-(B ^ 2)| := abs_add_le _ _
          _ = |A ^ 2 + A * B| + |B ^ 2| := by rw [abs_neg]
          _ ≤ (|A ^ 2| + |A * B|) + |B ^ 2| := by
                have h12 := abs_add_le (A ^ 2) (A * B); linarith
          _ = |A ^ 2| + |A * B| + |B ^ 2| := by ring
      have hsqA : |A| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg A, hA']
      have hsqB : |B| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg B, hB']
      have hAB : |A| * |B| ≤ (1 / 2 : ℝ) * (1 / 2) :=
        mul_le_mul hA' hB' (abs_nonneg B) (by norm_num)
      rw [abs_pow, abs_pow, abs_mul] at step1
      nlinarith
    have hr1 : r.re = β.re - (m * α.re + n * α.im) := by simp [r, q]
    have hr2 : r.im = β.im - (m * α.im + n * α.re + n * α.im) := by
      simp [r, q]
    have hNr : ((Zphi.normZ r : ℤ) : ℝ) =
        ((Zphi.normZ α : ℤ) : ℝ) *
          ((u - (m : ℝ)) ^ 2 + (u - (m : ℝ)) * (v - (n : ℝ)) - (v - (n : ℝ)) ^ 2) := by
      rw [Zphi.normZ, hr1, hr2]
      push_cast
      rw [hNcast]
      have hkey := euclid_identity a b c d u v hN hu hv m n
      simpa [a, b, c, d] using hkey
    have hltR : |((Zphi.normZ r : ℤ) : ℝ)| < |((Zphi.normZ α : ℤ) : ℝ)| := by
      rw [hNr, abs_mul]
      have hNpos : 0 < |((Zphi.normZ α : ℤ) : ℝ)| :=
        abs_pos.mpr (by exact_mod_cast hNz)
      -- careful: |↑(normZ α)| is real abs of integer cast
      nlinarith [abs_nonneg ((Zphi.normZ α : ℤ) : ℝ), abs_nonneg
        ((u - (m : ℝ)) ^ 2 + (u - (m : ℝ)) * (v - (n : ℝ)) - (v - (n : ℝ)) ^ 2)]
    exact_mod_cast hltR

end IdealDict
end PhiAtPhi


namespace PhiAtPhi
namespace IdealDict

open PhiAtPhi

lemma natAbs_lt_of_abs_lt {a b : ℤ} (h : |a| < |b|) : a.natAbs < b.natAbs := by
  rw [← Int.natAbs_abs a, ← Int.natAbs_abs b]
  rw [Int.natAbs_lt_iff_sq_lt]
  have hp : 0 < |b| - |a| := sub_pos.mpr h
  have hs : 0 < |b| + |a| := by linarith [abs_nonneg a, abs_nonneg b]
  have hm := mul_pos hp hs
  nlinarith [hm]

/-- Every nonzero ideal of `ℤ[φ]` is principal (class number one). -/
theorem ideal_eq_span_of_ne_bot (I : Ideal Zphi) (hI : I ≠ ⊥) :
    ∃ α : Zphi, α ≠ 0 ∧ I = Ideal.span {α} := by
  classical
  obtain ⟨x0, hx0I, hx0ne⟩ := (Submodule.ne_bot_iff I).mp hI
  let P : ℕ → Prop := fun n => ∃ x ∈ I, x ≠ 0 ∧ (Zphi.normZ x).natAbs = n
  have hex : ∃ n, P n := ⟨(Zphi.normZ x0).natAbs, x0, hx0I, hx0ne, rfl⟩
  obtain ⟨α, hαI, hαne, hαn⟩ := Nat.find_spec hex
  refine ⟨α, hαne, ?_⟩
  apply le_antisymm
  · intro y hyI
    rw [Ideal.mem_span_singleton]
    obtain ⟨q, r, hyq, hlt⟩ := euclidean_div α y hαne
    have hrI : r ∈ I := by
      rw [show r = y - q * α from ?_]
      · exact Ideal.sub_mem I hyI (Ideal.mul_mem_left I q hαI)
      · rw [hyq]; ring
    by_cases hr0 : r = 0
    · rw [hr0] at hyq
      -- y = q * α + 0
      exact ⟨q, by rw [hyq]; ring⟩
    · exfalso
      have hltN : (Zphi.normZ r).natAbs < (Zphi.normZ α).natAbs := natAbs_lt_of_abs_lt hlt
      have hlt' : (Zphi.normZ r).natAbs < Nat.find hex := by rw [← hαn]; exact hltN
      exact Nat.find_min hex hlt' ⟨r, hrI, hr0, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hαI

end IdealDict
end PhiAtPhi

namespace PhiAtPhi
namespace IdealDict

open PhiAtPhi
open Zphi

theorem rap_toZ_eq (x : Zphi) :
    rap (ofZ x) = (1 / 2) * Real.log (emb x / embc x) := by
  simp only [rap, ofZ, emb, embc]
  congr 1
  congr 1
  ring

theorem rap_mul (x y : Zphi) (hx : 0 < Zphi.normZ x) (hy : 0 < Zphi.normZ y) :
    rap (ofZ (x * y)) = rap (ofZ x) + rap (ofZ y) := by
  have hxn : emb x * embc x ≠ 0 := by
    rw [← normZ_cast_real]; exact_mod_cast ne_of_gt hx
  have hyn : emb y * embc y ≠ 0 := by
    rw [← normZ_cast_real]; exact_mod_cast ne_of_gt hy
  have hxe : emb x ≠ 0 := left_ne_zero_of_mul hxn
  have hxc : embc x ≠ 0 := right_ne_zero_of_mul hxn
  have hye : emb y ≠ 0 := left_ne_zero_of_mul hyn
  have hyc : embc y ≠ 0 := right_ne_zero_of_mul hyn
  rw [rap_toZ_eq, rap_toZ_eq, rap_toZ_eq, emb_mul, embc_mul]
  rw [show emb x * emb y / (embc x * embc y)
        = (emb x / embc x) * (emb y / embc y) by field_simp]
  rw [Real.log_mul (div_ne_zero hxe hxc) (div_ne_zero hye hyc)]
  ring

theorem normZ_conjZ (x : Zphi) : Zphi.normZ (Zphi.conjZ x) = Zphi.normZ x := by
  simp only [Zphi.normZ, Zphi.conjZ]; ring

theorem rap_conjZ (x : Zphi) : rap (ofZ (Zphi.conjZ x)) = - rap (ofZ x) := by
  rw [rap_toZ_eq, rap_toZ_eq, emb_conjZ, embc_conjZ]
  rw [show embc x / emb x = (emb x / embc x)⁻¹ by rw [inv_div]]
  rw [Real.log_inv]
  ring

theorem rap_one : rap (ofZ (1 : Zphi)) = 0 := by
  simp [rap, ofZ]

/-- Reduced primitive points of norm `1` are exactly `(1, 1)`. -/
lemma reduced_norm_one_eq {d : V} (hd : Reduced d) (hN : Nf d = 1) : d = (1, 1) := by
  obtain ⟨h2, h21⟩ := hd
  have h1 : 0 < d.1 := lt_of_lt_of_le h2 h21
  have hq1 : d.2 = 1 := by
    by_contra hne
    have h2ge : 2 ≤ d.2 := by omega
    have h1ge : 2 ≤ d.1 := by omega
    have hsq : 4 ≤ d.1 ^ 2 := by nlinarith
    have hprod : 0 ≤ d.2 * (d.1 - d.2) := mul_nonneg (by omega) (by omega)
    have hNd : Nf d = d.1 ^ 2 + d.2 * (d.1 - d.2) := by simp only [Nf]; ring
    rw [hN] at hNd
    nlinarith
  have hp1 : d.1 = 1 := by
    have hNd : Nf d = d.1 ^ 2 + d.1 * d.2 - d.2 ^ 2 := rfl
    rw [hN, hq1] at hNd
    nlinarith
  ext <;> simp [hq1, hp1]

/-- A point of the positive cone with norm `1` has rapidity at least `Δ`. -/
lemma Cplus_norm_one_rap_ge_Delta {w : V} (hC : Cplus w) (hN : Nf w = 1) :
    Delta ≤ rap w := by
  obtain ⟨m, k, d, hm, hdR, hp, heq, _⟩ := phi1 w hC
  have hdC : Cplus d := Cplus_of_reduced hdR
  have hNdpos : 0 < Nf d := hdC.2.2
  have hnorm : (m : ℤ) ^ 2 * Nf d = 1 := by
    have h := hN
    rw [heq, Nf_smulZ, Nf_Mact_iter] at h
    exact h
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : 1 ≤ (m : ℤ) ^ 2 := by nlinarith
  have hNd1 : Nf d = 1 := by nlinarith
  have hm1 : m = 1 := by
    have hmsq : (m : ℤ) ^ 2 = 1 := by nlinarith
    have hm1' : (m : ℤ) = 1 := by nlinarith
    exact_mod_cast hm1'
  have hd_eq : d = (1, 1) := reduced_norm_one_eq hdR hNd1
  have hrap_eq : rap w = rap (Mact^[k] (1, 1)) := by
    rw [heq, hm1, hd_eq]; simp [smulZ]
  have hrap_iter : rap (Mact^[k] (1, 1)) = rap (1, 1) + k * Delta :=
    rap_Mact_iter (1, 1) (by norm_num [Nf]) k
  have hrap11 : rap (1, 1) = Delta := by
    have hM : (1, 1) = Mact (1, 0) := by simp [Mact]
    rw [hM, rap_Mact _ (by norm_num [Nf])]
    have h0 : rap (1, 0) = 0 := by simp [rap]
    rw [h0]; ring
  rw [hrap_eq, hrap_iter, hrap11]
  have hk : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
  have hΔ := Delta_pos
  nlinarith

/-- A norm-one element with `0 < ϑ < Δ` does not exist. -/
lemma norm_one_not_pos_rap {x : Zphi} (hN : Zphi.normZ x = 1)
    (hrap : |rap (ofZ x)| < Delta) : ¬ (0 < rap (ofZ x)) := by
  intro hp
  have hNv : Nf (ofZ x) = 1 := by
    rw [← normZ_toZ (ofZ x), toZ_ofZ]
    exact hN
  have hch := (chamber_iff (ofZ x)).mp ⟨by rw [hNv]; norm_num, hp⟩
  have hlt := hrap
  rw [abs_lt] at hlt
  rcases hch with hC | hC
  · have hge := Cplus_norm_one_rap_ge_Delta hC hNv
    linarith [hlt.2]
  · have hNvneg : Nf (-(ofZ x).1, -(ofZ x).2) = 1 := by rw [Nf_neg]; exact hNv
    have hge := Cplus_norm_one_rap_ge_Delta hC hNvneg
    have hrapr : rap (-(ofZ x).1, -(ofZ x).2) = rap (ofZ x) := rap_neg _
    rw [hrapr] at hge
    linarith [hlt.2]

/-- Norm-one elements with `|ϑ| < Δ` are `±1`. -/
lemma unit_norm_one_abs_rap_lt {u : Zphi} (hN : Zphi.normZ u = 1)
    (hrap : |rap (ofZ u)| < Delta) : u = 1 ∨ u = -1 := by
  by_cases hpos : 0 < rap (ofZ u)
  · exact False.elim (norm_one_not_pos_rap hN hrap hpos)
  · by_cases hzero : rap (ofZ u) = 0
    · have hlog0 : Real.log (emb u / embc u) = 0 := by
        have := hzero
        rw [rap_toZ_eq] at this
        linarith
      have hprod : emb u * embc u = 1 := by
        rw [← normZ_cast_real, hN]; norm_num
      have hemb0 : emb u ≠ 0 := left_ne_zero_of_mul (by rw [hprod]; norm_num)
      have hembc0 : embc u ≠ 0 := right_ne_zero_of_mul (by rw [hprod]; norm_num)
      have hratio_pos : 0 < emb u / embc u := by
        rcases lt_or_gt_of_ne hemb0 with h | h
        · have hc : embc u < 0 := by nlinarith
          exact div_pos_of_neg_of_neg h hc
        · have hc : 0 < embc u := by nlinarith
          exact div_pos h hc
      have hratio_ne0 : emb u / embc u ≠ 0 := ne_of_gt hratio_pos
      have hratio_ne_neg1 : emb u / embc u ≠ -1 := by
        intro h
        have hemb_eq : emb u = - embc u := by
          field_simp [hembc0] at h
          linarith
        have : emb u * embc u = -(embc u) ^ 2 := by rw [hemb_eq]; ring
        nlinarith [sq_nonneg (embc u)]
      rcases Real.log_eq_zero.mp hlog0 with h | h | h
      · exact absurd h hratio_ne0
      · have hembeq : emb u = embc u := by
          field_simp [hembc0] at h
          linarith
        have hdiff : (u.im : ℝ) * (ph - phc) = 0 := by
          simp only [emb, embc] at hembeq
          linarith
        have hphne : ph - phc ≠ 0 := by
          have := phc_lt_ph; linarith
        have himR : (u.im : ℝ) = 0 := by
          rcases mul_eq_zero.mp hdiff with h | h
          · exact h
          · exact absurd h hphne
        have him : u.im = 0 := by exact_mod_cast himR
        have hre2 : u.re ^ 2 = 1 := by
          have h := hN
          simp only [Zphi.normZ, him] at h
          linarith
        rcases sq_eq_one_iff.mp hre2 with hre | hre
        · left; ext <;> simp [hre, him]
        · right; ext <;> simp [hre, him]
      · exact absurd h hratio_ne_neg1
    · have hneg : rap (ofZ u) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hzero
      have hconjN : Zphi.normZ (Zphi.conjZ u) = 1 := by
        rw [normZ_conjZ, hN]
      have hconjRap : rap (ofZ (Zphi.conjZ u)) = - rap (ofZ u) := rap_conjZ u
      have hconjAbs : |rap (ofZ (Zphi.conjZ u))| < Delta := by
        rw [hconjRap, abs_neg]; exact hrap
      have hconjPos : 0 < rap (ofZ (Zphi.conjZ u)) := by rw [hconjRap]; linarith
      exact False.elim (norm_one_not_pos_rap hconjN hconjAbs hconjPos)

end IdealDict
end PhiAtPhi

namespace PhiAtPhi
namespace IdealDict

open PhiAtPhi
open Zphi

lemma Reduced_smulZ {d : V} (hd : Reduced d) {m : ℤ} (hm : 0 < m) :
    Reduced (smulZ m d) := by
  obtain ⟨h2, h21⟩ := hd
  constructor
  · show 0 < m * d.2
    exact mul_pos hm h2
  · show m * d.2 ≤ m * d.1
    exact mul_le_mul_of_nonneg_left h21 (le_of_lt hm)

lemma exists_reduced_of_Cplus (v : V) (hv : Cplus v) :
    ∃ d : V, Reduced d ∧ Ideal.span {toZ v} = Ideal.span {toZ d} := by
  obtain ⟨m, k, d, hm, hdR, hp, heq, _⟩ := phi1 v hv
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨smulZ (m : ℤ) d, Reduced_smulZ hdR hmpos, ?_⟩
  have h1 : toZ v = u2 ^ k * toZ (smulZ (m : ℤ) d) := by
    rw [heq, toZ_smulZ, toZ_Mact_iter, toZ_smulZ]
    ring
  rw [h1, Ideal.span_singleton_mul_left_unit (isUnit_u2_pow k)]

lemma exists_reduced_of_neg_Cplus (v : V) (hv : Cplus (-v.1, -v.2)) :
    ∃ d : V, Reduced d ∧ Ideal.span {toZ v} = Ideal.span {toZ d} := by
  obtain ⟨d, hd, hspan⟩ := exists_reduced_of_Cplus (-v.1, -v.2) hv
  refine ⟨d, hd, ?_⟩
  have hneg : toZ (-v.1, -v.2) = -toZ v := toZ_neg v
  have hspan_neg : Ideal.span {toZ (-v.1, -v.2)} = Ideal.span {toZ v} := by
    rw [hneg]
    have : -(toZ v) = (-1 : Zphi) * toZ v := by ring
    rw [this, Ideal.span_singleton_mul_left_unit isUnit_neg_one]
  rw [← hspan_neg]
  exact hspan

lemma exists_reduced_span_of_norm_pos (x : Zphi) (_hx : x ≠ 0) (hN : 0 < Zphi.normZ x) :
    ∃ d : V, Reduced d ∧ Ideal.span {x} = Ideal.span {toZ d} := by
  let v : V := ofZ x
  have hxv : x = toZ v := (toZ_ofZ x).symm
  have hNv : 0 < Nf v := by
    have h := hN
    rw [hxv, normZ_toZ] at h
    exact h
  by_cases hrap : 0 < rap v
  · have hch := (chamber_iff v).mp ⟨hNv, hrap⟩
    rcases hch with hC | hC
    · obtain ⟨d, hd, hspan⟩ := exists_reduced_of_Cplus v hC
      exact ⟨d, hd, by rw [hxv]; exact hspan⟩
    · obtain ⟨d, hd, hspan⟩ := exists_reduced_of_neg_Cplus v hC
      exact ⟨d, hd, by rw [hxv]; exact hspan⟩
  · have hΔ := Delta_pos
    obtain ⟨n, hn⟩ := exists_nat_gt ((-rap v) / Delta)
    have hnpos : 0 < rap v + (n : ℝ) * Delta := by
      have h1 : (-rap v) / Delta < (n : ℝ) := hn
      have h2 := (div_lt_iff₀ hΔ).mp h1
      linarith
    let vn : V := Mact^[n] v
    have hNvn : 0 < Nf vn := by
      simp only [vn, Nf_Mact_iter]
      exact hNv
    have hrapvn : rap vn = rap v + (n : ℝ) * Delta := by
      simp only [vn]
      exact rap_Mact_iter v hNv n
    have hrapvnpos : 0 < rap vn := by rw [hrapvn]; exact hnpos
    have hch := (chamber_iff vn).mp ⟨hNvn, hrapvnpos⟩
    have hvnZ : toZ vn = u2 ^ n * toZ v := by
      simpa [vn] using toZ_Mact_iter n v
    have hspan1 : Ideal.span {u2 ^ n * toZ v} = Ideal.span {toZ v} :=
      Ideal.span_singleton_mul_left_unit (isUnit_u2_pow n) (toZ v)
    rcases hch with hC | hC
    · obtain ⟨d, hd, hspan⟩ := exists_reduced_of_Cplus vn hC
      refine ⟨d, hd, ?_⟩
      have hspan' : Ideal.span {u2 ^ n * toZ v} = Ideal.span {toZ d} := by
        rw [← hvnZ]; exact hspan
      rw [hxv, ← hspan1]
      exact hspan'
    · obtain ⟨d, hd, hspan⟩ := exists_reduced_of_neg_Cplus vn hC
      refine ⟨d, hd, ?_⟩
      have hspan' : Ideal.span {u2 ^ n * toZ v} = Ideal.span {toZ d} := by
        rw [← hvnZ]; exact hspan
      rw [hxv, ← hspan1]
      exact hspan'

/-- Every nonzero element of `ℤ[φ]` generates the same ideal as a unique reduced point. -/
theorem exists_reduced_span (x : Zphi) (hx : x ≠ 0) :
    ∃ d : V, Reduced d ∧ Ideal.span {x} = Ideal.span {toZ d} := by
  by_cases hN : 0 < Zphi.normZ x
  · exact exists_reduced_span_of_norm_pos x hx hN
  · have hNne : Zphi.normZ x ≠ 0 := by
      intro h; exact hx ((Zphi.normZ_eq_zero_iff x).mp h)
    have hNneg : Zphi.normZ x < 0 := by
      exact lt_of_le_of_ne (le_of_not_gt hN) hNne
    let y : Zphi := uphi * x
    have hNy : Zphi.normZ y = - Zphi.normZ x := by
      simp only [y, Zphi.normZ_mul, normZ_uphi]; ring
    have hNypos : 0 < Zphi.normZ y := by rw [hNy]; linarith
    have hyne : y ≠ 0 := by
      intro h
      have : Zphi.normZ y = 0 := by rw [h]; simp
      linarith
    obtain ⟨d, hd, hspan⟩ := exists_reduced_span_of_norm_pos y hyne hNypos
    refine ⟨d, hd, ?_⟩
    have hspan_y : Ideal.span {y} = Ideal.span {x} := by
      simp only [y]
      exact Ideal.span_singleton_mul_left_unit isUnit_uphi x
    rw [← hspan_y]
    exact hspan

/-- Two reduced generators of the same ideal coincide. -/
lemma reduced_eq_of_span_eq {d₁ d₂ : V} (h₁ : Reduced d₁) (h₂ : Reduced d₂)
    (h : Ideal.span {toZ d₁} = Ideal.span {toZ d₂}) : d₁ = d₂ := by
  have hass : Associated (toZ d₁) (toZ d₂) :=
    Ideal.span_singleton_eq_span_singleton.mp h
  obtain ⟨u, hu⟩ := hass
  have hN₁ : 0 < Nf d₁ := (Cplus_of_reduced h₁).2.2
  have hN₂ : 0 < Nf d₂ := (Cplus_of_reduced h₂).2.2
  have hNu_unit : Zphi.normZ ((u : Zphi)) = 1 ∨ Zphi.normZ ((u : Zphi)) = -1 :=
    (Zphi.isUnit_iff_normZ (u : Zphi)).mp (Units.isUnit u)
  have hnorm_rel : Zphi.normZ (toZ d₁) * Zphi.normZ ((u : Zphi)) = Zphi.normZ (toZ d₂) := by
    rw [← Zphi.normZ_mul, hu]
  have hNu : Zphi.normZ ((u : Zphi)) = 1 := by
    rcases hNu_unit with h1 | h1
    · exact h1
    · exfalso
      rw [h1] at hnorm_rel
      simp only [normZ_toZ] at hnorm_rel
      nlinarith
  have hrap₁ : 0 < rap d₁ ∧ rap d₁ ≤ Delta := reduced_rapidity h₁
  have hrap₂ : 0 < rap d₂ ∧ rap d₂ ≤ Delta := reduced_rapidity h₂
  have hxpos : 0 < Zphi.normZ (toZ d₁) := by rw [normZ_toZ]; exact hN₁
  have hupos : 0 < Zphi.normZ ((u : Zphi)) := by rw [hNu]; norm_num
  have hrap_mul : rap (ofZ (toZ d₁ * (u : Zphi)))
      = rap (ofZ (toZ d₁)) + rap (ofZ ((u : Zphi))) :=
    rap_mul (toZ d₁) (u : Zphi) hxpos hupos
  have hrapu_eq : rap d₂ = rap d₁ + rap (ofZ ((u : Zphi))) := by
    have := hrap_mul
    rw [hu] at this
    simpa using this
  have hrapu_abs : |rap (ofZ ((u : Zphi)))| < Delta := by
    rw [abs_lt]
    constructor <;> linarith [hrap₁.1, hrap₁.2, hrap₂.1, hrap₂.2, hrapu_eq]
  rcases unit_norm_one_abs_rap_lt hNu hrapu_abs with hu1 | hum1
  · have hcoe : ((u : Zphi)) = 1 := hu1
    rw [hcoe, mul_one] at hu
    have := congrArg ofZ hu
    simpa using this
  · exfalso
    have hcoe : ((u : Zphi)) = -1 := hum1
    rw [hcoe, mul_neg_one] at hu
    have hneg : toZ d₂ = toZ (-d₁.1, -d₁.2) := by
      rw [toZ_neg]
      exact hu.symm
    have hd2eq : d₂ = (-d₁.1, -d₁.2) := by
      have := congrArg ofZ hneg
      simpa using this
    have h2 := congrArg (fun v : V => v.2) hd2eq
    simp at h2
    linarith [h₂.1, h₁.1]

end IdealDict
end PhiAtPhi

namespace PhiAtPhi
namespace IdealDict

open PhiAtPhi
open Zphi

lemma exists_reduced_span_ideal (I : Ideal Zphi) (hI : I ≠ ⊥) :
    ∃ d : V, Reduced d ∧ I = Ideal.span {toZ d} := by
  obtain ⟨α, hαne, hIeq⟩ := ideal_eq_span_of_ne_bot I hI
  obtain ⟨d, hd, hspan⟩ := exists_reduced_span α hαne
  refine ⟨d, hd, ?_⟩
  rw [hIeq]
  exact hspan

noncomputable def redGen (I : {I : Ideal Zphi // I ≠ ⊥}) : V :=
  Classical.choose (exists_reduced_span_ideal I.1 I.2)

theorem redGen_spec (I : {I : Ideal Zphi // I ≠ ⊥}) :
    Reduced (redGen I) ∧ I.1 = Ideal.span {toZ (redGen I)} :=
  Classical.choose_spec (exists_reduced_span_ideal I.1 I.2)

theorem redGen_unique {I : {I : Ideal Zphi // I ≠ ⊥}} {d : V}
    (hd : Reduced d) (h : I.1 = Ideal.span {toZ d}) : redGen I = d := by
  have h1 := (redGen_spec I).1
  have h2 := (redGen_spec I).2
  have heqspan : Ideal.span {toZ (redGen I)} = Ideal.span {toZ d} := by rw [← h2, h]
  exact reduced_eq_of_span_eq h1 hd heqspan

lemma exists_primitive_reduced_decomp {v : V} (hv : Reduced v) :
    ∃ (m : ℕ) (d : V), 1 ≤ m ∧ Reduced d ∧ Primitive d ∧ v = smulZ (m : ℤ) d := by
  obtain ⟨h2, h21⟩ := hv
  have h1 : 0 < v.1 := lt_of_lt_of_le h2 h21
  set m : ℕ := Nat.gcd v.1.natAbs v.2.natAbs with hmdef
  have hmpos : 0 < m := Nat.gcd_pos_of_pos_right _ (by omega)
  set a : ℕ := v.1.natAbs / m with hadef
  set b : ℕ := v.2.natAbs / m with hbdef
  have hva : v.1 = (m : ℤ) * (a : ℤ) := by
    have hdm : m ∣ v.1.natAbs := Nat.gcd_dvd_left _ _
    have hnat : v.1.natAbs = m * a := (Nat.mul_div_cancel' hdm).symm
    have h1' : (v.1.natAbs : ℤ) = v.1 := Int.natAbs_of_nonneg (le_of_lt h1)
    calc v.1 = (v.1.natAbs : ℤ) := h1'.symm
      _ = ((m * a : ℕ) : ℤ) := by rw [hnat]
      _ = (m : ℤ) * (a : ℤ) := by push_cast; ring
  have hvb : v.2 = (m : ℤ) * (b : ℤ) := by
    have hdm : m ∣ v.2.natAbs := Nat.gcd_dvd_right _ _
    have hnat : v.2.natAbs = m * b := (Nat.mul_div_cancel' hdm).symm
    have h2' : (v.2.natAbs : ℤ) = v.2 := Int.natAbs_of_nonneg (le_of_lt h2)
    calc v.2 = (v.2.natAbs : ℤ) := h2'.symm
      _ = ((m * b : ℕ) : ℤ) := by rw [hnat]
      _ = (m : ℤ) * (b : ℤ) := by push_cast; ring
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · exfalso; rw [h0] at hva; simp at hva; omega
    · exact hpos
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · exfalso; rw [h0] at hvb; simp at hvb; omega
    · exact hpos
  have hle : b ≤ a := by
    have hdm : m ∣ v.1.natAbs := Nat.gcd_dvd_left _ _
    have hdn : m ∣ v.2.natAbs := Nat.gcd_dvd_right _ _
    have h1n : v.1.natAbs = m * a := (Nat.mul_div_cancel' hdm).symm
    have h2n : v.2.natAbs = m * b := (Nat.mul_div_cancel' hdn).symm
    have h21' : v.2.natAbs ≤ v.1.natAbs := by omega
    rw [h1n, h2n] at h21'
    exact Nat.le_of_mul_le_mul_left h21' hmpos
  refine ⟨m, ((a : ℤ), (b : ℤ)), by omega, ?_, ?_, ?_⟩
  · exact ⟨by simpa using hbpos, by simpa using hle⟩
  · simp only [Primitive]
    rw [Int.gcd_def]
    have ha' : ((a : ℤ)).natAbs = a := Int.natAbs_natCast a
    have hb' : ((b : ℤ)).natAbs = b := Int.natAbs_natCast b
    rw [ha', hb']
    exact nat_gcd_div_gcd_div_gcd v.1.natAbs v.2.natAbs hmpos
  · ext <;> simp [smulZ, hva, hvb]

lemma primitive_reduced_decomp_unique {m m' : ℕ} {d d' : V}
    (_hm : 1 ≤ m) (hd : Reduced d) (hp : Primitive d)
    (hm' : 1 ≤ m') (hd' : Reduced d') (hp' : Primitive d')
    (h : smulZ (m : ℤ) d = smulZ (m' : ℤ) d') : m = m' ∧ d = d' := by
  have hres := decomp_unique (k₁ := 0) (k₂ := 0) (m₁ := m) (m₂ := m')
    hm' hd hd' hp hp' (by simpa using h)
  exact ⟨hres.1, hres.2.2⟩

/-- The nonzero ideal generated by the primitive direction `(n+1, d)`. -/
noncomputable def idealOf (p : ℕ × D) : {I : Ideal Zphi // I ≠ ⊥} :=
  ⟨Ideal.span {toZ (smulZ ((p.1 + 1 : ℕ) : ℤ) p.2.1)}, by
    have hdR : Reduced p.2.1 := p.2.2.1
    have hNpos : 0 < Nf p.2.1 := (Cplus_of_reduced hdR).2.2
    have hm : (0 : ℤ) < ((p.1 + 1 : ℕ) : ℤ) := by positivity
    have hN : 0 < Nf (smulZ ((p.1 + 1 : ℕ) : ℤ) p.2.1) := by
      rw [Nf_smulZ]
      exact mul_pos (pow_pos hm 2) hNpos
    have hx : toZ (smulZ ((p.1 + 1 : ℕ) : ℤ) p.2.1) ≠ 0 := by
      intro h
      have hz : Zphi.normZ (toZ (smulZ ((p.1 + 1 : ℕ) : ℤ) p.2.1)) = 0 := by
        rw [h]; simp
      rw [normZ_toZ] at hz
      linarith
    intro hbot
    have hmem : toZ (smulZ ((p.1 + 1 : ℕ) : ℤ) p.2.1) ∈ (⊥ : Ideal Zphi) := by
      rw [← hbot]
      exact Ideal.mem_span_singleton_self _
    exact hx (Ideal.mem_bot.mp hmem)
  ⟩

theorem idealOf_surjective : Function.Surjective idealOf := by
  intro I
  obtain ⟨hred, hspan⟩ := redGen_spec I
  obtain ⟨m, d, hm, hdR, hp, hdecomp⟩ := exists_primitive_reduced_decomp hred
  refine ⟨(m - 1, ⟨d, hdR, hp⟩), ?_⟩
  apply Subtype.ext
  change Ideal.span {toZ (smulZ (((m - 1) + 1 : ℕ) : ℤ) d)} = I.1
  have hm1 : m - 1 + 1 = m := by omega
  rw [hm1]
  have htoZ : toZ (smulZ (m : ℤ) d) = toZ (redGen I) := by rw [← hdecomp]
  rw [htoZ]
  exact hspan.symm

theorem idealOf_injective : Function.Injective idealOf := by
  intro p q hpq
  rcases p with ⟨n, d⟩
  rcases q with ⟨n', d'⟩
  have hspanEq : Ideal.span {toZ (smulZ ((n + 1 : ℕ) : ℤ) d.1)} =
      Ideal.span {toZ (smulZ ((n' + 1 : ℕ) : ℤ) d'.1)} := by
    have := congrArg Subtype.val hpq
    simpa [idealOf] using this
  have hdR : Reduced d.1 := d.2.1
  have hdR' : Reduced d'.1 := d'.2.1
  have hm : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
  have hm' : (0 : ℤ) < ((n' + 1 : ℕ) : ℤ) := by positivity
  have hredv : Reduced (smulZ ((n + 1 : ℕ) : ℤ) d.1) := Reduced_smulZ hdR hm
  have hredv' : Reduced (smulZ ((n' + 1 : ℕ) : ℤ) d'.1) := Reduced_smulZ hdR' hm'
  have hv := reduced_eq_of_span_eq hredv hredv' hspanEq
  obtain ⟨hm_eq, hd_eq⟩ := primitive_reduced_decomp_unique
    (m := n + 1) (m' := n' + 1) (d := d.1) (d' := d'.1)
    (by omega) hdR d.2.2 (by omega) hdR' d'.2.2 hv
  have hn : n = n' := by omega
  have hD : d = d' := Subtype.ext hd_eq
  simp [hn, hD]

/-- Bijection between nonzero ideals of `ℤ[φ]` and `ℕ × D` (content and primitive direction). -/
noncomputable def idealEquiv : (ℕ × D) ≃ {I : Ideal Zphi // I ≠ ⊥} :=
  Equiv.ofBijective idealOf ⟨idealOf_injective, idealOf_surjective⟩

end IdealDict
end PhiAtPhi

namespace PhiAtPhi
namespace IdealDict

open PhiAtPhi
open Zphi

/-- The norm `N(I) = |N(generator)|` of a nonzero ideal of `ℤ[φ]`. -/
noncomputable def idealNorm (I : {I : Ideal Zphi // I ≠ ⊥}) : ℕ :=
  (Nf (redGen I)).natAbs

theorem redGen_idealOf (p : ℕ × D) :
    redGen (idealOf p) = smulZ ((p.1 + 1 : ℕ) : ℤ) p.2.1 := by
  apply redGen_unique
  · have hm : (0 : ℤ) < ((p.1 + 1 : ℕ) : ℤ) := by positivity
    exact Reduced_smulZ p.2.2.1 hm
  · rfl

theorem idealNorm_idealEquiv (p : ℕ × D) :
    idealNorm (idealEquiv p) = (p.1 + 1) ^ 2 * (Nf p.2.1).natAbs := by
  have h1 : idealEquiv p = idealOf p := Equiv.ofBijective_apply idealOf _ p
  rw [h1]
  simp only [idealNorm, redGen_idealOf, Nf_smulZ, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast]

/-- The ideal-theoretic Hecke `L`-series `L_{ℤ[φ]}(s; ψ∘N) = Σ_{I≠0} ψ(N I) N(I)^{-s}`. -/
noncomputable def idealLSeries (ψ : DirichletChar) (s : ℝ) : ℝ :=
  ∑' I : {I : Ideal Zphi // I ≠ ⊥},
    ψ.toFun (idealNorm I) * ((idealNorm I : ℝ) ^ (-s))

/-- The Dedekind zeta function of `ℤ[φ]`, as a sum over nonzero ideals. -/
noncomputable def idealZeta (s : ℝ) : ℝ :=
  ∑' I : {I : Ideal Zphi // I ≠ ⊥}, ((idealNorm I : ℝ) ^ (-s))

/-- The `m`-factor of the ideal series at `s = 3`. -/
noncomputable def aTerm (ψ : DirichletChar) (n : ℕ) : ℝ :=
  ((((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * ψ.toFun ((n + 1) * (n + 1)))

/-- The primitive-direction factor of the ideal series at `s = 3`. -/
noncomputable def bTerm (ψ : DirichletChar) (d : D) : ℝ :=
  ψ.toFun (Nf d.1).natAbs * wt d.1

theorem summable_norm_aTerm (ψ : DirichletChar) :
    Summable (fun n : ℕ => ‖aTerm ψ n‖) := by
  have hpow : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) :=
    (summable_nat_add_iff (f := fun m : ℕ => ((m : ℝ) ^ (-6 : ℤ))) 1).mpr summable_pow6
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (f := fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) ?_ hpow
  intro n
  have hb : 0 ≤ (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by positivity
  rw [Real.norm_eq_abs]
  simp only [aTerm]
  rw [abs_mul, abs_of_nonneg hb]
  calc (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * |ψ.toFun ((n + 1) * (n + 1))|
      ≤ (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * 1 := mul_le_mul_of_nonneg_left (ψ.abs_le_one _) hb
    _ = (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := mul_one _

theorem summable_norm_bTerm (ψ : DirichletChar) :
    Summable (fun d : D => ‖bTerm ψ d‖) := by
  refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) (f := fun d : D => wt d.1)
    ?_ W_summable
  intro d
  have hNpos : 0 < Nf d.1 := (Cplus_of_reduced d.2.1).2.2
  have hb : 0 ≤ wt d.1 := le_of_lt (wt_pos hNpos)
  rw [Real.norm_eq_abs]
  simp only [bTerm]
  rw [abs_mul, abs_of_nonneg hb]
  calc |ψ.toFun (Nf d.1).natAbs| * wt d.1
      ≤ 1 * wt d.1 := mul_le_mul_of_nonneg_right (ψ.abs_le_one _) hb
    _ = wt d.1 := one_mul _

lemma pow_idealNorm_term (ψ : DirichletChar) (p : ℕ × D) :
    ψ.toFun ((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs) *
        ((((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs : ℕ) : ℝ) ^ (-(3 : ℝ)))
      = aTerm ψ p.1 * bTerm ψ p.2 := by
  have hNdpos : 0 < Nf p.2.1 := (Cplus_of_reduced p.2.2.1).2.2
  have hNreal : (((Nf p.2.1).natAbs : ℕ) : ℝ) = ((Nf p.2.1 : ℤ) : ℝ) := by
    calc (((Nf p.2.1).natAbs : ℕ) : ℝ) = (((Nf p.2.1).natAbs : ℤ) : ℝ) := by norm_num
      _ = ((Nf p.2.1 : ℤ) : ℝ) := by rw [Int.natAbs_of_nonneg (le_of_lt hNdpos)]
  have hψmul : ψ.toFun ((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs)
      = ψ.toFun ((p.1 + 1) * (p.1 + 1)) * ψ.toFun (Nf p.2.1).natAbs := by
    have hsq : (p.1 + 1) ^ 2 * (Nf p.2.1).natAbs
        = ((p.1 + 1) * (p.1 + 1)) * (Nf p.2.1).natAbs := by ring
    rw [hsq, ψ.map_mul]
  have hmulpow : ((((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs : ℕ) : ℝ) ^ (-(3 : ℝ)))
      = (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
          ((((Nf p.2.1).natAbs : ℕ) : ℝ) ^ (-3 : ℤ)) := by
    rw [show (-(3 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    push_cast
    rw [mul_zpow]
    congr 1
    rw [← zpow_natCast ((p.1 : ℝ) + 1) 2, ← zpow_mul]
    norm_num
  simp only [aTerm, bTerm, wt]
  rw [hψmul, hmulpow, hNreal]
  ring

/-- **Ideal-theoretic Hecke `L` dictionary at `s = 3`**:
the sum over nonzero ideals of `ℤ[φ]` equals the class-number-one principal-ideal series
`heckeA ψ · heckeB ψ` of the committed development. -/
theorem idealLSeries_eq_heckeL (ψ : DirichletChar) :
    idealLSeries ψ 3 = heckeL ψ := by
  have ht := tsum_mul_tsum_of_summable_norm (summable_norm_aTerm ψ) (summable_norm_bTerm ψ)
  unfold idealLSeries
  have h1 : (∑' I : {I : Ideal Zphi // I ≠ ⊥},
      ψ.toFun (idealNorm I) * ((idealNorm I : ℝ) ^ (-(3 : ℝ))))
      = ∑' p : ℕ × D,
          ψ.toFun ((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs) *
            ((((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs : ℕ) : ℝ) ^ (-(3 : ℝ))) := by
    rw [← Equiv.tsum_eq idealEquiv]
    exact tsum_congr (fun p => by rw [idealNorm_idealEquiv])
  rw [h1]
  simp_rw [pow_idealNorm_term]
  rw [← ht]
  rfl

end IdealDict
end PhiAtPhi

namespace PhiAtPhi
namespace IdealDict

open PhiAtPhi
open Zphi

lemma ideal_term_eq (p : ℕ × D) :
    ((((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs : ℕ) : ℝ) ^ (-(3 : ℝ)))
      = (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * wt p.2.1 := by
  have hNdpos : 0 < Nf p.2.1 := (Cplus_of_reduced p.2.2.1).2.2
  have hNreal : (((Nf p.2.1).natAbs : ℕ) : ℝ) = ((Nf p.2.1 : ℤ) : ℝ) := by
    calc (((Nf p.2.1).natAbs : ℕ) : ℝ) = (((Nf p.2.1).natAbs : ℤ) : ℝ) := by norm_num
      _ = ((Nf p.2.1 : ℤ) : ℝ) := by rw [Int.natAbs_of_nonneg (le_of_lt hNdpos)]
  have hmulpow : ((((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs : ℕ) : ℝ) ^ (-(3 : ℝ)))
      = (((p.1 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
          ((((Nf p.2.1).natAbs : ℕ) : ℝ) ^ (-3 : ℤ)) := by
    rw [show (-(3 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    push_cast
    rw [mul_zpow]
    congr 1
    rw [← zpow_natCast ((p.1 : ℝ) + 1) 2, ← zpow_mul]
    norm_num
  simp only [wt]
  rw [hmulpow, hNreal]

/-- The Dedekind zeta value `ζ_{ℤ[φ]}(3) = ζ(6) W` computed as a sum over ideals. -/
theorem idealZeta_eq_zetaOrder3 : idealZeta 3 = zetaOrder3 := by
  have hpow : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) :=
    (summable_nat_add_iff (f := fun m : ℕ => ((m : ℝ) ^ (-6 : ℤ))) 1).mpr summable_pow6
  have hf_norm : Summable (fun n : ℕ => ‖(((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ))‖) := by
    refine hpow.congr (fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hg_norm : Summable (fun d : D => ‖wt d.1‖) := by
    refine W_summable.congr (fun d => ?_)
    have hNpos : 0 < Nf d.1 := (Cplus_of_reduced d.2.1).2.2
    rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (wt_pos hNpos))]
  have ht := tsum_mul_tsum_of_summable_norm hf_norm hg_norm
  unfold idealZeta zetaOrder3
  have h1 : (∑' I : {I : Ideal Zphi // I ≠ ⊥},
      ((idealNorm I : ℝ) ^ (-(3 : ℝ))))
      = ∑' p : ℕ × D, ((((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs : ℕ) : ℝ) ^ (-(3 : ℝ))) := by
    rw [← Equiv.tsum_eq idealEquiv]
    exact tsum_congr (fun p => by rw [idealNorm_idealEquiv])
  rw [h1]
  simp_rw [ideal_term_eq]
  rw [← ht, tsum_shift_pow6]
  rfl

/-- **Theorem 7.5 (`thm:phi4`), amplitude form, with the ideal-theoretic Hecke `L`-value.** -/
theorem thm_phi4_amplitude_ideal (ψ : DirichletChar) :
    aEtaPhiValue (epsDir ψ) = 2 * idealLSeries ψ 3 / Delta := by
  rw [thm_phi4_amplitude ψ, idealLSeries_eq_heckeL ψ]

/-- **Theorem 7.5 (`thm:phi4`), normalised form, with the ideal-theoretic Hecke `L`-value.** -/
theorem thm_phi4_rho_ideal (ψ : DirichletChar) :
    rhoPhi (epsDir ψ) = idealLSeries ψ 3 / idealZeta 3 := by
  rw [thm_phi4_rho ψ, idealLSeries_eq_heckeL ψ, idealZeta_eq_zetaOrder3]

/-- **Theorem 7.5, specialization `ρ(χ_5 ∘ N_R) = 1 − 5^{-3} = 124/125`** in ideal form. -/
theorem thm_phi4_chi5_ideal :
    idealLSeries chi5Char 3 / idealZeta 3 = 124 / 125 := by
  rw [idealLSeries_eq_heckeL chi5Char, idealZeta_eq_zetaOrder3]
  have h := thm_phi4_rho chi5Char
  rw [thm_phi4_chi5] at h
  exact h.symm

theorem thm_phi4_rho_chi5_ideal :
    rhoPhi (epsDir chi5Char) = idealLSeries chi5Char 3 / idealZeta 3 :=
  thm_phi4_rho_ideal chi5Char

end IdealDict
end PhiAtPhi

namespace PhiAtPhi
namespace IdealDict

open PhiAtPhi
open Zphi

theorem emb_add (x y : Zphi) : emb (x + y) = emb x + emb y := by
  simp only [emb, Zphi.re_add, Zphi.im_add]; push_cast; ring

/-- The embedding `ℤ[φ] → ℝ`, `re + im φ ↦ re + im φ`. -/
noncomputable def toReal : Zphi →+* ℝ where
  toFun := emb
  map_one' := by simp [emb]
  map_mul' := emb_mul
  map_zero' := by simp [emb]
  map_add' := emb_add

theorem emb_eq_zero_iff (x : Zphi) : emb x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' : (x.re : ℝ) + ph * (x.im : ℝ) = 0 := by
      rw [mul_comm]; simpa [emb] using h
    obtain ⟨ha, hb⟩ := emb_ne_zero h'
    ext <;> simp [ha, hb]
  · intro h; subst h; simp [emb]

theorem emb_injective : Function.Injective emb := by
  intro x y h
  have hsub : emb (x - y) = 0 := by
    have h1 : emb (x - y) = emb x - emb y := by
      simp only [emb, Zphi.re_sub, Zphi.im_sub]; push_cast; ring
    rw [h1, h, sub_self]
  have := (emb_eq_zero_iff (x - y)).mp hsub
  exact sub_eq_zero.mp this

end IdealDict
end PhiAtPhi

namespace PhiAtPhi
namespace IdealDict

open PhiAtPhi

/-- Complex-valued ideal-theoretic Hecke `L`-series. -/
noncomputable def idealLSeriesC (ψ : DirichletCharC) (s : ℝ) : ℂ :=
  ∑' I : {I : Ideal Zphi // I ≠ ⊥},
    ψ.toFun (idealNorm I) * ((((idealNorm I : ℝ) ^ (-s)) : ℝ) : ℂ)

noncomputable def aTermC (ψ : DirichletCharC) (n : ℕ) : ℂ :=
  (((((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ) : ℝ)) : ℂ) * ψ.toFun ((n + 1) * (n + 1))

noncomputable def bTermC (ψ : DirichletCharC) (d : D) : ℂ :=
  ψ.toFun (Nf d.1).natAbs * ((wt d.1 : ℝ) : ℂ)

end IdealDict
end PhiAtPhi

namespace PhiAtPhi
namespace IdealDict

open PhiAtPhi

theorem summable_norm_aTermC (ψ : DirichletCharC) :
    Summable (fun n : ℕ => ‖aTermC ψ n‖) := by
  have hpow : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) :=
    (summable_nat_add_iff (f := fun m : ℕ => ((m : ℝ) ^ (-6 : ℤ))) 1).mpr summable_pow6
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (f := fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) ?_ hpow
  intro n
  have hb : 0 ≤ (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by positivity
  calc ‖aTermC ψ n‖
      = ‖(((((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) : ℝ) : ℂ)‖ * ‖ψ.toFun ((n + 1) * (n + 1))‖ := by
        simp [aTermC]
    _ = (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * ‖ψ.toFun ((n + 1) * (n + 1))‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    _ ≤ (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left (ψ.norm_le_one _) hb
    _ = (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := mul_one _

theorem summable_norm_bTermC (ψ : DirichletCharC) :
    Summable (fun d : D => ‖bTermC ψ d‖) := by
  refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) (f := fun d : D => wt d.1)
    ?_ W_summable
  intro d
  have hNpos : 0 < Nf d.1 := (Cplus_of_reduced d.2.1).2.2
  have hb : 0 ≤ wt d.1 := le_of_lt (wt_pos hNpos)
  calc ‖bTermC ψ d‖
      = ‖ψ.toFun (Nf d.1).natAbs‖ * ‖((wt d.1 : ℝ) : ℂ)‖ := by
        simp [bTermC]
    _ = ‖ψ.toFun (Nf d.1).natAbs‖ * wt d.1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    _ ≤ 1 * wt d.1 := mul_le_mul_of_nonneg_right (ψ.norm_le_one _) hb
    _ = wt d.1 := one_mul _

lemma pow_idealNorm_term_C (ψ : DirichletCharC) (p : ℕ × D) :
    ψ.toFun ((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs) *
        (((((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs : ℕ) : ℝ) ^ (-(3 : ℝ)) : ℝ) : ℂ)
      = aTermC ψ p.1 * bTermC ψ p.2 := by
  have hψmul : ψ.toFun ((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs)
      = ψ.toFun ((p.1 + 1) * (p.1 + 1)) * ψ.toFun (Nf p.2.1).natAbs := by
    have hsq : (p.1 + 1) ^ 2 * (Nf p.2.1).natAbs
        = ((p.1 + 1) * (p.1 + 1)) * (Nf p.2.1).natAbs := by ring
    rw [hsq, ψ.map_mul]
  have hreal := ideal_term_eq p
  simp only [aTermC, bTermC]
  rw [hψmul, hreal]
  push_cast
  ring

/-- **Complex ideal-theoretic Hecke `L` dictionary at `s = 3`.** -/
theorem idealLSeriesC_eq_heckeL_C (ψ : DirichletCharC) :
    idealLSeriesC ψ 3 = heckeL_C ψ := by
  have ht := tsum_mul_tsum_of_summable_norm (summable_norm_aTermC ψ) (summable_norm_bTermC ψ)
  unfold idealLSeriesC
  have h1 : (∑' I : {I : Ideal Zphi // I ≠ ⊥},
      ψ.toFun (idealNorm I) * ((((idealNorm I : ℝ) ^ (-(3 : ℝ)) : ℝ) : ℂ)))
      = ∑' p : ℕ × D,
          ψ.toFun ((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs) *
            (((((p.1 + 1) ^ 2 * (Nf p.2.1).natAbs : ℕ) : ℝ) ^ (-(3 : ℝ)) : ℝ) : ℂ) := by
    rw [← Equiv.tsum_eq idealEquiv]
    exact tsum_congr (fun p => by rw [idealNorm_idealEquiv])
  rw [h1]
  simp_rw [pow_idealNorm_term_C]
  rw [← ht]
  rfl

theorem thm_phi4_amplitude_complex_ideal (ψ : DirichletCharC) :
    aEtaPhiValueC (epsDirC ψ) = 2 * idealLSeriesC ψ 3 / (Delta : ℂ) := by
  rw [thm_phi4_amplitude_complex ψ, idealLSeriesC_eq_heckeL_C ψ]

theorem thm_phi4_rho_complex_ideal (ψ : DirichletCharC) :
    rhoPhiC (epsDirC ψ) = idealLSeriesC ψ 3 / zetaOrder3C := by
  rw [thm_phi4_rho_complex ψ, idealLSeriesC_eq_heckeL_C ψ]

theorem thm_phi4_chi5_complex_ideal :
    idealLSeriesC chi5CharC 3 / zetaOrder3C = 124 / 125 := by
  rw [idealLSeriesC_eq_heckeL_C chi5CharC]
  have h := thm_phi4_rho_complex chi5CharC
  rw [thm_phi4_chi5_complex] at h
  exact h.symm

end IdealDict
end PhiAtPhi


/-! ## Audit of the new ideal-theoretic Hecke dictionary theorems -/

#print axioms PhiAtPhi.IdealDict.euclidean_div
#print axioms PhiAtPhi.IdealDict.ideal_eq_span_of_ne_bot
#print axioms PhiAtPhi.IdealDict.exists_reduced_span
#print axioms PhiAtPhi.IdealDict.reduced_eq_of_span_eq
#print axioms PhiAtPhi.IdealDict.idealNorm_idealEquiv
#print axioms PhiAtPhi.IdealDict.idealLSeries_eq_heckeL
#print axioms PhiAtPhi.IdealDict.idealZeta_eq_zetaOrder3
#print axioms PhiAtPhi.IdealDict.thm_phi4_amplitude_ideal
#print axioms PhiAtPhi.IdealDict.thm_phi4_rho_ideal
#print axioms PhiAtPhi.IdealDict.thm_phi4_chi5_ideal
#print axioms PhiAtPhi.IdealDict.thm_phi4_rho_chi5_ideal
#print axioms PhiAtPhi.IdealDict.idealLSeriesC_eq_heckeL_C
#print axioms PhiAtPhi.IdealDict.thm_phi4_amplitude_complex_ideal
#print axioms PhiAtPhi.IdealDict.thm_phi4_rho_complex_ideal
#print axioms PhiAtPhi.IdealDict.thm_phi4_chi5_complex_ideal
#print axioms PhiAtPhi.IdealDict.Zphi.isUnit_iff_normZ
#print axioms PhiAtPhi.IdealDict.emb_injective
