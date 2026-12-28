/-
  ==============================================================================
  B03_30_Roots.lean

  Swarm smy6knuxp, member m1 (direction d3).

  Self-contained Lean 4 formalization (import Mathlib only) of the finite
  root-of-unity sum identity in paper B03-30 Theorem 5.2:

    For a primitive m-th root of unity ω (m ≥ 1),
      C_0 := m^{-2} ∑_{a=1}^m ∑_{b=1}^m ω^{a b} = 1/m.

  This is the algebraic half of Theorem 5.2 (the C_0 computation); the
  Gamma/Hurwitz/Mellin asymptotic expansion in the same theorem is analytic
  and is not formalized here.
  ==============================================================================
-/
import Mathlib
set_option maxHeartbeats 800000

namespace B0330

open Finset

/-- `C0` of Theorem 5.2: `m^{-2} ∑_{a,b=1}^m ω^{ab}`. -/
noncomputable def C0 (m : ℕ) (ω : ℂ) : ℂ :=
  ((m : ℂ) ^ 2)⁻¹ * ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m, ω ^ (a * b)

lemma geom_sum_Icc_mul (z : ℂ) (m : ℕ) (hm : 0 < m) :
    (z - 1) * (∑ a ∈ Finset.Icc 1 m, z ^ a) = z ^ (m + 1) - z := by
  induction m with
  | zero => omega
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
        ring
      · have hstep : ∑ a ∈ Finset.Icc 1 (n + 1), z ^ a
            = (∑ a ∈ Finset.Icc 1 n, z ^ a) + z ^ (n + 1) := by
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        rw [hstep, mul_add, ih hn]
        ring

lemma sum_Icc_pow_eq_zero (z : ℂ) (m : ℕ) (hm : 0 < m) (hz1 : z ≠ 1) (hzm : z ^ m = 1) :
    ∑ a ∈ Finset.Icc 1 m, z ^ a = 0 := by
  have h := geom_sum_Icc_mul z m hm
  rw [pow_succ, hzm] at h
  have h0 : (z - 1) * (∑ a ∈ Finset.Icc 1 m, z ^ a) = 0 := by
    rw [h]
    ring
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hz1)

lemma sum_Icc_pow_eq_card (z : ℂ) (m : ℕ) (hz : z = 1) :
    ∑ a ∈ Finset.Icc 1 m, z ^ a = (m : ℂ) := by
  subst hz
  simp

lemma inner_sum_primitive (m : ℕ) (hm : 0 < m) (ω : ℂ) (hω : IsPrimitiveRoot ω m)
    (b : ℕ) (hb1 : 1 ≤ b) (hb2 : b ≤ m) :
    ∑ a ∈ Finset.Icc 1 m, ω ^ (a * b) = if b = m then (m : ℂ) else 0 := by
  have hrew : ∀ a : ℕ, ω ^ (a * b) = (ω ^ b) ^ a := by
    intro a
    rw [mul_comm a b, ← pow_mul]
  simp_rw [hrew]
  by_cases hb : b = m
  · subst hb
    rw [if_pos rfl]
    have hz : ω ^ b = 1 := hω.pow_eq_one
    simp_rw [hz]
    simp
  · rw [if_neg hb]
    apply sum_Icc_pow_eq_zero
    · omega
    · intro hz
      have hdvd : m ∣ b := (hω.pow_eq_one_iff_dvd b).mp hz
      have hpos : 0 < b := by omega
      have hmb : m ≤ b := Nat.le_of_dvd hpos hdvd
      omega
    · rw [← pow_mul, mul_comm b m]
      have : ω ^ (m * b) = (ω ^ m) ^ b := by rw [pow_mul]
      rw [this, hω.pow_eq_one]
      simp

theorem theorem_5_2_C0 (m : ℕ) (hm : 0 < m) (ω : ℂ) (hω : IsPrimitiveRoot ω m) :
    C0 m ω = (m : ℂ)⁻¹ := by
  unfold C0
  rw [Finset.sum_comm]
  have hinner : ∀ b ∈ Finset.Icc 1 m,
      ∑ a ∈ Finset.Icc 1 m, ω ^ (a * b) = if b = m then (m : ℂ) else 0 := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    exact inner_sum_primitive m hm ω hω b hb.1 hb.2
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_ite_eq']
  have hm_mem : m ∈ Finset.Icc 1 m := by
    rw [Finset.mem_Icc]
    omega
  rw [if_pos hm_mem]
  have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  field_simp [hmne]

end B0330

/-! ## Axiom audit -/
#print axioms B0330.theorem_5_2_C0
#print axioms B0330.inner_sum_primitive
