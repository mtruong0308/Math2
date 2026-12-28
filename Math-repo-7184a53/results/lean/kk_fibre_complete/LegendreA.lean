import AmplitudePhi
import Arith
open PhiOrbit

namespace Fibre

instance factPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem legendreSym_five_eq_chi5 (p : ℕ) [Fact p.Prime] :
    legendreSym 5 p = GoldenStep5.chi5 p := by
  rw [legendreSym.mod, GoldenStep5.chi5_eq_chi5_mod]
  have hp5 : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases h : p % 5
  · have h' : ((p : ℤ) % ((5:ℕ) : ℤ)) = 0 := by omega
    rw [legendreSym.mod]
    rw [h']
    decide
  · have h' : ((p : ℤ) % ((5:ℕ) : ℤ)) = 1 := by omega
    rw [legendreSym.mod]
    rw [h']
    decide
  · have h' : ((p : ℤ) % ((5:ℕ) : ℤ)) = 2 := by omega
    rw [legendreSym.mod]
    rw [h']
    decide
  · have h' : ((p : ℤ) % ((5:ℕ) : ℤ)) = 3 := by omega
    rw [legendreSym.mod]
    rw [h']
    decide
  · have h' : ((p : ℤ) % ((5:ℕ) : ℤ)) = 4 := by omega
    rw [legendreSym.mod]
    rw [h']
    decide

theorem two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hp : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have h1 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp
  have h2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  omega

theorem legendreSym_eq_chi5 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p 5 = GoldenStep5.chi5 p := by
  rw [← legendreSym_five_eq_chi5 p]
  exact legendreSym.quadratic_reciprocity_one_mod_four (by norm_num) hp2

/-- For odd prime `p`, roots of `X² - X - 1` in `ZMod p` correspond to square roots of `5`. -/
def rootEquivSq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    {v : ZMod p // v ^ 2 - v - 1 = 0} ≃ {w : ZMod p // w ^ 2 = (5 : ZMod p)} := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  refine
    { toFun := fun v => ⟨2 * v.1 - 1, ?_⟩
      invFun := fun w => ⟨(w.1 + 1) * (2 : ZMod p)⁻¹, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hv := v.2
    have h : (2 * v.1 - 1) ^ 2 - 5 = 4 * (v.1 ^ 2 - v.1 - 1) := by ring
    rw [hv] at h
    linear_combination h
  · have hw := w.2
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have key : (4 : ZMod p) * (((w.1 + 1) * (2 : ZMod p)⁻¹) ^ 2
        - (w.1 + 1) * (2 : ZMod p)⁻¹ - 1) = w.1 ^ 2 - 5 := by
      field_simp
      ring
    rw [hw, sub_self] at key
    exact (mul_eq_zero.mp key).resolve_left h4
  · intro v
    apply Subtype.ext
    field_simp
    ring
  · intro w
    apply Subtype.ext
    field_simp
    ring

theorem rho_prime_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (rho p : ℤ) = 1 + GoldenStep5.chi5 p := by
  classical
  haveI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hcard : Nat.card {v : ZMod p // v ^ 2 - v - 1 = 0}
      = Nat.card {w : ZMod p // w ^ 2 = (5 : ZMod p)} :=
    Nat.card_congr (rootEquivSq p hp2)
  rw [rho, hcard]
  have h1 : ((Nat.card {w : ZMod p // w ^ 2 = (5 : ZMod p)} : ℕ) : ℤ)
      = (({x : ZMod p | x ^ 2 = (5 : ZMod p)}.toFinset.card : ℕ) : ℤ) := by
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp
  rw [h1]
  have h2 : (({x : ZMod p | x ^ 2 = (5 : ZMod p)}.toFinset.card : ℕ) : ℤ)
      = legendreSym p (5 : ℤ) + 1 := by
    simpa using legendreSym.card_sqrts p hp2 (5 : ℤ)
  rw [h2]
  have h3 := legendreSym_eq_chi5 p hp2
  omega

theorem rho_two : rho 2 = 0 := by
  classical
  haveI : NeZero (2:ℕ) := ⟨by omega⟩
  rw [rho, Finite.card_eq_zero_iff]
  refine ⟨fun v => ?_⟩
  obtain ⟨x, hx⟩ := v
  fin_cases x <;> exact absurd hx (by decide)

end Fibre
