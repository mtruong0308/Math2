import Arith
import AmplitudePhi

open PhiOrbit

namespace FibreLocal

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

end FibreLocal
