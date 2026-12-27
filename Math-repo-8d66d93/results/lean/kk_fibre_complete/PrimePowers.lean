import Core
import HenselA

open Classical
open Filter Real
open scoped Topology
namespace FibreGlue
open Fibre GoldenStep5 GoldenAmplitude

/-- `ρ(5) = 1`: the unique root of `X² - X - 1` mod 5 is `3`. -/
theorem rho_five : Fibre.rho 5 = 1 := by
  rw [← Fibre.rho_eq_rhoZ 5 (by norm_num)]
  have heq : Fibre.VSet 5 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨3, by norm_num⟩
      left_inv := fun x => by
        apply Subtype.ext
        obtain ⟨h0, h1, h2⟩ := x.2
        interval_cases x.1 <;> norm_num at h2
        rfl
      right_inv := fun u => by cases u; rfl }
  rw [Nat.card_congr heq]
  simp

/-- `ρ(5^a) = 0` for `a ≥ 2`: a root mod 25 would force `25 ∣ 5`. -/
theorem rho_five_pow_zero (a : ℕ) (ha : 2 ≤ a) : Fibre.rho (5 ^ a) = 0 := by
  have h5a1 : 1 ≤ 5 ^ a := Nat.one_le_pow a 5 (by norm_num)
  rw [← Fibre.rho_eq_rhoZ (5 ^ a) h5a1]
  haveI : IsEmpty (Fibre.VSet (5 ^ a)) :=
    ⟨fun x => by
      obtain ⟨hx0, hx1, hdiv⟩ := x.2
      have hdiv' : ((5 : ℤ) ^ a) ∣ x.1 ^ 2 - x.1 - 1 := by
        simpa using hdiv
      have h25 : (25 : ℤ) ∣ x.1 ^ 2 - x.1 - 1 := by
        have h2 : (5 : ℤ) ^ 2 ∣ (5 : ℤ) ^ a := pow_dvd_pow (5 : ℤ) ha
        have := dvd_trans h2 hdiv'
        simpa using this
      let w : ℤ := 2 * x.1 - 1
      have hw : w ^ 2 - 5 = 4 * (x.1 ^ 2 - x.1 - 1) := by
        dsimp [w]; ring
      have h25w : (25 : ℤ) ∣ w ^ 2 - 5 := by
        rw [hw]
        exact dvd_mul_of_dvd_right h25 4
      have h5f : (5 : ℤ) ∣ x.1 ^ 2 - x.1 - 1 :=
        dvd_trans (by norm_num) h25
      have h5w2 : (5 : ℤ) ∣ w ^ 2 := by
        have hw' : w ^ 2 = 5 + 4 * (x.1 ^ 2 - x.1 - 1) := by dsimp [w]; ring
        rw [hw']
        exact dvd_add (dvd_refl 5) (dvd_mul_of_dvd_right h5f 4)
      have h5w : (5 : ℤ) ∣ w := by
        have hpZ : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
        rcases hpZ.dvd_mul.mp (by simpa [sq] using h5w2) with h | h
        · exact h
        · exact h
      have h25w2 : (25 : ℤ) ∣ w ^ 2 := by
        have := mul_dvd_mul h5w h5w
        simpa [sq] using this
      have h255 : (25 : ℤ) ∣ 5 := by
        have := dvd_sub h25w2 h25w
        simpa using this
      norm_num at h255⟩
  simp

/-- The local prime-power values `(1a)-(1d)` of the task, obtained from the
arithmetic lemmas of the swarm (`rho_prime_eq`, `rho_two`, `rho_pow_eq`,
`rho_five`, `rho_five_pow_zero`). -/
theorem primePowerValues_proved : FibreGlue.PrimePowerValues := by
  refine ⟨?_, rho_five, ?_, ?_, ?_⟩
  · intro a ha
    rw [Fibre.rho_pow_eq 2 Nat.prime_two (by norm_num) a ha, Fibre.rho_two]
  · intro a ha
    exact rho_five_pow_zero a ha
  · intro p hp hp2 hp5
    haveI : Fact p.Prime := ⟨hp⟩
    exact Fibre.rho_prime_eq p hp2 hp5
  · intro p hp hp2 hp5 a ha
    exact Fibre.rho_pow_eq p hp hp5 a ha

/-- **The fibre identity (12.6), unconditional.** -/
theorem fibreIdentity_unconditional : GoldenAmplitude.FibreIdentity :=
  fibreIdentity_of_primePowerValues primePowerValues_proved

/-- The square-divisor core, unconditional. -/
theorem squareDivCore_unconditional : FibreGlue.SquareDivCore :=
  squareDivCore_of_primePowerValues primePowerValues_proved

end FibreGlue
