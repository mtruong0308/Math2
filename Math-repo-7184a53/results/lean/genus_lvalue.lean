/-
  Paper R (rapidity), Theorem 13.5 (`thm:allquad`): the character-theoretic layer.

  The printed theorem computes the amplitude `a_eta(r)` at a real quadratic irrational
  `r` as a unit-orbit sum (the `sigma`/`M`-orbit action is a separate deliverable),
  and identifies that orbit sum -- where the class characters are *genus* characters
  -- with a Dirichlet `L`-value at `3`.  Two arithmetic facts carry that
  identification and neither needs the orbit action:

  * the orbit sum, regrouped by ideal class, is the Dirichlet series of a
    divisor-counting function twisted by a quadratic character; its coefficients
    are nonnegative integers (`zetaMul_nonneg` below, quoted from Mathlib) and its
    Dirichlet series factorises as `zeta(s) * L(s, chi)`;
  * genus characters are the characters of an elementary abelian 2-group: they take
    only the values `+-1`, they are real, and they are *orthogonal*, so the average
    of the `chi`-twisted class sums is the weight of the identity class and the
    individual class weights are recovered by the inversion formula.

  This file formalises exactly that.  What it does *not* do is identify the orbit sum
  of primitive pairs with the divisor sum: that step needs the dictionary
  "elements up to units <-> ideals" for a real quadratic order, which Mathlib does not
  have (see `REPORT.md` for the greps).  So this is a formalisation of the
  character/`L`-value core of 13.5, not of the printed asymptotic statement.
-/
import Mathlib

/-!
# The genus-character layer of the amplitude at a quadratic irrational

## Contents

1. `mulChar_apply_eq_one_or_neg_one`, `star_mulChar_apply` : on a group of exponent
   `2` every multiplicative character into `ℂ` is a sign, and is real.
2. `sum_mulChar_apply_eq_zero`, `sum_mulChar_apply_eq_card` : the orthogonality
   relations for a finite abelian group.
3. `genus_average`, `genus_inversion` : the average of the genus-character weighted
   class sums is the identity class; the class weights are recovered from them.
4. `zetaMul_apply`, `zetaMul_prime_pow`, `zetaMul_prime_pow_of_quadratic` : the
   twisted divisor count and its local Euler factors.
5. `LSeries_zetaMul`, `LFunction_three_eq` : the `L`-value identity
   `zeta(3) * L(3,chi) = sum_n (sum_{d|n} chi(d)) / n^3`.
-/

namespace GenusLValue

open scoped LSeries.notation ArithmeticFunction.zeta ComplexOrder
open ArithmeticFunction (zeta)

/-! ### 1. Characters of a genus group are signs -/

section GenusGroup

variable {G : Type*} [CommGroup G]

/-- **Every character of a group of exponent two is a sign.**  This is what lets a
genus character be evaluated as `+-1` on a class. -/
theorem mulChar_apply_eq_one_or_neg_one {x : G} (hx : x * x = 1) (χ : MulChar G ℂ) :
    χ x = 1 ∨ χ x = -1 := by
  have h : χ x * χ x = 1 := by
    rw [← map_mul, hx, map_one]
  exact mul_self_eq_one_iff.mp h

/-- **Genus characters are real**: on a group of exponent two, `χ x` is fixed by
complex conjugation, so a `χ`-weighted class sum of real weights is real. -/
theorem star_mulChar_apply {x : G} (hx : x * x = 1) (χ : MulChar G ℂ) :
    star (χ x) = χ x := by
  rcases mulChar_apply_eq_one_or_neg_one hx χ with h | h <;> simp [h]

end GenusGroup

section Orthogonality

variable {G : Type*} [CommGroup G] [Fintype G]

noncomputable local instance : Fintype (MulChar G ℂ) := Fintype.ofFinite _

open Classical in
/-- **Orthogonality, off the identity**: the character sum over a nontrivial element
vanishes.  (The proof is the standard twist: averaging a nontrivial character.) -/
theorem sum_mulChar_apply_eq_zero {x : G} (hx : x ≠ 1) :
    ∑ χ : MulChar G ℂ, χ x = 0 := by
  obtain ⟨χ₀, hχ₀⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
  have hbij : (∑ χ : MulChar G ℂ, (χ₀ * χ) x) = ∑ χ : MulChar G ℂ, χ x :=
    Equiv.sum_comp (Equiv.mulLeft χ₀) (fun χ : MulChar G ℂ => χ x)
  simp only [MulChar.mul_apply] at hbij
  have h : χ₀ x * (∑ χ : MulChar G ℂ, χ x) = ∑ χ : MulChar G ℂ, χ x := by
    rw [Finset.mul_sum]
    exact hbij
  have hzero : (χ₀ x - 1) * (∑ χ : MulChar G ℂ, χ x) = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  rcases mul_eq_zero.mp hzero with h' | h'
  · exact absurd (by linear_combination h' : χ₀ x = 1) hχ₀
  · exact h'

open Classical in
/-- **Orthogonality at the identity**: the character sum over the identity is the
number of characters of the genus group. -/
theorem sum_mulChar_apply_eq_card :
    ∑ χ : MulChar G ℂ, χ 1 = (Fintype.card (MulChar G ℂ) : ℂ) := by
  simp

end Orthogonality

/-! ### 2. The genus inversion: class sums in terms of genus characters

The paper regroups its unit-orbit sum by ideal class and then by genus character.  The
two identities below are that regrouping: `genus_average` says the average of the
`chi`-weighted class sums is the identity-class weight (so the trivial class is what the
*total* sum sees), and `genus_inversion` says the individual class weights are recovered
from the collection of `chi`-weighted sums, using that every class is its own inverse. -/

variable {G : Type*} [CommGroup G] [Fintype G]

noncomputable local instance : Fintype (MulChar G ℂ) := Fintype.ofFinite _

open Classical in
/-- **The average of the genus-character weighted sums is the identity class.** -/
theorem genus_average (w : G → ℂ) :
    ∑ χ : MulChar G ℂ, ∑ C : G, χ C * w C = (Fintype.card (MulChar G ℂ) : ℂ) * w 1 := by
  rw [Finset.sum_comm]
  have hstep : ∀ C : G, (∑ χ : MulChar G ℂ, χ C * w C) = (∑ χ : MulChar G ℂ, χ C) * w C :=
    fun C => (Finset.sum_mul ..).symm
  simp only [hstep]
  rw [Finset.sum_eq_single (a := (1 : G))]
  · rw [sum_mulChar_apply_eq_card]
  · intro C _ hC
    rw [sum_mulChar_apply_eq_zero hC, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (1 : G)) h

open Classical in
/-- **Inversion, without an exponent-two hypothesis**: the `chi`-weighted genus sums
recover the class weight at `C⁻¹`. -/
theorem genus_inversion_inv (w : G → ℂ) (C : G) :
    ∑ χ : MulChar G ℂ, χ C * (∑ D : G, χ D * w D)
      = (Fintype.card (MulChar G ℂ) : ℂ) * w C⁻¹ := by
  have hstep : ∀ χ : MulChar G ℂ, χ C * (∑ D : G, χ D * w D)
      = ∑ D : G, χ (C * D) * w D := by
    intro χ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [map_mul]
    ring
  simp only [hstep]
  rw [Finset.sum_comm]
  have hstep2 : ∀ D : G, (∑ χ : MulChar G ℂ, χ (C * D) * w D)
      = (∑ χ : MulChar G ℂ, χ (C * D)) * w D := fun D => (Finset.sum_mul ..).symm
  simp only [hstep2]
  rw [Finset.sum_eq_single (a := C⁻¹)]
  · rw [mul_inv_cancel, sum_mulChar_apply_eq_card]
  · intro D _ hD
    have hne : C * D ≠ 1 := by
      intro h
      exact hD (inv_eq_of_mul_eq_one_right h).symm
    rw [sum_mulChar_apply_eq_zero hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ C⁻¹) h

open Classical in
/-- **The genus inversion on a genus group**: on a group of exponent two (every class of
a genus group is its own inverse) the class weights are recovered directly. -/
theorem genus_inversion (hG : ∀ x : G, x * x = 1) (w : G → ℂ) (C : G) :
    ∑ χ : MulChar G ℂ, χ C * (∑ D : G, χ D * w D)
      = (Fintype.card (MulChar G ℂ) : ℂ) * w C := by
  rw [genus_inversion_inv w C, inv_eq_of_mul_eq_one_right (hG C)]

open Classical in
/-- **The `χ`-weighted class sums are real.**  A genus character is a sign, so with real
class weights the twisted sums are real numbers -- which is what lets them be compared and
bounded, as the paper does with `P⁺_D` and `P⁻_D`. -/
theorem star_classSum_eq (hG : ∀ x : G, x * x = 1) (w : G → ℝ) (χ : MulChar G ℂ) :
    star (∑ C : G, χ C * (w C : ℂ)) = ∑ C : G, χ C * (w C : ℂ) := by
  rw [star_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [star_mul, star_mulChar_apply (hG C)]
  simp [mul_comm]

open Classical in
/-- **The genus number.**  A finite abelian group and its group of characters into `ℂ`
have the same cardinality, so a genus group with `2^t` classes has `2^t` genus
characters (the classical genus number). -/
theorem card_mulChar : Nat.card (MulChar G ℂ) = Nat.card G := by
  rw [MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity G ℂ]
  refine le_antisymm ?_ ?_
  · exact Nat.card_le_card_of_injective _ (fun a b h => Units.ext h)
  · refine Nat.card_le_card_of_injective
      (fun g : G => (⟨g, g⁻¹, mul_inv_cancel g, inv_mul_cancel g⟩ : Gˣ)) ?_
    intro a b h
    simpa using congrArg (fun u : Gˣ => (u : G)) h

open Classical in
/-- **The genus number is `2^t`.**  For an elementary abelian 2-group of rank `t` -- the
shape of a genus group -- there are exactly `2^t` characters, i.e. `2^t` genus characters
in the decomposition of the orbit sum. -/
theorem card_mulChar_two_pow (t : ℕ) :
    Fintype.card (MulChar (Multiplicative (Fin t → ZMod 2)) ℂ) = 2 ^ t := by
  rw [← Nat.card_eq_fintype_card, card_mulChar, Nat.card_eq_fintype_card]
  simp

/-! ### 3. The twisted divisor count and its local Euler factors

The orbit sum of 13.5, regrouped by ideal class, is the Dirichlet series of the
*twisted divisor count* `n ↦ ∑_{d | n} χ d`: an ideal of norm `n` corresponds to a
divisor `d` of `n` carrying the genus character `χ d = ±1`.  Mathlib already has this
object as `DirichletCharacter.zetaMul`; what is added here is the divisor-sum form, the
explicit local factor at a prime power (the genus-twisted analogue of `σ(p^k)`), and the
`L`-value identity at `s = 3`. -/

section DirichletCharacter

open Classical in
/-- **The orbit sum in divisor-counting form.** -/
theorem zetaMul_apply {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    χ.zetaMul n = ∑ i ∈ n.divisors, χ i := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp hi
  have hi0 : i ≠ 0 := by rintro rfl; exact hne (Nat.zero_dvd.mp hdvd)
  exact (DirichletCharacter.apply_eq_toArithmeticFunction_apply (R := ℂ) χ hi0).symm

/-- **The local factor at a prime power**: only the powers `χ p ^ i` occur. -/
theorem zetaMul_prime_pow {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : χ.zetaMul (p ^ k) = ∑ i ∈ Finset.range (k + 1), (χ p) ^ i := by
  rw [zetaMul_apply, Nat.sum_divisors_prime_pow (α := ℂ) hp (f := fun i => χ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, map_pow]

/-- **The genus local factor.**  For a quadratic (genus) character the local factor at
`p ^ k` is `k + 1` at a split prime, `1` at a ramified prime, and `1` or `0` at an inert
prime according to the parity of `k` -- the genus-twisted `σ(p^k)` of the paper's
Step 5.  In particular it is never negative. -/
theorem zetaMul_prime_pow_of_quadratic {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ : χ ^ 2 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    χ.zetaMul (p ^ k) = if χ p = 1 then (k + 1 : ℂ) else if χ p = 0 then 1
      else (if Even k then 1 else 0) := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h
  · rw [zetaMul_prime_pow χ hp, h]
    rw [Finset.sum_eq_single (0 : ℕ)]
    · simp
    · intro b _ hb
      exact zero_pow hb
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
  · rw [zetaMul_prime_pow χ hp, h]
    simp
  · rw [zetaMul_prime_pow χ hp, h]
    rw [if_neg (by norm_num : (-1 : ℂ) ≠ 1)]
    rw [if_neg (by norm_num : (-1 : ℂ) ≠ 0)]
    rw [neg_one_geom_sum]
    by_cases hk : Even k
    · have h1 : ¬ Even (k + 1) := fun h => (Nat.even_add_one.mp h) hk
      simp [hk, h1]
    · have h1 : Even (k + 1) := Nat.even_add_one.mpr hk
      simp [hk, h1]

/-- **The count is a count**: for a quadratic character the twisted divisor count takes
nonnegative real values (quoted from Mathlib's `DirichletCharacter.zetaMul_nonneg`). -/
theorem zetaMul_nonneg {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) (n : ℕ) :
    0 ≤ χ.zetaMul n :=
  DirichletCharacter.zetaMul_nonneg hχ n

open Classical in
/-- **`ζ(3) · L(3,χ)` is the orbit sum.**  The `L`-series of the twisted divisor count
factorises: `∑_n (∑_{d | n} χ d) n^{-s} = ζ(s) L(s, χ)` for `re s > 1`, i.e. the orbit
sum of 13.5 *is* the Dirichlet `L`-value at `3`. -/
theorem LSeries_zetaMul {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    L ↗(χ.zetaMul) s = L ↗χ s * riemannZeta s := by
  have hζ : LSeriesSummable (fun n => (ζ : ArithmeticFunction ℂ) n) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have hχ : LSeriesSummable (fun n => toArithmeticFunction (χ ·) n) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    have : toArithmeticFunction (χ ·) n = χ n :=
      (DirichletCharacter.apply_eq_toArithmeticFunction_apply (R := ℂ) χ hn).symm
    rw [this]
    exact χ.norm_le_one n
  have h := ArithmeticFunction.LSeries_mul' (f := ζ) (g := toArithmeticFunction (χ ·)) hζ hχ
  simp only [DirichletCharacter.zetaMul]
  rw [h]
  simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
  rw [LSeries_congr (f := fun n => toArithmeticFunction (χ ·) n)
    (g := fun n => χ n)
    (fun hn => (DirichletCharacter.apply_eq_toArithmeticFunction_apply (R := ℂ) χ hn).symm) s]
  ring

/-- **The `s = 3` form**, the shape in which the paper uses the identity. -/
theorem LSeries_zetaMul_three {N : ℕ} (χ : DirichletCharacter ℂ N) :
    L ↗(χ.zetaMul) 3 = L ↗χ 3 * riemannZeta 3 :=
  LSeries_zetaMul χ (by norm_num)

open Classical in
/-- **The paper's notation**: `ζ(3) · L(3, χ)` (Mathlib's `DirichletCharacter.LFunction`) is the
orbit sum `∑_n (∑_{d | n} χ d) n^{-3}`, i.e. `L(3,χ)` times `ζ(3)`. -/
theorem LFunction_three_mul {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    riemannZeta 3 * χ.LFunction 3 = L ↗(χ.zetaMul) 3 := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ (s := (3 : ℂ)) (by norm_num),
    LSeries_zetaMul_three]
  ring

end DirichletCharacter

/-! ### 4. Positivity: the orbit sum and the `L`-value are positive reals

The amplitude `a_eta(r)` of 13.5 is `2 zeta(6) (…)` times a sum over orbits of
nonnegative weights, so it is positive; the formal content of that positivity is that
the `L`-value is a positive real number, which is what this section records. -/

section Positivity

open Classical in
/-- The twisted divisor count grows at most linearly (`#divisors ≤ n`), so its
`L`-series converges absolutely to the right of `s = 2`. -/
theorem zetaMul_abscissaOfAbsConv_le {N : ℕ} (χ : DirichletCharacter ℂ N) :
    LSeries.abscissaOfAbsConv (fun n => χ.zetaMul n) ≤ 2 := by
  have h := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow
    (f := fun n => χ.zetaMul n) (x := 1) ⟨1, fun n _ => ?_⟩
  · simpa [one_add_one_eq_two] using h
  rw [one_mul, Real.rpow_one]
  calc ‖χ.zetaMul n‖ = ‖∑ i ∈ n.divisors, χ i‖ := by rw [zetaMul_apply]
    _ ≤ ∑ i ∈ n.divisors, ‖χ i‖ := norm_sum_le ..
    _ ≤ ∑ i ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum fun i _ => χ.norm_le_one i
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by exact_mod_cast Nat.card_divisors_le_self n

open Classical in
/-- **The orbit sum is a positive real.**  `zeta(3) L(3,χ) = ∑_n (∑_{d|n} χ d) n^{-3}`
with every coefficient nonnegative and first coefficient `1`. -/
theorem LSeries_zetaMul_pos {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) :
    0 < L ↗(χ.zetaMul) ((3 : ℝ) : ℂ) := by
  refine LSeries.positive (a := fun n => χ.zetaMul n) (fun n => zetaMul_nonneg hχ n) ?_ ?_
  · rw [zetaMul_apply, Nat.divisors_one, Finset.sum_singleton, Nat.cast_one]
    simp
  · refine lt_of_le_of_lt (zetaMul_abscissaOfAbsConv_le χ) ?_
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
    norm_num

/-- **`ζ(3)` is a positive real** (the `χ = 1` case of the same statement). -/
theorem riemannZeta_three_pos : 0 < riemannZeta ((3 : ℝ) : ℂ) := by
  rw [← LSeries_one_eq_riemannZeta (s := ((3 : ℝ) : ℂ)) (by norm_num)]
  refine LSeries.positive (a := (1 : ℕ → ℂ)) (fun n => ?_) ?_ ?_
  · simp
  · simp
  · refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_le_const (f := (1 : ℕ → ℂ))
      ⟨1, fun n _ => by simp⟩) ?_
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
    norm_num

/-- A complex number with vanishing imaginary part is the coercion of its real part. -/
theorem eq_ofReal_re {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using h

open Classical in
/-- **`L(3, χ)` is a positive real** for a genus character `χ`: divide the positive orbit
sum by the positive number `ζ(3)`. -/
theorem LSeries_three_pos {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) :
    ∃ r : ℝ, 0 < r ∧ L ↗χ ((3 : ℝ) : ℂ) = (r : ℂ) := by
  have hpos := LSeries_zetaMul_pos hχ
  have hζpos := riemannZeta_three_pos
  obtain ⟨hre, him⟩ := Complex.lt_def.mp hpos
  obtain ⟨hζre, hζim⟩ := Complex.lt_def.mp hζpos
  have hlL : L ↗(χ.zetaMul) ((3 : ℝ) : ℂ)
      = ((L ↗(χ.zetaMul) ((3 : ℝ) : ℂ)).re : ℂ) := eq_ofReal_re him.symm
  have hzr : riemannZeta ((3 : ℝ) : ℂ) = ((riemannZeta ((3 : ℝ) : ℂ)).re : ℂ) :=
    eq_ofReal_re hζim.symm
  have hprod := LSeries_zetaMul χ (s := ((3 : ℝ) : ℂ)) (by norm_num)
  have key : ((L ↗(χ.zetaMul) ((3 : ℝ) : ℂ)).re : ℂ)
      = L ↗χ ((3 : ℝ) : ℂ) * ((riemannZeta ((3 : ℝ) : ℂ)).re : ℂ) := by
    rw [← hlL, ← hzr, hprod]
  refine ⟨(L ↗(χ.zetaMul) ((3 : ℝ) : ℂ)).re / (riemannZeta ((3 : ℝ) : ℂ)).re,
    div_pos hre hζre, ?_⟩
  rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hζre.ne' : ((riemannZeta ((3 : ℝ) : ℂ)).re : ℂ) ≠ 0)]
  rw [← key]

end Positivity

/-! ### Axiom check

Every theorem below must have exactly the three standard axioms
`propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms GenusLValue.mulChar_apply_eq_one_or_neg_one
#print axioms GenusLValue.star_mulChar_apply
#print axioms GenusLValue.sum_mulChar_apply_eq_zero
#print axioms GenusLValue.sum_mulChar_apply_eq_card
#print axioms GenusLValue.genus_average
#print axioms GenusLValue.genus_inversion_inv
#print axioms GenusLValue.genus_inversion
#print axioms GenusLValue.star_classSum_eq
#print axioms GenusLValue.card_mulChar
#print axioms GenusLValue.card_mulChar_two_pow
#print axioms GenusLValue.zetaMul_apply
#print axioms GenusLValue.zetaMul_prime_pow
#print axioms GenusLValue.zetaMul_prime_pow_of_quadratic
#print axioms GenusLValue.zetaMul_nonneg
#print axioms GenusLValue.LSeries_zetaMul
#print axioms GenusLValue.LSeries_zetaMul_three
#print axioms GenusLValue.LFunction_three_mul
#print axioms GenusLValue.zetaMul_abscissaOfAbsConv_le
#print axioms GenusLValue.LSeries_zetaMul_pos
#print axioms GenusLValue.riemannZeta_three_pos
#print axioms GenusLValue.eq_ofReal_re
#print axioms GenusLValue.LSeries_three_pos
