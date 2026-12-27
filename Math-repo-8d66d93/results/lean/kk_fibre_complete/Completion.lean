/-
  FibreIdentityCompletion.lean -- single entry file assembling the unconditional
  fibre identity (12.6) and r = φ amplitude theorem.

  Swarm smxv2sf9t, member m2 (direction d3): glue + multiplicativity comparison +
  local prime-power assembly.  Arithmetic inputs from `Fibre.rho_prime_eq` /
  `Fibre.rho_two` (LegendreA) and `Fibre.rho_pow_eq` (HenselA); analytic glue from
  `AmplitudePhi.lean`; finite-model bijections from the `kk_fibre` chain (Arith).
-/
import AmplitudePhi
import Arith
import LegendreA
import HenselA


/- ==================== from Glue.lean ==================== -/

/-
  Glue layer for the fibre identity (12.6):  swarm smxv2sf9t, member m2 (direction d3).

  This file does *not* reprove the prime-power evaluation of `Fibre.rho`.
  It isolates the arithmetic core as an explicit proposition (`SquareDivCore`),
  proves that it is equivalent to `GoldenAmplitude.FibreIdentity` (using the
  already compiled `Fibre.card_tripleData_eq`), checks the `N = 0` case, and
  derives the unconditional headline theorems from the core.
-/

open Classical

open Filter Real

namespace FibreGlue

open Fibre GoldenStep5 GoldenAmplitude

/-- The arithmetic core: the square-divisor sum `Σ_{u | N, N/u square} ρ(u)` of the
compiled `kk_fibre` chain equals the divisor sum `Σ_{e | N} χ₅(e)` of `step5_chi5`. -/
def SquareDivCore : Prop :=
  ∀ N : ℕ, 1 ≤ N → (Fibre.squareDivSum N : ℤ) = GoldenStep5.fibreCount N

/-- The same core with the left side written as the cardinality of the fibre
`{d : Fund d ∧ Nform d = N}` (definitionally the `Fibre` object and the
`GoldenAmplitude` object agree). -/
def FibreCore : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (N : ℤ)} : ℤ)
      = GoldenStep5.fibreCount N

/-- The compiled bijection `fibreEquivTriple` composed with `tripleEquivData` and
`card_tripleData_eq` identifies the fibre cardinality with `squareDivSum`. -/
theorem card_fibre_eq_squareDivSum (N : ℕ) (hN : 1 ≤ N) :
    Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (N : ℤ)}
      = Fibre.squareDivSum N := by
  rw [Nat.card_congr (Fibre.fibreEquivTriple N)]
  rw [Nat.card_congr (Fibre.tripleEquivData N)]
  exact Fibre.card_tripleData_eq N hN

/-- `squareDivSum` and the fibre cardinality agree for `N ≥ 1`. -/
theorem core_iff_fibreCore : SquareDivCore ↔ FibreCore := by
  constructor
  · intro h N hN
    have h1 := card_fibre_eq_squareDivSum N hN
    have h2 := h N hN
    rw [h1]
    exact h2
  · intro h N hN
    have h1 := card_fibre_eq_squareDivSum N hN
    have h2 := h N hN
    rw [← h1]
    exact h2

/-- `GoldenStep5.fibreCount 0 = 0`. -/
theorem fibreCount_zero : GoldenStep5.fibreCount 0 = 0 := by
  simp [GoldenStep5.fibreCount]

/-- There is no fundamental pair of norm `0`. -/
theorem card_fibre_zero :
    Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧ GoldenAmplitude.Nform d = (0 : ℤ)} = 0 := by
  haveI : IsEmpty {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧ GoldenAmplitude.Nform d = (0 : ℤ)} :=
    ⟨fun d => by
      have h := GoldenStep5.Fund.one_le_Nform (d := d.1) d.2.1
      have h2 : GoldenStep5.Nform d.1 = 0 := d.2.2
      omega⟩
  simp

/-- The `N = 0` instance of `GoldenAmplitude.FibreIdentity`. -/
theorem fibreIdentity_zero :
    (Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
      GoldenAmplitude.Nform d = ((0 : ℕ) : ℤ)} : ℝ)
      = GoldenStep5.fibreCountR 0 := by
  have h0 : ((0 : ℕ) : ℤ) = (0 : ℤ) := by norm_num
  rw [h0, card_fibre_zero]
  simp [GoldenStep5.fibreCountR, fibreCount_zero]

/-- The real fibre identity follows from the integer core, including `N = 0`. -/
theorem fibreIdentity_of_core (h : SquareDivCore) : GoldenAmplitude.FibreIdentity := by
  intro N
  by_cases hN : 1 ≤ N
  · have hcard := card_fibre_eq_squareDivSum N hN
    have hZ := h N hN
    have hZ' : (Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
        GoldenAmplitude.Nform d = (N : ℤ)} : ℤ) = GoldenStep5.fibreCount N := by
      have e : (Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
          GoldenAmplitude.Nform d = (N : ℤ)} : ℕ)
          = Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (N : ℤ)} := rfl
      rw [e, hcard]
      exact hZ
    have h2 : ((Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
        GoldenAmplitude.Nform d = (N : ℤ)} : ℕ) : ℝ) = (GoldenStep5.fibreCount N : ℝ) := by
      exact_mod_cast hZ'
    simpa [GoldenStep5.fibreCountR] using h2
  · have hN0 : N = 0 := by omega
    subst hN0
    exact fibreIdentity_zero

/-- Conversely the real fibre identity gives the integer core. -/
theorem core_of_fibreIdentity (h : GoldenAmplitude.FibreIdentity) : SquareDivCore := by
  intro N hN
  have hN' := h N
  have hcard := card_fibre_eq_squareDivSum N hN
  have h2 : ((Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧
      PhiOrbit.Nform d = (N : ℤ)} : ℕ) : ℝ) = (GoldenStep5.fibreCount N : ℝ) := by
    have e : ((Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
        GoldenAmplitude.Nform d = (N : ℤ)} : ℕ) : ℝ)
        = ((Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧
          PhiOrbit.Nform d = (N : ℤ)} : ℕ) : ℝ) := rfl
    rw [← e]
    simpa [GoldenStep5.fibreCountR] using hN'
  have hZ : (Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧
      PhiOrbit.Nform d = (N : ℤ)} : ℤ) = GoldenStep5.fibreCount N := by
    exact_mod_cast h2
  rw [← hcard]
  exact hZ

/-- The arithmetic core is equivalent to `GoldenAmplitude.FibreIdentity`. -/
theorem core_iff_fibreIdentity :
    SquareDivCore ↔ GoldenAmplitude.FibreIdentity :=
  ⟨fibreIdentity_of_core, core_of_fibreIdentity⟩

/-! ### Unconditional headline statements, conditional only on `SquareDivCore` -/

theorem amplitude_phi_Phi_of_core (h : SquareDivCore) :
    Filter.Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T))
      Filter.atTop (nhds GoldenAmplitude.aEtaPhi) :=
  GoldenAmplitude.amplitude_phi_Phi (fibreIdentity_of_core h)

theorem Phi_div_tendsto_aEtaPhi_of_core (h : SquareDivCore) :
    Filter.Tendsto (fun T : ℝ => GoldenAmplitude.Phi T / T)
      Filter.atTop (nhds (GoldenAmplitude.aEtaPhi / 2)) :=
  GoldenAmplitude.Phi_div_tendsto_aEtaPhi (fibreIdentity_of_core h)

open scoped goldenRatio Topology

theorem amplitude_summary_of_core (h : SquareDivCore) :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀) ∧
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop (𝓝 GoldenAmplitude.aEtaPhi) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |GoldenAmplitude.Ssum k - (π ^ 6 / 945 + GoldenAmplitude.aEtaPhi *
        GoldenAmplitude.Tcoef k)| ≤ C) :=
  GoldenAmplitude.amplitude_summary (fibreIdentity_of_core h)

end FibreGlue

/- ==================== from Compare.lean ==================== -/


open Classical
open Filter Real
namespace FibreGlue
open Fibre GoldenStep5 GoldenAmplitude

/-! ## 1. Elementary square criteria -/

theorem isSquare_iff_factorization_even (n : ℕ) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, hr⟩ p
    subst hr
    rw [← pow_two, Nat.factorization_pow]
    refine ⟨r.factorization p, ?_⟩
    simp [two_mul]
  · intro h
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, by simp⟩
    · let r : ℕ := n.factorization.prod (fun p e => p ^ (e / 2))
      have hsq : r * r = n := by
        have h1 : r * r = n.factorization.prod
            (fun p e => p ^ (e / 2) * p ^ (e / 2)) := by
          rw [Finsupp.prod_mul]
        calc r * r = n.factorization.prod
              (fun p e => p ^ (e / 2) * p ^ (e / 2)) := h1
          _ = n.factorization.prod (fun p e => p ^ e) := by
              apply Finsupp.prod_congr
              intro p hp
              rw [← pow_add]
              congr 1
              rcases h p with ⟨k, hk⟩
              omega
          _ = n := Nat.prod_factorization_pow_eq_self hn
      exact ⟨r, hsq.symm⟩

theorem isSquare_mul_iff_of_coprime {x y : ℕ} (h : x.Coprime y) :
    IsSquare (x * y) ↔ IsSquare x ∧ IsSquare y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 1 := (Nat.coprime_zero_left y).mp h
    subst hy
    simp
  by_cases hy : y = 0
  · subst hy
    have hx1 : x = 1 := (Nat.coprime_zero_right x).mp h
    subst hx1
    simp
  rw [isSquare_iff_factorization_even, isSquare_iff_factorization_even,
    isSquare_iff_factorization_even]
  constructor
  · intro hxy
    constructor
    · intro p
      have hp := hxy p
      rw [Nat.factorization_mul hx hy, Finsupp.add_apply] at hp
      by_cases hpp : p.Prime
      · by_cases hpx : p ∣ x
        · have hpy : ¬ p ∣ y := by
            intro hd
            have hg : x.gcd y = 1 := h.gcd_eq_one
            have hdvd : p ∣ x.gcd y := Nat.dvd_gcd hpx hd
            rw [hg] at hdvd
            exact hpp.not_dvd_one hdvd
          have h0 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpy
          simpa [h0] using hp
        · have h0 : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpx
          simpa [h0] using hp
      · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
    · intro p
      have hp := hxy p
      rw [Nat.factorization_mul hx hy, Finsupp.add_apply] at hp
      by_cases hpp : p.Prime
      · by_cases hpy : p ∣ y
        · have hpx : ¬ p ∣ x := by
            intro hd
            have hg : x.gcd y = 1 := h.gcd_eq_one
            have hdvd : p ∣ x.gcd y := Nat.dvd_gcd hd hpy
            rw [hg] at hdvd
            exact hpp.not_dvd_one hdvd
          have h0 : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpx
          simpa [h0] using hp
        · have h0 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpy
          simpa [h0, add_comm] using hp
      · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
  · rintro ⟨hx', hy'⟩ p
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
    exact (hx' p).add (hy' p)

theorem prime_pow_isSquare_iff {p : ℕ} (hp : p.Prime) (e : ℕ) :
    IsSquare (p ^ e) ↔ Even e := by
  rw [isSquare_iff_factorization_even]
  constructor
  · intro h
    have := h p
    rwa [hp.factorization_pow, Finsupp.single_eq_same] at this
  · intro he q
    by_cases hq : q = p
    · subst hq
      simp [hp.factorization_pow, he]
    · rw [hp.factorization_pow, Finsupp.single_eq_of_ne hq]
      exact ⟨0, by simp⟩

end FibreGlue

namespace FibreGlue
open Fibre GoldenStep5 GoldenAmplitude

/-! ## 2. Multiplicativity of the two functions -/

theorem squareDivSum_zero : Fibre.squareDivSum 0 = 0 := by
  simp [Fibre.squareDivSum]

theorem squareDivSum_one : Fibre.squareDivSum 1 = 1 := by
  simp [Fibre.squareDivSum, Fibre.rho_one]

theorem squareDivSum_mul_coprime {m n : ℕ} (h : m.Coprime n) :
    Fibre.squareDivSum (m * n)
      = Fibre.squareDivSum m * Fibre.squareDivSum n := by
  by_cases hm : m = 0
  · subst hm
    have hn : n = 1 := (Nat.coprime_zero_left n).mp h
    subst hn
    simp [Fibre.squareDivSum]
  by_cases hn : n = 0
  · subst hn
    have hm1 : m = 1 := (Nat.coprime_zero_right m).mp h
    subst hm1
    simp [Fibre.squareDivSum]
  unfold Fibre.squareDivSum
  rw [Nat.Coprime.divisors_mul h, Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
      (if IsSquare (m * n / (((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).1 *
         ((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).2)) then
        Fibre.rho (((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).1 *
         ((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).2) else 0)) = _
  rw [Finset.sum_attach (s := m.divisors ×ˢ n.divisors)
    (f := fun p : ℕ × ℕ => if IsSquare (m * n / (p.1 * p.2)) then Fibre.rho (p.1 * p.2) else 0)]
  rw [Finset.sum_product]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have ha' : a ∣ m := (Nat.mem_divisors.mp ha).1
  have hb' : b ∣ n := (Nat.mem_divisors.mp hb).1
  have hapos : 0 < a := Nat.pos_of_mem_divisors ha
  have hbpos : 0 < b := Nat.pos_of_mem_divisors hb
  have hdiv_eq : (m * n) / (a * b) = (m / a) * (n / b) := by
    have hEq : (a * b) * ((m / a) * (n / b)) = m * n := by
      calc (a * b) * ((m / a) * (n / b))
          = (a * (m / a)) * (b * (n / b)) := by ring
        _ = m * n := by rw [Nat.mul_div_cancel' ha', Nat.mul_div_cancel' hb']
    rw [← hEq, Nat.mul_div_cancel_left _ (Nat.mul_pos hapos hbpos)]
  have hcop_ab : a.Coprime b :=
    Nat.Coprime.of_dvd ha' hb' h
  have hcop_div : (m / a).Coprime (n / b) :=
    Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd ha') (Nat.div_dvd_of_dvd hb') h
  have hsq := isSquare_mul_iff_of_coprime hcop_div
  have hrho : Fibre.rho (a * b) = Fibre.rho a * Fibre.rho b :=
    Fibre.rho_mul (by omega) (by omega) hcop_ab
  rw [hdiv_eq]
  by_cases hsa : IsSquare (m / a) <;> by_cases hsb : IsSquare (n / b)
  · have hs : IsSquare ((m / a) * (n / b)) := hsq.mpr ⟨hsa, hsb⟩
    simp only [hs, hsa, hsb, if_true, hrho]
  · have hs : ¬ IsSquare ((m / a) * (n / b)) := fun hh => hsb (hsq.mp hh).2
    simp only [hs, hsa, hsb, if_true, if_false, hrho, mul_zero]
  · have hs : ¬ IsSquare ((m / a) * (n / b)) := fun hh => hsa (hsq.mp hh).1
    simp only [hs, hsa, hsb, if_true, if_false, hrho, zero_mul]
  · have hs : ¬ IsSquare ((m / a) * (n / b)) := fun hh => hsa (hsq.mp hh).1
    simp only [hs, hsa, hsb, if_true, if_false, hrho, mul_zero]

theorem fibreCount_mul_coprime {m n : ℕ} (h : m.Coprime n) :
    GoldenStep5.fibreCount (m * n)
      = GoldenStep5.fibreCount m * GoldenStep5.fibreCount n := by
  by_cases hm : m = 0
  · subst hm
    have hn : n = 1 := (Nat.coprime_zero_left n).mp h
    subst hn
    simp [GoldenStep5.fibreCount]
  by_cases hn : n = 0
  · subst hn
    have hm1 : m = 1 := (Nat.coprime_zero_right m).mp h
    subst hm1
    simp [GoldenStep5.fibreCount]
  unfold GoldenStep5.fibreCount
  rw [Nat.Coprime.divisors_mul h, Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
      GoldenStep5.chi5 (((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).1 *
         ((x : {p : ℕ × ℕ // p ∈ m.divisors ×ˢ n.divisors}) : ℕ × ℕ).2)) = _
  rw [Finset.sum_attach (s := m.divisors ×ˢ n.divisors)
    (f := fun p : ℕ × ℕ => GoldenStep5.chi5 (p.1 * p.2))]
  rw [Finset.sum_product]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  exact GoldenStep5.chi5_mul a b

end FibreGlue

/- ==================== from Local.lean ==================== -/


open Classical
open Filter Real
namespace FibreGlue
open Fibre GoldenStep5 GoldenAmplitude

/-! ## 3. Geometric / parity sums -/

theorem chi5_pow (n : ℕ) : ∀ j : ℕ,
    GoldenStep5.chi5 (n ^ j) = (GoldenStep5.chi5 n) ^ j
  | 0 => by simp [GoldenStep5.chi5_one]
  | j + 1 => by
      rw [pow_succ, GoldenStep5.chi5_mul, chi5_pow n j, pow_succ]

theorem sum_range_zero_pow (a : ℕ) :
    (∑ j ∈ Finset.range (a + 1), (0 : ℤ) ^ j) = 1 := by
  induction a with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp

theorem sum_range_one_pow (a : ℕ) :
    (∑ j ∈ Finset.range (a + 1), (1 : ℤ) ^ j) = (a : ℤ) + 1 := by
  simp

theorem sum_range_neg_one (a : ℕ) :
    (∑ j ∈ Finset.range (a + 1), (-1 : ℤ) ^ j) = if Even a then 1 else 0 := by
  induction a with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : Even n
      · have h1 : ¬ Even (n + 1) := by
          rcases h with ⟨k, hk⟩
          intro h2
          rcases h2 with ⟨m, hm⟩
          omega
        rw [if_pos h, if_neg h1]
        have hneg : (-1 : ℤ) ^ (n + 1) = -1 := by
          rw [pow_succ, h.neg_one_pow]
          ring
        rw [hneg]
        ring
      · have h1 : Even (n + 1) := by
          rw [Nat.even_iff] at h ⊢
          have hlt := Nat.mod_lt n (by norm_num : 0 < 2)
          omega
        rw [if_neg h, if_pos h1]
        have hneg : (-1 : ℤ) ^ (n + 1) = 1 := h1.neg_one_pow
        rw [hneg]
        ring

theorem sum_parity_weight (a : ℕ) :
    (∑ j ∈ Finset.range (a + 1),
      if Even (a - j) then (if j = 0 then (1 : ℤ) else 2) else 0) = (a : ℤ) + 1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 => simp
    | 1 => decide
    | k + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hcongr : (∑ j ∈ Finset.range (k + 1),
            (if Even (k + 2 - j) then (if j = 0 then (1 : ℤ) else 2) else 0))
          = (∑ j ∈ Finset.range (k + 1),
            (if Even (k - j) then (if j = 0 then (1 : ℤ) else 2) else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have he : Even (k + 2 - j) ↔ Even (k - j) := by
          have h2 : k + 2 - j = (k - j) + 2 := by omega
          rw [h2]
          constructor
          · rintro ⟨m, hm⟩
            exact ⟨m - 1, by omega⟩
          · rintro ⟨m, hm⟩
            exact ⟨m + 1, by omega⟩
        simp only [he]
      have h1 : (if Even (k + 2 - (k + 1)) then (if k + 1 = 0 then (1 : ℤ) else 2) else 0) = 0 := by
        have hk : k + 2 - (k + 1) = 1 := by omega
        simp [hk]
      have h2 : (if Even (k + 2 - (k + 2)) then (if k + 2 = 0 then (1 : ℤ) else 2) else 0) = 2 := by
        have hk : k + 2 - (k + 2) = 0 := by omega
        simp [hk]
      rw [h1, h2, hcongr, ih k (by omega)]
      push_cast
      ring

/-! ## 4. Prime-power evaluation of the two sums -/

theorem fibreCount_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    GoldenStep5.fibreCount (p ^ a)
      = ∑ j ∈ Finset.range (a + 1), (GoldenStep5.chi5 p) ^ j := by
  unfold GoldenStep5.fibreCount
  rw [Nat.sum_divisors_prime_pow (f := GoldenStep5.chi5) hp]
  apply Finset.sum_congr rfl
  intro j hj
  exact chi5_pow p j

theorem squareDivSum_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    Fibre.squareDivSum (p ^ a)
      = ∑ j ∈ Finset.range (a + 1),
          if Even (a - j) then Fibre.rho (p ^ j) else 0 := by
  unfold Fibre.squareDivSum
  rw [Nat.sum_divisors_prime_pow
    (f := fun u => if IsSquare (p ^ a / u) then Fibre.rho u else 0) hp]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.pow_div hjle hp.pos]
  have hiff := prime_pow_isSquare_iff hp (a - j)
  by_cases he : Even (a - j)
  · rw [if_pos (hiff.mpr he), if_pos he]
  · rw [if_neg (fun h => he (hiff.mp h)), if_neg he]

theorem squareDivSum_prime_pow_cast {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (Fibre.squareDivSum (p ^ a) : ℤ)
      = ∑ j ∈ Finset.range (a + 1),
          if Even (a - j) then (Fibre.rho (p ^ j) : ℤ) else 0 := by
  rw [squareDivSum_prime_pow hp a]
  push_cast
  rfl

/-- Local prime-power values of `ρ` sufficient to compare the two multiplicative
functions.  (These are the facts proved on the arithmetic side.) -/
def LocalValues : Prop :=
  (∀ a : ℕ, 1 ≤ a → Fibre.rho (2 ^ a) = 0) ∧
  Fibre.rho 5 = 1 ∧
  (∀ a : ℕ, 2 ≤ a → Fibre.rho (5 ^ a) = 0) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → GoldenStep5.chi5 p = 1 →
      ∀ a : ℕ, 1 ≤ a → Fibre.rho (p ^ a) = 2) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → GoldenStep5.chi5 p = -1 →
      ∀ a : ℕ, 1 ≤ a → Fibre.rho (p ^ a) = 0)

theorem local_two (h2 : ∀ a : ℕ, 1 ≤ a → Fibre.rho (2 ^ a) = 0) (a : ℕ) :
    (Fibre.squareDivSum (2 ^ a) : ℤ) = GoldenStep5.fibreCount (2 ^ a) := by
  rw [squareDivSum_prime_pow_cast Nat.prime_two a, fibreCount_prime_pow Nat.prime_two a]
  have hchi : GoldenStep5.chi5 2 = -1 := by norm_num [GoldenStep5.chi5]
  rw [hchi, sum_range_neg_one]
  have hL : (∑ j ∈ Finset.range (a + 1),
      if Even (a - j) then (Fibre.rho (2 ^ j) : ℤ) else 0) = if Even a then 1 else 0 := by
    rw [Finset.sum_eq_single 0]
    · by_cases h : Even (a - 0)
      · have h' : Even a := by simpa using h
        simp [h, h', Fibre.rho_one]
      · have h' : ¬ Even a := by simpa using h
        simp [h, h']
    · intro j hj hj0
      have hj1 : 1 ≤ j := by omega
      simp [h2 j hj1]
    · intro h0
      exact absurd (by simp) h0
  rw [hL]

theorem local_five (h5 : Fibre.rho 5 = 1)
    (h5a : ∀ a : ℕ, 2 ≤ a → Fibre.rho (5 ^ a) = 0) (a : ℕ) :
    (Fibre.squareDivSum (5 ^ a) : ℤ) = GoldenStep5.fibreCount (5 ^ a) := by
  have hp5 : Nat.Prime 5 := by norm_num
  rw [squareDivSum_prime_pow_cast hp5 a, fibreCount_prime_pow hp5 a]
  have hchi : GoldenStep5.chi5 5 = 0 := GoldenStep5.chi5_five
  rw [hchi, sum_range_zero_pow]
  by_cases ha : a = 0
  · subst ha
    simp [Fibre.rho_one]
  · have ha1 : 1 ≤ a := by omega
    have hsplit := Finset.sum_range_add
      (fun j : ℕ => if Even (a - j) then (Fibre.rho (5 ^ j) : ℤ) else 0) 2 (a - 1)
    rw [show 2 + (a - 1) = a + 1 by omega] at hsplit
    rw [hsplit]
    have htail : (∑ x ∈ Finset.range (a - 1),
        (if Even (a - (2 + x)) then (Fibre.rho (5 ^ (2 + x)) : ℤ) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have h2x : 2 ≤ 2 + x := by omega
      simp [h5a (2 + x) h2x]
    rw [htail, add_zero]
    have h0 : (if Even (a - 0) then (Fibre.rho (5 ^ 0) : ℤ) else 0)
        = if Even a then 1 else 0 := by
      by_cases h : Even a
      · simp [h, Fibre.rho_one]
      · simp [h]
    have h1 : (if Even (a - 1) then (Fibre.rho (5 ^ 1) : ℤ) else 0)
        = if Even (a - 1) then 1 else 0 := by
      by_cases h : Even (a - 1) <;> simp [h, h5]
    have h2sum : (∑ x ∈ Finset.range 2,
        (if Even (a - x) then (Fibre.rho (5 ^ x) : ℤ) else 0))
        = (if Even (a - 0) then (Fibre.rho (5 ^ 0) : ℤ) else 0)
          + (if Even (a - 1) then (Fibre.rho (5 ^ 1) : ℤ) else 0) := by
      simp [Finset.sum_range_succ]
    rw [h2sum, h0, h1]
    have hev : Even (a - 1) ↔ ¬ Even a := by
      rw [Nat.even_sub ha1]
      have h1 : ¬ Even 1 := by rintro ⟨k, hk⟩; omega
      simp [h1]
    by_cases h : Even a
    · have h' : ¬ Even (a - 1) := fun hh => (hev.mp hh) h
      simp [h, h']
    · have h' : Even (a - 1) := hev.mpr h
      simp [h, h']

theorem local_inert {p : ℕ} (hp : p.Prime) (hchi : GoldenStep5.chi5 p = -1)
    (hrho : ∀ a : ℕ, 1 ≤ a → Fibre.rho (p ^ a) = 0) (a : ℕ) :
    (Fibre.squareDivSum (p ^ a) : ℤ) = GoldenStep5.fibreCount (p ^ a) := by
  rw [squareDivSum_prime_pow_cast hp a, fibreCount_prime_pow hp a, hchi, sum_range_neg_one]
  have hL : (∑ j ∈ Finset.range (a + 1),
      if Even (a - j) then (Fibre.rho (p ^ j) : ℤ) else 0) = if Even a then 1 else 0 := by
    rw [Finset.sum_eq_single 0]
    · by_cases h : Even (a - 0)
      · have h' : Even a := by simpa using h
        simp [h, h', Fibre.rho_one]
      · have h' : ¬ Even a := by simpa using h
        simp [h, h']
    · intro j hj hj0
      have hj1 : 1 ≤ j := by omega
      simp [hrho j hj1]
    · intro h0
      exact absurd (by simp) h0
  rw [hL]

theorem local_split {p : ℕ} (hp : p.Prime) (hchi : GoldenStep5.chi5 p = 1)
    (hrho : ∀ a : ℕ, 1 ≤ a → Fibre.rho (p ^ a) = 2) (a : ℕ) :
    (Fibre.squareDivSum (p ^ a) : ℤ) = GoldenStep5.fibreCount (p ^ a) := by
  rw [squareDivSum_prime_pow_cast hp a, fibreCount_prime_pow hp a, hchi, sum_range_one_pow]
  have hL : (∑ j ∈ Finset.range (a + 1),
        if Even (a - j) then (Fibre.rho (p ^ j) : ℤ) else 0)
      = ∑ j ∈ Finset.range (a + 1),
        if Even (a - j) then (if j = 0 then (1 : ℤ) else 2) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : Even (a - j)
    · by_cases hj0 : j = 0
      · subst hj0
        simp [h, Fibre.rho_one]
      · have hj1 : 1 ≤ j := by omega
        simp [h, hj0, hrho j hj1]
    · simp [h]
  rw [hL, sum_parity_weight]

theorem local_eq (hv : LocalValues) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (Fibre.squareDivSum (p ^ a) : ℤ) = GoldenStep5.fibreCount (p ^ a) := by
  rcases hv with ⟨h2, h5, h5a, hsplit, hinert⟩
  by_cases hp2 : p = 2
  · subst hp2
    exact local_two h2 a
  by_cases hp5 : p = 5
  · subst hp5
    exact local_five h5 h5a a
  rcases GoldenStep5.chi5_eq_or p with h0 | h1 | hm1
  · exfalso
    have hdvd : 5 ∣ p := (GoldenStep5.chi5_eq_zero_iff p).mp h0
    have := (Nat.dvd_prime hp).mp hdvd
    rcases this with h | h
    · norm_num at h
    · exact hp5 h.symm
  · exact local_split hp h1 (hsplit p hp hp2 hp5 h1) a
  · exact local_inert hp hm1 (hinert p hp hp2 hp5 hm1) a

end FibreGlue

/- ==================== from Core.lean ==================== -/


open Classical
open Filter Real
open scoped Topology
namespace FibreGlue
open Fibre GoldenStep5 GoldenAmplitude

/-! ## 5. From local values to the global identity -/

/-- `squareDivSum` packaged as an arithmetic function `ℕ → ℤ`. -/
noncomputable def fSD : ArithmeticFunction ℤ :=
  ⟨fun n => (Fibre.squareDivSum n : ℤ), by
    simp [Fibre.squareDivSum]⟩

/-- `fibreCount` packaged as an arithmetic function `ℕ → ℤ`. -/
def fFC : ArithmeticFunction ℤ :=
  ⟨fun n => GoldenStep5.fibreCount n, by
    simp [GoldenStep5.fibreCount]⟩

theorem fSD_apply (n : ℕ) : fSD n = (Fibre.squareDivSum n : ℤ) := rfl

theorem fFC_apply (n : ℕ) : fFC n = GoldenStep5.fibreCount n := rfl

theorem fSD_isMultiplicative : fSD.IsMultiplicative := by
  constructor
  · change (Fibre.squareDivSum 1 : ℤ) = 1
    rw [squareDivSum_one]
    norm_num
  · intro m n hcop
    change (Fibre.squareDivSum (m * n) : ℤ)
      = (Fibre.squareDivSum m : ℤ) * (Fibre.squareDivSum n : ℤ)
    rw [squareDivSum_mul_coprime hcop]
    push_cast
    ring

theorem fFC_isMultiplicative : fFC.IsMultiplicative := by
  constructor
  · change GoldenStep5.fibreCount 1 = 1
    exact GoldenStep5.fibreCount_one
  · intro m n hcop
    change GoldenStep5.fibreCount (m * n)
      = GoldenStep5.fibreCount m * GoldenStep5.fibreCount n
    exact fibreCount_mul_coprime hcop

/-- Local prime-power values as stated in the task: `(1a)-(1d)`. -/
def PrimePowerValues : Prop :=
  (∀ a : ℕ, 1 ≤ a → Fibre.rho (2 ^ a) = 0) ∧
  Fibre.rho 5 = 1 ∧
  (∀ a : ℕ, 2 ≤ a → Fibre.rho (5 ^ a) = 0) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
      (Fibre.rho p : ℤ) = 1 + GoldenStep5.chi5 p) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ∀ a : ℕ, 1 ≤ a →
      Fibre.rho (p ^ a) = Fibre.rho p)

theorem localValues_of_primePowerValues (h : PrimePowerValues) : LocalValues := by
  rcases h with ⟨h2a, h5, h5a, hpr, hstab⟩
  refine ⟨h2a, h5, h5a, ?_, ?_⟩
  · intro p hp hp2 hp5 hchi a ha
    have h1 : (Fibre.rho p : ℤ) = 2 := by
      rw [hpr p hp hp2 hp5, hchi]
      norm_num
    have hrp : Fibre.rho p = 2 := by exact_mod_cast h1
    rw [hstab p hp hp2 hp5 a ha, hrp]
  · intro p hp hp2 hp5 hchi a ha
    have h1 : (Fibre.rho p : ℤ) = 0 := by
      rw [hpr p hp hp2 hp5, hchi]
      norm_num
    have hrp : Fibre.rho p = 0 := by exact_mod_cast h1
    rw [hstab p hp hp2 hp5 a ha, hrp]

theorem squareDivCore_of_localValues (hv : LocalValues) : SquareDivCore := by
  have heq : fSD = fFC := by
    apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      fSD fSD_isMultiplicative fFC fFC_isMultiplicative).mpr
    intro p i hp
    exact local_eq hv hp i
  intro N hN
  have hpt : fSD N = fFC N := by
    rw [heq]
  simpa [fSD_apply, fFC_apply] using hpt

theorem squareDivCore_of_primePowerValues (h : PrimePowerValues) : SquareDivCore :=
  squareDivCore_of_localValues (localValues_of_primePowerValues h)

/-- The fibre identity (12.6) from the local prime-power values. -/
theorem fibreIdentity_of_primePowerValues (h : PrimePowerValues) :
    GoldenAmplitude.FibreIdentity :=
  fibreIdentity_of_core (squareDivCore_of_primePowerValues h)

/-! ### Headline corollaries with no `hcard` hypothesis, modulo `PrimePowerValues` -/

theorem amplitude_phi_Phi_unconditional (h : PrimePowerValues) :
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) :=
  GoldenAmplitude.amplitude_phi_Phi (fibreIdentity_of_primePowerValues h)

theorem Phi_div_tendsto_aEtaPhi_unconditional (h : PrimePowerValues) :
    Tendsto (fun T : ℝ => GoldenAmplitude.Phi T / T) atTop
      (𝓝 (GoldenAmplitude.aEtaPhi / 2)) :=
  GoldenAmplitude.Phi_div_tendsto_aEtaPhi (fibreIdentity_of_primePowerValues h)

theorem amplitude_summary_unconditional (h : PrimePowerValues) :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log Real.goldenRatio) *
        (5 * Real.sqrt 5 / (8 * Real.goldenRatio ^ 3) *
          (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀) ∧
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, Real.goldenRatio < k →
      |GoldenAmplitude.Ssum k - (Real.pi ^ 6 / 945 + GoldenAmplitude.aEtaPhi *
        GoldenAmplitude.Tcoef k)| ≤ C) :=
  GoldenAmplitude.amplitude_summary (fibreIdentity_of_primePowerValues h)

end FibreGlue

/- ==================== from PrimePowers.lean ==================== -/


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

/- ==================== from Final.lean ==================== -/

/-
  Final glue entry point for the fibre identity (12.6) and the unconditional
  r = φ amplitude theorem.  Swarm smxv2sf9t, member m2 (direction d3).

  Imports the compiled chain and exposes the headline statements with no
  hypotheses.
-/

open Classical
open Filter Real
open scoped Topology goldenRatio
namespace FibreGlue
open Fibre GoldenStep5 GoldenAmplitude

/-! ## The fibre identity (12.6) in its three forms -/

/-- **Unconditional fibre identity (12.6), real form.** -/
theorem fibreIdentity_final : GoldenAmplitude.FibreIdentity :=
  fibreIdentity_unconditional

/-- **Unconditional fibre identity (12.6), integer form** (all `N : ℕ`, including `N = 0`). -/
theorem fibreIdentity_int_final :
    ∀ N : ℕ, (Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
        GoldenAmplitude.Nform d = (N : ℤ)} : ℤ)
      = GoldenStep5.fibreCount N :=
  GoldenAmplitude.fibreIdentity_iff_int.mp fibreIdentity_unconditional

/-- **Unconditional square-divisor identity**: `Σ_{u | N, N/u square} ρ(u) = Σ_{e | N} χ₅(e)`
for all `N ≥ 1`. -/
theorem squareDivSum_eq_fibreCount_final :
    ∀ N : ℕ, 1 ≤ N → (Fibre.squareDivSum N : ℤ) = GoldenStep5.fibreCount N :=
  squareDivCore_unconditional

/-- **Unconditional `TripleData` count**: the model `TripleData N` of the compiled
`kk_fibre` chain has cardinality `fibreCount N` (as an integer) for `N ≥ 1`. -/
theorem card_tripleData_eq_fibreCount_final (N : ℕ) (hN : 1 ≤ N) :
    (Nat.card (Fibre.TripleData N) : ℤ) = GoldenStep5.fibreCount N := by
  rw [Fibre.card_tripleData_eq N hN]
  exact squareDivCore_unconditional N hN

/-! ## Headline amplitude theorems, no hypotheses -/

/-- **The paper's `a_η(φ)` theorem**, both-signs vs one-sign convention:
`2 · lim_{T→∞} Φ(T)/T = a_η(φ)`. -/
theorem amplitude_phi_Phi_final :
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) :=
  GoldenAmplitude.amplitude_phi_Phi fibreIdentity_unconditional

/-- The one-sign limit `lim_{T→∞} Φ(T)/T = a_η(φ)/2`. -/
theorem Phi_div_tendsto_aEtaPhi_final :
    Tendsto (fun T : ℝ => GoldenAmplitude.Phi T / T) atTop
      (𝓝 (GoldenAmplitude.aEtaPhi / 2)) :=
  GoldenAmplitude.Phi_div_tendsto_aEtaPhi fibreIdentity_unconditional

/-- The amplitude theorem with `(riemannZeta 3).re · Lchi5`. -/
theorem amplitude_phi_Phi_re_final :
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        ((riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5))) :=
  GoldenAmplitude.amplitude_phi_Phi_re fibreIdentity_unconditional

/-- The orbit sum `Σ_{d ∈ D} N(d)^{-3} = ζ(3) L(3, χ₅)` (Result 8). -/
theorem orbitZ_eq_zetaL_final :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 :=
  GoldenAmplitude.orbitZ_eq_zetaL fibreIdentity_unconditional

/-- Step 4 with explicit `O(1)` bound, paper form. -/
theorem step4_closed_paper_final :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀ :=
  GoldenAmplitude.step4_closed_paper fibreIdentity_unconditional

/-- The literal cone sum `S(k) = ζ(6) + a_η artanh(φ/k) + O(1)`. -/
theorem Ssum_asymptotic_final :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |GoldenAmplitude.Ssum k - (π ^ 6 / 945 + GoldenAmplitude.aEtaPhi *
        GoldenAmplitude.Tcoef k)| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := GoldenAmplitude.Ssum_asymptotic_zetaL fibreIdentity_unconditional
  refine ⟨C, hC0, fun k hk => ?_⟩
  have hcoef : GoldenAmplitude.aEtaCoeff * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3)
      = GoldenAmplitude.aEtaPhi := by
    unfold GoldenAmplitude.aEtaPhi GoldenAmplitude.aEtaCoeff
    ring
  rw [hcoef] at hC
  exact hC k hk

/-- **Summary**: all forms of the `r = φ` amplitude theorem, with no hypothesis. -/
theorem amplitude_summary_final :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀) ∧
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |GoldenAmplitude.Ssum k - (π ^ 6 / 945 + GoldenAmplitude.aEtaPhi *
        GoldenAmplitude.Tcoef k)| ≤ C) :=
  GoldenAmplitude.amplitude_summary fibreIdentity_unconditional

end FibreGlue

#print axioms FibreGlue.fibreIdentity_final
#print axioms FibreGlue.fibreIdentity_int_final
#print axioms FibreGlue.squareDivSum_eq_fibreCount_final
#print axioms FibreGlue.card_tripleData_eq_fibreCount_final
#print axioms FibreGlue.amplitude_phi_Phi_final
#print axioms FibreGlue.Phi_div_tendsto_aEtaPhi_final
#print axioms FibreGlue.amplitude_phi_Phi_re_final
#print axioms FibreGlue.orbitZ_eq_zetaL_final
#print axioms FibreGlue.step4_closed_paper_final
#print axioms FibreGlue.Ssum_asymptotic_final
#print axioms FibreGlue.amplitude_summary_final
#print axioms GoldenAmplitude.k_eq_phi_coth_Tcoef

#print axioms FibreGlue.primePowerValues_proved
#print axioms FibreGlue.fibreIdentity_unconditional
#print axioms FibreGlue.squareDivCore_unconditional
#print axioms FibreGlue.rho_five
#print axioms FibreGlue.rho_five_pow_zero
#print axioms FibreGlue.squareDivCore_of_primePowerValues
#print axioms FibreGlue.local_eq
#print axioms FibreGlue.squareDivSum_mul_coprime
#print axioms FibreGlue.fibreCount_mul_coprime
#print axioms Fibre.rho_prime_eq
#print axioms Fibre.rho_pow_eq
#print axioms Fibre.rho_two
