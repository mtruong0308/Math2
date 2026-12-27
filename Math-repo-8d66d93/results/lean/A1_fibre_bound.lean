/-
  Theorem 13.1 of `results/tex/rapidity.tex`, **Step 4 (summation), piece A1**:
  the fibre bound of the norm form.

  The paper's Step 5 (equation (12.6)) needs that for every `N ≥ 1` the set
  `{d ∈ D : N(d) = N}` is not only finite but has at most `√N + 1` elements: a
  reduced pair of norm `N` has `q ≤ √N` (`Fund.q_sq_le`) and there is at most one
  `p` for each `q` (`Fund.p_unique`), so the fibre injects into `{q : ℕ | q² ≤ N}`,
  whose `N ≥ 1` part is `{1, …, ⌊√N⌋}`.

  Main statements.
  * `fibre N`            : the set `{d : ℤ × ℤ | Fund d ∧ Nform d = N}`,
  * `fibreCount N`       : its cardinality `#{d ∈ D : N(d) = N}` for `N : ℕ`,
  * `fibre_injOn_snd`    : `d ↦ q` is injective on `fibre N`,
  * `fibreCount_le_natSqrt`       : `#{d : D : N(d) = N} ≤ ⌊√N⌋` for every `N`
    (the sharp integral form of A1),
  * `fibreCount_le_natSqrt_add_one` : `≤ ⌊√N⌋ + 1` for all `N`,
  * `fibreCount_le_sqrt_add_one`  : `#{d : D : N(d) = N} ≤ √N + 1` for every `N : ℕ`
    (**the paper's statement**, real-valued, ready to be summed against `N⁻³`),
  * `fibreCount_mul_inv_cube_le`  : the weighted form for `N ≥ 1`, the input of the
    comparison `Σ (√N+1)N⁻³ ≤ Σ N^{-5/2} + Σ N⁻³`,
  * `Fund.one_le_Nform` : `N ≥ 1` on the whole fundamental domain, so the orbit sum only
    involves positive norms (`fibre_eq_empty_of_nonpos`).

  Everything about `Fund`, `Nform` and the three lemmas used is copied **verbatim** from
  `results/lean/amplitude_phi.lean` (`Fund.q_sq_le`, `Fund.p_unique`, `Fund.fibre_finite`);
  the copies were diffed against the original and are identical.
-/
import Mathlib

open Real Filter
open scoped goldenRatio Topology

namespace GoldenAmplitude

/-! ## 0. The definitions, copied verbatim from `results/lean/amplitude_phi.lean` -/

/-- The fundamental domain `D = {q ≥ 1, p ≥ 2q}` of the paper. -/
def Fund (v : ℤ × ℤ) : Prop := 1 ≤ v.2 ∧ 2 * v.2 ≤ v.1

/-- The norm form `N(p,q) = p² - pq - q²` of `Z[φ]`. -/
def Nform (v : ℤ × ℤ) : ℤ := v.1 ^ 2 - v.1 * v.2 - v.2 ^ 2

/-! ## 1. The two lemmas of `amplitude_phi.lean` used, copied verbatim

`Fund.q_sq_le` is the paper's "a reduced pair of norm `n` has `q ≤ √n`", and
`Fund.p_unique` is the paper's "at most one `p` per `q`". -/

/-- A reduced pair of norm `N` has `q² ≤ N`: the paper's "a reduced pair of norm `n`
has `q ≤ √n`". -/
theorem Fund.q_sq_le {d : ℤ × ℤ} (hd : Fund d) {N : ℤ} (hN : Nform d = N) : d.2 ^ 2 ≤ N := by
  obtain ⟨hq, hpq⟩ := hd
  have hfac : Nform d - d.2 ^ 2 = (d.1 - 2 * d.2) * (d.1 + d.2) := by
    simp only [Nform]; ring
  rw [hN] at hfac
  have h1 : 0 ≤ d.1 - 2 * d.2 := by omega
  have h2 : 0 ≤ d.1 + d.2 := by omega
  have h3 : 0 ≤ (d.1 - 2 * d.2) * (d.1 + d.2) := mul_nonneg h1 h2
  linarith [hfac, h3]

/-- The paper's "at most one `p` per `q`": in the fundamental domain the norm is
strictly increasing in `p`. -/
theorem Fund.p_unique {d d' : ℤ × ℤ} (hd : Fund d) (hd' : Fund d') (hq : d.2 = d'.2)
    (hN : Nform d = Nform d') : d.1 = d'.1 := by
  obtain ⟨hq1, hp1⟩ := hd
  obtain ⟨hq2, hp2⟩ := hd'
  rcases lt_trichotomy d.1 d'.1 with h | h | h
  · exfalso
    have key : Nform d' - Nform d = (d'.1 - d.1) * (d'.1 + d.1 - d.2) := by
      simp only [Nform]; rw [hq]; ring
    have h1 : 0 < d'.1 - d.1 := by omega
    have h2 : 0 < d'.1 + d.1 - d.2 := by omega
    have h3 : 0 < (d'.1 - d.1) * (d'.1 + d.1 - d.2) := mul_pos h1 h2
    rw [hN] at key
    linarith [key, h3]
  · exact h
  · exfalso
    have key : Nform d - Nform d' = (d.1 - d'.1) * (d.1 + d'.1 - d'.2) := by
      simp only [Nform]; rw [← hq]; ring
    have h1 : 0 < d.1 - d'.1 := by omega
    have h2 : 0 < d.1 + d'.1 - d'.2 := by omega
    have h3 : 0 < (d.1 - d'.1) * (d.1 + d'.1 - d'.2) := mul_pos h1 h2
    rw [hN] at key
    linarith [key, h3]

/-! ## 2. The fibre of the norm form and its cardinality -/

/-- The fibre of the norm form over the value `N`: `{d ∈ D : N(d) = N}`, the set whose
cardinality Step 4 of Theorem 13.1 sums against `N⁻³`. -/
def fibre (N : ℤ) : Set (ℤ × ℤ) := {d | Fund d ∧ Nform d = N}

/-- `#{d ∈ D : N(d) = N}`.  `Set.ncard` is `0` on an infinite set; by
`Fund.fibre_finite` (in `amplitude_phi.lean`) the fibre is finite for every `N`, so
this is the honest cardinality. -/
noncomputable def fibreCount (N : ℕ) : ℕ := (fibre (N : ℤ)).ncard

theorem mem_fibre {N : ℤ} {d : ℤ × ℤ} : d ∈ fibre N ↔ Fund d ∧ Nform d = N := Iff.rfl

theorem fibre_zero : fibre (0 : ℤ) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro ⟨p, q⟩ hd
  obtain ⟨hfund, hnorm⟩ := hd
  have hq1 : 1 ≤ q := hfund.1
  have hsq : q ^ 2 ≤ (0 : ℤ) := Fund.q_sq_le hfund hnorm
  nlinarith [hsq, hq1, mul_self_nonneg (q - 1)]

/-- `N` is positive on the fundamental domain: `N(p,q) = q² + (p-2q)(p+q) ≥ q² ≥ 1`. -/
theorem Fund.Nform_pos {d : ℤ × ℤ} (hd : Fund d) : 0 < Nform d := by
  obtain ⟨hq, hpq⟩ := hd
  have hfac : Nform d = d.2 ^ 2 + (d.1 - 2 * d.2) * (d.1 + d.2) := by
    simp only [Nform]; ring
  have h1 : 0 ≤ d.1 - 2 * d.2 := by omega
  have h2 : 0 ≤ d.1 + d.2 := by omega
  have h3 : 0 ≤ (d.1 - 2 * d.2) * (d.1 + d.2) := mul_nonneg h1 h2
  nlinarith [hfac, h3, hq, mul_self_nonneg (d.2 - 1)]

theorem Fund.one_le_Nform {d : ℤ × ℤ} (hd : Fund d) : 1 ≤ Nform d := by
  have := hd.Nform_pos; omega

/-- The norm form is positive on the fundamental domain, so a fibre over a
nonpositive value is empty: summing `N(d)^{-3}` over `d ∈ D` only ever involves
`N ≥ 1`, which is what lets A1's bound be indexed by `ℕ`. -/
theorem fibre_eq_empty_of_nonpos {N : ℤ} (hN : N ≤ 0) : fibre N = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro d hd
  have hpos := hd.1.Nform_pos
  rw [mem_fibre] at hd
  omega

/-- The fibre of the norm over a value `N` in the fundamental domain is finite: the
paper's justification that "summing over the orbits is legitimate".
(Copied verbatim from `amplitude_phi.lean`; it is what makes `fibreCount` below the
honest cardinality rather than the truncated `Set.ncard` of an infinite set.) -/
theorem Fund.fibre_finite (N : ℤ) :
    {d : ℤ × ℤ | Fund d ∧ Nform d = N}.Finite := by
  refine Set.Finite.subset
    ((Finset.Icc (-(4 * N)) (4 * N)).finite_toSet.prod (Finset.Icc (1 : ℤ) N).finite_toSet)
    ?_
  rintro ⟨p, q⟩ ⟨hd, hN⟩
  obtain ⟨hq1, hpq⟩ := hd
  have hq2 : q ^ 2 ≤ N := Fund.q_sq_le ⟨hq1, hpq⟩ hN
  have hfac : 4 * N - p ^ 2 = (p - 2 * q) * (3 * p + 2 * q) := by
    rw [← hN]
    simp only [Nform]
    ring
  have h1 : 0 ≤ p - 2 * q := by omega
  have h2 : 0 ≤ 3 * p + 2 * q := by omega
  have h3 : 0 ≤ (p - 2 * q) * (3 * p + 2 * q) := mul_nonneg h1 h2
  have hp4 : p ^ 2 ≤ 4 * N := by linarith
  have hp2 : 2 ≤ p := by omega
  have hqN : q ≤ N := by nlinarith
  have hpN : p ≤ 4 * N := by nlinarith
  simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
  constructor
  · constructor <;> omega
  · exact ⟨hq1, hqN⟩

theorem fibre_finite (N : ℤ) : (fibre N).Finite := Fund.fibre_finite N

/-- `fibreCount N` is the cardinality of a finite set, i.e. the honest
`#{d ∈ D : N(d) = N}`. -/
theorem fibreCount_eq_toFinset_card (N : ℕ) :
    fibreCount N = (fibre_finite (N : ℤ)).toFinset.card :=
  Set.ncard_eq_toFinset_card _ _

/-! ## 3. Injectivity of `d ↦ q` on a fibre -/

/-- On a fibre of the norm form the second coordinate is injective: two reduced pairs
of equal norm with equal `q` are equal (`Fund.p_unique`). -/
theorem fibre_injOn_snd (N : ℤ) : (fibre N).InjOn (fun d : ℤ × ℤ => d.2) := by
  intro d hd d' hd' hq
  have h1 : Fund d := hd.1
  have h2 : Fund d' := hd'.1
  have hN : Nform d = Nform d' := by rw [hd.2, hd'.2]
  exact Prod.ext (Fund.p_unique h1 h2 hq hN) hq

/-- On a fibre, `q` is a nonnegative integer, so `q ↦ q.toNat` loses nothing: the
second coordinate is injective on a fibre already at the level of `toNat`. -/
theorem fibre_injOn_snd_toNat (N : ℤ) :
    (fibre N).InjOn (fun d : ℤ × ℤ => d.2.toNat) := by
  intro d hd d' hd' h
  have h1 : 0 ≤ d.2 := by have := hd.1.1; omega
  have h2 : 0 ≤ d'.2 := by have := hd'.1.1; omega
  have hcast : ((d.2.toNat : ℕ) : ℤ) = ((d'.2.toNat : ℕ) : ℤ) := by exact_mod_cast h
  rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at hcast
  exact fibre_injOn_snd N hd hd' hcast

/-! ## 4. The fibre bound -/

/-- The image of a fibre under `d ↦ q.toNat` lies in `{1, …, ⌊√N⌋}`. -/
theorem fibre_toNat_mem {N : ℕ} {d : ℤ × ℤ} (hd : d ∈ fibre (N : ℤ)) :
    d.2.toNat ∈ Set.Icc 1 (Nat.sqrt N) := by
  obtain ⟨hfund, hnorm⟩ := hd
  have hq1 : 1 ≤ d.2 := hfund.1
  have hq0 : 0 ≤ d.2 := by omega
  have hcast : ((d.2.toNat : ℕ) : ℤ) = d.2 := Int.toNat_of_nonneg hq0
  have hsq : d.2 ^ 2 ≤ (N : ℤ) := Fund.q_sq_le hfund hnorm
  refine ⟨?_, ?_⟩
  · have h : (1 : ℤ) ≤ ((d.2.toNat : ℕ) : ℤ) := by rw [hcast]; exact hq1
    exact_mod_cast h
  · rw [Nat.le_sqrt']
    have h : ((d.2.toNat : ℤ)) ^ 2 ≤ ((N : ℕ) : ℤ) := by rw [hcast]; exact hsq
    exact_mod_cast h

/-- **A1, sharp integral form**: a fibre of the norm form has at most `⌊√N⌋` elements.
(For `N = 0` the fibre is empty by `fibre_zero`.) -/
theorem fibreCount_le_natSqrt (N : ℕ) : fibreCount N ≤ Nat.sqrt N := by
  have hfin : (Set.Icc 1 (Nat.sqrt N)).Finite := Set.finite_Icc _ _
  have h := Set.ncard_le_ncard_of_injOn (fun d : ℤ × ℤ => d.2.toNat)
    (fun d hd => fibre_toNat_mem hd) (fibre_injOn_snd_toNat (N : ℤ)) hfin
  have hcard : (Set.Icc 1 (Nat.sqrt N)).ncard = Nat.sqrt N := by
    rw [Set.ncard_Icc_nat]
    omega
  simpa [fibreCount, hcard] using h

/-- **A1** in integral form: `#{d ∈ D : N(d) = N} ≤ ⌊√N⌋ + 1`. -/
theorem fibreCount_le_natSqrt_add_one (N : ℕ) : fibreCount N ≤ Nat.sqrt N + 1 :=
  (fibreCount_le_natSqrt N).trans (Nat.le_add_right _ 1)

/-- **A1, the paper's statement** (Step 5's `#{d ∈ D : N(d) = N} ≤ √N + 1`), for every
`N : ℕ`: real-valued, hence ready to be summed against `N⁻³`. -/
theorem fibreCount_le_sqrt_add_one (N : ℕ) : (fibreCount N : ℝ) ≤ Real.sqrt N + 1 := by
  have h1 : (fibreCount N : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
    have := fibreCount_le_natSqrt_add_one N
    exact_mod_cast this
  have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
  linarith

/-- **A1, weighted form**: the inequality that is summed against `N⁻³`; for `N ≥ 1` the
weight `N⁻³` is nonnegative, so the fibre bound multiplies through. -/
theorem fibreCount_mul_inv_cube_le (N : ℕ) (hN : 1 ≤ N) :
    (fibreCount N : ℝ) * ((N : ℝ) ^ 3)⁻¹ ≤ (Real.sqrt N + 1) * ((N : ℝ) ^ 3)⁻¹ := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hnn : (0 : ℝ) ≤ ((N : ℝ) ^ 3)⁻¹ := by positivity
  exact mul_le_mul_of_nonneg_right (fibreCount_le_sqrt_add_one N) hnn

/-- **A1, weighted form in `zpow`/`rpow` shape**: `(√N+1)·N⁻³ = N^{-5/2} + N⁻³`, so this
is literally the pointwise comparison of the orbit sum with two convergent `p`-series. -/
theorem fibreCount_mul_inv_cube_le_rpow (N : ℕ) (hN : 1 ≤ N) :
    (fibreCount N : ℝ) * (N : ℝ) ^ (-3 : ℤ) ≤
      (N : ℝ) ^ (-(5 / 2) : ℝ) + (N : ℝ) ^ (-3 : ℤ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsplit : (Real.sqrt N + 1) * (N : ℝ) ^ (-3 : ℤ) =
      (N : ℝ) ^ (-(5 / 2) : ℝ) + (N : ℝ) ^ (-3 : ℤ) := by
    have hs : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow N
    have hmul : Real.sqrt (N : ℝ) * (N : ℝ) ^ (-3 : ℤ) = (N : ℝ) ^ (-(5 / 2) : ℝ) := by
      rw [hs, ← Real.rpow_intCast, ← Real.rpow_add hN0]
      norm_num
    rw [add_mul, one_mul, hmul]
  rw [← hsplit]
  exact mul_le_mul_of_nonneg_right (fibreCount_le_sqrt_add_one N) (by positivity)

/-- The bound for an arbitrary integer value of the norm form: for `1 ≤ N`,
`#{d ∈ D : N(d) = N} ≤ ⌊√N⌋`, phrased with the `ℤ`-indexed fibre. -/
theorem fibre_ncard_le_natSqrt {N : ℤ} (hN : 1 ≤ N) : (fibre N).ncard ≤ Nat.sqrt N.toNat := by
  have hcast : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg (by omega)
  have hiff : fibre ((N.toNat : ℕ) : ℤ) = fibre N := by rw [hcast]
  rw [← hiff]
  exact fibreCount_le_natSqrt N.toNat

/-- The paper's own phrasing, "a reduced pair of norm `n` has `q ≤ √n`", directly in
`ℝ`: `q ≤ √(N(d))` for `d ∈ D`. -/
theorem Fund.q_le_sqrt {d : ℤ × ℤ} (hd : Fund d) : (d.2 : ℝ) ≤ Real.sqrt (Nform d) := by
  have hsq : d.2 ^ 2 ≤ Nform d := Fund.q_sq_le hd rfl
  have hq : (0 : ℝ) ≤ (d.2 : ℝ) := by
    have := hd.1
    exact_mod_cast (by omega : (0 : ℤ) ≤ d.2)
  have hsqR : (d.2 : ℝ) ^ 2 ≤ ((Nform d : ℤ) : ℝ) := by exact_mod_cast hsq
  calc (d.2 : ℝ) = Real.sqrt ((d.2 : ℝ) ^ 2) := (Real.sqrt_sq hq).symm
    _ ≤ Real.sqrt ((Nform d : ℤ) : ℝ) := Real.sqrt_le_sqrt hsqR

/-- **A1, sharp real form**: `#{d ∈ D : N(d) = N} ≤ √N`. -/
theorem fibreCount_le_sqrt (N : ℕ) : (fibreCount N : ℝ) ≤ Real.sqrt N := by
  have h1 : (fibreCount N : ℝ) ≤ (Nat.sqrt N : ℝ) := by
    exact_mod_cast fibreCount_le_natSqrt N
  exact h1.trans Real.nat_sqrt_le_real_sqrt

/-- **A1, finite-sum form**: the pointwise bound summed over `1 ≤ N ≤ M`, i.e. the
partial sums of the orbit sum are dominated, term by term, by the two `p`-series
`Σ N^{-5/2} + Σ N^{-3}`. -/
theorem sum_Icc_fibreCount_mul_inv_cube_le (M : ℕ) :
    ∑ N ∈ Finset.Icc 1 M, (fibreCount N : ℝ) * (N : ℝ) ^ (-3 : ℤ)
      ≤ ∑ N ∈ Finset.Icc 1 M, ((N : ℝ) ^ (-(5 / 2) : ℝ) + (N : ℝ) ^ (-3 : ℤ)) :=
  Finset.sum_le_sum fun N hN =>
    fibreCount_mul_inv_cube_le_rpow N (Finset.mem_Icc.1 hN).1

/-- Non-vacuity and sharpness of A1 at `N = 1`: the fibre over `1` is the single pair
`(2,1)`, so `fibreCount 1 = 1 = ⌊√1⌋` and the sharp form `fibreCount N ≤ ⌊√N⌋` is attained. -/
theorem fibre_one : fibre (1 : ℤ) = {(2, 1)} := by
  ext d
  obtain ⟨p, q⟩ := d
  constructor
  · rintro ⟨⟨hq, hpq⟩, hN⟩
    have hsq : q ^ 2 ≤ 1 := Fund.q_sq_le ⟨hq, hpq⟩ hN
    have hq1 : q = 1 := by nlinarith [hsq, hq, mul_self_nonneg (q - 1), mul_self_nonneg (q + 1)]
    subst hq1
    have hpoly : (p - 2) * (p + 1) = 0 := by
      have : p ^ 2 - p * 1 - 1 ^ 2 = 1 := hN
      linear_combination this
    have hp2 : (2 : ℤ) ≤ p := hpq
    rcases mul_eq_zero.1 hpoly with h | h
    · have : p = 2 := by omega
      simp [this]
    · omega
  · intro h
    have h2 : (p, q) = (2, 1) := by simpa using h
    obtain ⟨rfl, rfl⟩ := h2
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [Nform]⟩

end GoldenAmplitude

/-! ## 5. Axiom audit -/

#print axioms GoldenAmplitude.Fund.q_sq_le
#print axioms GoldenAmplitude.Fund.p_unique
#print axioms GoldenAmplitude.fibre_zero
#print axioms GoldenAmplitude.fibre_eq_empty_of_nonpos
#print axioms GoldenAmplitude.Fund.Nform_pos
#print axioms GoldenAmplitude.Fund.one_le_Nform
#print axioms GoldenAmplitude.Fund.fibre_finite
#print axioms GoldenAmplitude.fibre_finite
#print axioms GoldenAmplitude.fibreCount_eq_toFinset_card
#print axioms GoldenAmplitude.fibre_injOn_snd
#print axioms GoldenAmplitude.fibre_injOn_snd_toNat
#print axioms GoldenAmplitude.fibre_toNat_mem
#print axioms GoldenAmplitude.fibreCount_le_natSqrt
#print axioms GoldenAmplitude.fibreCount_le_natSqrt_add_one
#print axioms GoldenAmplitude.fibreCount_le_sqrt_add_one
#print axioms GoldenAmplitude.fibreCount_mul_inv_cube_le
#print axioms GoldenAmplitude.fibreCount_mul_inv_cube_le_rpow
#print axioms GoldenAmplitude.fibre_ncard_le_natSqrt
#print axioms GoldenAmplitude.Fund.q_le_sqrt
#print axioms GoldenAmplitude.fibreCount_le_sqrt
#print axioms GoldenAmplitude.sum_Icc_fibreCount_mul_inv_cube_le
#print axioms GoldenAmplitude.fibre_one
