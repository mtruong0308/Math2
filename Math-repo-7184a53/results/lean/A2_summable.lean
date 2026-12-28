/-
  Theorem 13.1 of `results/tex/rapidity.tex` (`thm:amplitude`), **Step 4, piece A2**:
  summability of the orbit sum.

  The paper's Step 4 (equation (12.5)) needs
  `Σ_{d ∈ D} Q_∞(d)^{-3} = (2φ/√5)^{-3} Σ_{d ∈ D} N(d)^{-3} < ∞`,
  the `d`-sum being indexed by the fundamental domain `D = {q ≥ 1, p ≥ 2q}` of the
  renormalisation `M = [[2,1],[1,1]]`.  This file proves that convergence.

  Nothing here is a statement about a limit in `T`: A2 is exactly the summability
  input of Step 4, namely that the orbit sum displayed in (12.5) is absolutely
  convergent, so that `Σ_{d}` may be interchanged with the `T → ∞` limit later.

  **Unconditional.**  The only input that ever had to be assumed was the fibre bound
  of **A1** (`#{d ∈ D : N(d) = N} ≤ √N + 1`).  A1 has landed (member m1,
  `.ultramath/smxls1zqg/m1/A1_fibre_bound.lean`); its proof is copied verbatim into
  section 2b here (with the definitions `fibre`, `fibreCount` of section 2), so every
  statement in section 5 is hypothesis-free.  Section 4 keeps the same statements
  in "kernel" form, taking the fibre bound as an explicit hypothesis
  `hfib : ∀ N ≥ 1, (fibreCount N : ℝ) ≤ Real.sqrt N + 1`, which is what A1 supplies;
  the suffix is `_of_fibreBound`.

  Main statements (all unconditional, section 5).

  * `fibre`, `fibreCount` (member m1's definitions, copied) : the fibres of `Nform` on
    `D` are finite (`Fund.fibre_finite`), and `fibreCount` is their cardinality.
  * `fibreCount_le_sqrt_add_one` : A1's bound, `fibreCount N ≤ √N + 1` (all `N : ℕ`).
  * `Fund.Nform_pos`, `Fund.one_le_Nform` : `N(d) ≥ 1` on `D` (so `N(d)^{-3}` is
    legitimate there and the fibres are indexed by `ℕ`).
  * `summable_fibreSeries` : `Σ_N #{d ∈ D : N(d) = N+1} · (N+1)^{-3}` converges (the
    shifted index, see `fibreSeries`); the comparison is `(√n+1)/n³ = n^{-5/2} + n^{-3}`
    and both `p`-series converge (`Real.summable_nat_rpow_inv` at `p = 5/2` and `p = 3`).
  * `summable_fibreCount_mul_inv_cube` : the brief's literal
    `Summable (fun N => (fibreCount N : ℝ) * N^{-3})`.
  * `summable_nform_inv_cube` : **`Σ_{d ∈ D} N(d)^{-3}` converges**, as a `Summable`
    over the subtype `{d : ℤ × ℤ // Fund d}` — the fibration of `D` over `Nform`
    (`summable_partition`) is what turns the fibre bound into the statement.
  * `summable_Qinf_inv_cube` : **`Σ_{d ∈ D} Q_∞(d)^{-3}` converges**, the sum that
    appears in (12.5), via `Qinf_cube_eq` and the constant `(2φ/√5)^{-3}`.
  * `tsum_Qinf_inv_cube_eq` : the second `=` of (12.5),
    `Σ_d Q_∞(d)^{-3} = (2φ/√5)^{-3} Σ_d N(d)^{-3}`.
  * `summable_nform_inv_pow` (`k ≥ 3`) and `summable_of_le_nform_inv_cube` : the
    corollaries A3/A4 need to sum their per-orbit tail `C(d)`.

  The definitions `Fund`, `Nform`, `X`, `A`, `Q`, `Qinf`, `invS5`, `φ`-arithmetic
  `sq5 … phi_sq'`, and the theorems `Fund.q_sq_le`, `Fund.p_unique`,
  `Fund.fibre_finite`, `Qinf_eq`, `Qinf_eq_paper`, `Qinf_cube_eq` are copied
  **verbatim** from `results/lean/amplitude_phi.lean` (names, values and conventions
  identical); `fibre`, `fibreCount` and the fibre bound of section 2b are member m1's
  (piece A1), also copied verbatim.
-/
import Mathlib

open Real Filter
open scoped goldenRatio Topology

namespace GoldenAmplitude

/-! ## 0. `φ`, `√5` and the division-free form of `1/√5`
(copied verbatim from `amplitude_phi.lean`, section 0) -/

theorem sq5 : Real.sqrt 5 ^ 2 = 5 := by
  rw [sq]; exact Real.mul_self_sqrt (by norm_num)

theorem sqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)

theorem sqrt5_eq : Real.sqrt 5 = 2 * φ - 1 := by
  have h : φ = (1 + Real.sqrt 5) / 2 := rfl
  linarith

theorem sqrt5_ne_zero : (Real.sqrt 5 : ℝ) ≠ 0 := ne_of_gt sqrt5_pos

theorem phi_pos : (0 : ℝ) < φ := goldenRatio_pos

theorem phi_lt_two : φ < 2 := goldenRatio_lt_two

theorem one_lt_phi : (1 : ℝ) < φ := one_lt_goldenRatio

theorem phi_ne_zero : (φ : ℝ) ≠ 0 := goldenRatio_ne_zero

theorem phi_sq' : φ ^ 2 = φ + 1 := goldenRatio_sq

/-- `1/√5` in the form `(2φ-1)/5`, which keeps every identity below division-free. -/
noncomputable def invS5 : ℝ := (2 * φ - 1) / 5

theorem invS5_eq : invS5 = 1 / Real.sqrt 5 := by
  rw [invS5, ← sqrt5_eq]
  field_simp
  exact sq5

theorem invS5_pos : 0 < invS5 := by
  rw [invS5_eq]; positivity

/-! ## 1. The fundamental domain, the weight and its limit
(copied verbatim from `amplitude_phi.lean`, sections 2, 3 and 6) -/

/-- The fundamental domain `D = {q ≥ 1, p ≥ 2q}` of the paper. -/
def Fund (v : ℤ × ℤ) : Prop := 1 ≤ v.2 ∧ 2 * v.2 ≤ v.1

/-- The paper's `x = p - φq`. -/
noncomputable def X (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) - φ * (v.2 : ℝ)

/-- `p + φq`, the paper's numerator in `z = (p+φq)/(p-φq)`. -/
noncomputable def A (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) + φ * (v.2 : ℝ)

/-- The paper's weight `q(p,q) = p² - φ²q²`, which is `A v * X v`. -/
noncomputable def Q (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) ^ 2 - φ ^ 2 * (v.2 : ℝ) ^ 2

/-- The paper's `Q_∞ = Q + x²/√5`, the limit of the weight along the orbit. -/
noncomputable def Qinf (v : ℤ × ℤ) : ℝ := Q v + X v ^ 2 * invS5

/-- The norm form `N(p,q) = p² - pq - q²` of `Z[φ]`. -/
def Nform (v : ℤ × ℤ) : ℤ := v.1 ^ 2 - v.1 * v.2 - v.2 ^ 2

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

/-- The fibre of the norm over a value `N` in the fundamental domain is finite: the
paper's justification that "summing over the orbits is legitimate". -/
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

/-- **Equation (12.3)**: `Q_∞ = (2φ/√5)·N`. -/
theorem Qinf_eq (v : ℤ × ℤ) :
    Qinf v = 2 * φ * ((Nform v : ℤ) : ℝ) * invS5 := by
  obtain ⟨p, q⟩ := v
  simp only [Qinf, Q, X, Nform, invS5]
  push_cast
  linear_combination (-((p:ℝ)^2 / 5) + Real.sqrt 5 * (q:ℝ)^2 / 20 + (q:ℝ)^2 / 20) * sq5

/-- **Equation (12.3)** in the paper's notation: `Q_∞ = 2φN/√5`. -/
theorem Qinf_eq_paper (v : ℤ × ℤ) :
    Qinf v = 2 * φ * ((Nform v : ℤ) : ℝ) / Real.sqrt 5 := by
  rw [Qinf_eq, invS5_eq]
  ring

/-- The normalised weight: `Q_∞(d)^{-3} = (2φ/√5)^{-3}·N(d)^{-3}`, the passage from
the chamber sum to the orbit sum in equation (12.5) of the paper. -/
theorem Qinf_cube_eq {v : ℤ × ℤ} (hN : ((Nform v : ℤ) : ℝ) ≠ 0) :
    (Qinf v)⁻¹ ^ 3 = (2 * φ / Real.sqrt 5)⁻¹ ^ 3 * (((Nform v : ℤ) : ℝ))⁻¹ ^ 3 := by
  have hs : (Real.sqrt 5 : ℝ) ≠ 0 := sqrt5_ne_zero
  have hp : (φ : ℝ) ≠ 0 := phi_ne_zero
  rw [Qinf_eq_paper]
  field_simp

/-! ## 2. The fibres of the norm form on the fundamental domain

The definitions `fibre`, `fibreCount` and the lemmas `mem_fibre`, `fibre_zero`,
`Fund.Nform_pos`, `Fund.one_le_Nform`, `fibre_eq_empty_of_nonpos`, `fibre_finite`,
`fibreCount_eq_toFinset_card` and the fibre bound of section 2b are **member m1's**
(piece A1, `.ultramath/smxls1zqg/m1/A1_fibre_bound.lean`), copied verbatim so that
this file is self-contained; they are not original to A2.  `Fund.p_unique` is
copied verbatim from `results/lean/amplitude_phi.lean`. -/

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

theorem fibre_finite (N : ℤ) : (fibre N).Finite := Fund.fibre_finite N

/-- `fibreCount N` is the cardinality of a finite set, i.e. the honest
`#{d ∈ D : N(d) = N}`. -/
theorem fibreCount_eq_toFinset_card (N : ℕ) :
    fibreCount N = (fibre_finite (N : ℤ)).toFinset.card :=
  Set.ncard_eq_toFinset_card _ _

theorem fibreCount_nonneg (N : ℕ) : (0 : ℝ) ≤ (fibreCount N : ℝ) := Nat.cast_nonneg _

theorem inv_cube_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 hx) 3

/-! ## 2b. The fibre bound of A1 (member m1), copied verbatim

`#{d ∈ D : N(d) = N} ≤ ⌊√N⌋ ≤ √N + 1`: the injection `d ↦ d.2` of a fibre into
`{q : q² ≤ N}`, using `Fund.q_sq_le` (so `q² ≤ N`) and `Fund.p_unique` (so `q`
determines `d`). -/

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

/-! ## 3. The comparison series over `ℕ`: `Σ_N (√N + 1) N^{-3} < ∞` -/

/-- `(√x + 1)/x³ = x^{-5/2} + x^{-3}`: the sharp form of the comparison used in
Step 4 (the weaker `√x ≤ x` would do, but this is the paper's exponent `-3`
against the fibre bound `√N + 1`). -/
theorem sqrt_mul_inv_cube (x : ℝ) (hx : 0 < x) :
    Real.sqrt x * (x⁻¹ ^ 3) = (x ^ ((5 : ℝ) / 2))⁻¹ := by
  have h3 : x⁻¹ ^ 3 = x ^ (-(3 : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast]
    have e : ((3 : ℕ) : ℝ) = (3 : ℝ) := rfl
    rw [e, ← Real.rpow_neg hx.le]
  rw [h3, Real.sqrt_eq_rpow, ← Real.rpow_add hx]
  have e2 : (1 : ℝ) / 2 + -(3 : ℝ) = -((5 : ℝ) / 2) := by norm_num
  rw [e2, Real.rpow_neg hx.le]

/-- The `p`-series with summand `(n+1)^{-p}`: summability of a shifted `p`-series. -/
theorem summable_shifted_rpow_inv (p : ℝ) (hp : 1 < p) :
    Summable (fun N : ℕ => ((((N + 1 : ℕ)) : ℝ) ^ p)⁻¹) := by
  have h : Summable (fun n : ℕ => (((n : ℕ) : ℝ) ^ p)⁻¹) :=
    (Real.summable_nat_rpow_inv (p := p)).mpr hp
  simpa [Function.comp_def] using h.comp_injective Nat.succ_injective

/-- The comparison series for the fibre counts, `Σ_N #{d ∈ D : N(d) = N+1}·(N+1)^{-3}`;
the index is shifted by one so that every norm that occurs is `≥ 1`. -/
noncomputable def fibreSeries (N : ℕ) : ℝ :=
  (fibreCount (N + 1) : ℝ) * ((((N + 1 : ℕ)) : ℝ)⁻¹ ^ 3)

theorem fibreSeries_nonneg (N : ℕ) : 0 ≤ fibreSeries N :=
  mul_nonneg (fibreCount_nonneg _) (inv_cube_nonneg (Nat.cast_nonneg _))

/-- `Σ_N (√(N+1)+1)(N+1)^{-3} < ∞`: the comparison series for the fibre counts. -/
theorem summable_sqrt_add_one_mul_inv_cube :
    Summable (fun N : ℕ =>
      (Real.sqrt ((((N + 1 : ℕ)) : ℝ)) + 1) * ((((N + 1 : ℕ)) : ℝ)⁻¹ ^ 3)) := by
  have hB : Summable (fun N : ℕ => ((((N + 1 : ℕ)) : ℝ)⁻¹ ^ 3)) := by
    have h := summable_shifted_rpow_inv (3 : ℝ) (by norm_num)
    simpa [inv_pow, Real.rpow_natCast] using h
  have hcomp : Summable (fun N : ℕ =>
      ((((N + 1 : ℕ)) : ℝ) ^ ((5 : ℝ) / 2))⁻¹ + ((((N + 1 : ℕ)) : ℝ)⁻¹ ^ 3)) :=
    (summable_shifted_rpow_inv ((5 : ℝ) / 2) (by norm_num)).add hB
  refine Summable.of_nonneg_of_le (fun N => ?_) (fun N => ?_) hcomp
  · refine mul_nonneg ?_ (inv_cube_nonneg (Nat.cast_nonneg _))
    have := Real.sqrt_nonneg ((((N + 1 : ℕ)) : ℝ))
    linarith
  · have h : (0 : ℝ) < (((N + 1 : ℕ)) : ℝ) := by positivity
    have key : (Real.sqrt ((((N + 1 : ℕ)) : ℝ)) + 1) * ((((N + 1 : ℕ)) : ℝ)⁻¹ ^ 3)
        = (Real.sqrt ((((N + 1 : ℕ)) : ℝ)) * ((((N + 1 : ℕ)) : ℝ)⁻¹ ^ 3))
          + ((((N + 1 : ℕ)) : ℝ)⁻¹ ^ 3) := by ring
    rw [key, sqrt_mul_inv_cube _ h]

/-- **A2, comparison step**: the fibre-count series converges, given the fibre bound
`#{d ∈ D : N(d) = N} ≤ √N + 1`. -/
theorem summable_fibreSeries_of_fibreBound
    (hfib : ∀ N : ℕ, 1 ≤ N → (fibreCount N : ℝ) ≤ Real.sqrt N + 1) :
    Summable fibreSeries := by
  refine Summable.of_nonneg_of_le fibreSeries_nonneg (fun N => ?_)
    summable_sqrt_add_one_mul_inv_cube
  have h1 : (fibreCount (N + 1) : ℝ) ≤ Real.sqrt ((((N + 1 : ℕ)) : ℝ)) + 1 :=
    hfib (N + 1) (Nat.le_add_left 1 N)
  have h2 : (0 : ℝ) ≤ ((((N + 1 : ℕ)) : ℝ)⁻¹ ^ 3) := by positivity
  exact mul_le_mul_of_nonneg_right h1 h2

/-! ## 4. Summability over the fundamental domain -/

/-- The `tsum` of a function that is constant on a finite set. -/
theorem tsum_subtype_eq_ncard_mul {α : Type*} (s : Set α) (hs : s.Finite) (g : α → ℝ) (c : ℝ)
    (hg : ∀ x ∈ s, g x = c) : (∑' x : s, g x) = (s.ncard : ℝ) * c := by
  have h : (fun x : s => g x) = (fun _ : s => c) := by funext x; exact hg x.1 x.2
  rw [h]
  have : Finite s := hs.to_subtype
  have : Fintype s := Fintype.ofFinite s
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]
  simp [nsmul_eq_mul]

/-- `fibreCount 0 = 0`: on `D` the norm form is positive, so no reduced pair has norm `0`.
This lets the fibre-count series be stated with the unshifted index `N`. -/
theorem fibreCount_zero : fibreCount 0 = 0 := by
  have h : fibreCount 0 = (fibre (0 : ℤ)).ncard := rfl
  rw [h, fibre_zero, Set.ncard_empty]

/-- **A2, the brief's literal form**: `Summable (fun N => (fibreCount N : ℝ) * N^{-3})`, with
the unshifted index.  (`fibreCount 0 = 0` by `fibreCount_zero`, so this is the shifted series
of `summable_fibreSeries_of_fibreBound` with a zero prepended.) -/
theorem summable_fibreCount_mul_inv_cube_of_fibreBound
    (hfib : ∀ N : ℕ, 1 ≤ N → (fibreCount N : ℝ) ≤ Real.sqrt N + 1) :
    Summable (fun N : ℕ => (fibreCount N : ℝ) * (((N : ℕ)) : ℝ)⁻¹ ^ 3) := by
  have hshift : Summable
      (fun n : ℕ => (fibreCount (n + 1) : ℝ) * ((((n + 1 : ℕ)) : ℝ)⁻¹ ^ 3)) :=
    summable_fibreSeries_of_fibreBound hfib
  exact (summable_nat_add_iff (f := fun N : ℕ =>
    (fibreCount N : ℝ) * (((N : ℕ)) : ℝ)⁻¹ ^ 3) 1).mp hshift

/-- **A2, main theorem**: the orbit sum `Σ_{d ∈ D} N(d)^{-3}` converges, where `D` is the
fundamental domain of the renormalisation `M` and `N(p,q) = p² - pq - q²`.

This is the `d`-sum of equation (12.5) in the form in which Step 4 uses it: absolutely
convergent, hence interchangeable with the `T → ∞` limit of Step 4.  The proof fibrates
`D` over the value of `Nform` (`summable_partition`), uses that each fibre is finite
(`Fund.fibre_finite`) and bounds the fibre sums by the convergent comparison series
`Σ_N (√N+1)N^{-3}` of the hypothesis `hfib` (A1). -/
theorem summable_nform_inv_cube_of_fibreBound
    (hfib : ∀ N : ℕ, 1 ≤ N → (fibreCount N : ℝ) ≤ Real.sqrt N + 1) :
    Summable (fun d : {d : ℤ × ℤ // Fund d} => ((Nform d.1 : ℝ))⁻¹ ^ 3) := by
  classical
  set f : {d : ℤ × ℤ // Fund d} → ℝ := fun d => ((Nform d.1 : ℝ))⁻¹ ^ 3 with hf
  have hf_nonneg : ∀ d, 0 ≤ f d := by
    intro d
    have hpos : (0 : ℝ) ≤ ((Nform d.1 : ℤ) : ℝ) := by
      have := Fund.Nform_pos d.2
      exact_mod_cast le_of_lt this
    have := inv_cube_nonneg hpos
    simpa [hf] using this
  set S : ℕ → Set {d : ℤ × ℤ // Fund d} :=
    fun N => {d | Nform d.1 = (((N + 1 : ℕ)) : ℤ)} with hS
  -- each fibre is finite
  have hfin : ∀ N : ℕ, (S N).Finite := by
    intro N
    have hbase : ({d : ℤ × ℤ | Fund d ∧ Nform d = (((N + 1 : ℕ)) : ℤ)}).Finite :=
      Fund.fibre_finite _
    have hpre : (Subtype.val ⁻¹' {d : ℤ × ℤ | Fund d ∧ Nform d = (((N + 1 : ℕ)) : ℤ)}).Finite :=
      hbase.preimage (f := (Subtype.val : {d : ℤ × ℤ // Fund d} → ℤ × ℤ))
        (fun a _ b _ h => Subtype.ext h)
    have hset : (Subtype.val ⁻¹' {d : ℤ × ℤ | Fund d ∧ Nform d = (((N + 1 : ℕ)) : ℤ)})
        = S N := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hS]
      exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
    rwa [hset] at hpre
  -- the fibres partition the fundamental domain
  have hpart : ∀ i : {d : ℤ × ℤ // Fund d}, ∃! j : ℕ, i ∈ S j := by
    intro i
    obtain ⟨d, hd⟩ := i
    have hpos : 0 < Nform d := Fund.Nform_pos hd
    have htoNat : ((Nform d).toNat : ℤ) = Nform d := Int.toNat_of_nonneg hpos.le
    have hge1 : 1 ≤ (Nform d).toNat := by
      have : (1 : ℤ) ≤ ((Nform d).toNat : ℤ) := by rw [htoNat]; omega
      exact_mod_cast this
    refine ⟨(Nform d).toNat - 1, ?_, ?_⟩
    · show Nform d = ((((Nform d).toNat - 1) + 1 : ℕ) : ℤ)
      rw [Nat.sub_add_cancel hge1, htoNat]
    · intro j hj
      have h1 : Nform d = ((j + 1 : ℕ) : ℤ) := hj
      have h2 : (Nform d).toNat = j + 1 := by
        rw [h1, Int.toNat_natCast]
      omega
  refine (summable_partition (f := f) hf_nonneg hpart).mpr ⟨?_, ?_⟩
  · intro N
    exact (hfin N).summable f
  · -- the fibre sums are bounded by the fibre-count series
    have hv : ∀ N : ℕ,
        (∑' i : S N, f i) = ((S N).ncard : ℝ) * ((((N + 1 : ℕ)) : ℝ)⁻¹ ^ 3) := by
      intro N
      refine tsum_subtype_eq_ncard_mul (S N) (hfin N) f _ (fun x hx => ?_)
      have hx' : Nform x.1 = (((N + 1 : ℕ)) : ℤ) := by simpa [hS] using hx
      simp only [hf]
      show ((Nform x.1 : ℝ))⁻¹ ^ 3 = ((((N + 1 : ℕ)) : ℝ))⁻¹ ^ 3
      rw [hx']
      push_cast
      rfl
    have hcard : ∀ N : ℕ, (S N).ncard ≤ fibreCount (N + 1) := by
      intro N
      have himg : Subtype.val '' (S N)
          ⊆ {d : ℤ × ℤ | Fund d ∧ Nform d = (((N + 1 : ℕ)) : ℤ)} := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
      calc (S N).ncard = (Subtype.val '' (S N)).ncard :=
            (Set.InjOn.ncard_image (f := (Subtype.val : {d : ℤ × ℤ // Fund d} → ℤ × ℤ))
              (fun a _ b _ h => Subtype.ext h)).symm
        _ ≤ _ := Set.ncard_le_ncard himg (Fund.fibre_finite _)
        _ = fibreCount (N + 1) := rfl
    refine Summable.of_nonneg_of_le (fun N => ?_) (fun N => ?_) (summable_fibreSeries_of_fibreBound hfib)
    · rw [hv N]
      exact mul_nonneg (Nat.cast_nonneg _) (inv_cube_nonneg (Nat.cast_nonneg _))
    · rw [hv N, fibreSeries]
      refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard N)
        (inv_cube_nonneg (Nat.cast_nonneg _))

/-- `N(d) ≥ 1` on the fundamental domain, in `ℝ` (A1's integral form `Fund.one_le_Nform`,
cast). -/
theorem one_le_nform {d : ℤ × ℤ} (hd : Fund d) : (1 : ℝ) ≤ ((Nform d : ℤ) : ℝ) := by
  have h := hd.one_le_Nform
  exact_mod_cast h

theorem nform_ne_zero_of_fund {d : ℤ × ℤ} (hd : Fund d) : ((Nform d : ℤ) : ℝ) ≠ 0 := by
  have h : (0 : ℝ) < ((Nform d : ℤ) : ℝ) := by
    have := Fund.Nform_pos hd
    exact_mod_cast this
  exact ne_of_gt h

/-- The exponent-`k` version: for every `k ≥ 3`, `Σ_{d ∈ D} N(d)^{-k}` converges.  Since
`N(d) ≥ 1` on `D`, this follows from the `k = 3` case; it is the form in which the
per-orbit tail `C(d)` of Step 4 (piece A3) is dominated. -/
theorem summable_nform_inv_pow_of_fibreBound
    (hfib : ∀ N : ℕ, 1 ≤ N → (fibreCount N : ℝ) ≤ Real.sqrt N + 1) {k : ℕ} (hk : 3 ≤ k) :
    Summable (fun d : {d : ℤ × ℤ // Fund d} => ((Nform d.1 : ℝ))⁻¹ ^ k) := by
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    (summable_nform_inv_cube_of_fibreBound hfib)
  · exact pow_nonneg (inv_nonneg.2 (by linarith [one_le_nform d.2])) k
  · exact pow_le_pow_of_le_one (by have := one_le_nform d.2; positivity)
      (inv_le_one_of_one_le₀ (one_le_nform d.2)) hk

/-- **Domination corollary for Step 4's tail bound (A3)**: a nonnegative family `C d` over
the fundamental domain dominated by a constant times `N(d)^{-3}` is summable. -/
theorem summable_of_le_nform_inv_cube_of_fibreBound
    (hfib : ∀ N : ℕ, 1 ≤ N → (fibreCount N : ℝ) ≤ Real.sqrt N + 1)
    {C : {d : ℤ × ℤ // Fund d} → ℝ} (hC : ∀ d, 0 ≤ C d) {c : ℝ}
    (h : ∀ d, C d ≤ c * ((Nform d.1 : ℝ))⁻¹ ^ 3) : Summable C :=
  Summable.of_nonneg_of_le hC h (Summable.mul_left c (summable_nform_inv_cube_of_fibreBound hfib))

/-- **A2, paper form**: `Σ_{d ∈ D} Q_∞(d)^{-3}` converges.  By (12.3),
`Q_∞(d)^{-3} = (2φ/√5)^{-3} N(d)^{-3}` with a constant independent of `d`, so this is
the orbit sum displayed in (12.5). -/
theorem summable_Qinf_inv_cube_of_fibreBound
    (hfib : ∀ N : ℕ, 1 ≤ N → (fibreCount N : ℝ) ≤ Real.sqrt N + 1) :
    Summable (fun d : {d : ℤ × ℤ // Fund d} => (Qinf d.1)⁻¹ ^ 3) := by
  have hmain := summable_nform_inv_cube_of_fibreBound hfib
  have hconst :
      (fun d : {d : ℤ × ℤ // Fund d} => (Qinf d.1)⁻¹ ^ 3)
        = fun d => (2 * φ / Real.sqrt 5)⁻¹ ^ 3 * ((Nform d.1 : ℝ))⁻¹ ^ 3 := by
    funext d
    exact Qinf_cube_eq (v := d.1) (nform_ne_zero_of_fund d.2)
  rw [hconst]
  exact Summable.mul_left _ hmain

/-- **Equation (12.5), second identity**, at the level of the sum: the orbit sum of the
true weights is the constant `(2φ/√5)^{-3}` times the orbit sum of `N(d)^{-3}`. -/
theorem tsum_Qinf_inv_cube_eq_of_fibreBound
    (hfib : ∀ N : ℕ, 1 ≤ N → (fibreCount N : ℝ) ≤ Real.sqrt N + 1) :
    (∑' d : {d : ℤ × ℤ // Fund d}, (Qinf d.1)⁻¹ ^ 3)
      = (2 * φ / Real.sqrt 5)⁻¹ ^ 3
        * (∑' d : {d : ℤ × ℤ // Fund d}, ((Nform d.1 : ℝ))⁻¹ ^ 3) := by
  have hmain := summable_nform_inv_cube_of_fibreBound hfib
  rw [← Summable.tsum_mul_left ((2 * φ / Real.sqrt 5)⁻¹ ^ 3) hmain]
  exact tsum_congr (fun d => Qinf_cube_eq (v := d.1) (nform_ne_zero_of_fund d.2))

/-! ## 5. A2 with A1 discharged

A1's fibre bound is `fibreCount_le_sqrt_add_one` of section 2b (member m1's proof, copied
verbatim).  Instantiating the kernels of section 4 with it makes every statement below
unconditional: no hypothesis remains, and the only inputs are the copied definitions and
the theorems copied from `amplitude_phi.lean`. -/

/-- **A2, unconditional**: the fibre-count series converges. -/
theorem summable_fibreSeries : Summable fibreSeries :=
  summable_fibreSeries_of_fibreBound (fun N _ => fibreCount_le_sqrt_add_one N)

/-- **A2, unconditional, the brief's literal form**:
`Summable (fun N => (fibreCount N : ℝ) * N^{-3})`. -/
theorem summable_fibreCount_mul_inv_cube :
    Summable (fun N : ℕ => (fibreCount N : ℝ) * (((N : ℕ)) : ℝ)⁻¹ ^ 3) :=
  summable_fibreCount_mul_inv_cube_of_fibreBound (fun N _ => fibreCount_le_sqrt_add_one N)

/-- **A2, unconditional, main theorem**: `Σ_{d ∈ D} N(d)^{-3}` converges. -/
theorem summable_nform_inv_cube :
    Summable (fun d : {d : ℤ × ℤ // Fund d} => ((Nform d.1 : ℝ))⁻¹ ^ 3) :=
  summable_nform_inv_cube_of_fibreBound (fun N _ => fibreCount_le_sqrt_add_one N)

/-- **A2, unconditional, paper form**: `Σ_{d ∈ D} Q_∞(d)^{-3}` converges. -/
theorem summable_Qinf_inv_cube :
    Summable (fun d : {d : ℤ × ℤ // Fund d} => (Qinf d.1)⁻¹ ^ 3) :=
  summable_Qinf_inv_cube_of_fibreBound (fun N _ => fibreCount_le_sqrt_add_one N)

/-- **Equation (12.5)**, unconditionally: `Σ_d Q_∞(d)^{-3} = (2φ/√5)^{-3} Σ_d N(d)^{-3}`. -/
theorem tsum_Qinf_inv_cube_eq :
    (∑' d : {d : ℤ × ℤ // Fund d}, (Qinf d.1)⁻¹ ^ 3)
      = (2 * φ / Real.sqrt 5)⁻¹ ^ 3
        * (∑' d : {d : ℤ × ℤ // Fund d}, ((Nform d.1 : ℝ))⁻¹ ^ 3) :=
  tsum_Qinf_inv_cube_eq_of_fibreBound (fun N _ => fibreCount_le_sqrt_add_one N)

/-- **A2, unconditional, exponent `k ≥ 3`**: `Σ_{d ∈ D} N(d)^{-k}` converges. -/
theorem summable_nform_inv_pow {k : ℕ} (hk : 3 ≤ k) :
    Summable (fun d : {d : ℤ × ℤ // Fund d} => ((Nform d.1 : ℝ))⁻¹ ^ k) :=
  summable_nform_inv_pow_of_fibreBound (fun N _ => fibreCount_le_sqrt_add_one N) hk

/-- **A2, unconditional, domination form** for A3/A4's per-orbit tail `C(d)`. -/
theorem summable_of_le_nform_inv_cube
    {C : {d : ℤ × ℤ // Fund d} → ℝ} (hC : ∀ d, 0 ≤ C d) {c : ℝ}
    (h : ∀ d, C d ≤ c * ((Nform d.1 : ℝ))⁻¹ ^ 3) : Summable C :=
  summable_of_le_nform_inv_cube_of_fibreBound (fun N _ => fibreCount_le_sqrt_add_one N) hC h

end GoldenAmplitude

/-! ## 6. Axiom audit -/

#print axioms GoldenAmplitude.sq5
#print axioms GoldenAmplitude.sqrt5_pos
#print axioms GoldenAmplitude.sqrt5_eq
#print axioms GoldenAmplitude.sqrt5_ne_zero
#print axioms GoldenAmplitude.phi_pos
#print axioms GoldenAmplitude.phi_lt_two
#print axioms GoldenAmplitude.one_lt_phi
#print axioms GoldenAmplitude.phi_ne_zero
#print axioms GoldenAmplitude.phi_sq'
#print axioms GoldenAmplitude.invS5_eq
#print axioms GoldenAmplitude.invS5_pos
#print axioms GoldenAmplitude.Fund.q_sq_le
#print axioms GoldenAmplitude.Fund.fibre_finite
#print axioms GoldenAmplitude.Qinf_eq
#print axioms GoldenAmplitude.Qinf_eq_paper
#print axioms GoldenAmplitude.Qinf_cube_eq
#print axioms GoldenAmplitude.mem_fibre
#print axioms GoldenAmplitude.fibre_zero
#print axioms GoldenAmplitude.Fund.Nform_pos
#print axioms GoldenAmplitude.Fund.one_le_Nform
#print axioms GoldenAmplitude.fibre_eq_empty_of_nonpos
#print axioms GoldenAmplitude.fibre_finite
#print axioms GoldenAmplitude.fibreCount_eq_toFinset_card
#print axioms GoldenAmplitude.fibreCount_nonneg
#print axioms GoldenAmplitude.inv_cube_nonneg
#print axioms GoldenAmplitude.Fund.p_unique
#print axioms GoldenAmplitude.fibre_injOn_snd
#print axioms GoldenAmplitude.fibre_injOn_snd_toNat
#print axioms GoldenAmplitude.fibre_toNat_mem
#print axioms GoldenAmplitude.fibreCount_le_natSqrt
#print axioms GoldenAmplitude.fibreCount_le_natSqrt_add_one
#print axioms GoldenAmplitude.fibreCount_le_sqrt_add_one
#print axioms GoldenAmplitude.sqrt_mul_inv_cube
#print axioms GoldenAmplitude.summable_shifted_rpow_inv
#print axioms GoldenAmplitude.fibreSeries_nonneg
#print axioms GoldenAmplitude.summable_sqrt_add_one_mul_inv_cube
#print axioms GoldenAmplitude.summable_fibreSeries_of_fibreBound
#print axioms GoldenAmplitude.tsum_subtype_eq_ncard_mul
#print axioms GoldenAmplitude.fibreCount_zero
#print axioms GoldenAmplitude.summable_fibreCount_mul_inv_cube_of_fibreBound
#print axioms GoldenAmplitude.summable_nform_inv_cube_of_fibreBound
#print axioms GoldenAmplitude.one_le_nform
#print axioms GoldenAmplitude.nform_ne_zero_of_fund
#print axioms GoldenAmplitude.summable_nform_inv_pow_of_fibreBound
#print axioms GoldenAmplitude.summable_of_le_nform_inv_cube_of_fibreBound
#print axioms GoldenAmplitude.summable_Qinf_inv_cube_of_fibreBound
#print axioms GoldenAmplitude.tsum_Qinf_inv_cube_eq_of_fibreBound
#print axioms GoldenAmplitude.summable_fibreSeries
#print axioms GoldenAmplitude.summable_fibreCount_mul_inv_cube
#print axioms GoldenAmplitude.summable_nform_inv_cube
#print axioms GoldenAmplitude.summable_Qinf_inv_cube
#print axioms GoldenAmplitude.tsum_Qinf_inv_cube_eq
#print axioms GoldenAmplitude.summable_nform_inv_pow
#print axioms GoldenAmplitude.summable_of_le_nform_inv_cube
