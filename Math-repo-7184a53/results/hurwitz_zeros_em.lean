/-
# Euler–Maclaurin for the Riemann zeta function: the target, and the rational
  arithmetic that the target reduces to

This file is the *statement layer* of the Euler–Maclaurin (EM) route to rigorous
numerics for `ζ`.  Mathlib (checked: no `eulermaclaurin`/`euler_maclaurin`
anywhere in the library) has no Euler–Maclaurin summation, so no ζ value away from
`Re s > 1` can currently be evaluated in Lean.  The purpose of this file is

1. to fix the *objects* (`rise`, `emMain`, `emBound`) as definitions, so that a
   future proof has something precise to prove;
2. to state the theorem that is missing, `EulerMaclaurinZeta N K`, as a `Prop`
   (a `def`, not an axiom — nothing here assumes it);
3. to prove, unconditionally, the elementary estimates that make the *error
   budget* of the route a pure rational computation: the rising-factorial size
   bound `‖(s)_m‖ ≤ (‖s‖ + m)^m`, its concrete instance at `s = 1/2 + 39.5 i`,
   and `‖n^{-s}‖ = n^{-Re s}`.

The formula encoded in `emMain`/`emBound` is (for `0 < Re s`, `s ≠ 1`)

  ζ(s) = ∑_{n=1}^{N-1} n^{-s} + N^{-s}/2 + N^{1-s}/(s-1)
          + ∑_{k=1}^{K} (B_{2k}/(2k)!) (s)_{2k-1} N^{-s-2k+1} + R,

  |R| ≤ |B_{2K+2}/(2K+2)!| |(s)_{2K+2}| N^{-Re s-2K-1} / (Re s + 2K+1),

with `(s)_m = s(s+1)⋯(s+m-1)` the *rising* factorial and `B_n` Mathlib's
`bernoulli n` (so `B_2 = 1/6`, `B_4 = -1/30`, ...).  Both the identity and the
bound were checked numerically to 40 digits; see `report.md`.
-/
import Mathlib

namespace EMZeta

open Complex

/-! ## 1.  The rising factorial -/

/-- `rise s m = (s)_m = s (s+1) ⋯ (s+m-1)`, the rising factorial. -/
noncomputable def rise (s : ℂ) (m : ℕ) : ℂ := ∏ j ∈ Finset.range m, (s + j)

@[simp]
theorem rise_zero (s : ℂ) : rise s 0 = 1 := by simp [rise]

theorem rise_succ (s : ℂ) (m : ℕ) : rise s (m + 1) = rise s m * (s + m) := by
  simp [rise, Finset.prod_range_succ]

/-! ## 2.  The Euler–Maclaurin main term and remainder bound -/

/-- The Euler–Maclaurin main term for `ζ s` with `N` and `K` correction terms. -/
noncomputable def emMain (s : ℂ) (N K : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s))
    + (N : ℂ) ^ (-s) / 2
    + (N : ℂ) ^ (1 - s) / (s - 1)
    + ∑ k ∈ Finset.Ico 1 (K + 1),
        ((bernoulli (2 * k) : ℚ) : ℂ) / ((Nat.factorial (2 * k) : ℕ) : ℂ) * rise s (2 * k - 1)
          * (N : ℂ) ^ (-s - 2 * (k : ℂ) + 1)

/-- The explicit Euler–Maclaurin remainder bound at `s`, with `N`, `K`. -/
noncomputable def emBound (s : ℂ) (N K : ℕ) : ℝ :=
  |((bernoulli (2 * K + 2) : ℚ) : ℝ)| / ((Nat.factorial (2 * K + 2) : ℕ) : ℝ) * ‖rise s (2 * K + 2)‖
    * (N : ℝ) ^ (-(s.re) - 2 * (K : ℝ) - 1) / (s.re + 2 * (K : ℝ) + 1)

/-- **The missing theorem.**  Euler–Maclaurin for `ζ` with the explicit remainder
bound `emBound`, stated in a fixed `(N, K)` instance because the bound is useful
only for particular choices (the series in `K` is asymptotic, not convergent).

This is a `def ... : Prop` and is *not* proved here and *not* assumed anywhere;
nothing in this file depends on it. -/
def EulerMaclaurinZeta (N K : ℕ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s ≠ 1 → ‖riemannZeta s - emMain s N K‖ ≤ emBound s N K

/-! ## 3.  Proved: size of the rising factorial -/

/-- `‖rise s m‖ ≤ ∏_{j<m} (‖s‖ + j)`: triangle inequality, one factor at a time. -/
theorem norm_rise_le (s : ℂ) (m : ℕ) :
    ‖rise s m‖ ≤ ∏ j ∈ Finset.range m, (‖s‖ + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rise_succ, Finset.prod_range_succ, norm_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) (by positivity)
    have := norm_add_le s (m : ℂ)
    rwa [Complex.norm_natCast] at this

/-- `‖rise s m‖ ≤ (‖s‖ + m)^m`. -/
theorem norm_rise_le_pow (s : ℂ) (m : ℕ) : ‖rise s m‖ ≤ (‖s‖ + m) ^ m := by
  refine (norm_rise_le s m).trans ?_
  calc ∏ j ∈ Finset.range m, (‖s‖ + j) ≤ ∏ _j ∈ Finset.range m, (‖s‖ + m) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
        intro j hj
        have hj' : j < m := Finset.mem_range.mp hj
        have : (j : ℝ) ≤ m := by exact_mod_cast hj'.le
        linarith
    _ = (‖s‖ + m) ^ m := by simp

/-- `‖n^{-s}‖ = n^{-Re s}` for `n > 0`: the Dirichlet term has exactly computable
size, so the *shape* of the error budget is rational. -/
theorem norm_natCast_cpow_neg (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

/-! ## 4.  The two concrete points of the project -/

/-- `s₀ = 1/2 + 39.5 i`, the point where `ζ` is evaluated for the RvM route. -/
noncomputable def s₀ : ℂ := (1 / 2 : ℂ) + ((79 / 2 : ℝ) : ℂ) * I

theorem norm_s₀_le : ‖s₀‖ ≤ 40 := by
  have hsq : ‖s₀‖ ^ 2 = 1 / 4 + (79 / 2 : ℝ) ^ 2 := by
    norm_num [s₀, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [norm_nonneg s₀]

/-- `‖(s₀)_m‖ ≤ ∏_{j<m} (40+j)` for every `m`. -/
theorem norm_rise_s₀_le (m : ℕ) :
    ‖rise s₀ m‖ ≤ ∏ j ∈ Finset.range m, ((40 : ℝ) + j) := by
  refine (norm_rise_le s₀ m).trans ?_
  refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
  intro j _
  linarith [norm_s₀_le]

/-- For `j < 22` the single factor `s₀ + j` has modulus at most `45`
(`‖s₀+j‖² = (j+1/2)² + (79/2)² ≤ (43/2)² + (79/2)² = 2022.5 < 2025 = 45²`). -/
theorem norm_s₀_add_le {j : ℕ} (hj : j < 22) : ‖s₀ + (j : ℂ)‖ ≤ 45 := by
  have hsq : ‖s₀ + (j : ℂ)‖ ^ 2 = ((j : ℝ) + 1 / 2) ^ 2 + (79 / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [s₀]
    ring
  have hj' : (j : ℝ) ≤ 21 := by
    have : j ≤ 21 := by omega
    exact_mod_cast this
  have h45 : ((j : ℝ) + 1 / 2) ^ 2 + (79 / 2) ^ 2 ≤ 45 ^ 2 := by nlinarith
  nlinarith [norm_nonneg (s₀ + (j : ℂ))]

/-- `‖(s₀)_m‖ ≤ 45^m` for every `m ≤ 22`: multiply the per-factor bound. -/
theorem norm_rise_s₀_le_pow (m : ℕ) (hm : m ≤ 22) : ‖rise s₀ m‖ ≤ 45 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rise_succ, norm_mul, pow_succ]
    exact mul_le_mul (ih (by omega)) (norm_s₀_add_le (by omega)) (norm_nonneg _) (by positivity)

/-- `‖(s₀)_22‖ ≤ 10^37`.  The true value is `3.79e35`; the bound is the product of
22 factors each at most `45`.  This is the only numerical input the `K = 10`
remainder at `N = 20` needs. -/
theorem norm_rise_s₀_22 : ‖rise s₀ 22‖ ≤ 10 ^ 37 := by
  refine (norm_rise_s₀_le_pow 22 le_rfl).trans ?_
  norm_num


/-! ## 5.  The plumbing lemma: the error budget is a rational computation

`emBound` contains a real power `N ^ (-Re s - 2K - 1)` and a division by
`Re s + 2K + 1`.  The next lemma replaces both by the *integer* quantities
`N ^ (2K+1)` and `2K+1`, which is the only thing `norm_num` can evaluate.  After
it, the whole remainder estimate is: one rational bound on `|B_{2K+2}|/(2K+2)!`,
one bound on `‖(s)_{2K+2}‖` (proved above), and arithmetic. -/

/-- **The plumbing lemma.**  If `0 ≤ Re s`, `1 < N`, `|B_{2K+2}|/(2K+2)! ≤ β` and
`‖(s)_{2K+2}‖ ≤ R`, then
`emBound s N K ≤ β R / (N^(2K+1) (2K+1))`. -/
theorem emBound_le_of_bounds {s : ℂ} {N K : ℕ} (hN : 1 < N) (hs : 0 ≤ s.re) {β R : ℝ}
    (hβ : 0 ≤ β)
    (hB : |((bernoulli (2 * K + 2) : ℚ) : ℝ)|
        / ((Nat.factorial (2 * K + 2) : ℕ) : ℝ) ≤ β)
    (hR : ‖rise s (2 * K + 2)‖ ≤ R) :
    emBound s N K ≤ β * R * ((N : ℝ) ^ (2 * K + 1))⁻¹ / (2 * (K : ℝ) + 1) := by
  have hK1 : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  have hC : (0 : ℝ) < s.re + 2 * (K : ℝ) + 1 := by linarith
  have hNr : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hstep : (N : ℝ) ^ (-(s.re) - 2 * (K : ℝ) - 1) ≤ (N : ℝ) ^ (-(2 * (K : ℝ)) - 1) := by
    rw [Real.rpow_le_rpow_left_iff hNr]
    linarith
  have hprod : |((bernoulli (2 * K + 2) : ℚ) : ℝ)|
      / ((Nat.factorial (2 * K + 2) : ℕ) : ℝ) * ‖rise s (2 * K + 2)‖ ≤ β * R :=
    mul_le_mul hB hR (norm_nonneg _) hβ
  have hquot : (N : ℝ) ^ (-(s.re) - 2 * (K : ℝ) - 1) / (s.re + 2 * (K : ℝ) + 1)
      ≤ (N : ℝ) ^ (-(2 * (K : ℝ)) - 1) / (2 * (K : ℝ) + 1) := by
    rw [div_le_div_iff₀ hC hK1]
    refine (mul_le_mul_of_nonneg_right hstep hK1.le).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith : 2 * (K : ℝ) + 1 ≤ s.re + 2 * (K : ℝ) + 1)
      (by positivity)
  have hne : (0 : ℝ) ≤ (N : ℝ) ^ (-(s.re) - 2 * (K : ℝ) - 1) / (s.re + 2 * (K : ℝ) + 1) :=
    div_nonneg (by positivity) hC.le
  calc emBound s N K
      = |((bernoulli (2 * K + 2) : ℚ) : ℝ)|
          / ((Nat.factorial (2 * K + 2) : ℕ) : ℝ) * ‖rise s (2 * K + 2)‖
          * ((N : ℝ) ^ (-(s.re) - 2 * (K : ℝ) - 1) / (s.re + 2 * (K : ℝ) + 1)) := by
        simp only [emBound]; ring
    _ ≤ β * R * ((N : ℝ) ^ (-(2 * (K : ℝ)) - 1) / (2 * (K : ℝ) + 1)) :=
        mul_le_mul hprod hquot hne (mul_nonneg hβ ((norm_nonneg _).trans hR))
    _ = β * R * ((N : ℝ) ^ (2 * K + 1))⁻¹ / (2 * (K : ℝ) + 1) := by
        have hexp : (-(2 * (K : ℝ)) - 1) = -(((2 * K + 1 : ℕ)) : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
        ring

/-- **The concrete budget.**  At `Re s = 1/2`, `N = 20`, `K = 10` the remainder bound
is below `10⁻⁸` as soon as `|B₂₂|/22! ≤ 10⁻¹⁷` and `‖(s)₂₂‖ ≤ 10³⁷`.  Both hypotheses
are true (`5.5e-18` and `3.8e35`), and the first is a fixed rational constant of
the project; the second is `norm_rise_s₀_22`. -/
theorem emBound_le_1e8 {s : ℂ} (hs : s.re = 1 / 2)
    (hB : |((bernoulli (2 * 10 + 2) : ℚ) : ℝ)|
        / ((Nat.factorial (2 * 10 + 2) : ℕ) : ℝ) ≤ 1 / 10 ^ 17)
    (hR : ‖rise s (2 * 10 + 2)‖ ≤ 10 ^ 37) :
    emBound s 20 10 ≤ 1 / 10 ^ 8 := by
  refine (emBound_le_of_bounds (by norm_num) (by rw [hs]; norm_num) (by norm_num) hB hR).trans ?_
  norm_num

end EMZeta
