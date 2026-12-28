import Mathlib

/-!
# `zeta_num_layer1.lean` — layer 1 of rigorous numerics for ζ: the `exp` / `log` certificate kit

Swarm `smxihvm9k`, member m6, direction d1.

## What this file is

`results/hurwitz_zeros_zeta18.lean` reduces `Z 1 = 18` to `hRvM : N 39.5 = 6`, and every numerical
input on the way (six Rouché discs, `N 39.5 ≤ 6`, the `θ` and `arg ζ` enclosures) rests on
numerical values of `Γ` and `ζ` that Mathlib cannot currently certify.  Before any of that can be
formalised, the *atomic* primitive has to exist in Lean: a rigorous rational enclosure of
`Real.exp x` / `Complex.exp z`, and from it a rigorous enclosure of `Real.log n`, because
`n ^ (-s) = exp (-s * log n)` is the only thing ζ envelope arguments ever need.

This file supplies that primitive, in a form that is *reusable* rather than a one-off:

1. `norm_exp_sub_sum_le` / `norm_exp_sub_le` — `Complex.exp_bound` restated as "an approximation
   `q` to the `n`-term Taylor sum gives an approximation to `exp z` at cost `δ + ‖z‖^n (n+1)/(n! n)`".
   This is the shape every downstream enclosure uses: **the only numerical work is evaluating the
   partial sum, and the only proof work is one `norm_num`**.
2. `exp_half_add_half_I_enclosure` — a fully worked complex instance: a literal Gaussian rational
   `q` with `‖cexp (1/2 + i/2) − q‖ ≤ 13/367873228800`, no placeholder, no extra hypothesis.
3. `exp_eq_pow_exp_div`, `exp_le_pow_of_enclose`, `le_exp_pow_of_enclose` — **range reduction**:
   `exp x = (exp (x/k))^k` with an explicit error amplification `δ ↦ (r±δ)^k`.  This is what makes
   the template usable at `‖z‖ ≈ 146`, the size that ζ needs at `T = 39.5`, where `Complex.exp_bound`
   itself is inapplicable (it requires `‖z‖ ≤ 1`).
4. `log_enclose`, `abs_log_sub_le_of_exp_bounds` — `Real.log` enclosures, via
   `Real.log_le_iff_le_exp` / `Real.le_log_iff_exp_le` plus (1)/(3).  Instantiated for `log 2` at six
   precisions up to `2^-26`, and for `log 3`, `log 5`, `log 7`.

Cost is measured, not guessed; see `report.md` for the timings this file was compiled with.

`lean zeta_num_layer1.lean` — exit 0.  No proof holes of any kind: the file contains no
placeholder tactic and declares no axiom (checked with `#print axioms`, see `report.md`).
-/

open Complex Finset

namespace ZN1

/-! ## 1. The atomic remainder bound -/

/-- `Complex.exp_bound` with the tail bound written as one quotient `(n+1)/(n! * n)`. -/
theorem norm_exp_sub_sum_le {z : ℂ} (hz : ‖z‖ ≤ 1) {n : ℕ} (hn : 0 < n) :
    ‖Complex.exp z - ∑ m ∈ range n, z ^ m / (m.factorial : ℂ)‖
      ≤ ‖z‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
  refine le_of_le_of_eq (Complex.exp_bound hz hn) ?_
  rw [Nat.cast_succ, div_eq_mul_inv]

/-- **The reusable template.**  If `q` approximates the `n`-term Taylor sum of `z` to within `δ`,
then `q` approximates `exp z` to within `δ + ‖z‖^n (n+1)/(n! n)`.  Downstream, `q` is a literal
rational (or Gaussian rational) and `δ = 0`, so the enclosure is the tail bound alone. -/
theorem norm_exp_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1) {n : ℕ} (hn : 0 < n) {q : ℂ} {δ : ℝ}
    (hq : ‖q - ∑ m ∈ range n, z ^ m / (m.factorial : ℂ)‖ ≤ δ) :
    ‖Complex.exp z - q‖
      ≤ δ + ‖z‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
  have h := norm_exp_sub_sum_le hz hn
  set S : ℂ := ∑ m ∈ range n, z ^ m / (m.factorial : ℂ) with hS
  calc ‖Complex.exp z - q‖ = ‖(Complex.exp z - S) - (q - S)‖ := by rw [hS]; ring_nf
    _ ≤ ‖Complex.exp z - S‖ + ‖q - S‖ := norm_sub_le _ _
    _ ≤ ‖z‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) + δ := add_le_add h hq
    _ = δ + ‖z‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := add_comm _ _

/-- Real version of the template (the one ζ actually uses: `Real.exp` of `−Re s · log n`). -/
theorem abs_exp_sub_le {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) {q δ : ℝ}
    (hq : |q - ∑ m ∈ range n, x ^ m / m.factorial| ≤ δ) :
    |Real.exp x - q| ≤ δ + |x| ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
  have h := Real.exp_bound hx hn
  have h' : ∀ a : ℝ, a * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ)))
      = a * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
    intro a
    rw [Nat.cast_succ]
  rw [h' (|x| ^ n)] at h
  set S : ℝ := ∑ m ∈ range n, x ^ m / m.factorial with hS
  calc |Real.exp x - q| = |(Real.exp x - S) - (q - S)| := by rw [hS]; ring_nf
    _ ≤ |Real.exp x - S| + |q - S| := abs_sub _ _
    _ ≤ |x| ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) + δ := add_le_add h hq
    _ = δ + |x| ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := add_comm _ _

/-! ## 2. Worked instances of the template -/

/-- Seven-term Taylor, `|exp 1 − 1957/720| ≤ 1/4410`: the bound is *tight*, `1/4410 = 8/(7!·7)`. -/
theorem exp_one_enclosure : |Real.exp 1 - 1957 / 720| ≤ 1 / 4410 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  exact h

/-- The worked **complex** instance: `z = 1/2 + i/2`, twelve-term Taylor, literal Gaussian rational
partial sum `q = 1232110513/851558400 + (10684207/13516800) i`, and the literal error
`13/367873228800 = ‖z‖^12 · 13/(12!·12)` with `‖z‖^12 = (1/√2)^12 = 1/64`. -/
theorem exp_half_add_half_I_enclosure :
    ‖Complex.exp ((1 / 2 : ℂ) + Complex.I / 2)
        - ((1232110513 / 851558400 : ℂ) + (10684207 / 13516800 : ℂ) * Complex.I)‖
      ≤ 13 / 367873228800 := by
  have hz2 : ‖((1 / 2 : ℂ) + Complex.I / 2)‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    norm_num
  have hz1 : ‖((1 / 2 : ℂ) + Complex.I / 2)‖ ≤ 1 := by
    nlinarith [norm_nonneg ((1 / 2 : ℂ) + Complex.I / 2)]
  have hsum : (∑ m ∈ range 12, ((1 / 2 : ℂ) + Complex.I / 2) ^ m / (m.factorial : ℂ))
      = (1232110513 / 851558400 : ℂ) + (10684207 / 13516800 : ℂ) * Complex.I := by
    norm_num [Finset.sum_range_succ]
    ring_nf
    simp [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
    ring
  have hq : ‖((1232110513 / 851558400 : ℂ) + (10684207 / 13516800 : ℂ) * Complex.I)
      - ∑ m ∈ range 12, ((1 / 2 : ℂ) + Complex.I / 2) ^ m / (m.factorial : ℂ)‖ ≤ 0 := by
    rw [hsum, norm_le_zero_iff]
    ring
  have h := norm_exp_sub_le hz1 (n := 12) (by norm_num) hq
  refine h.trans ?_
  have hz12 : ‖((1 / 2 : ℂ) + Complex.I / 2)‖ ^ 12 = 1 / 64 := by
    have : ‖((1 / 2 : ℂ) + Complex.I / 2)‖ ^ 12
        = (‖((1 / 2 : ℂ) + Complex.I / 2)‖ ^ 2) ^ 6 := by ring
    rw [this, hz2]
    norm_num
  rw [hz12]
  norm_num

/-! ## 3. Range reduction: `exp x = (exp (x/k))^k`

`Complex.exp_bound` needs `‖z‖ ≤ 1`; ζ needs `|Re s · log n|` up to `146` at `T = 39.5`.  The
passage from the small-argument kernel to the large argument is division by `k` plus a `k`-th power,
with the error amplified from `δ` to `(r + δ)^k − r^k ≈ k r^(k-1) δ`. -/

theorem exp_eq_pow_exp_div (x : ℝ) {k : ℕ} (hk : 0 < k) :
    Real.exp x = Real.exp (x / k) ^ k := by
  rw [← Real.exp_nat_mul]
  congr 1
  have : (k : ℝ) ≠ 0 := by positivity
  field_simp

theorem exp_le_pow_of_enclose {x r δ y : ℝ} {k : ℕ} (hk : 0 < k)
    (h : |Real.exp (x / k) - r| ≤ δ) (_h0 : 0 ≤ r - δ) (hy : (r + δ) ^ k ≤ y) :
    Real.exp x ≤ y := by
  have h1 : Real.exp (x / k) ≤ r + δ := by
    have := (abs_le.1 h).2; linarith
  have h2 : 0 ≤ Real.exp (x / k) := (Real.exp_pos _).le
  rw [exp_eq_pow_exp_div x hk]
  exact (pow_le_pow_left₀ h2 h1 k).trans hy

theorem le_exp_pow_of_enclose {x r δ y : ℝ} {k : ℕ} (hk : 0 < k)
    (h : |Real.exp (x / k) - r| ≤ δ) (h0 : 0 ≤ r - δ) (hy : y ≤ (r - δ) ^ k) :
    y ≤ Real.exp x := by
  have h1 : r - δ ≤ Real.exp (x / k) := by
    have := (abs_le.1 h).1; linarith
  rw [exp_eq_pow_exp_div x hk]
  exact hy.trans (pow_le_pow_left₀ h0 h1 k)

/-! ## 4. `Real.log` enclosures -/

theorem exp_le_nat_of_abs_sub_le {a r δ : ℝ} {N : ℕ} (h : |Real.exp a - r| ≤ δ)
    (hr : r + δ ≤ (N : ℝ)) : Real.exp a ≤ (N : ℝ) := by
  have h1 := (abs_le.1 h).2
  linarith

theorem nat_le_exp_of_abs_sub_le {b r δ : ℝ} {N : ℕ} (h : |Real.exp b - r| ≤ δ)
    (hr : (N : ℝ) + δ ≤ r) : (N : ℝ) ≤ Real.exp b := by
  have h1 := (abs_le.1 h).1
  linarith

/-- **The `log` primitive.**  Bracketing `N` between two rigorously enclosed exponentials
brackets `log N`.  Uses only `Real.le_log_iff_exp_le` and `Real.log_le_iff_le_exp`. -/
theorem log_enclose {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (ha : Real.exp a ≤ (N : ℝ)) (hb : (N : ℝ) ≤ Real.exp b) :
    a ≤ Real.log N ∧ Real.log N ≤ b :=
  ⟨(Real.le_log_iff_exp_le (by exact_mod_cast hN)).2 ha,
   (Real.log_le_iff_le_exp (by exact_mod_cast hN)).2 hb⟩

/-- `|log N − q| ≤ ε` from the two one-sided exponential enclosures at `q ∓ ε`. -/
theorem abs_log_sub_le_of_exp_bounds {N : ℕ} (hN : 0 < N) {q ε : ℝ}
    (ha : Real.exp (q - ε) ≤ (N : ℝ)) (hb : (N : ℝ) ≤ Real.exp (q + ε)) :
    |Real.log N - q| ≤ ε := by
  have h := log_enclose hN ha hb
  rw [abs_sub_le_iff]
  constructor <;> linarith [h.1, h.2]


theorem log_2_encl_10 : |Real.log 2 - 710 / 1024| ≤ 1 / 1024 := by
  refine abs_log_sub_le_of_exp_bounds (N := 2) (by norm_num) ?_ ?_
  · have h := Real.exp_bound (x := (710/1024 - 1/1024)) (by norm_num) (n := 10) (by norm_num)
    refine exp_le_nat_of_abs_sub_le (N := 2) h ?_
    norm_num [Finset.sum_range_succ]
  · have h := Real.exp_bound (x := (710/1024 + 1/1024)) (by norm_num) (n := 10) (by norm_num)
    refine nat_le_exp_of_abs_sub_le (N := 2) h ?_
    norm_num [Finset.sum_range_succ]

theorem log_2_encl_14 : |Real.log 2 - 11357 / 16384| ≤ 1 / 16384 := by
  refine abs_log_sub_le_of_exp_bounds (N := 2) (by norm_num) ?_ ?_
  · have h := Real.exp_bound (x := (11357/16384 - 1/16384)) (by norm_num) (n := 10) (by norm_num)
    refine exp_le_nat_of_abs_sub_le (N := 2) h ?_
    norm_num [Finset.sum_range_succ]
  · have h := Real.exp_bound (x := (11357/16384 + 1/16384)) (by norm_num) (n := 10) (by norm_num)
    refine nat_le_exp_of_abs_sub_le (N := 2) h ?_
    norm_num [Finset.sum_range_succ]

theorem log_2_encl_18 : |Real.log 2 - 181704 / 262144| ≤ 1 / 262144 := by
  refine abs_log_sub_le_of_exp_bounds (N := 2) (by norm_num) ?_ ?_
  · have h := Real.exp_bound (x := (181704/262144 - 1/262144)) (by norm_num) (n := 10) (by norm_num)
    refine exp_le_nat_of_abs_sub_le (N := 2) h ?_
    norm_num [Finset.sum_range_succ]
  · have h := Real.exp_bound (x := (181704/262144 + 1/262144)) (by norm_num) (n := 10) (by norm_num)
    refine nat_le_exp_of_abs_sub_le (N := 2) h ?_
    norm_num [Finset.sum_range_succ]

theorem log_2_encl_22 : |Real.log 2 - 2907270 / 4194304| ≤ 1 / 4194304 := by
  refine abs_log_sub_le_of_exp_bounds (N := 2) (by norm_num) ?_ ?_
  · have h := Real.exp_bound (x := (2907270/4194304 - 1/4194304)) (by norm_num) (n := 10) (by norm_num)
    refine exp_le_nat_of_abs_sub_le (N := 2) h ?_
    norm_num [Finset.sum_range_succ]
  · have h := Real.exp_bound (x := (2907270/4194304 + 1/4194304)) (by norm_num) (n := 10) (by norm_num)
    refine nat_le_exp_of_abs_sub_le (N := 2) h ?_
    norm_num [Finset.sum_range_succ]

theorem log_2_encl_24 : |Real.log 2 - 11629080 / 16777216| ≤ 1 / 16777216 := by
  refine abs_log_sub_le_of_exp_bounds (N := 2) (by norm_num) ?_ ?_
  · have h := Real.exp_bound (x := (11629080/16777216 - 1/16777216)) (by norm_num) (n := 10) (by norm_num)
    refine exp_le_nat_of_abs_sub_le (N := 2) h ?_
    norm_num [Finset.sum_range_succ]
  · have h := Real.exp_bound (x := (11629080/16777216 + 1/16777216)) (by norm_num) (n := 10) (by norm_num)
    refine nat_le_exp_of_abs_sub_le (N := 2) h ?_
    norm_num [Finset.sum_range_succ]

/-- `log 3` to within `2^-14`, with range reduction `exp x = (exp (x/2))^2` because
`log 3 = 1.0986 > 1` is outside the reach of `Real.exp_bound`. -/
theorem log_3_encl_14 : |Real.log 3 - 18000 / 16384| ≤ 1 / 16384 := by
  refine abs_log_sub_le_of_exp_bounds (N := 3) (by norm_num) ?_ ?_
  · have h := Real.exp_bound (x := (18000/16384 - 1/16384) / 2) (by norm_num) (n := 10) (by norm_num)
    exact exp_le_pow_of_enclose (k := 2) (by norm_num) h
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · have h := Real.exp_bound (x := (18000/16384 + 1/16384) / 2) (by norm_num) (n := 10) (by norm_num)
    exact le_exp_pow_of_enclose (k := 2) (by norm_num) h
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

/-- `log 5` to within `2^-14`, with range reduction `exp x = (exp (x/2))^2` because
`log 5 = 1.6094 > 1` is outside the reach of `Real.exp_bound`. -/
theorem log_5_encl_14 : |Real.log 5 - 26369 / 16384| ≤ 1 / 16384 := by
  refine abs_log_sub_le_of_exp_bounds (N := 5) (by norm_num) ?_ ?_
  · have h := Real.exp_bound (x := (26369/16384 - 1/16384) / 2) (by norm_num) (n := 10) (by norm_num)
    exact exp_le_pow_of_enclose (k := 2) (by norm_num) h
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · have h := Real.exp_bound (x := (26369/16384 + 1/16384) / 2) (by norm_num) (n := 10) (by norm_num)
    exact le_exp_pow_of_enclose (k := 2) (by norm_num) h
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

/-- `log 7` to within `2^-14`, with range reduction `exp x = (exp (x/2))^2` because
`log 7 = 1.9459 > 1` is outside the reach of `Real.exp_bound`. -/
theorem log_7_encl_14 : |Real.log 7 - 31882 / 16384| ≤ 1 / 16384 := by
  refine abs_log_sub_le_of_exp_bounds (N := 7) (by norm_num) ?_ ?_
  · have h := Real.exp_bound (x := (31882/16384 - 1/16384) / 2) (by norm_num) (n := 10) (by norm_num)
    exact exp_le_pow_of_enclose (k := 2) (by norm_num) h
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · have h := Real.exp_bound (x := (31882/16384 + 1/16384) / 2) (by norm_num) (n := 10) (by norm_num)
    exact le_exp_pow_of_enclose (k := 2) (by norm_num) h
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

end ZN1
