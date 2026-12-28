import Mathlib

/-!
# Lemma A.1 of the rapidity paper (`lem:onet`): one term per denominator

The paper (Appendix A, Lemma A.1) states, for every irrational `r > 1` and every `T > 0`,
with `δ_q = ⌈qr⌉ - qr`, `W_r(q) = (δ_q(2rq+δ_q))^{-3}` and
`η_r(q) = artanh(qr/⌈qr⌉)`,

`0 ≤ Φ_r(T) - 2 ∑_{q≥1} W_r(q) 1{η_r(q) < T} ≤ 2 ζ(3)^2 (2r)^{-3}`,

where `Φ_r(T) = ∑_{n₄ > r|n₀|, |η| < T} Q(n)^{-3}`, `Q(n) = n₄² - r²n₀²`,
`η = artanh(r n₀/n₄)`.

This file formalises exactly that statement, with `Φ_r(T)` defined as twice the sum over the
positive half `n₀ ≥ 1` of the chamber (the factor `2` of the paper, the two signs of `n₀`
contributing equally by the symmetry `n₀ ↦ -n₀`; the axis `n₀ = 0` is excluded, as the paper
itself states).  The counting is done by grouping the chamber points of a fixed denominator
`q` as `p = ⌈qr⌉ + j`, `j ≥ 0`, which is the content of the proof in the paper:

* the `j = 0` term is exactly `W_r(q)` when it is counted (`term_at_ceil`), and the summand
  vanishes below `⌈qr⌉` (`term_eq_zero_of_lt_ceil`), which makes the regrouping legitimate;
* the `j ≥ 1` terms are at most `(2rqj)^{-3}`, whose sum over `j` is `ζ(3)(2rq)^{-3}`
  (`term_tail_le`, `per_q_bound`);
* summing over `q` and doubling for the two signs of `n₀` gives the stated constant
  (`PhiPos_sub_mainSum_bounds`, `lem_onet`); the second half `n₀ ≤ -1` is checked to give
  the same sum in `Phi_eq_pos_add_neg`.

The `q`-sum of the indicator term is finite because `η_r(q) < T` forces `2qr < e^{2T}-1`,
i.e. `q < Q_T = (e^{2T}-1)/(2r)`, the paper's remark that `δ_q < 1` leaves no truncation
error in `q` (`two_rq_lt_exp`, `eta_ge_of_Q_T`, `summable_main`); the cruder bound
`η_r(q) ≥ ½ log ⌈qr⌉` is `log_ceil_le_two_eta`.  `ζ(3)` is the p-series `zeta3`, proved to be
`(riemannZeta 3).re` in `zeta3_eq_riemannZeta`.

Every proof here is complete; `import Mathlib` only.
-/

noncomputable section

open scoped Topology
open Real

namespace RapidityOnet

/-! ## The lattice form, the ceiling and the fractional part -/

/-- The quadratic form `Q(n) = n₄² - r²n₀²`, with `p = n₄` and `q = n₀`. -/
def Q (r : ℝ) (p q : ℕ) : ℝ := (p : ℝ) ^ 2 - r ^ 2 * (q : ℝ) ^ 2

/-- `⌈qr⌉`, the ceiling of `qr`. -/
def ceilMul (r : ℝ) (q : ℕ) : ℕ := ⌈r * (q : ℝ)⌉₊

/-- `δ_q = ⌈qr⌉ - qr`: the distance from `qr` up to the next integer. -/
def delta (r : ℝ) (q : ℕ) : ℝ := (ceilMul r q : ℝ) - r * (q : ℝ)

/-- `W_r(q) = (δ_q (2rq + δ_q))^{-3}`, the weight of the first chamber point of denominator
`q`. -/
def W (r : ℝ) (q : ℕ) : ℝ := (delta r q * (2 * r * (q : ℝ) + delta r q))⁻¹ ^ 3

/-- `η_r(q) = artanh(qr/⌈qr⌉)`, the rapidity of the first chamber point of denominator `q`. -/
def eta (r : ℝ) (q : ℕ) : ℝ := Real.artanh (r * (q : ℝ) / (ceilMul r q : ℝ))

/-- One summand of `Φ_r(T)`: the weight `Q^{-3}` of the lattice point `(q,p)`, if it is a
chamber point of rapidity below `T`, and `0` otherwise. -/
def term (r T : ℝ) (q p : ℕ) : ℝ :=
  if r * (q : ℝ) < (p : ℝ) ∧ Real.artanh (r * (q : ℝ) / (p : ℝ)) < T then (Q r p q)⁻¹ ^ 3
  else 0

/-- `ζ(3) = ∑_{n ≥ 1} n^{-3}`, in the form `∑'_n ((n+1)^{-1})^3` (the `n = 0` term of the
naive p-series is junk, this indexing is the clean one). -/
def zeta3 : ℝ := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)⁻¹) ^ 3

/-! ## Basic facts about `⌈qr⌉` and `δ_q` -/

theorem le_ceilMul (r : ℝ) (q : ℕ) : r * (q : ℝ) ≤ (ceilMul r q : ℝ) := Nat.le_ceil _

theorem ceilMul_lt_add_one {r : ℝ} {q : ℕ} (h : 0 ≤ r * (q : ℝ)) :
    (ceilMul r q : ℝ) < r * (q : ℝ) + 1 := Nat.ceil_lt_add_one h

/-- For irrational `r` and `q ≥ 1` the ceiling is *strictly* above `qr`, i.e. `δ_q > 0`. -/
theorem lt_ceilMul {r : ℝ} (hirr : Irrational r) {q : ℕ} (hq : 0 < q) :
    r * (q : ℝ) < (ceilMul r q : ℝ) := by
  rcases lt_or_eq_of_le (le_ceilMul r q) with h | h
  · exact h
  · exfalso
    have hq0 : ((q : ℚ) : ℝ) ≠ 0 := by
      exact_mod_cast hq.ne'
    have heq : r = ((ceilMul r q : ℚ) : ℝ) / ((q : ℚ) : ℝ) := by
      rw [eq_div_iff hq0]
      push_cast
      linarith [h]
    refine hirr.ne_rat ((ceilMul r q : ℚ) / (q : ℚ)) ?_
    push_cast
    exact heq

theorem delta_pos {r : ℝ} (hirr : Irrational r) {q : ℕ} (hq : 0 < q) : 0 < delta r q := by
  have h := lt_ceilMul hirr hq
  simp only [delta]
  linarith

theorem delta_lt_one {r : ℝ} {q : ℕ} (hr : 0 < r) : delta r q < 1 := by
  have h := ceilMul_lt_add_one (show (0 : ℝ) ≤ r * (q : ℝ) by positivity)
  simp only [delta]
  linarith

theorem delta_add (r : ℝ) (q : ℕ) : r * (q : ℝ) + delta r q = (ceilMul r q : ℝ) := by
  simp only [delta]; ring

/-! ## The quadratic form on the first chamber point -/

theorem Q_eq (r : ℝ) (p q : ℕ) :
    Q r p q = ((p : ℝ) - r * (q : ℝ)) * ((p : ℝ) + r * (q : ℝ)) := by
  simp only [Q]; ring

theorem Q_pos_iff {r : ℝ} (hr : 0 < r) (p q : ℕ) :
    0 < Q r p q ↔ r * (q : ℝ) < (p : ℝ) := by
  have hp : (0 : ℝ) ≤ (p : ℝ) + r * (q : ℝ) := by positivity
  rcases eq_or_lt_of_le hp with hp0 | hp
  · have hpz : (p : ℝ) = 0 := by
      have h1 : (0 : ℝ) ≤ r * (q : ℝ) := mul_nonneg hr.le (Nat.cast_nonneg q)
      linarith
    have hqz : r * (q : ℝ) = 0 := by linarith
    have hq0 : q = 0 := by
      rcases mul_eq_zero.mp hqz with h | h
      · exact absurd h (ne_of_gt hr)
      · exact_mod_cast h
    have hp0' : p = 0 := by exact_mod_cast hpz
    subst hq0; subst hp0'
    simp [Q]
  · rw [Q_eq, mul_pos_iff_of_pos_right hp, sub_pos]

theorem Q_at_ceil (r : ℝ) (q : ℕ) :
    Q r (ceilMul r q) q = delta r q * (2 * r * (q : ℝ) + delta r q) := by
  rw [Q_eq]
  have h1 : (ceilMul r q : ℝ) - r * (q : ℝ) = delta r q := by simp [delta]
  have h2 : (ceilMul r q : ℝ) + r * (q : ℝ) = 2 * r * (q : ℝ) + delta r q := by
    simp only [delta]; ring
  rw [h1, h2]

/-! ## The summand: positivity, vanishing below `⌈qr⌉`, value at `⌈qr⌉` -/

theorem term_nonneg {r T : ℝ} (hr : 0 < r) (q p : ℕ) : 0 ≤ term r T q p := by
  unfold term
  split_ifs with h
  · have hQ : 0 < Q r p q := (Q_pos_iff hr p q).mpr h.1
    positivity
  · exact le_rfl

theorem term_eq_zero_of_lt_ceil {r T : ℝ} (hr : 0 < r) (hirr : Irrational r) {q p : ℕ}
    (hq : 0 < q) (hp : p < ceilMul r q) : term r T q p = 0 := by
  have hle : p + 1 ≤ ceilMul r q := hp
  have hle' : (p : ℝ) + 1 ≤ (ceilMul r q : ℝ) := by exact_mod_cast hle
  have hd : 0 < delta r q := delta_pos hirr hq
  have hd1 : delta r q < 1 := delta_lt_one hr
  simp only [delta] at hd hd1
  have hpr : (p : ℝ) < r * (q : ℝ) := by linarith
  unfold term
  rw [if_neg (by intro h; linarith [h.1])]

theorem term_at_ceil {r T : ℝ} (hirr : Irrational r) {q : ℕ} (hq : 0 < q) :
    term r T q (ceilMul r q) = if eta r q < T then W r q else 0 := by
  have hlt := lt_ceilMul hirr hq
  have hQ : (Q r (ceilMul r q) q)⁻¹ ^ 3 = W r q := by
    rw [Q_at_ceil]; rfl
  by_cases h : eta r q < T
  · rw [term, if_pos (by exact ⟨hlt, h⟩), if_pos h]
    exact hQ
  · rw [term, if_neg (by simp only [eta] at h; tauto), if_neg h]

/-- `x ↦ x^{-3}` is antitone on the positive reals. -/
theorem inv_pow_three_le_inv_pow_three {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b⁻¹ ^ 3 ≤ a⁻¹ ^ 3 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : b⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hb ha).mpr hab
  exact pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hb)) h1 3

/-- Every chamber point of denominator `q` with `p ≥ ⌈qr⌉ + 1` is bounded by the first tail
term `(2rq(j+1))^{-3}`: this is the estimate `(δ_q+j)(2rq+δ_q+j) ≥ j·2rq` of the paper. -/
theorem term_tail_le {r T : ℝ} (hr : 0 < r) (hirr : Irrational r) {q : ℕ} (hq : 0 < q)
    (j : ℕ) :
    term r T q (j + 1 + ceilMul r q)
      ≤ (2 * r * (q : ℝ))⁻¹ ^ 3 * (((j + 1 : ℕ) : ℝ)⁻¹) ^ 3 := by
  have hd : 0 < delta r q := delta_pos hirr hq
  have hqp : (0 : ℝ) < r * (q : ℝ) := mul_pos hr (by exact_mod_cast hq)
  set p : ℕ := j + 1 + ceilMul r q with hpdef
  have hpcast : (p : ℝ) = ((j : ℝ) + 1) + (ceilMul r q : ℝ) := by
    simp only [hpdef]; push_cast; ring
  have hpd : (p : ℝ) - r * (q : ℝ) = (j : ℝ) + 1 + delta r q := by
    rw [hpcast]; simp only [delta]; ring
  have hps : (p : ℝ) + r * (q : ℝ) = 2 * r * (q : ℝ) + ((j : ℝ) + 1 + delta r q) := by
    rw [hpcast]; simp only [delta]; ring
  unfold term
  by_cases hc : r * (q : ℝ) < (p : ℝ) ∧ Real.artanh (r * (q : ℝ) / (p : ℝ)) < T
  · rw [if_pos hc]
    have hge : (((j : ℝ) + 1)) * (2 * r * (q : ℝ)) ≤ Q r p q := by
      rw [Q_eq, hpd, hps]
      have h1 : ((j : ℝ) + 1) ≤ (j : ℝ) + 1 + delta r q := by linarith
      have h2 : (2 * r * (q : ℝ)) ≤ 2 * r * (q : ℝ) + ((j : ℝ) + 1 + delta r q) := by linarith
      exact mul_le_mul h1 h2 (by linarith) (by linarith)
    have hpos : 0 < ((j : ℝ) + 1) * (2 * r * (q : ℝ)) := by positivity
    have h1 : (Q r p q)⁻¹ ^ 3 ≤ (((j : ℝ) + 1) * (2 * r * (q : ℝ)))⁻¹ ^ 3 :=
      inv_pow_three_le_inv_pow_three hpos hge
    have h2 : (((j : ℝ) + 1) * (2 * r * (q : ℝ)))⁻¹ ^ 3
        = (2 * r * (q : ℝ))⁻¹ ^ 3 * (((j + 1 : ℕ) : ℝ)⁻¹) ^ 3 := by
      rw [mul_inv, mul_pow, mul_comm]; push_cast; ring
    rw [h2] at h1
    exact h1
  · rw [if_neg hc]
    positivity

/-! ## Summability of the inner sums -/

theorem summable_zeta3 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) ^ 3) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  rw [← summable_nat_add_iff 1] at h
  refine h.congr (fun n => ?_)
  rw [inv_pow]

theorem zeta3_alt : (∑' n : ℕ, (((n : ℝ) + 1) ^ 3)⁻¹) = zeta3 := by
  unfold zeta3
  apply tsum_congr
  intro n
  rw [← inv_pow]
  push_cast
  rfl

theorem summable_inv_cube (c : ℝ) : Summable (fun p : ℕ => c * ((p : ℝ)⁻¹) ^ 3) := by
  have h : Summable (fun p : ℕ => ((p : ℝ) ^ 3)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  refine (h.mul_left c).congr (fun p => ?_)
  rw [inv_pow]

theorem summable_term {r T : ℝ} (hr : 0 < r) (hirr : Irrational r) {q : ℕ} (hq : 0 < q) :
    Summable (fun p : ℕ => term r T q p) := by
  have hd : 0 < delta r q := delta_pos hirr hq
  refine Summable.of_nonneg_of_le (fun p => term_nonneg hr q p) (fun p => ?_)
    (summable_inv_cube ((delta r q)⁻¹ ^ 3))
  unfold term
  by_cases hc : r * (q : ℝ) < (p : ℝ) ∧ Real.artanh (r * (q : ℝ) / (p : ℝ)) < T
  · rw [if_pos hc]
    have hqp : (0 : ℝ) < r * (q : ℝ) := mul_pos hr (by exact_mod_cast hq)
    have hp : (0 : ℝ) < (p : ℝ) := lt_trans hqp hc.1
    have hpceil : (ceilMul r q : ℝ) ≤ (p : ℝ) := by
      by_contra hcon
      rw [not_le] at hcon
      have hpP : p < ceilMul r q := by exact_mod_cast hcon
      have hle : p + 1 ≤ ceilMul r q := hpP
      have hle' : (p : ℝ) + 1 ≤ (ceilMul r q : ℝ) := by exact_mod_cast hle
      have hd1 : delta r q < 1 := delta_lt_one hr
      simp only [delta] at hd1
      linarith
    have hstep : delta r q * (p : ℝ) ≤ Q r p q := by
      rw [Q_eq]
      have h1 : delta r q ≤ (p : ℝ) - r * (q : ℝ) := by simp only [delta]; linarith
      have h2 : (p : ℝ) ≤ (p : ℝ) + r * (q : ℝ) := le_add_of_nonneg_right hqp.le
      exact mul_le_mul h1 h2 (Nat.cast_nonneg p) (by linarith)
    have hpos : 0 < delta r q * (p : ℝ) := mul_pos hd hp
    have h1 : (Q r p q)⁻¹ ^ 3 ≤ (delta r q * (p : ℝ))⁻¹ ^ 3 :=
      inv_pow_three_le_inv_pow_three hpos hstep
    have h2 : (delta r q * (p : ℝ))⁻¹ ^ 3 = (delta r q)⁻¹ ^ 3 * ((p : ℝ)⁻¹) ^ 3 := by
      rw [mul_inv, mul_pow]
    rw [h2] at h1
    exact h1
  · rw [if_neg hc]
    positivity

/-! ## The per-denominator estimate

For each denominator `q ≥ 1` we cut the chamber points `p > rq` into the first one,
`p = ⌈qr⌉`, whose weight is exactly `W_r(q)`, and the rest, `p = ⌈qr⌉ + j` with `j ≥ 1`,
whose weights sum to at most `ζ(3)(2rq)^{-3}`. -/

theorem per_q_bound {r T : ℝ} (hr : 0 < r) (hirr : Irrational r) {q : ℕ} (hq : 0 < q) :
    0 ≤ (∑' p : ℕ, term r T q p) - (if eta r q < T then W r q else 0) ∧
      (∑' p : ℕ, term r T q p) - (if eta r q < T then W r q else 0)
        ≤ (2 * r * (q : ℝ))⁻¹ ^ 3 * zeta3 := by
  have hs : Summable (fun p : ℕ => term r T q p) := summable_term hr hirr hq
  have hceil := term_at_ceil (T := T) hirr hq
  have hshift := hs.sum_add_tsum_nat_add (ceilMul r q)
  have hzero : ∑ i ∈ Finset.range (ceilMul r q), term r T q i = 0 :=
    Finset.sum_eq_zero (fun i hi => term_eq_zero_of_lt_ceil hr hirr hq (Finset.mem_range.mp hi))
  rw [hzero, zero_add] at hshift
  have hsP : Summable (fun j : ℕ => term r T q (j + ceilMul r q)) :=
    (summable_nat_add_iff (ceilMul r q)).mpr hs
  have hsplit : (∑' j : ℕ, term r T q (j + ceilMul r q))
      = term r T q (ceilMul r q) + ∑' j : ℕ, term r T q (j + 1 + ceilMul r q) := by
    have h := hsP.tsum_eq_zero_add
    simpa [Nat.zero_add] using h
  have htailsumm : Summable (fun j : ℕ => term r T q (j + 1 + ceilMul r q)) := by
    refine ((summable_nat_add_iff (ceilMul r q + 1)).mpr hs).congr (fun j => ?_)
    have : j + (ceilMul r q + 1) = j + 1 + ceilMul r q := by omega
    rw [this]
  have htail : (∑' j : ℕ, term r T q (j + 1 + ceilMul r q))
      ≤ (2 * r * (q : ℝ))⁻¹ ^ 3 * zeta3 := by
    have hb : ∀ j : ℕ, term r T q (j + 1 + ceilMul r q)
        ≤ (2 * r * (q : ℝ))⁻¹ ^ 3 * (((j + 1 : ℕ) : ℝ)⁻¹) ^ 3 :=
      fun j => term_tail_le hr hirr hq j
    have hle := Summable.tsum_le_tsum hb htailsumm
      (summable_zeta3.mul_left ((2 * r * (q : ℝ))⁻¹ ^ 3))
    simpa [tsum_mul_left, zeta3_alt] using hle
  constructor
  · have hge : (if eta r q < T then W r q else 0) ≤ ∑' p : ℕ, term r T q p := by
      rw [← hceil]
      exact hs.le_tsum (ceilMul r q) (fun j hj => term_nonneg hr q j)
    linarith
  · rw [← hshift, hsplit, hceil]
    have : (if eta r q < T then W r q else 0) + (∑' j : ℕ, term r T q (j + 1 + ceilMul r q))
        - (if eta r q < T then W r q else 0)
        = ∑' j : ℕ, term r T q (j + 1 + ceilMul r q) := by ring
    rw [this]
    exact htail

/-! ## `η_r(q) → ∞`: the finiteness of the counted denominators

We use the crude bound `η_r(q) ≥ ½ log ⌈qr⌉`, which is enough: it forces `⌈qr⌉ < e^{2T}`
and hence `q < e^{2T}/r`. -/

theorem log_ceil_le_two_eta {r : ℝ} (hr : 0 < r) (hirr : Irrational r) {q : ℕ} (hq : 0 < q) :
    Real.log ((ceilMul r q : ℕ) : ℝ) ≤ 2 * eta r q := by
  have hqpos : (0 : ℝ) < r * (q : ℝ) := mul_pos hr (by exact_mod_cast hq)
  have hPpos : (0 : ℝ) < (ceilMul r q : ℝ) := lt_of_lt_of_le hqpos (le_ceilMul r q)
  have hlt : r * (q : ℝ) < (ceilMul r q : ℝ) := lt_ceilMul hirr hq
  have hd : 0 < delta r q := delta_pos hirr hq
  have hd1 : delta r q < 1 := delta_lt_one hr
  have hdivpos : (0 : ℝ) < (ceilMul r q : ℝ) - r * (q : ℝ) := by
    have := hd; simp only [delta] at this; linarith
  have hdivlt : (ceilMul r q : ℝ) - r * (q : ℝ) < 1 := by
    have := hd1; simp only [delta] at this; linarith
  have hx1 : r * (q : ℝ) / (ceilMul r q : ℝ) < 1 := by
    rw [div_lt_one hPpos]; exact hlt
  have hx0 : (-1 : ℝ) < r * (q : ℝ) / (ceilMul r q : ℝ) := by
    have h : (0 : ℝ) ≤ r * (q : ℝ) / (ceilMul r q : ℝ) := by positivity
    linarith
  have hxmem : r * (q : ℝ) / (ceilMul r q : ℝ) ∈ Set.Icc (-1) 1 :=
    ⟨le_of_lt hx0, le_of_lt hx1⟩
  have hkey : (1 + r * (q : ℝ) / (ceilMul r q : ℝ)) / (1 - r * (q : ℝ) / (ceilMul r q : ℝ))
      = ((ceilMul r q : ℝ) + r * (q : ℝ)) / ((ceilMul r q : ℝ) - r * (q : ℝ)) := by
    have h1 : (ceilMul r q : ℝ) ≠ 0 := ne_of_gt hPpos
    have h2 : (ceilMul r q : ℝ) - r * (q : ℝ) ≠ 0 := ne_of_gt hdivpos
    field_simp
    try ring
  have hgt : (ceilMul r q : ℝ)
      < ((ceilMul r q : ℝ) + r * (q : ℝ)) / ((ceilMul r q : ℝ) - r * (q : ℝ)) := by
    have h1 : (ceilMul r q : ℝ)
        < (ceilMul r q : ℝ) / ((ceilMul r q : ℝ) - r * (q : ℝ)) := by
      rw [lt_div_iff₀ hdivpos]; nlinarith
    have h2 : (ceilMul r q : ℝ) / ((ceilMul r q : ℝ) - r * (q : ℝ))
        ≤ ((ceilMul r q : ℝ) + r * (q : ℝ)) / ((ceilMul r q : ℝ) - r * (q : ℝ)) := by
      apply div_le_div_of_nonneg_right
      · linarith
      · exact le_of_lt hdivpos
    linarith
  have hlog := Real.log_lt_log hPpos hgt
  rw [← hkey] at hlog
  have h2 : Real.log ((1 + r * (q : ℝ) / (ceilMul r q : ℝ))
      / (1 - r * (q : ℝ) / (ceilMul r q : ℝ))) = 2 * eta r q := by
    simp only [eta]
    rw [Real.artanh_eq_half_log hxmem]
    ring
  linarith

/-- The paper's remark that `δ_q < 1` forces `q < Q_T`: the counting condition `η_r(q) < T`
implies `2qr < e^{2T} - 1`, i.e. `q < (e^{2T}-1)/(2r)`.  This is the sharp range in which
the `q`-sum of Lemma A.1 has no truncation error. -/
theorem two_rq_lt_exp {r T : ℝ} (hr : 0 < r) (hirr : Irrational r) {q : ℕ} (hq : 0 < q)
    (h : eta r q < T) : 2 * r * (q : ℝ) < Real.exp (2 * T) - 1 := by
  have hqpos : (0 : ℝ) < r * (q : ℝ) := mul_pos hr (by exact_mod_cast hq)
  have hPpos : (0 : ℝ) < (ceilMul r q : ℝ) := lt_of_lt_of_le hqpos (le_ceilMul r q)
  have hlt : r * (q : ℝ) < (ceilMul r q : ℝ) := lt_ceilMul hirr hq
  have hd : 0 < delta r q := delta_pos hirr hq
  have hden : (0 : ℝ) < (ceilMul r q : ℝ) - r * (q : ℝ) := by
    have := hd; simp only [delta] at this; linarith
  have hx1 : r * (q : ℝ) / (ceilMul r q : ℝ) < 1 := by
    rw [div_lt_one hPpos]; exact hlt
  have hx0 : (-1 : ℝ) < r * (q : ℝ) / (ceilMul r q : ℝ) := by
    have : (0 : ℝ) ≤ r * (q : ℝ) / (ceilMul r q : ℝ) := by positivity
    linarith
  have hxmem : r * (q : ℝ) / (ceilMul r q : ℝ) ∈ Set.Icc (-1) 1 :=
    ⟨le_of_lt hx0, le_of_lt hx1⟩
  have heta : eta r q = 1 / 2 * Real.log ((1 + r * (q : ℝ) / (ceilMul r q : ℝ))
      / (1 - r * (q : ℝ) / (ceilMul r q : ℝ))) := by
    simp only [eta]
    exact Real.artanh_eq_half_log hxmem
  have hKpos : 0 < (1 + r * (q : ℝ) / (ceilMul r q : ℝ))
      / (1 - r * (q : ℝ) / (ceilMul r q : ℝ)) := by
    apply div_pos
    · positivity
    · rw [sub_pos, div_lt_one hPpos]; exact hlt
  have hK : (1 + r * (q : ℝ) / (ceilMul r q : ℝ)) / (1 - r * (q : ℝ) / (ceilMul r q : ℝ))
      < Real.exp (2 * T) := by
    rw [← Real.log_lt_iff_lt_exp hKpos]
    rw [heta] at h
    linarith
  have hkey : (1 + r * (q : ℝ) / (ceilMul r q : ℝ)) / (1 - r * (q : ℝ) / (ceilMul r q : ℝ))
      = ((ceilMul r q : ℝ) + r * (q : ℝ)) / ((ceilMul r q : ℝ) - r * (q : ℝ)) := by
    have h1 : (ceilMul r q : ℝ) ≠ 0 := ne_of_gt hPpos
    have h2 : (ceilMul r q : ℝ) - r * (q : ℝ) ≠ 0 := ne_of_gt hden
    field_simp
    try ring
  rw [hkey, div_lt_iff₀ hden] at hK
  have hP1 : (ceilMul r q : ℝ) < r * (q : ℝ) + 1 := ceilMul_lt_add_one hqpos.le
  nlinarith [hK, hP1, hden, Real.exp_pos (2 * T)]

/-- The sharp finite range: if `q ≥ ⌈(e^{2T}-1)/(2r)⌉` then `η_r(q) ≥ T`. -/
theorem eta_ge_of_Q_T {r T : ℝ} (hr : 0 < r) (hirr : Irrational r) {q : ℕ}
    (hq : ⌈(Real.exp (2 * T) - 1) / (2 * r)⌉₊ ≤ q) : T ≤ eta r (q + 1) := by
  by_contra hcon
  rw [not_le] at hcon
  have h := two_rq_lt_exp hr hirr (Nat.succ_pos q) hcon
  have h' : 2 * r * ((q : ℝ) + 1) < Real.exp (2 * T) - 1 := by
    push_cast at h
    exact h
  have h1 : q + 1 < ⌈(Real.exp (2 * T) - 1) / (2 * r)⌉₊ := by
    rw [Nat.lt_ceil]
    push_cast
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
    nlinarith [h']
  omega

theorem summable_main {r T : ℝ} (hr : 0 < r) (hirr : Irrational r) (_hT : 0 < T) :
    Summable (fun q : ℕ => if eta r (q + 1) < T then W r (q + 1) else 0) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌈(Real.exp (2 * T) - 1) / (2 * r)⌉₊ + 1))
    (fun q hq => ?_)
  rw [Finset.mem_range, not_lt] at hq
  have h1 : T ≤ eta r (q + 1) := eta_ge_of_Q_T hr hirr (le_trans (Nat.le_succ _) hq)
  rw [if_neg (by linarith)]

/-! ## The global estimate, and Lemma A.1 itself -/

/-- Half of `Φ_r(T)`: the sum over the positive half `n₀ = q ≥ 1` of the chamber, with the
rapidity cut-off `|η| < T`.  The other half `n₀ ≤ -1` gives the same sum, which is the factor
`2` in `Phi`. -/
def PhiPos (r T : ℝ) : ℝ := ∑' q : ℕ, ∑' p : ℕ, term r T (q + 1) p

/-- The right-hand side of Lemma A.1 (one sign): `∑_{q≥1} W_r(q) 1{η_r(q) < T}`. -/
def mainSum (r T : ℝ) : ℝ := ∑' q : ℕ, if eta r (q + 1) < T then W r (q + 1) else 0

/-- `Φ_r(T)`, the paper's chamber sum over both signs of `n₀`. -/
def Phi (r T : ℝ) : ℝ := 2 * PhiPos r T

theorem dom_eq {r : ℝ} (hr : 0 < r) (q : ℕ) :
    (2 * r * ((q : ℝ) + 1))⁻¹ ^ 3 = (2 * r)⁻¹ ^ 3 * (((q + 1 : ℕ) : ℝ)⁻¹) ^ 3 := by
  have h1 : (2 * r) ≠ 0 := by positivity
  have h2 : ((q : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem summable_dom {r : ℝ} (hr : 0 < r) :
    Summable (fun q : ℕ => (2 * r * ((q : ℝ) + 1))⁻¹ ^ 3) :=
  (summable_zeta3.mul_left ((2 * r)⁻¹ ^ 3)).congr (fun q => (dom_eq hr q).symm)

theorem tsum_dom {r : ℝ} (hr : 0 < r) :
    (∑' q : ℕ, (2 * r * ((q : ℝ) + 1))⁻¹ ^ 3) = (2 * r)⁻¹ ^ 3 * zeta3 := by
  rw [tsum_congr (fun q => dom_eq hr q)]
  exact tsum_mul_left

theorem PhiPos_sub_mainSum_bounds {r T : ℝ} (hr : 1 < r) (hirr : Irrational r) (hT : 0 < T) :
    0 ≤ PhiPos r T - mainSum r T ∧ PhiPos r T - mainSum r T ≤ (2 * r)⁻¹ ^ 3 * zeta3 ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hnn : ∀ q : ℕ, 0 ≤ (∑' p : ℕ, term r T (q + 1) p)
      - (if eta r (q + 1) < T then W r (q + 1) else 0) :=
    fun q => (per_q_bound (T := T) hr0 hirr (Nat.succ_pos q)).1
  have hle : ∀ q : ℕ, (∑' p : ℕ, term r T (q + 1) p)
      - (if eta r (q + 1) < T then W r (q + 1) else 0)
      ≤ (2 * r * ((q : ℝ) + 1))⁻¹ ^ 3 * zeta3 := by
    intro q
    have h := (per_q_bound (T := T) hr0 hirr (Nat.succ_pos q)).2
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hdom : Summable (fun q : ℕ => (2 * r * ((q : ℝ) + 1))⁻¹ ^ 3 * zeta3) :=
    (summable_dom hr0).mul_right zeta3
  have he_summ : Summable (fun q : ℕ => (∑' p : ℕ, term r T (q + 1) p)
      - (if eta r (q + 1) < T then W r (q + 1) else 0)) :=
    Summable.of_nonneg_of_le hnn hle hdom
  have hM : Summable (fun q : ℕ => if eta r (q + 1) < T then W r (q + 1) else 0) :=
    summable_main hr0 hirr hT
  have hA : Summable (fun q : ℕ => ∑' p : ℕ, term r T (q + 1) p) := by
    have h := he_summ.add hM
    refine h.congr (fun q => ?_)
    ring
  have hsub : PhiPos r T - mainSum r T
      = ∑' q : ℕ, ((∑' p : ℕ, term r T (q + 1) p)
          - (if eta r (q + 1) < T then W r (q + 1) else 0)) := by
    rw [PhiPos, mainSum, ← Summable.tsum_sub hA hM]
  have hdomval : (∑' q : ℕ, (2 * r * ((q : ℝ) + 1))⁻¹ ^ 3 * zeta3)
      = (2 * r)⁻¹ ^ 3 * zeta3 ^ 2 := by
    rw [tsum_mul_right, tsum_dom hr0]
    ring
  constructor
  · rw [hsub]
    exact tsum_nonneg hnn
  · rw [hsub]
    have h := Summable.tsum_le_tsum hle he_summ hdom
    linarith [hdomval]

/-- **Lemma A.1** (`lem:onet` of the rapidity paper), in the paper's notation:
`0 ≤ Φ_r(T) - 2 ∑_{q≥1} W_r(q) 1{η_r(q) < T} ≤ 2 ζ(3)^2 (2r)^{-3}`
for every irrational `r > 1` and every `T > 0`. -/
theorem lem_onet (r T : ℝ) (hr : 1 < r) (hirr : Irrational r) (hT : 0 < T) :
    0 ≤ Phi r T - 2 * mainSum r T ∧ Phi r T - 2 * mainSum r T ≤ 2 * (2 * r)⁻¹ ^ 3 * zeta3 ^ 2 := by
  obtain ⟨h1, h2⟩ := PhiPos_sub_mainSum_bounds hr hirr hT
  have hPhi : Phi r T = 2 * PhiPos r T := rfl
  constructor
  · rw [hPhi]; linarith
  · rw [hPhi]; linarith

/-! ## Both signs of `n₀`: the factor `2` in `Φ_r(T)`

`Φ_r(T)` is the sum over the chamber `n₄ > r|n₀|` of *both* signs of `n₀`.  We have defined
`PhiPos` as the sum over `n₀ ≥ 1` and `Phi = 2 * PhiPos`; here we check that the two halves
really agree, i.e. that `Phi` is the sum over all `n₀ ≠ 0`. -/

/-- `artanh` is odd on `(-1,1)`. -/
theorem artanh_neg {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Real.artanh (-x) = - Real.artanh x := by
  have h1 : (-x) ∈ Set.Icc (-1) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have h2 : x ∈ Set.Icc (-1) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  rw [Real.artanh_eq_half_log h1, Real.artanh_eq_half_log h2]
  have h3 : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
    rw [inv_div]
    ring_nf
  rw [h3, Real.log_inv]
  ring

/-- On the chamber, the rapidity of the point `(-q, p)` is minus the rapidity of `(q, p)`;
since the latter is nonnegative, the two have the same `|η|`. -/
theorem abs_artanh_neg {r : ℝ} (hr : 0 < r) {q p : ℕ} (hp : r * (q : ℝ) < (p : ℝ)) :
    |Real.artanh (-(r * (q : ℝ)) / (p : ℝ))| = Real.artanh (r * (q : ℝ) / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by
    have h1 : (0 : ℝ) ≤ r * (q : ℝ) := mul_nonneg hr.le (Nat.cast_nonneg q)
    linarith
  have hx0 : (0 : ℝ) ≤ r * (q : ℝ) / (p : ℝ) := by positivity
  have hx1 : r * (q : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one hp0]; exact hp
  have hxmem : r * (q : ℝ) / (p : ℝ) ∈ Set.Ioo (-1) 1 := ⟨by linarith, hx1⟩
  have hneg : -(r * (q : ℝ)) / (p : ℝ) = -(r * (q : ℝ) / (p : ℝ)) := by ring
  rw [hneg, artanh_neg hxmem, abs_neg, abs_of_nonneg (Real.artanh_nonneg hx0)]

/-- The summand of `Φ` on the negative half `n₀ ≤ -1`. -/
def termNeg (r T : ℝ) (q p : ℕ) : ℝ :=
  if r * (q : ℝ) < (p : ℝ) ∧ |Real.artanh (-(r * (q : ℝ)) / (p : ℝ))| < T then
    (Q r p q)⁻¹ ^ 3
  else 0

theorem termNeg_eq (hr : 0 < r) (q p : ℕ) : termNeg r T q p = term r T q p := by
  unfold termNeg term
  by_cases hc : r * (q : ℝ) < (p : ℝ)
  · have habs := abs_artanh_neg hr hc
    by_cases h2 : Real.artanh (r * (q : ℝ) / (p : ℝ)) < T
    · rw [if_pos ⟨hc, by rw [habs]; exact h2⟩, if_pos ⟨hc, h2⟩]
    · rw [if_neg (by rintro ⟨-, h⟩; exact h2 (by rwa [habs] at h)),
        if_neg (by rintro ⟨-, h⟩; exact h2 h)]
  · rw [if_neg (by rintro ⟨h, -⟩; exact hc h), if_neg (by rintro ⟨h, -⟩; exact hc h)]

/-- The sum of `Φ` over the negative half `n₀ ≤ -1`. -/
def PhiNeg (r T : ℝ) : ℝ := ∑' q : ℕ, ∑' p : ℕ, termNeg r T (q + 1) p

theorem PhiNeg_eq_PhiPos {r T : ℝ} (hr : 0 < r) : PhiNeg r T = PhiPos r T := by
  unfold PhiNeg PhiPos
  apply tsum_congr
  intro q
  apply tsum_congr
  intro p
  exact termNeg_eq hr (q + 1) p

/-- `Φ_r(T)`, as defined (`2 * PhiPos`), is the sum over **both** signs of `n₀ ≠ 0`. -/
theorem Phi_eq_pos_add_neg {r T : ℝ} (hr : 0 < r) :
    Phi r T = PhiPos r T + PhiNeg r T := by
  rw [Phi, PhiNeg_eq_PhiPos hr]
  ring

/-! ## `zeta3` is `ζ(3) = re (riemannZeta 3)` -/

theorem zeta3_eq_riemannZeta : zeta3 = (riemannZeta (3 : ℂ)).re := by
  have h1 : riemannZeta (3 : ℂ) = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ 3 := by
    have h := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (3 : ℂ)) (by norm_num)
    simpa using h
  have h2 : ((zeta3 : ℝ) : ℂ) = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ 3 := by
    rw [zeta3, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    push_cast
    rw [one_div, inv_pow]
  have h3 : ((zeta3 : ℝ) : ℂ) = riemannZeta (3 : ℂ) := by
    rw [h2, ← h1]
  rw [← h3, Complex.ofReal_re]

/-- **Lemma A.1** restated with Mathlib's `riemannZeta`: the constant is
`2 ζ(3)^2 (2r)^{-3}` with `ζ(3) = (riemannZeta 3).re`. -/
theorem lem_onet_riemannZeta (r T : ℝ) (hr : 1 < r) (hirr : Irrational r) (hT : 0 < T) :
    0 ≤ Phi r T - 2 * mainSum r T ∧
      Phi r T - 2 * mainSum r T ≤ 2 * (2 * r)⁻¹ ^ 3 * (riemannZeta (3 : ℂ)).re ^ 2 := by
  have h := lem_onet r T hr hirr hT
  rwa [zeta3_eq_riemannZeta] at h

end RapidityOnet

/-! ## Axiom audit -/

#print axioms RapidityOnet.le_ceilMul
#print axioms RapidityOnet.ceilMul_lt_add_one
#print axioms RapidityOnet.lt_ceilMul
#print axioms RapidityOnet.delta_pos
#print axioms RapidityOnet.delta_lt_one
#print axioms RapidityOnet.delta_add
#print axioms RapidityOnet.Q_eq
#print axioms RapidityOnet.Q_pos_iff
#print axioms RapidityOnet.Q_at_ceil
#print axioms RapidityOnet.term_nonneg
#print axioms RapidityOnet.term_eq_zero_of_lt_ceil
#print axioms RapidityOnet.term_at_ceil
#print axioms RapidityOnet.inv_pow_three_le_inv_pow_three
#print axioms RapidityOnet.term_tail_le
#print axioms RapidityOnet.summable_zeta3
#print axioms RapidityOnet.zeta3_alt
#print axioms RapidityOnet.summable_inv_cube
#print axioms RapidityOnet.summable_term
#print axioms RapidityOnet.per_q_bound
#print axioms RapidityOnet.log_ceil_le_two_eta
#print axioms RapidityOnet.two_rq_lt_exp
#print axioms RapidityOnet.eta_ge_of_Q_T
#print axioms RapidityOnet.summable_main
#print axioms RapidityOnet.dom_eq
#print axioms RapidityOnet.summable_dom
#print axioms RapidityOnet.tsum_dom
#print axioms RapidityOnet.PhiPos_sub_mainSum_bounds
#print axioms RapidityOnet.lem_onet
#print axioms RapidityOnet.artanh_neg
#print axioms RapidityOnet.abs_artanh_neg
#print axioms RapidityOnet.termNeg_eq
#print axioms RapidityOnet.PhiNeg_eq_PhiPos
#print axioms RapidityOnet.Phi_eq_pos_add_neg
#print axioms RapidityOnet.zeta3_eq_riemannZeta
#print axioms RapidityOnet.lem_onet_riemannZeta
