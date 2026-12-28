import Mathlib

/-!
# The reduction from (U) to density-zero invariance, machine-checked

Setting: `r = [a_0; a_1, a_2, …]` irrational, level masses
`L_n = 2 ∑_{q_{n-1} < q ≤ q_n} w_q` and clock increments `Λ_n = log (q_{n+1}/q_n)`.
The amplitude, when it exists, is the Cesàro ratio
`a_η(r) = lim_N (∑_{n<N} L_n) / (∑_{n<N} Λ_n)`.

This file verifies, with no unproved step:

* `clock_identity`  : the accumulated clock telescopes to `log q_N - log q_0`;
* `clock_growth`    : if every digit is `≥ 1` then `log q_N ≥ (log 2 / 4) N`, so the
                      clock grows at least linearly (no hypothesis needed: `q_{n+2} ≥ 2 q_n`);
* `cesaro_ratio_invariance` : additive bounded influence `+` density zero `⟹` the Cesàro
                      ratio of the perturbed data exists and equals the unperturbed one;
* `conjecture_A_given_U` : the same statement written in the exact shape of the problem,
                      with `s N = #{j < N : a j ≠ a' j}`;
* `density_zero_sharp` : the density-zero hypothesis is not redundant — with `s N = N`
                      all the other hypotheses hold and the conclusion fails.

Everything is independent of the unproved estimate (U): (U) is exactly the hypothesis
`hU1`/`hU2` that is *assumed* here and nowhere discharged.
-/

open Filter
open scoped Topology

namespace Rapidity

/-! ## 1. The clock -/

/-- Telescoping of the clock: with `Λ n = log (q (n+1) / q n)` the accumulated clock
up to level `N` is `log (q N) - log (q 0)`. -/
theorem clock_identity (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (N : ℕ) :
    ∑ n ∈ Finset.range N, Real.log (q (n + 1) / q n) = Real.log (q N) - Real.log (q 0) := by
  have h : ∀ n : ℕ, Real.log (q (n + 1) / q n) = Real.log (q (n + 1)) - Real.log (q n) :=
    fun n => Real.log_div (ne_of_gt (hq _)) (ne_of_gt (hq _))
  simp only [h]
  exact Finset.sum_range_sub (fun n => Real.log (q n)) N

/-- Denominator recursion of `[a_0; a_1, a_2, …]`: `q_{-1} = 0`, `q_0 = 1`,
`q_{n+1} = a_{n+1} q_n + q_{n-1}`. -/
def cfDenom (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 1
  | (n + 2) => a (n + 2) * cfDenom a (n + 1) + cfDenom a n

theorem cfDenom_pos (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a n) : ∀ n, 1 ≤ cfDenom a n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [cfDenom]
  | one => simpa [cfDenom] using ha 1
  | more n ih1 ih2 =>
      rw [cfDenom]
      have h3 : 1 ≤ a (n + 2) := ha (n + 2)
      nlinarith [ih1, ih2, h3]

theorem cfDenom_mono (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a n) : ∀ n, cfDenom a n ≤ cfDenom a (n + 1) := by
  intro n
  rcases n with _ | k
  · simpa [cfDenom] using ha 1
  rcases k with _ | j
  · have h2 : 1 ≤ a 2 := ha 2
    have h1 : 1 ≤ cfDenom a 1 := cfDenom_pos a ha 1
    rw [cfDenom]
    simp only [cfDenom]
    nlinarith
  · have h3 : 1 ≤ a (j + 3) := ha (j + 3)
    have h1 : 0 ≤ cfDenom a (j + 1) := by have := cfDenom_pos a ha (j + 1); omega
    have h2 : 0 ≤ cfDenom a (j + 2) := by have := cfDenom_pos a ha (j + 2); omega
    have key : cfDenom a (j + 2) ≤ cfDenom a (j + 3) := by
      conv_rhs => rw [show j + 3 = (j + 1) + 2 by ring, cfDenom]
      nlinarith [Nat.le_mul_of_pos_left (cfDenom a (j + 2)) h3]
    rw [show j + 1 + 1 = j + 2 by ring]
    exact key

theorem cfDenom_monotone (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a n) : Monotone (cfDenom a) :=
  monotone_nat_of_le_succ (cfDenom_mono a ha)

theorem cfDenom_double (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a n) (n : ℕ) :
    2 * cfDenom a n ≤ cfDenom a (n + 2) := by
  conv_rhs => rw [cfDenom]
  have h1 : 1 ≤ a (n + 2) := ha (n + 2)
  have h2 : cfDenom a n ≤ cfDenom a (n + 1) := cfDenom_mono a ha n
  have h3 : cfDenom a n ≤ a (n + 2) * cfDenom a (n + 1) :=
    le_trans h2 (Nat.le_mul_of_pos_left _ h1)
  omega

theorem cfDenom_ge_pow_even (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a n) :
    ∀ m : ℕ, 2 ^ m ≤ cfDenom a (2 * m) := by
  intro m
  induction m with
  | zero => simp [cfDenom]
  | succ k ih =>
      have h := cfDenom_double a ha (2 * k)
      rw [show 2 * k + 2 = 2 * (k + 1) by ring] at h
      calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        _ ≤ 2 * cfDenom a (2 * k) := by omega
        _ ≤ cfDenom a (2 * (k + 1)) := h

theorem cfDenom_ge_pow (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a n) (N : ℕ) :
    2 ^ (N / 2) ≤ cfDenom a N := by
  have hmono : cfDenom a (2 * (N / 2)) ≤ cfDenom a N :=
    cfDenom_monotone a ha (by have := Nat.div_mul_le_self N 2; omega)
  have heven := cfDenom_ge_pow_even a ha (N / 2)
  rw [show 2 * (N / 2) = (N / 2) * 2 by ring] at heven hmono
  exact le_trans heven hmono

/-- **Clock growth.**  If every digit is `≥ 1` then `log q_N ≥ (log 2 / 4) N`: the
accumulated clock grows at least linearly, uniformly in the digits. -/
theorem clock_growth (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a n) :
    ∀ N : ℕ, 2 ≤ N → (Real.log 2 / 4) * (N : ℝ) ≤ Real.log (cfDenom a N) := by
  intro N hN
  have hpow : 2 ^ (N / 2) ≤ cfDenom a N := cfDenom_ge_pow a ha N
  have hq : 0 < (cfDenom a N : ℝ) := by
    have := cfDenom_pos a ha N
    exact_mod_cast this
  have hcast : (2 : ℝ) ^ (N / 2) ≤ (cfDenom a N : ℝ) := by exact_mod_cast hpow
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (N / 2) := by positivity
  have hlog : Real.log ((2 : ℝ) ^ (N / 2)) ≤ Real.log (cfDenom a N : ℝ) :=
    Real.log_le_log hpowpos hcast
  rw [Real.log_pow] at hlog
  have hdiv : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
    have h := Nat.div_add_mod N 2
    have hmod : N % 2 ≤ 1 := by have := Nat.mod_lt N (by norm_num : 0 < 2); omega
    have h2 : N ≤ 2 * (N / 2) + 1 := by omega
    exact_mod_cast h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmain : (Real.log 2 / 4) * (N : ℝ) ≤ (N / 2 : ℕ) * Real.log 2 := by nlinarith
  linarith

/-! ## 2. The additive-influence / density-zero transfer -/

/-- **The reduction core.**  If the accumulated masses differ by at most `C * s N` and the
accumulated clocks differ by at most `C * s N`, both clocks grow at least linearly, and
`s N / N → 0`, then `F N / G N → L` forces `F' N / G' N → L`.  Both the value of the limit
and its existence are transferred. -/
theorem cesaro_ratio_invariance (F F' G G' : ℕ → ℝ) (s : ℕ → ℝ) (C c L : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hs : ∀ N : ℕ, 0 ≤ s N)
    (hsN : Tendsto (fun N : ℕ => s N / (N : ℝ)) atTop (𝓝 0))
    (hG : ∀ N : ℕ, 2 ≤ N → c * (N : ℝ) ≤ G N)
    (hG' : ∀ N : ℕ, 2 ≤ N → c * (N : ℝ) ≤ G' N)
    (hdF : ∀ N : ℕ, |F N - F' N| ≤ C * s N)
    (hdG : ∀ N : ℕ, |G N - G' N| ≤ C * s N)
    (hF : Tendsto (fun N : ℕ => F N / G N) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => F' N / G' N) atTop (𝓝 L) := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hb : Tendsto (fun N : ℕ => C * s N / (c * (N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (C / c) * (s N / (N : ℝ))) atTop (𝓝 0) := by
      simpa using hsN.const_mul (C / c)
    refine Tendsto.congr' ?_ h1
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNne : (N : ℝ) ≠ 0 := by
      have : N ≠ 0 := by omega
      exact_mod_cast this
    field_simp
  have hb0 : ∀ N : ℕ, 0 ≤ C * s N / (c * (N : ℝ)) := by
    intro N
    have h1 : 0 ≤ C * s N := mul_nonneg hC (hs N)
    have hN0 : (0 : ℝ) ≤ c * (N : ℝ) := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      positivity
    exact div_nonneg h1 hN0
  have hNpos : ∀ N : ℕ, 2 ≤ N → (0 : ℝ) < (N : ℝ) := by
    intro N hN
    have : N ≠ 0 := by omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have hGpos : ∀ N : ℕ, 2 ≤ N → 0 < G N := by
    intro N hN
    have h : 0 < c * (N : ℝ) := mul_pos hc (hNpos N hN)
    linarith [hG N hN]
  have hG'pos : ∀ N : ℕ, 2 ≤ N → 0 < G' N := by
    intro N hN
    have h : 0 < c * (N : ℝ) := mul_pos hc (hNpos N hN)
    linarith [hG' N hN]
  have hbound : ∀ N : ℕ, 2 ≤ N →
      |(F N - F' N) / G' N| ≤ C * s N / (c * (N : ℝ)) := by
    intro N hN
    have hGN : 0 < G' N := hG'pos N hN
    rw [abs_div, abs_of_pos hGN, div_le_iff₀ hGN]
    have hbN : 0 ≤ C * s N / (c * (N : ℝ)) := hb0 N
    have h3 : (C * s N / (c * (N : ℝ))) * (c * (N : ℝ)) = C * s N := by
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt (hNpos N hN)
      field_simp
    have h2 : (C * s N / (c * (N : ℝ))) * (c * (N : ℝ)) ≤
        (C * s N / (c * (N : ℝ))) * G' N :=
      mul_le_mul_of_nonneg_left (hG' N hN) hbN
    linarith [hdF N, h2, h3.le]
  have hboundG : ∀ N : ℕ, 2 ≤ N →
      |(G N - G' N) / G' N| ≤ C * s N / (c * (N : ℝ)) := by
    intro N hN
    have hGN : 0 < G' N := hG'pos N hN
    rw [abs_div, abs_of_pos hGN, div_le_iff₀ hGN]
    have hbN : 0 ≤ C * s N / (c * (N : ℝ)) := hb0 N
    have h3 : (C * s N / (c * (N : ℝ))) * (c * (N : ℝ)) = C * s N := by
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt (hNpos N hN)
      field_simp
    have h2 : (C * s N / (c * (N : ℝ))) * (c * (N : ℝ)) ≤
        (C * s N / (c * (N : ℝ))) * G' N :=
      mul_le_mul_of_nonneg_left (hG' N hN) hbN
    linarith [hdG N, h2, h3.le]
  have hdFq : Tendsto (fun N : ℕ => (F N - F' N) / G' N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N => C * s N / (c * (N : ℝ))) ?_ hb
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    rw [Real.norm_eq_abs]
    exact hbound N hN
  have hdGq : Tendsto (fun N : ℕ => (G N - G' N) / G' N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N => C * s N / (c * (N : ℝ))) ?_ hb
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    rw [Real.norm_eq_abs]
    exact hboundG N hN
  have hratio : Tendsto (fun N : ℕ => G N / G' N) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => 1 + (G N - G' N) / G' N) atTop (𝓝 (1 + 0)) :=
      hdGq.const_add 1
    rw [add_zero] at h1
    refine Tendsto.congr' ?_ h1
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hGN : G' N ≠ 0 := ne_of_gt (hG'pos N hN)
    field_simp
    ring
  have hmul : Tendsto (fun N : ℕ => (F N / G N) * (G N / G' N)) atTop (𝓝 L) := by
    have h := hF.mul hratio
    simpa using h
  have hsub : Tendsto (fun N : ℕ => (F N / G N) * (G N / G' N) - (F N - F' N) / G' N)
      atTop (𝓝 L) := by
    simpa using hmul.sub hdFq
  refine Tendsto.congr' ?_ hsub
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hGN : G' N ≠ 0 := ne_of_gt (hG'pos N hN)
  have hGn : G N ≠ 0 := ne_of_gt (hGpos N hN)
  field_simp
  ring

/-- The changed-digit count `s N = #{j < N : a j ≠ a' j}`, as a real number. -/
noncomputable def changedCount (a a' : ℕ → ℕ) (N : ℕ) : ℝ :=
  (((Finset.range N).filter (fun j => a j ≠ a' j)).card : ℝ)

/-- **Conjecture A, given (U), in the shape of the problem.**

`Lm`, `Lm'` are the level masses `L_n` of the two digit sequences, `Lc`, `Lc'` their clock
increments `Λ_n`.  `hU1`, `hU2` are literally estimate (U); `hdens` is the density-zero
hypothesis on the set where the digits differ; `hclock`, `hclock'` are the linear growth of
the accumulated clock, which `clock_growth` discharges from `a_n ≥ 1` alone.  The conclusion
is Conjecture A: the perturbed amplitude exists and equals the unperturbed one. -/
theorem conjecture_A_given_U (a a' : ℕ → ℕ) (Lm Lm' Lc Lc' : ℕ → ℝ) (C c L : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hdens : Tendsto (fun N : ℕ => changedCount a a' N / (N : ℝ)) atTop (𝓝 0))
    (hclock : ∀ N : ℕ, 2 ≤ N → c * (N : ℝ) ≤ ∑ n ∈ Finset.range N, Lc n)
    (hclock' : ∀ N : ℕ, 2 ≤ N → c * (N : ℝ) ≤ ∑ n ∈ Finset.range N, Lc' n)
    (hU1 : ∀ N : ℕ,
      |(∑ n ∈ Finset.range N, Lm n) - (∑ n ∈ Finset.range N, Lm' n)| ≤ C * changedCount a a' N)
    (hU2 : ∀ N : ℕ,
      |(∑ n ∈ Finset.range N, Lc n) - (∑ n ∈ Finset.range N, Lc' n)| ≤ C * changedCount a a' N)
    (hlim : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, Lm n) / (∑ n ∈ Finset.range N, Lc n))
      atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, Lm' n) / (∑ n ∈ Finset.range N, Lc' n))
      atTop (𝓝 L) := by
  have hs : ∀ N : ℕ, 0 ≤ changedCount a a' N := fun N => Nat.cast_nonneg _
  exact cesaro_ratio_invariance (fun N => ∑ n ∈ Finset.range N, Lm n)
    (fun N => ∑ n ∈ Finset.range N, Lm' n) (fun N => ∑ n ∈ Finset.range N, Lc n)
    (fun N => ∑ n ∈ Finset.range N, Lc' n) (changedCount a a') C c L hc hC hs hdens
    hclock hclock' hU1 hU2 hlim

/-! ## 3. The density-zero hypothesis is not redundant -/

/-- **Sharpness.**  With `s N = N` (indices of density one) every hypothesis of the
reduction except `s N / N → 0` holds, and the conclusion fails: masses `N` against `2N`
with the same clock `N` give ratio `1` against ratio `2`.  So the density-zero hypothesis of
Conjecture A cannot be dropped, and (U) alone does not give invariance. -/
theorem density_zero_sharp :
    ∃ (F F' G G' s : ℕ → ℝ) (C c L : ℝ),
      0 < c ∧ 0 ≤ C ∧ (∀ N : ℕ, 0 ≤ s N) ∧
      (∀ N : ℕ, 2 ≤ N → c * (N : ℝ) ≤ G N) ∧
      (∀ N : ℕ, 2 ≤ N → c * (N : ℝ) ≤ G' N) ∧
      (∀ N : ℕ, |F N - F' N| ≤ C * s N) ∧
      (∀ N : ℕ, |G N - G' N| ≤ C * s N) ∧
      Tendsto (fun N : ℕ => F N / G N) atTop (𝓝 L) ∧
      ¬ Tendsto (fun N : ℕ => F' N / G' N) atTop (𝓝 L) := by
  refine ⟨fun N => (N : ℝ), fun N => 2 * (N : ℝ), fun N => (N : ℝ), fun N => (N : ℝ),
    fun N => (N : ℝ), 2, 1, 1, by norm_num, by norm_num, fun N => Nat.cast_nonneg N,
    fun N hN => by simp, fun N hN => by simp, ?_, ?_, ?_, ?_⟩
  · -- masses differ by exactly `N`, and `C * s N = 2 * N`
    intro N
    have hz : (N : ℝ) - 2 * (N : ℝ) = -((N : ℝ)) := by ring
    rw [hz, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]
    have hN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
    nlinarith
  · -- the clocks are equal
    intro N
    have hz : (N : ℝ) - (N : ℝ) = 0 := by ring
    rw [hz, abs_zero]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg N)
  · -- unperturbed ratio is constantly `1`
    have heq : (fun N : ℕ => (N : ℝ) / (N : ℝ)) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hNne : (N : ℝ) ≠ 0 := by
        have : N ≠ 0 := by omega
        exact_mod_cast this
      field_simp
    exact Tendsto.congr' heq.symm tendsto_const_nhds
  · -- perturbed ratio is constantly `2`, so it cannot tend to `1`
    intro hbad
    have heq : (fun N : ℕ => 2 * (N : ℝ) / (N : ℝ)) =ᶠ[atTop] fun _ => (2 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hNne : (N : ℝ) ≠ 0 := by
        have : N ≠ 0 := by omega
        exact_mod_cast this
      field_simp
    have h2 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 (1 : ℝ)) := Tendsto.congr' heq hbad
    have h1 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 (2 : ℝ)) := tendsto_const_nhds
    exact absurd (tendsto_nhds_unique h2 h1) (by norm_num)

/-- The accumulated clock, realised by the denominator recursion, is `log q_N`
(the clock identity together with `q_0 = 1`). -/
theorem clock_sum_eq_log (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a n) (N : ℕ) :
    ∑ n ∈ Finset.range N, Real.log ((cfDenom a (n + 1) : ℝ) / (cfDenom a n : ℝ))
      = Real.log (cfDenom a N) := by
  rw [clock_identity (fun n => (cfDenom a n : ℝ)) ?_ N]
  · simp [cfDenom]
  · intro n
    have := cfDenom_pos a ha n
    exact_mod_cast this

/-- **Conjecture A modulo (U), with the clock realised by the recursion.**

Hypotheses: the digits of both sequences are `≥ 1`; `hdens` is density zero for the set where
they differ; `hU1`, `hU2` are estimate (U) for the level masses and for the clock
increments `Λ n = log (q (n+1) / q n)`; `hlim` says the unperturbed level ratio converges
(this is the definition of `a_η` once the level decomposition is granted).

Conclusion: the perturbed level ratio converges to the same limit.  The linear growth of the
clock that the abstract theorem needs is *not* assumed: it is `clock_growth`. -/
theorem conjecture_A_modulo_U (a a' : ℕ → ℕ) (ha : ∀ n, 1 ≤ a n) (ha' : ∀ n, 1 ≤ a' n)
    (Lm Lm' : ℕ → ℝ) (C L : ℝ) (hC : 0 ≤ C)
    (hdens : Tendsto (fun N : ℕ => changedCount a a' N / (N : ℝ)) atTop (𝓝 0))
    (hU1 : ∀ N : ℕ,
      |(∑ n ∈ Finset.range N, Lm n) - (∑ n ∈ Finset.range N, Lm' n)| ≤ C * changedCount a a' N)
    (hU2 : ∀ N : ℕ,
      |(∑ n ∈ Finset.range N, Real.log ((cfDenom a (n + 1) : ℝ) / (cfDenom a n : ℝ)))
        - (∑ n ∈ Finset.range N, Real.log ((cfDenom a' (n + 1) : ℝ) / (cfDenom a' n : ℝ)))|
        ≤ C * changedCount a a' N)
    (hlim : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, Lm n) /
      (∑ n ∈ Finset.range N, Real.log ((cfDenom a (n + 1) : ℝ) / (cfDenom a n : ℝ))))
      atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, Lm' n) /
      (∑ n ∈ Finset.range N, Real.log ((cfDenom a' (n + 1) : ℝ) / (cfDenom a' n : ℝ))))
      atTop (𝓝 L) := by
  have hlog2 : 0 < Real.log 2 / 4 := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    linarith
  have hclock : ∀ N : ℕ, 2 ≤ N →
      (Real.log 2 / 4) * (N : ℝ) ≤
        ∑ n ∈ Finset.range N, Real.log ((cfDenom a (n + 1) : ℝ) / (cfDenom a n : ℝ)) := by
    intro N hN
    rw [clock_sum_eq_log a ha N]
    exact clock_growth a ha N hN
  have hclock' : ∀ N : ℕ, 2 ≤ N →
      (Real.log 2 / 4) * (N : ℝ) ≤
        ∑ n ∈ Finset.range N, Real.log ((cfDenom a' (n + 1) : ℝ) / (cfDenom a' n : ℝ)) := by
    intro N hN
    rw [clock_sum_eq_log a' ha' N]
    exact clock_growth a' ha' N hN
  exact conjecture_A_given_U a a' Lm Lm'
    (fun n => Real.log ((cfDenom a (n + 1) : ℝ) / (cfDenom a n : ℝ)))
    (fun n => Real.log ((cfDenom a' (n + 1) : ℝ) / (cfDenom a' n : ℝ)))
    C (Real.log 2 / 4) L hlog2 hC hdens hclock hclock' hU1 hU2 hlim


end Rapidity

/-! ## Axiom checks -/
#print axioms Rapidity.clock_identity
#print axioms Rapidity.cfDenom
#print axioms Rapidity.cfDenom_ge_pow
#print axioms Rapidity.clock_growth
#print axioms Rapidity.cesaro_ratio_invariance
#print axioms Rapidity.conjecture_A_given_U
#print axioms Rapidity.conjecture_A_modulo_U
#print axioms Rapidity.density_zero_sharp
