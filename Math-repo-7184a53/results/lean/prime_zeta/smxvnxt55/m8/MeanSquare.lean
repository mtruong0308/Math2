import Basic
import Avg
import Transfer
import PrimeAP

/-!
# The mean square of `P(σ + i t)`

We prove the mean-square limit
`lim_{T→∞} (1/T) ∫_0^T ‖P(σ + i t)‖^2 dt = P(2σ)` (the `τ = 0` case of the
autocorrelation identity, and a consequence of the finite-`T` formula R2(c)).
The proof expands the finite prime truncations into exponentials and uses orthogonality
of distinct frequencies `log p`, then passes to the limit using uniform convergence.
-/

open Complex Filter Topology MeasureTheory

namespace KKPrimeZeta

/-- The real weight `w_n = n^{-σ}` for prime `n`, and `0` otherwise. -/
noncomputable def primeWeight (σ : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (n : ℝ) ^ (-σ) else 0

lemma primeWeight_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ primeWeight σ n := by
  unfold primeWeight
  split_ifs
  · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · exact le_rfl

lemma primeWeight_eq_primeAmp (σ : ℝ) (p : Nat.Primes) :
    primeWeight σ (p : ℕ) = primeAmp σ p := by
  simp [primeWeight, primeAmp, p.2]

lemma tsum_primeWeight_eq_primeZetaReal (σ : ℝ) :
    (∑' n : ℕ, primeWeight σ n) = ∑' p : Nat.Primes, primeAmp σ p := by
  have h : (∑' n : ℕ, primeWeight σ n)
      = ∑' n : ℕ, if n.Prime then (n : ℝ) ^ (-σ) else 0 := rfl
  rw [h, ← Nat.Primes.tsum_eq_tsum_ite (f := fun n : ℕ => (n : ℝ) ^ (-σ))]
  rfl

lemma primeTermLine_eq_weight (σ t : ℝ) (n : ℕ) :
    primeTermLine σ t n =
      ((primeWeight σ n : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((-(Real.log (n : ℝ)) : ℝ)) : ℂ) * (t : ℂ)) := by
  unfold primeTermLine primeWeight
  split_ifs with hn
  · simp [Complex.ofReal_neg]
  · simp

lemma conj_primeTermLine (σ t : ℝ) (n : ℕ) :
    (starRingEnd ℂ) (primeTermLine σ t n) =
      ((primeWeight σ n : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log (n : ℝ)) : ℝ) : ℂ) * (t : ℂ)) := by
  rw [primeTermLine_eq_weight, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  have harg : (starRingEnd ℂ)
      (Complex.I * (((-(Real.log (n : ℝ)) : ℝ)) : ℂ) * (t : ℂ))
      = Complex.I * (((Real.log (n : ℝ)) : ℝ) : ℂ) * (t : ℂ) := by
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [harg]

lemma normSq_partial_complex (σ : ℝ) (N : ℕ) (t : ℝ) :
    (((‖primeZetaLinePartial σ N t‖ ^ 2 : ℝ)) : ℂ) =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        (((primeWeight σ n * primeWeight σ m : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (((Real.log (m : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ) * (t : ℂ)) := by
  let s := Finset.range (N + 1)
  have hnorm : (((‖primeZetaLinePartial σ N t‖ ^ 2 : ℝ)) : ℂ) =
      primeZetaLinePartial σ N t * (starRingEnd ℂ) (primeZetaLinePartial σ N t) := by
    rw [Complex.ofReal_pow, Complex.mul_conj']
  rw [hnorm]
  simp only [primeZetaLinePartial]
  have hconj : (starRingEnd ℂ) (∑ n ∈ s, primeTermLine σ t n)
      = ∑ n ∈ s, (starRingEnd ℂ) (primeTermLine σ t n) := by
    rw [map_sum]
  rw [hconj, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun n hn => Finset.sum_congr rfl (fun m hm => ?_))
  rw [primeTermLine_eq_weight σ t n, conj_primeTermLine σ t m]
  calc (((primeWeight σ n : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((-(Real.log (n : ℝ)) : ℝ)) : ℂ) * (t : ℂ))) *
        (((primeWeight σ m : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((Real.log (m : ℝ)) : ℝ) : ℂ) * (t : ℂ)))
      = (((primeWeight σ n * primeWeight σ m : ℝ)) : ℂ) *
          (Complex.exp (Complex.I * (((-(Real.log (n : ℝ)) : ℝ)) : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I * (((Real.log (m : ℝ)) : ℝ) : ℂ) * (t : ℂ))) := by
        have hmul : ((primeWeight σ n : ℝ) : ℂ) * ((primeWeight σ m : ℝ) : ℂ)
            = (((primeWeight σ n * primeWeight σ m : ℝ)) : ℂ) := by
          push_cast
          ring
        rw [← hmul]
        ring
    _ = (((primeWeight σ n * primeWeight σ m : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (((Real.log (m : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ) * (t : ℂ)) := by
        congr 1
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring


lemma integral_exp_I_mul_zero_T (lam T : ℝ) :
    (∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
      = if lam = 0 then (T : ℂ)
        else (Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ)) - 1) / (Complex.I * (lam : ℂ)) := by
  by_cases h : lam = 0
  · subst h
    rw [if_pos rfl]
    have h1 : ∀ t : ℝ, Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)) = 1 := by
      intro t; simp
    simp only [h1]
    rw [intervalIntegral.integral_const]
    simp
  · rw [if_neg h]
    have hc : Complex.I * (lam : ℂ) ≠ 0 := by simp [h]
    have := integral_exp_mul_complex (a := 0) (b := T) (c := Complex.I * (lam : ℂ)) hc
    simpa using this

lemma tendsto_avg_integral_exp_zero (lam : ℝ) (hlam : lam ≠ 0) :
    Tendsto (fun T : ℝ => (1 / (T : ℂ)) *
      ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) atTop (𝓝 0) := by
  have hbound : ∀ T : ℝ, 0 < T →
      ‖(1 / (T : ℂ)) * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖
        ≤ 2 / (|lam| * T) := by
    intro T hT
    rw [integral_exp_I_mul_zero_T lam T, if_neg hlam]
    have hnorm_exp : ‖Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ))‖ = 1 :=
      norm_exp_I_mul lam T
    have hnormI : ‖Complex.I * (lam : ℂ)‖ = |lam| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnum : ‖Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ)) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ)) - 1‖
          ≤ ‖Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hnorm_exp]; norm_num
    have hTnorm : ‖(T : ℂ)‖ = T := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    have h1 : ‖(1 / (T : ℂ))‖ = 1 / T := by
      rw [norm_div, norm_one, hTnorm]
    calc ‖(1 / (T : ℂ)) *
          ((Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ)) - 1) / (Complex.I * (lam : ℂ)))‖
        = ‖(1 / (T : ℂ))‖ *
          (‖Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ)) - 1‖ / ‖Complex.I * (lam : ℂ)‖) := by
          simp only [norm_mul, norm_div, norm_one]
      _ = (1 / T) * (‖Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ)) - 1‖ / |lam|) := by
          rw [h1, hnormI]
      _ ≤ (1 / T) * (2 / |lam|) := by
          have hpos : 0 < |lam| := abs_pos.mpr hlam
          have hle : ‖Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ)) - 1‖ / |lam| ≤ 2 / |lam| :=
            div_le_div_of_nonneg_right hnum (le_of_lt hpos)
          exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 / (|lam| * T) := by ring_nf
  have hzero : Tendsto (fun T : ℝ => 2 / (|lam| * T)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun T : ℝ => (|lam| * T)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (abs_pos.mpr hlam) tendsto_id)
    have := hinv.const_mul (2 : ℝ)
    simpa [div_eq_mul_inv] using this
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact hbound T hT


/-- For fixed `N`, the mean square of the finite prime truncation tends to the sum of
squares of its coefficients as `T → ∞`. -/
lemma tendsto_finite_meanSquare (σ : ℝ) (N : ℕ) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2)
      atTop (𝓝 (∑ n ∈ Finset.range (N + 1), (primeWeight σ n) ^ 2)) := by
  classical
  let s := Finset.range (N + 1)
  let coeff : ℕ → ℕ → ℂ := fun n m => (((primeWeight σ n * primeWeight σ m : ℝ)) : ℂ)
  let lam : ℕ → ℕ → ℝ := fun n m => Real.log (m : ℝ) - Real.log (n : ℝ)
  let avg : ℝ → ℂ := fun T =>
    (1 / (T : ℂ)) * ∫ t in (0 : ℝ)..T, ((‖primeZetaLinePartial σ N t‖ ^ 2 : ℝ) : ℂ)
  have hcomplex : ∀ T : ℝ, avg T =
      ∑ n ∈ s, ∑ m ∈ s, coeff n m *
        ((1 / (T : ℂ)) * ∫ t in (0 : ℝ)..T,
          Complex.exp (Complex.I * ((lam n m : ℝ) : ℂ) * (t : ℂ))) := by
    intro T
    simp only [avg, coeff, lam]
    simp_rw [normSq_partial_complex]
    have hcont : ∀ n m : ℕ, Continuous (fun t : ℝ =>
        (((primeWeight σ n * primeWeight σ m : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (((Real.log (m : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ) *
            (t : ℂ))) := by
      intro n m; fun_prop
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [intervalIntegral.integral_const_mul]
        ring
      · intro m hm
        exact (hcont n m).intervalIntegrable (μ := volume) 0 T
    · intro n hn
      exact (continuous_finsetSum s (fun m hm => hcont n m)).intervalIntegrable (μ := volume) 0 T
  have hterm : ∀ n ∈ s, ∀ m ∈ s,
      Tendsto (fun T : ℝ => coeff n m * ((1 / (T : ℂ)) *
        ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ((lam n m : ℝ) : ℂ) * (t : ℂ))))
        atTop (𝓝 (if n = m then (((primeWeight σ n) ^ 2 : ℝ) : ℂ) else 0)) := by
    intro n hn m hm
    by_cases hnm : n = m
    · subst hnm
      rw [if_pos rfl]
      have hlam0 : lam n n = 0 := by simp [lam]
      have hEq : ∀ T : ℝ, T ≠ 0 →
          coeff n n * ((1 / (T : ℂ)) *
            ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ((lam n n : ℝ) : ℂ) * (t : ℂ)))
            = (((primeWeight σ n) ^ 2 : ℝ) : ℂ) := by
        intro T hT
        rw [integral_exp_I_mul_zero_T (lam n n) T, if_pos hlam0]
        simp only [coeff]
        have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast hT
        have hw : (((primeWeight σ n * primeWeight σ n : ℝ)) : ℂ)
            = (((primeWeight σ n) ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hw]
        have hcancel : (1 / (T : ℂ)) * (T : ℂ) = 1 := by
          rw [one_div, inv_mul_cancel₀ hTne]
        rw [hcancel, mul_one]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
      exact (hEq T hT).symm
    · rw [if_neg hnm]
      by_cases hcoef : primeWeight σ n * primeWeight σ m = 0
      · have hzero : (fun T : ℝ => coeff n m * ((1 / (T : ℂ)) *
            ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ((lam n m : ℝ) : ℂ) * (t : ℂ))))
            = fun _ => 0 := by
          funext T
          have hc0 : coeff n m = 0 := by
            simp only [coeff]
            rw [hcoef]
            simp
          rw [hc0]
          simp
        rw [hzero]
        exact tendsto_const_nhds
      · have hnprime : n.Prime := by
          by_contra hn'
          apply hcoef
          simp [primeWeight, hn']
        have hmprime : m.Prime := by
          by_contra hm'
          apply hcoef
          simp [primeWeight, hm']
        have hlamne : lam n m ≠ 0 := by
          intro h0
          have hlogs : Real.log (m : ℝ) = Real.log (n : ℝ) := by
            simp only [lam] at h0
            linarith
          have hposn : 0 < (n : ℝ) := by exact_mod_cast hnprime.pos
          have hposm : 0 < (m : ℝ) := by exact_mod_cast hmprime.pos
          have hmn : (m : ℝ) = (n : ℝ) := Real.log_injOn_pos hposm hposn hlogs
          have hnm' : m = n := by exact_mod_cast hmn
          exact hnm hnm'.symm
        have hbase := tendsto_avg_integral_exp_zero (lam n m) hlamne
        have hmul := hbase.const_mul (coeff n m)
        simpa using hmul
  have hsum : Tendsto avg atTop (𝓝 (∑ n ∈ s, ∑ m ∈ s,
      if n = m then (((primeWeight σ n) ^ 2 : ℝ) : ℂ) else 0)) := by
    have h1 := tendsto_finsetSum s (fun n hn => tendsto_finsetSum s (fun m hm => hterm n hn m hm))
    exact Tendsto.congr (fun T => (hcomplex T).symm) h1
  have hdiag : (∑ n ∈ s, ∑ m ∈ s, if n = m then (((primeWeight σ n) ^ 2 : ℝ) : ℂ) else 0)
      = (((∑ n ∈ s, (primeWeight σ n) ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.sum_eq_single n]
    · simp
    · intro m hm hmn
      have hnm : n ≠ m := fun h => hmn h.symm
      simp [hnm]
    · intro h
      exact absurd hn h
  rw [hdiag] at hsum
  have havg_real : ∀ T : ℝ, T ≠ 0 →
      (1 / T) * ∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2 = (avg T).re := by
    intro T hT
    simp only [avg]
    rw [intervalIntegral.integral_ofReal]
    have h1 : (1 / (T : ℂ)) = (((1 / T : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [h1, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hre : Tendsto (fun T : ℝ => (avg T).re) atTop
      (𝓝 (∑ n ∈ s, (primeWeight σ n) ^ 2)) := by
    have hcont : Continuous (fun z : ℂ => z.re) := Complex.continuous_re
    exact (hcont.tendsto _).comp hsum
  refine Tendsto.congr' ?_ hre
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
  exact (havg_real T hT).symm


lemma primeAmp_sq (σ : ℝ) (p : Nat.Primes) :
    (primeAmp σ p) ^ 2 = primeAmp (2 * σ) p := by
  unfold primeAmp
  have hx : 0 < (p : ℝ) := by exact_mod_cast p.2.pos
  calc ((p : ℝ) ^ (-σ)) ^ 2 = (p : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ) := sq _
    _ = (p : ℝ) ^ ((-σ) + (-σ)) := (Real.rpow_add hx (-σ) (-σ)).symm
    _ = (p : ℝ) ^ (-(2 * σ)) := by congr 1; ring

lemma primeWeight_sq (σ : ℝ) (n : ℕ) :
    (primeWeight σ n) ^ 2 = primeWeight (2 * σ) n := by
  unfold primeWeight
  by_cases hn : n.Prime
  · simp only [hn, if_true]
    have hx : 0 < (n : ℝ) := by exact_mod_cast hn.pos
    calc ((n : ℝ) ^ (-σ)) ^ 2 = (n : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) := sq _
      _ = (n : ℝ) ^ ((-σ) + (-σ)) := (Real.rpow_add hx (-σ) (-σ)).symm
      _ = (n : ℝ) ^ (-(2 * σ)) := by congr 1; ring
  · simp [hn]

lemma summable_primeAmp (σ : ℝ) (hσ : 1 < σ) : Summable (primeAmp σ) := by
  exact (Nat.Primes.summable_rpow (r := -σ)).mpr (by linarith)

lemma norm_primeZetaTerm_line (σ t : ℝ) (p : Nat.Primes) :
    ‖primeZetaTerm ((σ : ℂ) + Complex.I * (t : ℂ)) p‖ = primeAmp σ p := by
  rw [norm_primeZetaTerm]
  have hre : (((σ : ℂ) + Complex.I * (t : ℂ)).re) = σ := by simp
  rw [hre]
  rfl

lemma norm_primeZetaLinePartial_le (σ : ℝ) (hσ : 1 < σ) (N : ℕ) (t : ℝ) :
    ‖primeZetaLinePartial σ N t‖ ≤ ∑' p : Nat.Primes, primeAmp σ p := by
  calc ‖primeZetaLinePartial σ N t‖
      ≤ ∑ n ∈ Finset.range (N + 1), ‖primeTermLine σ t n‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.range (N + 1), primeWeight σ n := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        rw [norm_primeTermLine]
        rfl
    _ ≤ ∑' n : ℕ, primeWeight σ n := by
        refine Summable.sum_le_tsum (Finset.range (N + 1))
          (fun i hi => primeWeight_nonneg σ i) ?_
        exact summable_primeWeight σ hσ
    _ = ∑' p : Nat.Primes, primeAmp σ p := tsum_primeWeight_eq_primeZetaReal σ

lemma norm_primeZetaLine_le (σ : ℝ) (hσ : 1 < σ) (t : ℝ) :
    ‖primeZetaLine σ t‖ ≤ ∑' p : Nat.Primes, primeAmp σ p := by
  have hsumP : Summable (fun p : Nat.Primes => primeAmp σ p) := summable_primeAmp σ hσ
  have hnormsum : Summable (fun p : Nat.Primes =>
      ‖primeZetaTerm ((σ : ℂ) + Complex.I * (t : ℂ)) p‖) := by
    refine hsumP.congr (fun p => ?_)
    exact (norm_primeZetaTerm_line σ t p).symm
  calc ‖primeZetaLine σ t‖
      = ‖∑' p : Nat.Primes, primeZetaTerm ((σ : ℂ) + Complex.I * (t : ℂ)) p‖ := rfl
    _ ≤ ∑' p : Nat.Primes, ‖primeZetaTerm ((σ : ℂ) + Complex.I * (t : ℂ)) p‖ :=
        norm_tsum_le_tsum_norm hnormsum
    _ = ∑' p : Nat.Primes, primeAmp σ p := by
        exact tsum_congr (fun p => norm_primeZetaTerm_line σ t p)

/-- The uniform tail bound for the finite prime truncations. -/
lemma norm_sub_partial_le_tailWeight (σ : ℝ) (hσ : 1 < σ) (N : ℕ) (t : ℝ) :
    ‖primeZetaLine σ t - primeZetaLinePartial σ N t‖ ≤
      ∑' k : ℕ, primeWeight σ (k + (N + 1)) := by
  simpa [primeWeight] using norm_sub_partial_le_tail σ hσ N t

lemma tendsto_tailWeight_zero (σ : ℝ) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, primeWeight σ (k + (N + 1))) atTop (𝓝 0) := by
  have h := (tendsto_sum_nat_add (fun n : ℕ => primeWeight σ n)).comp
    (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using h


/-- Comparing the mean square of `P` with that of its `N`-th prime truncation. -/
lemma abs_mean_sub_partial_le (σ : ℝ) (hσ : 1 < σ) (N : ℕ) (T : ℝ) (hT : 0 < T) :
    |(1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLine σ t‖ ^ 2)
      - (1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2)|
      ≤ 2 * (∑' p : Nat.Primes, primeAmp σ p) *
          (∑' k : ℕ, primeWeight σ (k + (N + 1))) := by
  set M := ∑' p : Nat.Primes, primeAmp σ p with hM
  set eps := ∑' k : ℕ, primeWeight σ (k + (N + 1)) with heps
  have hMnonneg : 0 ≤ M := tsum_nonneg (fun p => le_of_lt (primeAmp_pos σ p))
  have hepsnonneg : 0 ≤ eps := tsum_nonneg (fun k => primeWeight_nonneg σ _)
  have hpoint : ∀ t : ℝ,
      |‖primeZetaLine σ t‖ ^ 2 - ‖primeZetaLinePartial σ N t‖ ^ 2| ≤ 2 * M * eps := by
    intro t
    set a := ‖primeZetaLine σ t‖
    set b := ‖primeZetaLinePartial σ N t‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hsub : |a - b| ≤ eps := by
      calc |a - b| = |‖primeZetaLine σ t‖ - ‖primeZetaLinePartial σ N t‖| := rfl
        _ ≤ ‖primeZetaLine σ t - primeZetaLinePartial σ N t‖ := abs_norm_sub_norm_le _ _
        _ ≤ eps := norm_sub_partial_le_tailWeight σ hσ N t
    have haM : a ≤ M := norm_primeZetaLine_le σ hσ t
    have hbM : b ≤ M := norm_primeZetaLinePartial_le σ hσ N t
    have hsum : a + b ≤ 2 * M := by linarith
    calc |a ^ 2 - b ^ 2| = |(a + b) * (a - b)| := by rw [sq_sub_sq]
      _ = |a + b| * |a - b| := abs_mul _ _
      _ = (a + b) * |a - b| := by rw [abs_of_nonneg (by linarith)]
      _ ≤ (2 * M) * eps :=
          mul_le_mul hsum hsub (abs_nonneg _) (by linarith)
  have hcontA : Continuous (fun t : ℝ => ‖primeZetaLine σ t‖ ^ 2) :=
    (continuous_primeZetaLine σ hσ).norm.pow 2
  have hcontB : Continuous (fun t : ℝ => ‖primeZetaLinePartial σ N t‖ ^ 2) :=
    (isTrigPoly_primeZetaLinePartial σ N).continuous.norm.pow 2
  have hInt : (∫ t in (0 : ℝ)..T, (‖primeZetaLine σ t‖ ^ 2 - ‖primeZetaLinePartial σ N t‖ ^ 2))
      = (∫ t in (0 : ℝ)..T, ‖primeZetaLine σ t‖ ^ 2)
        - ∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2 :=
    intervalIntegral.integral_sub
      (hcontA.intervalIntegrable (μ := volume) 0 T)
      (hcontB.intervalIntegrable (μ := volume) 0 T)
  have hbound_int : ∀ t ∈ Set.uIoc (0 : ℝ) T,
      ‖(‖primeZetaLine σ t‖ ^ 2 - ‖primeZetaLinePartial σ N t‖ ^ 2)‖ ≤ 2 * M * eps := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact hpoint t
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_int
  have hlen : |T - (0 : ℝ)| = T := by rw [sub_zero, abs_of_pos hT]
  rw [hlen] at hint_le
  have hint_abs : |∫ t in (0 : ℝ)..T,
      (‖primeZetaLine σ t‖ ^ 2 - ‖primeZetaLinePartial σ N t‖ ^ 2)| ≤ 2 * M * eps * T := by
    simpa [Real.norm_eq_abs] using hint_le
  have hdiff : (1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLine σ t‖ ^ 2)
      - (1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2)
      = (1 / T) * (∫ t in (0 : ℝ)..T,
          (‖primeZetaLine σ t‖ ^ 2 - ‖primeZetaLinePartial σ N t‖ ^ 2)) := by
    calc (1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLine σ t‖ ^ 2)
          - (1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2)
        = (1 / T) * ((∫ t in (0 : ℝ)..T, ‖primeZetaLine σ t‖ ^ 2)
            - (∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2)) := by rw [mul_sub]
      _ = (1 / T) * (∫ t in (0 : ℝ)..T,
          (‖primeZetaLine σ t‖ ^ 2 - ‖primeZetaLinePartial σ N t‖ ^ 2)) := by rw [← hInt]
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / T)]
  calc (1 / T) * |∫ t in (0 : ℝ)..T,
        (‖primeZetaLine σ t‖ ^ 2 - ‖primeZetaLinePartial σ N t‖ ^ 2)|
      ≤ (1 / T) * (2 * M * eps * T) :=
        mul_le_mul_of_nonneg_left hint_abs (by positivity)
    _ = 2 * M * eps := by
        have hTne : T ≠ 0 := hT.ne'
        calc (1 / T) * (2 * M * eps * T) = (T⁻¹ * T) * (2 * M * eps) := by ring
          _ = 2 * M * eps := by rw [inv_mul_cancel₀ hTne, one_mul]


/-- The mean-square limit `lim_{T→∞} (1/T) ∫_0^T ‖P(σ + i t)‖^2 dt = P(2σ)`. -/
theorem tendsto_meanSquare_primeZetaLine (σ : ℝ) (hσ : 1 < σ) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ‖primeZetaLine σ t‖ ^ 2)
      atTop (𝓝 (∑' p : Nat.Primes, primeAmp (2 * σ) p)) := by
  set M := ∑' p : Nat.Primes, primeAmp σ p with hM
  have hMnonneg : 0 ≤ M := tsum_nonneg (fun p => le_of_lt (primeAmp_pos σ p))
  have hsumsq : Summable (fun n : ℕ => (primeWeight σ n) ^ 2) := by
    have h0 : Summable (fun n : ℕ => if n.Prime then (n : ℝ) ^ (-(2 * σ)) else 0) :=
      summable_primeWeight (2 * σ) (by linarith)
    refine h0.congr (fun n => ?_)
    rw [primeWeight_sq]
    rfl
  have hD : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (primeWeight σ n) ^ 2)
      atTop (𝓝 (∑' p : Nat.Primes, primeAmp (2 * σ) p)) := by
    have hbase := hsumsq.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have htsum : (∑' n : ℕ, (primeWeight σ n) ^ 2)
        = ∑' p : Nat.Primes, primeAmp (2 * σ) p := by
      rw [tsum_congr (fun n => primeWeight_sq σ n), tsum_primeWeight_eq_primeZetaReal (2 * σ)]
    rwa [htsum] at hbase
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ := η / (6 * (M + 1))
  have hden : 0 < 6 * (M + 1) := by nlinarith [hMnonneg]
  have hδpos : 0 < δ := by
    simp only [δ]
    exact div_pos hη hden
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (tendsto_tailWeight_zero σ)) δ hδpos
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hD) (η / 3) (by positivity)
  let N := max N₁ N₂
  have htailN : ∑' k : ℕ, primeWeight σ (k + (N + 1)) < δ := by
    have h := hN₁ N (le_max_left _ _)
    have hnn : 0 ≤ ∑' k : ℕ, primeWeight σ (k + (N + 1)) :=
      tsum_nonneg (fun k => primeWeight_nonneg σ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  have hDN : dist (∑ n ∈ Finset.range (N + 1), (primeWeight σ n) ^ 2)
      (∑' p : Nat.Primes, primeAmp (2 * σ) p) < η / 3 := hN₂ N (le_max_right _ _)
  have hbound_tail : 2 * M * (∑' k : ℕ, primeWeight σ (k + (N + 1))) < η / 3 := by
    have hnn : 0 ≤ ∑' k : ℕ, primeWeight σ (k + (N + 1)) :=
      tsum_nonneg (fun k => primeWeight_nonneg σ _)
    have h1 : 2 * M * (∑' k : ℕ, primeWeight σ (k + (N + 1)))
        ≤ 2 * (M + 1) * (∑' k : ℕ, primeWeight σ (k + (N + 1))) := by
      exact mul_le_mul_of_nonneg_right (by linarith) hnn
    have h2 : 2 * (M + 1) * (∑' k : ℕ, primeWeight σ (k + (N + 1)))
        < 2 * (M + 1) * δ := by
      exact mul_lt_mul_of_pos_left htailN (by linarith)
    have h3 : 2 * (M + 1) * δ = η / 3 := by
      simp only [δ]
      rw [mul_comm (2 * (M + 1)), div_mul_eq_mul_div]
      rw [div_eq_div_iff (by nlinarith [hMnonneg]) (by norm_num)]
      ring
    linarith
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp
    (tendsto_finite_meanSquare (σ := σ) N)) (η / 3) (by positivity)
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hT0 : T₀ ≤ T := le_of_max_le_left hT
  have hT1 : (1 : ℝ) ≤ T := le_of_max_le_right hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hB : dist ((1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2))
      (∑ n ∈ Finset.range (N + 1), (primeWeight σ n) ^ 2) < η / 3 := hT₀ T hT0
  have hAB : |(1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLine σ t‖ ^ 2)
      - (1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2)| < η / 3 :=
    lt_of_le_of_lt (abs_mean_sub_partial_le σ hσ N T hTpos) hbound_tail
  have hABdist : dist ((1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLine σ t‖ ^ 2))
      ((1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2)) < η / 3 := by
    simpa [Real.dist_eq] using hAB
  have htri1 := dist_triangle
    ((1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLine σ t‖ ^ 2))
    ((1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2))
    (∑' p : Nat.Primes, primeAmp (2 * σ) p)
  have htri2 := dist_triangle
    ((1 / T) * (∫ t in (0 : ℝ)..T, ‖primeZetaLinePartial σ N t‖ ^ 2))
    (∑ n ∈ Finset.range (N + 1), (primeWeight σ n) ^ 2)
    (∑' p : Nat.Primes, primeAmp (2 * σ) p)
  linarith


/-- The real sum `∑_p p^{-σ}` is the real part of the complex prime zeta `P(σ)`. -/
lemma primeAmp_tsum_eq_re_primeZeta (σ : ℝ) (hσ : 1 < σ) :
    (∑' p : Nat.Primes, primeAmp σ p) = (primeZeta (σ : ℂ)).re := by
  have hsum : Summable (primeZetaTerm (σ : ℂ)) := summable_primeZetaTerm hσ
  unfold primeZeta
  rw [Complex.re_tsum hsum]
  refine tsum_congr (fun p => ?_)
  unfold primeZetaTerm primeAmp
  rw [Complex.exp_re]
  have hnegim : (-(σ : ℂ)).im = 0 := by simp
  have hnegre : (-(σ : ℂ)).re = -σ := by simp
  have hlogin : ((Real.log (p : ℝ) : ℂ)).im = 0 := Complex.ofReal_im _
  have hlogre : ((Real.log (p : ℝ) : ℂ)).re = Real.log (p : ℝ) := Complex.ofReal_re _
  have him : (-(σ : ℂ) * (Real.log (p : ℝ) : ℂ)).im = 0 := by
    rw [Complex.mul_im, hnegim, hnegre, hlogin, hlogre, zero_mul, mul_zero, add_zero]
  have hre : (-(σ : ℂ) * (Real.log (p : ℝ) : ℂ)).re = -σ * Real.log (p : ℝ) := by
    rw [Complex.mul_re, hnegim, hnegre, hlogin, hlogre, mul_zero, sub_zero]
  rw [him, Real.cos_zero, mul_one, hre, Real.rpow_def_of_pos (by exact_mod_cast p.2.pos)]
  congr 1
  ring

end KKPrimeZeta





