/-
  ============================================================================
  Prime zeta function: definition, autocorrelation / spectral measure,
  and the prime-restricted KK tower identities (§2.4, §3 of the deep-dive).

  Swarm smxvnxt55, member m5, direction d4.

  Main results (REPORT.md compares them line by line with the paper/note):

  * `primeZeta` : P(s) = ∑_p p^{-s}, defined by the absolutely convergent
    series for Re s > 1 (and the junk value 0 elsewhere via `tsum`).
  * `primeZeta_autocorrelation` (Theorem R9 / final paragraph of §3):
      lim_{T→∞} (1/(2T)) ∫_{-T}^{T} P(σ+i(t+τ)) conj(P(σ+it)) dt = P(2σ+iτ)
    for σ > 1.
  * `spectralMeasure` : μ_σ = ∑_p p^{-2σ} δ_{log p}, a finite purely atomic
    measure on ℝ of total mass P(2σ) and Fourier transform P(2σ+iτ).
  * `Zp_eq` : Z_p(R,s) = 2 R^{2s} P(2s) (Proposition 2.13), Re s > 1/2.
  * `windingPrimeSum_eq` and `windingPrime_ratio` (Proposition 2.15).
-/
import Mathlib

open Complex MeasureTheory Filter Topology
open scoped ComplexConjugate Topology ENNReal

namespace PrimeZetaSwarm

/-! ## 0. The prime zeta function and its elementary representation -/

/-- The prime zeta function `P(s) = ∑_p p^{-s}` (sum over primes `p`, with the
non-prime terms set to zero).  For `Re s > 1` the series converges absolutely. -/
noncomputable def primeZeta (s : ℂ) : ℂ :=
  ∑' n : ℕ, if n.Prime then (n : ℂ) ^ (-s) else 0

/-- The real prime zeta function `P(σ) = ∑_p p^{-σ}` for real `σ`. -/
noncomputable def primeZetaReal (σ : ℝ) : ℝ :=
  ∑' n : ℕ, if n.Prime then (n : ℝ) ^ (-σ) else 0

/-- The modulus factor `p^{-σ}` of a prime, extended by `0` to non-primes. -/
noncomputable def primeAmp (σ : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then (((n : ℝ) ^ (-σ) : ℝ) : ℂ) else 0

/-- The `cpow` of a positive natural number, written as modulus times phase. -/
lemma cpow_nat_eq_of_re_im (n : ℕ) (hn : 0 < n) (s : ℂ) :
    (n : ℂ) ^ (-s) =
      (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) *
        Complex.exp (((-(s.im * Real.log (n : ℝ))) : ℝ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC]
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  rw [hlog]
  have hsplit : ((Real.log (n : ℝ) : ℂ) * (-s)) =
      (((-s.re) * Real.log (n : ℝ) : ℝ) : ℂ) +
        (((-s.im) * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]
      ring_nf
    · simp [Complex.mul_re, Complex.mul_im]
      ring_nf
  rw [hsplit, Complex.exp_add]
  congr 1
  · rw [← Complex.ofReal_exp]
    congr 1
    rw [Real.rpow_def_of_pos (by exact_mod_cast hn)]
    congr 1
    ring_nf
  · congr 1
    ring_nf

/-- `p^{-(σ+it)} = p^{-σ} e^{-it log p}`. -/
lemma cpow_nat_eq_of_re_im' (n : ℕ) (hn : 0 < n) (σ t : ℝ) :
    (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (t : ℂ))) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        Complex.exp (((-(t * Real.log (n : ℝ))) : ℝ) * Complex.I) := by
  have h := cpow_nat_eq_of_re_im n hn ((σ : ℂ) + Complex.I * (t : ℂ))
  simpa using h

/-- The prime zeta function on a vertical line as an exponential series. -/
lemma primeZeta_eq_tsum_exp (σ t : ℝ) :
    primeZeta ((σ : ℂ) + Complex.I * (t : ℂ)) =
      ∑' n : ℕ, primeAmp σ n *
        Complex.exp (((-(t * Real.log (n : ℝ))) : ℝ) * Complex.I) := by
  rw [primeZeta]
  congr 1 with n
  by_cases hn : n.Prime
  · rw [if_pos hn, primeAmp, if_pos hn]
    exact cpow_nat_eq_of_re_im' n hn.pos σ t
  · simp [hn, primeAmp]

/-- Summability of `p^{-s}` over the primes for `Re s > 1`. -/
lemma summable_norm_cpow_prime (s : ℂ) (hs : 1 < s.re) :
    Summable fun n : ℕ => ‖if n.Prime then (n : ℂ) ^ (-s) else 0‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1))
  by_cases hn : n.Prime
  · rw [if_pos hn]
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn.pos
    rw [← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  · simp [hn, Real.rpow_nonneg (Nat.cast_nonneg n) _]

lemma summable_primeZeta (s : ℂ) (hs : 1 < s.re) :
    Summable fun n : ℕ => if n.Prime then (n : ℂ) ^ (-s) else 0 := by
  exact summable_norm_iff.mp (summable_norm_cpow_prime s hs)

/-- Summability of the real series `∑_p p^{-σ}` for `σ > 1`. -/
lemma summable_primeZetaReal (σ : ℝ) (hσ : 1 < σ) :
    Summable fun n : ℕ => if n.Prime then (n : ℝ) ^ (-σ) else 0 := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (Real.summable_nat_rpow.mpr (by linarith : -σ < -1))
  · by_cases hn : n.Prime <;> simp [hn, Real.rpow_nonneg (Nat.cast_nonneg n) _]
  · by_cases hn : n.Prime
    · rw [if_pos hn]
    · simp [hn, Real.rpow_nonneg (Nat.cast_nonneg n) _]

/-- Summability of the modulus factor `primeAmp σ` for `σ > 1`. -/
lemma summable_primeAmp (σ : ℝ) (hσ : 1 < σ) : Summable (primeAmp σ) := by
  apply summable_norm_iff.mp
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (Real.summable_nat_rpow.mpr (by linarith : -σ < -1))
  by_cases hn : n.Prime
  · rw [primeAmp, if_pos hn, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  · simp [primeAmp, hn, Real.rpow_nonneg (Nat.cast_nonneg n) _]

/-- The finite partial sums of the prime zeta series. -/
noncomputable def truncP (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, if n.Prime then (n : ℂ) ^ (-s) else 0

/-- Partial sums converge to `P(s)` when `Re s > 1`. -/
lemma tendsto_truncP (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => truncP N s) atTop (𝓝 (primeZeta s)) := by
  exact (summable_primeZeta s hs).hasSum.tendsto_sum_nat

/-- The real partial sums of `∑_p p^{-σ}`. -/
noncomputable def truncPReal (N : ℕ) (σ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, if n.Prime then (n : ℝ) ^ (-σ) else 0

lemma tendsto_truncPReal (σ : ℝ) (hσ : 1 < σ) :
    Tendsto (fun N : ℕ => truncPReal N σ) atTop (𝓝 (primeZetaReal σ)) := by
  exact (summable_primeZetaReal σ hσ).hasSum.tendsto_sum_nat

/-- Tail norm bound for the prime zeta series. -/
lemma norm_primeZeta_sub_truncP_le (s : ℂ) (hs : 1 < s.re) (N : ℕ) :
    ‖primeZeta s - truncP N s‖ ≤ primeZetaReal s.re - truncPReal N s.re := by
  set f : ℕ → ℂ := fun n => if n.Prime then (n : ℂ) ^ (-s) else 0 with hf
  set g : ℕ → ℝ := fun n => if n.Prime then (n : ℝ) ^ (-s.re) else 0 with hg
  have hfS : Summable f := summable_primeZeta s hs
  have hgS : Summable g := summable_primeZetaReal s.re hs
  have hfg : ∀ n, ‖f n‖ ≤ g n := by
    intro n
    dsimp only [f, g]
    by_cases hn : n.Prime
    · rw [if_pos hn, if_pos hn]
      have hpos : (0 : ℝ) < n := by exact_mod_cast hn.pos
      rw [← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    · simp [hn]
  set sN : Finset ℕ := Finset.range N with hsN
  have hcompl := hfS.sum_add_tsum_compl (s := sN)
  have hcomplg := hgS.sum_add_tsum_compl (s := sN)
  have hdiff : primeZeta s - truncP N s = ∑' n : ↑((sN : Set ℕ)ᶜ), f ↑n := by
    rw [primeZeta, ← hf, ← hcompl]
    simp [truncP, hf, hsN]
  rw [hdiff]
  have h1 : ‖∑' n : ↑((sN : Set ℕ)ᶜ), f ↑n‖ ≤ ∑' n : ↑((sN : Set ℕ)ᶜ), ‖f ↑n‖ :=
    norm_tsum_le_tsum_norm (hfS.comp_injective Subtype.val_injective).norm
  have h2 : ∑' n : ↑((sN : Set ℕ)ᶜ), ‖f ↑n‖ ≤ ∑' n : ↑((sN : Set ℕ)ᶜ), g ↑n := by
    refine Summable.tsum_le_tsum (fun n => hfg n)
      (hfS.comp_injective Subtype.val_injective).norm (hgS.comp_injective Subtype.val_injective)
  have h3 : ∑' n : ↑((sN : Set ℕ)ᶜ), g ↑n = primeZetaReal s.re - truncPReal N s.re := by
    have hP : primeZetaReal s.re = ∑' x : ℕ, g x := by rw [primeZetaReal, ← hg]
    have htr : truncPReal N s.re = ∑ x ∈ sN, g x := by simp [truncPReal, hg, hsN]
    rw [hP, htr, ← hcomplg]
    simp
  exact le_trans h1 (le_trans h2 h3.le)

/-- The tails of the real prime zeta series tend to zero. -/
lemma tendsto_tailPrimeZetaReal (σ : ℝ) (hσ : 1 < σ) :
    Tendsto (fun N : ℕ => primeZetaReal σ - truncPReal N σ) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := primeZetaReal σ)).sub (tendsto_truncPReal σ hσ)
  simpa using h

/-- `P(σ)` is nonnegative. -/
lemma primeZetaReal_nonneg (σ : ℝ) : 0 ≤ primeZetaReal σ := by
  unfold primeZetaReal
  refine tsum_nonneg (fun n => ?_)
  by_cases hn : n.Prime
  · simp [hn, Real.rpow_nonneg (Nat.cast_nonneg n) _]
  · simp [hn]


/-! ## 1. Elementary integral of `e^{i λ t}` over `[-T, T]` -/

/-- Derivative of `t ↦ exp(i λ t)`. -/
lemma hasDerivAt_exp_I_linear (lam t : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (((lam * x : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((lam * t : ℝ) : ℂ) * Complex.I) * ((lam : ℂ) * Complex.I)) t := by
  have hlin : HasDerivAt (fun x : ℝ => ((lam * x : ℝ) : ℂ)) (lam : ℂ) t := by
    simpa using ((hasDerivAt_id t).const_mul lam).ofReal_comp
  have hmul : HasDerivAt (fun x : ℝ => ((lam * x : ℝ) : ℂ) * Complex.I)
      ((lam : ℂ) * Complex.I) t :=
    hlin.mul_const Complex.I
  exact hmul.cexp

/-- Exact integral of `e^{i λ t}` over `[-T, T]`. -/
lemma integral_exp_I_linear (lam T : ℝ) :
    ∫ t in (-T)..T, Complex.exp (((lam * t : ℝ) : ℂ) * Complex.I) =
      if lam = 0 then (2 * T : ℂ) else
        (Complex.exp (((lam * T : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((lam * (-T) : ℝ) : ℂ) * Complex.I)) / ((lam : ℂ) * Complex.I) := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [if_pos rfl]
    simp
    ring
  · rw [if_neg hlam]
    have hderiv : ∀ x ∈ Set.uIcc (-T) T,
        HasDerivAt
          (fun x : ℝ => Complex.exp (((lam * x : ℝ) : ℂ) * Complex.I) / ((lam : ℂ) * Complex.I))
          (Complex.exp (((lam * x : ℝ) : ℂ) * Complex.I)) x := by
      intro x hx
      have h := (hasDerivAt_exp_I_linear lam x).div_const (((lam : ℂ) * Complex.I))
      have hne : ((lam : ℂ) * Complex.I) ≠ 0 := by
        simp [Complex.ofReal_ne_zero.mpr hlam]
      have h' : Complex.exp (((lam : ℂ) * (x : ℂ)) * Complex.I) * ((lam : ℂ) * Complex.I) /
          ((lam : ℂ) * Complex.I) = Complex.exp (((lam : ℂ) * (x : ℂ)) * Complex.I) :=
        mul_div_cancel_right₀ _ hne
      simpa [Complex.ofReal_mul, h'] using h
    have hint : IntervalIntegrable
        (fun x : ℝ => Complex.exp (((lam * x : ℝ) : ℂ) * Complex.I)) volume (-T) T :=
      (by fun_prop : Continuous
        (fun x : ℝ => Complex.exp (((lam * x : ℝ) : ℂ) * Complex.I))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [sub_div]

/-- `(1/(2T)) ∫_{-T}^T 1 dt → 1`. -/
lemma tendsto_scaled_integral_exp_zero :
    Tendsto (fun T : ℝ => (1 / (2 * T)) • ∫ _t in (-T)..T, (1 : ℂ)) atTop (𝓝 1) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_const]
  simp only [Complex.real_smul]
  norm_cast
  field_simp [hT]
  norm_num

/-- `(1/(2T)) ∫_{-T}^T e^{i λ t} dt → 0` for `λ ≠ 0`. -/
lemma tendsto_scaled_integral_exp_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto (fun T : ℝ => (1 / (2 * T)) • ∫ t in (-T)..T,
      Complex.exp (((lam * t : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpos : 0 < |lam| := abs_pos.mpr hlam
  have hbound : ∀ᶠ T : ℝ in atTop,
      ‖(1 / (2 * T)) • ∫ t in (-T)..T, Complex.exp (((lam * t : ℝ) : ℂ) * Complex.I)‖ ≤
        (1 / |lam|) * (1 / T) := by
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    rw [integral_exp_I_linear, if_neg hlam, Complex.real_smul, norm_mul, norm_div]
    have hnum : ‖Complex.exp (((lam * T : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((lam * (-T) : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (((lam * T : ℝ) : ℂ) * Complex.I)‖ +
              ‖Complex.exp (((lam * (-T) : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ = 2 := by
            rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
            norm_num
    have hden : ‖(lam : ℂ) * Complex.I‖ = |lam| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have h1 : ‖((1 / (2 * T) : ℝ) : ℂ)‖ = 1 / (2 * T) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h1, hden]
    have h2 : ‖Complex.exp (((lam * T : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((lam * (-T) : ℝ) : ℂ) * Complex.I)‖ / |lam| ≤ 2 / |lam| :=
      div_le_div_of_nonneg_right hnum hpos.le
    calc (1 / (2 * T)) * (‖Complex.exp (((lam * T : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((lam * (-T) : ℝ) : ℂ) * Complex.I)‖ / |lam|)
        ≤ (1 / (2 * T)) * (2 / |lam|) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / |lam|) * (1 / T) := by
          field_simp [hpos.ne', hTpos.ne']
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) hbound ?_
  have hinv : Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0))
  have hlim := (tendsto_const_nhds (x := (1 / |lam|))).mul hinv
  simpa using hlim

/-! ## 2. Finite prime truncations and their autocorrelation -/

/-- `primeAmp` written as `p^{-(σ+it)} = p^{-σ} e^{-it log p}`. -/
lemma truncP_eq_sum_exp (N : ℕ) (σ T : ℝ) :
    truncP N ((σ : ℂ) + Complex.I * (T : ℂ)) =
      ∑ n ∈ Finset.range N, primeAmp σ n *
        Complex.exp (((-(T * Real.log (n : ℝ))) : ℝ) * Complex.I) := by
  unfold truncP
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hpn : n.Prime
  · rw [if_pos hpn, primeAmp, if_pos hpn]
    exact cpow_nat_eq_of_re_im' n hpn.pos σ T
  · simp [hpn, primeAmp]

lemma conj_primeAmp (σ : ℝ) (n : ℕ) : (starRingEnd ℂ) (primeAmp σ n) = primeAmp σ n := by
  unfold primeAmp
  by_cases hn : n.Prime <;> simp [hn]

/-- Conjugate of the truncated exponential series. -/
lemma conj_truncP_eq_sum_exp (N : ℕ) (σ t : ℝ) :
    (starRingEnd ℂ) (truncP N ((σ : ℂ) + Complex.I * (t : ℂ))) =
      ∑ n ∈ Finset.range N, primeAmp σ n *
        Complex.exp (((t * Real.log (n : ℝ)) : ℝ) * Complex.I) := by
  rw [truncP_eq_sum_exp N σ t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_mul, conj_primeAmp]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- Product of the truncations, expanded as a finite double sum. -/
lemma truncP_mul_conj_eq (N : ℕ) (σ τ t : ℝ) :
    truncP N ((σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) *
      (starRingEnd ℂ) (truncP N ((σ : ℂ) + Complex.I * (t : ℂ))) =
    ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
      (primeAmp σ p * primeAmp σ q) *
        (Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I) *
          Complex.exp (((t * (Real.log (q : ℝ) - Real.log (p : ℝ))) : ℝ) * Complex.I)) := by
  rw [truncP_eq_sum_exp N σ (t + τ), conj_truncP_eq_sum_exp N σ t, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
  have hexp : Complex.exp (((-((t + τ) * Real.log (p : ℝ))) : ℝ) * Complex.I) *
      Complex.exp (((t * Real.log (q : ℝ)) : ℝ) * Complex.I) =
      Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I) *
        Complex.exp (((t * (Real.log (q : ℝ) - Real.log (p : ℝ))) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp <;> ring
  calc (primeAmp σ p * Complex.exp (((-((t + τ) * Real.log (p : ℝ))) : ℝ) * Complex.I)) *
        (primeAmp σ q * Complex.exp (((t * Real.log (q : ℝ)) : ℝ) * Complex.I))
      = primeAmp σ p * primeAmp σ q *
          (Complex.exp (((-((t + τ) * Real.log (p : ℝ))) : ℝ) * Complex.I) *
            Complex.exp (((t * Real.log (q : ℝ)) : ℝ) * Complex.I)) := by ring
    _ = primeAmp σ p * primeAmp σ q *
          (Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I) *
            Complex.exp (((t * (Real.log (q : ℝ) - Real.log (p : ℝ))) : ℝ) * Complex.I)) := by
        rw [hexp]

/-- Integral of the product of truncations, term by term. -/
lemma integral_truncP_mul_conj (N : ℕ) (σ τ T : ℝ) :
    ∫ t in (-T)..T, truncP N ((σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) *
      (starRingEnd ℂ) (truncP N ((σ : ℂ) + Complex.I * (t : ℂ))) =
    ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
      (primeAmp σ p * primeAmp σ q *
        Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I)) *
        ∫ t in (-T)..T,
          Complex.exp ((((Real.log (q : ℝ) - Real.log (p : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
  simp_rw [truncP_mul_conj_eq]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hfun : (fun t : ℝ => (primeAmp σ p * primeAmp σ q) *
          (Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I) *
            Complex.exp (((t * (Real.log (q : ℝ) - Real.log (p : ℝ))) : ℝ) * Complex.I))) =
          fun t : ℝ => (primeAmp σ p * primeAmp σ q *
            Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I)) *
            Complex.exp ((((Real.log (q : ℝ) - Real.log (p : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
        funext t
        rw [mul_comm (Real.log (q : ℝ) - Real.log (p : ℝ)) t]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
    · intro q hq
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro p hp
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- `p^{-2σ} = p^{-σ} p^{-σ}` on primes. -/
lemma primeAmp_two_mul (σ : ℝ) (n : ℕ) :
    primeAmp (2 * σ) n = primeAmp σ n * primeAmp σ n := by
  by_cases hn : n.Prime
  · simp only [primeAmp, if_pos hn]
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn.pos
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  · simp [primeAmp, hn]

/-- Diagonal part of the double sum. -/
noncomputable def diagSum (N : ℕ) (σ τ : ℝ) : ℂ :=
  ∑ p ∈ Finset.range N, primeAmp σ p * primeAmp σ p *
    Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I)

lemma diagSum_eq_truncP (N : ℕ) (σ τ : ℝ) :
    diagSum N σ τ = truncP N ((2 * σ : ℝ) + Complex.I * (τ : ℂ)) := by
  rw [truncP_eq_sum_exp N (2 * σ) τ]
  unfold diagSum
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [primeAmp_two_mul σ p]

/-- Each term of the finite double sum converges as `T → ∞`. -/
lemma tendsto_scaled_integral_truncP_term (p q : ℕ) (σ τ : ℝ) :
    Tendsto (fun T : ℝ =>
      (primeAmp σ p * primeAmp σ q *
        Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I)) *
        ((1 / (2 * T)) • ∫ t in (-T)..T,
          Complex.exp ((((Real.log (q : ℝ) - Real.log (p : ℝ)) * t : ℝ) : ℂ) * Complex.I)))
      atTop (𝓝 (if p = q then
        primeAmp σ p * primeAmp σ p *
          Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I) else 0)) := by
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    have hzero : ∀ T : ℝ, (1 / (2 * T)) • ∫ t in (-T)..T,
          Complex.exp ((((Real.log (p : ℝ) - Real.log (p : ℝ)) * t : ℝ) : ℂ) * Complex.I) =
        (1 / (2 * T)) • ∫ _t in (-T)..T, (1 : ℂ) := by
      intro T
      congr 1
      congr 1 with t
      simp
    simp_rw [hzero]
    have hlim := (tendsto_scaled_integral_exp_zero).const_mul
      (primeAmp σ p * primeAmp σ p *
        Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I))
    simpa using hlim
  · rw [if_neg hpq]
    by_cases hp : p.Prime
    · by_cases hq : q.Prime
      · have hlam : Real.log (q : ℝ) - Real.log (p : ℝ) ≠ 0 := by
          intro h
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
          have hlog : Real.log (q : ℝ) = Real.log (p : ℝ) := sub_eq_zero.mp h
          have := Real.log_injOn_pos (Set.mem_Ioi.mpr hq0) (Set.mem_Ioi.mpr hp0) hlog
          exact hpq (by exact_mod_cast this.symm)
        have hlim := (tendsto_scaled_integral_exp_ne_zero hlam).const_mul
          (primeAmp σ p * primeAmp σ q *
            Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I))
        simpa using hlim
      · have hzero : (fun T : ℝ =>
            (primeAmp σ p * primeAmp σ q *
              Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I)) *
              ((1 / (2 * T)) • ∫ t in (-T)..T,
                Complex.exp ((((Real.log (q : ℝ) - Real.log (p : ℝ)) * t : ℝ) : ℂ) *
                  Complex.I))) = fun _T : ℝ => 0 := by
          funext T
          simp [primeAmp, hq]
        rw [hzero]
        exact tendsto_const_nhds
    · have hzero : (fun T : ℝ =>
          (primeAmp σ p * primeAmp σ q *
            Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I)) *
            ((1 / (2 * T)) • ∫ t in (-T)..T,
              Complex.exp ((((Real.log (q : ℝ) - Real.log (p : ℝ)) * t : ℝ) : ℂ) *
                Complex.I))) = fun _T : ℝ => 0 := by
        funext T
        simp [primeAmp, hp]
      rw [hzero]
      exact tendsto_const_nhds

/-- The scaled integral of the truncated product tends to the diagonal sum. -/
lemma tendsto_scaled_integral_truncP (N : ℕ) (σ τ : ℝ) :
    Tendsto (fun T : ℝ => (1 / (2 * T)) • ∫ t in (-T)..T,
      truncP N ((σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) *
        (starRingEnd ℂ) (truncP N ((σ : ℂ) + Complex.I * (t : ℂ))))
      atTop (𝓝 (diagSum N σ τ)) := by
  have hEq : (fun T : ℝ => (1 / (2 * T)) • ∫ t in (-T)..T,
      truncP N ((σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) *
        (starRingEnd ℂ) (truncP N ((σ : ℂ) + Complex.I * (t : ℂ)))) =
      fun T : ℝ => ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
        (primeAmp σ p * primeAmp σ q *
          Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I)) *
          ((1 / (2 * T)) • ∫ t in (-T)..T,
            Complex.exp ((((Real.log (q : ℝ) - Real.log (p : ℝ)) * t : ℝ) : ℂ) *
              Complex.I)) := by
    funext T
    rw [integral_truncP_mul_conj]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Complex.real_smul, Complex.real_smul]
    ring
  rw [hEq]
  have hlim := tendsto_finsetSum (Finset.range N) (fun p hp =>
    tendsto_finsetSum (Finset.range N) (fun q hq =>
      tendsto_scaled_integral_truncP_term p q σ τ))
  have hsum : (∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
      (if p = q then
        primeAmp σ p * primeAmp σ p *
          Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I) else 0)) =
      diagSum N σ τ := by
    unfold diagSum
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 : (∑ q ∈ Finset.range N,
        (if p = q then
          primeAmp σ p * primeAmp σ p *
            Complex.exp (((-(τ * Real.log (p : ℝ))) : ℝ) * Complex.I) else 0)) =
        ∑ q ∈ Finset.range N,
          (if p = q then
            primeAmp σ q * primeAmp σ q *
              Complex.exp (((-(τ * Real.log (q : ℝ))) : ℝ) * Complex.I) else 0) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases hpq : p = q
      · subst hpq; rfl
      · simp [hpq]
    rw [h1, Finset.sum_ite_eq]
    simp [hp]
  rw [← hsum]
  exact hlim

/-! TestA.lean -/
lemma norm_primeZeta_le (s : ℂ) (hs : 1 < s.re) :
    ‖primeZeta s‖ ≤ primeZetaReal s.re := by
  rw [primeZeta, primeZetaReal]
  calc ‖∑' n : ℕ, (if n.Prime then (n : ℂ) ^ (-s) else 0)‖
      ≤ ∑' n : ℕ, ‖if n.Prime then (n : ℂ) ^ (-s) else 0‖ :=
        norm_tsum_le_tsum_norm (summable_norm_cpow_prime s hs)
    _ = ∑' n : ℕ, (if n.Prime then (n : ℝ) ^ (-s.re) else 0) := by
        congr 1 with n
        by_cases hn : n.Prime
        · rw [if_pos hn, if_pos hn]
          have hpos : (0 : ℝ) < n := by exact_mod_cast hn.pos
          rw [← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
          simp
        · simp [hn]

lemma continuous_truncP_vertical (σ c : ℝ) (N : ℕ) :
    Continuous fun t : ℝ => truncP N ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)) := by
  unfold truncP
  refine continuous_finsetSum _ fun n hn => ?_
  by_cases hpn : n.Prime
  · simp only [if_pos hpn]
    have hfun : (fun t : ℝ => (n : ℂ) ^ (-((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ))))
        = fun t : ℝ => (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
            Complex.exp (((-((t + c) * Real.log (n : ℝ))) : ℝ) * Complex.I) := by
      funext t
      exact cpow_nat_eq_of_re_im' n hpn.pos σ (t + c)
    rw [hfun]
    fun_prop
  · simp only [if_neg hpn]
    exact continuous_const

lemma continuous_primeZeta_vertical (σ c : ℝ) (hσ : 1 < σ) :
    Continuous fun t : ℝ => primeZeta ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)) := by
  rw [Metric.continuous_iff]
  intro t0 ε hε
  have htail := tendsto_tailPrimeZetaReal σ hσ
  rw [Metric.tendsto_atTop] at htail
  rcases htail (ε / 4) (by positivity) with ⟨N, hN⟩
  have hcont : Continuous fun t : ℝ => truncP N ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)) :=
    continuous_truncP_vertical σ c N
  rw [Metric.continuous_iff] at hcont
  rcases hcont t0 (ε / 2) (by positivity) with ⟨δ, hδpos, hδ⟩
  refine ⟨δ, hδpos, fun t ht => ?_⟩
  have hspec : ∀ t : ℝ, ‖primeZeta ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)) -
      truncP N ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ))‖ ≤
      primeZetaReal σ - truncPReal N σ := by
    intro t
    have h := norm_primeZeta_sub_truncP_le ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)) ?_ N
    · have hre : (((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ))).re = σ := by simp
      simpa [hre] using h
    · simp [hσ]
  have htailN : primeZetaReal σ - truncPReal N σ < ε / 4 := by
    have hspec0 := hspec 0
    have hnonneg : 0 ≤ primeZetaReal σ - truncPReal N σ := le_trans (norm_nonneg _) hspec0
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at this
    exact this
  have h1 : dist (primeZeta ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)))
      (truncP N ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ))) < ε / 4 := by
    rw [dist_eq_norm]; exact lt_of_le_of_lt (hspec t) htailN
  have h3 : dist (truncP N ((σ : ℂ) + Complex.I * ((t0 + c : ℝ) : ℂ)))
      (primeZeta ((σ : ℂ) + Complex.I * ((t0 + c : ℝ) : ℂ))) < ε / 4 := by
    rw [dist_eq_norm, norm_sub_rev]; exact lt_of_le_of_lt (hspec t0) htailN
  have h2 : dist (truncP N ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)))
      (truncP N ((σ : ℂ) + Complex.I * ((t0 + c : ℝ) : ℂ))) < ε / 2 := hδ t ht
  calc dist (primeZeta ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)))
        (primeZeta ((σ : ℂ) + Complex.I * ((t0 + c : ℝ) : ℂ)))
      ≤ dist (primeZeta ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)))
          (truncP N ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ))) +
        dist (truncP N ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)))
          (primeZeta ((σ : ℂ) + Complex.I * ((t0 + c : ℝ) : ℂ))) := dist_triangle _ _ _
    _ ≤ dist (primeZeta ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)))
          (truncP N ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ))) +
        (dist (truncP N ((σ : ℂ) + Complex.I * ((t + c : ℝ) : ℂ)))
          (truncP N ((σ : ℂ) + Complex.I * ((t0 + c : ℝ) : ℂ))) +
        dist (truncP N ((σ : ℂ) + Complex.I * ((t0 + c : ℝ) : ℂ)))
          (primeZeta ((σ : ℂ) + Complex.I * ((t0 + c : ℝ) : ℂ)))) := by
        gcongr; exact dist_triangle _ _ _
    _ < ε := by linarith

/-- The autocorrelation integrand. -/
noncomputable def corrIntegrand (σ τ : ℝ) (t : ℝ) : ℂ :=
  primeZeta ((σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) *
    (starRingEnd ℂ) (primeZeta ((σ : ℂ) + Complex.I * (t : ℂ)))

/-- The truncated autocorrelation integrand. -/
noncomputable def corrTruncIntegrand (σ τ : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  truncP N ((σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) *
    (starRingEnd ℂ) (truncP N ((σ : ℂ) + Complex.I * (t : ℂ)))

/-- The autocorrelation function. -/
noncomputable def corr (σ τ : ℝ) (T : ℝ) : ℂ :=
  (1 / (2 * T)) • ∫ t in (-T)..T, corrIntegrand σ τ t

/-- The truncated autocorrelation function. -/
noncomputable def corrTrunc (σ τ : ℝ) (N : ℕ) (T : ℝ) : ℂ :=
  (1 / (2 * T)) • ∫ t in (-T)..T, corrTruncIntegrand σ τ N t

lemma continuous_corrIntegrand (σ τ : ℝ) (hσ : 1 < σ) :
    Continuous (corrIntegrand σ τ) := by
  have h1 : Continuous fun t : ℝ => primeZeta ((σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) :=
    continuous_primeZeta_vertical σ τ hσ
  have h2 : Continuous fun t : ℝ => primeZeta ((σ : ℂ) + Complex.I * (t : ℂ)) := by
    have := continuous_primeZeta_vertical σ 0 hσ
    simpa using this
  exact h1.mul (Complex.continuous_conj.comp h2)

lemma continuous_corrTruncIntegrand (σ τ : ℝ) (N : ℕ) :
    Continuous (corrTruncIntegrand σ τ N) := by
  have h1 : Continuous fun t : ℝ => truncP N ((σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) :=
    continuous_truncP_vertical σ τ N
  have h2 : Continuous fun t : ℝ => truncP N ((σ : ℂ) + Complex.I * (t : ℂ)) := by
    have := continuous_truncP_vertical σ 0 N
    simpa using this
  exact h1.mul (Complex.continuous_conj.comp h2)

lemma dist_corr_corrTrunc_le (σ τ : ℝ) (hσ : 1 < σ) (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    dist (corr σ τ T) (corrTrunc σ τ N T) ≤
      2 * primeZetaReal σ * (primeZetaReal σ - truncPReal N σ) +
        (primeZetaReal σ - truncPReal N σ) ^ 2 := by
  set M : ℝ := primeZetaReal σ with hM
  set tail : ℝ := M - truncPReal N σ with htail
  have htail_nonneg : 0 ≤ tail := by
    have h := norm_primeZeta_sub_truncP_le (σ : ℂ) (by simpa using hσ) N
    have hre : (σ : ℂ).re = σ := rfl
    rw [hre] at h
    exact le_trans (norm_nonneg _) h
  have hspec : ∀ t : ℝ, ‖corrIntegrand σ τ t - corrTruncIntegrand σ τ N t‖ ≤
      2 * M * tail + tail ^ 2 := by
    intro t
    set s1 : ℂ := (σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ) with hs1
    set s2 : ℂ := (σ : ℂ) + Complex.I * (t : ℂ) with hs2
    have hs1re : s1.re = σ := by rw [hs1]; simp
    have hs2re : s2.re = σ := by rw [hs2]; simp
    have hf_bound : ‖primeZeta s1 - truncP N s1‖ ≤ tail := by
      have h := norm_primeZeta_sub_truncP_le s1 (by rw [hs1re]; exact hσ) N
      rwa [hs1re] at h
    have hg_bound : ‖(starRingEnd ℂ) (primeZeta s2) - (starRingEnd ℂ) (truncP N s2)‖ ≤ tail := by
      rw [← map_sub, Complex.norm_conj]
      have h := norm_primeZeta_sub_truncP_le s2 (by rw [hs2re]; exact hσ) N
      rwa [hs2re] at h
    have hf_le : ‖primeZeta s1‖ ≤ M := by
      have h := norm_primeZeta_le s1 (by rw [hs1re]; exact hσ)
      rwa [hs1re] at h
    have hg_le : ‖(starRingEnd ℂ) (primeZeta s2)‖ ≤ M := by
      rw [Complex.norm_conj]
      have h := norm_primeZeta_le s2 (by rw [hs2re]; exact hσ)
      rwa [hs2re] at h
    have hfN_le : ‖truncP N s1‖ ≤ M + tail := by
      have h := norm_sub_le (primeZeta s1) (primeZeta s1 - truncP N s1)
      have hrew : primeZeta s1 - (primeZeta s1 - truncP N s1) = truncP N s1 := by ring
      rw [hrew] at h
      linarith
    have hP_le : ‖primeZeta s2‖ ≤ M := by
      have h := norm_primeZeta_le s2 (by rw [hs2re]; exact hσ)
      rwa [hs2re] at h
    have hM_nonneg : 0 ≤ M := by rw [hM]; exact primeZetaReal_nonneg σ
    have hP_bound : ‖primeZeta s2 - truncP N s2‖ ≤ tail := by
      have h := norm_primeZeta_sub_truncP_le s2 (by rw [hs2re]; exact hσ) N
      rwa [hs2re] at h
    have hgN_le : ‖truncP N s2‖ ≤ M + tail := by
      have h := norm_sub_le (primeZeta s2) (primeZeta s2 - truncP N s2)
      have hrew : primeZeta s2 - (primeZeta s2 - truncP N s2) = truncP N s2 := by ring
      rw [hrew] at h
      linarith
    have hdecomp : corrIntegrand σ τ t - corrTruncIntegrand σ τ N t =
        (primeZeta s1 - truncP N s1) * (starRingEnd ℂ) (primeZeta s2) +
          truncP N s1 * ((starRingEnd ℂ) (primeZeta s2) - (starRingEnd ℂ) (truncP N s2)) := by
      unfold corrIntegrand corrTruncIntegrand
      rw [hs1, hs2]
      ring
    rw [hdecomp]
    have hAB : ‖primeZeta s1 - truncP N s1‖ * ‖(starRingEnd ℂ) (primeZeta s2)‖ ≤ tail * M :=
      mul_le_mul hf_bound hg_le (norm_nonneg _) htail_nonneg
    have hCD : ‖truncP N s1‖ *
        ‖(starRingEnd ℂ) (primeZeta s2) - (starRingEnd ℂ) (truncP N s2)‖
        ≤ (M + tail) * tail :=
      mul_le_mul hfN_le hg_bound (norm_nonneg _) (by linarith)
    calc ‖(primeZeta s1 - truncP N s1) * (starRingEnd ℂ) (primeZeta s2) +
          truncP N s1 * ((starRingEnd ℂ) (primeZeta s2) - (starRingEnd ℂ) (truncP N s2))‖
        ≤ ‖(primeZeta s1 - truncP N s1) * (starRingEnd ℂ) (primeZeta s2)‖ +
          ‖truncP N s1 * ((starRingEnd ℂ) (primeZeta s2) - (starRingEnd ℂ) (truncP N s2))‖ :=
          norm_add_le _ _
      _ = ‖primeZeta s1 - truncP N s1‖ * ‖(starRingEnd ℂ) (primeZeta s2)‖ +
          ‖truncP N s1‖ * ‖(starRingEnd ℂ) (primeZeta s2) - (starRingEnd ℂ) (truncP N s2)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ tail * M + (M + tail) * tail := add_le_add hAB hCD
      _ = 2 * M * tail + tail ^ 2 := by ring
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hle : -T ≤ T := by linarith
  have hcont_diff : Continuous fun t : ℝ => corrIntegrand σ τ t - corrTruncIntegrand σ τ N t :=
    (continuous_corrIntegrand σ τ hσ).sub (continuous_corrTruncIntegrand σ τ N)
  have hcont_norm : Continuous fun t : ℝ =>
      ‖corrIntegrand σ τ t - corrTruncIntegrand σ τ N t‖ := hcont_diff.norm
  have hInt_norm : IntervalIntegrable
      (fun t : ℝ => ‖corrIntegrand σ τ t - corrTruncIntegrand σ τ N t‖) volume (-T) T :=
    hcont_norm.intervalIntegrable _ _
  have hConstInt : IntervalIntegrable
      (fun _t : ℝ => 2 * M * tail + tail ^ 2) volume (-T) T := intervalIntegrable_const
  have hmono : ∫ t in (-T)..T, ‖corrIntegrand σ τ t - corrTruncIntegrand σ τ N t‖ ≤
      ∫ _t in (-T)..T, (2 * M * tail + tail ^ 2) :=
    intervalIntegral.integral_mono_on hle hInt_norm hConstInt (fun t _ht => hspec t)
  have hconst : ∫ _t in (-T)..T, (2 * M * tail + tail ^ 2) =
      (2 * T) * (2 * M * tail + tail ^ 2) := by
    rw [intervalIntegral.integral_const]
    have hsub : T - (-T) = 2 * T := by ring
    rw [hsub, smul_eq_mul]
  have hnorm_eq : dist (corr σ τ T) (corrTrunc σ τ N T) =
      ‖(1 / (2 * T)) • ∫ t in (-T)..T,
        (corrIntegrand σ τ t - corrTruncIntegrand σ τ N t)‖ := by
    rw [dist_eq_norm, corr, corrTrunc]
    congr 1
    rw [← smul_sub, ← intervalIntegral.integral_sub]
    · exact (continuous_corrIntegrand σ τ hσ).intervalIntegrable _ _
    · exact (continuous_corrTruncIntegrand σ τ N).intervalIntegrable _ _
  rw [hnorm_eq]
  calc ‖(1 / (2 * T)) • ∫ t in (-T)..T,
        (corrIntegrand σ τ t - corrTruncIntegrand σ τ N t)‖
      = (1 / (2 * T)) * ‖∫ t in (-T)..T,
          (corrIntegrand σ τ t - corrTruncIntegrand σ τ N t)‖ := by
        rw [Complex.real_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / (2 * T)) * ∫ t in (-T)..T,
          ‖corrIntegrand σ τ t - corrTruncIntegrand σ τ N t‖ := by
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm hle) (by positivity)
    _ ≤ (1 / (2 * T)) * ((2 * T) * (2 * M * tail + tail ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (hconst ▸ hmono) (by positivity)
    _ = 2 * M * tail + tail ^ 2 := by
        rw [← mul_assoc, one_div,
          inv_mul_cancel₀ (by positivity : (2 * T : ℝ) ≠ 0), one_mul]

/-! TestB.lean -/
/-- **Theorem R9 / §3 final paragraph (autocorrelation).**
For `σ > 1` and `τ ∈ ℝ`,
`lim_{T→∞} (1/(2T)) ∫_{-T}^{T} P(σ+i(t+τ)) conj(P(σ+it)) dt = P(2σ+iτ)`. -/
theorem primeZeta_autocorrelation (σ τ : ℝ) (hσ : 1 < σ) :
    Tendsto (fun T : ℝ => (1 / (2 * T)) • ∫ t in (-T)..T,
      primeZeta ((σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) *
        (starRingEnd ℂ) (primeZeta ((σ : ℂ) + Complex.I * (t : ℂ))))
      atTop (𝓝 (primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ)))) := by
  change Tendsto (corr σ τ) atTop
    (𝓝 (primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ))))
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- diagonal limit
  have hdiag : Tendsto (fun N : ℕ => diagSum N σ τ) atTop
      (𝓝 (primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ)))) := by
    have hP := tendsto_truncP (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ)) ?_
    · have hEq : (fun N : ℕ => diagSum N σ τ) =
          fun N : ℕ => truncP N (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ)) := by
        funext N; exact diagSum_eq_truncP N σ τ
      rw [hEq]; exact hP
    · simp [Complex.add_re, Complex.mul_re]
      linarith
  have hB : Tendsto (fun N : ℕ =>
      2 * primeZetaReal σ * (primeZetaReal σ - truncPReal N σ) +
        (primeZetaReal σ - truncPReal N σ) ^ 2) atTop (𝓝 0) := by
    have htail := tendsto_tailPrimeZetaReal σ hσ
    have h1 := htail.const_mul (2 * primeZetaReal σ)
    have h2 := htail.pow 2
    have h3 := h1.add h2
    simpa using h3
  rcases Metric.tendsto_atTop.mp hdiag (ε / 3) (by positivity) with ⟨N1, hN1⟩
  rcases Metric.tendsto_atTop.mp hB (ε / 3) (by positivity) with ⟨N2, hN2⟩
  set N : ℕ := max N1 N2 with hNdef
  have hNdiag : dist (diagSum N σ τ)
      (primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ))) < ε / 3 :=
    hN1 N (le_max_left N1 N2)
  have htail_nonneg : 0 ≤ primeZetaReal σ - truncPReal N σ := by
    have h := norm_primeZeta_sub_truncP_le (σ : ℂ) (by simpa using hσ) N
    have hre : (σ : ℂ).re = σ := rfl
    rw [hre] at h
    exact le_trans (norm_nonneg _) h
  have hB_nonneg : 0 ≤ 2 * primeZetaReal σ * (primeZetaReal σ - truncPReal N σ) +
      (primeZetaReal σ - truncPReal N σ) ^ 2 := by
    have hM_nonneg : 0 ≤ primeZetaReal σ := primeZetaReal_nonneg σ
    positivity
  have hNB : 2 * primeZetaReal σ * (primeZetaReal σ - truncPReal N σ) +
      (primeZetaReal σ - truncPReal N σ) ^ 2 < ε / 3 := by
    have h := hN2 N (le_max_right N1 N2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hB_nonneg] at h
    exact h
  have htrunc := tendsto_scaled_integral_truncP N σ τ
  have htrunc_eq : (fun T : ℝ => (1 / (2 * T)) • ∫ t in (-T)..T,
      truncP N ((σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) *
        (starRingEnd ℂ) (truncP N ((σ : ℂ) + Complex.I * (t : ℂ)))) =
      corrTrunc σ τ N := by
    funext T; rfl
  rw [htrunc_eq] at htrunc
  rcases Metric.tendsto_atTop.mp htrunc (ε / 3) (by positivity) with ⟨T1, hT1⟩
  refine ⟨max T1 1, fun T hT => ?_⟩
  have hT_ge1 : 1 ≤ T := le_trans (le_max_right T1 1) hT
  have hT_geT1 : T1 ≤ T := le_trans (le_max_left T1 1) hT
  have hdist_trunc : dist (corr σ τ T) (corrTrunc σ τ N T) < ε / 3 := by
    exact lt_of_le_of_lt (dist_corr_corrTrunc_le σ τ hσ N hT_ge1) hNB
  have hdist_diag : dist (corrTrunc σ τ N T) (diagSum N σ τ) < ε / 3 := hT1 T hT_geT1
  calc dist (corr σ τ T) (primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ)))
      ≤ dist (corr σ τ T) (corrTrunc σ τ N T) +
        dist (corrTrunc σ τ N T)
          (primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ))) :=
        dist_triangle _ _ _
    _ ≤ dist (corr σ τ T) (corrTrunc σ τ N T) +
        (dist (corrTrunc σ τ N T) (diagSum N σ τ) +
          dist (diagSum N σ τ)
            (primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ)))) := by
        gcongr
        exact dist_triangle _ _ _
    _ < ε := by
        have hd := hNdiag
        linarith

/-! TestC.lean -/
/-- The atomic spectral measure `μ_σ = ∑_p p^{-2σ} δ_{log p}` of `t ↦ P(σ+it)`. -/
noncomputable def spectralMeasure (σ : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    ENNReal.ofReal (if n.Prime then (n : ℝ) ^ (-(2 * σ)) else 0) •
      Measure.dirac (Real.log (n : ℝ))

lemma spectralMeasure_apply (σ : ℝ) (s : Set ℝ) :
    spectralMeasure σ s = ∑' n : ℕ,
      ENNReal.ofReal (if n.Prime then (n : ℝ) ^ (-(2 * σ)) else 0) *
        (s.indicator (1 : ℝ → ENNReal) (Real.log (n : ℝ))) := by
  classical
  rw [spectralMeasure, Measure.sum_apply_of_countable]
  congr 1 with n
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]

lemma spectralMeasure_univ (σ : ℝ) (hσ : 1 < σ) :
    spectralMeasure σ Set.univ = ENNReal.ofReal (primeZetaReal (2 * σ)) := by
  rw [spectralMeasure_apply]
  have h2σ : 1 < 2 * σ := by linarith
  have hsum : Summable fun n : ℕ =>
      (if n.Prime then (n : ℝ) ^ (-(2 * σ)) else 0) :=
    summable_primeZetaReal (2 * σ) h2σ
  have hnn : ∀ n : ℕ, 0 ≤ (if n.Prime then (n : ℝ) ^ (-(2 * σ)) else 0) := by
    intro n
    by_cases hn : n.Prime <;> simp [hn, Real.rpow_nonneg (Nat.cast_nonneg n) _]
  have htsum : (∑' n : ℕ, ENNReal.ofReal
      (if n.Prime then (n : ℝ) ^ (-(2 * σ)) else 0)) =
      ENNReal.ofReal (primeZetaReal (2 * σ)) := by
    rw [primeZetaReal]
    exact (ENNReal.ofReal_tsum_of_nonneg hnn hsum).symm
  simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
  exact htsum

lemma spectralMeasure_isFiniteMeasure (σ : ℝ) (hσ : 1 < σ) :
    IsFiniteMeasure (spectralMeasure σ) := by
  constructor
  rw [spectralMeasure_univ σ hσ]
  exact ENNReal.ofReal_lt_top

lemma spectralMeasure_fourier (σ τ : ℝ) (hσ : 1 < σ) :
    ∫ x : ℝ, Complex.exp (((-(τ * x)) : ℝ) * Complex.I) ∂(spectralMeasure σ) =
      primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ)) := by
  have h2σ : 1 < 2 * σ := by linarith
  have hsum : Summable fun n : ℕ =>
      (if n.Prime then (n : ℝ) ^ (-(2 * σ)) else 0) :=
    summable_primeZetaReal (2 * σ) h2σ
  let c : ℕ → ENNReal := fun n =>
    ENNReal.ofReal (if n.Prime then (n : ℝ) ^ (-(2 * σ)) else 0)
  let xp : ℕ → ℝ := fun n => Real.log (n : ℝ)
  have hcne : ∀ n : ℕ, c n ≠ ∞ := fun n => by
    simp only [c]
    exact ENNReal.ofReal_ne_top
  have hf : Summable fun n : ℕ =>
      (c n).toReal * ‖Complex.exp (((-(τ * xp n)) : ℝ) * Complex.I)‖ := by
    have hfun : (fun n : ℕ =>
        (c n).toReal * ‖Complex.exp (((-(τ * xp n)) : ℝ) * Complex.I)‖) =
        fun n : ℕ => if n.Prime then (n : ℝ) ^ (-(2 * σ)) else 0 := by
      funext n
      rw [Complex.norm_exp_ofReal_mul_I, mul_one]
      simp only [c]
      rw [ENNReal.toReal_ofReal]
      by_cases hn : n.Prime <;> simp [hn, Real.rpow_nonneg (Nat.cast_nonneg n) _]
    rw [hfun]
    exact hsum
  have hInt := MeasureTheory.integral_sum_dirac_eq_tsum
    (f := fun x : ℝ => Complex.exp (((-(τ * x)) : ℝ) * Complex.I))
    (x := xp) (c := c) hcne hf
  change ∫ x : ℝ, Complex.exp (((-(τ * x)) : ℝ) * Complex.I) ∂
      (Measure.sum fun n : ℕ => c n • Measure.dirac (xp n)) = _
  rw [hInt]
  have hterm : ∀ n : ℕ, (c n).toReal • Complex.exp (((-(τ * xp n)) : ℝ) * Complex.I) =
      (if n.Prime then ((((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)) else 0) *
        Complex.exp (((-(τ * Real.log (n : ℝ))) : ℝ) * Complex.I) := by
    intro n
    rw [Complex.real_smul]
    simp only [c, xp]
    by_cases hn : n.Prime
    · rw [ENNReal.toReal_ofReal]
      · simp [hn]
      · simp [hn, Real.rpow_nonneg (Nat.cast_nonneg n) _]
    · simp [hn, Real.rpow_nonneg (Nat.cast_nonneg n) _]
  simp_rw [hterm]
  rw [primeZeta_eq_tsum_exp (2 * σ) τ]
  congr 1 with n

/-! TestD.lean -/
/-- `(p^2/R^2)^{-s} = R^{2s} p^{-2s}` for positive reals `p, R`. -/
lemma cpow_sq_div_eq (p R : ℝ) (hp : 0 < p) (hR : 0 < R) (s : ℂ) :
    ((((p ^ 2 / R ^ 2 : ℝ)) : ℂ) ^ (-s)) =
      (R : ℂ) ^ (2 * s) * (p : ℂ) ^ (-(2 * s)) := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hpos : (0 : ℝ) < p ^ 2 / R ^ 2 := by positivity
  have hnonzero : (((p ^ 2 / R ^ 2 : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  rw [Complex.cpow_def_of_ne_zero hnonzero, Complex.cpow_def_of_ne_zero hRC,
    Complex.cpow_def_of_ne_zero hpC]
  have hlogbase : Complex.log (((p ^ 2 / R ^ 2 : ℝ)) : ℂ) =
      (((Real.log (p ^ 2 / R ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hpos.le]
  have hlogR : Complex.log (R : ℂ) = ((Real.log R : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hR.le]
  have hlogp : Complex.log (p : ℂ) = ((Real.log p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hp.le]
  rw [hlogbase, hlogR, hlogp, ← Complex.exp_add]
  congr 1
  have hlogdiv : Real.log (p ^ 2 / R ^ 2) = 2 * Real.log p - 2 * Real.log R := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  rw [hlogdiv]
  apply Complex.ext <;> simp <;> ring

/-- Shifting the prime zeta series by one. -/
lemma primeZeta_eq_tsum_succ (s : ℂ) (hs : 1 < s.re) :
    primeZeta s = ∑' n : ℕ, if (n + 1).Prime then ((n + 1 : ℕ) : ℂ) ^ (-s) else 0 := by
  rw [primeZeta]
  have hS := summable_primeZeta s hs
  rw [hS.tsum_eq_zero_add]
  rw [if_neg (by norm_num : ¬ Nat.Prime 0), zero_add]

/-- The prime-restricted spectral zeta function of the circle,
`Z_p(s) = ∑_{n∈ℤ, |n| prime} (n²/R²)^{-s}`. -/
noncomputable def Zp (R : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℤ, if n.natAbs.Prime then
    ((((n.natAbs : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) ^ (-s) else 0

lemma summable_Zp (R : ℝ) (hR : 0 < R) (s : ℂ) (hs : 1 < (2 * s).re) :
    Summable fun n : ℤ =>
      if n.natAbs.Prime then
        ((((n.natAbs : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) ^ (-s) else 0 := by
  have hσ : 1 < 2 * s.re := by
    simpa [Complex.mul_re] using hs
  apply summable_norm_iff.mp
  have hbound : Summable fun n : ℤ => |(n : ℝ)| ^ (-(2 * s.re)) :=
    Real.summable_abs_int_rpow hσ
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (hbound.mul_left ((R : ℝ) ^ (2 * s.re)))
  by_cases hn : n.natAbs.Prime
  · rw [if_pos hn]
    have hp : (0 : ℝ) < n.natAbs := by exact_mod_cast hn.pos
    have hcp := cpow_sq_div_eq n.natAbs R hp hR s
    rw [hcp]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hR,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp)]
    have hre1 : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
    have hre2 : (-(2 * s)).re = -(2 * s.re) := by simp [Complex.mul_re]
    rw [hre1, hre2]
    have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by
      simp
    rw [habs]
  · rw [if_neg hn]
    simp
    positivity

/-- **Proposition 2.13**: `Z_p(s) = 2 R^{2s} P(2s)` for `Re s > 1/2`. -/
theorem Zp_eq (R : ℝ) (hR : 0 < R) (s : ℂ) (hs : 1 < (2 * s).re) :
    Zp R s = 2 * (R : ℂ) ^ (2 * s) * primeZeta (2 * s) := by
  have hsum := summable_Zp R hR s hs
  have heven : (fun n : ℤ => if n.natAbs.Prime then
      ((((n.natAbs : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) ^ (-s) else 0).Even := by
    intro n
    simp [Int.natAbs_neg]
  rw [Zp, tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsum]
  rw [if_neg (by norm_num : ¬ Nat.Prime (0 : ℤ).natAbs), zero_add]
  simp_rw [show ∀ n : ℕ+, (((n : ℕ+) : ℕ) : ℤ).natAbs = ((n : ℕ+) : ℕ) by
    intro n; simp]
  rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ =>
    if k.Prime then ((((k : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) ^ (-s) else 0)]
  have hterm : ∀ n : ℕ,
      (if (n + 1).Prime then
        (((((n + 1 : ℕ) : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) ^ (-s) else 0) =
      if (n + 1).Prime then
        (R : ℂ) ^ (2 * s) * (((n + 1 : ℕ)) : ℂ) ^ (-(2 * s)) else 0 := by
    intro n
    by_cases hp : (n + 1).Prime
    · rw [if_pos hp, if_pos hp]
      have hp_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hp.pos
      have hcp := cpow_sq_div_eq ((n + 1 : ℕ) : ℝ) R hp_pos hR s
      simpa using hcp
    · simp [hp]
  rw [tsum_congr hterm]
  have hterm2 : ∀ n : ℕ,
      (if (n + 1).Prime then
        (R : ℂ) ^ (2 * s) * (((n + 1 : ℕ)) : ℂ) ^ (-(2 * s)) else 0) =
      (R : ℂ) ^ (2 * s) *
        (if (n + 1).Prime then (((n + 1 : ℕ)) : ℂ) ^ (-(2 * s)) else 0) := by
    intro n
    by_cases hp : (n + 1).Prime <;> simp [hp]
  simp_rw [hterm2]
  rw [tsum_mul_left]
  rw [← primeZeta_eq_tsum_succ (2 * s) hs]
  rw [nsmul_eq_mul]
  ring

/-- **Proposition 2.13** in the paper's normalization `Re s > 1/2`. -/
theorem Zp_eq' (R : ℝ) (hR : 0 < R) (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) :
    Zp R s = 2 * (R : ℂ) ^ (2 * s) * primeZeta (2 * s) := by
  refine Zp_eq R hR s ?_
  simp [Complex.mul_re]
  linarith

/-- Absolute convergence of the prime-restricted spectral zeta on `Re s > 1/2`. -/
lemma summable_Zp' (R : ℝ) (hR : 0 < R) (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) :
    Summable fun n : ℤ => if n.natAbs.Prime then
      ((((n.natAbs : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) ^ (-s) else 0 := by
  refine summable_Zp R hR s ?_
  simp [Complex.mul_re]
  linarith

/-- The definition of `Zp` with the literal complex summand `(n²/R²)^{-s}`. -/
lemma Zp_eq_naive (R : ℝ) (s : ℂ) :
    Zp R s = ∑' n : ℤ, if n.natAbs.Prime then
      (((n : ℂ) ^ 2 / (R : ℂ) ^ 2) ^ (-s)) else 0 := by
  unfold Zp
  refine tsum_congr fun n => ?_
  by_cases hn : n.natAbs.Prime
  · rw [if_pos hn, if_pos hn]
    congr 1
    have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by simp
    have h1 : (n : ℂ) ^ 2 = (((n.natAbs : ℝ) ^ 2 : ℝ) : ℂ) := by
      have hnreal : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
      rw [hnreal, ← Complex.ofReal_pow, ← habs, sq_abs]
    have h2 : (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]
    rw [h1, h2, ← Complex.ofReal_div]
  · simp [hn]

/-! TestE.lean -/
lemma primeZetaReal_eq_tsum_succ (D : ℝ) (hD : 1 < D) :
    primeZetaReal D =
      ∑' n : ℕ, if (n + 1).Prime then ((n + 1 : ℕ) : ℝ) ^ (-D) else 0 := by
  rw [primeZetaReal]
  have hS := summable_primeZetaReal D hD
  rw [hS.tsum_eq_zero_add]
  rw [if_neg (by norm_num : ¬ Nat.Prime 0), zero_add]

/-- The prime-restricted winding sum `∑_{w∈ℤ, |w| prime} |w L|^{-D}`. -/
noncomputable def windingPrimeSum (D L : ℝ) : ℝ :=
  ∑' w : ℤ, if w.natAbs.Prime then |((w : ℝ) * L)| ^ (-D) else 0

/-- The full winding sum `∑_{w∈ℤ, w≠0} |w L|^{-D}` (the `w = 0` term is `0`
since `D > 0`). -/
noncomputable def windingFullSum (D L : ℝ) : ℝ :=
  ∑' w : ℤ, |((w : ℝ) * L)| ^ (-D)

/-- The real zeta series `ζ(D) = ∑_{n≥1} n^{-D}`. -/
noncomputable def zetaReal (D : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ (-D)

lemma abs_mul_rpow_eq (w : ℤ) (L D : ℝ) (hL : 0 < L) :
    |((w : ℝ) * L)| ^ (-D) = |(w : ℝ)| ^ (-D) * L ^ (-D) := by
  rw [abs_mul, abs_of_pos hL, Real.mul_rpow (abs_nonneg _) hL.le]

lemma abs_int_eq_natAbs (w : ℤ) : |(w : ℝ)| = (w.natAbs : ℝ) := by
  simp

lemma abs_mul_rpow_eq_nonneg (x L D : ℝ) (hx : 0 ≤ x) (hL : 0 < L) :
    |x * L| ^ (-D) = x ^ (-D) * L ^ (-D) := by
  rw [abs_of_nonneg (mul_nonneg hx hL.le), Real.mul_rpow hx hL.le]

lemma summable_windingPrimeSum (D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    Summable fun w : ℤ => if w.natAbs.Prime then |((w : ℝ) * L)| ^ (-D) else 0 := by
  refine Summable.of_nonneg_of_le (fun w => ?_) (fun w => ?_)
    ((Real.summable_abs_int_rpow hD).mul_right (L ^ (-D)))
  · split_ifs <;> positivity
  · by_cases hw : w.natAbs.Prime
    · rw [if_pos hw]
      rw [abs_mul_rpow_eq w L D hL, abs_int_eq_natAbs]
    · rw [if_neg hw]
      positivity

lemma summable_windingFullSum (D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    Summable fun w : ℤ => |((w : ℝ) * L)| ^ (-D) := by
  refine Summable.of_nonneg_of_le (fun w => ?_) (fun w => ?_)
    ((Real.summable_abs_int_rpow hD).mul_right (L ^ (-D)))
  · positivity
  · rw [abs_mul_rpow_eq w L D hL, abs_int_eq_natAbs]

lemma summable_zetaReal (D : ℝ) (hD : 1 < D) :
    Summable fun n : ℕ => (n : ℝ) ^ (-D) := by
  exact Real.summable_nat_rpow.mpr (by linarith : -D < -1)

lemma tsum_pnat_real (g : ℕ → ℝ) :
    (∑' n : ℕ+, g n) = ∑' k : ℕ, g (k + 1) := by
  simpa using (tsum_pnat_eq_tsum_succ (f := g))

lemma tsum_pnat_prime_real (g : ℕ → ℝ) :
    (∑' n : ℕ+, if (n : ℕ).Prime then g n else 0) =
      ∑' k : ℕ, if (k + 1).Prime then g (k + 1) else 0 := by
  simpa using (tsum_pnat_eq_tsum_succ (f := fun k : ℕ => if k.Prime then g k else 0))

lemma tsum_pnat_prime_complex (g : ℕ → ℂ) :
    (∑' n : ℕ+, if (n : ℕ).Prime then g n else 0) =
      ∑' k : ℕ, if (k + 1).Prime then g (k + 1) else 0 := by
  simpa using (tsum_pnat_eq_tsum_succ (f := fun k : ℕ => if k.Prime then g k else 0))

lemma zetaReal_eq_tsum_succ (D : ℝ) (hD : 1 < D) :
    zetaReal D = ∑' n : ℕ, (((n + 1 : ℕ)) : ℝ) ^ (-D) := by
  rw [zetaReal]
  have hS := summable_zetaReal D hD
  rw [hS.tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) ^ (-D) = 0 := by
    rw [Nat.cast_zero, Real.zero_rpow (by linarith : (-D) ≠ 0)]
  rw [h0, zero_add]

/-- **Proposition 2.15 (first identity)**: the prime-restricted winding sum is
`2 P(D)/L^D`. -/
theorem windingPrimeSum_eq (D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    windingPrimeSum D L = 2 * primeZetaReal D / L ^ D := by
  have hsum := summable_windingPrimeSum D L hD hL
  have heven : (fun w : ℤ => if w.natAbs.Prime then |((w : ℝ) * L)| ^ (-D) else 0).Even := by
    intro w
    simp [Int.natAbs_neg]
  rw [windingPrimeSum, tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsum]
  rw [if_neg (by norm_num : ¬ Nat.Prime (0 : ℤ).natAbs), zero_add]
  simp_rw [show ∀ n : ℕ+, (((n : ℕ+) : ℕ) : ℤ).natAbs = ((n : ℕ+) : ℕ) by
    intro n; simp]
  simp only [Int.cast_natCast]
  rw [tsum_pnat_prime_real (fun k : ℕ => |((k : ℝ) * L)| ^ (-D))]
  have hterm : ∀ n : ℕ,
      (if (n + 1).Prime then |(((n + 1 : ℕ) : ℝ) * L)| ^ (-D) else 0) =
      if (n + 1).Prime then ((n + 1 : ℕ) : ℝ) ^ (-D) * L ^ (-D) else 0 := by
    intro n
    by_cases hp : (n + 1).Prime
    · rw [if_pos hp, if_pos hp]
      exact abs_mul_rpow_eq_nonneg (((n + 1 : ℕ) : ℝ)) L D (Nat.cast_nonneg _) hL
    · simp [hp]
  rw [tsum_congr hterm]
  have hterm2 : ∀ n : ℕ,
      (if (n + 1).Prime then ((n + 1 : ℕ) : ℝ) ^ (-D) * L ^ (-D) else 0) =
      L ^ (-D) * (if (n + 1).Prime then ((n + 1 : ℕ) : ℝ) ^ (-D) else 0) := by
    intro n
    by_cases hp : (n + 1).Prime
    · rw [if_pos hp, if_pos hp, mul_comm]
    · simp [hp]
  simp_rw [hterm2]
  rw [tsum_mul_left]
  rw [← primeZetaReal_eq_tsum_succ D hD]
  rw [nsmul_eq_mul, Real.rpow_neg hL.le]
  have hLp : L ^ D ≠ 0 := by positivity
  norm_num
  field_simp [hLp]

/-- **Proposition 2.15 (full winding sum)**: `∑_{w≠0} |wL|^{-D} = 2 ζ(D)/L^D`. -/
theorem windingFullSum_eq (D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    windingFullSum D L = 2 * zetaReal D / L ^ D := by
  have hsum := summable_windingFullSum D L hD hL
  have heven : (fun w : ℤ => |((w : ℝ) * L)| ^ (-D)).Even := by
    intro w
    simp
  rw [windingFullSum, tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsum]
  have h0 : |(((0 : ℤ) : ℝ) * L)| ^ (-D) = 0 := by
    simp [Real.zero_rpow (by linarith : (-D) ≠ 0)]
  rw [h0, zero_add]
  simp only [Int.cast_natCast]
  rw [tsum_pnat_real (fun k : ℕ => |((k : ℝ) * L)| ^ (-D))]
  have hterm : ∀ n : ℕ, |(((n + 1 : ℕ) : ℝ) * L)| ^ (-D) =
      ((n + 1 : ℕ) : ℝ) ^ (-D) * L ^ (-D) := by
    intro n
    exact abs_mul_rpow_eq_nonneg (((n + 1 : ℕ) : ℝ)) L D (Nat.cast_nonneg _) hL
  rw [tsum_congr hterm]
  have hterm2 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-D) * L ^ (-D) =
      L ^ (-D) * (((n + 1 : ℕ)) : ℝ) ^ (-D) := by
    intro n; exact mul_comm _ _
  simp_rw [hterm2]
  rw [tsum_mul_left]
  rw [← zetaReal_eq_tsum_succ D hD]
  rw [nsmul_eq_mul, Real.rpow_neg hL.le]
  have hLp : L ^ D ≠ 0 := by positivity
  norm_num
  field_simp [hLp]

lemma zetaReal_pos (D : ℝ) (hD : 1 < D) : 0 < zetaReal D := by
  rw [zetaReal]
  have hS := summable_zetaReal D hD
  have hnonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-D) := fun n =>
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsum_pos : 0 < ∑' n : ℕ, (n : ℝ) ^ (-D) := by
    have h1 : (1 : ℝ) ≤ (1 : ℝ) ^ (-D) := by simp
    have hle : (1 : ℝ) ^ (-D) ≤ ∑' n : ℕ, (n : ℝ) ^ (-D) := by
      simpa using hS.sum_le_tsum ({1} : Finset ℕ) (fun n _ => hnonneg n)
    linarith [show (1 : ℝ) = (1 : ℝ) ^ (-D) by simp]
  exact hsum_pos

/-- **Proposition 2.15 (ratio)**: the prime-restricted winding ensemble multiplies
the full Casimir result by `P(D)/ζ(D)`. -/
theorem windingPrime_ratio (D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    windingPrimeSum D L / windingFullSum D L = primeZetaReal D / zetaReal D := by
  rw [windingPrimeSum_eq D L hD hL, windingFullSum_eq D L hD hL]
  have hζ : zetaReal D ≠ 0 := (zetaReal_pos D hD).ne'
  have hLp : L ^ D ≠ 0 := by positivity
  field_simp


lemma zetaReal_eq_riemannZeta_re (D : ℝ) (hD : 1 < D) :
    zetaReal D = (riemannZeta (D : ℂ)).re := by
  have hre : 1 < ((D : ℂ)).re := by simpa using hD
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  have hsumC : Summable fun n : ℕ => 1 / (n : ℂ) ^ (D : ℂ) := by
    rwa [Complex.summable_one_div_nat_cpow]
  rw [Complex.re_tsum hsumC]
  rw [zetaReal]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    have h0D : ((0 : ℕ) : ℂ) ^ (D : ℂ) = 0 := by
      rw [Nat.cast_zero]
      exact Complex.zero_cpow (by exact_mod_cast (by linarith : D ≠ 0))
    rw [h0D]
    simp [Real.zero_rpow (by linarith : (-D) ≠ 0)]
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hcp : (n : ℂ) ^ (D : ℂ) = (((n : ℝ) ^ D : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast n, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [hcp, ← Complex.ofReal_one, ← Complex.ofReal_div]
    simp only [Complex.ofReal_re]
    rw [one_div, Real.rpow_neg (Nat.cast_nonneg n)]

theorem windingPrime_ratio_zeta (D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    windingPrimeSum D L / windingFullSum D L = primeZetaReal D / (riemannZeta (D : ℂ)).re := by
  rw [windingPrime_ratio D L hD hL, zetaReal_eq_riemannZeta_re D hD]

/-- **Proposition 2.15 (Casimir contrast)**: if the full massless Casimir energy
per transverse volume is `C L^{-(D-1)}`, then restricting the winding sum to
prime windings multiplies it by `P(D)/ζ(D)`, giving `C (P(D)/ζ(D)) L^{-(D-1)}`. -/
theorem windingPrime_casimir_contrast (C D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    (C * L ^ (-(D - 1))) * (windingPrimeSum D L / windingFullSum D L) =
      C * (primeZetaReal D / (riemannZeta (D : ℂ)).re) * L ^ (-(D - 1)) := by
  rw [windingPrime_ratio_zeta D L hD hL]
  ring

/-! TestF.lean -/
/-- The spectral measure vanishes off the set of logarithms of primes: it is
purely atomic. -/
lemma spectralMeasure_eq_zero_of_forall_not_mem (σ : ℝ) {s : Set ℝ}
    (hs : ∀ n : ℕ, n.Prime → Real.log (n : ℝ) ∉ s) :
    spectralMeasure σ s = 0 := by
  classical
  rw [spectralMeasure_apply]
  have hzero : ∀ n : ℕ, ENNReal.ofReal (if n.Prime then (n : ℝ) ^ (-(2 * σ)) else 0) *
      s.indicator (1 : ℝ → ENNReal) (Real.log (n : ℝ)) = 0 := by
    intro n
    by_cases hn : n.Prime
    · have hmem : Real.log (n : ℝ) ∉ s := hs n hn
      simp [hn, Set.indicator_of_notMem hmem]
    · simp [hn]
  simp [hzero]

/-- Total mass of the spectral measure: `μ_σ(ℝ) = P(2σ)`. -/
lemma spectralMeasure_real_univ (σ : ℝ) (hσ : 1 < σ) :
    (spectralMeasure σ).real Set.univ = primeZetaReal (2 * σ) := by
  rw [Measure.real, spectralMeasure_univ σ hσ,
    ENNReal.toReal_ofReal (primeZetaReal_nonneg (2 * σ))]

/-- **Positive definiteness of the autocorrelation**.  For every finite family
of shifts `τ_i` and coefficients `c_i`,
`∑_{i,j} c_i conj(c_j) P(2σ + i(τ_i - τ_j)) = ∫ |∑_i c_i e^{-i τ_i x}|² dμ_σ(x) ≥ 0`. -/
theorem autocorrelation_positive_definite (σ : ℝ) (hσ : 1 < σ)
    {ι : Type*} [Fintype ι] (τ : ι → ℝ) (c : ι → ℂ) :
    0 ≤ (∑ i : ι, ∑ j : ι,
      c i * (starRingEnd ℂ) (c j) *
        primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * ((τ i - τ j : ℝ) : ℂ))).re := by
  have : IsFiniteMeasure (spectralMeasure σ) := spectralMeasure_isFiniteMeasure σ hσ
  -- Replace P by its Fourier representation
  have hP : ∀ i j : ι,
      primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * ((τ i - τ j : ℝ) : ℂ)) =
      ∫ x : ℝ, Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I)
        ∂(spectralMeasure σ) := by
    intro i j
    rw [← spectralMeasure_fourier σ (τ i - τ j) hσ]
  simp_rw [hP]
  -- Integrability and linearity
  have hint : ∀ i j : ι, Integrable (fun x : ℝ =>
      c i * (starRingEnd ℂ) (c j) *
        Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I)) (spectralMeasure σ) := by
    intro i j
    refine Integrable.of_bound ?_ ‖c i * (starRingEnd ℂ) (c j)‖ ?_
    · exact (continuous_const.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlin : ∀ i j : ι,
      c i * (starRingEnd ℂ) (c j) *
        ∫ x : ℝ, Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I)
          ∂(spectralMeasure σ) =
      ∫ x : ℝ, c i * (starRingEnd ℂ) (c j) *
        Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I)
        ∂(spectralMeasure σ) := by
    intro i j
    rw [MeasureTheory.integral_const_mul]
  simp_rw [hlin]
  -- pull out the finite sums
  have hsum_integral :
      (∑ i : ι, ∑ j : ι, ∫ x : ℝ, c i * (starRingEnd ℂ) (c j) *
        Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I) ∂(spectralMeasure σ)) =
      ∫ x : ℝ, ∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) *
        Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I) ∂(spectralMeasure σ) := by
    calc (∑ i : ι, ∑ j : ι, ∫ x : ℝ, c i * (starRingEnd ℂ) (c j) *
          Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I) ∂(spectralMeasure σ))
        = ∑ i : ι, ∫ x : ℝ, ∑ j : ι, c i * (starRingEnd ℂ) (c j) *
            Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I)
              ∂(spectralMeasure σ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← MeasureTheory.integral_finsetSum (Finset.univ)
            (f := fun j x => c i * (starRingEnd ℂ) (c j) *
              Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I))]
          intro j _
          exact hint i j
      _ = ∫ x : ℝ, ∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) *
            Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I)
              ∂(spectralMeasure σ) := by
          rw [← MeasureTheory.integral_finsetSum (Finset.univ)
            (f := fun i x => ∑ j : ι, c i * (starRingEnd ℂ) (c j) *
              Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I))]
          intro i _
          exact integrable_finsetSum _ (fun j _ => hint i j)
  rw [hsum_integral]
  -- identify the integrand with `‖F x‖^2`
  have hnorm : ∀ x : ℝ,
      (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) *
        Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I)) =
      (((‖∑ i : ι, c i * Complex.exp (((-(τ i * x)) : ℝ) * Complex.I)‖ ^ 2 : ℝ)) : ℂ) := by
    intro x
    set F : ℂ := ∑ i : ι, c i * Complex.exp (((-(τ i * x)) : ℝ) * Complex.I) with hFdef
    have hconjF : (starRingEnd ℂ) F =
        ∑ j : ι, (starRingEnd ℂ) (c j) *
          Complex.exp (((τ j * x) : ℝ) * Complex.I) := by
      rw [hFdef, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      rw [← Complex.exp_conj]
      congr 1
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    have hprod : F * (starRingEnd ℂ) F =
        ∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) *
          (Complex.exp (((-(τ i * x)) : ℝ) * Complex.I) *
            Complex.exp (((τ j * x) : ℝ) * Complex.I)) := by
      rw [hconjF, hFdef, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hcomb : ∀ i j : ι,
        Complex.exp (((-(τ i * x)) : ℝ) * Complex.I) *
          Complex.exp (((τ j * x) : ℝ) * Complex.I) =
        Complex.exp (((-((τ i - τ j) * x)) : ℝ) * Complex.I) := by
      intro i j
      rw [← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp <;> ring
    simp_rw [hcomb] at hprod ⊢
    rw [← hprod, Complex.mul_conj, Complex.sq_norm]
  simp_rw [hnorm]
  have hF_bound : ∀ x : ℝ, ‖∑ i : ι, c i *
      Complex.exp (((-(τ i * x)) : ℝ) * Complex.I)‖ ≤ ∑ i : ι, ‖c i‖ := by
    intro x
    calc ‖∑ i : ι, c i * Complex.exp (((-(τ i * x)) : ℝ) * Complex.I)‖
        ≤ ∑ i : ι, ‖c i * Complex.exp (((-(τ i * x)) : ℝ) * Complex.I)‖ :=
          norm_sum_le _ _
      _ = ∑ i : ι, ‖c i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  let C : ℝ := ∑ i : ι, ‖c i‖
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hcont : Continuous fun x : ℝ =>
      ((‖∑ i : ι, c i * Complex.exp (((-(τ i * x)) : ℝ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    fun_prop
  have hInt : Integrable (fun x : ℝ =>
      ((‖∑ i : ι, c i * Complex.exp (((-(τ i * x)) : ℝ) * Complex.I)‖ ^ 2 : ℝ) : ℂ))
      (spectralMeasure σ) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (C ^ 2) ?_
    filter_upwards with x
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hb := hF_bound x
    have hnorm_nonneg : 0 ≤ ‖∑ i : ι, c i * Complex.exp (((-(τ i * x)) : ℝ) * Complex.I)‖ :=
      norm_nonneg _
    nlinarith
  have hre_eq : (∫ x : ℝ,
        ((‖∑ i : ι, c i * Complex.exp (((-(τ i * x)) : ℝ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)
          ∂(spectralMeasure σ)).re =
      ∫ x : ℝ,
        (Complex.reCLM ((‖∑ i : ι, c i * Complex.exp (((-(τ i * x)) : ℝ) * Complex.I)‖ ^ 2 : ℝ) : ℂ))
          ∂(spectralMeasure σ) :=
    (Complex.reCLM.integral_comp_comm hInt).symm
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre_eq
  rw [hre_eq]
  exact integral_nonneg (fun x => sq_nonneg _)


/-! ## 7. Reindexing the prime zeta series over the subtype of primes -/

/-- Paper notation: `P(s) = ∑_p p^{-s}` as a sum over the subtype of primes. -/
lemma primeZeta_eq_tsum_subtype (s : ℂ) :
    primeZeta s = ∑' p : ↑{n : ℕ | Nat.Prime n}, (p : ℂ) ^ (-s) := by
  rw [primeZeta]
  conv_rhs => rw [tsum_subtype {n : ℕ | Nat.Prime n} (fun n : ℕ => (n : ℂ) ^ (-s))]
  congr 1 with n
  simp [Set.indicator]

lemma primeZetaReal_eq_tsum_subtype (σ : ℝ) :
    primeZetaReal σ = ∑' p : ↑{n : ℕ | Nat.Prime n}, (p : ℝ) ^ (-σ) := by
  rw [primeZetaReal]
  conv_rhs => rw [tsum_subtype {n : ℕ | Nat.Prime n} (fun n : ℕ => (n : ℝ) ^ (-σ))]
  congr 1 with n
  simp [Set.indicator]

/-! ## 8. Axiom audit -/

#print axioms primeZeta_autocorrelation
#print axioms spectralMeasure_fourier
#print axioms spectralMeasure_univ
#print axioms spectralMeasure_isFiniteMeasure
#print axioms spectralMeasure_eq_zero_of_forall_not_mem
#print axioms spectralMeasure_real_univ
#print axioms autocorrelation_positive_definite
#print axioms Zp_eq
#print axioms Zp_eq'
#print axioms Zp_eq_naive
#print axioms summable_Zp'
#print axioms windingPrimeSum_eq
#print axioms windingFullSum_eq
#print axioms windingPrime_ratio
#print axioms windingPrime_ratio_zeta
#print axioms windingPrime_casimir_contrast
#print axioms zetaReal_eq_riemannZeta_re

end PrimeZetaSwarm
