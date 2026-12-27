/-
  Real-variable forms of the Möbius–log identities for the prime zeta function.

  On the real axis `Re s > 1` the branch `logZeta` agrees with
  `Real.log (ζ(σ))`, and the identities of eq. (2.11) take the familiar real form
      log ζ(σ) = ∑_{k≥1} P(kσ)/k,     P(σ) = ∑_{k≥1} (μ(k)/k) log ζ(kσ).
-/
import PrimeZeta.MobiusLog

open Complex Filter Topology
open scoped Topology BigOperators

namespace PrimeZeta

lemma term_one_div_cpow_eq {σ : ℝ} (n : ℕ) :
    (1 : ℂ) / ((n : ℂ) + 1) ^ (σ : ℂ) = ↑((1 : ℝ) / ((n : ℝ) + 1) ^ σ) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hbase : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, ← Complex.ofReal_cpow (le_of_lt hpos)]
  simp [one_div]

lemma summable_real_zeta_series {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ σ) := by
  have hbase : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (σ : ℂ)) :=
    (Complex.summable_one_div_nat_cpow (p := (σ : ℂ))).mpr (by simpa using hσ)
  have hshift : Summable (fun n : ℕ => (1 : ℂ) / (((n + 1 : ℕ) : ℂ)) ^ (σ : ℂ)) :=
    (summable_nat_add_iff 1).mpr hbase
  have hC : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ (σ : ℂ)) := by
    refine hshift.congr fun n => ?_
    push_cast
    simp
  have hre : Summable (fun n : ℕ => ((1 : ℂ) / ((n : ℂ) + 1) ^ (σ : ℂ)).re) :=
    hC.map Complex.reCLM Complex.reCLM.continuous
  refine hre.congr fun n => ?_
  rw [term_one_div_cpow_eq n]
  simp

lemma riemannZeta_eq_ofReal_tsum_real {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta (σ : ℂ) = ↑(∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ σ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ), Complex.ofReal_tsum]
  exact tsum_congr fun n => term_one_div_cpow_eq n

lemma riemannZeta_re_pos {σ : ℝ} (hσ : 1 < σ) : 0 < (riemannZeta (σ : ℂ)).re := by
  rw [riemannZeta_eq_ofReal_tsum_real hσ, Complex.ofReal_re]
  exact (summable_real_zeta_series hσ).tsum_pos (fun n => by positivity) 0 (by norm_num)

lemma riemannZeta_im_eq_zero {σ : ℝ} (hσ : 1 < σ) : (riemannZeta (σ : ℂ)).im = 0 := by
  rw [riemannZeta_eq_ofReal_tsum_real hσ, Complex.ofReal_im]

lemma real_rpow_neg_le_half {σ : ℝ} (hσ : 1 < σ) (p : Nat.Primes) :
    ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by positivity
  have h1 : (2 : ℝ) ^ σ ≤ ((p : ℕ) : ℝ) ^ σ :=
    Real.rpow_le_rpow (by norm_num) hp2 (by linarith : (0 : ℝ) ≤ σ)
  have h3 : ((p : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := by
    rw [Real.rpow_neg (le_of_lt hp_pos), Real.rpow_neg (by norm_num)]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h1
  have h2 : (2 : ℝ) ^ (-σ) ≤ 1 / 2 := by
    have h2' : (2 : ℝ) ^ (-σ) = ((1 / 2 : ℝ)) ^ σ := by
      rw [Real.rpow_neg (by norm_num), Real.div_rpow (by norm_num) (by norm_num)]
      simp
    rw [h2']
    have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (le_of_lt hσ)
    simpa using this
  linarith

lemma norm_neg_log_one_sub_le_two {σ : ℝ} (hσ : 1 < σ) (p : Nat.Primes) :
    ‖-Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ ≤ 2 * (((p : ℕ) : ℝ) ^ (-σ)) := by
  have hn : ‖((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 / 2 := Complex.norm_prime_cpow_le_one_half p (by simpa using hσ)
  have h := norm_neg_log_one_sub_le hn
  rwa [norm_P_term] at h

/-- On the real axis the holomorphic branch `logZeta` agrees with `Real.log ζ(σ)`. -/
lemma logZeta_ofReal {σ : ℝ} (hσ : 1 < σ) :
    logZeta (σ : ℂ) = ↑(Real.log (riemannZeta (σ : ℂ)).re) := by
  have hσC : 1 < (σ : ℂ).re := by simpa using hσ
  have hreal : logZeta (σ : ℂ) =
      ↑(∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-σ))) := by
    rw [logZeta, Complex.ofReal_tsum]
    refine tsum_congr fun p => ?_
    have hle : ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 := real_rpow_neg_le_half hσ p
    have hpos : 0 < 1 - ((p : ℕ) : ℝ) ^ (-σ) := by linarith
    have hval : (1 : ℂ) - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = ↑(1 - ((p : ℕ) : ℝ) ^ (-σ)) := by
      rw [cpow_ofReal_eq σ p]; push_cast; ring
    rw [hval, ← Complex.ofReal_log (le_of_lt hpos)]
    simp
  have hexp := congrArg Complex.re (exp_logZeta hσC)
  rw [hreal, Complex.exp_ofReal_re] at hexp
  -- hexp : Real.exp (∑' p, -Real.log (1 - p^{-σ})) = (riemannZeta σ).re
  rw [hreal]
  congr 1
  rw [← hexp, Real.log_exp]

/-- `P((n+1)σ) ≤ (1/2)^n P(σ)` for `σ > 1`: each prime term decays by a factor `≤ 1/2`. -/
lemma Preal_mul_succ_le {σ : ℝ} (hσ : 1 < σ) (n : ℕ) :
    Preal ((n + 1) * σ) ≤ (1 / 2) ^ n * Preal σ := by
  have hτ : 1 < ((n + 1) * σ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum1 : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) := summable_Preal hσ
  have hsum2 : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-((n + 1) * σ))) :=
    summable_Preal hτ
  have hle : ∀ p : Nat.Primes,
      ((p : ℕ) : ℝ) ^ (-((n + 1) * σ)) ≤ (1 / 2) ^ n * ((p : ℕ) : ℝ) ^ (-σ) := by
    intro p
    have hbase_le : ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 := real_rpow_neg_le_half hσ p
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    have hsplit : ((p : ℕ) : ℝ) ^ (-((n + 1) * σ)) =
        ((p : ℕ) : ℝ) ^ (-σ) * (((p : ℕ) : ℝ) ^ (-σ)) ^ n := by
      rw [← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-σ)) n, ← Real.rpow_mul (le_of_lt hp_pos),
        ← Real.rpow_add hp_pos]
      congr 1
      push_cast
      ring
    rw [hsplit]
    calc ((p : ℕ) : ℝ) ^ (-σ) * (((p : ℕ) : ℝ) ^ (-σ)) ^ n
        = (((p : ℕ) : ℝ) ^ (-σ)) ^ n * ((p : ℕ) : ℝ) ^ (-σ) := by ring
      _ ≤ (1 / 2) ^ n * ((p : ℕ) : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ((p : ℕ) : ℝ) ^ (-σ)) hbase_le n)
            (by positivity)
  calc Preal ((n + 1) * σ) = ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-((n + 1) * σ)) := rfl
    _ ≤ ∑' p : Nat.Primes, (1 / 2) ^ n * ((p : ℕ) : ℝ) ^ (-σ) :=
        Summable.tsum_le_tsum hle hsum2 (hsum1.mul_left _)
    _ = (1 / 2) ^ n * Preal σ := by rw [tsum_mul_left, Preal]

/-- Uniform bound `‖logZeta τ‖ ≤ 2 P(Re τ)` on `Re τ > 1`. -/
lemma logZeta_norm_le {τ : ℂ} (hτ : 1 < τ.re) :
    ‖logZeta τ‖ ≤ 2 * Preal τ.re := by
  have hsumm := summable_logZeta hτ
  have hbound : Summable (fun p : Nat.Primes => ‖-Complex.log (1 - ((p : ℕ) : ℂ) ^ (-τ))‖) := by
    refine Summable.of_nonneg_of_le
      (fun p : Nat.Primes => norm_nonneg (-Complex.log (1 - ((p : ℕ) : ℂ) ^ (-τ))))
      (fun p : Nat.Primes => ?_) ((summable_Preal hτ).mul_left 2)
    have hn : ‖((p : ℕ) : ℂ) ^ (-τ)‖ ≤ 1 / 2 := Complex.norm_prime_cpow_le_one_half p hτ
    have h := norm_neg_log_one_sub_le hn
    rw [norm_P_term] at h
    exact h
  calc ‖logZeta τ‖ ≤ ∑' p : Nat.Primes, ‖-Complex.log (1 - ((p : ℕ) : ℂ) ^ (-τ))‖ :=
        norm_tsum_le_tsum_norm hbound
    _ ≤ ∑' p : Nat.Primes, 2 * ((p : ℕ) : ℝ) ^ (-τ.re) := by
        refine Summable.tsum_le_tsum (fun p => ?_) hbound ((summable_Preal hτ).mul_left 2)
        have hn : ‖((p : ℕ) : ℂ) ^ (-τ)‖ ≤ 1 / 2 := Complex.norm_prime_cpow_le_one_half p hτ
        have h := norm_neg_log_one_sub_le hn
        rwa [norm_P_term] at h
    _ = 2 * Preal τ.re := by rw [tsum_mul_left, Preal]

/-- Real form of `log ζ(σ) = ∑_{k≥1} P(kσ)/k` for `σ > 1`. -/
theorem log_riemannZeta_real_eq_tsum_Preal {σ : ℝ} (hσ : 1 < σ) :
    Real.log (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, Preal ((n + 1) * σ) / (n + 1) := by
  have hσC : 1 < (σ : ℂ).re := by simpa using hσ
  -- summability of the complex series on the right
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hPreal_le : ∀ n : ℕ, Preal ((n + 1) * σ) ≤ (1 / 2) ^ n * Preal σ :=
    fun n => Preal_mul_succ_le hσ n
  have hsum_n : Summable (fun n : ℕ => P (((n : ℂ) + 1) * (σ : ℂ)) / ((n : ℂ) + 1)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => Preal σ * (1 / 2) ^ n) ?_ ?_
    · exact hgeom.mul_left (Preal σ)
    · intro n
      have harg : (((n : ℂ) + 1) * (σ : ℂ)) = (((n + 1) * σ : ℝ) : ℂ) := by push_cast; ring
      rw [harg, norm_div, norm_nat_add_one_cast]
      have hP : P ((((n + 1) * σ : ℝ) : ℂ)) = ↑(Preal ((n + 1) * σ)) := P_ofReal _
      rw [hP, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Preal_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))]
      have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc Preal ((n + 1) * σ) / ((n : ℝ) + 1)
          ≤ Preal ((n + 1) * σ) :=
            div_le_self (Preal_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n])) (by linarith)
        _ ≤ (1 / 2) ^ n * Preal σ := hPreal_le n
        _ = Preal σ * (1 / 2) ^ n := by ring
  have hre := congrArg Complex.re (logZeta_eq_tsum_P (s := (σ : ℂ)) hσC)
  rw [logZeta_ofReal hσ, Complex.ofReal_re, Complex.re_tsum hsum_n] at hre
  rw [hre]
  refine tsum_congr fun n => ?_
  have hargC : (((n : ℂ) + 1) * (σ : ℂ)) = ((((n : ℝ) + 1) * σ : ℝ) : ℂ) := by
    push_cast; ring
  have hdenC : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hargC, hdenC, P_ofReal, Complex.div_re]
  have hr : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp [Complex.normSq_apply, hr]
  field_simp


/-- Real form of the Möbius–log representation (eq. (2.11)):
`P(σ) = ∑_{k≥1} (μ(k)/k) log ζ(kσ)` for `σ > 1`. -/
theorem Preal_eq_tsum_moebius_mul_log_zeta {σ : ℝ} (hσ : 1 < σ) :
    Preal σ = ∑' k : ℕ, (ArithmeticFunction.moebius (k + 1) : ℝ) / (k + 1) *
      Real.log (riemannZeta (((k + 1) * σ : ℝ) : ℂ)).re := by
  have hσC : 1 < (σ : ℂ).re := by simpa using hσ
  have hsumm : Summable (fun k : ℕ =>
      (ArithmeticFunction.moebius (k + 1) : ℂ) / ((k : ℂ) + 1) *
        logZeta (((k : ℂ) + 1) * (σ : ℂ))) := by
    have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have hbound : Summable (fun k : ℕ => 2 * Preal σ * (1 / 2) ^ k) :=
      hgeom.mul_left (2 * Preal σ)
    refine Summable.of_norm_bounded (g := fun k : ℕ => 2 * Preal σ * (1 / 2) ^ k) hbound (fun k => ?_)
    have harg : (((k : ℂ) + 1) * (σ : ℂ)) = (((k + 1) * σ : ℝ) : ℂ) := by push_cast; ring
    have hτ : 1 < (((k + 1) * σ : ℝ) : ℂ).re := by
      simp only [Complex.ofReal_re]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [norm_mul, harg, norm_div, norm_nat_add_one_cast]
    have hμ : ‖(ArithmeticFunction.moebius (k + 1) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k + 1)
    have h1 : ‖(ArithmeticFunction.moebius (k + 1) : ℂ)‖ / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      refine le_trans hμ ?_
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have h2 : ‖logZeta (((((k : ℝ) + 1) * σ : ℝ) : ℂ))‖ ≤ 2 * Preal σ * (1 / 2) ^ k := by
      have hL := logZeta_norm_le hτ
      have hP := Preal_mul_succ_le hσ k
      calc ‖logZeta (((((k : ℝ) + 1) * σ : ℝ) : ℂ))‖
          ≤ 2 * Preal (((k : ℝ) + 1) * σ) := hL
        _ ≤ 2 * ((1 / 2) ^ k * Preal σ) := by gcongr
        _ = 2 * Preal σ * (1 / 2) ^ k := by ring
    calc ‖(ArithmeticFunction.moebius (k + 1) : ℂ)‖ / ((k : ℝ) + 1) *
          ‖logZeta (((((k : ℝ) + 1) * σ : ℝ) : ℂ))‖
        ≤ 1 * (2 * Preal σ * (1 / 2) ^ k) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = 2 * Preal σ * (1 / 2) ^ k := one_mul _
  have h := P_eq_tsum_moebius_mul_logZeta (s := (σ : ℂ)) hσC
  rw [P_ofReal] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_tsum hsumm] at hre
  rw [hre]
  refine tsum_congr fun k => ?_
  have harg : (((k : ℂ) + 1) * (σ : ℂ)) = (((k + 1) * σ : ℝ) : ℂ) := by push_cast; ring
  have hτ : 1 < (((k + 1) * σ : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog : logZeta ((((k + 1) * σ : ℝ) : ℂ)) = ↑(Real.log (riemannZeta ((((k + 1) * σ : ℝ) : ℂ))).re) :=
    logZeta_ofReal hτ
  rw [harg, hlog]
  have hdenC : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hnumC : (ArithmeticFunction.moebius (k + 1) : ℂ) =
      (((ArithmeticFunction.moebius (k + 1) : ℝ)) : ℂ) := by simp
  rw [hdenC, hnumC, ← Complex.ofReal_div, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _
