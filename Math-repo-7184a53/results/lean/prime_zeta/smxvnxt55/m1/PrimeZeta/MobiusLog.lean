/-
  The Möbius–log representation of the prime zeta function (paper eq. (2.11), `eq:mobius`):

    P(s) = ∑_{k≥1} (μ(k)/k) log ζ(ks),      log ζ(s) = ∑_{k≥1} P(ks)/k   (Re s > 1).

  On `Re s > 1` the Riemann zeta function is zero-free, so it has a holomorphic
  logarithm there.  We use the branch `logZeta s = ∑_p -log(1 - p^{-s})` given by
  the Euler product (the principal branch `Complex.log` is discontinuous where
  ζ(s) crosses the negative real axis, so it is not the right object globally).
-/
import PrimeZeta.Defs
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

open Complex Filter Topology ArithmeticFunction
open scoped Topology BigOperators

set_option maxHeartbeats 800000

namespace PrimeZeta

/-! ### The holomorphic branch of `log ζ` on `Re s > 1` -/

/-- The branch of `log ζ(s)` on `Re s > 1` defined by the Euler product:
`logZeta s = ∑_p -log(1 - p^{-s})`. -/
noncomputable def logZeta (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))

lemma summable_logZeta {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))) := by
  have hsum : Summable (fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-s)) := summable_P hs
  exact hsum.clog_one_sub.neg

/-- `exp (logZeta s) = ζ(s)` for `Re s > 1`. -/
theorem exp_logZeta {s : ℂ} (hs : 1 < s.re) : Complex.exp (logZeta s) = riemannZeta s :=
  riemannZeta_eulerProduct_exp_log hs

lemma norm_nat_add_one_cast (k : ℕ) : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
  rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring,
    Complex.norm_natCast, Nat.cast_add, Nat.cast_one]

/-! ### The identity `log ζ(s) = ∑_{k≥1} P(ks)/k` -/

lemma norm_neg_log_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z)‖ ≤ 2 * ‖z‖ := by
  have hlt : ‖z‖ < 1 := by linarith
  have hmem : 1 - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : (1 - z).re = 1 - z.re := by simp
    have hle : z.re ≤ ‖z‖ := Complex.re_le_norm z
    rw [hre]; linarith
  have hinv : -Complex.log (1 - z) = Complex.log (1 - z)⁻¹ := by
    rw [Complex.log_inv (1 - z) (Complex.slitPlane_arg_ne_pi hmem)]
  have hbound := Complex.norm_log_one_sub_inv_sub_self_le hlt
  rw [hinv]
  have hn : ‖Complex.log (1 - z)⁻¹‖ ≤ ‖Complex.log (1 - z)⁻¹ - z‖ + ‖z‖ := by
    calc ‖Complex.log (1 - z)⁻¹‖ = ‖(Complex.log (1 - z)⁻¹ - z) + z‖ := by ring_nf
      _ ≤ ‖Complex.log (1 - z)⁻¹ - z‖ + ‖z‖ := norm_add_le _ _
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have h1 : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h2 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ ^ 2 := by
    have hpos : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    calc ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖z‖ ^ 2 := by ring
  nlinarith [sq_nonneg ‖z‖]

lemma taylor_term_bound (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : ℕ) :
    r ^ (n + 1) / (n + 1) ≤ r * (1 / 2) ^ n := by
  have hpow : r ^ (n + 1) ≤ r * (1 / 2) ^ n := by
    rw [pow_succ]
    have hle : r ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ hr0 hr n
    nlinarith [pow_nonneg hr0 n]
  have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  exact (div_le_self (pow_nonneg hr0 _) hden).trans hpow

lemma summable_taylor_primeZeta {s : ℂ} (hs : 1 < s.re) :
    Summable (fun x : Nat.Primes × ℕ =>
      ((((x.1 : ℕ) : ℂ) ^ (-s)) ^ (x.2 + 1) / (x.2 + 1 : ℂ))) := by
  have hf : Summable (fun p : Nat.Primes => ‖((p : ℕ) : ℂ) ^ (-s)‖) := summable_norm_P hs
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hprod : Summable (fun x : Nat.Primes × ℕ =>
      ‖((x.1 : ℕ) : ℂ) ^ (-s)‖ * (1 / 2) ^ x.2) :=
    Summable.mul_of_nonneg (ι := Nat.Primes) (ι' := ℕ) hf hg
      (fun p => norm_nonneg _) (fun n => by positivity)
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le
    (fun x : Nat.Primes × ℕ => norm_nonneg ((((x.1 : ℕ) : ℂ) ^ (-s)) ^ (x.2 + 1) / (x.2 + 1 : ℂ)))
    (fun x : Nat.Primes × ℕ => ?_) hprod
  rcases x with ⟨p, n⟩
  dsimp only
  have hden : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  rw [norm_div, norm_pow, hden]
  have hle : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 2 := Complex.norm_prime_cpow_le_one_half p hs
  have hr0 : 0 ≤ ‖((p : ℕ) : ℂ) ^ (-s)‖ := norm_nonneg _
  exact taylor_term_bound ‖((p : ℕ) : ℂ) ^ (-s)‖ hr0 hle n

/-- `log ζ(s) = ∑_{k≥1} P(ks)/k` for `Re s > 1` (second identity of eq. (2.11)). -/
theorem logZeta_eq_tsum_P {s : ℂ} (hs : 1 < s.re) :
    logZeta s = ∑' n : ℕ, P ((n + 1) * s) / (n + 1) := by
  have hsum : Summable (Function.uncurry fun (n : ℕ) (p : Nat.Primes) =>
      ((((p : ℕ) : ℂ) ^ (-s)) ^ (n + 1) / (n + 1 : ℂ))) := by
    have h := (summable_taylor_primeZeta hs).prod_symm
    exact h
  have hstep : logZeta s =
      ∑' p : Nat.Primes, ∑' n : ℕ, ((((p : ℕ) : ℂ) ^ (-s)) ^ (n + 1) / (n + 1 : ℂ)) := by
    refine tsum_congr fun p => ?_
    have hnorm : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
      have := Complex.norm_prime_cpow_le_one_half p hs
      linarith
    exact (Complex.hasSum_taylorSeries_neg_log' (z := ((p : ℕ) : ℂ) ^ (-s)) hnorm).tsum_eq.symm
  rw [hstep, Summable.tsum_comm hsum]
  refine tsum_congr fun n => ?_
  rw [P, ← tsum_div_const]
  refine tsum_congr fun p => ?_
  congr 1
  have hcast : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast]
  have h1 : -(((n + 1 : ℕ) : ℂ) * s) = ((n + 1 : ℕ) : ℂ) * (-s) := by ring
  rw [h1, Complex.cpow_nat_mul]

/-! ### The one-variable Möbius identity -/

lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (moebius d : ℂ) = if n = 1 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℂ))]
    have h := congr_fun (congrArg DFunLike.coe (coe_moebius_mul_coe_zeta (R := ℂ))) n
    rw [ArithmeticFunction.mul_apply] at h
    have h2 : (∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℂ) * (zeta x.2 : ℂ))
        = ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℂ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x.2 ≠ 0 := by
        rw [Nat.mem_divisorsAntidiagonal] at hx
        rintro h0; rw [h0, mul_zero] at hx; exact hn hx.1.symm
      have hz : (zeta x.2 : ℂ) = 1 := by
        rw [ArithmeticFunction.zeta_apply, if_neg hx2]
        simp
      rw [hz, mul_one]
    have h3 : (∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℂ)) = (1 : ArithmeticFunction ℂ) n :=
      h2.symm.trans h
    rw [h3, ArithmeticFunction.one_apply]

/-- The bijection between the fibre of `(k,m) ↦ (k+1)(m+1)` over `n ≠ 0` and the
antidiagonal divisor pairs of `n`. -/
def fiberEquiv (n : ℕ) (hn : n ≠ 0) :
    (fun x : ℕ × ℕ => (x.1 + 1) * (x.2 + 1)) ⁻¹' {n} ≃ n.divisorsAntidiagonal where
  toFun x := ⟨(x.1.1 + 1, x.1.2 + 1), by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨x.2, hn⟩⟩
  invFun i := ⟨(i.1.1 - 1, i.1.2 - 1), by
    have hi := i.2
    rw [Nat.mem_divisorsAntidiagonal] at hi
    have h1 : i.1.1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hi; exact hn hi.1.symm
    have h2 : i.1.2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hi; exact hn hi.1.symm
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h1),
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h2), hi.1]⟩
  left_inv x := by
    ext <;> simp
  right_inv i := by
    have hi := i.2
    rw [Nat.mem_divisorsAntidiagonal] at hi
    have h1 : i.1.1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hi; exact hn hi.1.symm
    have h2 : i.1.2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hi; exact hn hi.1.symm
    ext <;> simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h1),
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h2)]

lemma tsum_tsum_succ_eq_tsum_divisors {G : Type*} [AddCommGroup G] [UniformSpace G]
    [IsUniformAddGroup G] [CompleteSpace G] [T2Space G] {g : ℕ → ℕ → G}
    (hg : Summable (fun x : ℕ × ℕ => g (x.1 + 1) (x.2 + 1))) :
    ∑' k : ℕ, ∑' m : ℕ, g (k + 1) (m + 1) =
      ∑' n : ℕ+, ∑ i ∈ (n : ℕ).divisorsAntidiagonal, g i.1 i.2 := by
  set f : ℕ × ℕ → G := fun x => g (x.1 + 1) (x.2 + 1) with hfdef
  have hf : Summable f := hg
  have hstep1 : ∑' k : ℕ, ∑' m : ℕ, g (k + 1) (m + 1) = ∑' x : ℕ × ℕ, f x := by
    rw [hfdef]
    exact (Summable.tsum_prod hf).symm
  rw [hstep1]
  have hfib := hf.hasSum.tsum_fiberwise (fun x : ℕ × ℕ => (x.1 + 1) * (x.2 + 1))
  rw [← hfib.tsum_eq]
  have h0 : (∑' x : (fun x : ℕ × ℕ => (x.1 + 1) * (x.2 + 1)) ⁻¹' {0}, f x) = 0 := by
    have hemp : IsEmpty ((fun x : ℕ × ℕ => (x.1 + 1) * (x.2 + 1)) ⁻¹' {0}) := by
      refine ⟨fun x => ?_⟩
      have hx := x.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      have : 0 < (x.1.1 + 1) * (x.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      omega
    simp
  rw [hfib.summable.tsum_eq_zero_add, h0, zero_add]
  rw [← tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ∑' x : (fun x : ℕ × ℕ => (x.1 + 1) * (x.2 + 1)) ⁻¹' {n}, f x)]
  refine tsum_congr fun N => ?_
  have hR : (∑ i ∈ (N:ℕ).divisorsAntidiagonal, g i.1 i.2) =
      ∑' i : ↥((N:ℕ).divisorsAntidiagonal), g i.1.1 i.1.2 :=
    (Finset.tsum_subtype' ((N:ℕ).divisorsAntidiagonal) (fun i : ℕ × ℕ => g i.1 i.2)).symm
  rw [hR]
  have hE := Equiv.tsum_eq (fiberEquiv (N:ℕ) N.ne_zero)
    (fun i : ↥((N:ℕ).divisorsAntidiagonal) => g i.1.1 i.1.2)
  rw [← hE]
  refine tsum_congr fun x => ?_
  rfl

lemma inner_divisor_sum (x : ℂ) (N : ℕ+) :
    ∑ i ∈ (N:ℕ).divisorsAntidiagonal,
        (moebius i.1 : ℂ) / (i.1 : ℂ) * x ^ (i.1 * i.2) / (i.2 : ℂ)
      = if N = 1 then x else 0 := by
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℂ) / (a : ℂ) * x ^ (a * b) / (b : ℂ))]
  have hterm : ∀ d ∈ (N:ℕ).divisors,
      (moebius d : ℂ) / (d : ℂ) * x ^ (d * ((N:ℕ) / d)) / (((N:ℕ) / d : ℕ) : ℂ)
      = (x ^ (N:ℕ)) / (N:ℂ) * (moebius d : ℂ) := by
    intro d hd
    have hdvd : d ∣ (N:ℕ) := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
    have hNd0 : ((N:ℕ) / d) ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (Nat.div_pos (Nat.le_of_dvd N.pos hdvd) (Nat.pos_of_ne_zero hd0))
    have hmul : (d : ℂ) * (((N:ℕ) / d : ℕ) : ℂ) = (N : ℂ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hxd : x ^ (d * ((N:ℕ) / d)) = x ^ (N:ℕ) := by rw [Nat.mul_div_cancel' hdvd]
    rw [hxd, ← hmul]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
    have hNdC : (((N:ℕ) / d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hNd0
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_moebius_divisors]
  rcases eq_or_ne N 1 with hN | hN
  · subst hN
    simp
  · rw [if_neg (by exact_mod_cast hN), if_neg hN]
    simp

/-- The one-variable Möbius inversion identity behind eq. (2.11):
`∑_{k≥1} (μ(k)/k) (-log(1 - x^k)) = x` for `‖x‖ < 1`. -/
theorem moebius_log_one_sub (x : ℂ) (hx : ‖x‖ < 1) :
    ∑' k : ℕ, (moebius (k + 1) : ℂ) / (k + 1) * (-Complex.log (1 - x ^ (k + 1))) = x := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hgeom : Summable (fun n : ℕ => ‖x‖ ^ n) := by
    refine summable_geometric_of_norm_lt_one ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx
  have hsum_bound : Summable (fun y : ℕ × ℕ => ‖x‖ ^ y.1 * ‖x‖ ^ y.2) :=
    Summable.mul_of_nonneg (ι := ℕ) (ι' := ℕ) hgeom hgeom
      (fun _ => by positivity) (fun _ => by positivity)
  -- rewrite each log as its Taylor series
  have hstep1 : ∑' k : ℕ, (moebius (k + 1) : ℂ) / (k + 1) * (-Complex.log (1 - x ^ (k + 1)))
      = ∑' k : ℕ, ∑' m : ℕ, (moebius (k + 1) : ℂ) / (k + 1 : ℂ) *
          ((x ^ (k + 1)) ^ (m + 1) / (m + 1 : ℂ)) := by
    refine tsum_congr fun k => ?_
    have hnorm : ‖x ^ (k + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ hx0 hx (Nat.succ_ne_zero k)
    exact (HasSum.mul_left ((moebius (k + 1) : ℂ) / (k + 1 : ℂ))
      (Complex.hasSum_taylorSeries_neg_log' (z := x ^ (k + 1)) hnorm)).tsum_eq.symm
  have hsum : Summable (fun y : ℕ × ℕ =>
      (moebius (y.1 + 1) : ℂ) / (y.1 + 1 : ℂ) *
        ((x ^ (y.1 + 1)) ^ (y.2 + 1) / (y.2 + 1 : ℂ))) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le
      (fun y : ℕ × ℕ => norm_nonneg ((moebius (y.1 + 1) : ℂ) / (y.1 + 1 : ℂ) *
        ((x ^ (y.1 + 1)) ^ (y.2 + 1) / (y.2 + 1 : ℂ))))
      (fun y : ℕ × ℕ => ?_) hsum_bound
    rcases y with ⟨k, m⟩
    dsimp only
    have hμ : ‖(moebius (k + 1) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n := k + 1)
    have hA : ‖(moebius (k + 1) : ℂ) / ((k : ℂ) + 1)‖ ≤ 1 := by
      rw [norm_div, norm_nat_add_one_cast, div_le_one (by positivity)]
      refine le_trans hμ ?_
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have hB : ‖(x ^ (k + 1)) ^ (m + 1) / ((m : ℂ) + 1)‖ ≤ ‖x‖ ^ k * ‖x‖ ^ m := by
      rw [norm_div, norm_pow, norm_pow, norm_nat_add_one_cast]
      have h1 : (‖x‖ ^ (k + 1)) ^ (m + 1) = ‖x‖ ^ ((k + 1) * (m + 1)) := by rw [pow_mul]
      rw [h1]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) m
        linarith
      calc ‖x‖ ^ ((k + 1) * (m + 1)) / ((m : ℝ) + 1)
          ≤ ‖x‖ ^ ((k + 1) * (m + 1)) := div_le_self (by positivity) hm1
        _ ≤ ‖x‖ ^ (k + m) := pow_le_pow_of_le_one (norm_nonneg x) (le_of_lt hx) (by nlinarith)
        _ = ‖x‖ ^ k * ‖x‖ ^ m := by rw [pow_add]
    calc ‖(moebius (k + 1) : ℂ) / ((k : ℂ) + 1) *
          ((x ^ (k + 1)) ^ (m + 1) / ((m : ℂ) + 1))‖
        = ‖(moebius (k + 1) : ℂ) / ((k : ℂ) + 1)‖ *
          ‖(x ^ (k + 1)) ^ (m + 1) / ((m : ℂ) + 1)‖ := norm_mul _ _
      _ ≤ 1 * (‖x‖ ^ k * ‖x‖ ^ m) := by gcongr
      _ = ‖x‖ ^ k * ‖x‖ ^ m := one_mul _
  let g : ℕ → ℕ → ℂ := fun a b => (moebius a : ℂ) / (a : ℂ) * x ^ (a * b) / (b : ℂ)
  have hsum' : Summable (fun y : ℕ × ℕ => g (y.1 + 1) (y.2 + 1)) := by
    refine hsum.congr fun y => ?_
    rcases y with ⟨k, m⟩
    dsimp only [g]
    push_cast
    rw [pow_mul]
    ring
  have hG : (fun (k m : ℕ) => (moebius (k + 1) : ℂ) / ((k : ℂ) + 1) *
      ((x ^ (k + 1)) ^ (m + 1) / ((m : ℂ) + 1))) = fun k m : ℕ => g (k + 1) (m + 1) := by
    funext k m
    dsimp only [g]
    rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by simp,
      show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by simp, pow_mul]
    ring
  have hGoal : (∑' k : ℕ, ∑' m : ℕ, (moebius (k + 1) : ℂ) / ((k : ℂ) + 1) *
      ((x ^ (k + 1)) ^ (m + 1) / ((m : ℂ) + 1))) =
      ∑' k : ℕ, ∑' m : ℕ, g (k + 1) (m + 1) :=
    tsum_congr fun k => tsum_congr fun m => congrFun (congrFun hG k) m
  rw [hstep1, hGoal]
  rw [tsum_tsum_succ_eq_tsum_divisors hsum']
  have hinner : ∀ N : ℕ+,
      (∑ i ∈ (N:ℕ).divisorsAntidiagonal, g i.1 i.2) = if N = 1 then x else 0 := by
    intro N
    exact inner_divisor_sum x N
  simp_rw [hinner]
  rw [tsum_eq_single (1 : ℕ+) (fun N hN => if_neg hN)]
  simp

/-! ### The Möbius–log representation of `P` -/

/-- **Paper eq. (2.11)**: `P(s) = ∑_{k≥1} (μ(k)/k) log ζ(ks)` for `Re s > 1`
(with `log ζ` the holomorphic branch `logZeta`). -/
theorem P_eq_tsum_moebius_mul_logZeta {s : ℂ} (hs : 1 < s.re) :
    P s = ∑' k : ℕ, (moebius (k + 1) : ℂ) / (k + 1) * logZeta ((k + 1) * s) := by
  -- summability over `(p, k)` of the double series
  have hsum_outer : Summable (fun y : Nat.Primes × ℕ =>
      (moebius (y.2 + 1) : ℂ) / (y.2 + 1 : ℂ) *
        (-Complex.log (1 - ((((y.1 : ℕ) : ℂ) ^ (-s)) ^ (y.2 + 1))))) := by
    have hf : Summable (fun p : Nat.Primes => ‖((p : ℕ) : ℂ) ^ (-s)‖) := summable_norm_P hs
    have hg : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have hprod : Summable (fun y : Nat.Primes × ℕ =>
        ‖((y.1 : ℕ) : ℂ) ^ (-s)‖ * (1 / 2) ^ y.2) :=
      Summable.mul_of_nonneg (ι := Nat.Primes) (ι' := ℕ) hf hg
        (fun p => norm_nonneg _) (fun k => by positivity)
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le
      (fun y : Nat.Primes × ℕ => norm_nonneg ((moebius (y.2 + 1) : ℂ) / (y.2 + 1 : ℂ) *
        (-Complex.log (1 - ((((y.1 : ℕ) : ℂ) ^ (-s)) ^ (y.2 + 1))))))
      (fun y : Nat.Primes × ℕ => ?_) (hprod.mul_left 2)
    rcases y with ⟨p, k⟩
    dsimp only
    have hnorm : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 2 := Complex.norm_prime_cpow_le_one_half p hs
    have hμ : ‖(moebius (k + 1) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n := k + 1)
    have hpow : ‖(((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1)‖ ≤ 1 / 2 := by
      rw [norm_pow]
      calc ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ (k + 1) ≤ (1 / 2) ^ (k + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm _
        _ ≤ 1 / 2 := by
            rw [pow_succ]
            have hk1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            nlinarith
    have hlog := norm_neg_log_one_sub_le (z := (((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1)) hpow
    have hA : ‖(moebius (k + 1) : ℂ) / ((k : ℂ) + 1)‖ ≤ 1 := by
      rw [norm_div, norm_nat_add_one_cast, div_le_one (by positivity)]
      refine le_trans hμ ?_
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have hB : ‖-Complex.log (1 - ((((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1)))‖ ≤
        2 * (‖((p : ℕ) : ℂ) ^ (-s)‖ * (1 / 2) ^ k) := by
      have h2 : ‖(((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1)‖ =
          ‖((p : ℕ) : ℂ) ^ (-s)‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ k := by
        rw [norm_pow, pow_succ, mul_comm]
      have hk : ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ k ≤ (1 / 2) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm k
      calc ‖-Complex.log (1 - ((((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1)))‖
          ≤ 2 * ‖(((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1)‖ := hlog
        _ = 2 * (‖((p : ℕ) : ℂ) ^ (-s)‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ k) := by rw [h2]
        _ ≤ 2 * (‖((p : ℕ) : ℂ) ^ (-s)‖ * (1 / 2) ^ k) := by
            gcongr
    calc ‖(moebius (k + 1) : ℂ) / ((k : ℂ) + 1) *
          (-Complex.log (1 - ((((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1))))‖
        = ‖(moebius (k + 1) : ℂ) / ((k : ℂ) + 1)‖ *
          ‖-Complex.log (1 - ((((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1)))‖ := norm_mul _ _
      _ ≤ 1 * (2 * (‖((p : ℕ) : ℂ) ^ (-s)‖ * (1 / 2) ^ k)) := by gcongr
      _ = 2 * (‖((p : ℕ) : ℂ) ^ (-s)‖ * (1 / 2) ^ k) := one_mul _
  have hlog : ∀ k : ℕ, logZeta ((k + 1) * s) =
      ∑' p : Nat.Primes, -Complex.log (1 - ((((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1))) := by
    intro k
    refine tsum_congr fun p => ?_
    congr 1
    have hcast : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast]
    rw [show -(((k + 1 : ℕ) : ℂ) * s) = ((k + 1 : ℕ) : ℂ) * (-s) by ring,
      Complex.cpow_nat_mul]
  have hrhs : (∑' k : ℕ, (moebius (k + 1) : ℂ) / (k + 1) * logZeta ((k + 1) * s)) =
      ∑' k : ℕ, ∑' p : Nat.Primes, (moebius (k + 1) : ℂ) / (k + 1 : ℂ) *
        (-Complex.log (1 - ((((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1)))) := by
    refine tsum_congr fun k => ?_
    rw [hlog k, ← tsum_mul_left]
  rw [hrhs]
  rw [Summable.tsum_comm hsum_outer]
  rw [P]
  refine tsum_congr fun p => ?_
  have hx : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    have := Complex.norm_prime_cpow_le_one_half p hs
    linarith
  exact (moebius_log_one_sub (((p : ℕ) : ℂ) ^ (-s)) hx).symm

end PrimeZeta
