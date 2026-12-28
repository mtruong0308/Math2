import Mathlib
import WeilEFBase
import ZetaBehav
import BCStep

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace GoodHeight

set_option maxHeartbeats 1000000

/-- A height `T` is `η`-good if every nontrivial zero has ordinate at distance at least
`η` from `T`. -/
def GoodHeight (η T : ℝ) : Prop :=
  ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → η ≤ abs (T - abs ρ.im)

lemma ζ_ne_zero_of_goodHeight {η T : ℝ} (hT : 2 ≤ T) (hη0 : 0 < η) (hηT : η < T)
    (hgood : GoodHeight η T) {z : ℂ} (hz : |z.im - T| < η) : riemannZeta z ≠ 0 := by
  intro hζ
  by_cases hzeq1 : z = 1
  · rw [hzeq1] at hζ
    exact riemannZeta_one_ne_zero hζ
  by_cases htriv : ∃ n : ℕ, z = -2 * (n + 1)
  · obtain ⟨n, rfl⟩ := htriv
    have him : ((-2 : ℂ) * ((n : ℂ) + 1)).im = 0 := by simp
    rw [him, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < T)] at hz
    linarith
  · have hnt : WeilEF.NontrivialZero z :=
      ⟨mem_riemannZetaZeros.mpr hζ, hzeq1, htriv⟩
    have hdist := hgood z hnt
    have him_pos : 0 < z.im := by
      have h := abs_lt.mp hz
      linarith
    have habs : |z.im| = z.im := abs_of_pos him_pos
    have hdist' : abs (T - abs z.im) < η := by
      rw [habs, abs_sub_comm]
      exact hz
    linarith


/-- Uniform exponential bound for `ζ` on a horizontal band at height `T ≥ 16` and in the
vertical strip `0 ≤ Re ≤ 3`. -/
lemma zeta_upper_band :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (T : ℝ) (z : ℂ), 16 ≤ T → |z.im - T| ≤ 1 →
      0 ≤ z.re → z.re ≤ 3 →
      ‖riemannZeta z‖ ≤ Real.exp (Cz * (T + 7) * Real.log (T + 7)) := by
  obtain ⟨Cz, hCzpos, hCz⟩ := zeta_upper_exp 3 (by norm_num)
  refine ⟨Cz, hCzpos, fun T z hT hband hre0 hre3 => ?_⟩
  have hband' : |z.im - T| ≤ 1 := hband
  have him_low : T - 1 ≤ z.im := by
    have := (abs_le.mp hband').1
    linarith
  have him_high : z.im ≤ T + 1 := by
    have := (abs_le.mp hband').2
    linarith
  have him_abs_ge : (1:ℝ) ≤ |z.im| := by
    have hpos : 0 < z.im := by linarith
    rw [abs_of_pos hpos]
    linarith
  have hzmem : 1 ≤ |z.im| := him_abs_ge
  have hbound := hCz z hre0 hre3 hzmem
  -- bound the size factor
  have hnorm_le : ‖z‖ ≤ |z.re| + |z.im| := by
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
  have hreabs : |z.re| ≤ 3 := by
    rw [abs_of_nonneg hre0]; exact hre3
  have himabs : |z.im| ≤ T + 1 := by
    rw [abs_of_pos (by linarith : 0 < z.im)]
    exact him_high
  have hsize : ‖z‖ + 3 ≤ T + 7 := by
    linarith [hnorm_le, hreabs, himabs]
  have hlog_le : Real.log (‖z‖ + 3) ≤ Real.log (T + 7) := by
    apply Real.log_le_log (by positivity)
    exact hsize
  have hR3 : (0:ℝ) ≤ ‖z‖ + 3 := by positivity
  have hT7 : (0:ℝ) ≤ T + 7 := by linarith
  have hmul : Cz * (‖z‖ + 3) * Real.log (‖z‖ + 3) ≤ Cz * (T + 7) * Real.log (T + 7) := by
    have h1 : Cz * (‖z‖ + 3) ≤ Cz * (T + 7) := by
      apply mul_le_mul_of_nonneg_left hsize hCzpos.le
    exact mul_le_mul h1 hlog_le (Real.log_nonneg (by nlinarith [norm_nonneg z]))
      (by positivity)
  calc ‖riemannZeta z‖ ≤ Real.exp (Cz * (‖z‖ + 3) * Real.log (‖z‖ + 3)) := hbound
    _ ≤ Real.exp (Cz * (T + 7) * Real.log (T + 7)) := Real.exp_le_exp.mpr hmul


/-- The upper bound constant produced by the recurrence of the propagation argument. -/
noncomputable def Nsol (N0 M : ℝ) (j : ℕ) : ℝ :=
  (3 : ℝ) ^ j * (N0 + M + 1) - (M + 1)

lemma Nsol_zero (N0 M : ℝ) : Nsol N0 M 0 = N0 := by simp [Nsol]

lemma Nsol_succ (N0 M : ℝ) (j : ℕ) :
    Nsol N0 M (j + 1) = 3 * Nsol N0 M j + 2 * M + 2 := by
  simp only [Nsol, pow_succ]
  ring

lemma Nsol_nonneg {N0 M : ℝ} (hN0 : 0 ≤ N0) (hM : 0 ≤ M) (j : ℕ) : 0 ≤ Nsol N0 M j := by
  induction j with
  | zero => simpa [Nsol_zero] using hN0
  | succ j ih =>
      rw [Nsol_succ]
      nlinarith

/-- The propagation grid point at height `T` and index `j`. -/
noncomputable def chainPoint (T η : ℝ) (j : ℕ) : ℂ :=
  ((2 - (j : ℝ) * (η / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I

/-- Iterated Borel–Carathéodory propagation along the horizontal segment from `2 + iT`
to `1/2 + iT`. -/
lemma chain_lower
    {T η M N0 : ℝ} (hT : 16 ≤ T) (hη0 : 0 < η) (hηle : η ≤ 1 / 8)
    (hgood : GoodHeight η T)
    (hupper : ∀ z : ℂ, |z.im - T| < η → 0 ≤ z.re → z.re ≤ 3 → ‖riemannZeta z‖ ≤ Real.exp M)
    (hMnn : 0 ≤ M) (hN0nn : 0 ≤ N0)
    (hζ0 : Real.exp (-N0) ≤ ‖riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)‖) :
    ∀ k : ℕ, (1 / 2 : ℝ) - η / 2 ≤ 2 - (k : ℝ) * (η / 2) →
      ∀ j : ℕ, j ≤ k →
        Real.exp (-(Nsol N0 M j)) ≤ ‖riemannZeta (chainPoint T η j)‖ := by
  intro k hk j hj
  induction j with
  | zero =>
      have h0 : chainPoint T η 0 = (2 : ℂ) + (T : ℂ) * Complex.I := by
        simp [chainPoint]
      rw [h0, Nsol_zero]
      exact hζ0
  | succ j ih =>
      have hj' : j ≤ k := by omega
      have hprev := ih hj'
      -- geometry of the ball around the current grid point
      have hRe_j_ge : (7 / 16 : ℝ) ≤ 2 - (j : ℝ) * (η / 2) := by
        have hjk : (j : ℝ) ≤ k := by exact_mod_cast hj'
        have hkη : (k : ℝ) * (η / 2) ≤ 2 - ((1 / 2 : ℝ) - η / 2) := by linarith
        nlinarith [hη0, hηle, hjk]
      have hRe_j_le : 2 - (j : ℝ) * (η / 2) ≤ 2 := by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith [hη0]
      have hcenter_im : (chainPoint T η j).im = T := by simp [chainPoint]
      have hcenter_re : (chainPoint T η j).re = 2 - (j : ℝ) * (η / 2) := by simp [chainPoint]
      have hball_props : ∀ z ∈ Metric.ball (chainPoint T η j) η,
          |z.im - T| < η ∧ 0 ≤ z.re ∧ z.re ≤ 3 ∧ z ≠ 1 ∧ riemannZeta z ≠ 0 := by
        intro z hz
        have hdist : dist z (chainPoint T η j) < η := Metric.mem_ball.mp hz
        rw [dist_eq_norm] at hdist
        have hre_close : |z.re - (2 - (j : ℝ) * (η / 2))| < η := by
          have h1 : |(z - chainPoint T η j).re| ≤ ‖z - chainPoint T η j‖ :=
            Complex.abs_re_le_norm _
          have h2 : (z - chainPoint T η j).re = z.re - (2 - (j : ℝ) * (η / 2)) := by
            simp [chainPoint]
          rw [h2] at h1
          linarith
        have him_close : |z.im - T| < η := by
          have h1 : |(z - chainPoint T η j).im| ≤ ‖z - chainPoint T η j‖ :=
            Complex.abs_im_le_norm _
          have h2 : (z - chainPoint T η j).im = z.im - T := by simp [chainPoint]
          rw [h2] at h1
          linarith
        have hre0 : 0 ≤ z.re := by
          have := (abs_lt.mp hre_close).1
          linarith
        have hre3 : z.re ≤ 3 := by
          have := (abs_lt.mp hre_close).2
          nlinarith [hηle, hRe_j_le]
        have hne1 : z ≠ 1 := by
          intro h
          have him : z.im = 0 := by rw [h]; simp
          have hlt := (abs_lt.mp him_close).1
          linarith [hT]
        have hne : riemannZeta z ≠ 0 :=
          ζ_ne_zero_of_goodHeight (by linarith) hη0 (by linarith) hgood him_close
        exact ⟨him_close, hre0, hre3, hne1, hne⟩
      have hno1 : ∀ z ∈ Metric.ball (chainPoint T η j) η, z ≠ 1 :=
        fun z hz => (hball_props z hz).2.2.2.1
      have hζne : ∀ z ∈ Metric.ball (chainPoint T η j) η, riemannZeta z ≠ 0 :=
        fun z hz => (hball_props z hz).2.2.2.2
      have hup : ∀ z ∈ Metric.ball (chainPoint T η j) η, ‖riemannZeta z‖ ≤ Real.exp M := by
        intro z hz
        obtain ⟨him, hre0, hre3, _⟩ := hball_props z hz
        exact hupper z him hre0 hre3
      have hNnn : 0 ≤ Nsol N0 M j := Nsol_nonneg hN0nn hMnn j
      have hstep := bc_step (z0 := chainPoint T η j) (R := η) (M := M) (N := Nsol N0 M j)
        hη0 hMnn hNnn hno1 hζne hup hprev
      -- the next grid point lies in the closed half-ball
      have hmem : chainPoint T η (j + 1) ∈ Metric.closedBall (chainPoint T η j) (η / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : chainPoint T η (j + 1) - chainPoint T η j = -((η / 2 : ℝ) : ℂ) := by
          simp only [chainPoint]
          push_cast
          ring
        rw [hdiff, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < η / 2)]
      have hnew := hstep.1 (chainPoint T η (j + 1)) hmem
      have hexp_eq : -(3 * Nsol N0 M j + 2 * M + 2) = -Nsol N0 M (j + 1) := by
        rw [Nsol_succ]
      rwa [hexp_eq] at hnew


/-- On the half-plane `Re s ≥ 2`, `ζ'/ζ` is uniformly bounded by the absolutely convergent
von Mangoldt series. -/
lemma exists_logDeriv_bound_ge_two :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ s.re → ‖logDeriv riemannZeta s‖ ≤ C := by
  set fΛ : ℕ → ℂ := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) with hfΛ
  have hsum0 : LSeriesSummable fΛ (2 : ℂ) := by
    apply ArithmeticFunction.LSeriesSummable_vonMangoldt
    norm_num
  let C : ℝ := ∑' n : ℕ, ‖LSeries.term fΛ (2 : ℂ) n‖
  have hCnn : 0 ≤ C := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨C + 1, by positivity, fun s hs => ?_⟩
  have hs1 : 1 < s.re := by linarith
  have hsums : LSeriesSummable fΛ s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  have hneg : -logDeriv riemannZeta s = ∑' n : ℕ, LSeries.term fΛ s n :=
    WeilMP.neg_logDeriv_eq_tsum hs1
  have hnorm : ‖logDeriv riemannZeta s‖ = ‖∑' n : ℕ, LSeries.term fΛ s n‖ := by
    rw [← hneg, norm_neg]
  rw [hnorm]
  have hle : ‖∑' n : ℕ, LSeries.term fΛ s n‖ ≤ C := by
    refine (norm_tsum_le_tsum_norm hsums.norm).trans ?_
    refine Summable.tsum_le_tsum (f := fun n : ℕ => ‖LSeries.term fΛ s n‖)
      (g := fun n : ℕ => ‖LSeries.term fΛ (2 : ℂ) n‖) (fun n => ?_)
      (by simpa using hsums.norm) (by simpa using hsum0.norm)
    exact LSeries.norm_term_le_of_re_le_re fΛ hs n
  linarith


/-- On a good-height band, any ball of radius `η` around a point of the vertical segment
`Re ∈ [1/2,2]`, `Im = T` avoids `1` and the zeros of `ζ`. -/
lemma band_ball_props {T η : ℝ} (hT : 16 ≤ T) (hη0 : 0 < η) (hηle : η ≤ 1 / 8)
    (hgood : GoodHeight η T) {w : ℂ} (hwre0 : 1 / 2 - η / 2 ≤ w.re) (hwre1 : w.re ≤ 2)
    (hwim : w.im = T) :
    ∀ z ∈ Metric.ball w η,
      |z.im - T| < η ∧ 0 ≤ z.re ∧ z.re ≤ 3 ∧ z ≠ 1 ∧ riemannZeta z ≠ 0 := by
  intro z hz
  have hdist : dist z w < η := Metric.mem_ball.mp hz
  rw [dist_eq_norm] at hdist
  have hre_close : |z.re - w.re| < η := by
    have h := Complex.abs_re_le_norm (z - w)
    have h2 : (z - w).re = z.re - w.re := by simp
    rw [h2] at h
    linarith
  have him_close : |z.im - T| < η := by
    have h := Complex.abs_im_le_norm (z - w)
    have h2 : (z - w).im = z.im - T := by simp [hwim]
    rw [h2] at h
    linarith
  have hre0 : 0 ≤ z.re := by
    have := (abs_lt.mp hre_close).1
    linarith [hwre0, hηle]
  have hre3 : z.re ≤ 3 := by
    have := (abs_lt.mp hre_close).2
    linarith [hwre1, hηle]
  have hne1 : z ≠ 1 := by
    intro h
    have him : z.im = 0 := by rw [h]; simp
    have h1 := (abs_lt.mp him_close).1
    rw [him] at h1
    linarith [hT]
  have hne : riemannZeta z ≠ 0 :=
    ζ_ne_zero_of_goodHeight (by linarith) hη0 (by linarith) hgood him_close
  exact ⟨him_close, hre0, hre3, hne1, hne⟩


/-- **Polynomial bound for `ζ'/ζ` at good heights** on the strip `1/2 ≤ Re s ≤ 2`. -/
lemma logDeriv_bound_strip {γ : ℝ} (hγ0 : 0 < γ) (hγle : γ ≤ 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 16 ≤ T →
      GoodHeight (γ / Real.log (T + 2)) T →
      ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A := by
  obtain ⟨Cz, hCzpos, hCz⟩ := zeta_upper_band
  let c0 : ℝ := 2 - Real.pi ^ 2 / 6
  have hc0pos : 0 < c0 := by
    have h := Real.pi_lt_d2
    have h2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    dsimp [c0]; norm_num at h2 ⊢; linarith
  have hc0le1 : c0 ≤ 1 := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2 : 9 < Real.pi ^ 2 := by nlinarith
    dsimp [c0]; norm_num at h2 ⊢; linarith
  let N0 : ℝ := -Real.log c0
  have hN0nn : 0 ≤ N0 := by
    dsimp [N0]
    rw [neg_nonneg]
    exact Real.log_nonpos hc0pos.le hc0le1
  have hexpN0 : Real.exp (-N0) = c0 := by
    dsimp [N0]; rw [neg_neg, Real.exp_log hc0pos]
  let A : ℝ := 14 / γ + 4
  let K1 : ℝ := 4 * Cz + 9 * (N0 + 1 + 4 * Cz) + 1
  have hK1pos : 0 < K1 := by
    have h1 : 0 ≤ N0 := hN0nn
    dsimp [K1]; positivity
  let C : ℝ := (4 * K1 / γ) * (2 : ℝ) ^ A
  have hCpos : 0 < C := by
    have hApos : 0 < A := by dsimp [A]; positivity
    have h2A : 0 < (2 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) _
    dsimp [C]; positivity
  have hAnn : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C, hCpos, A, hAnn, fun T hT hgood σ hσ0 hσ2 => ?_⟩
  have hT2pos : 0 < T + 2 := by linarith
  have hlogpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  let η : ℝ := γ / Real.log (T + 2)
  have hηpos : 0 < η := div_pos hγ0 hlogpos
  have hlog_ge2 : 2 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le hT2pos]
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 : Real.exp 2 ≤ 9 := by
      nlinarith [h1, Real.exp_one_lt_three, Real.exp_pos 1]
    linarith
  have hηle : η ≤ 1 / 8 := by
    dsimp [η]
    rw [div_le_iff₀ hlogpos]
    nlinarith [hγle, hlog_ge2, hγ0]
  let M : ℝ := Cz * (T + 7) * Real.log (T + 7)
  have hMnn : 0 ≤ M := by
    have : 0 < Real.log (T + 7) := Real.log_pos (by linarith)
    dsimp [M]; positivity
  have hup : ∀ z : ℂ, |z.im - T| < η → 0 ≤ z.re → z.re ≤ 3 → ‖riemannZeta z‖ ≤ Real.exp M := by
    intro z hz hre0 hre3
    have hband : |z.im - T| ≤ 1 := le_of_lt (lt_of_lt_of_le hz (by linarith [hηle]))
    exact hCz T z (by linarith) hband hre0 hre3
  have hζ0 : Real.exp (-N0) ≤ ‖riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)‖ := by
    rw [hexpN0]
    simpa [c0] using zeta_at_two_lower_aux T
  let δ : ℝ := η / 2
  have hδpos : 0 < δ := by positivity
  let k : ℕ := Nat.ceil ((2 - σ) / δ)
  have hk_ge : 2 - σ ≤ (k : ℝ) * δ := by
    have := (div_le_iff₀ hδpos).mp (Nat.le_ceil ((2 - σ) / δ))
    simpa [mul_comm] using this
  have hk_lt : (k : ℝ) * δ < 2 - σ + δ := by
    have hx : 0 ≤ (2 - σ) / δ := div_nonneg (by linarith) hδpos.le
    have h := Nat.ceil_lt_add_one hx
    have := mul_lt_mul_of_pos_right h hδpos
    rw [add_mul, div_mul_cancel₀ _ hδpos.ne', one_mul] at this
    linarith
  have hkη : (1 / 2 : ℝ) - η / 2 ≤ 2 - (k : ℝ) * (η / 2) := by
    have : (1 / 2 : ℝ) - δ ≤ 2 - (k : ℝ) * δ := by linarith
    simpa [δ] using this
  have hk_le : (k : ℝ) ≤ 6 * Real.log (T + 2) / γ + 1 := by
    have hx_nonneg : 0 ≤ (2 - σ) / δ := div_nonneg (by linarith) hδpos.le
    have hk_def : (k : ℝ) = (Nat.ceil ((2 - σ) / δ) : ℝ) := by simp [k]
    have hceil0 : (k : ℝ) < (2 - σ) / δ + 1 := by
      rw [hk_def]
      exact Nat.ceil_lt_add_one hx_nonneg
    have hδ_eq : δ = γ / (2 * Real.log (T + 2)) := by
      dsimp [δ, η]; field_simp [ne_of_gt hlogpos]
    have hx_eq : (2 - σ) / δ = 2 * (2 - σ) * Real.log (T + 2) / γ := by
      rw [hδ_eq]; field_simp [hγ0.ne', ne_of_gt hlogpos]
    rw [hx_eq] at hceil0
    have hnum : 2 * (2 - σ) ≤ 3 := by linarith
    have hfrac : 2 * (2 - σ) * Real.log (T + 2) / γ ≤ 3 * Real.log (T + 2) / γ := by
      apply div_le_div_of_nonneg_right _ hγ0.le
      nlinarith [hlogpos]
    have h3 : 3 * Real.log (T + 2) / γ ≤ 6 * Real.log (T + 2) / γ := by
      apply div_le_div_of_nonneg_right _ hγ0.le
      nlinarith [hlogpos]
    exact le_of_lt (lt_of_lt_of_le hceil0 (add_le_add_left (le_trans hfrac h3) 1))
  have h3k : (3 : ℝ) ^ k ≤ (T + 2) ^ (14 / γ) := by
    have hlog3_le2 : Real.log 3 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 3)]
      have := Real.add_one_le_exp (2 : ℝ)
      norm_num at this
      linarith
    have hLdiv : 1 ≤ Real.log (T + 2) / γ := by
      rw [le_div_iff₀ hγ0]
      linarith [hlog_ge2, hγle]
    have hk_le' : (k : ℝ) ≤ 7 * Real.log (T + 2) / γ := by
      have h1 : 1 ≤ Real.log (T + 2) / γ := hLdiv
      have h2 : (6 * Real.log (T + 2) / γ + 1) ≤ 7 * Real.log (T + 2) / γ := by
        have h3 : 6 * Real.log (T + 2) / γ = 6 * (Real.log (T + 2) / γ) := by ring
        have h4 : 7 * Real.log (T + 2) / γ = 7 * (Real.log (T + 2) / γ) := by ring
        rw [h3, h4]
        linarith
      linarith [hk_le, h2]
    have hlog3nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hE : k * Real.log 3 ≤ 14 / γ * Real.log (T + 2) := by
      have hmul := mul_le_mul_of_nonneg_right hk_le' hlog3nn
      have hRdiv : 0 ≤ Real.log (T + 2) / γ := le_trans zero_le_one hLdiv
      have hstep : 7 * Real.log (T + 2) / γ * Real.log 3 ≤
          7 * Real.log (T + 2) / γ * 2 := by
        apply mul_le_mul_of_nonneg_left hlog3_le2 (by positivity)
      calc k * Real.log 3 ≤ 7 * Real.log (T + 2) / γ * Real.log 3 := hmul
        _ ≤ 7 * Real.log (T + 2) / γ * 2 := hstep
        _ = 14 / γ * Real.log (T + 2) := by
            field_simp [hγ0.ne']
            norm_num
    have hpow_eq : (3 : ℝ) ^ k = Real.exp (k * Real.log 3) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    calc (3 : ℝ) ^ k = Real.exp (k * Real.log 3) := hpow_eq
      _ ≤ Real.exp (14 / γ * Real.log (T + 2)) := Real.exp_le_exp.mpr hE
      _ = (T + 2) ^ (14 / γ) := by
          rw [Real.rpow_def_of_pos hT2pos]; congr 1; ring
  have hchain := chain_lower (T := T) (η := η) (M := M) (N0 := N0)
    hT hηpos hηle hgood hup hMnn hN0nn hζ0 k hkη k le_rfl
  let s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
  have hs_im : s.im = T := by simp [s]
  have hs_re : s.re = σ := by simp [s]
  have hmem_target : s ∈ Metric.closedBall (chainPoint T η k) (η / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : s - chainPoint T η k = ((σ - (2 - (k : ℝ) * (η / 2)) : ℝ) : ℂ) := by
      simp only [s, chainPoint]
      push_cast
      ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hkg := hk_ge
    have hkl := hk_lt
    dsimp [δ] at hkg hkl
    constructor <;> linarith
  have hcenter_re_ge : 1 / 2 - η / 2 ≤ (chainPoint T η k).re := by
    have : (chainPoint T η k).re = 2 - (k : ℝ) * (η / 2) := by simp [chainPoint]
    rw [this]; exact hkη
  have hcenter_re_le : (chainPoint T η k).re ≤ 2 := by
    have : (chainPoint T η k).re = 2 - (k : ℝ) * (η / 2) := by simp [chainPoint]
    rw [this]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [hηpos]
  have hcenter_im : (chainPoint T η k).im = T := by simp [chainPoint]
  have hprops_center := band_ball_props hT hηpos hηle hgood hcenter_re_ge hcenter_re_le hcenter_im
  have hstep1 := bc_step (z0 := chainPoint T η k) (R := η) (M := M) (N := Nsol N0 M k)
    hηpos hMnn (Nsol_nonneg hN0nn hMnn k)
    (fun z hz => (hprops_center z hz).2.2.2.1)
    (fun z hz => (hprops_center z hz).2.2.2.2)
    (fun z hz => hup z (hprops_center z hz).1 (hprops_center z hz).2.1 (hprops_center z hz).2.2.1)
    hchain
  have hlow_s : Real.exp (-Nsol N0 M (k + 1)) ≤ ‖riemannZeta s‖ := by
    have h := hstep1.1 s hmem_target
    have heq : 3 * Nsol N0 M k + 2 * M + 2 = Nsol N0 M (k + 1) := (Nsol_succ N0 M k).symm
    rwa [heq] at h
  have hs_re_ge : 1 / 2 - η / 2 ≤ s.re := by rw [hs_re]; linarith [hηpos]
  have hs_re_le : s.re ≤ 2 := by rw [hs_re]; exact hσ2
  have hprops_s := band_ball_props hT hηpos hηle hgood hs_re_ge hs_re_le hs_im
  have hstep2 := bc_step (z0 := s) (R := η) (M := M) (N := Nsol N0 M (k + 1))
    hηpos hMnn (Nsol_nonneg hN0nn hMnn (k + 1))
    (fun z hz => (hprops_s z hz).2.2.2.1)
    (fun z hz => (hprops_s z hz).2.2.2.2)
    (fun z hz => hup z (hprops_s z hz).1 (hprops_s z hz).2.1 (hprops_s z hz).2.2.1)
    hlow_s
  have hderiv : ‖logDeriv riemannZeta s‖ ≤ 4 * (M + Nsol N0 M (k + 1) + 1) / η := hstep2.2
  -- final comparison with C * T^A
  have hT1 : (1 : ℝ) ≤ T + 2 := by linarith
  have hNsol_le : Nsol N0 M (k + 1) ≤ 3 ^ (k + 1) * (N0 + M + 1) := by
    dsimp [Nsol]
    have h1 : 0 ≤ M + 1 := by linarith
    linarith
  have hM_le : M ≤ 4 * Cz * (T + 2) ^ 2 := by
    have h1 : T + 7 ≤ 2 * (T + 2) := by linarith
    have h2 : Real.log (T + 7) ≤ 2 * (T + 2) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < T + 7)
      linarith
    have h3 : Real.log (T + 7) ≤ 2 * (T + 2) := h2
    have h4 : (T + 2) ^ 2 = (T + 2) * (T + 2) := by ring
    dsimp [M]
    calc Cz * (T + 7) * Real.log (T + 7) ≤ Cz * (2 * (T + 2)) * (2 * (T + 2)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left h1 hCzpos.le
          · exact h2
          · exact le_of_lt (by
              have : 0 < Real.log (T + 7) := Real.log_pos (by linarith); exact this)
          · positivity
      _ = 4 * Cz * ((T + 2) * (T + 2)) := by ring
      _ = 4 * Cz * (T + 2) ^ 2 := by rw [sq]
  have h3kp1 : (3 : ℝ) ^ (k + 1) ≤ 3 * (T + 2) ^ (14 / γ) := by
    rw [pow_succ]
    calc (3 : ℝ) ^ k * 3 ≤ (T + 2) ^ (14 / γ) * 3 := by
          apply mul_le_mul_of_nonneg_right h3k (by norm_num)
      _ = 3 * (T + 2) ^ (14 / γ) := by ring
  have hpow2 : (T + 2) ^ (14 / γ + 2) = (T + 2) ^ (14 / γ) * (T + 2) ^ 2 := by
    rw [Real.rpow_add hT2pos]
    norm_num
  have hNsol_bound : Nsol N0 M (k + 1) ≤ 3 * (N0 + 1 + 4 * Cz) * (T + 2) ^ (14 / γ + 2) := by
    have hA_nonneg : 0 ≤ (T + 2) ^ (14 / γ) := Real.rpow_nonneg hT2pos.le _
    have h2_nonneg : 0 ≤ (T + 2) ^ 2 := by positivity
    have hN0M : N0 + M + 1 ≤ (N0 + 1 + 4 * Cz) * (T + 2) ^ 2 := by
      have : M ≤ 4 * Cz * (T + 2) ^ 2 := hM_le
      have : (N0 + 1 + 4 * Cz) * (T + 2) ^ 2 = (N0 + 1) * (T + 2) ^ 2 + 4 * Cz * (T + 2) ^ 2 := by ring
      have hsq1 : (1 : ℝ) ≤ (T + 2) ^ 2 := by
        have : (1 : ℝ) ≤ (T + 2) := by linarith
        nlinarith
      nlinarith [hN0nn, hM_le, hsq1, sq_nonneg (T + 2)]
    calc Nsol N0 M (k + 1) ≤ 3 ^ (k + 1) * (N0 + M + 1) := hNsol_le
      _ ≤ (3 * (T + 2) ^ (14 / γ)) * ((N0 + 1 + 4 * Cz) * (T + 2) ^ 2) := by
          apply mul_le_mul h3kp1 hN0M (by positivity) (by positivity)
      _ = 3 * (N0 + 1 + 4 * Cz) * ((T + 2) ^ (14 / γ) * (T + 2) ^ 2) := by ring
      _ = 3 * (N0 + 1 + 4 * Cz) * (T + 2) ^ (14 / γ + 2) := by rw [← hpow2]
  have hM_bound : M ≤ 4 * Cz * (T + 2) ^ (14 / γ + 2) := by
    have hle_pow : (T + 2) ^ 2 ≤ (T + 2) ^ (14 / γ + 2) := by
      rw [← Real.rpow_natCast (T + 2) 2]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by
        have h6 : 0 ≤ 14 / γ := by positivity
        linarith)
    calc M ≤ 4 * Cz * (T + 2) ^ 2 := hM_le
      _ ≤ 4 * Cz * (T + 2) ^ (14 / γ + 2) := by
          apply mul_le_mul_of_nonneg_left hle_pow (by positivity)
  have hone_bound : (1 : ℝ) ≤ (T + 2) ^ (14 / γ + 2) := by
    exact Real.one_le_rpow (by linarith) (by
      have h6 : 0 ≤ 14 / γ := by positivity
      linarith)
  have hsum_bound : M + Nsol N0 M (k + 1) + 1 ≤
      K1 * (T + 2) ^ (14 / γ + 2) := by
    have hK1eq : K1 = 4 * Cz + 9 * (N0 + 1 + 4 * Cz) + 1 := rfl
    have hM_le' : M ≤ 4 * Cz * (T + 2) ^ (14 / γ + 2) := hM_bound
    have h1 : (1 : ℝ) ≤ 1 * (T + 2) ^ (14 / γ + 2) := by simpa using hone_bound
    nlinarith [hM_le', hNsol_bound, hone_bound, hK1eq]
  have hη_eq : 1 / η = Real.log (T + 2) / γ := by
    dsimp [η]; field_simp [hγ0.ne', ne_of_gt hlogpos]
  have hderiv_bound : ‖logDeriv riemannZeta s‖ ≤
      (4 * K1 / γ) * (T + 2) ^ (14 / γ + 4) := by
    have hηpos' : 0 < η := hηpos
    have h1 : 4 * (M + Nsol N0 M (k + 1) + 1) / η =
        4 * (M + Nsol N0 M (k + 1) + 1) * (1 / η) := by ring
    rw [h1, hη_eq] at hderiv
    have hlog_le : Real.log (T + 2) ≤ T + 2 := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < T + 2)
      linarith
    have hpow_le : (T + 2) ^ (14 / γ + 2) * Real.log (T + 2) ≤
        (T + 2) ^ (14 / γ + 4) := by
      calc (T + 2) ^ (14 / γ + 2) * Real.log (T + 2)
          ≤ (T + 2) ^ (14 / γ + 2) * (T + 2) := by
            apply mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (T + 2) ^ (14 / γ + 2) * (T + 2) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (T + 2) ^ ((14 / γ + 2) + 1) := by
            rw [← Real.rpow_add hT2pos]
        _ ≤ (T + 2) ^ (14 / γ + 4) := by
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            linarith
    calc ‖logDeriv riemannZeta s‖
        ≤ 4 * (M + Nsol N0 M (k + 1) + 1) * (Real.log (T + 2) / γ) := hderiv
      _ = (4 / γ) * ((M + Nsol N0 M (k + 1) + 1) * Real.log (T + 2)) := by ring
      _ ≤ (4 / γ) * ((K1 * (T + 2) ^ (14 / γ + 2)) * Real.log (T + 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right hsum_bound (Real.log_nonneg (by linarith))
      _ = (4 * K1 / γ) * ((T + 2) ^ (14 / γ + 2) * Real.log (T + 2)) := by ring
      _ ≤ (4 * K1 / γ) * (T + 2) ^ (14 / γ + 4) := by
          apply mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hT_le : T + 2 ≤ 2 * T := by linarith
  have hpow_final : (T + 2) ^ (14 / γ + 4) ≤ 2 ^ A * T ^ A := by
    have hA : 14 / γ + 4 = A := rfl
    rw [hA]
    calc (T + 2) ^ A ≤ (2 * T) ^ A := by
          apply Real.rpow_le_rpow (by linarith) hT_le (by dsimp [A]; positivity)
      _ = (2 : ℝ) ^ A * T ^ A := by rw [Real.mul_rpow (by norm_num) (by linarith)]
  calc ‖logDeriv riemannZeta s‖ ≤ (4 * K1 / γ) * (T + 2) ^ (14 / γ + 4) := hderiv_bound
    _ ≤ (4 * K1 / γ) * (2 ^ A * T ^ A) := by
        apply mul_le_mul_of_nonneg_left hpow_final (by positivity)
    _ = C * T ^ A := by
        dsimp [C]; ring


/-- **Polynomial bound for `ζ'/ζ` at good heights** on any strip
`1/2 ≤ Re s ≤ c`, with `c > 1`. -/
theorem logDeriv_bound_of_good {γ : ℝ} (hγ0 : 0 < γ) (hγle : γ ≤ 1 / 16)
    (c : ℝ) (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 16 ≤ T →
      GoodHeight (γ / Real.log (T + 2)) T →
      ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A := by
  obtain ⟨C1, hC1pos, A, hAnn, hA⟩ := logDeriv_bound_strip hγ0 hγle
  obtain ⟨C2, hC2pos, hC2⟩ := exists_logDeriv_bound_ge_two
  refine ⟨max C1 C2, by positivity, A, hAnn, fun T hT hgood σ hσ0 hσc => ?_⟩
  by_cases hσ2 : σ ≤ 2
  · have h := hA T hT hgood σ hσ0 hσ2
    have hle : C1 ≤ max C1 C2 := le_max_left _ _
    have hTA : 0 ≤ T ^ A := Real.rpow_nonneg (by linarith) _
    exact le_trans h (mul_le_mul_of_nonneg_right hle hTA)
  · push Not at hσ2
    have hsre : ((σ : ℂ) + (T : ℂ) * Complex.I).re = σ := by simp
    have h := hC2 ((σ : ℂ) + (T : ℂ) * Complex.I) (by rw [hsre]; linarith)
    have hTA : 1 ≤ T ^ A := by
      exact Real.one_le_rpow (by linarith) hAnn
    have hle : C2 ≤ max C1 C2 := le_max_right _ _
    have h2 : C2 ≤ max C1 C2 * T ^ A := by
      have h1 : max C1 C2 * 1 ≤ max C1 C2 * T ^ A := by
        apply mul_le_mul_of_nonneg_left hTA (by positivity)
      linarith
    exact le_trans h h2

end GoodHeight
