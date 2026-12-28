import ZSTsumBound
import HeightReduction
import FourierDecay

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilZeroSum

open WeilEF WeilContour WeilCritLineRe WeilZeroConv

/-! ## The paired Hadamard hypothesis and its consequence for `ζ'/ζ` -/

/-- **Paired Hadamard logarithmic-derivative identity** for the completed zeta function
`ξ(s) = (1/2) s(s-1) π^{-s/2} Γ(s/2) ζ(s)`: away from the nontrivial zeros,
`ξ'/ξ(s) = ((2s-1)/2) ∑_ρ m_ρ / (s(s-1) + ρ(1-ρ))`,
summed over all nontrivial zeros `ρ` with multiplicity `m_ρ = ord_ρ ζ`.  This is the
logarithmic derivative of the paired Hadamard product
`ξ(s) = ξ(0) ∏_{pairs {ρ,1-ρ}} (1 + s(s-1)/(ρ(1-ρ)))`, using `ξ(1-s) = ξ(s)`. -/
def XiLogDerivSum : Prop :=
  ∀ s : ℂ, (∀ ρ : ℂ, NontrivialZero ρ → s ≠ ρ) →
    logDeriv WeilHadamard.xi s =
      (2 * s - 1) / 2 * ∑' ρ : ℂ,
        if NontrivialZero ρ then
          zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ))
        else 0

/-- From the paired Hadamard identity: polynomial growth of `ζ'/ζ` on the strip
`1/2 ≤ Re s ≤ 2` at heights `|Im s| ≥ 4` separated from all zero ordinates by
`|Im s|^{-10}`. -/
theorem exists_logDeriv_zeta_good_bound (hH : XiLogDerivSum) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → 4 ≤ |s.im| →
      (∀ ρ : ℂ, NontrivialZero ρ → |s.im| ^ (-10 : ℝ) ≤ ‖s - ρ‖) →
      ‖logDeriv riemannZeta s‖ ≤ C * |s.im| ^ (13 : ℝ) := by
  obtain ⟨C0, hC0pos, hbound⟩ := exists_tsum_bound
  have hC0 : 0 ≤ C0 := hC0pos.le
  refine ⟨3 * C0 + 20, by positivity, fun s hre1 hre2 hT4 hgood => ?_⟩
  set T : ℝ := |s.im| with hTdef
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2 ≤ T := by linarith
  -- `s` is not a nontrivial zero
  have hsne : ∀ ρ : ℂ, NontrivialZero ρ → s ≠ ρ := by
    intro ρ hρ heq
    have h1 := hgood ρ hρ
    rw [heq, sub_self, norm_zero] at h1
    have h2 : 0 < T ^ (-10 : ℝ) := Real.rpow_pos_of_pos hTpos _
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    rw [hTdef, this] at hT4
    norm_num at hT4
  have hζ : riemannZeta s ≠ 0 := by
    intro hzero
    have hnt : NontrivialZero s := by
      refine ⟨?_, hs1, ?_⟩
      · rw [mem_riemannZetaZeros]
        exact hzero
      · rintro ⟨n, hn⟩
        have := congrArg Complex.im hn
        simp at this
        rw [hTdef, this] at hT4
        norm_num at hT4
    exact hsne s hnt rfl
  have hrepos : 0 < s.re := by linarith
  have hrel := logDeriv_xi_eq_of_re_pos hrepos hs1 hζ
  -- the zero-sum bound
  have hxi_bound : ‖logDeriv WeilHadamard.xi s‖ ≤ 3 * C0 * T ^ (13 : ℝ) := by
    rw [hH s hsne]
    rw [norm_mul]
    have hsum := hbound s hre1 hre2 (by rw [← hTdef]; exact hT4) (by rw [← hTdef]; exact hgood)
    have h2s : ‖(2 * s - 1) / 2‖ ≤ 3 * T := by
      have h1 : ‖2 * s - 1‖ ≤ 2 * ‖s‖ + 1 := by
        calc ‖2 * s - 1‖ ≤ ‖2 * s‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
          _ = 2 * ‖s‖ + 1 := by rw [norm_mul, Complex.norm_ofNat, norm_one]
      have h3 : ‖s‖ ≤ T + 1 := by
        rw [hTdef]; exact norm_le_abs_im_add_one hre1 hre2 hT2
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_nonneg (2 * s - 1)]
    have hsum2 : 0 ≤ ‖∑' ρ : ℂ, (if NontrivialZero ρ then
        zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ)) else 0)‖ := norm_nonneg _
    calc ‖(2 * s - 1) / 2‖ *
          ‖∑' ρ : ℂ, (if NontrivialZero ρ then
            zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ)) else 0)‖
        ≤ (3 * T) * (C0 * T ^ (12 : ℝ)) := by
          apply mul_le_mul h2s hsum hsum2 (by positivity)
      _ = 3 * C0 * T ^ (13 : ℝ) := by
          rw [show (13 : ℝ) = (12 : ℝ) + 1 by norm_num, Real.rpow_add hTpos, Real.rpow_one]
          ring
  -- bound the elementary terms
  have hsT : T ≤ ‖s‖ := by
    rw [hTdef]; exact Complex.abs_im_le_norm s
  have h1s : ‖(1 : ℂ) / s‖ ≤ 1 := by
    rw [norm_div, norm_one, div_le_one (by linarith)]
    linarith
  have hsT' : T ≤ ‖s - 1‖ := by
    have him : |(s - 1).im| = T := by
      rw [hTdef]; simp
    rw [← him]; exact Complex.abs_im_le_norm (s - 1)
  have h1s' : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one, div_le_one (by linarith)]
    linarith
  have hlogpi : ‖(1 / 2 : ℂ) * Complex.log (↑Real.pi)‖ ≤ 2 := by
    have hlogeq : Complex.log (↑Real.pi) = ((Real.log Real.pi : ℝ) : ℂ) :=
      (Complex.ofReal_log (le_of_lt Real.pi_pos)).symm
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, hlogeq, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hpi1)]
    have hlog : Real.log Real.pi ≤ 4 := by
      have h1 : Real.log Real.pi ≤ Real.pi := Real.log_le_self (by linarith [Real.pi_pos])
      have h2 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
      linarith
    linarith
  have hpsi : ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ ≤ T + 10 := by
    have hre : (1 / 4 : ℝ) ≤ (s / 2).re := by
      rw [Complex.div_ofNat_re]; linarith
    have hdig := norm_digamma_le_of_quarter_le_re hre
    have hnorm2 : ‖s / 2‖ = ‖s‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
    have h3 : ‖s‖ ≤ T + 1 := by
      rw [hTdef]; exact norm_le_abs_im_add_one hre1 hre2 hT2
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    rw [hnorm2] at hdig
    have := norm_nonneg s
    linarith
  -- assemble
  have htri : ‖logDeriv riemannZeta s‖ ≤
      ‖logDeriv WeilHadamard.xi s‖ + ‖(1:ℂ)/s‖ + ‖(1:ℂ)/(s-1)‖ +
        ‖(1/2:ℂ) * Complex.log (↑Real.pi)‖ + ‖(1/2:ℂ) * Complex.digamma (s/2)‖ := by
    have hEq : logDeriv riemannZeta s =
        logDeriv WeilHadamard.xi s -
          (1 / s + 1 / (s - 1) - (1 / 2 : ℂ) * Complex.log (↑Real.pi)
            + (1 / 2 : ℂ) * Complex.digamma (s / 2)) := by
      rw [hrel]; ring
    rw [hEq]
    have h1 := norm_sub_le (logDeriv WeilHadamard.xi s)
      (1 / s + 1 / (s - 1) - (1 / 2 : ℂ) * Complex.log (↑Real.pi)
        + (1 / 2 : ℂ) * Complex.digamma (s / 2))
    have h2 := norm_add_le (1 / s + 1 / (s - 1) - (1 / 2 : ℂ) * Complex.log (↑Real.pi))
      ((1 / 2 : ℂ) * Complex.digamma (s / 2))
    have h3 := norm_sub_le (1 / s + 1 / (s - 1)) ((1 / 2 : ℂ) * Complex.log (↑Real.pi))
    have h4 := norm_add_le (1 / s) (1 / (s - 1))
    linarith [norm_nonneg (logDeriv WeilHadamard.xi s), norm_nonneg (1 / s),
      norm_nonneg (1 / (s - 1)), norm_nonneg ((1 / 2 : ℂ) * Complex.log (↑Real.pi)),
      norm_nonneg ((1 / 2 : ℂ) * Complex.digamma (s / 2))]
  -- final bound
  have hT13 : T ^ (13 : ℝ) = T * T ^ (12 : ℝ) := by
    rw [show (13 : ℝ) = (12 : ℝ) + 1 by norm_num, Real.rpow_add hTpos, Real.rpow_one]
    ring
  have hrpow1 : T ≤ T ^ (13 : ℝ) := by
    calc T = T ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ T ^ (13 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hrpow12 : 1 ≤ T ^ (12 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have hrpow13 : 0 ≤ T ^ (13 : ℝ) := Real.rpow_nonneg hTpos.le _
  have hxi13 : C0 * T ^ (12 : ℝ) ≤ C0 * T ^ (13 : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hC0
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hcomb : ‖logDeriv riemannZeta s‖ ≤
      3 * C0 * T ^ (13 : ℝ) + 1 + 1 + 2 + (T + 10) := by
    linarith [htri, hxi_bound, h1s, h1s', hlogpi, hpsi]
  have hfin : 3 * C0 * T ^ (13 : ℝ) + 1 + 1 + 2 + (T + 10) ≤ (3 * C0 + 20) * T ^ (13 : ℝ) := by
    have h1T : (1:ℝ) ≤ T ^ (13 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
    have hCP : (0:ℝ) ≤ C0 * T ^ (13 : ℝ) := mul_nonneg hC0 hrpow13
    nlinarith [hrpow13, h1T, hCP, hrpow1]
  calc ‖logDeriv riemannZeta s‖
      ≤ 3 * C0 * T ^ (13 : ℝ) + 1 + 1 + 2 + (T + 10) := hcomb
    _ ≤ (3 * C0 + 20) * T ^ (13 : ℝ) := hfin
    _ = (3 * C0 + 20) * |s.im| ^ (13 : ℝ) := by rw [hTdef]


/-! ## Good heights: existence and the contour shift -/

/-- `T` is a good height if every nontrivial zero ordinate stays at distance at least
`T^{-10}` from `±T`. -/
def GoodHeight (T : ℝ) : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → T ^ (-10 : ℝ) ≤ |T - (|ρ.im|)|

lemma norm_le_abs_im_add_one_of_zero {ρ : ℂ} (h : NontrivialZero ρ) :
    ‖ρ‖ ≤ |ρ.im| + 1 := by
  have hre0 : 0 ≤ ρ.re := (nontrivialZero_re_pos h).le
  have hre1 : ρ.re ≤ 1 := (nontrivialZero_re_lt_one h).le
  have hsq : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre2 : ρ.re ^ 2 ≤ 1 := by nlinarith
  have himsq : ρ.im ^ 2 = |ρ.im| ^ 2 := by rw [sq_abs]
  have h1 : ‖ρ‖ ^ 2 ≤ (|ρ.im| + 1) ^ 2 := by
    rw [hsq, himsq]; nlinarith [abs_nonneg ρ.im]
  have h2 : 0 ≤ |ρ.im| + 1 := by positivity
  nlinarith [norm_nonneg ρ]

lemma rpow_neg10_antitone {T T0 : ℝ} (hT0 : 0 < T0) (h : T0 ≤ T) :
    T ^ (-10 : ℝ) ≤ T0 ^ (-10 : ℝ) := by
  have hT : 0 < T := lt_of_lt_of_le hT0 h
  have h1 : T0 ^ (10 : ℕ) ≤ T ^ (10 : ℕ) := pow_le_pow_left₀ hT0.le h 10
  have h2 : T ^ (-10 : ℝ) = (T ^ 10)⁻¹ := by
    rw [show (-10 : ℝ) = -(10 : ℝ) by norm_num, Real.rpow_neg hT.le]
    norm_num
  have h3 : T0 ^ (-10 : ℝ) = (T0 ^ 10)⁻¹ := by
    rw [show (-10 : ℝ) = -(10 : ℝ) by norm_num, Real.rpow_neg hT0.le]
    norm_num
  rw [h2, h3]
  exact inv_anti₀ (pow_pos hT0 10) h1

/-- There are arbitrarily large good heights: for `T₀` large enough (depending only on the
zero-counting constant) there is `T ∈ [T₀, T₀+1]` with `T^{-10} ≤ |T - |Im ρ||` for every
nontrivial zero `ρ`. -/
lemma goodHeight_exists_ge :
    ∃ N : ℝ, 4 ≤ N ∧ ∀ T0 : ℝ, N ≤ T0 →
      ∃ T : ℝ, T0 ≤ T ∧ T ≤ T0 + 1 ∧ GoodHeight T := by
  obtain ⟨Cz, hCzpos, hZC⟩ := WeilCritLineRe.zeroCountingBound_unconditional
  have hCz : 0 ≤ Cz := hCzpos.le
  have hδinv : ∀ T0 : ℝ, 0 < T0 → 1 / (4 * T0 ^ (-10 : ℝ)) = T0 ^ 10 / 4 := by
    intro T0 hT0
    have hneg : T0 ^ (-10 : ℝ) = (T0 ^ 10)⁻¹ := by
      rw [show (-10 : ℝ) = -(10 : ℝ) by norm_num, Real.rpow_neg hT0.le]
      norm_num
    rw [hneg]
    field_simp
  refine ⟨max 4 (4 * Cz + 100), le_max_left _ _, fun T0 hT0 => ?_⟩
  have hT04 : 4 ≤ T0 := le_trans (le_max_left _ _) hT0
  have hT0C : 4 * Cz + 100 ≤ T0 := le_trans (le_max_right _ _) hT0
  have hT0pos : 0 < T0 := by linarith
  set δ : ℝ := T0 ^ (-10 : ℝ) with hδdef
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hT0pos _
  have hδle1 : δ ≤ 1 := by
    rw [hδdef]
    calc T0 ^ (-10 : ℝ) ≤ T0 ^ (0 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith); norm_num
      _ = 1 := Real.rpow_zero T0
  -- zero count
  set Z : Finset ℂ := zeroSet (T0 + 3) with hZdef
  have hZcard : (Z.card : ℝ) < 1 / (4 * δ) := by
    rw [hδdef, hδinv T0 hT0pos]
    have h1 : (Z.card : ℝ) ≤ Cz * (T0 + 3) * Real.log (T0 + 3) := hZC (T0 + 3) (by linarith)
    have hlog : Real.log (T0 + 3) ≤ 2 * T0 := by
      have h := Real.log_le_self (show (0:ℝ) ≤ T0 + 3 by linarith)
      linarith
    have h2 : Cz * (T0 + 3) * Real.log (T0 + 3) ≤ 4 * Cz * T0 ^ 2 := by
      have h3 : T0 + 3 ≤ 2 * T0 := by linarith
      have h4 : Cz * (T0 + 3) ≤ Cz * (2 * T0) := mul_le_mul_of_nonneg_left h3 hCz
      have h5 : Cz * (T0 + 3) * Real.log (T0 + 3) ≤ Cz * (2 * T0) * (2 * T0) := by
        apply mul_le_mul h4 hlog (Real.log_nonneg (by linarith)) (by positivity)
      have h6 : Cz * (2 * T0) * (2 * T0) = 4 * Cz * T0 ^ 2 := by ring
      linarith
    have hT08 : 16 * Cz < T0 ^ 8 := by
      have h2' : (4 * Cz + 100) ^ 2 ≤ T0 ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) hT0C
      have h28 : T0 ^ 2 ≤ T0 ^ 8 := by
        apply pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ T0) (by norm_num : 2 ≤ 8)
      nlinarith [hCz, h2', h28]
    have h4 : 4 * Cz * T0 ^ 2 < T0 ^ 10 / 4 := by
      have hT02 : 0 < T0 ^ 2 := by positivity
      have hmul := mul_lt_mul_of_pos_right hT08 hT02
      have heq : T0 ^ 8 * T0 ^ 2 = T0 ^ 10 := by ring
      nlinarith [hmul, heq]
    linarith
  -- handle the empty case
  by_cases hZempty : Z = ∅
  · refine ⟨T0, le_refl T0, by linarith, fun ρ hρ => ?_⟩
    have hmem : ρ ∉ Z := by rw [hZempty]; simp
    have hmem' : ¬ (ρ ∈ Metric.closedBall (0:ℂ) (T0+3) ∧ NontrivialZero ρ) := by
      rw [← mem_zeroSet, ← hZdef]; exact hmem
    have h1 : T0 + 3 < ‖ρ‖ := by
      by_contra hle
      push Not at hle
      exact hmem' ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hρ⟩
    have h2 := norm_le_abs_im_add_one_of_zero hρ
    have h3 : T0 + 2 < |ρ.im| := by linarith
    have h4 : T0 - |ρ.im| < -2 := by linarith
    have h5 : 2 ≤ |T0 - (|ρ.im|)| := by
      rw [abs_of_neg (by linarith)]; linarith
    have h6 : T0 ^ (-10 : ℝ) ≤ 1 := by simpa [hδdef] using hδle1
    linarith
  -- grid argument
  have hZne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZempty
  set m : ℕ := Z.card + 1 with hmdef
  have hmpos : 0 < m := Nat.succ_pos _
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hm_lt : (m : ℝ) < 1 / (2 * δ) := by
    have h1 : (m : ℝ) = (Z.card : ℝ) + 1 := by simp [hmdef]
    have hδinv' : 1 / (2 * δ) = T0 ^ 10 / 2 := by
      rw [hδdef]
      have hneg : T0 ^ (-10 : ℝ) = (T0 ^ 10)⁻¹ := by
        rw [show (-10 : ℝ) = -(10 : ℝ) by norm_num, Real.rpow_neg hT0pos.le]
        norm_num
      rw [hneg]
      field_simp
    rw [hδinv', h1]
    have h2 : (Z.card : ℝ) + 1 ≤ T0 ^ 10 / 4 + 1 := by
      rw [hδdef, hδinv T0 hT0pos] at hZcard
      linarith
    have hT10 : (8 : ℝ) ≤ T0 ^ 10 := by
      have h1' : T0 ^ 2 ≤ T0 ^ 10 := by
        apply pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ T0) (by norm_num : 2 ≤ 10)
      nlinarith
    have h3 : T0 ^ 10 / 4 + 1 < T0 ^ 10 / 2 := by linarith
    exact lt_of_le_of_lt h2 h3
  have hspacing : 2 * δ < 1 / (m : ℝ) := by
    rw [lt_div_iff₀ hm0]
    have h := hm_lt
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * δ)] at h
    nlinarith
  let x : ℕ → ℝ := fun j => T0 + (j : ℝ) / m
  by_contra hcon
  push Not at hcon
  have hbad : ∀ j : ℕ, j < m → ∃ ρ ∈ Z, |x j - (|ρ.im|)| < δ := by
    intro j hj
    have hx0 : T0 ≤ x j := by
      have : (0:ℝ) ≤ (j:ℝ)/m := by positivity
      dsimp [x]; linarith
    have hx1 : x j ≤ T0 + 1 := by
      have hjle : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_of_lt hj)
      have : (j:ℝ)/m ≤ 1 := by rw [div_le_one hm0]; exact hjle
      dsimp [x]; linarith
    have hTg : ¬ GoodHeight (x j) := hcon (x j) hx0 hx1
    simp only [GoodHeight, not_forall, not_le] at hTg
    obtain ⟨ρ, hρnt, hρlt⟩ := hTg
    refine ⟨ρ, ?_, ?_⟩
    · rw [hZdef, mem_zeroSet]
      refine ⟨?_, hρnt⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle := norm_le_abs_im_add_one_of_zero hρnt
      have h3 : |x j - (|ρ.im|)| < δ :=
        lt_of_lt_of_le hρlt (rpow_neg10_antitone hT0pos hx0)
      have h4 : |ρ.im| - x j ≤ |x j - (|ρ.im|)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · exact lt_of_lt_of_le hρlt (rpow_neg10_antitone hT0pos hx0)
  let g : ℕ → ℂ := fun j => if hj : j < m then Classical.choose (hbad j hj) else 0
  have hg_mem : ∀ j ∈ Finset.range m, g j ∈ Z := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [g, dif_pos hj]
    exact (Classical.choose_spec (hbad j hj)).1
  have hg_dist : ∀ j ∈ Finset.range m, |x j - (|(g j).im|)| < δ := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [g, dif_pos hj]
    exact (Classical.choose_spec (hbad j hj)).2
  have hg_inj : Set.InjOn g (Finset.range m : Set ℕ) := by
    intro j hj j' hj' heq
    rw [Finset.mem_coe, Finset.mem_range] at hj hj'
    by_contra hne
    have h1 := hg_dist j (Finset.mem_range.mpr hj)
    have h2 := hg_dist j' (Finset.mem_range.mpr hj')
    rw [heq] at h1
    set y : ℝ := |(g j').im| with hydef
    have h3 : |x j - x j'| < 2 * δ := by
      have e1 : x j - x j' = (x j - y) + (y - x j') := by ring
      calc |x j - x j'| = |(x j - y) + (y - x j')| := by rw [e1]
        _ ≤ |x j - y| + |y - x j'| := abs_add_le _ _
        _ = |x j - y| + |x j' - y| := by rw [abs_sub_comm y (x j')]
        _ < δ + δ := by linarith
        _ = 2 * δ := by ring
    have h4 : |x j - x j'| = |(j : ℝ) - j'| / m := by
      dsimp [x]
      rw [show T0 + (j:ℝ)/m - (T0 + (j':ℝ)/m) = ((j:ℝ) - j')/m by ring]
      rw [abs_div, abs_of_pos hm0]
    have h5 : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hjl : j + 1 ≤ j' := Nat.succ_le_of_lt hlt
        have hcast : (j : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast hjl
        have hneg : (j : ℝ) - j' < 0 := by linarith
        rw [abs_of_neg hneg]
        linarith
      · have hjl : j' + 1 ≤ j := Nat.succ_le_of_lt hlt
        have hcast : (j' : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjl
        have hpos : 0 < (j : ℝ) - j' := by linarith
        rw [abs_of_pos hpos]
        linarith
    have h6 : 1 / (m : ℝ) ≤ |x j - x j'| := by
      rw [h4]
      have := mul_le_mul_of_nonneg_right h5 (inv_nonneg.mpr hm0.le)
      simpa [div_eq_mul_inv, one_mul] using this
    linarith
  have hcard := Finset.card_le_card_of_injOn g
    (fun j hj => hg_mem j (Finset.mem_coe.mp hj))
    (fun j hj j' hj' heq => hg_inj hj hj' heq)
  have hrange : (Finset.range m).card = m := Finset.card_range m
  rw [hrange, hmdef] at hcard
  omega

/-- **Reduction of the multiplicity-corrected contour shift to the paired Hadamard
identity**: `XiLogDerivSum → ContourShiftMult`. -/
theorem contourShiftMult_of_xiLogDerivSum (hH : XiLogDerivSum) :
    WeilCritLineRe.ContourShiftMult := by
  obtain ⟨C, hCpos, hbound⟩ := exists_logDeriv_zeta_good_bound hH
  apply WeilCritLineDV.contourShiftMult_of_at_two
  intro g hg
  obtain ⟨N, hN4, hN⟩ := goodHeight_exists_ge
  have hex : ∀ n : ℕ, ∃ T : ℝ, (n : ℝ) + N + 1 ≤ T ∧ 4 ≤ T ∧ GoodHeight T := by
    intro n
    obtain ⟨T, hT1, hT2, hTg⟩ := hN ((n : ℝ) + N + 1) (by push_cast; linarith)
    exact ⟨T, hT1, by linarith, hTg⟩
  let T : ℕ → ℝ := fun n => Classical.choose (hex n)
  have hTspec : ∀ n : ℕ, (n : ℝ) + N + 1 ≤ T n ∧ 4 ≤ T n ∧ GoodHeight (T n) :=
    fun n => Classical.choose_spec (hex n)
  have hTge : ∀ n : ℕ, (n : ℝ) + N + 1 ≤ T n := fun n => (hTspec n).1
  have hT4 : ∀ n : ℕ, 4 ≤ T n := fun n => (hTspec n).2.1
  have hTgood : ∀ n : ℕ, GoodHeight (T n) := fun n => (hTspec n).2.2
  have hTtend : Tendsto T atTop atTop := by
    apply Filter.tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n
      have h1 := hTge n
      have h2 : (0:ℝ) ≤ N + 1 := by linarith
      linarith
    · exact tendsto_natCast_atTop_atTop
  -- the log-derivative bound at `σ ± i T n`
  have hbd : ∀ n : ℕ, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T n : ℂ) * I)‖ ≤ C * |T n| ^ (13 : ℝ) ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T n : ℝ) : ℂ) * I)‖ ≤ C * |T n| ^ (13 : ℝ) := by
    intro n σ hσ1 hσ2
    have hTpos : 0 < T n := by linarith [hT4 n]
    have hTabs : |T n| = T n := abs_of_pos hTpos
    constructor
    · have him : (((σ : ℂ) + (T n : ℂ) * I).im) = T n := by simp
      have h1 := hbound ((σ : ℂ) + (T n : ℂ) * I) (by simpa using hσ1)
        (by simpa using hσ2) (by rw [him, hTabs]; linarith [hT4 n]) (fun ρ hρ => by
          have hgood := hTgood n ρ hρ
          have h3 : |T n - (|ρ.im|)| ≤ |T n - ρ.im| := by
            have ha := abs_sub_abs_le_abs_sub (T n) ρ.im
            have hb := abs_sub_abs_le_abs_sub ρ.im (T n)
            rw [abs_sub_comm ρ.im (T n)] at hb
            rw [hTabs] at ha hb
            rw [abs_le]
            constructor <;> linarith
          have h2 : |T n - ρ.im| ≤ ‖(σ : ℂ) + (T n : ℂ) * I - ρ‖ := by
            have := abs_im_sub_le_norm_sub ((σ : ℂ) + (T n : ℂ) * I) ρ
            simpa [him] using this
          rw [him, hTabs]
          exact le_trans hgood (le_trans h3 h2))
      simpa [him, hTabs] using h1
    · have him : (((σ : ℂ) + ((-T n : ℝ) : ℂ) * I).im) = -T n := by simp
      have h1 := hbound ((σ : ℂ) + ((-T n : ℝ) : ℂ) * I) (by simpa using hσ1)
        (by simpa using hσ2) (by rw [him, abs_neg, hTabs]; linarith [hT4 n]) (fun ρ hρ => by
          have hgood := hTgood n ρ hρ
          have h3 : |T n - (|ρ.im|)| ≤ |T n + ρ.im| := by
            rcases le_total 0 ρ.im with hγ | hγ
            · rw [abs_of_nonneg hγ]
              have hpos2 : |T n + ρ.im| = T n + ρ.im := abs_of_nonneg (by linarith)
              rw [hpos2, abs_le]
              constructor <;> linarith
            · rw [abs_of_nonpos hγ]
              have : T n - -ρ.im = T n + ρ.im := by ring
              rw [this]
          have h2 : |T n + ρ.im| ≤ ‖(σ : ℂ) + ((-T n : ℝ) : ℂ) * I - ρ‖ := by
            have := abs_im_sub_le_norm_sub ((σ : ℂ) + ((-T n : ℝ) : ℂ) * I) ρ
            rw [him] at this
            have hneg : |-T n - ρ.im| = |T n + ρ.im| := by
              rw [← abs_neg (-T n - ρ.im)]
              congr 1; ring
            rw [hneg] at this
            exact this
          rw [him, abs_neg, hTabs]
          exact le_trans hgood (le_trans h3 h2))
      simpa [him, hTabs] using h1
  -- horizontal edges along the sequence
  let Y : ℝ → ℝ := fun t => T (Nat.floor t)
  have hYabs : ∀ t : ℝ, |Y t| = T (Nat.floor t) := by
    intro t
    have h1 : 0 ≤ T (Nat.floor t) := by linarith [hT4 (Nat.floor t)]
    exact abs_of_nonneg h1
  have hYtend : Tendsto (fun t : ℝ => |Y t|) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    refine ⟨max 0 (R - N), fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have htR : R - N ≤ t := le_trans (le_max_right _ _) ht
    have hfloor : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    have hfloorle : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
    rw [hYabs]
    have := hTge (Nat.floor t)
    push_cast at this
    linarith
  have hplus : Tendsto (fun t : ℝ => ∫ x in (1/2 : ℝ)..2,
      (-logDeriv riemannZeta ((x : ℂ) + (Y t : ℂ) * I)) *
        Phi g ((x : ℂ) + (Y t : ℂ) * I)) atTop (𝓝 0) := by
    apply WeilFourier.tendsto_horizontal_of_poly_bound_gen hg (a := 1/2) (b := 2)
      (C := C) (A := 13) (by norm_num) hCpos.le hYtend
    intro t ht σ hσ1 hσ2
    simpa only [Y] using (hbd (Nat.floor t) σ hσ1 hσ2).1
  have hminus : Tendsto (fun t : ℝ => ∫ x in (1/2 : ℝ)..2,
      (-logDeriv riemannZeta ((x : ℂ) + ((-Y t : ℝ) : ℂ) * I)) *
        Phi g ((x : ℂ) + ((-Y t : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    apply WeilFourier.tendsto_horizontal_of_poly_bound_gen hg (a := 1/2) (b := 2)
      (C := C) (A := 13) (by norm_num) hCpos.le (Y := fun t => -Y t)
    · simpa using hYtend
    · intro t ht σ hσ1 hσ2
      have h := (hbd (Nat.floor t) σ hσ1 hσ2).2
      simpa [Y, abs_neg] using h
  -- compose with `n ↦ (n : ℝ)`
  have hplus_nat : Tendsto (fun n : ℕ => ∫ x in (1/2 : ℝ)..2,
      (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * I)) *
        Phi g ((x : ℂ) + (T n : ℂ) * I)) atTop (𝓝 0) := by
    have h := hplus.comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards with n
    simp [Y, Nat.floor_natCast]
  have hminus_nat : Tendsto (fun n : ℕ => ∫ x in (1/2 : ℝ)..2,
      (-logDeriv riemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) *
        Phi g ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    have h := hminus.comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards with n
    simp [Y, Nat.floor_natCast]
  -- fixed-height rectangle identity
  have herr_eq : ∀ n : ℕ, WeilHeight.contourErrMult g 2 (T n) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∫ x in (1/2 : ℝ)..2,
            (-logDeriv riemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) *
              Phi g ((x : ℂ) + ((-T n : ℝ) : ℂ) * I))
          - (∫ x in (1/2 : ℝ)..2,
              (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * I)) *
                Phi g ((x : ℂ) + (T n : ℂ) * I))) := by
    intro n
    have hpos : 0 < T n := by linarith [hT4 n]
    have hnozero : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T n := by
      intro ρ hρ heq
      have hg := hTgood n ρ hρ
      rw [heq, sub_self, abs_zero] at hg
      have hpos' : 0 < T n ^ (-10 : ℝ) := Real.rpow_pos_of_pos hpos _
      linarith
    have h := WeilCSM.contour_identity_half hg (c := 2) (by norm_num) hpos hnozero
    simpa [WeilHeight.contourErrMult, WeilCSM.Flit] using h
  have hErrn : Tendsto (fun n : ℕ => WeilHeight.contourErrMult g 2 (T n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∫ x in (1/2 : ℝ)..2,
            (-logDeriv riemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) *
              Phi g ((x : ℂ) + ((-T n : ℝ) : ℂ) * I))
          - (∫ x in (1/2 : ℝ)..2,
              (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * I)) *
                Phi g ((x : ℂ) + (T n : ℂ) * I)))) atTop (𝓝 0) := by
      have h := (hminus_nat.sub hplus_nat).const_mul (-(1 / (2 * (Real.pi : ℂ) * Complex.I)))
      simpa using h
    exact hlim.congr (fun n => (herr_eq n).symm)
  -- pass from the good sequence to all heights
  obtain ⟨L, hL⟩ := WeilCritLineRe.exists_tendsto_contourErrorMult hg 2 (by norm_num)
  have hTL : Tendsto (fun n : ℕ => WeilHeight.contourErrMult g 2 (T n)) atTop (𝓝 L) := by
    have := hL.comp hTtend
    simpa [Function.comp_def, WeilHeight.contourErrMult] using this
  have hL0 : L = 0 := tendsto_nhds_unique hTL hErrn
  rw [hL0] at hL
  simpa [WeilCritLineDV.contourShiftMultError, WeilHeight.contourErrMult] using hL

/-- The corrected good-height formulation: there is a sequence of heights `T n → ∞` which
are separated from all zero ordinates (`|T n - |Im ρ|| ≥ T n^{-10}`) and at which `ζ'/ζ`
is polynomially bounded on `1/2 ≤ Re s ≤ 2`. -/
def GoodSequenceBound : Prop :=
  ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 4 ≤ T n ∧ GoodHeight (T n) ∧
      ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T n : ℂ) * I)‖ ≤ C * |T n| ^ (13 : ℝ) ∧
        ‖logDeriv riemannZeta ((σ : ℂ) + ((-T n : ℝ) : ℂ) * I)‖ ≤ C * |T n| ^ (13 : ℝ)

/-- The paired Hadamard identity implies the corrected good-height sequence bound. -/
theorem goodSequenceBound_of_xiLogDerivSum (hH : XiLogDerivSum) : GoodSequenceBound := by
  obtain ⟨C, hCpos, hbound⟩ := exists_logDeriv_zeta_good_bound hH
  obtain ⟨N, hN4, hN⟩ := goodHeight_exists_ge
  have hex : ∀ n : ℕ, ∃ T : ℝ, (n : ℝ) + N + 1 ≤ T ∧ 4 ≤ T ∧ GoodHeight T := by
    intro n
    obtain ⟨T, hT1, hT2, hTg⟩ := hN ((n : ℝ) + N + 1) (by push_cast; linarith)
    exact ⟨T, hT1, by linarith, hTg⟩
  let T : ℕ → ℝ := fun n => Classical.choose (hex n)
  have hTspec : ∀ n : ℕ, (n : ℝ) + N + 1 ≤ T n ∧ 4 ≤ T n ∧ GoodHeight (T n) :=
    fun n => Classical.choose_spec (hex n)
  have hTge : ∀ n : ℕ, (n : ℝ) + N + 1 ≤ T n := fun n => (hTspec n).1
  have hT4 : ∀ n : ℕ, 4 ≤ T n := fun n => (hTspec n).2.1
  have hTgood : ∀ n : ℕ, GoodHeight (T n) := fun n => (hTspec n).2.2
  refine ⟨T, ?_, C, hCpos, fun n => ⟨hT4 n, hTgood n, fun σ hσ1 hσ2 => ?_⟩⟩
  · apply Filter.tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n
      have h1 := hTge n
      have h2 : (0:ℝ) ≤ N + 1 := by linarith
      linarith
    · exact tendsto_natCast_atTop_atTop
  · have hTpos : 0 < T n := by linarith [hT4 n]
    have hTabs : |T n| = T n := abs_of_pos hTpos
    constructor
    · have him : (((σ : ℂ) + (T n : ℂ) * I).im) = T n := by simp
      have h1 := hbound ((σ : ℂ) + (T n : ℂ) * I) (by simpa using hσ1)
        (by simpa using hσ2) (by rw [him, hTabs]; linarith [hT4 n]) (fun ρ hρ => by
          have hgood := hTgood n ρ hρ
          have h3 : |T n - (|ρ.im|)| ≤ |T n - ρ.im| := by
            have ha := abs_sub_abs_le_abs_sub (T n) ρ.im
            have hb := abs_sub_abs_le_abs_sub ρ.im (T n)
            rw [abs_sub_comm ρ.im (T n)] at hb
            rw [hTabs] at ha hb
            rw [abs_le]
            constructor <;> linarith
          have h2 : |T n - ρ.im| ≤ ‖(σ : ℂ) + (T n : ℂ) * I - ρ‖ := by
            have := abs_im_sub_le_norm_sub ((σ : ℂ) + (T n : ℂ) * I) ρ
            simpa [him] using this
          rw [him, hTabs]
          exact le_trans hgood (le_trans h3 h2))
      simpa [him, hTabs] using h1
    · have him : (((σ : ℂ) + ((-T n : ℝ) : ℂ) * I).im) = -T n := by simp
      have h1 := hbound ((σ : ℂ) + ((-T n : ℝ) : ℂ) * I) (by simpa using hσ1)
        (by simpa using hσ2) (by rw [him, abs_neg, hTabs]; linarith [hT4 n]) (fun ρ hρ => by
          have hgood := hTgood n ρ hρ
          have h3 : |T n - (|ρ.im|)| ≤ |T n + ρ.im| := by
            rcases le_total 0 ρ.im with hγ | hγ
            · rw [abs_of_nonneg hγ]
              have hpos2 : |T n + ρ.im| = T n + ρ.im := abs_of_nonneg (by linarith)
              rw [hpos2, abs_le]
              constructor <;> linarith
            · rw [abs_of_nonpos hγ]
              have : T n - -ρ.im = T n + ρ.im := by ring
              rw [this]
          have h2 : |T n + ρ.im| ≤ ‖(σ : ℂ) + ((-T n : ℝ) : ℂ) * I - ρ‖ := by
            have := abs_im_sub_le_norm_sub ((σ : ℂ) + ((-T n : ℝ) : ℂ) * I) ρ
            rw [him] at this
            have hneg : |-T n - ρ.im| = |T n + ρ.im| := by
              rw [← abs_neg (-T n - ρ.im)]
              congr 1; ring
            rw [hneg] at this
            exact this
          rw [him, abs_neg, hTabs]
          exact le_trans hgood (le_trans h3 h2))
      simpa [him, hTabs] using h1

/-- **Multiplicity-corrected explicit formula from the paired Hadamard identity.** -/
theorem explicitFormula31Mult_of_xiLogDerivSum (hH : XiLogDerivSum) :
    WeilCritLineRe.ExplicitFormula31Mult :=
  WeilCritLineRe.explicitFormula31Mult_of_multZeroCounting_contourMult
    WeilCritLineRe.multZeroCountingBound_unconditional
    (contourShiftMult_of_xiLogDerivSum hH)

/-- Literal explicit formula from the paired Hadamard identity, assuming simplicity of zeros. -/
theorem explicitFormula31_of_xiLogDerivSum_simple (hH : XiLogDerivSum)
    (hS : WeilCritLineRe.SimpleNontrivialZeros) : WeilEF.ExplicitFormula31 :=
  WeilCritLineRe.explicitFormula31_of_mult_of_simple hS
    (explicitFormula31Mult_of_xiLogDerivSum hH)

/-- **Corrected good-height formulation implies the contour shift**: a sequence of good
heights at which `ζ'/ζ` is polynomially bounded on `1/2 ≤ Re s ≤ 2` suffices for
`ContourShiftMult` (via the fixed-height rectangle identity and the unconditional
convergence of the contour error). -/
theorem contourShiftMult_of_goodSequenceBound (h : GoodSequenceBound) :
    WeilCritLineRe.ContourShiftMult := by
  obtain ⟨T, hTtend, C, hCpos, hTbd⟩ := h
  apply WeilCritLineDV.contourShiftMult_of_at_two
  intro g hg
  have hT4 : ∀ n : ℕ, 4 ≤ T n := fun n => (hTbd n).1
  have hTgood : ∀ n : ℕ, GoodHeight (T n) := fun n => (hTbd n).2.1
  have hbd : ∀ n : ℕ, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T n : ℂ) * I)‖ ≤ C * |T n| ^ (13 : ℝ) ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T n : ℝ) : ℂ) * I)‖ ≤ C * |T n| ^ (13 : ℝ) :=
    fun n => (hTbd n).2.2
  -- horizontal edges along the sequence
  let Y : ℝ → ℝ := fun t => T (Nat.floor t)
  have hYabs : ∀ t : ℝ, |Y t| = T (Nat.floor t) := by
    intro t
    have h1 : 0 ≤ T (Nat.floor t) := by linarith [hT4 (Nat.floor t)]
    exact abs_of_nonneg h1
  have hYtend : Tendsto (fun t : ℝ => |Y t|) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    have hR := hTtend.eventually (eventually_ge_atTop R)
    rw [eventually_atTop] at hR
    obtain ⟨n0, hn0⟩ := hR
    refine ⟨max 0 (max (n0 : ℝ) 0), fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have htn : (n0 : ℝ) ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
    have hfloor : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    have hge : n0 ≤ Nat.floor t := by
      by_contra hlt
      push Not at hlt
      have h1 : (Nat.floor t : ℕ) + 1 ≤ n0 := Nat.succ_le_of_lt hlt
      have h2 : ((Nat.floor t : ℕ) : ℝ) + 1 ≤ (n0 : ℝ) := by exact_mod_cast h1
      linarith
    rw [hYabs]
    exact hn0 (Nat.floor t) hge
  have hplus : Tendsto (fun t : ℝ => ∫ x in (1/2 : ℝ)..2,
      (-logDeriv riemannZeta ((x : ℂ) + (Y t : ℂ) * I)) *
        Phi g ((x : ℂ) + (Y t : ℂ) * I)) atTop (𝓝 0) := by
    apply WeilFourier.tendsto_horizontal_of_poly_bound_gen hg (a := 1/2) (b := 2)
      (C := C) (A := 13) (by norm_num) hCpos.le hYtend
    intro t ht σ hσ1 hσ2
    simpa only [Y] using (hbd (Nat.floor t) σ hσ1 hσ2).1
  have hminus : Tendsto (fun t : ℝ => ∫ x in (1/2 : ℝ)..2,
      (-logDeriv riemannZeta ((x : ℂ) + ((-Y t : ℝ) : ℂ) * I)) *
        Phi g ((x : ℂ) + ((-Y t : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    apply WeilFourier.tendsto_horizontal_of_poly_bound_gen hg (a := 1/2) (b := 2)
      (C := C) (A := 13) (by norm_num) hCpos.le (Y := fun t => -Y t)
    · simpa using hYtend
    · intro t ht σ hσ1 hσ2
      have h := (hbd (Nat.floor t) σ hσ1 hσ2).2
      simpa [Y, abs_neg] using h
  -- compose with `n ↦ (n : ℝ)`
  have hplus_nat : Tendsto (fun n : ℕ => ∫ x in (1/2 : ℝ)..2,
      (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * I)) *
        Phi g ((x : ℂ) + (T n : ℂ) * I)) atTop (𝓝 0) := by
    have h := hplus.comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards with n
    simp [Y, Nat.floor_natCast]
  have hminus_nat : Tendsto (fun n : ℕ => ∫ x in (1/2 : ℝ)..2,
      (-logDeriv riemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) *
        Phi g ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    have h := hminus.comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards with n
    simp [Y, Nat.floor_natCast]
  -- fixed-height rectangle identity
  have herr_eq : ∀ n : ℕ, WeilHeight.contourErrMult g 2 (T n) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∫ x in (1/2 : ℝ)..2,
            (-logDeriv riemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) *
              Phi g ((x : ℂ) + ((-T n : ℝ) : ℂ) * I))
          - (∫ x in (1/2 : ℝ)..2,
              (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * I)) *
                Phi g ((x : ℂ) + (T n : ℂ) * I))) := by
    intro n
    have hpos : 0 < T n := by linarith [hT4 n]
    have hnozero : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T n := by
      intro ρ hρ heq
      have hg := hTgood n ρ hρ
      rw [heq, sub_self, abs_zero] at hg
      have hpos' : 0 < T n ^ (-10 : ℝ) := Real.rpow_pos_of_pos hpos _
      linarith
    have h := WeilCSM.contour_identity_half hg (c := 2) (by norm_num) hpos hnozero
    simpa [WeilHeight.contourErrMult, WeilCSM.Flit] using h
  have hErrn : Tendsto (fun n : ℕ => WeilHeight.contourErrMult g 2 (T n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∫ x in (1/2 : ℝ)..2,
            (-logDeriv riemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) *
              Phi g ((x : ℂ) + ((-T n : ℝ) : ℂ) * I))
          - (∫ x in (1/2 : ℝ)..2,
              (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * I)) *
                Phi g ((x : ℂ) + (T n : ℂ) * I)))) atTop (𝓝 0) := by
      have h := (hminus_nat.sub hplus_nat).const_mul (-(1 / (2 * (Real.pi : ℂ) * Complex.I)))
      simpa using h
    exact hlim.congr (fun n => (herr_eq n).symm)
  -- pass from the good sequence to all heights
  obtain ⟨L, hL⟩ := WeilCritLineRe.exists_tendsto_contourErrorMult hg 2 (by norm_num)
  have hTL : Tendsto (fun n : ℕ => WeilHeight.contourErrMult g 2 (T n)) atTop (𝓝 L) := by
    have := hL.comp hTtend
    simpa [Function.comp_def, WeilHeight.contourErrMult] using this
  have hL0 : L = 0 := tendsto_nhds_unique hTL hErrn
  rw [hL0] at hL
  simpa [WeilCritLineDV.contourShiftMultError, WeilHeight.contourErrMult] using hL

end WeilZeroSum
