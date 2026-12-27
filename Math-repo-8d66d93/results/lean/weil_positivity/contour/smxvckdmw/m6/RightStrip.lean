import ThreeFourOne

/-!
# Unconditional polynomial bound on `ζ'/ζ` in the right part of the critical strip

Using Chebyshev's bound `ψ(x) ≤ (log 4 + 4) x` we prove the elementary estimate
`∑' n, Λ(n) n^{-σ} ≤ C / (σ - 1)` for `1 < σ ≤ 2`, and hence
`‖ζ'/ζ(σ + i T)‖ ≤ 32 (log 4 + 4) T^{1/2}` for `σ ≥ 1 + 1 / (2 log T)`, `T ≥ 2`.
-/

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilZeroFree

/-- Chebyshev's explicit constant. -/
noncomputable def chebC : ℝ := Real.log 4 + 4

lemma chebC_pos : 0 < chebC := by
  unfold chebC
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  linarith

/-- The real weight `Λ(n) n^{-σ}`. -/
noncomputable def w (σ : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)

lemma w_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ w σ n := by
  unfold w
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma w_zero (σ : ℝ) : w σ 0 = 0 := by
  simp [w]

lemma w_one (σ : ℝ) : w σ 1 = 0 := by
  simp [w]

/-- Block estimate over a dyadic interval `(2^j, 2^{j+1}]`. -/
lemma sum_Ioc_block_le (σ : ℝ) (hσ : 1 < σ) (j : ℕ) :
    ∑ n ∈ Finset.Ioc (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ), w σ n
      ≤ 2 * chebC * ((2 : ℝ) ^ (1 - σ)) ^ j := by
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
  have hbase_le : ∀ n ∈ Finset.Ioc (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ),
      (n : ℝ) ^ (-σ) ≤ ((2 : ℝ) ^ j) ^ (-σ) := by
    intro n hn
    have hn_gt : (2 ^ j : ℕ) < n := (Finset.mem_Ioc.mp hn).1
    have hle : ((2 : ℝ) ^ j) ≤ (n : ℝ) := by
      have h1 : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hn_gt)
      have h2 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
      rwa [h2] at h1
    exact Real.rpow_le_rpow_of_nonpos hpowpos hle (by linarith)
  have hsum_le : ∑ n ∈ Finset.Ioc (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ), w σ n
      ≤ (∑ n ∈ Finset.Ioc (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ),
            ArithmeticFunction.vonMangoldt n)
          * ((2 : ℝ) ^ j) ^ (-σ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n hn
    unfold w
    exact mul_le_mul_of_nonneg_left (hbase_le n hn) ArithmeticFunction.vonMangoldt_nonneg
  have hcheb : (∑ n ∈ Finset.Ioc (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ),
        ArithmeticFunction.vonMangoldt n)
      ≤ chebC * (2 : ℝ) ^ (j + 1) := by
    have hsub : Finset.Ioc (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ) ⊆ Finset.Icc 0 (2 ^ (j + 1) : ℕ) := by
      intro n hn
      rw [Finset.mem_Icc]
      exact ⟨Nat.zero_le _, (Finset.mem_Ioc.mp hn).2⟩
    have h1 : (∑ n ∈ Finset.Ioc (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ),
          ArithmeticFunction.vonMangoldt n)
        ≤ ∑ n ∈ Finset.Icc 0 (2 ^ (j + 1) : ℕ), ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have h2 : (∑ n ∈ Finset.Icc 0 (2 ^ (j + 1) : ℕ), ArithmeticFunction.vonMangoldt n)
        = Chebyshev.psi ((2 ^ (j + 1) : ℕ) : ℝ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have h3 : Chebyshev.psi ((2 ^ (j + 1) : ℕ) : ℝ)
        ≤ chebC * ((2 ^ (j + 1) : ℕ) : ℝ) :=
      Chebyshev.psi_le_const_mul_self (by positivity)
    have h4 : ((2 ^ (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by push_cast; ring
    calc (∑ n ∈ Finset.Ioc (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ),
          ArithmeticFunction.vonMangoldt n)
        ≤ Chebyshev.psi ((2 ^ (j + 1) : ℕ) : ℝ) := by rw [← h2]; exact h1
      _ ≤ chebC * ((2 ^ (j + 1) : ℕ) : ℝ) := h3
      _ = chebC * (2 : ℝ) ^ (j + 1) := by rw [h4]
  have halg : (chebC * (2 : ℝ) ^ (j + 1)) * (((2 : ℝ) ^ j) ^ (-σ))
      = 2 * chebC * ((2 : ℝ) ^ (1 - σ)) ^ j := by
    have hsplit : (((2 : ℝ) ^ j) ^ (-σ)) = (2 : ℝ) ^ (-(σ * (j : ℝ))) := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hsplit2 : ((2 : ℝ) ^ (1 - σ)) ^ j = (2 : ℝ) ^ ((1 - σ) * (j : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - σ)) j,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ ((j : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, pow_succ]
      norm_num
    have hmain : (2 : ℝ) ^ ((j : ℝ) + 1) * (2 : ℝ) ^ (-(σ * (j : ℝ)))
        = 2 * (2 : ℝ) ^ ((1 - σ) * (j : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [show (j : ℝ) + 1 + -(σ * (j : ℝ)) = 1 + ((1 - σ) * (j : ℝ)) by ring]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [show (2 : ℝ) ^ (1 : ℝ) = 2 by norm_num]
    rw [hsplit, hsplit2, hpow]
    calc chebC * (2 : ℝ) ^ ((j : ℝ) + 1) * (2 : ℝ) ^ (-(σ * (j : ℝ)))
        = chebC * ((2 : ℝ) ^ ((j : ℝ) + 1) * (2 : ℝ) ^ (-(σ * (j : ℝ)))) := by ring
      _ = chebC * (2 * (2 : ℝ) ^ ((1 - σ) * (j : ℝ))) := by rw [hmain]
      _ = 2 * chebC * (2 : ℝ) ^ ((1 - σ) * (j : ℝ)) := by ring
  calc ∑ n ∈ Finset.Ioc (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ), w σ n
      ≤ (∑ n ∈ Finset.Ioc (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ),
            ArithmeticFunction.vonMangoldt n) * ((2 : ℝ) ^ j) ^ (-σ) := hsum_le
    _ ≤ (chebC * (2 : ℝ) ^ (j + 1)) * ((2 : ℝ) ^ j) ^ (-σ) := by
        apply mul_le_mul_of_nonneg_right hcheb
        exact Real.rpow_nonneg (le_of_lt hpowpos) _
    _ = 2 * chebC * ((2 : ℝ) ^ (1 - σ)) ^ j := halg

/-- Splitting `Icc 0 b` at `a ≤ b`. -/
lemma sum_Icc_split (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc 0 b, f n = ∑ n ∈ Finset.Icc 0 a, f n + ∑ n ∈ Finset.Ioc a b, f n := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      have h1 : ∑ n ∈ Finset.Icc 0 (b + 1), f n = ∑ n ∈ Finset.Icc 0 b, f n + f (b + 1) :=
        Finset.sum_Icc_succ_top (by omega : 0 ≤ b + 1) f
      rw [h1, ih]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hIoc : Finset.Ioc a (a + 1) = {a + 1} := by
          ext x; simp [Finset.mem_Ioc]
        rw [hIoc]
        simp
      · have hIoc : Finset.Ioc a (b + 1) = Finset.Ioc a b ∪ {b + 1} := by
          ext x; simp [Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Ioc a b) ({b + 1} : Finset ℕ) := by
          rw [Finset.disjoint_singleton_right]
          intro hmem
          have := (Finset.mem_Ioc.mp hmem).2
          omega
        rw [hIoc, Finset.sum_union hdisj, Finset.sum_singleton]
        ring

/-- Partial sums of the dyadic block decomposition. -/
lemma sum_Icc_pow_two_le (σ : ℝ) (hσ : 1 < σ) (K : ℕ) :
    ∑ n ∈ Finset.Icc 0 (2 ^ (K + 1) : ℕ), w σ n
      ≤ 2 * chebC * ∑ j ∈ Finset.range (K + 1), ((2 : ℝ) ^ (1 - σ)) ^ j := by
  induction K with
  | zero =>
      have h2 : (2 ^ (0 + 1) : ℕ) = 2 := by norm_num
      rw [h2]
      have hsplit' := sum_Icc_split (w σ) (a := 1) (b := 2) (by norm_num)
      rw [hsplit']
      have hIcc1 : (Finset.Icc 0 1 : Finset ℕ) = {0, 1} := by decide
      rw [hIcc1, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), w_zero, w_one, zero_add]
      rw [Finset.sum_range_one, pow_zero, mul_one]
      simpa using sum_Ioc_block_le σ hσ 0
  | succ K ih =>
      have hKle : (2 ^ (K + 1) : ℕ) ≤ 2 ^ (K + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsplit' := sum_Icc_split (w σ) hKle
      rw [hsplit']
      have hblock := sum_Ioc_block_le σ hσ (K + 1)
      have hsum : ∑ j ∈ Finset.range (K + 2), ((2 : ℝ) ^ (1 - σ)) ^ j
          = ∑ j ∈ Finset.range (K + 1), ((2 : ℝ) ^ (1 - σ)) ^ j
            + ((2 : ℝ) ^ (1 - σ)) ^ (K + 1) := by
        have := Finset.sum_range_succ (fun j => ((2 : ℝ) ^ (1 - σ)) ^ j) (K + 1)
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
      rw [show K + 2 = K + 1 + 1 by omega, hsum]
      have hih := ih
      nlinarith [hih, hblock]

/-- Geometric bound for the block series. -/
lemma geom_sum_range_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), r ^ j ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  have h := geom_sum_mul_neg r (K + 1)
  have hpow : 0 ≤ r ^ (K + 1) := pow_nonneg hr0 _
  have hle : (∑ j ∈ Finset.range (K + 1), r ^ j) * (1 - r) ≤ 1 := by
    rw [h]; linarith
  rwa [le_div_iff₀ hpos]

/-- Elementary bound `log T ≤ 2 T^{1/2}` for `T ≥ 2`. -/
lemma log_le_two_mul_sqrt {T : ℝ} (hT : 2 ≤ T) : Real.log T ≤ 2 * T ^ (1 / 2 : ℝ) := by
  have hTpos : 0 < T := by linarith
  have hsqrtpos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hlog : Real.log T = 2 * Real.log (Real.sqrt T) := by
    rw [Real.log_sqrt (le_of_lt hTpos)]
    ring
  have hle : Real.log (Real.sqrt T) ≤ Real.sqrt T - 1 :=
    Real.log_le_sub_one_of_pos hsqrtpos
  have hge1 : 1 ≤ Real.sqrt T := (Real.one_le_sqrt).mpr (by linarith)
  have hsq : Real.sqrt T = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
  have hle2 : Real.log (Real.sqrt T) ≤ T ^ (1 / 2 : ℝ) - 1 := by
    rw [← hsq]; exact hle
  rw [hlog]
  linarith

/-- Quantitative Dirichlet-sum bound: `∑' n, Λ(n) n^{-σ} ≤ 8 (log 4 + 4)/(σ - 1)`
for `1 < σ ≤ 2`. -/
theorem tsum_w_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    ∑' n : ℕ, w σ n ≤ 8 * chebC / (σ - 1) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith [Real.log_two_gt_d9]
  have hr0 : 0 ≤ (2 : ℝ) ^ (1 - σ) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ) ^ (1 - σ) < 1 := by
    have hpos : (0 : ℝ) < 2 := by norm_num
    rw [Real.rpow_def_of_pos hpos]
    apply Real.exp_lt_one_iff.mpr
    nlinarith
  have hgap : (σ - 1) / 4 ≤ 1 - (2 : ℝ) ^ (1 - σ) := by
    have hpos2 : (0 : ℝ) < 2 := by norm_num
    set x : ℝ := (σ - 1) * Real.log 2 with hxdef
    have hx0 : 0 ≤ x := mul_nonneg (by linarith) (by linarith)
    have hx1 : x ≤ 1 := by
      have h1 : σ - 1 ≤ 1 := by linarith
      nlinarith [Real.log_two_gt_d9, hlog2le1]
    have h2exp : (2 : ℝ) ^ (σ - 1) = Real.exp x := by
      rw [Real.rpow_def_of_pos hpos2]
      congr 1
      ring
    have hge : 1 + x ≤ (2 : ℝ) ^ (σ - 1) := by
      rw [h2exp]
      simpa [add_comm] using Real.add_one_le_exp x
    have h2sigma : (2 : ℝ) ^ σ = 2 * (2 : ℝ) ^ (σ - 1) := by
      rw [show σ = 1 + (σ - 1) by ring, Real.rpow_add hpos2]
      norm_num
    have hr_eq : (2 : ℝ) ^ (1 - σ) = 2 / (2 : ℝ) ^ σ := by
      rw [show (1 : ℝ) - σ = (1 : ℝ) + (-σ) by ring, Real.rpow_add hpos2]
      rw [show (2 : ℝ) ^ (1 : ℝ) = 2 by norm_num, Real.rpow_neg (le_of_lt hpos2)]
      ring
    have h2sig_pos : 0 < (2 : ℝ) ^ σ := Real.rpow_pos_of_pos hpos2 σ
    have hfrac : 2 / (2 : ℝ) ^ σ ≤ 1 / (1 + x) := by
      rw [div_le_div_iff₀ h2sig_pos (by linarith : 0 < 1 + x)]
      rw [h2sigma]
      nlinarith
    have h2 : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp; ring
    have h3 : x / (1 + x) ≥ x / 2 := by
      apply div_le_div_of_nonneg_left hx0 (by positivity) (by linarith)
    have h4 : x / 2 ≥ (σ - 1) / 4 := by rw [hxdef]; nlinarith
    rw [hr_eq]
    linarith
  have hsum_range : ∀ N : ℕ, ∑ i ∈ Finset.range N, w σ i ≤ 8 * chebC / (σ - 1) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · rw [Finset.range_zero, Finset.sum_empty]
      have hc := chebC_pos
      positivity
    · have hsub : Finset.range N ⊆ Finset.Icc 0 (2 ^ (N + 1) : ℕ) := by
        intro n hn
        rw [Finset.mem_range] at hn
        rw [Finset.mem_Icc]
        refine ⟨Nat.zero_le _, ?_⟩
        have h1 : n + 1 ≤ N := hn
        have h2 : N < 2 ^ N := Nat.lt_two_pow_self
        have h3 : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hle1 : ∑ i ∈ Finset.range N, w σ i ≤
          ∑ i ∈ Finset.Icc 0 (2 ^ (N + 1) : ℕ), w σ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => w_nonneg σ i)
      have hK := sum_Icc_pow_two_le σ hσ1 N
      have hgeom := geom_sum_range_le ((2 : ℝ) ^ (1 - σ)) hr0 hr1 N
      have hone : 1 / (1 - (2 : ℝ) ^ (1 - σ)) ≤ 4 / (σ - 1) := by
        have hpos1 : 0 < 1 - (2 : ℝ) ^ (1 - σ) := by linarith
        have hposσ : 0 < σ - 1 := by linarith
        rw [div_le_div_iff₀ hpos1 hposσ]
        nlinarith
      calc ∑ i ∈ Finset.range N, w σ i
          ≤ ∑ i ∈ Finset.Icc 0 (2 ^ (N + 1) : ℕ), w σ i := hle1
        _ ≤ 2 * chebC * ∑ j ∈ Finset.range (N + 1), ((2 : ℝ) ^ (1 - σ)) ^ j := hK
        _ ≤ 2 * chebC * (1 / (1 - (2 : ℝ) ^ (1 - σ))) := by
              apply mul_le_mul_of_nonneg_left hgeom
              have := chebC_pos
              positivity
        _ ≤ 2 * chebC * (4 / (σ - 1)) := by
              apply mul_le_mul_of_nonneg_left hone
              have := chebC_pos
              positivity
        _ = 8 * chebC / (σ - 1) := by ring
  exact Real.tsum_le_of_sum_range_le (w_nonneg σ) hsum_range

/-- **Unconditional right-strip bound**: for `T ≥ 2` and `σ ≥ 1 + 1/(2 log T)`,
`‖ζ'/ζ(σ + i T)‖ ≤ 32 (log 4 + 4) T^{1/2}`. -/
theorem norm_logDeriv_le_right {σ T : ℝ} (hT : 2 ≤ T)
    (hσ : 1 + 1 / (2 * Real.log T) ≤ σ) :
    ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖
      ≤ 32 * chebC * T ^ (1 / 2 : ℝ) := by
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hσ1 : 1 < σ := by
    have : 0 < 1 / (2 * Real.log T) := by positivity
    linarith
  have hsum : ∑' n : ℕ, w σ n ≤ 16 * chebC * Real.log T := by
    by_cases hσle : σ ≤ 2
    · have hle := tsum_w_le hσ1 hσle
      have hinv : 1 / (σ - 1) ≤ 2 * Real.log T := by
        rw [div_le_iff₀ (by linarith : 0 < σ - 1)]
        have ha : 1 / (2 * Real.log T) ≤ σ - 1 := by linarith
        have h2log : 0 < 2 * Real.log T := by positivity
        rw [div_le_iff₀ h2log] at ha
        linarith
      calc ∑' n : ℕ, w σ n ≤ 8 * chebC / (σ - 1) := hle
        _ = 8 * chebC * (1 / (σ - 1)) := by ring
        _ ≤ 8 * chebC * (2 * Real.log T) := by
              apply mul_le_mul_of_nonneg_left hinv
              have := chebC_pos; positivity
        _ = 16 * chebC * Real.log T := by ring
    · push_neg at hσle
      have hsumm2 : Summable (fun n : ℕ => w 2 n) := by
        have hs := summable_term_fΛ (s := (2 : ℂ)) (by norm_num)
        refine hs.norm.congr (fun n => ?_)
        rw [LSeries.norm_term_eq]
        by_cases hn : n = 0
        · simp [hn, w]
        · rw [if_neg hn]
          simp [fΛ, w, Complex.norm_real, Real.norm_eq_abs,
            ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg, div_eq_mul_inv]
      have hmono : ∀ n : ℕ, w σ n ≤ w 2 n := by
        intro n
        by_cases hn : n = 0
        · simp [w, hn]
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
          unfold w
          apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hsummσ : Summable (fun n : ℕ => w σ n) :=
        Summable.of_nonneg_of_le (fun n => w_nonneg σ n) hmono hsumm2
      have hle2 := tsum_w_le (σ := 2) (by norm_num) le_rfl
      have hmono_tsum : ∑' n : ℕ, w σ n ≤ ∑' n : ℕ, w 2 n :=
        Summable.tsum_le_tsum hmono hsummσ hsumm2
      have hlogg : (1 / 2 : ℝ) ≤ Real.log T := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
        linarith [Real.log_two_gt_d9]
      calc ∑' n : ℕ, w σ n ≤ ∑' n : ℕ, w 2 n := hmono_tsum
        _ ≤ 8 * chebC / (2 - 1) := hle2
        _ = 8 * chebC := by norm_num
        _ ≤ 16 * chebC * Real.log T := by
              have := chebC_pos; nlinarith
  calc ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖
      ≤ ∑' n : ℕ, w σ n := by
        simpa [w] using norm_logDeriv_le_sum (σ := σ) (t := T) hσ1
    _ ≤ 16 * chebC * Real.log T := hsum
    _ ≤ 16 * chebC * (2 * T ^ (1 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt hT)
          have := chebC_pos; positivity
    _ = 32 * chebC * T ^ (1 / 2 : ℝ) := by ring

end WeilZeroFree
