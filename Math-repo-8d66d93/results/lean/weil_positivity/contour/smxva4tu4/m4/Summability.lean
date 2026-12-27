import ZeroCounting
import Xi

set_option maxHeartbeats 800000

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilHadamard

open WeilEF WeilZeroConv

/-- All nontrivial zeros of `ζ` are simple (open conjecture, isolated as a hypothesis). -/
def AllNontrivialZerosSimple : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → analyticOrderNatAt riemannZeta ρ = 1

lemma geom_weight_sum_eq (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2 : ℝ) ^ k)
      = 3 - ((n : ℝ) + 3) / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · rw [Finset.sum_Icc_succ_top (by omega)]
      rw [ih]
      have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
      have hnz : (2 : ℝ) ^ n ≠ 0 := by positivity
      rw [hpow]
      push_cast
      field_simp [hnz]
      ring

lemma geom_weight_sum_le (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2 : ℝ) ^ k) ≤ 3 := by
  rw [geom_weight_sum_eq]
  have hnonneg : 0 ≤ ((n : ℝ) + 3) / (2 : ℝ) ^ n := by positivity
  linarith

lemma shell_sum_le {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hN : ∀ T : ℝ, 2 ≤ T → ((zeroSet T).card : ℝ) ≤ C0 * T * Real.log T)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (k + 1)) \ zeroSet ((2 : ℝ) ^ k), (1 : ℝ) / ‖ρ‖ ^ 2
      ≤ 2 * C0 * ((k : ℝ) + 1) / (2 : ℝ) ^ k := by
  set B : ℝ := (2 : ℝ) ^ k with hBdef
  have hBpos : 0 < B := by positivity
  have hpoint : ∀ ρ ∈ zeroSet ((2 : ℝ) ^ (k + 1)) \ zeroSet ((2 : ℝ) ^ k),
      (1 : ℝ) / ‖ρ‖ ^ 2 ≤ 1 / B ^ 2 := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    have hgt : B < ‖ρ‖ := by
      by_contra hle
      push Not at hle
      apply hρ.2
      rw [mem_zeroSet]
      refine ⟨?_, (mem_zeroSet.mp hρ.1).2⟩
      simpa [Metric.mem_closedBall, dist_zero_right, hBdef] using hle
    have hpos : 0 < ‖ρ‖ := by linarith
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  calc ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (k + 1)) \ zeroSet ((2 : ℝ) ^ k), (1 : ℝ) / ‖ρ‖ ^ 2
      ≤ ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (k + 1)) \ zeroSet ((2 : ℝ) ^ k), (1 : ℝ) / B ^ 2 :=
        Finset.sum_le_sum (fun ρ hρ => hpoint ρ hρ)
    _ = ((zeroSet ((2 : ℝ) ^ (k + 1)) \ zeroSet ((2 : ℝ) ^ k)).card : ℝ) * (1 / B ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((zeroSet ((2 : ℝ) ^ (k + 1))).card : ℝ) * (1 / B ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    _ ≤ (2 * C0 * ((k : ℝ) + 1) * B) * (1 / B ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h := card_zeroSet_pow_le hC0 hN hk
        simpa [hBdef, show (k + 1 : ℕ) = k + 1 from rfl] using h
    _ = 2 * C0 * ((k : ℝ) + 1) / B := by
        field_simp [hBpos.ne']
    _ = 2 * C0 * ((k : ℝ) + 1) / (2 : ℝ) ^ k := by rw [hBdef]

lemma sum_zeroSet_pow_le {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hN : ∀ T : ℝ, 2 ≤ T → ((zeroSet T).card : ℝ) ≤ C0 * T * Real.log T) (n : ℕ) :
    ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 1)), (1 : ℝ) / ‖ρ‖ ^ 2
      ≤ (∑ ρ ∈ zeroSet 2, (1 : ℝ) / ‖ρ‖ ^ 2)
        + 2 * C0 * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2 : ℝ) ^ k := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hsub : zeroSet ((2 : ℝ) ^ (n + 1)) ⊆ zeroSet ((2 : ℝ) ^ (n + 2)) := by
      apply zeroSet_mono
      apply pow_le_pow_right₀ (by norm_num) (by omega)
    have hsplit : ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 2)), (1 : ℝ) / ‖ρ‖ ^ 2
        = ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 1)), (1 : ℝ) / ‖ρ‖ ^ 2
          + ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 2)) \ zeroSet ((2 : ℝ) ^ (n + 1)),
              (1 : ℝ) / ‖ρ‖ ^ 2 := by
      rw [← Finset.sum_sdiff hsub]
      ring
    have hpow : n + 2 = (n + 1) + 1 := by omega
    have hIcc : ∑ k ∈ Finset.Icc 1 (n + 1), ((k : ℝ) + 1) / (2 : ℝ) ^ k
        = (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2 : ℝ) ^ k)
          + ((↑(n + 1) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hshell : ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 2)) \ zeroSet ((2 : ℝ) ^ (n + 1)),
        (1 : ℝ) / ‖ρ‖ ^ 2 ≤ 2 * C0 * ((↑(n + 1) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
      have h := shell_sum_le hC0 hN (k := n + 1) (by omega)
      rwa [← hpow] at h
    calc ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 2)), (1 : ℝ) / ‖ρ‖ ^ 2
        = ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 1)), (1 : ℝ) / ‖ρ‖ ^ 2
          + ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 2)) \ zeroSet ((2 : ℝ) ^ (n + 1)),
              (1 : ℝ) / ‖ρ‖ ^ 2 := hsplit
      _ ≤ ((∑ ρ ∈ zeroSet 2, (1 : ℝ) / ‖ρ‖ ^ 2)
            + 2 * C0 * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2 : ℝ) ^ k)
          + 2 * C0 * ((↑(n + 1) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
          exact add_le_add ih hshell
      _ = (∑ ρ ∈ zeroSet 2, (1 : ℝ) / ‖ρ‖ ^ 2)
            + 2 * C0 * ∑ k ∈ Finset.Icc 1 (n + 1), ((k : ℝ) + 1) / (2 : ℝ) ^ k := by
          rw [hIcc]
          ring

/-- Effective dyadic bound for `∑_{|ρ|≤T} 1/|ρ|^2` from the zero counting bound. -/
lemma sum_inv_sq_zeroSet_le (hZC : ZeroCountingBound) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ zeroSet T, (1 : ℝ) / ‖ρ‖ ^ 2 ≤ K := by
  obtain ⟨C0, hC0pos, hN⟩ := hZC
  let K0 : ℝ := ∑ ρ ∈ zeroSet 2, (1 : ℝ) / ‖ρ‖ ^ 2
  have hK0nn : 0 ≤ K0 := by
    apply Finset.sum_nonneg
    intro ρ _
    positivity
  refine ⟨K0 + 6 * C0, by positivity, fun T hT => ?_⟩
  obtain ⟨m, hm1, hm2⟩ := exists_dyadic_interval hT
  have hTle : T ≤ (2 : ℝ) ^ (m + 2) := le_of_lt hm2
  have hsub : zeroSet T ⊆ zeroSet ((2 : ℝ) ^ (m + 2)) := zeroSet_mono hTle
  have hsum_le : ∑ ρ ∈ zeroSet T, (1 : ℝ) / ‖ρ‖ ^ 2
      ≤ ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (m + 2)), (1 : ℝ) / ‖ρ‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro ρ _ _
    positivity
  have hpow := sum_zeroSet_pow_le hC0pos.le hN (m + 1)
  have hgeom := geom_weight_sum_le (m + 1)
  have hC0nn : 0 ≤ 2 * C0 := by positivity
  calc ∑ ρ ∈ zeroSet T, (1 : ℝ) / ‖ρ‖ ^ 2
      ≤ ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (m + 2)), (1 : ℝ) / ‖ρ‖ ^ 2 := hsum_le
    _ ≤ K0 + 2 * C0 * ∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ) + 1) / (2 : ℝ) ^ k := hpow
    _ ≤ K0 + 2 * C0 * 3 := by
        have hmul : 2 * C0 * (∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ) + 1) / (2 : ℝ) ^ k) ≤ 2 * C0 * 3 :=
          mul_le_mul_of_nonneg_left hgeom hC0nn
        linarith
    _ = K0 + 6 * C0 := by ring

end WeilHadamard

namespace WeilHadamard

open WeilEF WeilZeroConv

lemma nontrivialZero_ne_zero {ρ : ℂ} (hρ : NontrivialZero ρ) : ρ ≠ 0 := by
  intro h0
  rw [h0] at hρ
  have hζ := hρ.zeta_eq_zero
  simp [riemannZeta_zero] at hζ

/-- Summability of `1/|ρ|^2` over all nontrivial zeros, from the zero counting bound. -/
lemma summable_inv_norm_sq_zeros (hZC : ZeroCountingBound) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then (1 : ℝ) / ‖ρ‖ ^ 2 else 0) := by
  obtain ⟨K, hKnn, hK⟩ := sum_inv_sq_zeroSet_le hZC
  apply summable_of_sum_le (c := K)
  · intro ρ
    dsimp only
    split_ifs <;> positivity
  · intro u
    let U : Finset ℂ := u.filter (fun ρ => NontrivialZero ρ)
    have hsum_eq : ∑ ρ ∈ u, (if NontrivialZero ρ then (1 : ℝ) / ‖ρ‖ ^ 2 else 0)
        = ∑ ρ ∈ U, (1 : ℝ) / ‖ρ‖ ^ 2 := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    let T : ℝ := max 2 (∑ ρ ∈ U, ‖ρ‖)
    have hT : 2 ≤ T := le_max_left _ _
    have hUsub : U ⊆ zeroSet T := by
      intro ρ hρU
      have hρ := Finset.mem_filter.mp hρU
      rw [mem_zeroSet]
      refine ⟨?_, hρ.2⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle : ‖ρ‖ ≤ ∑ σ ∈ U, ‖σ‖ :=
        Finset.single_le_sum (fun σ _ => norm_nonneg σ) hρU
      exact hle.trans (le_max_right _ _)
    calc ∑ ρ ∈ U, (1 : ℝ) / ‖ρ‖ ^ 2
        ≤ ∑ ρ ∈ zeroSet T, (1 : ℝ) / ‖ρ‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hUsub
          intro ρ _ _
          positivity
      _ ≤ K := hK T hT

lemma summable_inv_one_add_norm_sq_zeros (hZC : ZeroCountingBound) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then (1 : ℝ) / (1 + ‖ρ‖ ^ 2) else 0) := by
  have hbase := summable_inv_norm_sq_zeros hZC
  refine Summable.of_nonneg_of_le
    (f := fun ρ : ℂ => if NontrivialZero ρ then (1 : ℝ) / ‖ρ‖ ^ 2 else 0)
    (g := fun ρ : ℂ => if NontrivialZero ρ then (1 : ℝ) / (1 + ‖ρ‖ ^ 2) else 0) ?_ ?_ hbase
  · intro ρ; split_ifs <;> positivity
  · intro ρ
    by_cases h : NontrivialZero ρ
    · simp only [h, if_true]
      have hne := nontrivialZero_ne_zero h
      have hpos : 0 < ‖ρ‖ ^ 2 := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · simp [h]

lemma norm_Phi_le_zeroSet {g : ℝ → ℝ} (hg : EvenRealTest g) {Cf : ℝ} (hCfnn : 0 ≤ Cf)
    (hCf : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖Phi g s‖ ≤ Cf / (1 + s.im ^ 2))
    {ρ : ℂ} (hρ : NontrivialZero ρ) :
    ‖Phi g ρ‖ ≤ 2 * Cf / (1 + ‖ρ‖ ^ 2) := by
  have hre0 : 0 ≤ ρ.re := (nontrivialZero_re_pos hρ).le
  have hre1 : ρ.re ≤ 1 := (nontrivialZero_re_lt_one hρ).le
  have h := hCf ρ hre0 hre1
  have hsq : ‖ρ‖ ^ 2 ≤ 1 + ρ.im ^ 2 := by
    have hre_sq : ρ.re ^ 2 ≤ 1 := by
      have habs : |ρ.re| ≤ 1 := by rw [abs_of_nonneg hre0]; exact hre1
      nlinarith [sq_abs ρ.re]
    have hnorm : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith
  have hden : 0 < 1 + ρ.im ^ 2 := by positivity
  have hden2 : 0 < 1 + ‖ρ‖ ^ 2 := by positivity
  have hle : 1 / (1 + ρ.im ^ 2) ≤ 2 / (1 + ‖ρ‖ ^ 2) := by
    rw [div_le_div_iff₀ hden hden2]
    nlinarith
  calc ‖Phi g ρ‖ ≤ Cf / (1 + ρ.im ^ 2) := h
    _ = Cf * (1 / (1 + ρ.im ^ 2)) := by rw [div_eq_mul_inv, one_div]
    _ ≤ Cf * (2 / (1 + ‖ρ‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left hle hCfnn
    _ = 2 * Cf / (1 + ‖ρ‖ ^ 2) := by ring

lemma summable_zero_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) (hZC : ZeroCountingBound) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then Phi g ρ else 0) := by
  obtain ⟨Cf, hCfnn, hCf⟩ := norm_Phi_le hg
  have hwt := summable_inv_one_add_norm_sq_zeros hZC
  apply Summable.of_norm_bounded (g := fun ρ : ℂ => (2 * Cf) * (if NontrivialZero ρ then (1 : ℝ) / (1 + ‖ρ‖ ^ 2) else 0))
  · exact hwt.mul_left (2 * Cf)
  · intro ρ
    by_cases h : NontrivialZero ρ
    · simp only [h, if_true]
      have hb := norm_Phi_le_zeroSet hg hCfnn hCf h
      calc ‖Phi g ρ‖ ≤ 2 * Cf / (1 + ‖ρ‖ ^ 2) := hb
        _ = (2 * Cf) * (1 / (1 + ‖ρ‖ ^ 2)) := by rw [div_eq_mul_inv, one_div]
    · simp [h]

/-- If `f` vanishes outside the nontrivial zeros and is summable over `ℂ`, then its sums over
`zeroSet T` converge to the full sum. -/
lemma tendsto_sum_zeroSet_of_summable {f : ℂ → ℂ} (hf : Summable f)
    (hsupp : ∀ ρ : ℂ, ¬ NontrivialZero ρ → f ρ = 0) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, f ρ) atTop (𝓝 (∑' ρ, f ρ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum : Tendsto (fun s : Finset ℂ => ∑ ρ ∈ s, f ρ) atTop (𝓝 (∑' ρ, f ρ)) := hf.hasSum
  rw [Metric.tendsto_atTop] at hsum
  obtain ⟨F, hF⟩ := hsum ε hε
  let R : ℝ := max 2 (∑ ρ ∈ F, ‖ρ‖)
  refine ⟨R, fun T hT => ?_⟩
  have hFsub : F ⊆ zeroSet T ∪ F := Finset.subset_union_right
  have hdist := hF (zeroSet T ∪ F) hFsub
  -- the extra terms from F vanish
  have hvanish : ∀ ρ ∈ F, ρ ∉ zeroSet T → f ρ = 0 := by
    intro ρ hρF hρnot
    by_contra hfne
    have hnt : NontrivialZero ρ := by
      by_contra hnot
      exact hfne (hsupp ρ hnot)
    have hnorm : ‖ρ‖ ≤ T := by
      have hle : ‖ρ‖ ≤ ∑ σ ∈ F, ‖σ‖ :=
        Finset.single_le_sum (fun σ _ => norm_nonneg σ) hρF
      have hle2 : (∑ σ ∈ F, ‖σ‖) ≤ R := le_max_right _ _
      linarith
    exact hρnot (mem_zeroSet.mpr ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm, hnt⟩)
  have hsum_union : ∑ ρ ∈ zeroSet T ∪ F, f ρ = ∑ ρ ∈ zeroSet T, f ρ := by
    have hunion : zeroSet T ∪ F = zeroSet T ∪ (F \ zeroSet T) := by
      ext x; simp
    have hdisj : Disjoint (zeroSet T) (F \ zeroSet T) := by
      rw [Finset.disjoint_left]
      intro x hx hxs
      rw [Finset.mem_sdiff] at hxs
      exact hxs.2 hx
    rw [hunion, Finset.sum_union hdisj]
    have hzero : ∑ ρ ∈ F \ zeroSet T, f ρ = 0 := by
      apply Finset.sum_eq_zero
      intro ρ hρ
      rw [Finset.mem_sdiff] at hρ
      exact hvanish ρ hρ.1 hρ.2
    rw [hzero, add_zero]
  rw [hsum_union] at hdist
  exact hdist

end WeilHadamard

namespace WeilHadamard

open WeilEF WeilZeroConv

/-- Extend a function by zero outside the nontrivial zeros; if it is `O((1+|ρ|²)⁻¹)` on
nontrivial zeros, then it is summable over `ℂ`. -/
lemma summable_zero_ext_of_bound (hZC : ZeroCountingBound) {h : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ρ : ℂ, NontrivialZero ρ → ‖h ρ‖ ≤ C / (1 + ‖ρ‖ ^ 2)) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then h ρ else 0) := by
  have hwt := summable_inv_one_add_norm_sq_zeros hZC
  apply Summable.of_norm_bounded
    (g := fun ρ : ℂ => C * (if NontrivialZero ρ then (1 : ℝ) / (1 + ‖ρ‖ ^ 2) else 0))
  · exact hwt.mul_left C
  · intro ρ
    by_cases hzero : NontrivialZero ρ
    · simp only [hzero, if_true]
      calc ‖h ρ‖ ≤ C / (1 + ‖ρ‖ ^ 2) := hb ρ hzero
        _ = C * (1 / (1 + ‖ρ‖ ^ 2)) := by rw [div_eq_mul_inv, one_div]
    · simp [hzero]

lemma summable_zero_inv_rho_one_sub (hZC : ZeroCountingBound) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then (1 : ℂ) / (ρ * (1 - ρ)) else 0) := by
  -- finite bound on the small ball |ρ| ≤ 2
  let C2 : ℝ := 1 + ∑ ρ ∈ zeroSet 2,
    ‖(1 : ℂ) / (ρ * (1 - ρ))‖ * (1 + ‖ρ‖ ^ 2)
  have hC2nn : 0 ≤ C2 := by positivity
  have hC2 : ∀ ρ ∈ zeroSet 2,
      ‖(1 : ℂ) / (ρ * (1 - ρ))‖ ≤ C2 / (1 + ‖ρ‖ ^ 2) := by
    intro ρ hρ
    have hden : 0 < 1 + ‖ρ‖ ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    have hmem : ‖(1 : ℂ) / (ρ * (1 - ρ))‖ * (1 + ‖ρ‖ ^ 2)
        ≤ ∑ σ ∈ zeroSet 2, ‖(1 : ℂ) / (σ * (1 - σ))‖ * (1 + ‖σ‖ ^ 2) := by
      exact Finset.single_le_sum (f := fun σ : ℂ => ‖(1 : ℂ) / (σ * (1 - σ))‖ * (1 + ‖σ‖ ^ 2))
        (fun σ _ => by positivity) hρ
    have : 0 ≤ ∑ σ ∈ zeroSet 2, ‖(1 : ℂ) / (σ * (1 - σ))‖ * (1 + ‖σ‖ ^ 2) := by positivity
    dsimp only [C2]
    linarith
  refine summable_zero_ext_of_bound hZC (h := fun ρ => (1 : ℂ) / (ρ * (1 - ρ)))
    (C := max 4 C2) (by positivity) ?_
  intro ρ hρ
  have hρ0 : ρ ≠ 0 := nontrivialZero_ne_zero hρ
  have hρ1 : ρ ≠ 1 := hρ.ne_one
  have hprod_ne : ρ * (1 - ρ) ≠ 0 := by
    apply mul_ne_zero hρ0
    intro h; apply hρ1; linear_combination -h
  by_cases hbig : 2 ≤ ‖ρ‖
  · have hnorm1 : ‖1 - ρ‖ ≥ ‖ρ‖ - 1 := by
      have := norm_sub_norm_le ρ 1
      simp only [norm_one] at this
      linarith [norm_sub_rev ρ 1]
    have hnorm_prod : ‖ρ * (1 - ρ)‖ ≥ ‖ρ‖ ^ 2 / 2 := by
      rw [norm_mul]
      have h1 : 1 ≤ ‖ρ‖ := by linarith
      nlinarith
    have hpos : 0 < ‖ρ‖ ^ 2 / 2 := by positivity
    have hbound : ‖(1 : ℂ) / (ρ * (1 - ρ))‖ ≤ 2 / ‖ρ‖ ^ 2 := by
      rw [norm_div, norm_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hle2 : 2 / ‖ρ‖ ^ 2 ≤ 4 / (1 + ‖ρ‖ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmax : (4 : ℝ) ≤ max 4 C2 := le_max_left _ _
    have hle3 : 4 / (1 + ‖ρ‖ ^ 2) ≤ (max 4 C2) / (1 + ‖ρ‖ ^ 2) := by
      apply div_le_div_of_nonneg_right hmax (by positivity)
    exact hbound.trans (hle2.trans hle3)
  · push Not at hbig
    have hmem : ρ ∈ zeroSet 2 := by
      rw [mem_zeroSet]
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hbig.le, hρ⟩
    have hb := hC2 ρ hmem
    have hmax : C2 ≤ max 4 C2 := le_max_right _ _
    exact hb.trans (div_le_div_of_nonneg_right hmax (by positivity))

end WeilHadamard
