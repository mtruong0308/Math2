import Mathlib

/-!
# Entire interpolation strengthening of Theorem 6.1 (`thm:scale`)

Self-contained Lean 4 / Mathlib formalisation of the parenthetical
Weierstrass/entire interpolation clause of Theorem 6.1 of
`results/tex/twisted-open.tex`:

* `exists_real_entire_interpolate`: any real sequence prescribed on a strictly
  increasing unbounded real sequence `t k` is interpolated by a real-analytic
  function `F : R -> R` which is the restriction of an entire function
  `H : C -> C` (and `H` is real-valued on `R`).
* `exists_entire_interpolate`: the same without symmetrising, giving an
  entire complex interpolant and its real part.
* `thm_scale_entire_of_ladder` / `thm_scale_entire_of_radius`: the abstract
  form of the entire strengthening for a ladder with unbounded increasing
  radius and any strictly increasing unbounded scale `w`; the sequence `x`
  is even allowed to be arbitrary (boundedness is kept in the concrete
  statements to match the paper).
* `thm_scale_entire` (square-root ladders) and `thm_scale_entire_phi`
  (golden-ratio ladders): concrete instantiations mirroring the committed
  bounded `C^infinity` statements in `results/lean/twisted_open_scale.lean`.

The construction is a Newton-series entire interpolation: at step `k` we
multiply the Newton polynomial vanishing at `t_0,...,t_{k-1}` by a high
power of `z / t_k`, chosen after the coefficient so that the term is
bounded by `2^{-k}` on the ball `|z| <= t_k/2`.  Local uniform convergence
and holomorphy then follow from Mathlib's `Complex.differentiableOn_tsum_of_summable_norm`.
-/

open scoped BigOperators Topology ContDiff
open Filter Finset

namespace TwistedOpen




/-- Newton basis polynomial `∏_{j<k} (z - t_j)/(t_k - t_j)`. -/
noncomputable def newtonQ (t : ℕ → ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range k, ((z - (t j : ℂ)) / ((t k : ℂ) - (t j : ℂ)))

lemma newtonQ_self (t : ℕ → ℝ) (ht : StrictMono t) (k : ℕ) :
    newtonQ t k (t k) = 1 := by
  unfold newtonQ
  apply Finset.prod_eq_one
  intro j hj
  have hjk : j < k := Finset.mem_range.mp hj
  have hne : ((t k : ℂ) - (t j : ℂ)) ≠ 0 := by
    intro h
    have h' : t k = t j := by exact_mod_cast sub_eq_zero.mp h
    exact (ne_of_gt (ht hjk)) h'
  exact div_self hne

lemma newtonQ_zero_of_lt (t : ℕ → ℝ) {j k : ℕ} (hjk : j < k) :
    newtonQ t k (t j) = 0 := by
  unfold newtonQ
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hjk) (by simp)

lemma continuous_newtonQ (t : ℕ → ℝ) (k : ℕ) :
    Continuous (fun z : ℂ => newtonQ t k z) := by
  unfold newtonQ
  fun_prop

lemma exists_local_pow (t : ℕ → ℝ) (k : ℕ) (c : ℂ) (hpos : 0 < t k) :
    ∃ m : ℕ, ∀ z : ℂ, ‖z‖ ≤ t k / 2 →
      ‖newtonQ t k z * (z / (t k : ℂ)) ^ m‖ ≤ (1 / 2 : ℝ) ^ k / (1 + ‖c‖) := by
  obtain ⟨M, hM⟩ := (ProperSpace.isCompact_closedBall (0 : ℂ) (t k / 2)).exists_bound_of_continuousOn
    (continuous_newtonQ t k).continuousOn
  let M' : ℝ := max M 1
  have hM'pos : 0 < M' := by
    dsimp [M']
    exact lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM'_ge : M ≤ M' := le_max_left M 1
  have hdenpos : 0 < 1 + ‖c‖ := by positivity
  have hxpos : 0 < (1 / 2 : ℝ) ^ k / (M' * (1 + ‖c‖)) := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hxpos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, fun z hz => ?_⟩
  have hzmem : z ∈ Metric.closedBall (0 : ℂ) (t k / 2) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hQ := hM z hzmem
  have hQ' : ‖newtonQ t k z‖ ≤ M' := le_trans hQ hM'_ge
  have hratio : ‖z / (t k : ℂ)‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_div]
    have htk : ‖(t k : ℂ)‖ = t k := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    rw [htk]
    rw [div_le_iff₀ hpos]
    linarith
  have hpow : ‖(z / (t k : ℂ)) ^ m‖ ≤ (1 / 2 : ℝ) ^ m := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hratio m
  refine le_of_lt ?_
  calc
    ‖newtonQ t k z * (z / (t k : ℂ)) ^ m‖
        = ‖newtonQ t k z‖ * ‖(z / (t k : ℂ)) ^ m‖ := norm_mul _ _
    _ ≤ M' * (1 / 2 : ℝ) ^ m := mul_le_mul hQ' hpow (norm_nonneg _) hM'pos.le
    _ < M' * ((1 / 2 : ℝ) ^ k / (M' * (1 + ‖c‖))) := by
        exact mul_lt_mul_of_pos_left hm hM'pos
    _ = (1 / 2 : ℝ) ^ k / (1 + ‖c‖) := by
        field_simp [ne_of_gt hM'pos, ne_of_gt hdenpos]



noncomputable def localIndex (t : ℕ → ℝ) (k : ℕ) (c : ℂ) : ℕ := by
  classical
  exact if h : 0 < t k then Nat.find (exists_local_pow t k c h) else 0

lemma localIndex_spec (t : ℕ → ℝ) (k : ℕ) (c : ℂ) (hpos : 0 < t k) :
    ∀ z : ℂ, ‖z‖ ≤ t k / 2 →
      ‖newtonQ t k z * (z / (t k : ℂ)) ^ (localIndex t k c)‖ ≤
        (1 / 2 : ℝ) ^ k / (1 + ‖c‖) := by
  classical
  unfold localIndex
  rw [dif_pos hpos]
  exact Nat.find_spec (exists_local_pow t k c hpos)

lemma localIndex_eq_zero_of_nonpos (t : ℕ → ℝ) (k : ℕ) (c : ℂ) (h : ¬ 0 < t k) :
    localIndex t k c = 0 := by
  classical
  unfold localIndex
  rw [dif_neg h]

noncomputable def basis (t : ℕ → ℝ) (k : ℕ) (c : ℂ) (z : ℂ) : ℂ :=
  newtonQ t k z * (z / (t k : ℂ)) ^ (localIndex t k c)

lemma basis_self (t : ℕ → ℝ) (ht : StrictMono t) (k : ℕ) (c : ℂ) :
    basis t k c (t k) = 1 := by
  unfold basis
  rw [newtonQ_self t ht k]
  by_cases h0 : (t k : ℂ) = 0
  · have htr : t k = 0 := by exact_mod_cast h0
    have hnonpos : ¬ 0 < t k := by rw [htr]; exact not_lt.mpr le_rfl
    rw [h0, localIndex_eq_zero_of_nonpos t k c hnonpos]
    simp
  · have hdiv : (t k : ℂ) / (t k : ℂ) = 1 := div_self h0
    rw [hdiv, one_pow, mul_one]

lemma basis_zero_of_lt (t : ℕ → ℝ) {j k : ℕ} (hjk : j < k) (c : ℂ) :
    basis t k c (t j) = 0 := by
  unfold basis
  rw [newtonQ_zero_of_lt t hjk]
  simp

lemma basis_norm_le (t : ℕ → ℝ) (k : ℕ) (c : ℂ) (hpos : 0 < t k)
    {z : ℂ} (hz : ‖z‖ ≤ t k / 2) :
    ‖basis t k c z‖ ≤ (1 / 2 : ℝ) ^ k / (1 + ‖c‖) := by
  unfold basis
  exact localIndex_spec t k c hpos z hz


noncomputable def coeff (t : ℕ → ℝ) (x : ℕ → ℂ) : ℕ → ℂ :=
  WellFounded.fix Nat.lt_wfRel.wf (fun k rec =>
    x k - ∑ j : Fin k, rec j.1 j.2 * basis t j.1 (rec j.1 j.2) (t k))

lemma coeff_eq (t : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    coeff t x k = x k -
      ∑ j : Fin k, coeff t x j.1 * basis t j.1 (coeff t x j.1) (t k) := by
  unfold coeff
  rw [WellFounded.fix_eq]


noncomputable def term (t : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  coeff t x k * basis t k (coeff t x k) z

lemma coeff_eq_sum (t : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    coeff t x k = x k - ∑ j ∈ Finset.range k, term t x j (t k) := by
  rw [coeff_eq]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

lemma sum_range_term (t : ℕ → ℝ) (ht : StrictMono t) (x : ℕ → ℂ) :
    ∀ n j : ℕ, j < n → ∑ k ∈ Finset.range n, term t x k (t j) = x j := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjn | hjeq
    · rw [Finset.sum_range_succ]
      have hzero : term t x n (t j) = 0 := by
        unfold term
        rw [basis_zero_of_lt t hjn (coeff t x n), mul_zero]
      rw [hzero, add_zero]
      exact ih j hjn
    · subst j
      rw [Finset.sum_range_succ]
      have hself : term t x n (t n) = coeff t x n := by
        unfold term
        rw [basis_self t ht n (coeff t x n), mul_one]
      rw [hself, coeff_eq_sum t x n]
      ring


lemma continuous_basis (t : ℕ → ℝ) (k : ℕ) (c : ℂ) :
    Continuous (basis t k c) := by
  unfold basis
  exact (continuous_newtonQ t k).mul (by fun_prop)

lemma continuous_term (t : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    Continuous (term t x k) := by
  unfold term
  exact continuous_const.mul (continuous_basis t k (coeff t x k))

lemma summable_majorant (t : ℕ → ℝ) (htend : Tendsto t atTop atTop)
    (x : ℕ → ℂ) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ k : ℕ, ∀ z : ℂ, ‖z‖ ≤ R → ‖term t x k z‖ ≤ u k := by
  classical
  have hev : ∀ᶠ k in atTop, max (2 * R) 1 ≤ t k := (tendsto_atTop.1 htend) (max (2 * R) 1)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  -- bounds for the finitely many initial indices
  have hinit : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ‖term t x k z‖ ≤ C := by
    intro k
    obtain ⟨M, hM⟩ := (ProperSpace.isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (continuous_term t x k).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
    have hzmem : z ∈ Metric.closedBall (0 : ℂ) R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact le_trans (hM z hzmem) (le_max_left _ _)
  let C0 : ℝ := ∑ k ∈ Finset.range K, (Classical.choose (hinit k))
  have hC0_nonneg : 0 ≤ C0 := by
    unfold C0
    exact Finset.sum_nonneg fun k hk => (Classical.choose_spec (hinit k)).1
  let u : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k + if k < K then C0 else 0
  refine ⟨u, ?_, ?_⟩
  · have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hfin : Summable (fun k : ℕ => if k < K then C0 else 0) := by
      apply summable_of_ne_finset_zero (s := Finset.range K)
      intro k hk
      have hnot : ¬ k < K := by
        simpa [Finset.mem_range] using hk
      simp [hnot]
    exact hgeom.add hfin
  · intro k z hz
    by_cases hk : k < K
    · have hbound := (Classical.choose_spec (hinit k)).2 z hz
      have hleC0 : Classical.choose (hinit k) ≤ C0 := by
        unfold C0
        exact Finset.single_le_sum (fun j hj => (Classical.choose_spec (hinit j)).1)
          (Finset.mem_range.mpr hk)
      have hterm : ‖term t x k z‖ ≤ C0 := le_trans hbound hleC0
      have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
      simp only [u, if_pos hk]
      linarith
    · have hkK : K ≤ k := Nat.le_of_not_gt hk
      have hlow : max (2 * R) 1 ≤ t k := hK k hkK
      have hpos : 0 < t k := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hlow)
      have h2R : 2 * R ≤ t k := le_trans (le_max_left _ _) hlow
      have hz2 : ‖z‖ ≤ t k / 2 := by linarith
      have hb := basis_norm_le t k (coeff t x k) hpos hz2
      have hcnonneg : 0 ≤ ‖coeff t x k‖ := norm_nonneg _
      have hdenpos : 0 < 1 + ‖coeff t x k‖ := by positivity
      have hmul : ‖term t x k z‖ ≤ (1 / 2 : ℝ) ^ k := by
        unfold term
        rw [norm_mul]
        calc
          ‖coeff t x k‖ * ‖basis t k (coeff t x k) z‖
              ≤ ‖coeff t x k‖ * ((1 / 2 : ℝ) ^ k / (1 + ‖coeff t x k‖)) :=
                mul_le_mul_of_nonneg_left hb hcnonneg
          _ = (‖coeff t x k‖ / (1 + ‖coeff t x k‖)) * (1 / 2 : ℝ) ^ k := by ring
          _ ≤ 1 * (1 / 2 : ℝ) ^ k := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                rw [div_le_iff₀ hdenpos]
                linarith
          _ = (1 / 2 : ℝ) ^ k := one_mul _
      have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
      simp only [u, if_neg hk]
      linarith


lemma differentiable_newtonQ (t : ℕ → ℝ) (k : ℕ) :
    Differentiable ℂ (newtonQ t k) := by
  unfold newtonQ
  fun_prop

lemma differentiable_basis (t : ℕ → ℝ) (k : ℕ) (c : ℂ) :
    Differentiable ℂ (basis t k c) := by
  unfold basis
  exact (differentiable_newtonQ t k).mul (by fun_prop)

lemma differentiable_term (t : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    Differentiable ℂ (term t x k) := by
  unfold term
  exact (differentiable_const _).mul (differentiable_basis t k (coeff t x k))

noncomputable def entireInterp (t : ℕ → ℝ) (x : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, term t x k z

lemma entireInterp_differentiable (t : ℕ → ℝ) (htend : Tendsto t atTop atTop)
    (x : ℕ → ℂ) : Differentiable ℂ (entireInterp t x) := by
  intro z0
  let R : ℝ := ‖z0‖ + 1
  have hRpos : 0 < R := by positivity
  have hz0 : z0 ∈ Metric.ball (0 : ℂ) R := by
    simp [Metric.mem_ball, dist_eq_norm, R]
  obtain ⟨u, hu, hbound⟩ := summable_majorant t htend x R
  have hdiffOn : DifferentiableOn ℂ (entireInterp t x) (Metric.ball (0 : ℂ) R) := by
    unfold entireInterp
    apply Complex.differentiableOn_tsum_of_summable_norm hu
    · intro k
      exact (differentiable_term t x k).differentiableOn
    · exact Metric.isOpen_ball
    · intro k w hw
      have hwle : ‖w‖ ≤ R := by
        rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hw
        linarith
      exact hbound k w hwle
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz0)


lemma entireInterp_at (t : ℕ → ℝ) (ht : StrictMono t) (x : ℕ → ℂ) (j : ℕ) :
    entireInterp t x (t j) = x j := by
  unfold entireInterp
  rw [tsum_eq_sum (s := Finset.range (j + 1)) (f := fun k => term t x k (t j))]
  · exact sum_range_term t ht x (j + 1) j (Nat.lt_succ_self j)
  · intro k hk
    have hkj : ¬ k < j + 1 := by simpa [Finset.mem_range] using hk
    have hjlt : j < k := by omega
    unfold term
    rw [basis_zero_of_lt t hjlt (coeff t x k), mul_zero]


lemma analyticOnNhd_real_part_complex (G : ℂ → ℂ) (hG : Differentiable ℂ G) :
    AnalyticOnNhd ℝ (fun t : ℝ => (G (t : ℂ)).re) Set.univ := by
  intro x hx
  have h1 : AnalyticAt ℝ G (x : ℂ) := (hG.analyticAt (x : ℂ)).restrictScalars
  have h2 : AnalyticAt ℝ (fun t : ℝ => G (t : ℂ)) x := by
    simpa [Function.comp_def] using h1.comp (Complex.ofRealCLM.analyticAt x)
  have hre : AnalyticAt ℝ (Complex.reCLM : ℂ → ℝ) (G (x : ℂ)) :=
    Complex.reCLM.analyticAt (G (x : ℂ))
  simpa [Function.comp_def] using hre.comp (f := fun t : ℝ => G (t : ℂ)) h2

theorem exists_entire_interpolate
    (t : ℕ → ℝ) (ht : StrictMono t) (htend : Tendsto t atTop atTop)
    (x : ℕ → ℝ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ k : ℕ, G (t k : ℂ) = (x k : ℂ)) ∧
      ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ AnalyticOnNhd ℝ F Set.univ ∧
        (∀ k : ℕ, F (t k) = x k) := by
  let xc : ℕ → ℂ := fun k => (x k : ℂ)
  let G : ℂ → ℂ := entireInterp t xc
  have hG : Differentiable ℂ G := entireInterp_differentiable t htend xc
  have hGval : ∀ k : ℕ, G (t k : ℂ) = (x k : ℂ) := by
    intro k
    exact entireInterp_at t ht xc k
  refine ⟨G, hG, hGval, ?_⟩
  let F : ℝ → ℝ := fun y => (G (y : ℂ)).re
  have hFcd : ContDiff ℝ ∞ F := hG.contDiff.real_of_complex
  have hFan : AnalyticOnNhd ℝ F Set.univ := analyticOnNhd_real_part_complex G hG
  refine ⟨F, hFcd, hFan, ?_⟩
  intro k
  simp [F, hGval k]



lemma differentiable_conj_comp_conj (G : ℂ → ℂ) (hG : Differentiable ℂ G) :
    Differentiable ℂ (fun z : ℂ => star (G (star z))) := by
  intro z
  have hx : DifferentiableAt ℂ G (star z) := hG (star z)
  have h := hx.conj_conj
  -- h : DifferentiableAt ℂ (star ∘ G ∘ star) (star (star z))
  simpa [Function.comp_def, star_star] using h

lemma exists_real_entire_extension (G : ℂ → ℂ) (hG : Differentiable ℂ G) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ t : ℝ, H (t : ℂ) = (((G (t : ℂ)).re : ℝ) : ℂ) := by
  let H : ℂ → ℂ := fun z => (G z + star (G (star z))) / 2
  have hH : Differentiable ℂ H := by
    unfold H
    exact (hG.add (differentiable_conj_comp_conj G hG)).div_const 2
  refine ⟨H, hH, fun t => ?_⟩
  simp [H, Complex.add_conj]

theorem exists_real_entire_interpolate
    (t : ℕ → ℝ) (ht : StrictMono t) (htend : Tendsto t atTop atTop)
    (x : ℕ → ℝ) :
    ∃ (F : ℝ → ℝ) (H : ℂ → ℂ),
      Differentiable ℂ H ∧
      (∀ y : ℝ, H (y : ℂ) = (F y : ℂ)) ∧
      ContDiff ℝ ∞ F ∧ AnalyticOnNhd ℝ F Set.univ ∧
      (∀ k : ℕ, F (t k) = x k) := by
  let xc : ℕ → ℂ := fun k => (x k : ℂ)
  let G : ℂ → ℂ := entireInterp t xc
  have hG : Differentiable ℂ G := entireInterp_differentiable t htend xc
  have hGval : ∀ k : ℕ, G (t k : ℂ) = (x k : ℂ) := fun k => entireInterp_at t ht xc k
  let F : ℝ → ℝ := fun y => (G (y : ℂ)).re
  have hFcd : ContDiff ℝ ∞ F := hG.contDiff.real_of_complex
  have hFan : AnalyticOnNhd ℝ F Set.univ := analyticOnNhd_real_part_complex G hG
  obtain ⟨H, hHdiff, hHF⟩ := exists_real_entire_extension G hG
  refine ⟨F, H, hHdiff, ?_, hFcd, hFan, ?_⟩
  · intro y
    simpa [F] using hHF y
  · intro k
    simp [F, hGval k]




/-- A lattice point `n = (n₄, n₀)`. -/
abbrev Pt := ℤ × ℤ

/-- A real twist `ε : ℤ² → ℝ`. -/
abbrev Twist := Pt → ℝ

/-- The Euclidean radius `|n|` of a lattice point. -/
noncomputable def radius (n : Pt) : ℝ :=
  Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)

/-- `Q_r(n) = n₄² − r² n₀²`. -/
noncomputable def Q (r : ℝ) (n : Pt) : ℝ :=
  (n.1 : ℝ) ^ 2 - r ^ 2 * (n.2 : ℝ) ^ 2

/-- The chamber `C = {n : n₄ > r |n₀|}`. -/
def Chamber (r : ℝ) (n : Pt) : Prop :=
  r * |(n.2 : ℝ)| < (n.1 : ℝ)

/-- The rapidity `ϑ(n) = artanh(r n₀ / n₄)`. -/
noncomputable def vartheta (r : ℝ) (n : Pt) : ℝ :=
  Real.artanh (r * (n.2 : ℝ) / (n.1 : ℝ))

/-- The matrix `M = [[u, Dv], [v, u]]` of multiplication by `u + v√D` on `(n₄, n₀)`. -/
def unitMat (D u v : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![u, D * v; v, u]

/-- The action of `M` on `(n₄, n₀)`: `(n₄, n₀) ↦ (u n₄ + Dv n₀, v n₄ + u n₀)`. -/
def Mact (D u v : ℤ) (n : Pt) : Pt :=
  (u * n.1 + D * v * n.2, v * n.1 + u * n.2)

/-- The mirror `σ(n₄, n₀) = (n₄, −n₀)`. -/
def sigma (n : Pt) : Pt :=
  (n.1, -n.2)

/-- Primitivity: `gcd(n₄, n₀) = 1`. -/
def Primitive (n : Pt) : Prop :=
  Nat.Coprime n.1.natAbs n.2.natAbs

/-- A primitive reduced direction at `r`, with unit step `Δ`. -/
def IsReduced (r Δ : ℝ) (d : Pt) : Prop :=
  1 ≤ d.2 ∧ r * (d.2 : ℝ) < (d.1 : ℝ) ∧ Primitive d ∧
    0 < vartheta r d ∧ vartheta r d ≤ Δ

/-- The norm form of the maximal order `ℤ[φ]`:
`N_R(n) = N(n₄ + φ n₀) = n₄² + n₄ n₀ − n₀²`. -/
def NR (n : Pt) : ℤ :=
  n.1 ^ 2 + n.1 * n.2 - n.2 ^ 2

/-- The multiplication-by-`φ²` map `M = [[1,1],[1,2]]` on `(n₄, n₀)`. -/
def Mphi (n : Pt) : Pt :=
  (n.1 + n.2, n.1 + 2 * n.2)

/-- A primitive reduced direction at `φ` in the sense of Theorem 7.1. -/
def IsReducedPhi (d : Pt) : Prop :=
  0 < NR d ∧ 0 < d.2 ∧ d.2 ≤ d.1 ∧ Primitive d

/-- The first coordinate dominates the Euclidean radius (when positive). -/
lemma coord_le_radius (n : Pt) : (n.1 : ℝ) ≤ radius n := by
  unfold radius
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (n.2 : ℝ)]

/-- A totally positive unit `u + v√D` with `D, v ≥ 1` and `u ≥ 1` has `u ≥ 2`. -/
lemma unit_two_le_u (D u v : ℤ) (hD : 1 ≤ D) (hv : 1 ≤ v) (hu : 1 ≤ u)
    (hunit : u ^ 2 - D * v ^ 2 = 1) : 2 ≤ u := by
  by_contra _h
  have hu1 : u = 1 := by omega
  subst hu1
  have hv2 : 1 ≤ v ^ 2 := by nlinarith
  have hDv2 : 1 ≤ D * v ^ 2 := by nlinarith
  nlinarith

/-- The action of `M` on a point with positive coordinates has positive coordinates
which are strictly larger. -/
lemma Mact_coord_lt (D u v : ℤ) (hD : 1 ≤ D) (hu : 2 ≤ u) (hv : 1 ≤ v)
    {n : Pt} (h1 : 0 < n.1) (h2 : 0 < n.2) :
    0 < (Mact D u v n).1 ∧ n.1 < (Mact D u v n).1 ∧
      0 < (Mact D u v n).2 ∧ n.2 < (Mact D u v n).2 := by
  have hDv : 1 ≤ D * v := by nlinarith
  have hDv_pos : 0 < D * v := by omega
  simp only [Mact]
  constructor
  · nlinarith [mul_pos (show 0 < D * v by omega) h2, mul_pos (by omega : 0 < u) h1]
  constructor
  · have h1' : 2 * n.1 ≤ u * n.1 :=
      mul_le_mul_of_nonneg_right hu (by omega : (0 : ℤ) ≤ n.1)
    have h2' : 0 < D * v * n.2 := mul_pos hDv_pos h2
    nlinarith
  constructor
  · nlinarith [mul_pos (by omega : 0 < v) h1, mul_pos (by omega : 0 < u) h2]
  · have h1' : 0 < v * n.1 := mul_pos (by omega : 0 < v) h1
    have h2' : 2 * n.2 ≤ u * n.2 :=
      mul_le_mul_of_nonneg_right hu (by omega : (0 : ℤ) ≤ n.2)
    nlinarith

/-- The φ-step `Mphi` also increases both coordinates on the positive quadrant. -/
lemma Mphi_coord_lt {n : Pt} (h1 : 0 < n.1) (h2 : 0 < n.2) :
    0 < (Mphi n).1 ∧ n.1 < (Mphi n).1 ∧
      0 < (Mphi n).2 ∧ n.2 < (Mphi n).2 := by
  simp only [Mphi]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The radius increases strictly under `M` on the positive quadrant. -/
lemma radius_lt_radius_Mact (D u v : ℤ) (hD : 1 ≤ D) (hu : 2 ≤ u) (hv : 1 ≤ v)
    {n : Pt} (h1 : 0 < n.1) (h2 : 0 < n.2) :
    radius n < radius (Mact D u v n) := by
  obtain ⟨hp1, hlt1, hp2, hlt2⟩ := Mact_coord_lt D u v hD hu hv h1 h2
  unfold radius
  apply Real.sqrt_lt_sqrt
  · positivity
  · have h1r : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast h1
    have h2r : (0 : ℝ) < (n.2 : ℝ) := by exact_mod_cast h2
    have hlt1r : (n.1 : ℝ) < ((Mact D u v n).1 : ℝ) := by exact_mod_cast hlt1
    have hlt2r : (n.2 : ℝ) < ((Mact D u v n).2 : ℝ) := by exact_mod_cast hlt2
    nlinarith [sq_nonneg ((n.1 : ℝ) - ((Mact D u v n).1 : ℝ)),
      sq_nonneg ((n.2 : ℝ) - ((Mact D u v n).2 : ℝ))]

/-- If a map `M` strictly increases both coordinates on the positive quadrant,
then along any orbit starting in the positive quadrant the Euclidean radius is
strictly increasing and tends to infinity. -/
theorem ladder_radius_strictMono_tendsto_of_coord
    (M : Pt → Pt)
    (hM : ∀ n : Pt, 0 < n.1 → 0 < n.2 →
      0 < (M n).1 ∧ n.1 < (M n).1 ∧ 0 < (M n).2 ∧ n.2 < (M n).2)
    (d : Pt) (hd1 : 0 < d.1) (hd2 : 0 < d.2) :
    StrictMono (fun k : ℕ => radius ((M^[k]) d)) ∧
      Tendsto (fun k : ℕ => radius ((M^[k]) d)) atTop atTop := by
  have hpos : ∀ k : ℕ, 0 < ((M^[k]) d).1 ∧ 0 < ((M^[k]) d).2 := by
    intro k
    induction k with
    | zero => simpa using ⟨hd1, hd2⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hM _ ih.1 ih.2).1, (hM _ ih.1 ih.2).2.2.1⟩
  have hstep : ∀ k : ℕ,
      radius ((M^[k]) d) < radius ((M^[k+1]) d) := by
    intro k
    rw [Function.iterate_succ_apply']
    obtain ⟨hp1, hlt1, hp2, hlt2⟩ := hM _ (hpos k).1 (hpos k).2
    unfold radius
    apply Real.sqrt_lt_sqrt
    · positivity
    · have h1r : (0 : ℝ) < (((M^[k]) d).1 : ℝ) := by exact_mod_cast (hpos k).1
      have h2r : (0 : ℝ) < (((M^[k]) d).2 : ℝ) := by exact_mod_cast (hpos k).2
      have hlt1r : (((M^[k]) d).1 : ℝ) < ((M ((M^[k]) d)).1 : ℝ) := by exact_mod_cast hlt1
      have hlt2r : (((M^[k]) d).2 : ℝ) < ((M ((M^[k]) d)).2 : ℝ) := by exact_mod_cast hlt2
      nlinarith [sq_nonneg ((((M^[k]) d).1 : ℝ) - ((M ((M^[k]) d)).1 : ℝ)),
        sq_nonneg ((((M^[k]) d).2 : ℝ) - ((M ((M^[k]) d)).2 : ℝ))]
  have hstrict : StrictMono (fun k : ℕ => radius ((M^[k]) d)) :=
    strictMono_nat_of_lt_succ hstep
  refine ⟨hstrict, ?_⟩
  -- the first coordinate grows at least linearly
  have hcoord : ∀ k : ℕ, d.1 + (k : ℤ) ≤ ((M^[k]) d).1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hlt := (hM _ (hpos k).1 (hpos k).2).2.1
      push_cast
      omega
  have hcoord_tendsto : Tendsto (fun k : ℕ => ((M^[k]) d).1 : ℕ → ℝ) atTop atTop := by
    have hlin : Tendsto (fun k : ℕ => (d.1 : ℝ) + (k : ℝ)) atTop atTop := by
      exact Filter.tendsto_atTop_add_const_left atTop (d.1 : ℝ) tendsto_natCast_atTop_atTop
    refine Filter.tendsto_atTop_mono (fun k => ?_) hlin
    have hk := hcoord k
    have hkr : (d.1 : ℝ) + (k : ℝ) ≤ (((M^[k]) d).1 : ℝ) := by exact_mod_cast hk
    exact hkr
  refine Filter.tendsto_atTop_mono (fun k => ?_) hcoord_tendsto
  exact coord_le_radius ((M^[k]) d)

/-- Along a `√D`-ladder `p_k = M^k d`, the Euclidean radius is strictly
increasing and tends to infinity. -/
theorem ladder_radius_strictMono_tendsto
    (D u v : ℤ) (hD : 1 ≤ D) (hu : 2 ≤ u) (hv : 1 ≤ v)
    (d : Pt) (hd1 : 0 < d.1) (hd2 : 0 < d.2) :
    StrictMono (fun k : ℕ => radius ((Mact D u v)^[k] d)) ∧
      Tendsto (fun k : ℕ => radius ((Mact D u v)^[k] d)) atTop atTop :=
  ladder_radius_strictMono_tendsto_of_coord (Mact D u v)
    (fun _ h1 h2 => Mact_coord_lt D u v hD hu hv h1 h2) d hd1 hd2

/-- Along a `φ`-ladder `p_k = Mphi^k d`, the Euclidean radius is strictly
increasing and tends to infinity. -/
theorem ladder_radius_phi_strictMono_tendsto
    (d : Pt) (hd1 : 0 < d.1) (hd2 : 0 < d.2) :
    StrictMono (fun k : ℕ => radius ((Mphi^[k]) d)) ∧
      Tendsto (fun k : ℕ => radius ((Mphi^[k]) d)) atTop atTop :=
  ladder_radius_strictMono_tendsto_of_coord Mphi
    (fun _ h1 h2 => Mphi_coord_lt h1 h2) d hd1 hd2



theorem thm_scale_entire_of_radius
    (M : Pt → Pt) (d : Pt)
    (hr : StrictMono (fun k : ℕ => radius ((M^[k]) d)) ∧
      Tendsto (fun k : ℕ => radius ((M^[k]) d)) atTop atTop)
    (w : ℝ → ℝ)
    (hw_mono : StrictMonoOn w (Set.Ici (0 : ℝ)))
    (hw_cont : ContinuousOn w (Set.Ici (0 : ℝ)))
    (hw_unb : ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B ≤ w t)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |x k| ≤ C) :
    ∃ (F : ℝ → ℝ) (H : ℂ → ℂ) (ε : Twist),
      Differentiable ℂ H ∧
      (∀ y : ℝ, H (y : ℂ) = (F y : ℂ)) ∧
      ContDiff ℝ ∞ F ∧
      AnalyticOnNhd ℝ F Set.univ ∧
      (∀ n : Pt, ε n = F (w (radius n))) ∧
      (∀ k : ℕ, ε ((M^[k]) d) = x k) ∧
      (∀ k : ℕ, F (w (radius ((M^[k]) d))) = x k) := by
  have _ := hw_cont
  have _ := hx
  obtain ⟨hr_strict, hr_tend⟩ := hr
  let t : ℕ → ℝ := fun k => w (radius ((M^[k]) d))
  have ht_strict : StrictMono t := by
    intro i j hij
    exact hw_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hr_strict hij)
  have hw_tend : Tendsto w atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨t0, ht0, hB⟩ := hw_unb B
    refine ⟨t0, fun t' ht' => ?_⟩
    rcases eq_or_lt_of_le ht' with rfl | hlt
    · exact hB
    · exact le_trans hB (le_of_lt (hw_mono ht0 (le_trans ht0 ht') hlt))
  have ht_tend : Tendsto t atTop atTop := by
    simpa [t, Function.comp_def] using hw_tend.comp hr_tend
  obtain ⟨F, H, hHdiff, hHF, hFcd, hFan, hFvals⟩ :=
    exists_real_entire_interpolate t ht_strict ht_tend x
  let ε : Twist := fun n => F (w (radius n))
  refine ⟨F, H, ε, hHdiff, hHF, hFcd, hFan, ?_, ?_, ?_⟩
  · intro n
    rfl
  · intro k
    exact hFvals k
  · intro k
    exact hFvals k



theorem thm_scale_entire
    (D u v : ℤ) (hD : 1 ≤ D) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hunit : u ^ 2 - D * v ^ 2 = 1)
    (d : Pt)
    (hd : IsReduced (Real.sqrt (D : ℝ))
             (Real.log ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ))) d)
    (w : ℝ → ℝ)
    (hw_mono : StrictMonoOn w (Set.Ici (0 : ℝ)))
    (hw_cont : ContinuousOn w (Set.Ici (0 : ℝ)))
    (hw_unb : ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B ≤ w t)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |x k| ≤ C) :
    ∃ (F : ℝ → ℝ) (H : ℂ → ℂ) (ε : Twist),
      Differentiable ℂ H ∧
      (∀ y : ℝ, H (y : ℂ) = (F y : ℂ)) ∧
      ContDiff ℝ ∞ F ∧
      AnalyticOnNhd ℝ F Set.univ ∧
      (∀ n : Pt, ε n = F (w (radius n))) ∧
      (∀ k : ℕ, ε ((Mact D u v)^[k] d) = x k) ∧
      (∀ k : ℕ, F (w (radius ((Mact D u v)^[k] d))) = x k) := by
  have hu2 : 2 ≤ u := unit_two_le_u D u v hD hv hu hunit
  have hd2pos : 0 < d.2 := by have := hd.1; omega
  have hd2r : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast hd2pos
  have hsqrt_nonneg : 0 ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg _
  have hprod_nonneg : 0 ≤ Real.sqrt (D : ℝ) * (d.2 : ℝ) :=
    mul_nonneg hsqrt_nonneg hd2r.le
  have hd1r : 0 < (d.1 : ℝ) := lt_of_le_of_lt hprod_nonneg hd.2.1
  have hd1pos : 0 < d.1 := by exact_mod_cast hd1r
  exact thm_scale_entire_of_radius (Mact D u v) d
    (ladder_radius_strictMono_tendsto D u v hD hu2 hv d hd1pos hd2pos)
    w hw_mono hw_cont hw_unb x hx

theorem thm_scale_entire_phi
    (d : Pt) (hd : IsReducedPhi d)
    (w : ℝ → ℝ)
    (hw_mono : StrictMonoOn w (Set.Ici (0 : ℝ)))
    (hw_cont : ContinuousOn w (Set.Ici (0 : ℝ)))
    (hw_unb : ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B ≤ w t)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |x k| ≤ C) :
    ∃ (F : ℝ → ℝ) (H : ℂ → ℂ) (ε : Twist),
      Differentiable ℂ H ∧
      (∀ y : ℝ, H (y : ℂ) = (F y : ℂ)) ∧
      ContDiff ℝ ∞ F ∧
      AnalyticOnNhd ℝ F Set.univ ∧
      (∀ n : Pt, ε n = F (w (radius n))) ∧
      (∀ k : ℕ, ε ((Mphi^[k]) d) = x k) ∧
      (∀ k : ℕ, F (w (radius ((Mphi^[k]) d))) = x k) := by
  have hd2 : 0 < d.2 := hd.2.1
  have hd1 : 0 < d.1 := lt_of_lt_of_le hd2 hd.2.2.1
  exact thm_scale_entire_of_radius Mphi d (ladder_radius_phi_strictMono_tendsto d hd1 hd2)
    w hw_mono hw_cont hw_unb x hx




theorem thm_scale_entire_of_ladder
    (p : ℕ → Pt)
    (hp : StrictMono (fun k : ℕ => radius (p k)) ∧
      Tendsto (fun k : ℕ => radius (p k)) atTop atTop)
    (w : ℝ → ℝ)
    (hw_mono : StrictMonoOn w (Set.Ici (0 : ℝ)))
    (hw_cont : ContinuousOn w (Set.Ici (0 : ℝ)))
    (hw_unb : ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B ≤ w t)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |x k| ≤ C) :
    ∃ (F : ℝ → ℝ) (H : ℂ → ℂ) (ε : Twist),
      Differentiable ℂ H ∧
      (∀ y : ℝ, H (y : ℂ) = (F y : ℂ)) ∧
      ContDiff ℝ ∞ F ∧
      AnalyticOnNhd ℝ F Set.univ ∧
      (∀ n : Pt, ε n = F (w (radius n))) ∧
      (∀ k : ℕ, ε (p k) = x k) ∧
      (∀ k : ℕ, F (w (radius (p k))) = x k) := by
  have _ := hw_cont
  have _ := hx
  obtain ⟨hp_strict, hp_tend⟩ := hp
  let t : ℕ → ℝ := fun k => w (radius (p k))
  have ht_strict : StrictMono t := by
    intro i j hij
    exact hw_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hp_strict hij)
  have hw_tend : Tendsto w atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨t0, ht0, hB⟩ := hw_unb B
    refine ⟨t0, fun t' ht' => ?_⟩
    rcases eq_or_lt_of_le ht' with rfl | hlt
    · exact hB
    · exact le_trans hB (le_of_lt (hw_mono ht0 (le_trans ht0 ht') hlt))
  have ht_tend : Tendsto t atTop atTop := by
    simpa [t, Function.comp_def] using hw_tend.comp hp_tend
  obtain ⟨F, H, hHdiff, hHF, hFcd, hFan, hFvals⟩ :=
    exists_real_entire_interpolate t ht_strict ht_tend x
  let ε : Twist := fun n => F (w (radius n))
  refine ⟨F, H, ε, hHdiff, hHF, hFcd, hFan, ?_, ?_, ?_⟩
  · intro n
    rfl
  · intro k
    exact hFvals k
  · intro k
    exact hFvals k



end TwistedOpen

/-! ## Axiom audit -/

#print axioms TwistedOpen.exists_entire_interpolate
#print axioms TwistedOpen.exists_real_entire_interpolate
#print axioms TwistedOpen.thm_scale_entire_of_ladder
#print axioms TwistedOpen.thm_scale_entire_of_radius
#print axioms TwistedOpen.thm_scale_entire
#print axioms TwistedOpen.thm_scale_entire_phi
