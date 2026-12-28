/-
  Twisted-open, round 3 — target T2: Theorem 5.7 (additive characters (i)-(iv))
  and Corollary 5.6 normalisations.

  Self-contained file (starts with `import Mathlib`).  Contents:
  * the pointwise Birkhoff ergodic theorem for bounded measurable functions on a
    probability space (`TestD4.ae_tendsto_birkhoffAverage_of_bounded`), with
    Hopf's maximal ergodic inequality (`BirkhoffTO.hopf`), the weak (1,1)
    maximal inequality, and L^1-density of constants plus L^2-coboundaries;
  * a copy of the definitions of `twisted_open_defs.lean` and of the audited
    torus development `results/lean/twisted_open_torus/` (definitions, Lemma 5.4,
    Corollary 5.6 identity, Theorem 5.7(i),(iii),(iv), Corollary 5.8 first part);
  * the bridge to the `TwistedOpen` vocabulary (`epsTheta`, `Hred`, `Bred`,
    `Uact`, `sigmaDual`), the proof of Theorem 5.7(ii) (`T7.T7.ae_mem_S_amp_zero`),
    and the bundled statements `T7.T7.thm_torus` and `T7.T7.thm_torus_real`.
-/
import Mathlib


/-!
# Pointwise Birkhoff ergodic theorem (Hopf maximal inequality route)

We prove the pointwise ergodic theorem for an ergodic measure-preserving map on a
probability space.  Mathlib has the von Neumann mean ergodic theorem and the ergodic
decomposition, but not the pointwise Birkhoff theorem; we supply it here.
-/

set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped BigOperators Topology ENNReal

noncomputable section

namespace BirkhoffTO

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- Birkhoff sum `S_N f(x) = Σ_{k<N} f(T^k x)`. -/
def bsum (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  ∑ k ∈ Finset.range N, f (T^[k] x)

/-- Birkhoff average `A_N f(x) = N⁻¹ Σ_{k<N} f(T^k x)`. -/
def bavg (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * bsum T f N x

/-- Maximal Birkhoff sum `M_N f(x) = max(0, S_1 f(x), …, S_N f(x))`, recursively. -/
def bmax (T : X → X) (f : X → ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | N + 1, x => max 0 (f x + bmax T f N (T x))

lemma bsum_zero (f : X → ℝ) (x : X) : bsum T f 0 x = 0 := by
  simp [bsum]

lemma bsum_succ (f : X → ℝ) (N : ℕ) (x : X) :
    bsum T f (N + 1) x = f x + bsum T f N (T x) := by
  induction N generalizing x with
  | zero => simp [bsum]
  | succ N ih =>
      have h1 : bsum T f (N + 2) x = bsum T f (N + 1) x + f (T^[N+1] x) := by
        rw [bsum, Finset.sum_range_succ]; rfl
      have h2 : bsum T f (N + 1) (T x) = bsum T f N (T x) + f (T^[N] (T x)) := by
        rw [bsum, Finset.sum_range_succ]; rfl
      rw [h1, ih x, h2]
      have h3 : T^[N] (T x) = T^[N+1] x := (Function.iterate_succ_apply T N x).symm
      rw [h3]
      ring

@[simp] lemma bmax_zero (f : X → ℝ) (x : X) : bmax T f 0 x = 0 := rfl

lemma bmax_succ (f : X → ℝ) (N : ℕ) (x : X) :
    bmax T f (N + 1) x = max 0 (f x + bmax T f N (T x)) := rfl

lemma bmax_nonneg (f : X → ℝ) (N : ℕ) (x : X) : 0 ≤ bmax T f N x := by
  cases N with
  | zero => simp
  | succ N => rw [bmax_succ]; exact le_max_left _ _

lemma bmax_mono (f : X → ℝ) (N : ℕ) (x : X) : bmax T f N x ≤ bmax T f (N + 1) x := by
  induction N generalizing x with
  | zero => rw [bmax_zero, bmax_succ]; exact le_max_left _ _
  | succ N ih =>
      rw [bmax_succ, bmax_succ]
      exact max_le_max_left _ (by linarith [ih (T x)])

lemma bmax_le_of_le (f : X → ℝ) {N M : ℕ} (hNM : N ≤ M) (x : X) :
    bmax T f N x ≤ bmax T f M x := by
  induction hNM with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (bmax_mono f _ x)

/-- `bmax` dominates every partial sum up to `N`. -/
lemma bsum_le_bmax (f : X → ℝ) (N : ℕ) (x : X) {k : ℕ} (hk : k ≤ N) :
    bsum T f k x ≤ bmax T f N x := by
  induction N generalizing x k with
  | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rw [bsum_zero]
      exact bmax_nonneg f 0 x
  | succ N ih =>
      rcases eq_or_lt_of_le hk with hkEq | hklt
      · subst hkEq
        rw [bsum_succ, bmax_succ]
        have hle : bsum T f N (T x) ≤ bmax T f N (T x) := ih (T x) le_rfl
        have h1 : f x + bsum T f N (T x) ≤ f x + bmax T f N (T x) := by linarith
        exact le_trans h1 (le_max_right _ _)
      · have hkN : k ≤ N := Nat.lt_succ_iff.mp hklt
        exact le_trans (ih x hkN) (bmax_mono f N x)

/-- `bmax` is attained by a partial sum. -/
lemma bmax_attained (f : X → ℝ) (N : ℕ) (x : X) :
    ∃ k ≤ N, bmax T f N x = bsum T f k x := by
  induction N generalizing x with
  | zero => exact ⟨0, le_rfl, by rw [bmax_zero, bsum_zero]⟩
  | succ N ih =>
      rw [bmax_succ]
      by_cases h : 0 < f x + bmax T f N (T x)
      · rw [max_eq_right h.le]
        obtain ⟨k, hk, hEq⟩ := ih (T x)
        refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
        rw [bsum_succ, hEq]
      · rw [max_eq_left (le_of_not_gt h)]
        exact ⟨0, Nat.zero_le _, by rw [bsum_zero]⟩

lemma bmax_pos_iff (f : X → ℝ) (N : ℕ) (x : X) :
    0 < bmax T f N x ↔ ∃ k ≤ N, 1 ≤ k ∧ 0 < bsum T f k x := by
  constructor
  · intro h
    obtain ⟨k, hk, hEq⟩ := bmax_attained f N x
    rw [hEq] at h
    refine ⟨k, hk, ?_, h⟩
    by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    rw [bsum_zero] at h
    exact lt_irrefl 0 h
  · rintro ⟨k, hk, hk1, hpos⟩
    exact lt_of_lt_of_le hpos (bsum_le_bmax f N x hk)

/-! ## Measurability and integrability of the maximal function -/

section Probability

variable [IsProbabilityMeasure μ]

lemma measurable_bsum (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) (N : ℕ) :
    Measurable (bsum T f N) := by
  unfold bsum
  exact Finset.measurable_sum _ (fun k _ => hf.comp (hT.iterate k))

lemma measurable_bmax (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) (N : ℕ) :
    Measurable (bmax T f N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
      exact measurable_const.max (hf.add (ih.comp hT))

lemma integrable_bmax {f : X → ℝ} (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (N : ℕ) :
    Integrable (bmax T f N) μ := by
  induction N with
  | zero =>
      have hzero : bmax T f 0 = fun _ => (0 : ℝ) := by funext x; exact bmax_zero f x
      rw [hzero]
      exact integrable_zero X ℝ μ
  | succ N ih =>
      have hcomp : Integrable (fun x => bmax T f N (T x)) μ :=
        hT.integrable_comp_of_integrable ih
      have hsum : Integrable (fun x => f x + bmax T f N (T x)) μ := hf.add hcomp
      have hpos := hsum.pos_part
      -- max (f x + ...) 0 = max 0 (f x + ...)
      simpa [bmax, max_comm] using hpos

/-! ## Hopf's maximal ergodic inequality -/

/-- **Hopf maximal ergodic inequality**: for a measure-preserving map and `f ∈ L¹`,
`∫_{M_N f > 0} f ≥ 0`. -/
theorem hopf {f : X → ℝ} (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (hf_meas : Measurable f) (N : ℕ) :
    0 ≤ ∫ x in {x | 0 < bmax T f N x}, f x ∂μ := by
  rcases N with _ | N
  · have hzero : {x : X | 0 < bmax T f 0 x} = ∅ := by ext x; simp [bmax_zero]
    rw [hzero]
    simp
  · set E : Set X := {x | 0 < bmax T f (N + 1) x} with hE
    have hEmeas : MeasurableSet E :=
      measurableSet_lt measurable_const (measurable_bmax hT.measurable hf_meas (N + 1))
    have hb1 : Integrable (bmax T f (N + 1)) μ := integrable_bmax hT hf (N + 1)
    have hb0 : Integrable (fun x => bmax T f N (T x)) μ :=
      hT.integrable_comp_of_integrable (integrable_bmax hT hf N)
    have hpoint : ∀ x ∈ E, f x = bmax T f (N + 1) x - bmax T f N (T x) := by
      intro x hx
      simp only [hE, Set.mem_setOf_eq, bmax_succ] at hx
      have hpos : 0 < f x + bmax T f N (T x) := by
        by_contra hle
        push_neg at hle
        rw [max_eq_left hle] at hx
        exact lt_irrefl 0 hx
      rw [bmax_succ, max_eq_right hpos.le]
      ring
    have hEqInt : ∫ x in E, f x ∂μ =
        ∫ x in E, bmax T f (N + 1) x ∂μ - ∫ x in E, bmax T f N (T x) ∂μ := by
      rw [← integral_sub hb1.integrableOn hb0.integrableOn]
      exact setIntegral_congr_fun hEmeas (fun x hx => hpoint x hx)
    have hzero_off : ∀ x, x ∉ E → bmax T f (N + 1) x = 0 := by
      intro x hx
      simp only [hE, Set.mem_setOf_eq, not_lt] at hx
      exact le_antisymm hx (bmax_nonneg f (N + 1) x)
    have h1 : ∫ x in E, bmax T f (N + 1) x ∂μ = ∫ x, bmax T f (N + 1) x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off
    have h2 : ∫ x in E, bmax T f N (T x) ∂μ ≤ ∫ x, bmax T f N (T x) ∂μ := by
      refine setIntegral_le_integral hb0 ?_
      exact Filter.Eventually.of_forall (fun x => bmax_nonneg f N (T x))
    have h3 : ∫ x, bmax T f N (T x) ∂μ = ∫ x, bmax T f N x ∂μ := by
      have hmeas : AEStronglyMeasurable (bmax T f N) (Measure.map T μ) := by
        rw [hT.map_eq]
        exact (measurable_bmax hT.measurable hf_meas N).aestronglyMeasurable
      calc ∫ x, bmax T f N (T x) ∂μ
          = ∫ y, bmax T f N y ∂(Measure.map T μ) :=
            (integral_map hT.measurable.aemeasurable hmeas).symm
        _ = ∫ y, bmax T f N y ∂μ := by rw [hT.map_eq]
    have h4 : ∫ x, bmax T f N x ∂μ ≤ ∫ x, bmax T f (N + 1) x ∂μ := by
      exact integral_mono (integrable_bmax hT hf N) hb1 (fun x => bmax_mono f N x)
    rw [hEqInt, h1]
    linarith

/-! ## Weak maximal inequality for Birkhoff averages -/

lemma bsum_sub_const (f : X → ℝ) (lam : ℝ) (N : ℕ) (x : X) :
    bsum T (fun y => f y - lam) N x = bsum T f N x - (N : ℝ) * lam := by
  induction N generalizing x with
  | zero => simp [bsum_zero]
  | succ N ih =>
      rw [bsum_succ, bsum_succ, ih (T x)]
      push_cast
      ring

lemma bavg_sub_const (f : X → ℝ) (lam : ℝ) {N : ℕ} (hN : 1 ≤ N) (x : X) :
    bavg T (fun y => f y - lam) N x = bavg T f N x - lam := by
  unfold bavg
  rw [bsum_sub_const]
  have hNpos : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp (Nat.pos_of_ne_zero (by omega)))
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hNpos, one_mul]

/-- Continuity from below for `Measure.real` along a monotone sequence. -/
lemma measureReal_iUnion_le_of_mono {s : ℕ → Set X} (hmono : Monotone s) {c : ℝ}
    (h : ∀ N, μ.real (s N) ≤ c) : μ.real (⋃ N, s N) ≤ c := by
  have hENN := tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hne : μ (⋃ N, s N) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (Set.subset_univ _))
  have hrealTend : Tendsto (fun N => μ.real (s N)) atTop (𝓝 (μ.real (⋃ N, s N))) := by
    have hcomp := (ENNReal.tendsto_toReal hne).comp hENN
    simpa [Measure.real, Function.comp_def] using hcomp
  exact le_of_tendsto hrealTend (Filter.Eventually.of_forall h)

/-- **Weak (1,1) maximal inequality** for the one-sided Birkhoff maximal function. -/
theorem measure_exists_bavg_gt_le {f : X → ℝ} (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (hf_meas : Measurable f) {lam : ℝ} (hlam : 0 < lam) :
    μ.real {x | ∃ K : ℕ, 1 ≤ K ∧ lam < bavg T f K x} ≤ (∫ x, |f x| ∂μ) / lam := by
  classical
  let g : X → ℝ := fun y => f y - lam
  have hg_int : Integrable g μ := hf.sub (integrable_const lam)
  have hg_meas : Measurable g := hf_meas.sub measurable_const
  -- finite-N sets
  let E : ℕ → Set X := fun N => {x | 0 < bmax T g N x}
  have hEeq : ∀ N, E N = {x | ∃ K : ℕ, 1 ≤ K ∧ K ≤ N ∧ lam < bavg T f K x} := by
    intro N
    ext x
    show 0 < bmax T g N x ↔ ∃ K : ℕ, 1 ≤ K ∧ K ≤ N ∧ lam < bavg T f K x
    rw [bmax_pos_iff]
    constructor
    · rintro ⟨K, hKN, hK1, hpos⟩
      refine ⟨K, hK1, hKN, ?_⟩
      have hbs : bsum T g K x = bsum T f K x - (K : ℝ) * lam := bsum_sub_const f lam K x
      rw [hbs] at hpos
      have hKR : (0 : ℝ) < (K : ℝ) := by
        exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
      unfold bavg
      exact (lt_inv_mul_iff₀ hKR).mpr (by linarith)
    · rintro ⟨K, hK1, hKN, hgt⟩
      refine ⟨K, hKN, hK1, ?_⟩
      have hbs : bsum T g K x = bsum T f K x - (K : ℝ) * lam := bsum_sub_const f lam K x
      rw [hbs]
      have hKR : (0 : ℝ) < (K : ℝ) := by
        exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
      unfold bavg at hgt
      have h2 : (K : ℝ) * lam < bsum T f K x := (lt_inv_mul_iff₀ hKR).mp hgt
      linarith
  -- bound for each N by Hopf
  have hboundN : ∀ N, μ.real (E N) ≤ (∫ x, |f x| ∂μ) / lam := by
    intro N
    have hhopf := hopf hT hg_int hg_meas N
    set s : Set X := E N
    have hsmeas : MeasurableSet s :=
      measurableSet_lt measurable_const (measurable_bmax hT.measurable hg_meas N)
    -- rewrite ∫_s g = ∫_s f - lam * μ.real s
    have hsub : ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ - lam * μ.real s := by
      have hg' : g = fun x => f x - lam := rfl
      rw [hg']
      rw [integral_sub hf.integrableOn (integrable_const lam).integrableOn]
      simp [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
    have hboundf : ∫ x in s, f x ∂μ ≤ ∫ x, |f x| ∂μ := by
      calc ∫ x in s, f x ∂μ ≤ ∫ x in s, |f x| ∂μ := by
            refine setIntegral_mono_on hf.integrableOn hf.abs.integrableOn hsmeas ?_
            intro x _
            exact le_abs_self (f x)
        _ ≤ ∫ x, |f x| ∂μ :=
            setIntegral_le_integral hf.abs (Filter.Eventually.of_forall (fun x => abs_nonneg (f x)))
    have hμs : 0 ≤ μ.real s := MeasureTheory.measureReal_nonneg
    -- hhopf : 0 ≤ ∫_s g = ∫_s f - lam * μ.real s
    rw [hsub] at hhopf
    have h1 : lam * μ.real s ≤ ∫ x in s, f x ∂μ := by linarith
    have h2 : lam * μ.real s ≤ ∫ x, |f x| ∂μ := le_trans h1 hboundf
    rw [le_div_iff₀ hlam]
    linarith [h2]
  -- pass to the union
  have hmono : Monotone E := by
    intro N M hNM x hx
    simp only [E, Set.mem_setOf_eq] at hx ⊢
    exact lt_of_lt_of_le hx (bmax_le_of_le g hNM x)
  have hunion : (⋃ N, E N) = {x | ∃ K : ℕ, 1 ≤ K ∧ lam < bavg T f K x} := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨N, hx⟩
      obtain ⟨K, hK1, hKN, hgt⟩ := (Set.ext_iff.mp (hEeq N) x).mp hx
      exact ⟨K, hK1, hgt⟩
    · rintro ⟨K, hK1, hgt⟩
      refine ⟨K, ?_⟩
      rw [hEeq K]
      exact ⟨K, hK1, le_rfl, hgt⟩
  rw [← hunion]
  exact measureReal_iUnion_le_of_mono hmono hboundN

/-! ## Two-sided maximal inequality -/

lemma bavg_neg (f : X → ℝ) (K : ℕ) (x : X) :
    bavg T (fun y => -f y) K x = - bavg T f K x := by
  simp [bavg, bsum, Finset.sum_neg_distrib, mul_neg]

lemma bavg_const (c : ℝ) (K : ℕ) (x : X) :
    bavg T (fun _ : X => c) K x = (K : ℝ)⁻¹ * ((K : ℝ) * c) := by
  simp [bavg, bsum, Finset.sum_const, nsmul_eq_mul]

theorem measure_exists_abs_bavg_gt_le {f : X → ℝ} (hT : MeasurePreserving T μ μ)
    (hf : Integrable f μ) (hf_meas : Measurable f) {t : ℝ} (ht : 0 < t) :
    μ.real {x | ∃ K : ℕ, 1 ≤ K ∧ t < |bavg T f K x|} ≤
      2 * (∫ x, |f x| ∂μ) / t := by
  classical
  have hf_abs : Integrable (fun x => |f x|) μ := hf.abs
  have hneg_abs : ∫ x, |(-f x)| ∂μ = ∫ x, |f x| ∂μ := by
    simp only [abs_neg]
  have hneg_meas : Measurable (fun x => -f x) := hf_meas.neg
  have hneg_int : Integrable (fun x => -f x) μ := hf.neg
  have hpos := measure_exists_bavg_gt_le hT hf hf_meas ht
  have hneg := measure_exists_bavg_gt_le hT hneg_int hneg_meas ht
  rw [hneg_abs] at hneg
  let A : Set X := {x | ∃ K : ℕ, 1 ≤ K ∧ t < bavg T f K x}
  let B : Set X := {x | ∃ K : ℕ, 1 ≤ K ∧ t < bavg T (fun y => -f y) K x}
  have hsub : {x | ∃ K : ℕ, 1 ≤ K ∧ t < |bavg T f K x|} ⊆ A ∪ B := by
    intro x hx
    obtain ⟨K, hK1, hgt⟩ := hx
    by_cases hpos' : 0 ≤ bavg T f K x
    · left
      exact ⟨K, hK1, by rw [abs_of_nonneg hpos'] at hgt; exact hgt⟩
    · right
      refine ⟨K, hK1, ?_⟩
      rw [bavg_neg]
      have hneg'' : bavg T f K x < 0 := lt_of_not_ge hpos'
      have : |bavg T f K x| = - bavg T f K x := abs_of_neg hneg''
      rw [this] at hgt
      linarith
  calc μ.real {x | ∃ K : ℕ, 1 ≤ K ∧ t < |bavg T f K x|}
      ≤ μ.real (A ∪ B) := MeasureTheory.measureReal_mono hsub
    _ ≤ μ.real A + μ.real B := MeasureTheory.measureReal_union_le _ _
    _ ≤ (∫ x, |f x| ∂μ) / t + (∫ x, |f x| ∂μ) / t := add_le_add hpos hneg
    _ = 2 * (∫ x, |f x| ∂μ) / t := by ring

/-! ## Coboundaries have convergent Birkhoff averages -/

lemma bsum_coboundary (h : X → ℝ) (K : ℕ) (x : X) :
    bsum T (fun y => h y - h (T y)) K x = h x - h (T^[K] x) := by
  induction K generalizing x with
  | zero => simp [bsum]
  | succ K ih =>
      rw [bsum_succ, ih (T x)]
      rw [Function.iterate_succ_apply]
      ring

/-- If `h ∈ L²` and `T` is measure preserving, then `h(T^K x)/K → 0` a.e. -/
lemma tendsto_iterate_div_of_memLp (hT : MeasurePreserving T μ μ) {h : X → ℝ}
    (hh : MemLp h 2 μ) (hh_meas : Measurable h) :
    ∀ᵐ x ∂μ, Tendsto (fun K : ℕ => h (T^[K] x) / K) atTop (𝓝 0) := by
  classical
  have hint2 : Integrable (fun x => h x ^ 2) μ := hh.integrable_sq
  set C : ℝ := ∫ x, h x ^ 2 ∂μ with hCdef
  have hC0 : 0 ≤ C := integral_nonneg_of_ae
    (Filter.Eventually.of_forall (fun x => sq_nonneg (h x)))
  -- Borel--Cantelli gives: for each n, a.e. `|h(T^K x)| ≤ K/(n+1)` eventually
  have hBC : ∀ n : ℕ, ∀ᵐ x ∂μ, ∀ᶠ K : ℕ in atTop,
      |h (T^[K] x)| ≤ (K : ℝ) / ((n : ℝ) + 1) := by
    intro n
    let eps : ℝ := 1 / ((n : ℝ) + 1)
    have heps : 0 < eps := by positivity
    let s : ℕ → Set X := fun K =>
      if K = 0 then ∅ else {y : X | eps * (K : ℝ) < |h (T^[K] y)|}
    have hbound : ∀ K : ℕ, μ.real (s K) ≤ C * eps⁻¹ ^ 2 / (K : ℝ) ^ 2 := by
      intro K
      rcases Nat.eq_zero_or_pos K with hK | hKpos
      · subst hK
        simp [s]
      · have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
        have hKne : K ≠ 0 := Nat.pos_iff_ne_zero.mp hKpos
        have hsK : s K = (T^[K]) ⁻¹' {y : X | eps * (K : ℝ) < |h y|} := by
          simp [s, hKne]
        rw [hsK]
        have hpre : μ.real ((T^[K]) ⁻¹' {y : X | eps * (K : ℝ) < |h y|}) =
            μ.real {y : X | eps * (K : ℝ) < |h y|} :=
          (hT.iterate K).measureReal_preimage
            (measurableSet_lt measurable_const hh_meas.abs).nullMeasurableSet
        rw [hpre]
        set t : ℝ := (eps * (K : ℝ)) ^ 2 with htdef
        have htpos : 0 < t := by positivity
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (μ := μ) (f := fun y => h y ^ 2)
          (Filter.Eventually.of_forall (fun y => sq_nonneg (h y))) hint2 t
        have hsub : {y : X | eps * (K : ℝ) < |h y|} ⊆ {y : X | t ≤ h y ^ 2} := by
          intro y hy
          have habs : eps * (K : ℝ) < |h y| := hy
          have h1 : (eps * (K : ℝ)) ^ 2 < |h y| ^ 2 :=
            pow_lt_pow_left₀ habs (by positivity : (0:ℝ) ≤ eps * (K:ℝ)) two_ne_zero
          have h2 : |h y| ^ 2 = h y ^ 2 := sq_abs (h y)
          show t ≤ h y ^ 2
          rw [show t = (eps * (K : ℝ)) ^ 2 from rfl, ← h2]
          exact h1.le
        have hle := MeasureTheory.measureReal_mono hsub (measure_ne_top μ _)
        calc μ.real {y : X | eps * (K : ℝ) < |h y|}
            ≤ μ.real {y : X | t ≤ h y ^ 2} := hle
          _ ≤ C / t := by
              rw [le_div_iff₀ htpos]
              rw [mul_comm]
              simpa [hCdef] using hmarkov
          _ = C * eps⁻¹ ^ 2 / (K : ℝ) ^ 2 := by
              simp only [t]
              rw [mul_pow]
              field_simp
    -- summability of the dominating sequence
    have hsumm_real : Summable (fun K : ℕ => μ.real (s K)) := by
      have hdom : Summable (fun K : ℕ => C * eps⁻¹ ^ 2 / (K : ℝ) ^ 2) := by
        have h1 : Summable (fun K : ℕ => ((K : ℝ) ^ 2)⁻¹) := by
          have := Real.summable_nat_pow_inv (p := 2)
          exact this.mpr (by norm_num)
        have h2 := h1.mul_left (C * eps⁻¹ ^ 2)
        refine h2.congr (fun K => ?_)
        rw [div_eq_mul_inv]
      exact Summable.of_nonneg_of_le (fun K => MeasureTheory.measureReal_nonneg) hbound hdom
    have htsum_ne_top : (∑' K, μ (s K)) ≠ ⊤ := by
      have hEq : ∀ K, μ (s K) = ENNReal.ofReal (μ.real (s K)) := by
        intro K
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ (s K))]
      simp_rw [hEq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun K => MeasureTheory.measureReal_nonneg) hsumm_real]
      simp [ENNReal.ofReal_lt_top.ne]
    have hae := MeasureTheory.ae_eventually_notMem (μ := μ) htsum_ne_top
    filter_upwards [hae] with x hx
    filter_upwards [hx, Filter.eventually_ge_atTop (1 : ℕ)] with K hK hK1
    have hKne : K ≠ 0 := by omega
    simp only [s, if_neg hKne, Set.mem_setOf_eq, not_lt] at hK
    simpa [eps, div_eq_mul_inv, mul_comm] using hK
  -- combine countably many full-measure sets
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, ∀ᶠ K : ℕ in atTop,
      |h (T^[K] x)| ≤ (K : ℝ) / ((n : ℝ) + 1) :=
    (eventually_countable_forall (l := ae μ)).mpr hBC
  filter_upwards [hall] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hx n)
  refine ⟨max (n + 1) N, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := by
    have : n + 1 ≤ K := le_trans (le_max_left _ _) hK
    omega
  have hKN : N ≤ K := le_trans (le_max_right _ _) hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hle : |h (T^[K] x)| ≤ (K : ℝ) / ((n : ℝ) + 1) := hN K hKN
  rw [dist_eq_norm, Real.norm_eq_abs, sub_zero, abs_div, abs_of_pos hKpos]
  calc |h (T^[K] x)| / (K : ℝ) ≤ ((K : ℝ) / ((n : ℝ) + 1)) / (K : ℝ) :=
        div_le_div_of_nonneg_right hle hKpos.le
    _ = 1 / ((n : ℝ) + 1) := by field_simp
    _ < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hn' : 1 / ε < (n : ℝ) := hn
        have h1 : 1 < (n : ℝ) * ε := by
          have := (div_lt_iff₀ hε).mp hn'
          linarith
        push_cast
        nlinarith

/-! ## The convergence class: constants, coboundaries, and `L¹` closure -/

lemma measurable_bavg (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) (K : ℕ) :
    Measurable (bavg T f K) := by
  unfold bavg
  exact measurable_const.mul (measurable_bsum hT hf K)

lemma bavg_sub (f1 f2 : X → ℝ) (K : ℕ) (x : X) :
    bavg T (fun y => f1 y - f2 y) K x = bavg T f1 K x - bavg T f2 K x := by
  simp [bavg, bsum, Finset.sum_sub_distrib, mul_sub]

/-- Coboundaries have Birkhoff averages tending to `0` a.e. -/
lemma ae_tendsto_coboundary (hT : MeasurePreserving T μ μ) {h : X → ℝ}
    (hh : MemLp h 2 μ) (hh_meas : Measurable h) :
    ∀ᵐ x ∂μ, Tendsto (fun K : ℕ => bavg T (fun y => h y - h (T y)) K x) atTop (𝓝 0) := by
  have h1 := tendsto_iterate_div_of_memLp hT hh hh_meas
  have h2 : ∀ x : X, Tendsto (fun K : ℕ => h x / K) atTop (𝓝 0) := by
    intro x
    have h := (tendsto_const_nhds (x := h x)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h
  filter_upwards [h1] with x hx
  have hsum := (h2 x).sub hx
  have hsum0 : Tendsto (fun K : ℕ => h x / K - h (T^[K] x) / K) atTop (𝓝 0) := by
    simpa using hsum
  refine hsum0.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  rw [bavg, bsum_coboundary]
  field_simp [hKne]

/-- Constant functions have convergent Birkhoff averages. -/
lemma ae_tendsto_const (c : ℝ) :
    ∀ᵐ x ∂μ, Tendsto (fun K : ℕ => bavg T (fun _ : X => c) K x) atTop (𝓝 c) := by
  refine Filter.Eventually.of_forall (fun x => ?_)
  have hev : (fun K : ℕ => bavg T (fun _ : X => c) K x) =ᶠ[atTop] (fun _ => c) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
    rw [bavg_const]
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    field_simp
  exact (tendsto_const_nhds (x := c)).congr' hev.symm

/-- **Closedness in `L¹`**: if `g j → f` in `L¹` and the Birkhoff averages of every `g j`
converge a.e., then so do those of `f`. -/
lemma ae_tendsto_of_tendsto_L1 (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ) (hf_meas : Measurable f)
    {g : ℕ → X → ℝ} (hg_int : ∀ j, Integrable (g j) μ) (hg_meas : ∀ j, Measurable (g j))
    (hg_conv : ∀ j, ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun K : ℕ => bavg T (g j) K x) atTop (𝓝 L))
    (hg_lim : Tendsto (fun j => ∫ x, |g j x - f x| ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun K : ℕ => bavg T f K x) atTop (𝓝 L) := by
  classical
  have hconv : ∀ᵐ x ∂μ, ∀ j : ℕ, ∃ L : ℝ, Tendsto (fun K : ℕ => bavg T (g j) K x) atTop (𝓝 L) :=
    (eventually_countable_forall (l := ae μ)).mpr hg_conv
  let bad : ℕ → Set X := fun n => ⋂ N : ℕ, ⋃ K : ℕ, ⋃ (_ : N + 1 ≤ K), ⋃ M : ℕ, ⋃ (_ : N + 1 ≤ M),
      {x : X | (1 : ℝ) / ((n : ℝ) + 1) < |bavg T f K x - bavg T f M x|}
  have hbad_meas : ∀ n, MeasurableSet (bad n) := by
    intro n
    refine MeasurableSet.iInter (fun N => MeasurableSet.iUnion (fun K => ?_))
    refine MeasurableSet.iUnion (fun _ => MeasurableSet.iUnion (fun M => ?_))
    refine MeasurableSet.iUnion (fun _ => ?_)
    exact measurableSet_lt measurable_const
      (((measurable_bavg hT.measurable hf_meas K).sub
        (measurable_bavg hT.measurable hf_meas M)).abs)
  have hbad_zero : ∀ n, μ (bad n) = 0 := by
    intro n
    set δ : ℝ := 1 / ((n : ℝ) + 1) with hδdef
    have hδpos : 0 < δ := by positivity
    have hle_all : ∀ j, μ.real (bad n) ≤ 8 * (∫ x, |g j x - f x| ∂μ) / δ := by
      intro j
      let Cj : Set X := {x | ∃ L : ℝ, Tendsto (fun K : ℕ => bavg T (g j) K x) atTop (𝓝 L)}
      have hCj : μ Cjᶜ = 0 := by
        have hmem : ∀ᵐ x ∂μ, x ∈ Cj := hg_conv j
        rw [ae_iff] at hmem
        have hset : {x : X | ¬ x ∈ Cj} = Cjᶜ := by ext x; simp
        rwa [hset] at hmem
      have hsub : bad n ∩ Cj ⊆
          {x : X | ∃ K : ℕ, 1 ≤ K ∧ δ / 4 < |bavg T (fun y => g j y - f y) K x|} := by
        intro x hx
        obtain ⟨hxbad, ⟨L, hL⟩⟩ := hx
        rw [Metric.tendsto_atTop] at hL
        obtain ⟨Nj, hNj⟩ := hL (δ / 4) (by positivity)
        have hxN := Set.mem_iInter.mp hxbad Nj
        simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hxN
        obtain ⟨K, hKN, M, hMN, hgt⟩ := hxN
        have hdK : dist (bavg T (g j) K x) L < δ / 4 := hNj K (by omega)
        have hdM : dist (bavg T (g j) M x) L < δ / 4 := hNj M (by omega)
        have hclose : |bavg T (g j) K x - bavg T (g j) M x| < δ / 2 := by
          rw [← Real.dist_eq]
          calc dist (bavg T (g j) K x) (bavg T (g j) M x)
              ≤ dist (bavg T (g j) K x) L + dist L (bavg T (g j) M x) := dist_triangle _ _ _
            _ = dist (bavg T (g j) K x) L + dist (bavg T (g j) M x) L := by rw [dist_comm L]
            _ < δ / 4 + δ / 4 := add_lt_add hdK hdM
            _ = δ / 2 := by ring
        have hdiffK : bavg T (fun y => g j y - f y) K x =
            bavg T (g j) K x - bavg T f K x := bavg_sub (g j) f K x
        have hdiffM : bavg T (fun y => g j y - f y) M x =
            bavg T (g j) M x - bavg T f M x := bavg_sub (g j) f M x
        have hsum_gt : δ / 2 < |bavg T (fun y => g j y - f y) K x| +
            |bavg T (fun y => g j y - f y) M x| := by
          have hid : bavg T f K x - bavg T f M x =
              - (bavg T (fun y => g j y - f y) K x) +
                bavg T (fun y => g j y - f y) M x +
                (bavg T (g j) K x - bavg T (g j) M x) := by
            rw [hdiffK, hdiffM]; ring
          have htri : |bavg T f K x - bavg T f M x| ≤
              |bavg T (fun y => g j y - f y) K x| +
                |bavg T (fun y => g j y - f y) M x| +
                |bavg T (g j) K x - bavg T (g j) M x| := by
            rw [hid]
            have h1 : |-(bavg T (fun y => g j y - f y) K x) +
                  bavg T (fun y => g j y - f y) M x +
                  (bavg T (g j) K x - bavg T (g j) M x)|
                ≤ |-(bavg T (fun y => g j y - f y) K x) +
                    bavg T (fun y => g j y - f y) M x| +
                  |bavg T (g j) K x - bavg T (g j) M x| := abs_add_le _ _
            have h2 : |-(bavg T (fun y => g j y - f y) K x) +
                    bavg T (fun y => g j y - f y) M x|
                ≤ |-(bavg T (fun y => g j y - f y) K x)| +
                    |bavg T (fun y => g j y - f y) M x| := abs_add_le _ _
            rw [abs_neg] at h2
            linarith
          linarith
        have hKpos : 1 ≤ K := by omega
        by_cases hKbig : δ / 4 < |bavg T (fun y => g j y - f y) K x|
        · exact ⟨K, hKpos, hKbig⟩
        · push_neg at hKbig
          refine ⟨M, by omega, ?_⟩
          have hMbig : δ / 4 < |bavg T (fun y => g j y - f y) M x| := by
            have := abs_nonneg (bavg T (fun y => g j y - f y) K x)
            linarith
          exact hMbig
      have hmeas_union : μ {x : X | ∃ K : ℕ, 1 ≤ K ∧ δ / 4 <
          |bavg T (fun y => g j y - f y) K x|} ≠ ∞ := measure_ne_top μ _
      have hmeas_set : MeasurableSet {x : X | ∃ K : ℕ, 1 ≤ K ∧ δ / 4 <
          |bavg T (fun y => g j y - f y) K x|} := by
        have hEq : {x : X | ∃ K : ℕ, 1 ≤ K ∧ δ / 4 <
            |bavg T (fun y => g j y - f y) K x|} =
            ⋃ K : ℕ, ⋃ (_ : 1 ≤ K),
              {x : X | δ / 4 < |bavg T (fun y => g j y - f y) K x|} := by
          ext x; simp
        rw [hEq]
        refine MeasurableSet.iUnion (fun K => ?_)
        refine MeasurableSet.iUnion (fun (_ : 1 ≤ K) => ?_)
        exact measurableSet_lt measurable_const
          ((measurable_bavg hT.measurable (hg_meas j |>.sub hf_meas) K).abs)
      have hmax := measure_exists_abs_bavg_gt_le (T := T) (μ := μ)
        (f := fun y => g j y - f y) hT (hg_int j |>.sub hf)
        (hg_meas j |>.sub hf_meas) (show (0:ℝ) < δ / 4 by positivity)
      have hμCj : μ.real Cjᶜ = 0 := by
        rw [Measure.real, hCj, ENNReal.toReal_zero]
      have hsub_union : bad n ⊆ (bad n ∩ Cj) ∪ Cjᶜ := by
        intro x hx
        by_cases hxC : x ∈ Cj
        · left; exact ⟨hx, hxC⟩
        · right; exact hxC
      calc μ.real (bad n) ≤ μ.real ((bad n ∩ Cj) ∪ Cjᶜ) :=
            MeasureTheory.measureReal_mono hsub_union
        _ ≤ μ.real (bad n ∩ Cj) + μ.real Cjᶜ := MeasureTheory.measureReal_union_le _ _
        _ ≤ μ.real {x : X | ∃ K : ℕ, 1 ≤ K ∧ δ / 4 <
              |bavg T (fun y => g j y - f y) K x|} + 0 := by
            have hle := MeasureTheory.measureReal_mono hsub hmeas_union
            linarith
        _ ≤ 2 * (∫ x, |g j x - f x| ∂μ) / (δ / 4) := by
            simpa only [add_zero] using hmax
        _ = 8 * (∫ x, |g j x - f x| ∂μ) / δ := by ring
    have htend : Tendsto (fun j => 8 * (∫ x, |g j x - f x| ∂μ) / δ) atTop (𝓝 0) := by
      have h := (hg_lim.const_mul 8).div_const δ
      simpa using h
    have hle0 : μ.real (bad n) ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hle_all)
    have hzero : μ.real (bad n) = 0 := le_antisymm hle0 MeasureTheory.measureReal_nonneg
    exact (MeasureTheory.measureReal_eq_zero_iff).mp hzero
  have hUnion : μ (⋃ n, bad n) = 0 := MeasureTheory.measure_iUnion_null hbad_zero
  have hae_good : ∀ᵐ x ∂μ, x ∉ ⋃ n, bad n := by
    rw [ae_iff]
    have hset : {x : X | ¬ x ∉ ⋃ n, bad n} = ⋃ n, bad n := by ext x; simp
    rw [hset]
    exact hUnion
  filter_upwards [hae_good] with x hx
  have hx_bad : ∀ n, x ∉ bad n := by
    intro n h; exact hx (Set.mem_iUnion.mpr ⟨n, h⟩)
  have hgood : ∀ n : ℕ, ∃ N : ℕ, ∀ K M : ℕ, N + 1 ≤ K → N + 1 ≤ M →
      |bavg T f K x - bavg T f M x| ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hnb := hx_bad n
    simp only [bad, Set.mem_iInter, Set.mem_iUnion] at hnb
    push_neg at hnb
    simp only [Set.mem_setOf_eq, not_lt] at hnb
    obtain ⟨N, hN⟩ := hnb
    exact ⟨N, fun K M hK hM => hN K hK M hM⟩
  have hcauchy : CauchySeq (fun K : ℕ => bavg T f K x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    obtain ⟨N, hN⟩ := hgood n
    refine ⟨N + 1, fun K hK M hM => ?_⟩
    rw [Real.dist_eq]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h2 : 1 / ε < (n : ℝ) := hn
      have h3 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h2
      linarith
    exact lt_of_le_of_lt (hN K M hK hM) h1
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨L, hL⟩

end Probability

end BirkhoffTO



open Filter Topology MeasureTheory
open scoped BigOperators Topology ENNReal

noncomputable section

namespace TestD

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {T : X → X}

/-- Weighted average `W_K g(x) = K⁻¹ Σ_{j<K} (K-j) g(T^j x)`. -/
def wfun (T : X → X) (g : X → ℝ) (K : ℕ) (x : X) : ℝ :=
  (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) * g (T^[j] x)

lemma sum_telescope_sub (g : X → ℝ) (K : ℕ) (x : X) :
    (∑ j ∈ Finset.range K, (g (T^[j] x) - g (T^[j+1] x))) = g x - g (T^[K] x) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      ring

lemma weighted_identity (g : X → ℝ) (K : ℕ) (x : X) :
    (∑ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) * (g (T^[j] x) - g (T^[j+1] x))) =
      (K : ℝ) * g x - ∑ j ∈ Finset.range K, g (T^[j] x) + (g x - g (T^[K] x)) := by
  induction K generalizing x with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have hstep : (∑ j ∈ Finset.range K,
            ((K + 1 - j : ℕ) : ℝ) * (g (T^[j] x) - g (T^[j+1] x))) =
          (∑ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) * (g (T^[j] x) - g (T^[j+1] x)))
            + (g x - g (T^[K] x)) := by
        rw [← sum_telescope_sub (T := T) g K x, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjle : j ≤ K := by
          have hlt : j < K := Finset.mem_range.mp hj
          omega
        have hcast : ((K + 1 - j : ℕ) : ℝ) = ((K - j : ℕ) : ℝ) + 1 := by
          have h : K + 1 - j = (K - j) + 1 := by omega
          rw [h]; push_cast; ring
        rw [hcast]; ring
      rw [hstep, ih x]
      have hlast : ((K + 1 - K : ℕ) : ℝ) * (g (T^[K] x) - g (T^[K+1] x)) =
          g (T^[K] x) - g (T^[K+1] x) := by simp
      rw [hlast]
      rw [Finset.sum_range_succ (fun j => g (T^[j] x)) K]
      push_cast
      ring

lemma wfun_sub_comp (g : X → ℝ) {K : ℕ} (hK : 1 ≤ K) (x : X) :
    wfun T g K x - wfun T g K (T x) =
      g x - ((K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, g (T^[j] x)) +
        (K : ℝ)⁻¹ * (g x - g (T^[K] x)) := by
  unfold wfun
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (by omega))
  have hdiff : (∑ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) * g (T^[j] x)) -
      (∑ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) * g (T^[j] (T x))) =
      (K : ℝ) * g x - ∑ j ∈ Finset.range K, g (T^[j] x) + (g x - g (T^[K] x)) := by
    have h1 : (∑ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) * g (T^[j] (T x))) =
        ∑ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) * g (T^[j+1] x) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Function.iterate_succ_apply]
    rw [h1]
    have h2 := weighted_identity (T := T) g K x
    rw [← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  calc (K:ℝ)⁻¹ * (∑ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) * g (T^[j] x)) -
        (K:ℝ)⁻¹ * (∑ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) * g (T^[j] (T x)))
      = (K:ℝ)⁻¹ * ((∑ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) * g (T^[j] x)) -
          (∑ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) * g (T^[j] (T x)))) := by ring
    _ = (K:ℝ)⁻¹ * ((K : ℝ) * g x - ∑ j ∈ Finset.range K, g (T^[j] x) + (g x - g (T^[K] x))) := by
        rw [hdiff]
    _ = g x - ((K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, g (T^[j] x)) +
          (K : ℝ)⁻¹ * (g x - g (T^[K] x)) := by
        field_simp

end TestD

namespace TestD2

open TestD

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {T : X → X}

/-- Koopman operator `g ↦ g ∘ T` on `L²`. -/
noncomputable def koopman (hT : MeasurePreserving T μ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (μ := μ) (μb := μ) T hT).toContinuousLinearMap

lemma koopman_norm_le_one (hT : MeasurePreserving T μ μ) : ‖koopman hT‖ ≤ 1 := by
  have hiso : ∀ x, ‖koopman hT x‖ = ‖x‖ := fun x => by
    simp [koopman, LinearIsometry.coe_toContinuousLinearMap]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [hiso x, one_mul]

lemma ae_comp_of_ae_eq (hT : MeasurePreserving T μ μ) {f g : X → ℝ} (h : f =ᵐ[μ] g) :
    f ∘ T =ᵐ[μ] g ∘ T := by
  have h' : ∀ᵐ y ∂μ, f y = g y := h
  have hN : μ {y | f y ≠ g y} = 0 := by rwa [ae_iff] at h'
  have hle : μ {x | (f ∘ T) x ≠ (g ∘ T) x} ≤ μ {y | f y ≠ g y} := by
    refine le_trans (measure_mono ?_) (hT.measure_preimage_le _)
    intro x hx hEq
    exact hx (by simp [hEq])
  have h0 : μ {x | (f ∘ T) x ≠ (g ∘ T) x} = 0 :=
    le_antisymm (le_trans hle (le_of_eq hN)) (by positivity)
  show ∀ᵐ x ∂μ, (f ∘ T) x = (g ∘ T) x
  rwa [ae_iff]

lemma koopman_iterate_coeFn (hT : MeasurePreserving T μ μ) (k : ℕ) (g : Lp ℝ 2 μ) :
    (((koopman hT)^[k]) g : X → ℝ) =ᵐ[μ] fun x => g (T^[k] x) := by
  induction k with
  | zero =>
      filter_upwards with x
      simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 : (((koopman hT) (((koopman hT)^[k]) g)) : X → ℝ) =ᵐ[μ]
          fun x => (((koopman hT)^[k]) g) (T x) := by
        have hh := Lp.coeFn_compMeasurePreserving (((koopman hT)^[k]) g) hT
        simpa [koopman, LinearIsometry.coe_toContinuousLinearMap, Function.comp_def] using hh
      have h2 : (fun x => (((koopman hT)^[k]) g) (T x)) =ᵐ[μ] fun x => g (T^[k] (T x)) :=
        ae_comp_of_ae_eq hT ih
      have h3 : (fun x => g (T^[k] (T x))) = fun x => g (T^[k+1] x) := by
        funext x; rw [Function.iterate_succ_apply]
      exact h1.trans (h2.trans (Filter.EventuallyEq.of_eq h3))

lemma koopman_sum_coeFn (hT : MeasurePreserving T μ μ) (g : Lp ℝ 2 μ) (K : ℕ) :
    ((∑ k ∈ Finset.range K, ((koopman hT)^[k]) g : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
      fun x => ∑ k ∈ Finset.range K, g (T^[k] x) := by
  induction K with
  | zero => filter_upwards with x; simp
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have hadd := Lp.coeFn_add (∑ k ∈ Finset.range K, ((koopman hT)^[k]) g)
        (((koopman hT)^[K]) g)
      have hiter := koopman_iterate_coeFn hT K g
      filter_upwards [hadd, ih, hiter] with x hx1 hx2 hx3
      simp only [Pi.add_apply] at hx1 ⊢
      conv_rhs => rw [Finset.sum_range_succ]
      rw [hx1, hx2, hx3]

/-- The `L²` element `birkhoffAverage ℝ V id K g` is a.e. equal to the classical
Birkhoff average of the function `g`. -/
lemma birkhoffAverage_koopman_coeFn (hT : MeasurePreserving T μ μ) (g : Lp ℝ 2 μ) (K : ℕ) :
    ((birkhoffAverage ℝ (koopman hT) (id : Lp ℝ 2 μ → Lp ℝ 2 μ) K g : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
      fun x => (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, g (T^[k] x) := by
  let BA : Lp ℝ 2 μ := birkhoffAverage ℝ (koopman hT) (id : Lp ℝ 2 μ → Lp ℝ 2 μ) K g
  have hBA : BA = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, ((koopman hT)^[k]) g := rfl
  change (BA : X → ℝ) =ᵐ[μ] _
  rw [hBA]
  have hsm := Lp.coeFn_smul ((K : ℝ)⁻¹)
    (∑ k ∈ Finset.range K, ((koopman hT)^[k]) g)
  have hsum := koopman_sum_coeFn hT g K
  filter_upwards [hsm, hsum] with x hx1 hx2
  simp only [Pi.smul_apply, smul_eq_mul] at hx1 ⊢
  rw [hx1, hx2]

/-- L¹ norm of an `L²` element is controlled by its `L²` norm. -/
lemma integral_abs_le_norm_L2 (v : Lp ℝ 2 μ) : ∫ x, |v x| ∂μ ≤ ‖v‖ := by
  have hm2 : MemLp (fun x => v x) 2 μ := ⟨Lp.aestronglyMeasurable v, Lp.eLpNorm_lt_top v⟩
  have hm1 : MemLp (fun x => v x) 1 μ := hm2.mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hint : Integrable (fun x => |v x|) μ := (memLp_one_iff_integrable.mp hm1).abs
  have h1 : eLpNorm (fun x => v x) 1 μ ≤ eLpNorm (fun x => v x) 2 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hm2.aestronglyMeasurable
  have h2 : (eLpNorm (fun x => v x) 1 μ).toReal ≤ (eLpNorm (fun x => v x) 2 μ).toReal :=
    ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) h1
  have hL : (eLpNorm (fun x => v x) 1 μ).toReal = ∫ x, |v x| ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => |v x|) (by
      exact Filter.Eventually.of_forall (fun x => abs_nonneg (v x))) hint.aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro x
    rw [← ofReal_norm]
    simp [Real.norm_eq_abs]
  have hR : (eLpNorm (fun x => v x) 2 μ).toReal = ‖v‖ := by
    rw [Lp.norm_def]
  rw [← hL, ← hR]
  exact h2

lemma integrable_comp_iterate_of_memLp (hT : MeasurePreserving T μ μ) (g : Lp ℝ 2 μ) (k : ℕ) :
    Integrable (fun x => (g : X → ℝ) (T^[k] x)) μ := by
  have hm2 : MemLp (fun x => (g : X → ℝ) x) 2 μ := ⟨Lp.aestronglyMeasurable g, Lp.eLpNorm_lt_top g⟩
  have hm1 : MemLp (fun x => (g : X → ℝ) x) 1 μ := hm2.mono_exponent (by norm_num)
  have hint : Integrable (fun x => (g : X → ℝ) x) μ := memLp_one_iff_integrable.mp hm1
  exact (hT.iterate k).integrable_comp_of_integrable hint

lemma integral_abs_comp_iterate (hT : MeasurePreserving T μ μ) (g : Lp ℝ 2 μ) (k : ℕ) :
    ∫ x, |(g : X → ℝ) (T^[k] x)| ∂μ = ∫ x, |(g : X → ℝ) x| ∂μ := by
  have hmeas : AEStronglyMeasurable (fun y => |(g : X → ℝ) y|) (Measure.map (T^[k]) μ) := by
    rw [(hT.iterate k).map_eq]
    exact continuous_abs.comp_aestronglyMeasurable
      (show AEStronglyMeasurable (fun x => (g : X → ℝ) x) μ from Lp.aestronglyMeasurable g)
  calc ∫ x, |(g : X → ℝ) (T^[k] x)| ∂μ
      = ∫ y, |(g : X → ℝ) y| ∂(Measure.map (T^[k]) μ) :=
        (integral_map (hT.iterate k).measurable.aemeasurable hmeas).symm
    _ = ∫ y, |(g : X → ℝ) y| ∂μ := by rw [(hT.iterate k).map_eq]

lemma integrable_bavg_memLp (hT : MeasurePreserving T μ μ) (g : Lp ℝ 2 μ) (K : ℕ) :
    Integrable (fun x => (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x)) μ := by
  have hsum : Integrable (fun x => ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x)) μ := by
    exact integrable_finsetSum _ (fun k _ => integrable_comp_iterate_of_memLp hT g k)
  exact hsum.const_mul _

/-- **Density in `L²`**: for each `g ∈ L²` there is `c : ℝ` and a sequence of
`c + (h_K - h_K ∘ T)` converging to `g` in `L¹`. -/
lemma exists_const_coboundary_L1_tendsto (hT : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (g : Lp ℝ 2 μ) :
    ∃ c : ℝ, Tendsto (fun K : ℕ => ∫ x,
      |(c + (wfun T (fun y => g y) K x - wfun T (fun y => g y) K (T x))) - g x| ∂μ)
      atTop (𝓝 0) := by
  let V := koopman hT
  have hV : ‖V‖ ≤ 1 := koopman_norm_le_one hT
  let Ksub : Submodule ℝ (Lp ℝ 2 μ) := V.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  let pK : Ksub := Ksub.orthogonalProjectionOnto g
  have hpK : V (pK : Lp ℝ 2 μ) = (pK : Lp ℝ 2 μ) := pK.2
  have hcomp : (pK : Lp ℝ 2 μ).1.compMeasurePreserving T hT = (pK : Lp ℝ 2 μ).1 := by
    have := congrArg Subtype.val hpK
    simpa [V, koopman, LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreserving_val]
      using this
  obtain ⟨c, hc⟩ := herg.eq_const_of_compMeasurePreserving_eq hcomp
  have hpconst : (pK : Lp ℝ 2 μ) = MemLp.toLp (fun _ : X => c) (memLp_const (μ := μ) (p := 2) c) := by
    apply Subtype.ext
    rw [hc]
    rfl
  have hlim : Tendsto (fun K : ℕ => birkhoffAverage ℝ V (id : Lp ℝ 2 μ → Lp ℝ 2 μ) K g)
      atTop (𝓝 (pK : Lp ℝ 2 μ)) :=
    ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection (𝕜 := ℝ) V hV g
  -- convergence of `bavg g K` to `c` in L¹
  have hL1 : Tendsto (fun K : ℕ => ∫ x,
      |(K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x) - c| ∂μ) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun K : ℕ =>
        ‖birkhoffAverage ℝ V (id : Lp ℝ 2 μ → Lp ℝ 2 μ) K g - pK‖) atTop (𝓝 0) := by
      have hsub := hlim.sub (tendsto_const_nhds (x := (pK : Lp ℝ 2 μ)))
      simpa using hsub.norm
    refine squeeze_zero (fun K => integral_nonneg (fun x => abs_nonneg _)) (fun K => ?_) hnorm
    let B : Lp ℝ 2 μ := birkhoffAverage ℝ V (id : Lp ℝ 2 μ → Lp ℝ 2 μ) K g - pK
    have hae1 := birkhoffAverage_koopman_coeFn (T := T) hT g K
    have hae2 : ((pK : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun _ => c := by
      rw [hpconst]
      simpa using (MemLp.coeFn_toLp (memLp_const (μ := μ) (p := 2) c))
    have hae : (fun x => |(K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x) - c|) =ᵐ[μ]
        fun x => |(B : X → ℝ) x| := by
      have hB : (B : X → ℝ) =ᵐ[μ] fun x =>
          ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x)) - c := by
        have hsub := Lp.coeFn_sub
          (birkhoffAverage ℝ V (id : Lp ℝ 2 μ → Lp ℝ 2 μ) K g) (pK : Lp ℝ 2 μ)
        filter_upwards [hsub, hae1, hae2] with x hx1 hx2 hx3
        simp only [Pi.sub_apply] at hx1 ⊢
        rw [hx1, hx2, hx3]
      filter_upwards [hB] with x hx
      rw [hx]
    rw [integral_congr_ae hae]
    exact integral_abs_le_norm_L2 B
  refine ⟨c, ?_⟩
  have hgf_int : Integrable (fun x => (g : X → ℝ) x) μ := by
    have hm2 : MemLp (fun x => (g : X → ℝ) x) 2 μ :=
      ⟨Lp.aestronglyMeasurable g, Lp.eLpNorm_lt_top g⟩
    exact memLp_one_iff_integrable.mp (hm2.mono_exponent (by norm_num))
  have hgf_abs_int : Integrable (fun x => |(g : X → ℝ) x|) μ := hgf_int.abs
  have hw : ∀ K : ℕ, 1 ≤ K → ∀ x : X,
      (c + (wfun T (fun y => g y) K x - wfun T (fun y => g y) K (T x))) - (g : X → ℝ) x =
        (c - ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x))) +
          (K : ℝ)⁻¹ * ((g : X → ℝ) x - (g : X → ℝ) (T^[K] x)) := by
    intro K hK x
    have h := wfun_sub_comp (T := T) (fun y => (g : X → ℝ) y) hK x
    rw [h]
    ring
  have hbound : ∀ K : ℕ, 1 ≤ K → ∫ x,
      |(c + (wfun T (fun y => g y) K x - wfun T (fun y => g y) K (T x))) - (g : X → ℝ) x| ∂μ ≤
      (∫ x, |(K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x) - c| ∂μ) +
        (K : ℝ)⁻¹ * (2 * ∫ x, |(g : X → ℝ) x| ∂μ) := by
    intro K hK
    let A : X → ℝ := fun x => |(K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x) - c|
    let D : X → ℝ := fun x => (K : ℝ)⁻¹ * (|(g : X → ℝ) x| + |(g : X → ℝ) (T^[K] x)|)
    have hpt : ∀ x,
        |(c + (wfun T (fun y => g y) K x - wfun T (fun y => g y) K (T x))) - (g : X → ℝ) x| ≤
          A x + D x := by
      intro x
      have hrell := hw K hK x
      rw [hrell]
      show |(c - ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x))) +
          (K : ℝ)⁻¹ * ((g : X → ℝ) x - (g : X → ℝ) (T^[K] x))| ≤ A x + D x
      have h1 : |(c - ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x))) +
          (K : ℝ)⁻¹ * ((g : X → ℝ) x - (g : X → ℝ) (T^[K] x))| ≤
          |c - ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x))| +
            |(K : ℝ)⁻¹ * ((g : X → ℝ) x - (g : X → ℝ) (T^[K] x))| := abs_add_le _ _
      have h2 : |c - ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x))| =
          A x := by
        dsimp [A]; rw [abs_sub_comm]
      have h3 : |(K : ℝ)⁻¹ * ((g : X → ℝ) x - (g : X → ℝ) (T^[K] x))| ≤ D x := by
        dsimp [D]
        rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0:ℝ) < (K:ℝ)))]
        have h4 : |(g : X → ℝ) x - (g : X → ℝ) (T^[K] x)| ≤
            |(g : X → ℝ) x| + |(g : X → ℝ) (T^[K] x)| := abs_sub _ _
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith
    have hA_int : Integrable A μ := by
      have h := integrable_bavg_memLp hT g K
      exact (h.sub (integrable_const c)).abs
    have hD_int : Integrable D μ := by
      have hcomp : Integrable (fun x => |(g : X → ℝ) (T^[K] x)|) μ :=
        (hT.iterate K).integrable_comp_of_integrable hgf_abs_int
      exact ((hgf_abs_int.add hcomp).const_mul _)
    have hlhs_int : Integrable (fun x =>
        |(c + (wfun T (fun y => g y) K x - wfun T (fun y => g y) K (T x))) - (g : X → ℝ) x|) μ := by
      have hgmeas : AEStronglyMeasurable (fun x : X => (g : X → ℝ) x) μ := Lp.aestronglyMeasurable g
      have hsum_meas : AEStronglyMeasurable (fun x : X => ∑ k ∈ Finset.range K,
          (g : X → ℝ) (T^[k] x)) μ := by
        have hsum_fun : (∑ k ∈ Finset.range K, (fun x : X => (g : X → ℝ) (T^[k] x))) =
            fun x => ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x) := by
          funext x; rw [Finset.sum_apply]
        rw [← hsum_fun]
        exact Finset.aestronglyMeasurable_sum (Finset.range K)
          (fun k _ => hgmeas.comp_measurePreserving (hT.iterate k))
      have hcomp_meas : AEStronglyMeasurable (fun x : X => (g : X → ℝ) (T^[K] x)) μ :=
        hgmeas.comp_measurePreserving (hT.iterate K)
      have hmeas : AEStronglyMeasurable (fun x : X =>
          (c - ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x))) +
            (K : ℝ)⁻¹ * ((g : X → ℝ) x - (g : X → ℝ) (T^[K] x))) μ :=
        (aestronglyMeasurable_const.sub (hsum_meas.const_mul _)).add
          ((hgmeas.sub hcomp_meas).const_mul _)
      have heq : (fun x => |(c + (wfun T (fun y => g y) K x - wfun T (fun y => g y) K (T x))) -
            (g : X → ℝ) x|) = fun x => |(c - ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
              (g : X → ℝ) (T^[k] x))) + (K : ℝ)⁻¹ * ((g : X → ℝ) x - (g : X → ℝ) (T^[K] x))| := by
        funext x; rw [hw K hK x]
      have hmeas_abs : AEStronglyMeasurable (fun x =>
          |(c + (wfun T (fun y => g y) K x - wfun T (fun y => g y) K (T x))) - (g : X → ℝ) x|) μ := by
        have h := continuous_abs.comp_aestronglyMeasurable hmeas
        simpa [heq] using h
      exact Integrable.mono' (hA_int.add hD_int) hmeas_abs
        (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hpt x))
    calc ∫ x, |(c + (wfun T (fun y => g y) K x - wfun T (fun y => g y) K (T x))) -
          (g : X → ℝ) x| ∂μ
        ≤ ∫ x, (A x + D x) ∂μ :=
          integral_mono_ae hlhs_int (hA_int.add hD_int)
            (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hpt x))
      _ = (∫ x, A x ∂μ) + ∫ x, D x ∂μ := integral_add hA_int hD_int
      _ = (∫ x, A x ∂μ) + (K : ℝ)⁻¹ * (∫ x, |(g : X → ℝ) x| ∂μ +
            ∫ x, |(g : X → ℝ) (T^[K] x)| ∂μ) := by
          congr 1
          dsimp [D]
          rw [integral_const_mul]
          congr 1
          have hadd := integral_add hgf_abs_int
            ((hT.iterate K).integrable_comp_of_integrable hgf_abs_int)
          simpa [Function.comp_def] using hadd
      _ = (∫ x, A x ∂μ) + (K : ℝ)⁻¹ * (2 * ∫ x, |(g : X → ℝ) x| ∂μ) := by
          rw [integral_abs_comp_iterate hT g K]
          ring
  -- pass to the limit
  have hinv : Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * (2 * ∫ x, |(g : X → ℝ) x| ∂μ)) atTop (𝓝 0) := by
    have h : Tendsto (fun K : ℕ => (K : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using h.mul_const (2 * ∫ x, |(g : X → ℝ) x| ∂μ)
  have hlim2 : Tendsto (fun K : ℕ =>
      (∫ x, |(K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g : X → ℝ) (T^[k] x) - c| ∂μ) +
        (K : ℝ)⁻¹ * (2 * ∫ x, |(g : X → ℝ) x| ∂μ)) atTop (𝓝 0) := by
    simpa using hL1.add hinv
  refine squeeze_zero' ?_ ?_ hlim2
  · exact Filter.Eventually.of_forall (fun K => integral_nonneg (fun x => abs_nonneg _))
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
    exact hbound K hK

end TestD2

namespace TestD3

open TestD TestD2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {T : X → X}

/-- Clamping approximation of an `L¹` function by bounded functions. -/
lemma exists_bounded_approx_L1 {f : X → ℝ} (hf : Integrable f μ) (hf_meas : Measurable f) :
    ∃ F : ℕ → X → ℝ,
      (∀ n, Measurable (F n) ∧ Integrable (F n) μ ∧ ∀ x, |F n x| ≤ (n : ℝ)) ∧
      Tendsto (fun n => ∫ x, |F n x - f x| ∂μ) atTop (𝓝 0) := by
  classical
  let F : ℕ → X → ℝ := fun n x => max (-(n : ℝ)) (min (f x) (n : ℝ))
  have hmeas : ∀ n, Measurable (F n) := by
    intro n
    exact measurable_const.max (hf_meas.min measurable_const)
  have hbound : ∀ n x, |F n x| ≤ (n : ℝ) := by
    intro n x
    have h1 : -(n : ℝ) ≤ F n x := le_max_left _ _
    have h2 : F n x ≤ (n : ℝ) := max_le (by linarith) (min_le_right _ _)
    exact abs_le.mpr ⟨h1, h2⟩
  have hclamp_le : ∀ n x, |F n x| ≤ |f x| := by
    intro n x
    have h2 : F n x ≤ |f x| := by
      dsimp [F]
      refine max_le ?_ ?_
      · exact le_trans (neg_nonpos.mpr (Nat.cast_nonneg n)) (abs_nonneg (f x))
      · exact le_trans (min_le_left _ _) (le_abs_self (f x))
    have h1 : -|f x| ≤ F n x := by
      dsimp [F]
      by_cases hn : (n : ℝ) < |f x|
      · exact le_trans (by linarith : -|f x| ≤ -(n : ℝ)) (le_max_left _ _)
      · push_neg at hn
        have hfx : f x ≤ (n : ℝ) := le_trans (le_abs_self _) hn
        have hmin : min (f x) (n : ℝ) = f x := min_eq_left hfx
        rw [hmin]
        exact le_trans (neg_abs_le (f x)) (le_max_right _ _)
    exact abs_le.mpr ⟨h1, h2⟩
  refine ⟨F, fun n => ⟨hmeas n, ?_, hbound n⟩, ?_⟩
  · exact Integrable.of_bound (hmeas n).aestronglyMeasurable (n:ℝ)
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hbound n x))
  · -- dominated convergence
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => |F n x - f x|) atTop (𝓝 0) := by
      filter_upwards with x
      have hxfin : ∀ᶠ n : ℕ in atTop, |f x| ≤ (n : ℝ) := by
        obtain ⟨N, hN⟩ := exists_nat_ge |f x|
        exact Filter.eventually_atTop.mpr ⟨N, fun n hn => le_trans hN (by exact_mod_cast hn)⟩
      have heq : (fun n : ℕ => |F n x - f x|) =ᶠ[atTop] (fun _ => (0:ℝ)) := by
        filter_upwards [hxfin] with n hn
        have hfn : f x ≤ (n:ℝ) := le_trans (le_abs_self _) hn
        have hfn' : -(n:ℝ) ≤ f x := le_trans (neg_le_neg hn) (neg_abs_le _)
        have hF : F n x = f x := by
          dsimp [F]
          rw [min_eq_left hfn, max_eq_right hfn']
        rw [hF, sub_self, abs_zero]
      exact (tendsto_const_nhds (x := (0:ℝ))).congr' heq.symm
    have hbd : ∀ n, ∀ᵐ x ∂μ, ‖(|F n x - f x|)‖ ≤ 2 * |f x| := by
      intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := hclamp_le n x
      have h2 : |F n x - f x| ≤ |F n x| + |f x| := abs_sub _ _
      linarith
    have hbd_int : Integrable (fun x => 2 * |f x|) μ := hf.abs.const_mul 2
    have hFmeas : ∀ n, AEStronglyMeasurable (fun x => |F n x - f x|) μ := by
      intro n
      exact ((hmeas n).sub hf_meas).abs.aestronglyMeasurable
    have hdom := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => |F n x - f x|) (f := fun _ => (0:ℝ)) (bound := fun x => 2 * |f x|)
      hFmeas hbd_int hbd hlim
    simpa using hdom

end TestD3

namespace TestD4

open TestD TestD2 TestD3 BirkhoffTO

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {T : X → X}

lemma bavg_add (f1 f2 : X → ℝ) (K : ℕ) (x : X) :
    bavg T (fun y => f1 y + f2 y) K x = bavg T f1 K x + bavg T f2 K x := by
  simp [bavg, bsum, Finset.sum_add_distrib, mul_add]

lemma ae_comp_ae (hT : MeasurePreserving T μ μ) {f g : X → ℝ}
    (h : ∀ᵐ y ∂μ, f y = g y) : ∀ᵐ x ∂μ, f (T x) = g (T x) := by
  have hN : μ {y | f y ≠ g y} = 0 := by rwa [ae_iff] at h
  have hle : μ {x | f (T x) ≠ g (T x)} ≤ μ {y | f y ≠ g y} := by
    refine le_trans (measure_mono ?_) (hT.measure_preimage_le _)
    intro x hx hEq
    exact hx (by simp [hEq])
  have h0 : μ {x | f (T x) ≠ g (T x)} = 0 :=
    le_antisymm (le_trans hle (le_of_eq hN)) (by positivity)
  rwa [ae_iff]

lemma ae_comp_of_ae (hT : MeasurePreserving T μ μ) {P : X → Prop}
    (h : ∀ᵐ y ∂μ, P y) : ∀ᵐ x ∂μ, P (T x) := by
  have hN : μ {y | ¬ P y} = 0 := by rwa [ae_iff] at h
  have hle : μ {x | ¬ P (T x)} ≤ μ {y | ¬ P y} := by
    refine le_trans (measure_mono ?_) (hT.measure_preimage_le _)
    intro x hx hP
    exact hx (by simp [hP])
  have h0 : μ {x | ¬ P (T x)} = 0 :=
    le_antisymm (le_trans hle (le_of_eq hN)) (by positivity)
  rwa [ae_iff]

lemma iter_ae_eq (hT : MeasurePreserving T μ μ) {g h : X → ℝ} (hgh : g =ᵐ[μ] h) (j : ℕ) :
    ∀ᵐ x ∂μ, g (T^[j] x) = h (T^[j] x) := by
  have h' : ∀ᵐ x ∂μ, g x = h x := hgh
  induction j with
  | zero => simpa using h'
  | succ j ih =>
      have h2 : ∀ᵐ x ∂μ, g (T^[j] (T x)) = h (T^[j] (T x)) := ae_comp_ae hT ih
      filter_upwards [h2] with x hx
      exact hx

lemma wfun_congr_ae (hT : MeasurePreserving T μ μ) {g h : X → ℝ} (hgh : g =ᵐ[μ] h) (K : ℕ) :
    ∀ᵐ x ∂μ, wfun T g K x = wfun T h K x := by
  have hsum : ∀ s : Finset ℕ,
      ∀ᵐ x ∂μ, (∑ j ∈ s, ((K - j : ℕ) : ℝ) * g (T^[j] x)) =
        ∑ j ∈ s, ((K - j : ℕ) : ℝ) * h (T^[j] x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => filter_upwards; simp
    | insert j s hj ih =>
        have hj_eq : ∀ᵐ x ∂μ, g (T^[j] x) = h (T^[j] x) := iter_ae_eq hT hgh j
        filter_upwards [hj_eq, ih] with x hx1 hx2
        rw [Finset.sum_insert hj, Finset.sum_insert hj, hx1, hx2]
  filter_upwards [hsum (Finset.range K)] with x hx
  simp only [wfun, hx]

/-- Density of constants + measurable `L²`-coboundaries in `L¹`. -/
lemma dense_const_coboundary_L1 (hT : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    {f : X → ℝ} (hf : Integrable f μ) (hf_meas : Measurable f) :
    ∃ seq : ℕ → X → ℝ,
      (∀ j, ∃ (c : ℝ) (h : X → ℝ), Measurable h ∧ MemLp h 2 μ ∧
        ∀ x, seq j x = c + (h x - h (T x))) ∧
      Tendsto (fun j => ∫ x, |seq j x - f x| ∂μ) atTop (𝓝 0) := by
  classical
  obtain ⟨F, hF, hFlim⟩ := exists_bounded_approx_L1 hf hf_meas
  have hFmeas : ∀ n, Measurable (F n) := fun n => (hF n).1
  have hFint : ∀ n, Integrable (F n) μ := fun n => (hF n).2.1
  have hFbound : ∀ n x, |F n x| ≤ (n : ℝ) := fun n => (hF n).2.2
  have hmem : ∀ n, MemLp (F n) 2 μ := fun n =>
    MemLp.of_bound (hFmeas n).aestronglyMeasurable (n : ℝ)
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hFbound n x))
  let gn : ℕ → Lp ℝ 2 μ := fun n => MemLp.toLp (F n) (hmem n)
  have hgn_coe : ∀ n, (gn n : X → ℝ) =ᵐ[μ] F n := fun n => MemLp.coeFn_toLp (hmem n)
  have hc : ∀ n, ∃ c : ℝ, Tendsto (fun K : ℕ => ∫ x,
      |(c + (wfun T (fun y => gn n y) K x - wfun T (fun y => gn n y) K (T x))) -
        (gn n : X → ℝ) x| ∂μ) atTop (𝓝 0) :=
    fun n => exists_const_coboundary_L1_tendsto hT herg (gn n)
  choose c hc_lim using hc
  have hK : ∀ n, ∃ K : ℕ, ∫ x,
      |(c n + (wfun T (fun y => gn n y) K x - wfun T (fun y => gn n y) K (T x))) -
        (gn n : X → ℝ) x| ∂μ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hev := (tendsto_order.1 (hc_lim n)).2 (1 / ((n : ℝ) + 1)) hpos
    obtain ⟨K, hK⟩ := hev.exists
    exact ⟨K, hK⟩
  choose K hK using hK
  let seq : ℕ → X → ℝ := fun n x =>
    c n + (wfun T (F n) (K n) x - wfun T (F n) (K n) (T x))
  have hwfun_meas : ∀ n, Measurable (fun x => wfun T (F n) (K n) x) := by
    intro n
    unfold wfun
    refine measurable_const.mul ?_
    refine Finset.measurable_sum _ (fun j _ => ?_)
    exact measurable_const.mul ((hFmeas n).comp (hT.measurable.iterate j))
  have hwfun_memLp : ∀ n, MemLp (fun x => wfun T (F n) (K n) x) 2 μ := by
    intro n
    unfold wfun
    refine MemLp.const_mul ?_ _
    refine memLp_finsetSum (Finset.range (K n)) (fun j _ => ?_)
    exact ((hmem n).comp_measurePreserving (hT.iterate j)).const_mul _
  refine ⟨seq, ?_, ?_⟩
  · intro n
    exact ⟨c n, fun x => wfun T (F n) (K n) x, hwfun_meas n, hwfun_memLp n, fun x => rfl⟩
  · -- a.e. comparison between `seq n` and the version built from `gn n`
    have hdiff : ∀ n, ∀ᵐ x ∂μ, seq n x =
        c n + (wfun T (fun y => gn n y) (K n) x - wfun T (fun y => gn n y) (K n) (T x)) := by
      intro n
      have h1 := wfun_congr_ae hT (hgn_coe n) (K n)
      have h2 : ∀ᵐ x ∂μ, wfun T (fun y => gn n y) (K n) (T x) =
          wfun T (F n) (K n) (T x) := ae_comp_ae hT h1
      filter_upwards [h1, h2] with x hx1 hx2
      simp only [seq, hx1, hx2]
    -- integrability of `seq n`
    have hwfun_int : ∀ n, Integrable (fun x => wfun T (F n) (K n) x) μ := by
      intro n
      unfold wfun
      refine Integrable.const_mul ?_ _
      refine integrable_finsetSum _ (fun j _ => ?_)
      exact Integrable.const_mul ((hT.iterate j).integrable_comp_of_integrable (hFint n)) _
    have hseq_int : ∀ n, Integrable (seq n) μ := by
      intro n
      have hw := hwfun_int n
      have hcomp : Integrable (fun x => wfun T (F n) (K n) (T x)) μ :=
        hT.integrable_comp_of_integrable hw
      exact (integrable_const (c n)).add (hw.sub hcomp)
    -- `∫ |seq n - gn n| = ∫ |seq_gn n - gn n| < 1/(n+1)`
    have hsmall : ∀ n, ∫ x, |seq n x - (gn n : X → ℝ) x| ∂μ < 1 / ((n : ℝ) + 1) := by
      intro n
      have heq : ∫ x, |seq n x - (gn n : X → ℝ) x| ∂μ =
          ∫ x, |(c n + (wfun T (fun y => gn n y) (K n) x -
            wfun T (fun y => gn n y) (K n) (T x))) - (gn n : X → ℝ) x| ∂μ := by
        apply integral_congr_ae
        filter_upwards [hdiff n] with x hx
        rw [hx]
      rw [heq]
      exact hK n
    -- replace `gn n` by `F n`
    have hsmallF : ∀ n, ∫ x, |seq n x - F n x| ∂μ < 1 / ((n : ℝ) + 1) := by
      intro n
      have heq : (fun x => |seq n x - F n x|) =ᵐ[μ] fun x => |seq n x - (gn n : X → ℝ) x| := by
        filter_upwards [hgn_coe n] with x hx
        rw [hx]
      rw [integral_congr_ae heq]
      exact hsmall n
    -- triangle inequality
    have hbound : ∀ n, ∫ x, |seq n x - f x| ∂μ ≤
        (1 / ((n : ℝ) + 1)) + ∫ x, |F n x - f x| ∂μ := by
      intro n
      have h1 : Integrable (fun x => |seq n x - F n x|) μ := (hseq_int n).sub (hFint n) |>.abs
      have h2 : Integrable (fun x => |F n x - f x|) μ := (hFint n).sub hf |>.abs
      have hle : ∀ x, |seq n x - f x| ≤ |seq n x - F n x| + |F n x - f x| := by
        intro x
        have h := abs_add_le (seq n x - F n x) (F n x - f x)
        simpa [sub_add_sub_cancel] using h
      have hint : Integrable (fun x => |seq n x - F n x| + |F n x - f x|) μ := h1.add h2
      have hlhs_int : Integrable (fun x => |seq n x - f x|) μ :=
        ((hseq_int n).sub hf).abs
      calc ∫ x, |seq n x - f x| ∂μ
          ≤ ∫ x, (|seq n x - F n x| + |F n x - f x|) ∂μ :=
            integral_mono_ae hlhs_int hint (Filter.Eventually.of_forall hle)
        _ = (∫ x, |seq n x - F n x| ∂μ) + ∫ x, |F n x - f x| ∂μ :=
            integral_add h1 h2
        _ ≤ 1 / ((n : ℝ) + 1) + ∫ x, |F n x - f x| ∂μ := by
            gcongr
            exact (hsmallF n).le
    -- pass to the limit
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop (R := ℝ)
        have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          hnat.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
        exact tendsto_inv_atTop_zero.comp hshift
      simpa [one_div] using h
    have hlim := h1.add hFlim
    have hbound_tend : Tendsto (fun n : ℕ =>
        (1 / ((n : ℝ) + 1)) + ∫ x, |F n x - f x| ∂μ) atTop (𝓝 0) := by
      simpa using hlim
    exact squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _)) hbound hbound_tend

lemma bavg_apply_sub (f : X → ℝ) (K : ℕ) (x : X) :
    bavg T f K (T x) - bavg T f K x = (K : ℝ)⁻¹ * (f (T^[K] x) - f x) := by
  unfold bavg bsum
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have htel : (∑ k ∈ Finset.range K, (f (T^[k+1] x) - f (T^[k] x))) = f (T^[K] x) - f x := by
    simpa using Finset.sum_range_sub (fun k => f (T^[k] x)) K
  rw [← htel]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Function.iterate_succ_apply]

lemma integral_comp_iterate_eq (hT : MeasurePreserving T μ μ) {f : X → ℝ}
    (hf : Integrable f μ) (k : ℕ) :
    ∫ x, f (T^[k] x) ∂μ = ∫ x, f x ∂μ := by
  have hmeas : AEStronglyMeasurable f (Measure.map (T^[k]) μ) := by
    rw [(hT.iterate k).map_eq]
    exact hf.aestronglyMeasurable
  calc ∫ x, f (T^[k] x) ∂μ = ∫ y, f y ∂(Measure.map (T^[k]) μ) :=
        (integral_map (hT.iterate k).measurable.aemeasurable hmeas).symm
    _ = ∫ y, f y ∂μ := by rw [(hT.iterate k).map_eq]

lemma integral_bavg (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ)
    {K : ℕ} (hK : 1 ≤ K) :
    ∫ x, bavg T f K x ∂μ = ∫ x, f x ∂μ := by
  have hterm : ∀ k ∈ Finset.range K, Integrable (fun x => f (T^[k] x)) μ :=
    fun k _ => (hT.iterate k).integrable_comp_of_integrable hf
  have hsum : ∫ x, (∑ k ∈ Finset.range K, f (T^[k] x)) ∂μ =
      (K : ℝ) * ∫ x, f x ∂μ := by
    rw [integral_finsetSum _ hterm]
    have : ∑ k ∈ Finset.range K, ∫ x, f (T^[k] x) ∂μ = ∑ _k ∈ Finset.range K, ∫ x, f x ∂μ := by
      refine Finset.sum_congr rfl (fun k _ => integral_comp_iterate_eq hT hf k)
    rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change ∫ x, (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K, f (T^[k] x)) ∂μ = ∫ x, f x ∂μ
  rw [integral_const_mul, hsum]
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (by omega))
  field_simp

/-- **Pointwise Birkhoff ergodic theorem** for bounded measurable functions. -/
theorem ae_tendsto_birkhoffAverage_of_bounded (hT : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    {f : X → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bound : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun K : ℕ => bavg T f K x) atTop (𝓝 (∫ x, f x ∂μ)) := by
  classical
  have hCnonneg : 0 ≤ C := by
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      exact le_trans (abs_nonneg (f x₀)) (hf_bound x₀)
    · exfalso
      haveI : IsEmpty X := not_nonempty_iff.mp hX
      have huniv : (Set.univ : Set X) = ∅ := by ext x; exact isEmptyElim x
      have h1 : μ.real Set.univ = 1 := MeasureTheory.probReal_univ
      rw [huniv] at h1
      simp at h1
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hf_bound x))
  -- density of constants + coboundaries
  obtain ⟨seq, hseq_form, hseq_lim⟩ := dense_const_coboundary_L1 hT herg hf_int hf_meas
  have hseq_int : ∀ j, Integrable (seq j) μ := by
    intro j
    obtain ⟨c, h, hh_meas, hh_mem, hform⟩ := hseq_form j
    have hh_int : Integrable h μ := by
      exact memLp_one_iff_integrable.mp (hh_mem.mono_exponent (by norm_num))
    have hcomp : Integrable (fun x => h (T x)) μ := hT.integrable_comp_of_integrable hh_int
    have hsum : Integrable (fun x => c + (h x - h (T x))) μ :=
      (integrable_const c).add (hh_int.sub hcomp)
    refine hsum.congr ?_
    filter_upwards with x
    rw [hform x]
  have hseq_meas : ∀ j, Measurable (seq j) := by
    intro j
    obtain ⟨c, h, hh_meas, _, hform⟩ := hseq_form j
    have : seq j = fun x => c + (h x - h (T x)) := funext hform
    rw [this]
    exact measurable_const.add (hh_meas.sub (hh_meas.comp hT.measurable))
  have hseq_conv : ∀ j, ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun K : ℕ => bavg T (seq j) K x) atTop (𝓝 L) := by
    intro j
    obtain ⟨c, h, hh_meas, hh_mem, hform⟩ := hseq_form j
    have h1 := ae_tendsto_coboundary hT hh_mem hh_meas
    have h2 := ae_tendsto_const (T := T) (μ := μ) c
    have hfun : seq j = fun y => c + (h y - h (T y)) := funext hform
    filter_upwards [h1, h2] with x hx1 hx2
    refine ⟨c, ?_⟩
    have hsum := hx2.add hx1
    have hsum' : Tendsto (fun K : ℕ => bavg T (fun _ : X => c) K x +
        bavg T (fun y => h y - h (T y)) K x) atTop (𝓝 c) := by
      simpa using hsum
    refine hsum'.congr' ?_
    filter_upwards with K
    have hb := bavg_add (T := T) (fun _ : X => c) (fun y => h y - h (T y)) K x
    rw [← hb, hfun]
  -- a.e. convergence for `f`
  have hconv : ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun K : ℕ => bavg T f K x) atTop (𝓝 L) :=
    ae_tendsto_of_tendsto_L1 hT hf_int hf_meas hseq_int hseq_meas hseq_conv hseq_lim
  -- identify the limit
  let Lfun : X → ℝ := fun x => Filter.limsup (fun K : ℕ => bavg T f K x) atTop
  have hL_meas : Measurable Lfun := by
    refine Measurable.limsup (fun K => ?_)
    exact (measurable_bavg hT.measurable hf_meas K)
  have hconv_L : ∀ᵐ x ∂μ, Tendsto (fun K : ℕ => bavg T f K x) atTop (𝓝 (Lfun x)) := by
    filter_upwards [hconv] with x hx
    obtain ⟨L, hL⟩ := hx
    have := hL.limsup_eq
    simpa [Lfun] using this ▸ hL
  -- invariance of the limit
  have hLinv : Lfun ∘ T =ᵐ[μ] Lfun := by
    have hconv_T : ∀ᵐ x ∂μ, Tendsto (fun K : ℕ => bavg T f K (T x)) atTop (𝓝 (Lfun (T x))) := by
      have h := ae_comp_of_ae hT hconv_L
      simpa [Function.comp_def] using h
    filter_upwards [hconv_L, hconv_T] with x hx1 hx2
    have hdiff : Tendsto (fun K : ℕ => bavg T f K (T x) - bavg T f K x) atTop (𝓝 0) := by
      have hbd : Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * (2 * C)) atTop (𝓝 0) := by
        have h : Tendsto (fun K : ℕ => (K : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa using h.mul_const (2 * C)
      have habs : Tendsto (fun K : ℕ => |bavg T f K (T x) - bavg T f K x|) atTop (𝓝 0) := by
        refine squeeze_zero (fun K => abs_nonneg _) (fun K => ?_) hbd
        rw [bavg_apply_sub]
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (K:ℝ)⁻¹)]
        have h2 : |f (T^[K] x) - f x| ≤ 2 * C := by
          have := abs_sub (f (T^[K] x)) (f x)
          linarith [hf_bound (T^[K] x), hf_bound x]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      rwa [tendsto_zero_iff_abs_tendsto_zero]
    have hlim := hx2.sub hx1
    have hzero : Lfun (T x) - Lfun x = 0 := by
      have := tendsto_nhds_unique hlim hdiff
      simpa using this
    exact sub_eq_zero.mp hzero
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae hL_meas.aestronglyMeasurable hLinv
  -- identify c with ∫ f
  have hcc : Lfun =ᵐ[μ] Function.const X c := hc
  have h2 : ∫ x, Lfun x ∂μ = c := by
    rw [integral_congr_ae hcc]
    simp [integral_const, probReal_univ]
  have hdom : Tendsto (fun K : ℕ => ∫ x, bavg T f K x ∂μ) atTop (𝓝 (∫ x, Lfun x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun K x => bavg T f K x) (f := Lfun) (bound := fun _ => C) ?_ ?_ ?_ ?_
    · intro K
      exact ((measurable_bavg hT.measurable hf_meas K).aestronglyMeasurable)
    · exact integrable_const C
    · intro K
      filter_upwards with x
      rw [Real.norm_eq_abs]
      calc |bavg T f K x| = |(K:ℝ)⁻¹ * ∑ k ∈ Finset.range K, f (T^[k] x)| := rfl
        _ ≤ C := by
            by_cases hK : K = 0
            · subst hK; simp [bavg, bsum]; exact hCnonneg
            · have hKpos : (0:ℝ) < (K:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
              rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (K:ℝ)⁻¹)]
              have hsum : |∑ k ∈ Finset.range K, f (T^[k] x)| ≤ (K:ℝ) * C := by
                calc |∑ k ∈ Finset.range K, f (T^[k] x)|
                    ≤ ∑ k ∈ Finset.range K, |f (T^[k] x)| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _k ∈ Finset.range K, C :=
                        Finset.sum_le_sum (fun k _ => hf_bound (T^[k] x))
                  _ = (K:ℝ) * C := by simp [Finset.sum_const, nsmul_eq_mul]
              calc (K:ℝ)⁻¹ * |∑ k ∈ Finset.range K, f (T^[k] x)|
                  ≤ (K:ℝ)⁻¹ * ((K:ℝ) * C) :=
                    mul_le_mul_of_nonneg_left hsum (by positivity)
                _ = C := by field_simp
    · filter_upwards [hconv_L] with x hx
      exact hx
  have hint_tend : Tendsto (fun K : ℕ => ∫ x, bavg T f K x ∂μ) atTop (𝓝 c) := by
    rw [← h2]; exact hdom
  have hconst : Tendsto (fun K : ℕ => ∫ x, bavg T f K x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    have h_int : ∀ᶠ K : ℕ in atTop, ∫ x, bavg T f K x ∂μ = ∫ x, f x ∂μ := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
      exact integral_bavg hT hf_int hK
    exact tendsto_const_nhds.congr' (h_int.mono fun K hK => hK.symm)
  have hc_eq : c = ∫ x, f x ∂μ := tendsto_nhds_unique hint_tend hconst
  filter_upwards [hconv_L, hcc] with x hx hcx
  rw [hcx] at hx
  rwa [hc_eq] at hx

end TestD4




/-! ===== merged from TorusCore.lean ===== -/


/-!
# Additive characters and the dual torus: core definitions and summability

This file starts the formalisation of §5 of `results/tex/twisted-open.tex`
(Theorem `thm:torus` and its supporting Lemmas `lem:dual`, `lem:H`,
Corollaries `cor:dual`, `cor:AP`).

The arithmetic setup is a non-square `D > 1` with a positive Pell solution
`u² - D v² = 1` (`u,v > 0`), which covers the paper's fundamental totally
positive unit `ε_r = u + v√D`.  Reduced directions are the primitive pairs
`(a,b) ∈ ℕ²`, `b ≥ 1`, `v a ≥ u b`.
-/

set_option maxHeartbeats 800000

open scoped BigOperators Topology
open Filter Finset MeasureTheory

noncomputable section

namespace TwistedTorus

/-- The arithmetic data of §5: `D>1` non-square and a positive solution
`u² - D v² = 1` (a totally positive unit `ε_r = u + v√D > 1`). -/
structure PellData where
  D : ℕ
  D_gt_one : 1 < D
  D_nonsquare : ¬ IsSquare D
  u : ℤ
  v : ℤ
  u_pos : 0 < u
  v_pos : 0 < v
  norm : u ^ 2 - (D : ℤ) * v ^ 2 = 1

/-- The `p = 3` series `∑_{n : ℕ} n^{-3}` (with the `n = 0` term `0`). -/
lemma summable_inv_cube_nat : Summable (fun n : ℕ => ((n : ℝ)⁻¹) ^ 3) := by
  have h : Summable (fun n : ℕ => (((n : ℝ) ^ 3)⁻¹)) :=
    (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)
  refine h.congr (fun n => ?_)
  rw [inv_pow]

namespace PellData

variable (P : PellData)

/-! ### Real numbers attached to the unit -/

/-- `r = √D`. -/
def r : ℝ := Real.sqrt (P.D : ℝ)

/-- `c = u/v > r`. -/
def c : ℝ := (P.u : ℝ) / (P.v : ℝ)

/-- `Δ = log(u+v√D)`. -/
def Delta : ℝ := Real.log ((P.u : ℝ) + (P.v : ℝ) * P.r)

lemma D_pos : (0 : ℝ) < (P.D : ℝ) := by exact_mod_cast (lt_trans zero_lt_one P.D_gt_one)

lemma r_pos : 0 < P.r := Real.sqrt_pos.2 P.D_pos

lemma one_lt_r : 1 < P.r := by
  unfold PellData.r
  rw [Real.lt_sqrt (by norm_num)]
  exact_mod_cast P.D_gt_one

lemma r_sq : P.r ^ 2 = (P.D : ℝ) := by
  unfold PellData.r
  rw [sq, Real.mul_self_sqrt P.D_pos.le]

lemma u_real_pos : (0 : ℝ) < (P.u : ℝ) := by exact_mod_cast P.u_pos
lemma v_real_pos : (0 : ℝ) < (P.v : ℝ) := by exact_mod_cast P.v_pos

lemma norm_real : (P.u : ℝ) ^ 2 - (P.D : ℝ) * (P.v : ℝ) ^ 2 = 1 := by
  exact_mod_cast P.norm

lemma c_pos : 0 < P.c := div_pos P.u_real_pos P.v_real_pos

lemma c_sq_sub_D : P.c ^ 2 - (P.D : ℝ) = ((P.v : ℝ) ^ 2)⁻¹ := by
  have hv : (P.v : ℝ) ≠ 0 := ne_of_gt P.v_real_pos
  unfold PellData.c
  rw [div_pow]
  field_simp [hv]
  simpa [mul_comm] using P.norm_real

lemma D_lt_c_sq : (P.D : ℝ) < P.c ^ 2 := by
  have h : 0 < ((P.v : ℝ) ^ 2)⁻¹ := inv_pos.mpr (pow_pos P.v_real_pos 2)
  linarith [P.c_sq_sub_D]

/-- The key inequality `r < u/v`. -/
lemma r_lt_c : P.r < P.c := by
  have hc0 : 0 ≤ P.c := le_of_lt P.c_pos
  unfold PellData.r
  rw [← Real.sqrt_sq hc0]
  exact Real.sqrt_lt_sqrt P.D_pos.le P.D_lt_c_sq

lemma c_sub_r_pos : 0 < P.c - P.r := sub_pos.mpr P.r_lt_c

/-! ### Reduced directions and their weights -/

/-- Reduced direction: primitive `(a,b) ∈ ℕ²`, `b ≥ 1`, `v a ≥ u b`.
(Since `u,v > 0`, this forces `a > 0` automatically.) -/
def Reduced (d : ℕ × ℕ) : Prop :=
  Nat.gcd d.1 d.2 = 1 ∧ 1 ≤ d.2 ∧ P.u * (d.2 : ℤ) ≤ P.v * (d.1 : ℤ)

instance instDecidableReduced (d : ℕ × ℕ) : Decidable (P.Reduced d) := by
  unfold PellData.Reduced
  infer_instance

/-- `Q_r(d) = a² - D b²` for `d = (a,b)`. -/
def Q (d : ℕ × ℕ) : ℝ :=
  (d.1 : ℝ) ^ 2 - (P.D : ℝ) * (d.2 : ℝ) ^ 2

/-- `w_d = Q_r(d)^{-3}`. -/
def w (d : ℕ × ℕ) : ℝ := (P.Q d)⁻¹ ^ 3

/-- The restricted weight, zero off reduced directions. -/
def rwTerm (d : ℕ × ℕ) : ℝ := by
  classical
  exact if P.Reduced d then P.w d else 0

lemma reduced_b_pos {d : ℕ × ℕ} (hd : P.Reduced d) : 0 < (d.2 : ℝ) := by
  have : 0 < d.2 := lt_of_lt_of_le Nat.zero_lt_one hd.2.1
  exact_mod_cast this

lemma reduced_a_pos {d : ℕ × ℕ} (hd : P.Reduced d) : 0 < (d.1 : ℝ) := by
  have hb : 0 < (d.2 : ℝ) := P.reduced_b_pos hd
  have hineq : (P.u : ℝ) * (d.2 : ℝ) ≤ (P.v : ℝ) * (d.1 : ℝ) := by
    exact_mod_cast hd.2.2
  have hu := P.u_real_pos
  have hv := P.v_real_pos
  have hpos : 0 < (P.v : ℝ) * (d.1 : ℝ) := by
    have : 0 < (P.u : ℝ) * (d.2 : ℝ) := mul_pos hu hb
    linarith
  exact pos_of_mul_pos_right hpos (le_of_lt hv)

lemma reduced_ratio_le {d : ℕ × ℕ} (hd : P.Reduced d) :
    P.c * (d.2 : ℝ) ≤ (d.1 : ℝ) := by
  have hineq : (P.u : ℝ) * (d.2 : ℝ) ≤ (P.v : ℝ) * (d.1 : ℝ) := by
    exact_mod_cast hd.2.2
  unfold PellData.c
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀' P.v_real_pos).mpr (by linarith [hineq])

/-- `Q_r(d) = (a-rb)(a+rb)`. -/
lemma Q_eq_factor (d : ℕ × ℕ) :
    P.Q d = ((d.1 : ℝ) - P.r * (d.2 : ℝ)) * ((d.1 : ℝ) + P.r * (d.2 : ℝ)) := by
  unfold PellData.Q
  rw [← P.r_sq]
  ring

/-- On reduced directions, `Q_r(d)` is positive. -/
lemma Q_pos_of_reduced {d : ℕ × ℕ} (hd : P.Reduced d) : 0 < P.Q d := by
  have hb := P.reduced_b_pos hd
  have ha := P.reduced_a_pos hd
  have hc := P.reduced_ratio_le hd
  have h1 : 0 < ((d.1 : ℝ) - P.r * (d.2 : ℝ)) := by
    have : (P.c - P.r) * (d.2 : ℝ) ≤ (d.1 : ℝ) - P.r * (d.2 : ℝ) := by
      nlinarith
    have hpos : 0 < (P.c - P.r) * (d.2 : ℝ) := mul_pos P.c_sub_r_pos hb
    linarith
  have h2 : 0 < ((d.1 : ℝ) + P.r * (d.2 : ℝ)) := by
    have : 0 < P.r * (d.2 : ℝ) := mul_pos P.r_pos hb
    linarith
  rw [P.Q_eq_factor]
  exact mul_pos h1 h2

/-- The paper's product lower bound `Q_r(d) ≥ (u/v - √D) a b` on reduced
directions. -/
lemma Q_ge_prod {d : ℕ × ℕ} (hd : P.Reduced d) :
    (P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ)) ≤ P.Q d := by
  have hb := P.reduced_b_pos hd
  have ha := P.reduced_a_pos hd
  have hc := P.reduced_ratio_le hd
  have h1 : (P.c - P.r) * (d.2 : ℝ) ≤ (d.1 : ℝ) - P.r * (d.2 : ℝ) := by
    nlinarith
  have h2 : (d.1 : ℝ) ≤ (d.1 : ℝ) + P.r * (d.2 : ℝ) := by
    have : 0 ≤ P.r * (d.2 : ℝ) := mul_nonneg P.r_pos.le hb.le
    linarith
  have h1nonneg : 0 ≤ (d.1 : ℝ) - P.r * (d.2 : ℝ) := by
    have hpos : 0 < (P.c - P.r) * (d.2 : ℝ) := mul_pos P.c_sub_r_pos hb
    linarith
  rw [P.Q_eq_factor]
  calc
    (P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ))
        = ((P.c - P.r) * (d.2 : ℝ)) * (d.1 : ℝ) := by ring
    _ ≤ ((d.1 : ℝ) - P.r * (d.2 : ℝ)) * (d.1 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 ha.le
    _ ≤ ((d.1 : ℝ) - P.r * (d.2 : ℝ)) * ((d.1 : ℝ) + P.r * (d.2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 h1nonneg

/-- Pointwise majorant `(c-r)^{-3} a^{-3} b^{-3}` for reduced weights. -/
lemma w_le_major {d : ℕ × ℕ} (hd : P.Reduced d) :
    P.w d ≤ ((P.c - P.r)⁻¹ ^ 3) * (((d.1 : ℝ)⁻¹ ^ 3)) * (((d.2 : ℝ)⁻¹ ^ 3)) := by
  have hQpos := P.Q_pos_of_reduced hd
  have hLpos : 0 < (P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ)) :=
    mul_pos P.c_sub_r_pos (mul_pos (P.reduced_a_pos hd) (P.reduced_b_pos hd))
  have hLle := P.Q_ge_prod hd
  have hinv : (P.Q d)⁻¹ ≤ (((P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ)))⁻¹) :=
    inv_anti₀ hLpos hLle
  have hpow : ((P.Q d)⁻¹) ^ 3 ≤ ((((P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ)))⁻¹) ^ 3) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hQpos.le) hinv 3
  have ha_ne : (d.1 : ℝ) ≠ 0 := ne_of_gt (P.reduced_a_pos hd)
  have hb_ne : (d.2 : ℝ) ≠ 0 := ne_of_gt (P.reduced_b_pos hd)
  have hcr : P.c - P.r ≠ 0 := ne_of_gt P.c_sub_r_pos
  have heq : ((((P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ)))⁻¹) ^ 3)
      = ((P.c - P.r)⁻¹ ^ 3) * (((d.1 : ℝ)⁻¹ ^ 3)) * (((d.2 : ℝ)⁻¹ ^ 3)) := by
    rw [mul_inv_rev, mul_pow, mul_inv_rev, mul_pow, inv_pow, inv_pow, inv_pow]
    ring
  unfold PellData.w
  rw [← heq]
  exact hpow

/-! ### Absolute convergence of the ladder weight sum -/

/-- The majorant series is summable. -/
lemma summable_major :
    Summable (fun d : ℕ × ℕ =>
      ((P.c - P.r)⁻¹ ^ 3) * (((d.1 : ℝ)⁻¹ ^ 3)) * (((d.2 : ℝ)⁻¹ ^ 3))) := by
  have h1 := summable_inv_cube_nat
  have hprod : Summable (fun d : ℕ × ℕ =>
      (((d.1 : ℝ)⁻¹ ^ 3)) * (((d.2 : ℝ)⁻¹ ^ 3))) := by
    refine Summable.mul_of_nonneg h1 h1 (fun _ => ?_) (fun _ => ?_)
    · positivity
    · positivity
  simpa only [mul_assoc] using Summable.mul_left ((P.c - P.r)⁻¹ ^ 3) hprod

/-- Summability of `∑_d w_d` over reduced directions. -/
theorem summable_reduced : Summable P.rwTerm := by
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) P.summable_major
  · unfold PellData.rwTerm
    split_ifs with h
    · exact pow_nonneg (inv_nonneg.mpr (P.Q_pos_of_reduced h).le) 3
    · exact le_rfl
  · unfold PellData.rwTerm
    split_ifs with h
    · exact P.w_le_major h
    · have hcri : 0 ≤ (P.c - P.r)⁻¹ := inv_nonneg.mpr P.c_sub_r_pos.le
      positivity

/-- `W = ∑_O w_O`, the total ladder weight. -/
def W : ℝ := ∑' d : ℕ × ℕ, P.rwTerm d

lemma W_nonneg : 0 ≤ P.W := by
  refine tsum_nonneg (fun d => ?_)
  unfold PellData.rwTerm
  split_ifs with h
  · exact pow_nonneg (inv_nonneg.mpr (P.Q_pos_of_reduced h).le) 3
  · exact le_rfl

/-- The unit direction `d = (u,v)` (embedded in `ℕ²`) is reduced. -/
def unitDir : ℕ × ℕ := (P.u.toNat, P.v.toNat)

lemma unitDir_u_cast : ((P.unitDir.1 : ℕ) : ℤ) = P.u := by
  unfold PellData.unitDir
  exact Int.toNat_of_nonneg P.u_pos.le

lemma unitDir_v_cast : ((P.unitDir.2 : ℕ) : ℤ) = P.v := by
  unfold PellData.unitDir
  exact Int.toNat_of_nonneg P.v_pos.le

lemma unitDir_reduced : P.Reduced P.unitDir := by
  refine ⟨?_, ?_, ?_⟩
  · -- `gcd(u,v)=1` from `u² - D v² = 1`.
    unfold PellData.unitDir
    set a := P.u.toNat
    set b := P.v.toNat
    have ha : (a : ℤ) = P.u := P.unitDir_u_cast
    have hb : (b : ℤ) = P.v := P.unitDir_v_cast
    have hg_dvd_u : (Nat.gcd a b : ℤ) ∣ P.u := by
      rw [← ha]
      exact_mod_cast Nat.gcd_dvd_left a b
    have hg_dvd_v : (Nat.gcd a b : ℤ) ∣ P.v := by
      rw [← hb]
      exact_mod_cast Nat.gcd_dvd_right a b
    have hg_dvd_u2 : (Nat.gcd a b : ℤ) ∣ P.u ^ 2 :=
      dvd_pow hg_dvd_u (by norm_num)
    have hg_dvd_v2 : (Nat.gcd a b : ℤ) ∣ P.v ^ 2 :=
      dvd_pow hg_dvd_v (by norm_num)
    have hg_dvd_Dv2 : (Nat.gcd a b : ℤ) ∣ (P.D : ℤ) * P.v ^ 2 :=
      dvd_mul_of_dvd_right hg_dvd_v2 _
    have hg_dvd_one : (Nat.gcd a b : ℤ) ∣ (1 : ℤ) := by
      have hdiff : (Nat.gcd a b : ℤ) ∣ (P.u ^ 2 - (P.D : ℤ) * P.v ^ 2) :=
        dvd_sub hg_dvd_u2 hg_dvd_Dv2
      rwa [P.norm] at hdiff
    have hg_nat : Nat.gcd a b ∣ 1 := by exact_mod_cast hg_dvd_one
    exact Nat.dvd_one.mp hg_nat
  · -- `1 ≤ v`.
    unfold PellData.unitDir
    have hcast : (P.v.toNat : ℤ) = P.v := Int.toNat_of_nonneg P.v_pos.le
    have hcast1 : (1 : ℤ) ≤ (P.v.toNat : ℤ) := by
      rw [hcast]
      exact P.v_pos
    exact_mod_cast hcast1
  · -- `u * v ≤ v * u`.
    rw [P.unitDir_u_cast, P.unitDir_v_cast]
    exact le_of_eq (mul_comm _ _)

lemma Q_unitDir : P.Q P.unitDir = 1 := by
  unfold PellData.Q PellData.unitDir
  have hu : ((P.u.toNat : ℕ) : ℝ) = (P.u : ℝ) := by exact_mod_cast P.unitDir_u_cast
  have hv : ((P.v.toNat : ℕ) : ℝ) = (P.v : ℝ) := by exact_mod_cast P.unitDir_v_cast
  rw [hu, hv, P.norm_real]

lemma rwTerm_unitDir : P.rwTerm P.unitDir = 1 := by
  unfold PellData.rwTerm PellData.w
  rw [if_pos P.unitDir_reduced, P.Q_unitDir]
  norm_num

lemma one_le_W : 1 ≤ P.W := by
  unfold PellData.W
  have hnonneg : ∀ d ∉ ({P.unitDir} : Finset (ℕ × ℕ)), 0 ≤ P.rwTerm d := by
    intro d _
    unfold PellData.rwTerm
    split_ifs with h
    · exact pow_nonneg (inv_nonneg.mpr (P.Q_pos_of_reduced h).le) 3
    · exact le_rfl
  have h := P.summable_reduced.sum_le_tsum {P.unitDir} hnonneg
  simpa [P.rwTerm_unitDir] using h

lemma W_pos : 0 < P.W := lt_of_lt_of_le zero_lt_one P.one_le_W

end PellData

/-! ## The dual torus, characters and the function `F` -/

/-- The compact additive circle `ℝ / ℤ`. -/
abbrev AddT : Type := AddCircle (1 : ℝ)

/-- The dual torus `𝕋² = (ℝ/ℤ)²`. -/
abbrev Torus : Type := AddT × AddT

/-- The additive pairing `⟨θ,n⟩ = θ₄ n₄ + θ₀ n₀` into `ℝ/ℤ`. -/
def pair (x : Torus) (n : ℤ × ℤ) : AddT := n.1 • x.1 + n.2 • x.2

/-- The additive character `χ_θ(n) = e^{2π i ⟨θ,n⟩}`, as a complex number. -/
def torusChar (x : Torus) (n : ℤ × ℤ) : ℂ :=
  (AddCircle.toCircle (pair x n) : ℂ)

lemma pair_add (x : Torus) (m n : ℤ × ℤ) :
    pair x (m + n) = pair x m + pair x n := by
  simp only [pair, Prod.fst_add, Prod.snd_add, add_smul]
  abel

/-- `χ_θ` is a multiplicative character in `n`. -/
lemma torusChar_add (x : Torus) (m n : ℤ × ℤ) :
    torusChar x (m + n) = torusChar x m * torusChar x n := by
  simp only [torusChar, pair_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Scalar multiplication of an integer vector by `m : ℕ`. -/
def smulInt (m : ℕ) (n : ℤ × ℤ) : ℤ × ℤ := ((m : ℤ) * n.1, (m : ℤ) * n.2)

lemma pair_smulInt (x : Torus) (m : ℕ) (n : ℤ × ℤ) :
    pair x (smulInt m n) = (m : ℤ) • pair x n := by
  simp only [pair, smulInt, smul_add, add_smul, mul_smul]

/-- `torusChar θ (m n) = fourier m (⟨θ,n⟩)`. -/
lemma torusChar_smulInt (x : Torus) (m : ℕ) (n : ℤ × ℤ) :
    torusChar x (smulInt m n) = (fourier (T := 1) (m : ℤ) (pair x n) : ℂ) := by
  rw [torusChar, fourier_apply, pair_smulInt]

/-- The character as a product of the two one-dimensional Fourier characters. -/
lemma torusChar_eq_fourier (x : Torus) (n : ℤ × ℤ) :
    torusChar x n =
      (fourier (T := 1) n.1 x.1 : ℂ) *
        (fourier (T := 1) n.2 x.2 : ℂ) := by
  simp only [torusChar, pair, fourier_apply, AddCircle.toCircle_add, Circle.coe_mul]

/-- The matrix `M = [[u, Dv],[v,u]]` acting on lattice vectors `(n₄,n₀)`. -/
def Mmul (P : PellData) (n : ℤ × ℤ) : ℤ × ℤ :=
  (P.u * n.1 + ((P.D : ℤ) * P.v) * n.2, P.v * n.1 + P.u * n.2)

/-- The reflection `σ(n₄,n₀) = (n₄,-n₀)`. -/
def sigInt (n : ℤ × ℤ) : ℤ × ℤ := (n.1, -n.2)

/-- The transpose action `U = Mᵀ` on the torus. -/
def U (P : PellData) (x : Torus) : Torus :=
  (P.u • x.1 + P.v • x.2, ((P.D : ℤ) * P.v) • x.1 + P.u • x.2)

/-- The reflection `σ` on the torus. -/
def sigT (x : Torus) : Torus := (x.1, -x.2)

/-- The dual pairing identity `⟨Uθ,n⟩ = ⟨θ,Mn⟩`. -/
lemma pair_U (P : PellData) (x : Torus) (n : ℤ × ℤ) :
    pair (U P x) n = pair x (Mmul P n) := by
  simp only [pair, U, Mmul, smul_add, add_smul]
  module

/-- The reflection pairing identity `⟨σθ,n⟩ = ⟨θ,σn⟩`. -/
lemma pair_sigT (x : Torus) (n : ℤ × ℤ) :
    pair (sigT x) n = pair x (sigInt n) := by
  simp only [pair, sigT, sigInt, smul_neg, neg_smul]

lemma pair_U_iter (P : PellData) (k : ℕ) (x : Torus) (n : ℤ × ℤ) :
    pair ((U P)^[k] x) n = pair x ((Mmul P)^[k] n) := by
  induction k generalizing x n with
  | zero => simp
  | succ k ih =>
      calc
        pair ((U P)^[k.succ] x) n = pair ((U P)^[k] (U P x)) n := by
          rw [Function.iterate_succ_apply]
        _ = pair (U P x) ((Mmul P)^[k] n) := ih (U P x) n
        _ = pair x (Mmul P ((Mmul P)^[k] n)) := pair_U P x _
        _ = pair x ((Mmul P)^[k.succ] n) := by
          rw [Function.iterate_succ_apply']

lemma pair_U_iter_sigT (P : PellData) (k : ℕ) (x : Torus) (n : ℤ × ℤ) :
    pair ((U P)^[k] (sigT x)) n = pair x (sigInt ((Mmul P)^[k] n)) := by
  rw [pair_U_iter P, pair_sigT]

/-- The Fourier coefficients `m^{-6}` (`m = 0` term zero). -/
def fcoef (m : ℕ) : ℝ := (m : ℝ) ^ (-6 : ℤ)

/-- `ζ(6) = ∑_{m ≥ 1} m^{-6}` as a real `tsum` (with zero `m=0` term). -/
def zeta6 : ℝ := ∑' m : ℕ, fcoef m

lemma fcoef_nonneg (m : ℕ) : 0 ≤ fcoef m := by
  unfold fcoef
  positivity

lemma summable_fcoef : Summable fcoef := by
  have h : Summable (fun m : ℕ => ((m : ℝ) ^ 6)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  refine h.congr (fun m => ?_)
  unfold fcoef
  rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]

lemma one_le_tsum_fcoef : 1 ≤ zeta6 := by
  unfold zeta6
  have h := summable_fcoef.sum_le_tsum ({1} : Finset ℕ) (fun m _ => fcoef_nonneg m)
  simpa [fcoef] using h

lemma zeta6_pos : 0 < zeta6 := lt_of_lt_of_le zero_lt_one one_le_tsum_fcoef

/-- `F(t) = ∑_{m ≥ 1} m^{-6} e(mt)`, on `𝕋`. -/
def F (t : AddT) : ℂ :=
  ∑' m : ℕ, (fcoef m : ℂ) * (fourier (T := 1) (m : ℤ) t : ℂ)

/-- Each summand of `F`. -/
def Fterm (m : ℕ) (t : AddT) : ℂ :=
  (fcoef m : ℂ) * (fourier (T := 1) (m : ℤ) t : ℂ)

lemma continuous_Fterm (m : ℕ) : Continuous (Fterm m) := by
  unfold Fterm
  exact continuous_const.mul (fourier (T := 1) (m : ℤ)).continuous

lemma norm_Fterm_le (m : ℕ) (t : AddT) : ‖Fterm m t‖ ≤ fcoef m := by
  unfold Fterm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fcoef_nonneg m)]
  have hnorm : ‖(fourier (T := 1) (m : ℤ) t : ℂ)‖ = 1 := by
    rw [fourier_apply]
    exact Circle.norm_coe _
  rw [hnorm, mul_one]

lemma continuous_F : Continuous F := by
  refine continuous_tsum (u := fcoef) (fun m => continuous_Fterm m) summable_fcoef
    (fun m t => norm_Fterm_le m t)

lemma norm_F_le (t : AddT) : ‖F t‖ ≤ zeta6 := by
  unfold F zeta6
  have hsum_norm : Summable (fun m : ℕ => ‖Fterm m t‖) := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => norm_Fterm_le m t) summable_fcoef
  have hFsum : Summable (fun m : ℕ => Fterm m t) := by
    refine Summable.of_norm hsum_norm
  calc
    ‖∑' m : ℕ, Fterm m t‖ ≤ ∑' m : ℕ, ‖Fterm m t‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, fcoef m := hsum_norm.tsum_le_tsum (fun m => norm_Fterm_le m t) summable_fcoef

lemma F_zero : F 0 = (zeta6 : ℂ) := by
  unfold F zeta6
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun m => ?_)
  simp [fourier_apply]

/-- `F(⟨x,d⟩)` expression in terms of the character of `m d`. -/
lemma F_pair_eq (x : Torus) (n : ℤ × ℤ) :
    F (pair x n) = ∑' m : ℕ, (fcoef m : ℂ) * torusChar x (smulInt m n) := by
  unfold F
  refine tsum_congr (fun m => ?_)
  rw [torusChar_smulInt]



/-! ## The continuous function `H` on the dual torus (Lemma `lem:H`) -/

/-- Embed a pair of naturals as an integer lattice vector. -/
def natToInt (d : ℕ × ℕ) : ℤ × ℤ := ((d.1 : ℤ), (d.2 : ℤ))

/-- The `d`-th summand of `H`. -/
def Hterm (P : PellData) (d : ℕ × ℕ) (x : Torus) : ℂ := by
  classical
  exact if P.Reduced d then (P.w d : ℂ) * F (pair x (natToInt d)) else 0

/-- `H(x) = ∑_O w_O F(⟨x,d_O⟩)`. -/
def H (P : PellData) (x : Torus) : ℂ := ∑' d : ℕ × ℕ, Hterm P d x

lemma w_nonneg_of_reduced {P : PellData} {d : ℕ × ℕ} (hd : P.Reduced d) : 0 ≤ P.w d :=
  pow_nonneg (inv_nonneg.mpr (P.Q_pos_of_reduced hd).le) 3

lemma continuous_pair_right (n : ℤ × ℤ) : Continuous (fun x : Torus => pair x n) := by
  unfold pair
  fun_prop

lemma continuous_Hterm (P : PellData) (d : ℕ × ℕ) : Continuous (Hterm P d) := by
  unfold Hterm
  split_ifs with h
  · exact continuous_const.mul (continuous_F.comp (continuous_pair_right (natToInt d)))
  · exact continuous_const

lemma norm_Hterm_le (P : PellData) (d : ℕ × ℕ) (x : Torus) :
    ‖Hterm P d x‖ ≤ zeta6 * P.rwTerm d := by
  unfold Hterm
  classical
  split_ifs with h
  · have hw : 0 ≤ P.w d := w_nonneg_of_reduced h
    have hrw : P.rwTerm d = P.w d := by
      unfold PellData.rwTerm
      classical
      rw [if_pos h]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, hrw, mul_comm]
    have hF := norm_F_le (pair x (natToInt d))
    exact mul_le_mul_of_nonneg_right hF hw
  · have hz : P.rwTerm d = 0 := by
      unfold PellData.rwTerm
      classical
      rw [if_neg h]
    simp [hz]

lemma summable_Hmajor (P : PellData) :
    Summable (fun d : ℕ × ℕ => zeta6 * P.rwTerm d) :=
  Summable.mul_left zeta6 P.summable_reduced

/-- **Lemma `lem:H`, continuity**: `H` is continuous on `𝕋²`. -/
theorem continuous_H (P : PellData) : Continuous (H P) := by
  refine continuous_tsum (u := fun d => zeta6 * P.rwTerm d)
    (fun d => continuous_Hterm P d) (summable_Hmajor P) (fun d x => norm_Hterm_le P d x)

/-- **Lemma `lem:H`, sup bound**: `|H(x)| ≤ ζ(6) W`. -/
theorem norm_H_le (P : PellData) (x : Torus) : ‖H P x‖ ≤ zeta6 * P.W := by
  unfold H
  have hsum_norm : Summable (fun d : ℕ × ℕ => ‖Hterm P d x‖) := by
    refine Summable.of_nonneg_of_le (fun d => norm_nonneg _)
      (fun d => norm_Hterm_le P d x) (summable_Hmajor P)
  calc
    ‖∑' d : ℕ × ℕ, Hterm P d x‖ ≤ ∑' d : ℕ × ℕ, ‖Hterm P d x‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' d : ℕ × ℕ, zeta6 * P.rwTerm d :=
      hsum_norm.tsum_le_tsum (fun d => norm_Hterm_le P d x) (summable_Hmajor P)
    _ = zeta6 * P.W := by
      unfold PellData.W
      rw [tsum_mul_left]

/-- **Lemma `lem:H`, value at zero**: `H(0) = ζ(6) W`. -/
theorem H_zero (P : PellData) : H P 0 = (zeta6 * P.W : ℂ) := by
  unfold H PellData.W
  have hterm : ∀ d : ℕ × ℕ, Hterm P d 0 = ((zeta6 * P.rwTerm d : ℝ) : ℂ) := by
    intro d
    unfold Hterm
    classical
    split_ifs with h
    · have hw : P.rwTerm d = P.w d := by
        unfold PellData.rwTerm
        classical
        rw [if_pos h]
      rw [hw, show pair (0 : Torus) (natToInt d) = 0 by simp [pair], F_zero]
      push_cast
      ring
    · have hz : P.rwTerm d = 0 := by
        unfold PellData.rwTerm
        classical
        rw [if_neg h]
      simp [hz]
  rw [tsum_congr hterm]
  rw [Complex.ofReal_tsum]
  simp_rw [Complex.ofReal_mul]
  rw [tsum_mul_left]



/-! ## Haar measure on the dual torus and the integral of `H` -/

/-- Normalised Haar measure on `𝕋 = ℝ/ℤ`. -/
def μT : Measure AddT := AddCircle.haarAddCircle

/-- Product Haar measure on `𝕋² = (ℝ/ℤ)²`. -/
def μT2 : Measure Torus := μT.prod μT

instance : IsProbabilityMeasure μT := by unfold μT; infer_instance
instance : IsProbabilityMeasure μT2 := by unfold μT2; infer_instance

lemma integral_const_prob {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) : ∫ _x : Torus, c ∂μT2 = c := by
  rw [MeasureTheory.integral_const, probReal_univ, one_smul]

lemma integral_const_prob_real (c : ℝ) : ∫ _x : Torus, c ∂μT2 = c := by
  rw [MeasureTheory.integral_const, probReal_univ, one_smul]

/-- The integral of a one-dimensional character over the circle. -/
lemma integral_fourier_addT (n : ℤ) :
    ∫ t : AddT, (fourier (T := 1) n t : ℂ) ∂μT = if n = 0 then 1 else 0 := by
  have h := congr_fun (fourierCoeff_fourier (T := 1) (n := n)) 0
  unfold fourierCoeff at h
  have h' : ∫ t : AddT, (fourier (T := 1) n t : ℂ) ∂μT =
      (Pi.single n (1 : ℂ) : ℤ → ℂ) 0 := by
    simpa [μT] using h
  rw [h']
  by_cases hn : n = 0
  · subst n
    simp [Pi.single_apply]
  · have h0 : (0 : ℤ) ≠ n := fun h => hn h.symm
    simp [Pi.single_apply, hn, h0]

lemma norm_torusChar (x : Torus) (n : ℤ × ℤ) : ‖torusChar x n‖ = 1 := by
  unfold torusChar
  exact Circle.norm_coe _

/-- Every nontrivial character has zero integral over `𝕋²`. -/
lemma integral_torusChar_of_ne_zero (n : ℤ × ℤ) (hn : n ≠ 0) :
    ∫ x : Torus, torusChar x n ∂μT2 = 0 := by
  have hfun : (fun x : Torus => torusChar x n) =
      fun x : Torus => (fourier (T := 1) n.1 x.1 : ℂ) *
        (fourier (T := 1) n.2 x.2 : ℂ) := by
    funext x
    exact torusChar_eq_fourier x n
  rw [hfun, μT2, MeasureTheory.integral_prod_mul]
  rw [integral_fourier_addT n.1, integral_fourier_addT n.2]
  rcases n with ⟨n1, n2⟩
  by_cases h1 : n1 = 0
  · have h2 : n2 ≠ 0 := by
      intro h2
      exact hn (Prod.ext h1 h2)
    simp [h1, h2]
  · simp [h1]

lemma continuous_torusChar_right (n : ℤ × ℤ) :
    Continuous (fun x : Torus => torusChar x n) := by
  have hfun : (fun x : Torus => torusChar x n) =
      fun x : Torus => (fourier (T := 1) n.1 x.1 : ℂ) *
        (fourier (T := 1) n.2 x.2 : ℂ) := by
    funext x
    exact torusChar_eq_fourier x n
  rw [hfun]
  fun_prop

/-- The `m`-th summand of `F(⟨x,n⟩)`. -/
def FpairTerm (n : ℤ × ℤ) (m : ℕ) (x : Torus) : ℂ :=
  (fcoef m : ℂ) * torusChar x (smulInt m n)

lemma continuous_FpairTerm (n : ℤ × ℤ) (m : ℕ) : Continuous (FpairTerm n m) := by
  unfold FpairTerm
  exact continuous_const.mul (continuous_torusChar_right (smulInt m n))

lemma norm_FpairTerm (n : ℤ × ℤ) (m : ℕ) (x : Torus) :
    ‖FpairTerm n m x‖ = fcoef m := by
  unfold FpairTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fcoef_nonneg m),
    norm_torusChar, mul_one]

lemma integrable_FpairTerm (n : ℤ × ℤ) (m : ℕ) : Integrable (FpairTerm n m) μT2 := by
  refine Integrable.of_bound (continuous_FpairTerm n m).aestronglyMeasurable (fcoef m) ?_
  exact Filter.Eventually.of_forall (fun x => by rw [norm_FpairTerm])

lemma integral_norm_FpairTerm (n : ℤ × ℤ) (m : ℕ) :
    ∫ x : Torus, ‖FpairTerm n m x‖ ∂μT2 = fcoef m := by
  have hEq : ∀ᵐ x ∂μT2, ‖FpairTerm n m x‖ = fcoef m :=
    Filter.Eventually.of_forall (fun x => norm_FpairTerm n m x)
  rw [MeasureTheory.integral_congr_ae hEq]
  exact integral_const_prob_real (fcoef m)

lemma smulInt_ne_zero {m : ℕ} {n : ℤ × ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    smulInt m n ≠ 0 := by
  intro h
  rw [Prod.mk.injEq] at h
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  have h1 : n.1 = 0 := by
    have := h.1
    exact (mul_eq_zero.mp this).resolve_left hmz
  have h2 : n.2 = 0 := by
    have := h.2
    exact (mul_eq_zero.mp this).resolve_left hmz
  apply hn
  exact Prod.ext h1 h2

lemma integral_FpairTerm_zero (n : ℤ × ℤ) (hn : n ≠ 0) (m : ℕ) :
    ∫ x : Torus, FpairTerm n m x ∂μT2 = 0 := by
  by_cases hm : m = 0
  · subst m
    have hzero : FpairTerm n 0 = fun _ : Torus => 0 := by
      funext x
      unfold FpairTerm
      simp [fcoef]
    rw [hzero, MeasureTheory.integral_zero]
  · unfold FpairTerm
    rw [MeasureTheory.integral_const_mul,
      integral_torusChar_of_ne_zero (smulInt m n) (smulInt_ne_zero hm hn), mul_zero]

/-- The integral of `F(⟨·,n⟩)` is zero for `n ≠ 0`. -/
lemma integral_F_pair_zero (n : ℤ × ℤ) (hn : n ≠ 0) :
    ∫ x : Torus, F (pair x n) ∂μT2 = 0 := by
  have hfun : (fun x : Torus => F (pair x n)) =
      fun x : Torus => ∑' m : ℕ, FpairTerm n m x := by
    funext x
    exact F_pair_eq x n
  have hint : ∀ m : ℕ, Integrable (FpairTerm n m) μT2 :=
    fun m => integrable_FpairTerm n m
  have hsum_intnorm : Summable (fun m : ℕ => ∫ x : Torus, ‖FpairTerm n m x‖ ∂μT2) := by
    simpa [integral_norm_FpairTerm n] using summable_fcoef
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm
    (F := fun m x => FpairTerm n m x) hint hsum_intnorm
  have hleft : (∑' m : ℕ, ∫ x : Torus, FpairTerm n m x ∂μT2) = 0 := by
    simp [integral_FpairTerm_zero n hn]
  rw [hfun]
  have := htsum
  rw [hleft] at this
  exact this.symm

lemma natToInt_ne_zero_of_reduced {P : PellData} {d : ℕ × ℕ} (hd : P.Reduced d) :
    natToInt d ≠ 0 := by
  intro h
  have h2 : d.2 = 0 := by
    have := congrArg Prod.snd h
    simpa [natToInt] using this
  have hpos : 0 < d.2 := lt_of_lt_of_le Nat.zero_lt_one hd.2.1
  omega

/-- The integral of each summand of `H` is zero. -/
lemma integral_Hterm_zero (P : PellData) (d : ℕ × ℕ) :
    ∫ x : Torus, Hterm P d x ∂μT2 = 0 := by
  classical
  unfold Hterm
  split_ifs with hd
  · rw [MeasureTheory.integral_const_mul,
      integral_F_pair_zero (natToInt d) (natToInt_ne_zero_of_reduced hd), mul_zero]
  · rw [MeasureTheory.integral_zero]

lemma integral_norm_Hterm_le (P : PellData) (d : ℕ × ℕ) :
    ∫ x : Torus, ‖Hterm P d x‖ ∂μT2 ≤ zeta6 * P.rwTerm d := by
  have hint_fun : Integrable (Hterm P d) μT2 := by
    refine Integrable.of_bound (continuous_Hterm P d).aestronglyMeasurable
      (zeta6 * P.rwTerm d) ?_
    exact Filter.Eventually.of_forall (fun x => norm_Hterm_le P d x)
  have hint_norm : Integrable (fun x : Torus => ‖Hterm P d x‖) μT2 := hint_fun.norm
  have hint_const : Integrable (fun _ : Torus => zeta6 * P.rwTerm d) μT2 :=
    integrable_const _
  have hmono := MeasureTheory.integral_mono hint_norm hint_const
    (fun x => norm_Hterm_le P d x)
  simpa [integral_const_prob_real] using hmono

/-- **Lemma `lem:H`, zero mean**: `∫_{𝕋²} H = 0`. -/
theorem integral_H_zero (P : PellData) :
    ∫ x : Torus, H P x ∂μT2 = 0 := by
  have hint : ∀ d : ℕ × ℕ, Integrable (Hterm P d) μT2 := by
    intro d
    refine Integrable.of_bound (continuous_Hterm P d).aestronglyMeasurable
      (zeta6 * P.rwTerm d) ?_
    exact Filter.Eventually.of_forall (fun x => norm_Hterm_le P d x)
  have hsum_intnorm : Summable
      (fun d : ℕ × ℕ => ∫ x : Torus, ‖Hterm P d x‖ ∂μT2) := by
    refine Summable.of_nonneg_of_le (fun d => integral_nonneg (fun x => norm_nonneg _))
      (fun d => integral_norm_Hterm_le P d) (summable_Hmajor P)
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm
    (F := fun d x => Hterm P d x) hint hsum_intnorm
  have hleft : (∑' d : ℕ × ℕ, ∫ x : Torus, Hterm P d x ∂μT2) = 0 := by
    simp [integral_Hterm_zero P]
  have := htsum
  rw [hleft] at this
  exact this.symm


/-! ## Ladder sums with a character; Lemma `lem:dual` -/

/-- `g_O^χ(k) = ∑_{m≥1} m^{-6} [χ(mM^k d_O) + χ(mσM^k d_O)]`. -/
def gChi (P : PellData) (χ : ℤ × ℤ → ℂ) (d : ℕ × ℕ) (k : ℕ) : ℂ :=
  ∑' m : ℕ, (fcoef m : ℂ) *
    (χ (smulInt m ((Mmul P)^[k] (natToInt d))) +
      χ (smulInt m (sigInt ((Mmul P)^[k] (natToInt d)))))

lemma summable_FpairTerm (n : ℤ × ℤ) (x : Torus) :
    Summable (fun m : ℕ => FpairTerm n m x) := by
  have hnorm : Summable (fun m : ℕ => ‖FpairTerm n m x‖) := by
    have hEq : (fun m : ℕ => ‖FpairTerm n m x‖) = fcoef := by
      funext m
      exact norm_FpairTerm n m x
    rw [hEq]
    exact summable_fcoef
  exact Summable.of_norm hnorm

/-- For the character `χ_θ`, `g_O^{χ_θ}(k)` is the sum of the two `F` values
at `U^k θ` and `U^k σθ`. -/
lemma gChi_torusChar_eq (P : PellData) (θ : Torus) (d : ℕ × ℕ) (k : ℕ) :
    gChi P (torusChar θ) d k =
      F (pair ((U P)^[k] θ) (natToInt d)) +
        F (pair ((U P)^[k] (sigT θ)) (natToInt d)) := by
  set v : ℤ × ℤ := (Mmul P)^[k] (natToInt d)
  set w : ℤ × ℤ := sigInt v
  have h1 : Summable (fun m : ℕ => FpairTerm v m θ) := summable_FpairTerm v θ
  have h2 : Summable (fun m : ℕ => FpairTerm w m θ) := summable_FpairTerm w θ
  have hsplit : gChi P (torusChar θ) d k =
      ∑' m : ℕ, (FpairTerm v m θ + FpairTerm w m θ) := by
    unfold gChi FpairTerm
    refine tsum_congr (fun m => ?_)
    ring
  rw [hsplit, Summable.tsum_add h1 h2]
  have hv : (∑' m : ℕ, FpairTerm v m θ) = F (pair θ v) :=
    (F_pair_eq θ v).symm
  have hw : (∑' m : ℕ, FpairTerm w m θ) = F (pair θ w) :=
    (F_pair_eq θ w).symm
  rw [hv, hw]
  have hpair1 : pair θ ((Mmul P)^[k] (natToInt d)) =
      pair ((U P)^[k] θ) (natToInt d) := (pair_U_iter P k θ (natToInt d)).symm
  have hpair2 : pair θ (sigInt ((Mmul P)^[k] (natToInt d))) =
      pair ((U P)^[k] (sigT θ)) (natToInt d) :=
    (pair_U_iter_sigT P k θ (natToInt d)).symm
  rw [hpair1, hpair2]

lemma summable_Hterm_fixed (P : PellData) (x : Torus) :
    Summable (fun d : ℕ × ℕ => Hterm P d x) := by
  have hnorm : Summable (fun d : ℕ × ℕ => ‖Hterm P d x‖) := by
    refine Summable.of_nonneg_of_le (fun d => norm_nonneg _)
      (fun d => norm_Hterm_le P d x) (summable_Hmajor P)
  exact Summable.of_norm hnorm

/-- The weighted orbit sum on the left of Lemma `lem:dual`. -/
def dualLHS (P : PellData) (θ : Torus) (k : ℕ) : ℂ :=
  ∑' d : ℕ × ℕ,
    if P.Reduced d then (P.w d : ℂ) * gChi P (torusChar θ) d k else 0

lemma dualLHS_summand_eq (P : PellData) (θ : Torus) (d : ℕ × ℕ) (k : ℕ) :
    (if P.Reduced d then (P.w d : ℂ) * gChi P (torusChar θ) d k else 0) =
      Hterm P d ((U P)^[k] θ) + Hterm P d ((U P)^[k] (sigT θ)) := by
  classical
  by_cases hd : P.Reduced d
  · rw [if_pos hd]
    unfold Hterm
    rw [if_pos hd, if_pos hd, ← mul_add]
    congr 1
    rw [gChi_torusChar_eq P θ d k]
  · rw [if_neg hd]
    unfold Hterm
    rw [if_neg hd, if_neg hd]
    simp

/-- **Lemma `lem:dual`** (dual-torus identity): for every `θ ∈ 𝕋²` and
`k ≥ 0`, `∑_O w_O g_O^{χ_θ}(k) = H(U^k θ) + H(U^k σθ)`. -/
theorem dual_identity (P : PellData) (θ : Torus) (k : ℕ) :
    dualLHS P θ k = H P ((U P)^[k] θ) + H P ((U P)^[k] (sigT θ)) := by
  unfold dualLHS H
  rw [tsum_congr (fun d => dualLHS_summand_eq P θ d k)]
  exact Summable.tsum_add (summable_Hterm_fixed P _) (summable_Hterm_fixed P _)

/-! ## Real twists, the reduction `Σ_ε`, and Corollary `cor:dual` -/

/-- The rapidity scale `Δ = log ε_r` is positive. -/
lemma Delta_pos (P : PellData) : 0 < P.Delta := by
  unfold PellData.Delta
  apply Real.log_pos
  have hu1 : (1 : ℝ) ≤ (P.u : ℝ) := by exact_mod_cast P.u_pos
  have hv1 : (1 : ℝ) ≤ (P.v : ℝ) := by exact_mod_cast P.v_pos
  have hr1 : 1 < P.r := P.one_lt_r
  nlinarith [mul_pos (P.v_real_pos) (P.r_pos)]

/-- The `m`-th summand of `g_O^ε(k)`. -/
def gTerm (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (k m : ℕ) : ℝ :=
  fcoef m *
    (ε (smulInt m ((Mmul P)^[k] (natToInt d))) +
      ε (smulInt m (sigInt ((Mmul P)^[k] (natToInt d)))))

/-- Real `g_O^ε(k)` for a real twist `ε`. -/
def gReal (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, gTerm P ε d k m

/-- Running mean `c_O(K) = K^{-1} ∑_{k<K} g_O^ε(k)`. -/
def cReal (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, gReal P ε d k

/-- The reduction `Σ_ε(K) = Δ^{-1} ∑_O w_O c_O(K)`. -/
def Sigma (P : PellData) (ε : ℤ × ℤ → ℝ) (K : ℕ) : ℝ :=
  (P.Delta)⁻¹ * ∑' d : ℕ × ℕ,
    if P.Reduced d then P.w d * cReal P ε d K else 0

/-- The real additive character twist `ε_θ = Re χ_θ`. -/
def varepsilonTorus (θ : Torus) : ℤ × ℤ → ℝ :=
  fun n => (torusChar θ n).re

/-- The Birkhoff average `B_K(θ)` of Corollary `cor:dual`. -/
def B (P : PellData) (K : ℕ) (θ : Torus) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
    (H P ((U P)^[k] θ) + H P ((U P)^[k] (sigT θ))).re

lemma gReal_torusChar_eq_re (P : PellData) (θ : Torus) (d : ℕ × ℕ) (k : ℕ) :
    gReal P (varepsilonTorus θ) d k = (gChi P (torusChar θ) d k).re := by
  unfold gReal gChi gTerm varepsilonTorus
  have hsum : Summable (fun m : ℕ => FpairTerm
      ((Mmul P)^[k] (natToInt d)) m θ) :=
    summable_FpairTerm _ θ
  have hsum2 : Summable (fun m : ℕ => FpairTerm
      (sigInt ((Mmul P)^[k] (natToInt d))) m θ) :=
    summable_FpairTerm _ θ
  have hcsum : Summable (fun m : ℕ =>
      (fcoef m : ℂ) *
        (torusChar θ (smulInt m ((Mmul P)^[k] (natToInt d))) +
         torusChar θ (smulInt m (sigInt ((Mmul P)^[k] (natToInt d)))))) := by
    have h := hsum.add hsum2
    convert h using 1
    funext m
    unfold FpairTerm
    ring
  rw [Complex.re_tsum hcsum]
  refine tsum_congr (fun m => ?_)
  simp [Complex.mul_re, Complex.add_re]

lemma summable_gReal (P : PellData) {ε : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hε : ∀ n, |ε n| ≤ M) (d : ℕ × ℕ) (k : ℕ) :
    Summable (gTerm P ε d k) := by
  have hbound : Summable (fun m : ℕ => 2 * M * fcoef m) :=
    Summable.mul_left (2 * M) summable_fcoef
  refine Summable.of_norm_bounded hbound (fun m => ?_)
  unfold gTerm
  set A : ℤ × ℤ := smulInt m ((Mmul P)^[k] (natToInt d))
  set B : ℤ × ℤ := smulInt m (sigInt ((Mmul P)^[k] (natToInt d)))
  have hA : |ε A| ≤ M := hε A
  have hB : |ε B| ≤ M := hε B
  have hf : 0 ≤ fcoef m := fcoef_nonneg m
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
  have hA0 : 0 ≤ M := le_trans (abs_nonneg (ε A)) hA
  have habs : |ε A + ε B| ≤ 2 * M := by
    calc |ε A + ε B| ≤ |ε A| + |ε B| := abs_add_le _ _
      _ ≤ M + M := add_le_add hA hB
      _ = 2 * M := by ring
  calc
    fcoef m * |ε A + ε B| ≤ fcoef m * (2 * M) :=
      mul_le_mul_of_nonneg_left habs hf
    _ = 2 * M * fcoef m := by ring

lemma abs_gReal_le (P : PellData) {ε : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hε : ∀ n, |ε n| ≤ M) (d : ℕ × ℕ) (k : ℕ) :
    |gReal P ε d k| ≤ 2 * zeta6 * M := by
  unfold gReal
  have hsum := summable_gReal P hM hε d k
  have hterm_abs : ∀ m : ℕ, ‖gTerm P ε d k m‖ ≤ 2 * M * fcoef m := by
    intro m
    unfold gTerm
    set A : ℤ × ℤ := smulInt m ((Mmul P)^[k] (natToInt d))
    set B : ℤ × ℤ := smulInt m (sigInt ((Mmul P)^[k] (natToInt d)))
    have h1 : |ε A| ≤ M := hε A
    have h2 : |ε B| ≤ M := hε B
    have hf : 0 ≤ fcoef m := fcoef_nonneg m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
    have hA0 : 0 ≤ M := le_trans (abs_nonneg (ε A)) h1
    have habs : |ε A + ε B| ≤ 2 * M := by
      calc |ε A + ε B| ≤ |ε A| + |ε B| := abs_add_le _ _
        _ ≤ M + M := add_le_add h1 h2
        _ = 2 * M := by ring
    calc
      fcoef m * |ε A + ε B| ≤ fcoef m * (2 * M) :=
        mul_le_mul_of_nonneg_left habs hf
      _ = 2 * M * fcoef m := by ring
  have hsum_norm : Summable (fun m : ℕ => ‖gTerm P ε d k m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_abs
      (Summable.mul_left (2 * M) summable_fcoef)
  have hnorm := norm_tsum_le_tsum_norm hsum_norm
  have hreal : ‖∑' m : ℕ, gTerm P ε d k m‖ = |gReal P ε d k| := by
    unfold gReal
    rw [Real.norm_eq_abs]
  rw [hreal] at hnorm
  calc
    |gReal P ε d k| ≤ ∑' m : ℕ, ‖gTerm P ε d k m‖ := hnorm
    _ ≤ ∑' m : ℕ, 2 * M * fcoef m :=
      hsum_norm.tsum_le_tsum hterm_abs (Summable.mul_left (2 * M) summable_fcoef)
    _ = 2 * zeta6 * M := by
      rw [tsum_mul_left]
      unfold zeta6
      ring

lemma abs_cReal_le (P : PellData) {ε : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hε : ∀ n, |ε n| ≤ M) (d : ℕ × ℕ) (K : ℕ) :
    |cReal P ε d K| ≤ 2 * zeta6 * M := by
  unfold cReal
  by_cases hK : K = 0
  · subst K
    simp only [Nat.cast_zero, inv_zero, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) zeta6_pos.le) hM
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    rw [abs_mul, abs_inv, abs_of_pos hKpos]
    have hsum_abs : |∑ k ∈ Finset.range K, gReal P ε d k| ≤ (K : ℝ) * (2 * zeta6 * M) := by
      calc |∑ k ∈ Finset.range K, gReal P ε d k|
          ≤ ∑ k ∈ Finset.range K, |gReal P ε d k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range K, (2 * zeta6 * M) :=
            Finset.sum_le_sum (fun k _ => abs_gReal_le P hM hε d k)
        _ = (K : ℝ) * (2 * zeta6 * M) := by simp
    have hnonneg : 0 ≤ 2 * zeta6 * M := mul_nonneg (mul_nonneg (by norm_num) zeta6_pos.le) hM
    calc (K : ℝ)⁻¹ * |∑ k ∈ Finset.range K, gReal P ε d k|
        ≤ (K : ℝ)⁻¹ * ((K : ℝ) * (2 * zeta6 * M)) :=
          mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hKpos.le)
      _ = 2 * zeta6 * M := by field_simp [hKpos.ne']


/-! ### Applying Lemma `lem:dual` to obtain Corollary `cor:dual` -/

lemma abs_varepsilonTorus_le_one (θ : Torus) (n : ℤ × ℤ) :
    |varepsilonTorus θ n| ≤ 1 := by
  unfold varepsilonTorus
  have h := Complex.abs_re_le_norm (torusChar θ n)
  simpa [norm_torusChar] using h

lemma summable_dualLHS_summand (P : PellData) (θ : Torus) (k : ℕ) :
    Summable (fun d : ℕ × ℕ =>
      if P.Reduced d then (P.w d : ℂ) * gChi P (torusChar θ) d k else 0) := by
  have hbound : Summable (fun d : ℕ × ℕ => 2 * zeta6 * P.rwTerm d) :=
    Summable.mul_left (2 * zeta6) P.summable_reduced
  refine Summable.of_norm_bounded hbound (fun d => ?_)
  split_ifs with hd
  · have hw : 0 ≤ P.w d := w_nonneg_of_reduced hd
    have hrw : P.rwTerm d = P.w d := by
      unfold PellData.rwTerm
      rw [if_pos hd]
    have hg : ‖gChi P (torusChar θ) d k‖ ≤ 2 * zeta6 := by
      rw [gChi_torusChar_eq P θ d k]
      have h1 := norm_F_le (pair ((U P)^[k] θ) (natToInt d))
      have h2 := norm_F_le (pair ((U P)^[k] (sigT θ)) (natToInt d))
      calc
        ‖F (pair ((U P)^[k] θ) (natToInt d)) +
            F (pair ((U P)^[k] (sigT θ)) (natToInt d))‖
            ≤ ‖F (pair ((U P)^[k] θ) (natToInt d))‖ +
              ‖F (pair ((U P)^[k] (sigT θ)) (natToInt d))‖ := norm_add_le _ _
        _ ≤ zeta6 + zeta6 := add_le_add h1 h2
        _ = 2 * zeta6 := by ring
    rw [hrw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    calc
      P.w d * ‖gChi P (torusChar θ) d k‖ ≤ P.w d * (2 * zeta6) :=
        mul_le_mul_of_nonneg_left hg hw
      _ = 2 * zeta6 * P.w d := by ring
  · unfold PellData.rwTerm
    rw [if_neg hd]
    simp

lemma summable_reduced_mul_gReal_torus (P : PellData) (θ : Torus) (k : ℕ) :
    Summable (fun d : ℕ × ℕ =>
      if P.Reduced d then P.w d * gReal P (varepsilonTorus θ) d k else 0) := by
  have hbound : Summable (fun d : ℕ × ℕ => 2 * zeta6 * P.rwTerm d) :=
    Summable.mul_left (2 * zeta6) P.summable_reduced
  refine Summable.of_norm_bounded hbound (fun d => ?_)
  split_ifs with hd
  · have hw : 0 ≤ P.w d := w_nonneg_of_reduced hd
    have hrw : P.rwTerm d = P.w d := by
      unfold PellData.rwTerm
      rw [if_pos hd]
    have hg : |gReal P (varepsilonTorus θ) d k| ≤ 2 * zeta6 := by
      have h := abs_gReal_le P (ε := varepsilonTorus θ) (M := 1) (by norm_num)
        (abs_varepsilonTorus_le_one θ) d k
      simpa using h
    rw [hrw, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    calc
      P.w d * |gReal P (varepsilonTorus θ) d k| ≤ P.w d * (2 * zeta6) :=
        mul_le_mul_of_nonneg_left hg hw
      _ = 2 * zeta6 * P.w d := by ring
  · unfold PellData.rwTerm
    rw [if_neg hd]
    simp

lemma tsum_reduced_gReal_eq_re_dualLHS (P : PellData) (θ : Torus) (k : ℕ) :
    (∑' d : ℕ × ℕ,
      if P.Reduced d then P.w d * gReal P (varepsilonTorus θ) d k else 0) =
      (dualLHS P θ k).re := by
  have hsumc := summable_dualLHS_summand P θ k
  unfold dualLHS
  rw [Complex.re_tsum hsumc]
  refine tsum_congr (fun d => ?_)
  split_ifs with hd
  · rw [gReal_torusChar_eq_re P θ d k, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  · simp

/-- The weighted character sum at level `k` is the real part of the dual identity. -/
lemma weighted_gReal_torus_eq (P : PellData) (θ : Torus) (k : ℕ) :
    (∑' d : ℕ × ℕ,
      if P.Reduced d then P.w d * gReal P (varepsilonTorus θ) d k else 0) =
      (H P ((U P)^[k] θ) + H P ((U P)^[k] (sigT θ))).re := by
  rw [tsum_reduced_gReal_eq_re_dualLHS, dual_identity]

/-- **Corollary `cor:dual`, displayed identity**: for every `K` and `θ`,
`Σ_{ε_θ}(K) = Δ^{-1} B_K(θ)`. -/
theorem Sigma_varepsilonTorus_eq (P : PellData) (θ : Torus) (K : ℕ) :
    Sigma P (varepsilonTorus θ) K = (P.Delta)⁻¹ * B P K θ := by
  unfold Sigma B
  congr 1
  -- Rewrite `c_O(K)` and pull the finite `k`-sum out of the orbit sum.
  have hterm : ∀ d : ℕ × ℕ,
      (if P.Reduced d then P.w d * cReal P (varepsilonTorus θ) d K else 0) =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          (if P.Reduced d then P.w d * gReal P (varepsilonTorus θ) d k else 0) := by
    intro d
    split_ifs with hd
    · unfold cReal
      rw [← mul_assoc, mul_comm (P.w d) ((K : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
    · simp
  rw [tsum_congr hterm]
  rw [tsum_mul_left]
  have hsumm : ∀ k ∈ Finset.range K, Summable (fun d : ℕ × ℕ =>
      if P.Reduced d then P.w d * gReal P (varepsilonTorus θ) d k else 0) :=
    fun k _ => summable_reduced_mul_gReal_torus P θ k
  rw [Summable.tsum_finsetSum hsumm]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact weighted_gReal_torus_eq P θ k


/-! ## The inverse of `U` and periodicity at rational points -/

/-- The inverse matrix action `U^{-1} = [[u,-v],[-Dv,u]]` on `𝕋²`. -/
def Uinv (P : PellData) (x : Torus) : Torus :=
  (P.u • x.1 + (-P.v) • x.2, (-((P.D : ℤ) * P.v)) • x.1 + P.u • x.2)

lemma U_Uinv (P : PellData) (x : Torus) : U P (Uinv P x) = x := by
  apply Prod.ext
  · simp only [U, Uinv, smul_add, ← mul_smul]
    calc
      (P.u * P.u) • x.1 + (P.u * -P.v) • x.2 +
          ((P.v * -(↑P.D * P.v)) • x.1 + (P.v * P.u) • x.2)
          = ((P.u * P.u) • x.1 + (P.v * -(↑P.D * P.v)) • x.1) +
              ((P.u * -P.v) • x.2 + (P.v * P.u) • x.2) := by abel
      _ = ((P.u * P.u + P.v * -(↑P.D * P.v)) • x.1) +
              ((P.u * -P.v + P.v * P.u) • x.2) := by rw [← add_smul, ← add_smul]
      _ = x.1 := by
        have h1 : P.u * P.u + P.v * -(↑P.D * P.v) = 1 := by nlinarith [P.norm]
        have h2 : P.u * -P.v + P.v * P.u = 0 := by ring
        rw [h1, h2]
        simp
  · simp only [U, Uinv, smul_add, ← mul_smul]
    calc
      (↑P.D * P.v * P.u) • x.1 + (↑P.D * P.v * -P.v) • x.2 +
          ((P.u * -(↑P.D * P.v)) • x.1 + (P.u * P.u) • x.2)
          = ((↑P.D * P.v * P.u) • x.1 + (P.u * -(↑P.D * P.v)) • x.1) +
              ((↑P.D * P.v * -P.v) • x.2 + (P.u * P.u) • x.2) := by abel
      _ = ((↑P.D * P.v * P.u + P.u * -(↑P.D * P.v)) • x.1) +
              ((↑P.D * P.v * -P.v + P.u * P.u) • x.2) := by rw [← add_smul, ← add_smul]
      _ = x.2 := by
        have h1 : ↑P.D * P.v * P.u + P.u * -(↑P.D * P.v) = 0 := by ring
        have h2 : ↑P.D * P.v * -P.v + P.u * P.u = 1 := by nlinarith [P.norm]
        rw [h1, h2]
        simp

lemma Uinv_U (P : PellData) (x : Torus) : Uinv P (U P x) = x := by
  apply Prod.ext
  · simp only [U, Uinv, smul_add, ← mul_smul]
    calc
      (P.u * P.u) • x.1 + (P.u * P.v) • x.2 +
          ((-P.v * (↑P.D * P.v)) • x.1 + ((-P.v) * P.u) • x.2)
          = ((P.u * P.u) • x.1 + ((-P.v) * (↑P.D * P.v)) • x.1) +
              ((P.u * P.v) • x.2 + ((-P.v) * P.u) • x.2) := by abel
      _ = ((P.u * P.u + (-P.v) * (↑P.D * P.v)) • x.1) +
              ((P.u * P.v + (-P.v) * P.u) • x.2) := by rw [← add_smul, ← add_smul]
      _ = x.1 := by
        have h1 : P.u * P.u + (-P.v) * (↑P.D * P.v) = 1 := by nlinarith [P.norm]
        have h2 : P.u * P.v + (-P.v) * P.u = 0 := by ring
        rw [h1, h2]
        simp
  · simp only [U, Uinv, smul_add, ← mul_smul]
    calc
      (-(↑P.D * P.v) * P.u) • x.1 + (-(↑P.D * P.v) * P.v) • x.2 +
          ((P.u * (↑P.D * P.v)) • x.1 + (P.u * P.u) • x.2)
          = ((-(↑P.D * P.v) * P.u) • x.1 + (P.u * (↑P.D * P.v)) • x.1) +
              ((-(↑P.D * P.v) * P.v) • x.2 + (P.u * P.u) • x.2) := by abel
      _ = ((-(↑P.D * P.v) * P.u + P.u * (↑P.D * P.v)) • x.1) +
              ((-(↑P.D * P.v) * P.v + P.u * P.u) • x.2) := by rw [← add_smul, ← add_smul]
      _ = x.2 := by
        have h1 : -(↑P.D * P.v) * P.u + P.u * (↑P.D * P.v) = 0 := by ring
        have h2 : -(↑P.D * P.v) * P.v + P.u * P.u = 1 := by nlinarith [P.norm]
        rw [h1, h2]
        simp

lemma U_injective (P : PellData) : Function.Injective (U P) := by
  intro x y hxy
  calc
    x = Uinv P (U P x) := (Uinv_U P x).symm
    _ = Uinv P (U P y) := by rw [hxy]
    _ = y := Uinv_U P y

lemma Uinv_iter_U_iter (P : PellData) (k : ℕ) (x : Torus) :
    (Uinv P)^[k] ((U P)^[k] x) = x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      calc
        (Uinv P)^[k.succ] ((U P)^[k.succ] x)
            = (Uinv P)^[k] (Uinv P (U P ((U P)^[k] x))) := by
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
        _ = (Uinv P)^[k] ((U P)^[k] x) := by
              rw [Uinv_U]
        _ = x := ih x

lemma U_iter_injective (P : PellData) (k : ℕ) : Function.Injective ((U P)^[k]) := by
  intro x y hxy
  calc
    x = (Uinv P)^[k] ((U P)^[k] x) := (Uinv_iter_U_iter P k x).symm
    _ = (Uinv P)^[k] ((U P)^[k] y) := by rw [hxy]
    _ = y := Uinv_iter_U_iter P k y


/-! ### Torsion-preservation and periodicity of rational points under `U` -/

/-- The two-dimensional torsion set `{x ∈ 𝕋² : q x = 0}`. -/
def torsionTorus (q : ℕ) : Set Torus :=
  {x | q • x.1 = 0 ∧ q • x.2 = 0}

lemma finite_torsionTorus {q : ℕ} (hq : 0 < q) : (torsionTorus q).Finite := by
  have h1 : {u : AddT | q • u = 0}.Finite :=
    AddCircle.finite_torsion (p := (1 : ℝ)) hq
  have hprod : ({u : AddT | q • u = 0} ×ˢ {u : AddT | q • u = 0}).Finite :=
    h1.prod h1
  have hEq : torsionTorus q = {u : AddT | q • u = 0} ×ˢ {u : AddT | q • u = 0} := by
    ext x
    simp [torsionTorus, Set.mem_prod]
  rwa [hEq]

lemma U_torsion_coords (P : PellData) {q : ℕ} {x : Torus}
    (h1 : q • x.1 = 0) (h2 : q • x.2 = 0) :
    q • (U P x).1 = 0 ∧ q • (U P x).2 = 0 := by
  have h1z : (q : ℤ) • x.1 = 0 := by rwa [natCast_zsmul]
  have h2z : (q : ℤ) • x.2 = 0 := by rwa [natCast_zsmul]
  constructor
  · rw [← natCast_zsmul]
    unfold U
    calc
      (q : ℤ) • (P.u • x.1 + P.v • x.2)
          = P.u • ((q : ℤ) • x.1) + P.v • ((q : ℤ) • x.2) := by
            rw [smul_add]
            congr 1
            · rw [← mul_smul, mul_comm (q : ℤ) P.u, mul_smul]
            · rw [← mul_smul, mul_comm (q : ℤ) P.v, mul_smul]
      _ = 0 := by rw [h1z, h2z, smul_zero, smul_zero, add_zero]
  · rw [← natCast_zsmul]
    unfold U
    calc
      (q : ℤ) • (((P.D : ℤ) * P.v) • x.1 + P.u • x.2)
          = ((P.D : ℤ) * P.v) • ((q : ℤ) • x.1) + P.u • ((q : ℤ) • x.2) := by
            rw [smul_add]
            congr 1
            · rw [← mul_smul, mul_comm (q : ℤ) (((P.D : ℤ) * P.v)), mul_smul]
            · rw [← mul_smul, mul_comm (q : ℤ) P.u, mul_smul]
      _ = 0 := by rw [h1z, h2z, smul_zero, smul_zero, add_zero]

lemma U_iter_torsion_coords (P : PellData) (k : ℕ) {q : ℕ} {x : Torus}
    (h1 : q • x.1 = 0) (h2 : q • x.2 = 0) :
    q • ((U P)^[k] x).1 = 0 ∧ q • ((U P)^[k] x).2 = 0 := by
  induction k with
  | zero => simpa using And.intro h1 h2
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact U_torsion_coords P ih.1 ih.2

lemma iterate_fixed_mul {α : Type*} {f : α → α} {x : α} {m n : ℕ}
    (h : f^[m] x = x) : f^[m * n] x = x := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed h n

/-- A torsion point of `𝕋²` is periodic under `U` with a positive period. -/
lemma period_of_torsion (P : PellData) {x : Torus} {q : ℕ} (hq : 0 < q)
    (h1 : q • x.1 = 0) (h2 : q • x.2 = 0) :
    ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] x = x := by
  classical
  let seq : ℕ → {y : Torus // y ∈ torsionTorus q} :=
    fun k => ⟨(U P)^[k] x, U_iter_torsion_coords P k h1 h2⟩
  haveI : Finite {y : Torus // y ∈ torsionTorus q} :=
    (finite_torsionTorus hq).to_subtype
  obtain ⟨i, j, hij, hseq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  have heq : (U P)^[i] x = (U P)^[j] x := congrArg Subtype.val hseq
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · let d := j - i
    have hdpos : 1 ≤ d := by omega
    have hj_eq : j = i + d := by omega
    have hfix : (U P)^[d] x = x := by
      apply U_iter_injective P i
      calc
        (U P)^[i] ((U P)^[d] x) = (U P)^[i + d] x :=
          (Function.iterate_add_apply (U P) i d x).symm
        _ = (U P)^[j] x := by rw [← hj_eq]
        _ = (U P)^[i] x := heq.symm
    exact ⟨d, hdpos, hfix⟩
  · let d := i - j
    have hdpos : 1 ≤ d := by omega
    have hi_eq : i = j + d := by omega
    have hfix : (U P)^[d] x = x := by
      apply U_iter_injective P j
      calc
        (U P)^[j] ((U P)^[d] x) = (U P)^[j + d] x :=
          (Function.iterate_add_apply (U P) j d x).symm
        _ = (U P)^[i] x := by rw [← hi_eq]
        _ = (U P)^[j] x := heq
    exact ⟨d, hdpos, hfix⟩

/-- Rational points of `𝕋² = (ℝ/ℤ)²`: both coordinates have finite additive order. -/
def IsRationalTorus (x : Torus) : Prop :=
  IsOfFinAddOrder x.1 ∧ IsOfFinAddOrder x.2

lemma IsRationalTorus.neg_second {x : Torus} (hx : IsRationalTorus x) :
    IsOfFinAddOrder (-x.2) := by
  exact IsOfFinAddOrder.neg hx.2

lemma exists_period_of_rational (P : PellData) {x : Torus}
    (hx : IsRationalTorus x) :
    ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] x = x := by
  let q1 := addOrderOf x.1
  let q2 := addOrderOf x.2
  have hq1pos : 0 < q1 := hx.1.addOrderOf_pos
  have hq2pos : 0 < q2 := hx.2.addOrderOf_pos
  let q := q1 * q2
  have hqpos : 0 < q := Nat.mul_pos hq1pos hq2pos
  have hq1zero : q • x.1 = 0 := by
    dsimp [q]
    rw [mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hq2zero : q • x.2 = 0 := by
    dsimp [q]
    rw [mul_comm q1 q2, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  exact period_of_torsion P hqpos hq1zero hq2zero

/-- Rational points have a common positive period for `θ` and `σθ`. -/
lemma exists_common_period_of_rational (P : PellData) {θ : Torus}
    (hθ : IsRationalTorus θ) :
    ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] θ = θ ∧ (U P)^[h] (sigT θ) = sigT θ := by
  obtain ⟨h1, hh1, hper1⟩ := exists_period_of_rational P hθ
  have hσθ : IsRationalTorus (sigT θ) := by
    refine ⟨hθ.1, ?_⟩
    simpa [sigT] using hθ.2.neg
  obtain ⟨h2, hh2, hper2⟩ := exists_period_of_rational P hσθ
  refine ⟨h1 * h2, Nat.mul_pos hh1 hh2, ?_, ?_⟩
  · exact iterate_fixed_mul (m := h1) (n := h2) hper1
  · rw [Nat.mul_comm h1 h2]
    exact iterate_fixed_mul (m := h2) (n := h1) hper2


/-! ## Cesàro averages of periodic real sequences -/

lemma periodic_shift_mul {f : ℕ → ℝ} {h : ℕ} (hper : ∀ k, f (k + h) = f k) :
    ∀ q k : ℕ, f (k + h * q) = f k := by
  intro q
  induction q with
  | zero => intro k; simp
  | succ q ih =>
      intro k
      have hstep : k + h * (q + 1) = (k + h * q) + h := by ring
      rw [hstep, hper, ih]

lemma sum_range_periodic_mul {f : ℕ → ℝ} {h : ℕ}
    (hper : ∀ k, f (k + h) = f k) (q : ℕ) :
    (∑ k ∈ Finset.range (h * q), f k) = (q : ℝ) * ∑ j ∈ Finset.range h, f j := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hq : h * (q + 1) = h * q + h := by ring
      rw [hq, Finset.sum_range_add, ih]
      have hshift : (∑ x ∈ Finset.range h, f (h * q + x)) =
          ∑ j ∈ Finset.range h, f j := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Nat.add_comm (h * q) x]
        exact periodic_shift_mul hper q x
      rw [hshift, Nat.cast_add, Nat.cast_one]
      ring

/-- The Cesàro average of an `h`-periodic sequence converges to its period mean. -/
lemma tendsto_periodic_average {f : ℕ → ℝ} {h : ℕ} (hh : 0 < h)
    (hper : ∀ k, f (k + h) = f k) :
    Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f k) atTop
      (𝓝 ((h : ℝ)⁻¹ * ∑ j ∈ Finset.range h, f j)) := by
  classical
  set S : ℝ := ∑ j ∈ Finset.range h, f j
  set A : ℝ := ∑ j ∈ Finset.range h, |f j|
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hKpos_event : ∀ᶠ K : ℕ in atTop, (0 : ℕ) < K :=
    Filter.eventually_gt_atTop 0
  -- The eventual formula `(K/h)/K = h⁻¹ (1 - (K%h)/K)`.
  have hq_eq : ∀ᶠ K : ℕ in atTop,
      (((K / h : ℕ) : ℝ) / (K : ℝ)) =
        (h : ℝ)⁻¹ * (1 - (((K % h : ℕ) : ℝ) / (K : ℝ))) := by
    filter_upwards [hKpos_event] with K hK
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hK)
    have hhne : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hh)
    have hmod := Nat.div_add_mod K h
    have hcast : (h : ℝ) * (((K / h : ℕ) : ℝ)) + (((K % h : ℕ) : ℝ)) = (K : ℝ) := by
      exact_mod_cast hmod
    field_simp [hKne, hhne]
    linarith [hcast]
  -- `(K % h)/K → 0`.
  have hmod_le : ∀ K : ℕ, (((K % h : ℕ) : ℝ)) ≤ (h : ℝ) := by
    intro K
    exact_mod_cast (le_of_lt (Nat.mod_lt K hh))
  have hbound_ratio : Tendsto (fun K : ℕ => (h : ℝ) / (K : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (h : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h
  have hratio_zero : Tendsto (fun K : ℕ => (((K % h : ℕ) : ℝ) / (K : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ))
      (h := fun K : ℕ => (h : ℝ) / (K : ℝ)) tendsto_const_nhds hbound_ratio ?_ ?_
    · exact Filter.Eventually.of_forall (fun K => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · filter_upwards [hKpos_event] with K hK
      exact div_le_div_of_nonneg_right (hmod_le K) (Nat.cast_nonneg K)
  -- Hence `(K/h)/K → 1/h`.
  have hqlim : Tendsto (fun K : ℕ => (((K / h : ℕ) : ℝ) / (K : ℝ))) atTop
      (𝓝 ((h : ℝ)⁻¹)) := by
    have hlim : Tendsto (fun K : ℕ =>
        (h : ℝ)⁻¹ * (1 - (((K % h : ℕ) : ℝ) / (K : ℝ)))) atTop
        (𝓝 ((h : ℝ)⁻¹ * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hratio_zero)
    have hlim' : Tendsto (fun K : ℕ =>
        (h : ℝ)⁻¹ * (1 - (((K % h : ℕ) : ℝ) / (K : ℝ)))) atTop (𝓝 ((h : ℝ)⁻¹)) := by
      simpa using hlim
    have hqeq_symm : (fun K : ℕ => (h : ℝ)⁻¹ *
        (1 - (((K % h : ℕ) : ℝ) / (K : ℝ)))) =ᶠ[atTop]
        (fun K : ℕ => (((K / h : ℕ) : ℝ) / (K : ℝ))) := by
      filter_upwards [hq_eq] with K hK
      exact hK.symm
    exact Filter.Tendsto.congr' hqeq_symm hlim'
  -- The boundary remainder is bounded and divided by `K`.
  let part : ℕ → ℝ := fun K =>
    ∑ t ∈ Finset.range (K % h), f (h * (K / h) + t)
  have hpart_eq : ∀ K, part K = ∑ t ∈ Finset.range (K % h), f t := by
    intro K
    dsimp [part]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Nat.add_comm (h * (K / h)) t]
    exact periodic_shift_mul hper (K / h) t
  have hpart_bound : ∀ K : ℕ, |part K| ≤ A := by
    intro K
    rw [hpart_eq K]
    calc
      |∑ t ∈ Finset.range (K % h), f t|
          ≤ ∑ t ∈ Finset.range (K % h), |f t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ A := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_subset_range.mpr (le_of_lt (Nat.mod_lt K hh))
        · intro t _ _
          exact abs_nonneg _
  have hpart_zero : Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * part K) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hboundK : Tendsto (fun K : ℕ => A / (K : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := A)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ))
      (h := fun K : ℕ => A / (K : ℝ)) tendsto_const_nhds hboundK ?_ ?_
    · exact Filter.Eventually.of_forall (fun K => abs_nonneg _)
    · filter_upwards [hKpos_event] with K hK
      have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      change |(K : ℝ)⁻¹ * part K| ≤ A / (K : ℝ)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hKposR.le)]
      calc
        (K : ℝ)⁻¹ * |part K| ≤ (K : ℝ)⁻¹ * A :=
          mul_le_mul_of_nonneg_left (hpart_bound K) (inv_nonneg.mpr hKposR.le)
        _ = A / (K : ℝ) := by rw [div_eq_mul_inv, mul_comm]
  -- Pointwise decomposition of the Cesàro average.
  have hdecomp : ∀ K : ℕ, (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f k =
      (((K / h : ℕ) : ℝ) / (K : ℝ)) * S + (K : ℝ)⁻¹ * part K := by
    intro K
    have hnat := Nat.div_add_mod K h
    have hsum : (∑ k ∈ Finset.range K, f k) =
        ((K / h : ℕ) : ℝ) * S + part K := by
      dsimp [part, S]
      conv_lhs => rw [← hnat]
      rw [Finset.sum_range_add, sum_range_periodic_mul hper (K / h)]
    rw [hsum, mul_add, div_eq_mul_inv]
    congr 1
    ring
  have hlimcombo : Tendsto (fun K : ℕ =>
      (((K / h : ℕ) : ℝ) / (K : ℝ)) * S + (K : ℝ)⁻¹ * part K) atTop
      (𝓝 ((h : ℝ)⁻¹ * S + 0)) :=
    (hqlim.mul_const S).add hpart_zero
  have heq : (fun K : ℕ => (((K / h : ℕ) : ℝ) / (K : ℝ)) * S + (K : ℝ)⁻¹ * part K)
      =ᶠ[atTop] (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f k) :=
    Filter.Eventually.of_forall (fun K => (hdecomp K).symm)
  have hgoal : Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f k) atTop
      (𝓝 ((h : ℝ)⁻¹ * S + 0)) := Filter.Tendsto.congr' heq hlimcombo
  simpa using hgoal


/-! ## Theorem `thm:torus` (i): rational characters -/

def Bsummand (P : PellData) (θ : Torus) (k : ℕ) : ℝ :=
  (H P ((U P)^[k] θ) + H P ((U P)^[k] (sigT θ))).re

lemma B_eq_sum (P : PellData) (θ : Torus) (K : ℕ) :
    B P K θ = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, Bsummand P θ k := rfl

lemma rational_B_limit (P : PellData) {θ : Torus} (hθ : IsRationalTorus θ) :
    ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] θ = θ ∧ (U P)^[h] (sigT θ) = sigT θ ∧
      Tendsto (fun K : ℕ => B P K θ) atTop
        (𝓝 ((h : ℝ)⁻¹ * ∑ j ∈ Finset.range h, Bsummand P θ j)) := by
  obtain ⟨h, hh, hper1, hper2⟩ := exists_common_period_of_rational P hθ
  refine ⟨h, hh, hper1, hper2, ?_⟩
  have hper : ∀ k : ℕ, Bsummand P θ (k + h) = Bsummand P θ k := by
    intro k
    unfold Bsummand
    have h1 : (U P)^[k + h] θ = (U P)^[k] θ := by
      rw [Function.iterate_add_apply, hper1]
    have h2 : (U P)^[k + h] (sigT θ) = (U P)^[k] (sigT θ) := by
      rw [Function.iterate_add_apply, hper2]
    rw [h1, h2]
  have hlim := tendsto_periodic_average hh hper
  simpa [B_eq_sum] using hlim

/-- **Theorem `thm:torus` (i), reduction form**: rational characters converge, with
the displayed finite average over their period. -/
theorem rational_torus_convergence (P : PellData) {θ : Torus} (hθ : IsRationalTorus θ) :
    ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] θ = θ ∧ (U P)^[h] (sigT θ) = sigT θ ∧
      Tendsto (fun K : ℕ => Sigma P (varepsilonTorus θ) K) atTop
        (𝓝 ((P.Delta)⁻¹ * ((h : ℝ)⁻¹ *
          ∑ j ∈ Finset.range h, Bsummand P θ j))) := by
  obtain ⟨h, hh, hper1, hper2, hlim⟩ := rational_B_limit P hθ
  refine ⟨h, hh, hper1, hper2, ?_⟩
  have hlimSigma : Tendsto (fun K : ℕ => (P.Delta)⁻¹ * B P K θ) atTop
      (𝓝 ((P.Delta)⁻¹ * ((h : ℝ)⁻¹ * ∑ j ∈ Finset.range h, Bsummand P θ j))) :=
    hlim.const_mul _
  refine Filter.Tendsto.congr' ?_ hlimSigma
  exact Filter.Eventually.of_forall (fun K => (Sigma_varepsilonTorus_eq P θ K).symm)

/-! ## Continuity of `B_K` in the torus variable -/

lemma continuous_U (P : PellData) : Continuous (U P) := by
  unfold U
  fun_prop

lemma continuous_sigT : Continuous (sigT : Torus → Torus) := by
  unfold sigT
  fun_prop

lemma continuous_U_iter (P : PellData) (k : ℕ) : Continuous ((U P)^[k]) := by
  induction k with
  | zero => simpa using continuous_id
  | succ k ih =>
      have h : (U P)^[k.succ] = (U P) ∘ (U P)^[k] := by
        funext x
        exact Function.iterate_succ_apply' (U P) k x
      rw [h]
      exact (continuous_U P).comp ih

lemma continuous_B (P : PellData) (K : ℕ) : Continuous (fun θ : Torus => B P K θ) := by
  unfold B
  refine continuous_const.mul ?_
  refine continuous_finset_sum _ (fun k _ => ?_)
  have hterm : Continuous (fun θ : Torus =>
      H P ((U P)^[k] θ) + H P ((U P)^[k] (sigT θ))) := by
    refine ((continuous_H P).comp (continuous_U_iter P k)).add ?_
    exact (continuous_H P).comp ((continuous_U_iter P k).comp continuous_sigT)
  exact Complex.continuous_re.comp hterm

end TwistedTorus


/-! ===== merged from TW3.lean ===== -/

/-
  §3 of `results/tex/twisted-open.tex`: the exact reduction and the extremal defect.

  This file sets up the `√D` ladder environment and proves Lemma 3.1 (`lem:f2`),
  together with the summability of the reduced-direction weights needed later.
-/

set_option maxHeartbeats 800000

open Real Filter Classical
open scoped BigOperators

namespace TwistedOpen3

/-- Primitivity of a lattice vector. -/
def primitive (n : ℤ × ℤ) : Prop := Int.gcd n.1 n.2 = 1

/-- The mirror `σ(n₄,n₀)=(n₄,-n₀)`. -/
def sig (n : ℤ × ℤ) : ℤ × ℤ := (n.1, -n.2)

/-- Integer scaling `n ↦ m n`. -/
def scale (m : ℤ) (n : ℤ × ℤ) : ℤ × ℤ := (m * n.1, m * n.2)

/-- The arithmetic setup of the paper: `D > 1` is a non-square integer and
`u + v√D` is a totally positive unit (`u,v > 0`, `u² - D v² = 1`). -/
structure Setup where
  D : ℤ
  hD : 2 ≤ D
  hnsq : ¬ IsSquare D
  u : ℤ
  v : ℤ
  hu : 0 < u
  hv : 0 < v
  hpell : u ^ 2 - D * v ^ 2 = 1

namespace Setup

variable (S : Setup)

/-! ### Basic real and arithmetic quantities -/

noncomputable def r : ℝ := Real.sqrt (S.D : ℝ)

noncomputable def epsr : ℝ := (S.u : ℝ) + S.r * (S.v : ℝ)

noncomputable def Delta : ℝ := Real.log S.epsr

noncomputable def Qr (n : ℤ × ℤ) : ℝ := (n.1 : ℝ) ^ 2 - S.r ^ 2 * (n.2 : ℝ) ^ 2

noncomputable def chamber (n : ℤ × ℤ) : Prop := S.r * |(n.2 : ℝ)| < (n.1 : ℝ)

def Mact (n : ℤ × ℤ) : ℤ × ℤ :=
  (S.u * n.1 + S.D * S.v * n.2, S.v * n.1 + S.u * n.2)

def Minv (n : ℤ × ℤ) : ℤ × ℤ :=
  (S.u * n.1 - S.D * S.v * n.2, -S.v * n.1 + S.u * n.2)

noncomputable def rap (n : ℤ × ℤ) : ℝ :=
  Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ))

noncomputable def Reduced (d : ℤ × ℤ) : Prop :=
  primitive d ∧ S.chamber d ∧ 0 < S.rap d ∧ S.rap d ≤ S.Delta

noncomputable def w (d : ℤ × ℤ) : ℝ := 1 / (S.Qr d) ^ 3

noncomputable def Mpow (k : ℕ) (n : ℤ × ℤ) : ℤ × ℤ := (S.Mact)^[k] n

noncomputable def MinvPow (k : ℕ) (n : ℤ × ℤ) : ℤ × ℤ := (S.Minv)^[k] n

/-! ### Elementary inequalities -/

lemma D_pos : 0 < S.D := by linarith [S.hD]

lemma D_nonneg : (0 : ℝ) ≤ (S.D : ℝ) := by exact_mod_cast (S.D_pos).le

lemma r_pos : 0 < S.r := Real.sqrt_pos.mpr (by exact_mod_cast S.D_pos)

lemma r_sq : S.r ^ 2 = (S.D : ℝ) := Real.sq_sqrt S.D_nonneg

lemma one_lt_r : 1 < S.r := by
  unfold r
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num
  exact_mod_cast (show (1 : ℤ) < S.D by linarith [S.hD])

lemma u_pos_real : (0 : ℝ) < (S.u : ℝ) := by exact_mod_cast S.hu
lemma v_pos_real : (0 : ℝ) < (S.v : ℝ) := by exact_mod_cast S.hv

lemma u_sq_sub_real :
    (S.u : ℝ) ^ 2 - (S.D : ℝ) * (S.v : ℝ) ^ 2 = 1 := by
  exact_mod_cast S.hpell

lemma epsr_gt_one : 1 < S.epsr := by
  have hu1 : (1 : ℝ) ≤ (S.u : ℝ) := by exact_mod_cast S.hu
  have hv1 : (1 : ℝ) ≤ (S.v : ℝ) := by exact_mod_cast S.hv
  have hr1 : 1 < S.r := S.one_lt_r
  unfold epsr
  nlinarith [mul_lt_mul_of_pos_right hr1 S.v_pos_real]

lemma epsr_pos : 0 < S.epsr := by linarith [S.epsr_gt_one]

lemma Delta_pos : 0 < S.Delta := Real.log_pos S.epsr_gt_one

lemma r_mul_v_lt_u : S.r * (S.v : ℝ) < (S.u : ℝ) := by
  have hsq : (S.r * (S.v : ℝ)) ^ 2 < (S.u : ℝ) ^ 2 := by
    have h : (S.r * (S.v : ℝ)) ^ 2 = (S.D : ℝ) * (S.v : ℝ) ^ 2 := by
      rw [mul_pow, S.r_sq]
    rw [h]
    linarith [S.u_sq_sub_real]
  have hx : 0 ≤ S.r * (S.v : ℝ) := mul_nonneg S.r_pos.le S.v_pos_real.le
  have hy : 0 ≤ (S.u : ℝ) := S.u_pos_real.le
  nlinarith [sq_nonneg (S.r * (S.v : ℝ) - (S.u : ℝ)),
    sq_nonneg (S.r * (S.v : ℝ) + (S.u : ℝ))]

lemma u_minus_rv_pos : 0 < (S.u : ℝ) - S.r * (S.v : ℝ) := by
  linarith [S.r_mul_v_lt_u]

lemma epsr_mul_conj : S.epsr * ((S.u : ℝ) - S.r * (S.v : ℝ)) = 1 := by
  unfold epsr
  have h := S.u_sq_sub_real
  have h2 : (S.r * (S.v : ℝ)) ^ 2 = (S.D : ℝ) * (S.v : ℝ) ^ 2 := by
    rw [mul_pow, S.r_sq]
  nlinarith [h, h2]

lemma conj_eq_inv : (S.u : ℝ) - S.r * (S.v : ℝ) = S.epsr⁻¹ := by
  have h := S.epsr_mul_conj
  exact eq_inv_of_mul_eq_one_right h

lemma r_mul_v_div_u_lt_one : S.r * (S.v : ℝ) / (S.u : ℝ) < 1 := by
  rw [div_lt_one S.u_pos_real]
  exact S.r_mul_v_lt_u

lemma r_mul_v_div_u_pos : 0 < S.r * (S.v : ℝ) / (S.u : ℝ) :=
  div_pos (mul_pos S.r_pos S.v_pos_real) S.u_pos_real

lemma Delta_eq_artanh :
    S.Delta = Real.artanh (S.r * (S.v : ℝ) / (S.u : ℝ)) := by
  have hx_mem : S.r * (S.v : ℝ) / (S.u : ℝ) ∈ Set.Icc (-1) 1 := by
    constructor
    · have := S.r_mul_v_div_u_pos
      linarith
    · exact S.r_mul_v_div_u_lt_one.le
  rw [Real.artanh_eq_half_log hx_mem]
  unfold Delta epsr
  have hu_ne : (S.u : ℝ) ≠ 0 := ne_of_gt S.u_pos_real
  have hden_ne : 1 - S.r * (S.v : ℝ) / (S.u : ℝ) ≠ 0 := by
    have := S.r_mul_v_div_u_lt_one
    linarith
  have hratio :
      (1 + S.r * (S.v : ℝ) / (S.u : ℝ)) /
        (1 - S.r * (S.v : ℝ) / (S.u : ℝ))
        = ((S.u : ℝ) + S.r * (S.v : ℝ)) ^ 2 := by
    rw [div_eq_iff hden_ne]
    field_simp [hu_ne]
    have hconj : ((S.u : ℝ) + S.r * (S.v : ℝ)) *
        ((S.u : ℝ) - S.r * (S.v : ℝ)) = 1 := S.epsr_mul_conj
    have hcalc : ((S.u : ℝ) + S.r * (S.v : ℝ)) ^ 2 *
          ((S.u : ℝ) - S.r * (S.v : ℝ)) = ((S.u : ℝ) + S.r * (S.v : ℝ)) := by
      calc ((S.u : ℝ) + S.r * (S.v : ℝ)) ^ 2 *
            ((S.u : ℝ) - S.r * (S.v : ℝ))
          = ((S.u : ℝ) + S.r * (S.v : ℝ)) *
            (((S.u : ℝ) + S.r * (S.v : ℝ)) *
              ((S.u : ℝ) - S.r * (S.v : ℝ))) := by ring
        _ = ((S.u : ℝ) + S.r * (S.v : ℝ)) := by rw [hconj, mul_one]
    exact hcalc.symm
  rw [hratio]
  have heps_pos : 0 < (S.u : ℝ) + S.r * (S.v : ℝ) := S.epsr_pos
  rw [Real.log_pow]
  ring

/-! ### Matrix action and quadratic form -/

lemma Mact_Minv (n : ℤ × ℤ) : S.Mact (S.Minv n) = n := by
  ext
  · simp only [Mact, Minv]
    calc S.u * (S.u * n.1 - S.D * S.v * n.2) +
          S.D * S.v * (-S.v * n.1 + S.u * n.2)
        = n.1 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.1 := by rw [S.hpell, mul_one]
  · simp only [Mact, Minv]
    calc S.v * (S.u * n.1 - S.D * S.v * n.2) +
          S.u * (-S.v * n.1 + S.u * n.2)
        = n.2 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.2 := by rw [S.hpell, mul_one]

lemma Minv_Mact (n : ℤ × ℤ) : S.Minv (S.Mact n) = n := by
  ext
  · simp only [Mact, Minv]
    calc S.u * (S.u * n.1 + S.D * S.v * n.2) -
          S.D * S.v * (S.v * n.1 + S.u * n.2)
        = n.1 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.1 := by rw [S.hpell, mul_one]
  · simp only [Mact, Minv]
    calc -S.v * (S.u * n.1 + S.D * S.v * n.2) +
          S.u * (S.v * n.1 + S.u * n.2)
        = n.2 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.2 := by rw [S.hpell, mul_one]

lemma Qr_Mact (n : ℤ × ℤ) : S.Qr (S.Mact n) = S.Qr n := by
  unfold Qr Mact
  push_cast
  rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
  calc
    ((S.u : ℝ) * n.1 + (S.D : ℝ) * (S.v : ℝ) * n.2) ^ 2 -
        (S.D : ℝ) * ((S.v : ℝ) * n.1 + (S.u : ℝ) * n.2) ^ 2
      = ((S.u : ℝ) ^ 2 - (S.D : ℝ) * (S.v : ℝ) ^ 2) *
          ((n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2) := by ring
    _ = (n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2 := by
      rw [S.u_sq_sub_real]; ring

lemma Qr_Minv (n : ℤ × ℤ) : S.Qr (S.Minv n) = S.Qr n := by
  unfold Qr Minv
  push_cast
  rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
  calc
    ((S.u : ℝ) * n.1 - (S.D : ℝ) * (S.v : ℝ) * n.2) ^ 2 -
        (S.D : ℝ) * (-(S.v : ℝ) * n.1 + (S.u : ℝ) * n.2) ^ 2
      = ((S.u : ℝ) ^ 2 - (S.D : ℝ) * (S.v : ℝ) ^ 2) *
          ((n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2) := by ring
    _ = (n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2 := by
      rw [S.u_sq_sub_real]; ring

lemma Qr_sig (n : ℤ × ℤ) : S.Qr (sig n) = S.Qr n := by
  unfold Qr sig
  push_cast
  ring

lemma Qr_scale (m : ℤ) (n : ℤ × ℤ) :
    S.Qr (scale m n) = (m : ℝ) ^ 2 * S.Qr n := by
  unfold Qr scale
  push_cast
  ring

lemma chamber_sig_iff (n : ℤ × ℤ) : S.chamber (sig n) ↔ S.chamber n := by
  unfold chamber sig
  push_cast
  rw [abs_neg]

/-! ### Chamber and rapidity -/

lemma chamber_iff (n : ℤ × ℤ) :
    S.chamber n ↔ 0 < (n.1 : ℝ) + S.r * (n.2 : ℝ) ∧
      0 < (n.1 : ℝ) - S.r * (n.2 : ℝ) := by
  unfold chamber
  constructor
  · intro h
    constructor
    · have h1 : -(S.r * (n.2 : ℝ)) ≤ S.r * |(n.2 : ℝ)| := by
        have := neg_abs_le (n.2 : ℝ)
        nlinarith [mul_le_mul_of_nonneg_left this S.r_pos.le]
      linarith
    · have h1 : S.r * (n.2 : ℝ) ≤ S.r * |(n.2 : ℝ)| := by
        apply mul_le_mul_of_nonneg_left _ S.r_pos.le
        exact le_abs_self _
      linarith
  · intro h
    have hpos : 0 < (n.1 : ℝ) := by
      nlinarith [abs_nonneg (n.2 : ℝ), mul_nonneg S.r_pos.le (abs_nonneg (n.2 : ℝ))]
    have hlt : -(n.1 : ℝ) < S.r * (n.2 : ℝ) ∧ S.r * (n.2 : ℝ) < (n.1 : ℝ) := by
      constructor <;> linarith
    have habs : |S.r * (n.2 : ℝ)| < (n.1 : ℝ) := abs_lt.mpr hlt
    rwa [abs_mul, abs_of_pos S.r_pos] at habs

lemma chamber_components_pos {n : ℤ × ℤ} (hn : S.chamber n) :
    0 < (n.1 : ℝ) + S.r * (n.2 : ℝ) ∧ 0 < (n.1 : ℝ) - S.r * (n.2 : ℝ) :=
  (S.chamber_iff n).mp hn

lemma chamber_n4_pos {n : ℤ × ℤ} (hn : S.chamber n) : 0 < (n.1 : ℝ) := by
  have h := S.chamber_components_pos hn
  nlinarith [abs_nonneg (n.2 : ℝ), mul_nonneg S.r_pos.le (abs_nonneg (n.2 : ℝ))]

lemma Qr_pos {n : ℤ × ℤ} (hn : S.chamber n) : 0 < S.Qr n := by
  unfold Qr
  have h := S.chamber_components_pos hn
  have hsq : ((n.1 : ℝ) ^ 2 - S.r ^ 2 * (n.2 : ℝ) ^ 2) =
      ((n.1 : ℝ) + S.r * (n.2 : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by ring
  rw [hsq]
  exact mul_pos h.1 h.2

lemma rap_eq_log {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap n = (1 / 2) * Real.log (((n.1 : ℝ) + S.r * (n.2 : ℝ)) /
      ((n.1 : ℝ) - S.r * (n.2 : ℝ))) := by
  unfold rap
  have hc := S.chamber_components_pos hn
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hmem : S.r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hn4]; linarith [hc.2]
    · rw [div_le_iff₀ hn4]; linarith [hc.1]
  rw [Real.artanh_eq_half_log hmem]
  congr 2
  field_simp [ne_of_gt hn4]

lemma chamber_Mact {n : ℤ × ℤ} (hn : S.chamber n) : S.chamber (S.Mact n) := by
  rw [S.chamber_iff] at hn ⊢
  constructor
  · have h : ((S.Mact n).1 : ℝ) + S.r * ((S.Mact n).2 : ℝ) =
        S.epsr * ((n.1 : ℝ) + S.r * (n.2 : ℝ)) := by
      unfold Mact epsr; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.epsr_pos hn.1
  · have h : ((S.Mact n).1 : ℝ) - S.r * ((S.Mact n).2 : ℝ) =
        ((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by
      unfold Mact; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.u_minus_rv_pos hn.2

lemma chamber_Minv {n : ℤ × ℤ} (hn : S.chamber n) : S.chamber (S.Minv n) := by
  rw [S.chamber_iff] at hn ⊢
  constructor
  · have h : ((S.Minv n).1 : ℝ) + S.r * ((S.Minv n).2 : ℝ) =
        ((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) + S.r * (n.2 : ℝ)) := by
      unfold Minv; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.u_minus_rv_pos hn.1
  · have h : ((S.Minv n).1 : ℝ) - S.r * ((S.Minv n).2 : ℝ) =
        S.epsr * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by
      unfold Minv epsr; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.epsr_pos hn.2

lemma rap_Mact {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.Mact n) = S.rap n + S.Delta := by
  have hc := S.chamber_components_pos hn
  have hch : S.chamber (S.Mact n) := S.chamber_Mact hn
  rw [S.rap_eq_log hch, S.rap_eq_log hn]
  have h1 : ((S.Mact n).1 : ℝ) + S.r * ((S.Mact n).2 : ℝ) =
      S.epsr * ((n.1 : ℝ) + S.r * (n.2 : ℝ)) := by
    unfold Mact epsr; push_cast
    rw [← S.r_sq]; ring
  have h2 : ((S.Mact n).1 : ℝ) - S.r * ((S.Mact n).2 : ℝ) =
      ((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by
    unfold Mact; push_cast
    rw [← S.r_sq]; ring
  have hp1 : 0 < (n.1 : ℝ) + S.r * (n.2 : ℝ) := hc.1
  have hp2 : 0 < (n.1 : ℝ) - S.r * (n.2 : ℝ) := hc.2
  have hratio : (S.epsr * ((n.1 : ℝ) + S.r * (n.2 : ℝ))) /
        (((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ))) =
      S.epsr ^ 2 * (((n.1 : ℝ) + S.r * (n.2 : ℝ)) /
        ((n.1 : ℝ) - S.r * (n.2 : ℝ))) := by
    rw [S.conj_eq_inv]
    field_simp [ne_of_gt S.epsr_pos, ne_of_gt hp1, ne_of_gt hp2]
  rw [h1, h2, hratio]
  have heps_ne : S.epsr ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt S.epsr_pos)
  have hrne : ((n.1 : ℝ) + S.r * (n.2 : ℝ)) /
      ((n.1 : ℝ) - S.r * (n.2 : ℝ)) ≠ 0 := by
    apply div_ne_zero <;> linarith
  rw [Real.log_mul heps_ne hrne, Real.log_pow]
  unfold Delta
  ring

lemma rap_Minv {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.Minv n) = S.rap n - S.Delta := by
  have hch : S.chamber (S.Minv n) := S.chamber_Minv hn
  have h1 := S.rap_Mact hch
  rw [S.Mact_Minv n] at h1
  linarith

lemma rap_sig {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (sig n) = - S.rap n := by
  have hch : S.chamber (sig n) := (S.chamber_sig_iff n).mpr hn
  have hc := S.chamber_components_pos hn
  let m : ℝ := (n.1 : ℝ) - S.r * (n.2 : ℝ)
  let p : ℝ := (n.1 : ℝ) + S.r * (n.2 : ℝ)
  have hm : 0 < m := hc.2
  have hp : 0 < p := hc.1
  have hsig : S.rap (sig n) = (1 / 2) * Real.log (m / p) := by
    rw [S.rap_eq_log hch]
    congr 2
    dsimp [m, p]
    unfold sig
    push_cast
    ring
  have hn_rap : S.rap n = (1 / 2) * Real.log (p / m) := by
    rw [S.rap_eq_log hn]
  rw [hsig, hn_rap]
  have hratio2 : m / p = (p / m)⁻¹ := by
    field_simp [ne_of_gt hm, ne_of_gt hp]
  rw [hratio2, Real.log_inv]
  ring

end Setup

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Lemma 3.1 and reduced-direction properties -/

lemma lem_f2 (d : ℤ × ℤ) (_hprim : primitive d) (hd0 : 1 ≤ d.2)
    (hd4 : S.u * d.2 ≤ S.v * d.1) :
    0 < S.rap d ∧ S.rap d ≤ S.Delta := by
  have hd0R : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have hd4R : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by
    exact_mod_cast hd4
  have hstep : S.r * (S.v : ℝ) * (d.2 : ℝ) < (S.u : ℝ) * (d.2 : ℝ) :=
    mul_lt_mul_of_pos_right S.r_mul_v_lt_u hd0R
  have hch : S.chamber d := by
    unfold chamber
    rw [abs_of_pos hd0R]
    have hv := S.v_pos_real
    nlinarith [hstep, hd4R, hv]
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hch
  have hx0 : 0 < S.r * (d.2 : ℝ) / (d.1 : ℝ) :=
    div_pos (mul_pos S.r_pos hd0R) hd1
  have hx1 : S.r * (d.2 : ℝ) / (d.1 : ℝ) < 1 := by
    rw [div_lt_one hd1]
    have hv := S.v_pos_real
    nlinarith [hstep, hd4R, hv]
  constructor
  · unfold rap
    exact Real.artanh_pos ⟨hx0, hx1⟩
  · rw [S.Delta_eq_artanh]
    unfold rap
    have hy0 : 0 < S.r * (S.v : ℝ) / (S.u : ℝ) := S.r_mul_v_div_u_pos
    have hy1 : S.r * (S.v : ℝ) / (S.u : ℝ) < 1 := S.r_mul_v_div_u_lt_one
    rw [Real.artanh_le_artanh_iff ⟨by linarith, hx1⟩ ⟨by linarith, hy1⟩]
    rw [div_le_div_iff₀ hd1 S.u_pos_real]
    nlinarith [hd4R, S.r_pos]

lemma reduced_primitive {d : ℤ × ℤ} (hd : S.Reduced d) : primitive d := hd.1

lemma reduced_chamber {d : ℤ × ℤ} (hd : S.Reduced d) : S.chamber d := hd.2.1

lemma reduced_rap_pos {d : ℤ × ℤ} (hd : S.Reduced d) : 0 < S.rap d := hd.2.2.1

lemma reduced_rap_le {d : ℤ × ℤ} (hd : S.Reduced d) : S.rap d ≤ S.Delta := hd.2.2.2

lemma reduced_n0_pos {d : ℤ × ℤ} (hd : S.Reduced d) : 0 < (d.2 : ℝ) := by
  have hch := S.reduced_chamber hd
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hch
  have hc := S.chamber_components_pos hch
  have hmem : S.r * (d.2 : ℝ) / (d.1 : ℝ) ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hd1]; linarith [hc.2]
    · rw [div_le_iff₀ hd1]; linarith [hc.1]
  have hrpos := S.reduced_rap_pos hd
  unfold rap at hrpos
  have : 0 < S.r * (d.2 : ℝ) / (d.1 : ℝ) := by
    by_contra hle
    push_neg at hle
    exact (not_lt_of_ge (Real.artanh_nonpos hle)) hrpos
  have : 0 < (d.2 : ℝ) := by
    have := div_pos_iff.mp this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · nlinarith [S.r_pos]
    · nlinarith [S.r_pos]
  exact this

lemma reduced_n0_ge_one {d : ℤ × ℤ} (hd : S.Reduced d) : 1 ≤ d.2 := by
  have h := S.reduced_n0_pos hd
  have hZ : (0 : ℤ) < d.2 := by exact_mod_cast h
  omega

lemma reduced_u_mul_le_v_mul {d : ℤ × ℤ} (hd : S.Reduced d) :
    S.u * d.2 ≤ S.v * d.1 := by
  have hch := S.reduced_chamber hd
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hch
  have hd2 := S.reduced_n0_pos hd
  have hc := S.chamber_components_pos hch
  have hxmem : S.r * (d.2 : ℝ) / (d.1 : ℝ) ∈ Set.Ioo (-1) 1 := by
    constructor
    · rw [lt_div_iff₀ hd1]; linarith [hc.2]
    · rw [div_lt_iff₀ hd1]; linarith [hc.1]
  have hymem : S.r * (S.v : ℝ) / (S.u : ℝ) ∈ Set.Ioo (-1) 1 :=
    ⟨by linarith [S.r_mul_v_div_u_pos], S.r_mul_v_div_u_lt_one⟩
  have hrap := S.reduced_rap_le hd
  rw [S.Delta_eq_artanh] at hrap
  unfold rap at hrap
  have hle := (Real.artanh_le_artanh_iff hxmem hymem).mp hrap
  rw [div_le_div_iff₀ hd1 S.u_pos_real] at hle
  have hR : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by nlinarith [hle, S.r_pos, hd1, S.u_pos_real]
  exact_mod_cast hR

lemma reduced_n0_le_n4 {d : ℤ × ℤ} (hd : S.Reduced d) :
    (d.2 : ℝ) ≤ (d.1 : ℝ) := by
  have hd2 : 0 ≤ (d.2 : ℝ) := (S.reduced_n0_pos hd).le
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos (S.reduced_chamber hd)
  have hD2 : (2 : ℝ) ≤ (S.D : ℝ) := by exact_mod_cast S.hD
  have hsq : (S.v : ℝ) ^ 2 < (S.u : ℝ) ^ 2 := by
    nlinarith [S.u_sq_sub_real, hD2, S.v_pos_real]
  have hvu : (S.v : ℝ) < (S.u : ℝ) := by
    have := sq_nonneg ((S.v : ℝ) - (S.u : ℝ))
    have := sq_nonneg ((S.v : ℝ) + (S.u : ℝ))
    nlinarith [S.v_pos_real, S.u_pos_real]
  have hle := S.reduced_u_mul_le_v_mul hd
  have hR : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by exact_mod_cast hle
  nlinarith [S.v_pos_real, S.u_pos_real, hvu, hR, hd2, hd1]

lemma reduced_Qr_ge {d : ℤ × ℤ} (hd : S.Reduced d) :
    (d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2 ≤ S.Qr d := by
  have hd2 : 0 ≤ (d.2 : ℝ) := (S.reduced_n0_pos hd).le
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos (S.reduced_chamber hd)
  have hle := S.reduced_u_mul_le_v_mul hd
  have hR : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by exact_mod_cast hle
  have hsq : ((S.u : ℝ) * (d.2 : ℝ)) ^ 2 ≤ ((S.v : ℝ) * (d.1 : ℝ)) ^ 2 := by
    exact pow_le_pow_left₀ (mul_nonneg S.u_pos_real.le hd2) hR 2
  have hu2 : 0 < (S.u : ℝ) ^ 2 := pow_pos S.u_pos_real 2
  have hsq2 : (S.u : ℝ) ^ 2 * (d.2 : ℝ) ^ 2 ≤ (S.v : ℝ) ^ 2 * (d.1 : ℝ) ^ 2 := by
    simpa [mul_pow] using hsq
  have hDmul : (S.D : ℝ) * ((S.u : ℝ) ^ 2 * (d.2 : ℝ) ^ 2) ≤
      (S.D : ℝ) * ((S.v : ℝ) ^ 2 * (d.1 : ℝ) ^ 2) := by
    exact mul_le_mul_of_nonneg_left hsq2 (by exact_mod_cast (S.D_pos).le)
  have hQ : (d.1 : ℝ) ^ 2 ≤ (S.u : ℝ) ^ 2 * S.Qr d := by
    unfold Qr
    rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
    nlinarith [hDmul, S.u_sq_sub_real]
  rw [div_le_iff₀ hu2]
  linarith

lemma hfun_pos (n : ℤ) : 0 < 1 / (1 + |(n : ℝ)|) ^ 3 := by
  positivity

lemma reduced_w_bound {d : ℤ × ℤ} (hd : S.Reduced d) :
    S.w d ≤ 64 * (S.u : ℝ) ^ 6 *
      (1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3) := by
  have hQ := S.reduced_Qr_ge hd
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos (S.reduced_chamber hd)
  have hd2 : 0 ≤ (d.2 : ℝ) := (S.reduced_n0_pos hd).le
  have hd1_ge : 1 ≤ (d.1 : ℝ) := by
    have hd1Z : (1 : ℤ) ≤ d.1 := by
      have hposZ : (0 : ℤ) < d.1 := by exact_mod_cast hd1
      omega
    exact_mod_cast hd1Z
  have hu_pos := S.u_pos_real
  have hu2 : 0 < (S.u : ℝ) ^ 2 := pow_pos hu_pos 2
  have hQ3 : ((d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2) ^ 3 ≤ (S.Qr d) ^ 3 :=
    pow_le_pow_left₀ (div_nonneg (sq_nonneg _) hu2.le) hQ 3
  have hQ3pos : 0 < ((d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2) ^ 3 := by positivity
  have hstep1 : S.w d ≤ (S.u : ℝ) ^ 6 / (d.1 : ℝ) ^ 6 := by
    have h := one_div_le_one_div_of_le hQ3pos hQ3
    unfold w
    calc 1 / (S.Qr d) ^ 3
        ≤ 1 / ((d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2) ^ 3 := h
      _ = (S.u : ℝ) ^ 6 / (d.1 : ℝ) ^ 6 := by
          field_simp [ne_of_gt hu_pos, ne_of_gt hd1] <;> ring
  have habs1 : |(d.1 : ℝ)| = (d.1 : ℝ) := abs_of_pos hd1
  have habs2 : |(d.2 : ℝ)| = (d.2 : ℝ) := abs_of_nonneg hd2
  have htarget : 64 * (S.u : ℝ) ^ 6 *
      (1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3) =
      64 * (S.u : ℝ) ^ 6 * (1 / (1 + (d.1 : ℝ)) ^ 3) *
        (1 / (1 + (d.2 : ℝ)) ^ 3) := by rw [habs1, habs2]
  rw [htarget]
  have hden_le : (d.2 : ℝ) ≤ (d.1 : ℝ) := S.reduced_n0_le_n4 hd
  have hpos1 : 0 < 1 + (d.1 : ℝ) := by linarith
  have hpos2 : 0 < 1 + (d.2 : ℝ) := by linarith
  have hcmp : (1 / (1 + (d.1 : ℝ)) ^ 6) ≤
      (1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.2 : ℝ)) ^ 3) := by
    have h1 : (1 + (d.2 : ℝ)) ^ 3 ≤ (1 + (d.1 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : 1 / (1 + (d.1 : ℝ)) ^ 3 ≤ 1 / (1 + (d.2 : ℝ)) ^ 3 :=
      one_div_le_one_div_of_le (pow_pos hpos2 3) h1
    have h3 : 0 ≤ 1 / (1 + (d.1 : ℝ)) ^ 3 := by positivity
    calc (1 / (1 + (d.1 : ℝ)) ^ 6)
        = (1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.1 : ℝ)) ^ 3) := by
          field_simp [ne_of_gt hpos1] <;> ring
      _ ≤ (1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.2 : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left h2 h3
  have hden2 : (1 + (d.1 : ℝ)) ^ 6 ≤ 64 * (d.1 : ℝ) ^ 6 := by
    have h2 : 1 + (d.1 : ℝ) ≤ 2 * (d.1 : ℝ) := by linarith
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (d.1 : ℝ)) h2 6
    have h' : (2 * (d.1 : ℝ)) ^ 6 = 64 * (d.1 : ℝ) ^ 6 := by ring
    rwa [h'] at h
  have hInv : 1 / (d.1 : ℝ) ^ 6 ≤ 64 * (1 / (1 + (d.1 : ℝ)) ^ 6) := by
    have hd6 : 0 < (d.1 : ℝ) ^ 6 := pow_pos hd1 6
    have hq6 : 0 < (1 + (d.1 : ℝ)) ^ 6 := pow_pos hpos1 6
    rw [show (64 : ℝ) * (1 / (1 + (d.1 : ℝ)) ^ 6) =
      64 / (1 + (d.1 : ℝ)) ^ 6 by ring]
    rw [div_le_div_iff₀ hd6 hq6]
    simpa using hden2
  calc S.w d ≤ (S.u : ℝ) ^ 6 / (d.1 : ℝ) ^ 6 := hstep1
    _ = (S.u : ℝ) ^ 6 * (1 / (d.1 : ℝ) ^ 6) := by ring
    _ ≤ (S.u : ℝ) ^ 6 * (64 * (1 / (1 + (d.1 : ℝ)) ^ 6)) :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = 64 * (S.u : ℝ) ^ 6 * (1 / (1 + (d.1 : ℝ)) ^ 6) := by ring
    _ ≤ 64 * (S.u : ℝ) ^ 6 *
        ((1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.2 : ℝ)) ^ 3)) :=
        mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = 64 * (S.u : ℝ) ^ 6 * (1 / (1 + (d.1 : ℝ)) ^ 3) *
        (1 / (1 + (d.2 : ℝ)) ^ 3) := by ring

lemma summable_hfun : Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 3) := by
  have hbaseR : Summable (fun n : ℤ =>
      1 / |(n : ℝ) + (1/2 : ℝ)| ^ (3 : ℝ)) :=
    (Real.summable_one_div_int_add_rpow (1/2) 3).mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbaseR
  have hne : ((n : ℝ) + 1/2) ≠ 0 := by
    intro h
    have h' : (2 : ℝ) * (n : ℝ) = -1 := by linarith
    have h2 : (2 : ℤ) * n = -1 := by exact_mod_cast h'
    omega
  have habs_pos : 0 < |(n : ℝ) + 1/2| := abs_pos.mpr hne
  have hle : |(n : ℝ) + 1/2| ≤ 1 + |(n : ℝ)| := by
    calc |(n : ℝ) + 1/2| ≤ |(n : ℝ)| + |(1/2 : ℝ)| := abs_add_le _ _
      _ = |(n : ℝ)| + 1/2 := by norm_num
      _ ≤ |(n : ℝ)| + 1 := by norm_num
      _ = 1 + |(n : ℝ)| := by ring
  have hpow_le : |(n : ℝ) + 1/2| ^ (3 : ℝ) ≤
      (1 + |(n : ℝ)|) ^ (3 : ℝ) :=
    Real.rpow_le_rpow habs_pos.le hle (by norm_num)
  have hpos_abs : 0 < |(n : ℝ) + 1/2| ^ (3 : ℝ) :=
    Real.rpow_pos_of_pos habs_pos 3
  have hleft : (1 + |(n : ℝ)|) ^ 3 = (1 + |(n : ℝ)|) ^ (3 : ℝ) :=
    (Real.rpow_natCast (1 + |(n : ℝ)|) 3).symm
  rw [hleft]
  exact one_div_le_one_div_of_le hpos_abs hpow_le

lemma summable_hfun_prod :
    Summable (fun p : ℤ × ℤ => (1 / (1 + |(p.1 : ℝ)|) ^ 3) *
      (1 / (1 + |(p.2 : ℝ)|) ^ 3)) := by
  have hpos : ∀ p : ℤ × ℤ, 0 ≤
      (1 / (1 + |(p.1 : ℝ)|) ^ 3) * (1 / (1 + |(p.2 : ℝ)|) ^ 3) :=
    fun p => mul_nonneg (by positivity) (by positivity)
  rw [summable_prod_of_nonneg hpos]
  constructor
  · intro a
    exact Summable.mul_left (1 / (1 + |(a : ℝ)|) ^ 3) summable_hfun
  · have hcomm : ∀ a : ℤ, (∑' b : ℤ,
        (1 / (1 + |(a : ℝ)|) ^ 3) * (1 / (1 + |(b : ℝ)|) ^ 3)) =
        (1 / (1 + |(a : ℝ)|) ^ 3) * (∑' b : ℤ, 1 / (1 + |(b : ℝ)|) ^ 3) :=
      fun a => tsum_mul_left
    simp_rw [hcomm]
    exact Summable.mul_right (∑' b : ℤ, 1 / (1 + |(b : ℝ)|) ^ 3) summable_hfun

lemma summable_reduced_indicator :
    Summable (fun d : ℤ × ℤ => if S.Reduced d then S.w d else 0) := by
  classical
  have hmaj : Summable (fun p : ℤ × ℤ => 64 * (S.u : ℝ) ^ 6 *
      ((1 / (1 + |(p.1 : ℝ)|) ^ 3) * (1 / (1 + |(p.2 : ℝ)|) ^ 3))) :=
    Summable.mul_left _ summable_hfun_prod
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hmaj
  · by_cases hd : S.Reduced d
    · simp only [if_pos hd]
      have hQpos := S.Qr_pos (S.reduced_chamber hd)
      unfold w
      positivity
    · simp [hd]
  · by_cases hd : S.Reduced d
    · simp only [if_pos hd]
      have hb := S.reduced_w_bound hd
      calc S.w d ≤ 64 * (S.u : ℝ) ^ 6 *
            (1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3) := hb
        _ = 64 * (S.u : ℝ) ^ 6 *
            ((1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3)) := by ring
    · simp only [if_neg hd]
      have := hfun_pos d.1
      have := hfun_pos d.2
      positivity

/-- The total reduced-direction weight `W = ∑_O w_O`. -/
noncomputable def W : ℝ := ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d

lemma summable_w : Summable (fun d : {d : ℤ × ℤ // S.Reduced d} => S.w d) := by
  have h := (S.summable_reduced_indicator).subtype (fun d => S.Reduced d)
  refine h.congr (fun d => ?_)
  simp [d.2]

lemma w_nonneg (d : {d : ℤ × ℤ // S.Reduced d}) : 0 ≤ S.w d := by
  have hQpos := S.Qr_pos (S.reduced_chamber d.2)
  unfold w
  positivity

lemma primitive_uv : primitive (S.u, S.v) := by
  have hg1 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.u := Int.gcd_dvd_left _ _
  have hg2 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.v := Int.gcd_dvd_right _ _
  have h1 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.u ^ 2 := dvd_pow hg1 (by norm_num)
  have h2 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.D * S.v ^ 2 :=
    dvd_mul_of_dvd_right (dvd_pow hg2 (by norm_num)) _
  have h3 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ (1 : ℤ) := by
    rw [← S.hpell]
    exact dvd_sub h1 h2
  have h4 : Int.gcd S.u S.v ∣ 1 := Int.ofNat_dvd.mp h3
  exact Nat.dvd_one.mp h4

lemma Reduced_uv : S.Reduced (S.u, S.v) := by
  have hprim := S.primitive_uv
  have hch : S.chamber (S.u, S.v) := by
    unfold chamber
    push_cast
    rw [abs_of_pos S.v_pos_real]
    exact S.r_mul_v_lt_u
  have hrap : S.rap (S.u, S.v) = S.Delta := by
    rw [S.rap_eq_log hch, S.Delta_eq_artanh]
    let x : ℝ := S.r * (S.v : ℝ) / (S.u : ℝ)
    have hxmem : x ∈ Set.Icc (-1) 1 :=
      ⟨by linarith [S.r_mul_v_div_u_pos], S.r_mul_v_div_u_lt_one.le⟩
    rw [Real.artanh_eq_half_log hxmem]
    congr 1
    dsimp [x]
    have hu_ne : (S.u : ℝ) ≠ 0 := ne_of_gt S.u_pos_real
    have hden_ne : 1 - S.r * (S.v : ℝ) / (S.u : ℝ) ≠ 0 := by
      have := S.r_mul_v_div_u_lt_one; linarith
    have hratio : (1 + S.r * (S.v : ℝ) / (S.u : ℝ)) /
        (1 - S.r * (S.v : ℝ) / (S.u : ℝ)) =
        ((S.u : ℝ) + S.r * (S.v : ℝ)) / ((S.u : ℝ) - S.r * (S.v : ℝ)) := by
      field_simp [hu_ne, hden_ne]
    rw [hratio]
  refine ⟨hprim, hch, ?_, ?_⟩
  · rw [hrap]; exact S.Delta_pos
  · rw [hrap]

lemma w_uv : S.w (S.u, S.v) = 1 := by
  have hQ : S.Qr (S.u, S.v) = 1 := by
    unfold Qr
    push_cast
    rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
    exact S.u_sq_sub_real
  unfold w
  rw [hQ]
  norm_num

lemma W_pos : 0 < S.W := by
  classical
  let d0 : {d : ℤ × ℤ // S.Reduced d} := ⟨(S.u, S.v), S.Reduced_uv⟩
  have hle : S.w d0 ≤ S.W := by
    refine S.summable_w.le_tsum d0 ?_
    intro j hj
    exact S.w_nonneg j
  have hw1 : S.w d0 = 1 := S.w_uv
  linarith [hle, hw1]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Iterates of `M` and `M⁻¹` -/

lemma Mpow_zero (n : ℤ × ℤ) : S.Mpow 0 n = n := by simp [Mpow]

lemma MinvPow_zero (n : ℤ × ℤ) : S.MinvPow 0 n = n := by simp [MinvPow]

lemma Mpow_succ (k : ℕ) (n : ℤ × ℤ) :
    S.Mpow (k + 1) n = S.Mact (S.Mpow k n) := by
  simp [Mpow, Function.iterate_succ_apply']

lemma MinvPow_succ (k : ℕ) (n : ℤ × ℤ) :
    S.MinvPow (k + 1) n = S.Minv (S.MinvPow k n) := by
  simp [MinvPow, Function.iterate_succ_apply']

lemma chamber_Mpow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.chamber (S.Mpow k n) := by
  induction k with
  | zero => simpa [Mpow] using hn
  | succ k ih => rw [S.Mpow_succ]; exact S.chamber_Mact ih

lemma chamber_MinvPow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.chamber (S.MinvPow k n) := by
  induction k with
  | zero => simpa [MinvPow] using hn
  | succ k ih => rw [S.MinvPow_succ]; exact S.chamber_Minv ih

lemma Qr_Mpow (k : ℕ) (n : ℤ × ℤ) : S.Qr (S.Mpow k n) = S.Qr n := by
  induction k with
  | zero => simp [Mpow]
  | succ k ih => rw [S.Mpow_succ, S.Qr_Mact, ih]

lemma Qr_MinvPow (k : ℕ) (n : ℤ × ℤ) : S.Qr (S.MinvPow k n) = S.Qr n := by
  induction k with
  | zero => simp [MinvPow]
  | succ k ih => rw [S.MinvPow_succ, S.Qr_Minv, ih]

lemma rap_Mpow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.Mpow k n) = S.rap n + (k : ℝ) * S.Delta := by
  induction k with
  | zero => simp [Mpow]
  | succ k ih =>
      rw [S.Mpow_succ, S.rap_Mact (S.chamber_Mpow k hn), ih]
      push_cast
      ring

lemma rap_MinvPow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.MinvPow k n) = S.rap n - (k : ℝ) * S.Delta := by
  induction k with
  | zero => simp [MinvPow]
  | succ k ih =>
      rw [S.MinvPow_succ, S.rap_Minv (S.chamber_MinvPow k hn), ih]
      push_cast
      ring

lemma Mpow_succ' (k : ℕ) (n : ℤ × ℤ) :
    S.Mpow (k + 1) n = S.Mpow k (S.Mact n) := by
  simp [Mpow, Function.iterate_succ_apply]

lemma MinvPow_succ' (k : ℕ) (n : ℤ × ℤ) :
    S.MinvPow (k + 1) n = S.MinvPow k (S.Minv n) := by
  simp [MinvPow, Function.iterate_succ_apply]

lemma Mpow_MinvPow (k : ℕ) (n : ℤ × ℤ) :
    S.Mpow k (S.MinvPow k n) = n := by
  induction k generalizing n with
  | zero => simp [Mpow, MinvPow]
  | succ k ih =>
      rw [S.Mpow_succ, S.MinvPow_succ']
      rw [ih (S.Minv n), S.Mact_Minv]

lemma MinvPow_Mpow (k : ℕ) (n : ℤ × ℤ) :
    S.MinvPow k (S.Mpow k n) = n := by
  induction k generalizing n with
  | zero => simp [Mpow, MinvPow]
  | succ k ih =>
      rw [S.MinvPow_succ, S.Mpow_succ']
      rw [ih (S.Mact n), S.Minv_Mact]

lemma gcd_Mact (n : ℤ × ℤ) :
    Int.gcd (S.Mact n).1 (S.Mact n).2 = Int.gcd n.1 n.2 := by
  set g := Int.gcd (S.Mact n).1 (S.Mact n).2
  set h := Int.gcd n.1 n.2
  apply Nat.dvd_antisymm
  · have hg1 : (g : ℤ) ∣ (S.Mact n).1 := Int.gcd_dvd_left _ _
    have hg2 : (g : ℤ) ∣ (S.Mact n).2 := Int.gcd_dvd_right _ _
    have hn1 : (g : ℤ) ∣ n.1 := by
      rw [← S.Minv_Mact n]
      simp only [Minv]
      exact dvd_sub (dvd_mul_of_dvd_right hg1 S.u)
        (dvd_mul_of_dvd_right hg2 (S.D * S.v))
    have hn2 : (g : ℤ) ∣ n.2 := by
      rw [← S.Minv_Mact n]
      simp only [Minv]
      exact dvd_add (dvd_mul_of_dvd_right hg1 (-S.v))
        (dvd_mul_of_dvd_right hg2 S.u)
    exact Int.dvd_gcd hn1 hn2
  · have hh1 : (h : ℤ) ∣ n.1 := Int.gcd_dvd_left _ _
    have hh2 : (h : ℤ) ∣ n.2 := Int.gcd_dvd_right _ _
    have hm1 : (h : ℤ) ∣ (S.Mact n).1 := by
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hh1 S.u)
        (dvd_mul_of_dvd_right hh2 (S.D * S.v))
    have hm2 : (h : ℤ) ∣ (S.Mact n).2 := by
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hh1 S.v)
        (dvd_mul_of_dvd_right hh2 S.u)
    exact Int.dvd_gcd hm1 hm2

lemma gcd_Minv (n : ℤ × ℤ) :
    Int.gcd (S.Minv n).1 (S.Minv n).2 = Int.gcd n.1 n.2 := by
  set g := Int.gcd (S.Minv n).1 (S.Minv n).2
  set h := Int.gcd n.1 n.2
  apply Nat.dvd_antisymm
  · have hg1 : (g : ℤ) ∣ (S.Minv n).1 := Int.gcd_dvd_left _ _
    have hg2 : (g : ℤ) ∣ (S.Minv n).2 := Int.gcd_dvd_right _ _
    have hn1 : (g : ℤ) ∣ n.1 := by
      rw [← S.Mact_Minv n]
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hg1 S.u)
        (dvd_mul_of_dvd_right hg2 (S.D * S.v))
    have hn2 : (g : ℤ) ∣ n.2 := by
      rw [← S.Mact_Minv n]
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hg1 S.v)
        (dvd_mul_of_dvd_right hg2 S.u)
    exact Int.dvd_gcd hn1 hn2
  · have hh1 : (h : ℤ) ∣ n.1 := Int.gcd_dvd_left _ _
    have hh2 : (h : ℤ) ∣ n.2 := Int.gcd_dvd_right _ _
    have hm1 : (h : ℤ) ∣ (S.Minv n).1 := by
      simp only [Minv]
      exact dvd_sub (dvd_mul_of_dvd_right hh1 S.u)
        (dvd_mul_of_dvd_right hh2 (S.D * S.v))
    have hm2 : (h : ℤ) ∣ (S.Minv n).2 := by
      simp only [Minv]
      exact dvd_add (dvd_mul_of_dvd_right hh1 (-S.v))
        (dvd_mul_of_dvd_right hh2 S.u)
    exact Int.dvd_gcd hm1 hm2

lemma primitive_Mact {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.Mact n) := by
  unfold primitive at hn ⊢
  rw [S.gcd_Mact]
  exact hn

lemma primitive_Minv {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.Minv n) := by
  unfold primitive at hn ⊢
  rw [S.gcd_Minv]
  exact hn

lemma primitive_Mpow (k : ℕ) {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.Mpow k n) := by
  induction k with
  | zero => simpa [Mpow] using hn
  | succ k ih => rw [S.Mpow_succ]; exact S.primitive_Mact ih

lemma primitive_MinvPow (k : ℕ) {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.MinvPow k n) := by
  induction k with
  | zero => simpa [MinvPow] using hn
  | succ k ih => rw [S.MinvPow_succ]; exact S.primitive_Minv ih

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Ladder decomposition -/

noncomputable def ladderPoint (t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d}) : ℤ × ℤ :=
  scale t.1.1 (S.Mpow t.2.1 t.2.2.1)

lemma sig_sig (n : ℤ × ℤ) : sig (sig n) = n := by
  ext <;> simp [sig]

lemma sig_scale (m : ℤ) (n : ℤ × ℤ) : sig (scale m n) = scale m (sig n) := by
  ext <;> simp [sig, scale]

lemma exists_primitive_scale {n : ℤ × ℤ} (hn1 : n.1 ≠ 0) :
    ∃ (m : ℤ) (d : ℤ × ℤ), 0 < m ∧ primitive d ∧ n = scale m d := by
  let g : ℕ := Int.gcd n.1 n.2
  have hgpos : 0 < g := by
    show 0 < Int.gcd n.1 n.2
    rw [Int.gcd_pos_iff]
    exact Or.inl hn1
  have hg1 : (g : ℤ) ∣ n.1 := Int.gcd_dvd_left _ _
  have hg2 : (g : ℤ) ∣ n.2 := Int.gcd_dvd_right _ _
  have hmul1 : (g : ℤ) * (n.1 / (g : ℤ)) = n.1 := by
    rw [mul_comm]; exact Int.ediv_mul_cancel hg1
  have hmul2 : (g : ℤ) * (n.2 / (g : ℤ)) = n.2 := by
    rw [mul_comm]; exact Int.ediv_mul_cancel hg2
  refine ⟨(g : ℤ), (n.1 / (g : ℤ), n.2 / (g : ℤ)), ?_, ?_, ?_⟩
  · exact_mod_cast hgpos
  · unfold primitive
    have hg_eq : Int.gcd n.1 n.2 =
        (g : ℤ).natAbs * Int.gcd (n.1 / (g : ℤ)) (n.2 / (g : ℤ)) := by
      conv_lhs => rw [← hmul1, ← hmul2]
      exact Int.gcd_mul_left (g : ℤ) _ _
    have hgnat : (g : ℤ).natAbs = g := by simp
    have hnat : g = g * Int.gcd (n.1 / (g : ℤ)) (n.2 / (g : ℤ)) := by
      rw [← hgnat] at hg_eq
      exact hg_eq
    have hone : g * Int.gcd (n.1 / (g : ℤ)) (n.2 / (g : ℤ)) = g * 1 := by
      rw [mul_one]; exact hnat.symm
    exact Nat.mul_left_cancel hgpos hone
  · ext
    · simp only [scale]
      rw [mul_comm]
      exact (Int.ediv_mul_cancel hg1).symm
    · simp only [scale]
      rw [mul_comm]
      exact (Int.ediv_mul_cancel hg2).symm

lemma gcd_scale_primitive {m : ℤ} {x : ℤ × ℤ} (hx : primitive x) :
    Int.gcd (scale m x).1 (scale m x).2 = m.natAbs := by
  unfold scale
  rw [Int.gcd_mul_left]
  unfold primitive at hx
  rw [hx, mul_one]

lemma exists_ladderRep_pos {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : 0 < n.2) :
    ∃ t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d},
      S.ladderPoint t = n := by
  have hn1R : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hn1Z : n.1 ≠ 0 := by
    intro h
    rw [h] at hn1R
    norm_num at hn1R
  obtain ⟨m, d, hm, hprim, hnd⟩ := exists_primitive_scale hn1Z
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn0R : (0 : ℝ) < (n.2 : ℝ) := by exact_mod_cast hn0
  have hn2R : (n.2 : ℝ) = (m : ℝ) * (d.2 : ℝ) := by
    have h2 := congrArg Prod.snd hnd
    simp only [scale] at h2
    exact_mod_cast h2
  have hn1R' : (n.1 : ℝ) = (m : ℝ) * (d.1 : ℝ) := by
    have h1 := congrArg Prod.fst hnd
    simp only [scale] at h1
    exact_mod_cast h1
  have hd0R : 0 < (d.2 : ℝ) := by
    rw [hn2R] at hn0R
    exact pos_of_mul_pos_right hn0R hmR.le
  have hdch : S.chamber d := by
    unfold chamber
    have hnch := hn
    unfold chamber at hnch
    rw [hn1R', hn2R, abs_mul, abs_of_pos hmR] at hnch
    have hnch' : (m : ℝ) * (S.r * |(d.2 : ℝ)|) < (m : ℝ) * (d.1 : ℝ) := by
      nlinarith [hnch]
    exact (mul_lt_mul_iff_of_pos_left hmR).mp hnch'
  have hdrap : 0 < S.rap d := by
    unfold rap
    have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hdch
    have hc := S.chamber_components_pos hdch
    have hx0 : 0 < S.r * (d.2 : ℝ) / (d.1 : ℝ) :=
      div_pos (mul_pos S.r_pos hd0R) hd1
    have hx1 : S.r * (d.2 : ℝ) / (d.1 : ℝ) < 1 := by
      rw [div_lt_one hd1]; linarith [hc.1]
    exact Real.artanh_pos ⟨hx0, hx1⟩
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ioc S.Delta_pos (S.rap d) 0
  have hk' : 0 < S.rap d - (k : ℝ) * S.Delta ∧
      S.rap d - (k : ℝ) * S.Delta ≤ S.Delta := by
    simpa [zsmul_eq_mul] using hk
  have hk0 : 0 ≤ k := by
    by_contra hneg
    have hkneg : k < 0 := lt_of_not_ge hneg
    have hk_le : k ≤ -1 := by omega
    have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
    nlinarith [hk'.2, hdrap, S.Delta_pos, hkR]
  let K : ℕ := k.toNat
  have hKint : (K : ℤ) = k := Int.toNat_of_nonneg hk0
  have hKreal : (K : ℝ) = (k : ℝ) := by exact_mod_cast hKint
  have hred_d2 : S.Reduced (S.MinvPow K d) := by
    refine ⟨S.primitive_MinvPow K hprim, S.chamber_MinvPow K hdch, ?_, ?_⟩
    · rw [S.rap_MinvPow K hdch, hKreal]; exact hk'.1
    · rw [S.rap_MinvPow K hdch, hKreal]; exact hk'.2
  refine ⟨(⟨m, hm⟩, K, ⟨S.MinvPow K d, hred_d2⟩), ?_⟩
  unfold ladderPoint
  rw [S.Mpow_MinvPow K d]
  exact hnd.symm

lemma ladderRep_pos_unique {n : ℤ × ℤ} {t u :
    {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d}}
    (ht : S.ladderPoint t = n) (hu : S.ladderPoint u = n) : t = u := by
  rcases t with ⟨⟨m, hm⟩, k, ⟨d, hd⟩⟩
  rcases u with ⟨⟨m', hm'⟩, k', ⟨d', hd'⟩⟩
  simp only [ladderPoint] at ht hu
  have hpt : scale m (S.Mpow k d) = scale m' (S.Mpow k' d') := ht.trans hu.symm
  have hgcd1 : Int.gcd n.1 n.2 = m.natAbs := by
    rw [← ht]
    exact gcd_scale_primitive (S.primitive_Mpow k hd.1)
  have hgcd2 : Int.gcd n.1 n.2 = m'.natAbs := by
    rw [← hu]
    exact gcd_scale_primitive (S.primitive_Mpow k' hd'.1)
  have hm_eq : m = m' := by
    have hnat : m.natAbs = m'.natAbs := hgcd1.symm.trans hgcd2
    have h1 : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm.le
    have h2 : (m'.natAbs : ℤ) = m' := Int.natAbs_of_nonneg hm'.le
    rw [← h1, ← h2, hnat]
  subst hm_eq
  have hMpow : S.Mpow k d = S.Mpow k' d' := by
    have hpt' : scale m (S.Mpow k d) = scale m (S.Mpow k' d') := hpt
    simp only [scale] at hpt'
    exact Prod.ext (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.fst hpt'))
      (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.snd hpt'))
  have hrap_eq := congrArg S.rap hMpow
  rw [S.rap_Mpow k hd.2.1, S.rap_Mpow k' hd'.2.1] at hrap_eq
  have hk_eq : k = k' := by
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · exfalso
      have hk1 : (k : ℝ) + 1 ≤ (k' : ℝ) := by
        have : k + 1 ≤ k' := Nat.succ_le_of_lt hlt
        exact_mod_cast this
      have hmul : (k : ℝ) * S.Delta + S.Delta ≤ (k' : ℝ) * S.Delta := by
        have := mul_le_mul_of_nonneg_right hk1 S.Delta_pos.le
        nlinarith [this]
      have hd1le := hd.2.2.2
      have hd2pos := hd'.2.2.1
      have hkey : S.rap d' + S.Delta ≤ S.rap d := by linarith [hrap_eq, hmul]
      linarith [hkey, hd1le, hd2pos]
    · exact heq
    · exfalso
      have hk1 : (k' : ℝ) + 1 ≤ (k : ℝ) := by
        have : k' + 1 ≤ k := Nat.succ_le_of_lt hgt
        exact_mod_cast this
      have hmul : (k' : ℝ) * S.Delta + S.Delta ≤ (k : ℝ) * S.Delta := by
        have := mul_le_mul_of_nonneg_right hk1 S.Delta_pos.le
        nlinarith [this]
      have hd1pos := hd.2.2.1
      have hd2pos := hd'.2.2.1
      have hd2le := hd'.2.2.2
      have hkey : S.rap d ≤ S.rap d' - S.Delta := by linarith [hrap_eq, hmul]
      linarith [hkey, hd1pos, hd2pos, hd2le]
  subst hk_eq
  have hd_eq : d = d' := by
    have hpow : S.Mpow k d = S.Mpow k d' := by
      simpa using hMpow
    calc d = S.MinvPow k (S.Mpow k d) := (S.MinvPow_Mpow k d).symm
      _ = S.MinvPow k (S.Mpow k d') := by rw [hpow]
      _ = d' := S.MinvPow_Mpow k d'
  subst hd_eq
  rfl

theorem ladder_decomp_pos {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : 0 < n.2) :
    ∃! t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d},
      S.ladderPoint t = n := by
  obtain ⟨t, ht⟩ := S.exists_ladderRep_pos hn hn0
  refine ⟨t, ht, ?_⟩
  intro u hu
  exact S.ladderRep_pos_unique hu ht

theorem ladder_decomp_neg {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : n.2 < 0) :
    ∃! t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d},
      scale t.1.1 (sig (S.Mpow t.2.1 t.2.2.1)) = n := by
  have hch : S.chamber (sig n) := (S.chamber_sig_iff n).mpr hn
  have hpos : 0 < (sig n).2 := by
    simp only [sig]
    push_cast
    linarith
  obtain ⟨t, ht, huniq⟩ := S.ladder_decomp_pos hch hpos
  simp only [ladderPoint] at ht
  refine ⟨t, ?_, ?_⟩
  · calc scale t.1.1 (sig (S.Mpow t.2.1 t.2.2.1))
        = sig (scale t.1.1 (S.Mpow t.2.1 t.2.2.1)) := (sig_scale _ _).symm
      _ = sig (sig n) := by rw [ht]
      _ = n := sig_sig n
  · intro y hy
    apply huniq
    have hy' : scale y.1.1 (S.Mpow y.2.1 y.2.2.1) = sig n := by
      calc scale y.1.1 (S.Mpow y.2.1 y.2.2.1)
          = sig (scale y.1.1 (sig (S.Mpow y.2.1 y.2.2.1))) := by
              rw [sig_scale, sig_sig]
        _ = sig n := by rw [hy]
    simpa [ladderPoint] using hy'

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Rapidities and signs -/

lemma primitive_sig (n : ℤ × ℤ) : primitive (sig n) ↔ primitive n := by
  unfold primitive sig
  rw [Int.gcd_neg]

lemma chamber_Mpow_iff (k : ℕ) (n : ℤ × ℤ) :
    S.chamber (S.Mpow k n) ↔ S.chamber n := by
  constructor
  · intro h
    have := S.MinvPow_Mpow k n
    have hch := S.chamber_MinvPow k h
    rwa [this] at hch
  · exact S.chamber_Mpow k

lemma rap_pos_iff_n0_pos {n : ℤ × ℤ} (hn : S.chamber n) :
    0 < S.rap n ↔ 0 < (n.2 : ℝ) := by
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hc := S.chamber_components_pos hn
  have hmem : S.r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hn4]; linarith [hc.2]
    · rw [div_le_iff₀ hn4]; linarith [hc.1]
  constructor
  · intro hr
    have hx : 0 < S.r * (n.2 : ℝ) / (n.1 : ℝ) := by
      by_contra hle
      push_neg at hle
      exact (not_lt_of_ge (Real.artanh_nonpos hle)) hr
    have hd := div_pos_iff.mp hx
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith [S.r_pos]
  · intro h2
    unfold rap
    have hx0 : 0 < S.r * (n.2 : ℝ) / (n.1 : ℝ) :=
      div_pos (mul_pos S.r_pos h2) hn4
    have hx1 : S.r * (n.2 : ℝ) / (n.1 : ℝ) < 1 := by
      rw [div_lt_one hn4]; linarith [hc.1]
    exact Real.artanh_pos ⟨hx0, hx1⟩

lemma rap_neg_of_n0_neg {n : ℤ × ℤ} (hn : S.chamber n) (h0 : (n.2 : ℝ) < 0) :
    S.rap n < 0 := by
  have hch : S.chamber (sig n) := (S.chamber_sig_iff n).mpr hn
  have hpos : 0 < ((sig n).2 : ℝ) := by
    simp only [sig]; push_cast; linarith
  have hrap : 0 < S.rap (sig n) := (S.rap_pos_iff_n0_pos hch).mpr hpos
  rw [S.rap_sig hn] at hrap
  linarith

lemma Mpow_second_pos (k : ℕ) {d : ℤ × ℤ} (hd : S.Reduced d) :
    0 < (S.Mpow k d).2 := by
  have hch := S.chamber_Mpow k (S.reduced_chamber hd)
  have hr : 0 < S.rap (S.Mpow k d) := by
    rw [S.rap_Mpow k (S.reduced_chamber hd)]
    have := S.reduced_rap_pos hd
    have := S.Delta_pos
    positivity
  have hR := (S.rap_pos_iff_n0_pos hch).mp hr
  have hZ : (0 : ℤ) < (S.Mpow k d).2 := by exact_mod_cast hR
  omega

lemma chamber_scale {m : ℤ} {n : ℤ × ℤ} (hm : 0 < m) :
    S.chamber (scale m n) ↔ S.chamber n := by
  unfold chamber scale
  push_cast
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos hmR]
  constructor
  · intro h
    have h' : (m : ℝ) * (S.r * |(n.2 : ℝ)|) < (m : ℝ) * (n.1 : ℝ) := by
      nlinarith [h]
    exact (mul_lt_mul_iff_of_pos_left hmR).mp h'
  · intro h
    have h' := mul_lt_mul_of_pos_left h hmR
    nlinarith [h']

lemma scale_inj {m : ℤ} (hm : 0 < m) {x y : ℤ × ℤ}
    (h : scale m x = scale m y) : x = y := by
  unfold scale at h
  exact Prod.ext (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.fst h))
    (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.snd h))

/-! ### The p-series `ζ(6)` -/

noncomputable def Z6 : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ)

lemma pow6_term_nonneg (m : ℕ) : 0 ≤ (m : ℝ) ^ (-6 : ℤ) := by
  rw [zpow_neg]
  positivity

lemma summable_pow6 : Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  refine h.congr (fun n => ?_)
  simp [zpow_neg]

lemma Z6_pos : 0 < Z6 := by
  have h := summable_pow6.le_tsum 1 (fun j hj => pow6_term_nonneg j)
  norm_num at h
  have h2 : (1 : ℝ) ≤ Z6 := by simpa [Z6] using h
  linarith

lemma Z6_nonneg : 0 ≤ Z6 := Z6_pos.le

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### The shell sets `E_k` and their weights -/

/-- The shell `E_k` of Corollary 3.3. -/
def Ek (k : ℕ) : Set (ℤ × ℤ) :=
  {n | ∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
      n = scale m (S.Mpow k d)} ∪
  {n | ∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
      n = scale m (sig (S.Mpow k d))}

lemma mem_Ek_iff (k : ℕ) (n : ℤ × ℤ) :
    n ∈ S.Ek k ↔
      (∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
        n = scale m (S.Mpow k d)) ∨
      (∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
        n = scale m (sig (S.Mpow k d))) := Iff.rfl

lemma w_sig (n : ℤ × ℤ) : S.w (sig n) = S.w n := by
  unfold w
  rw [S.Qr_sig]

lemma w_Mpow (k : ℕ) (n : ℤ × ℤ) : S.w (S.Mpow k n) = S.w n := by
  unfold w
  rw [S.Qr_Mpow]

lemma w_scale {m : ℤ} (hm : 0 < m) (x : ℤ × ℤ) (hQ : S.Qr x ≠ 0) :
    S.w (scale m x) = (m : ℝ) ^ (-6 : ℤ) * S.w x := by
  have hmR : (m : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hm)
  unfold w
  rw [S.Qr_scale]
  simp only [zpow_neg, zpow_natCast]
  field_simp [hmR, hQ] <;> ring

/-- Index type for the shell `E_k`: `(m-1, d, sign)` with `m ≥ 1`. -/
abbrev ShellIdx (k : ℕ) := ℕ × ({d : ℤ × ℤ // S.Reduced d} × Bool)

noncomputable def shellMap (k : ℕ) (p : S.ShellIdx k) : ℤ × ℤ :=
  let m : ℤ := (p.1 : ℤ) + 1
  let x : ℤ × ℤ := S.Mpow k p.2.1.1
  if p.2.2 then scale m x else scale m (sig x)

lemma shellMap_mem (k : ℕ) (p : S.ShellIdx k) : S.shellMap k p ∈ S.Ek k := by
  unfold shellMap
  have hm : 0 < ((p.1 : ℤ) + 1) := by omega
  by_cases hb : p.2.2
  · simp only [hb, if_true]
    rw [S.mem_Ek_iff]
    exact Or.inl ⟨(p.1 : ℤ) + 1, hm, p.2.1.1, p.2.1.2, rfl⟩
  · simp only [hb, if_false, Bool.false_eq_true]
    rw [S.mem_Ek_iff]
    exact Or.inr ⟨(p.1 : ℤ) + 1, hm, p.2.1.1, p.2.1.2, rfl⟩

lemma w_shellMap (k : ℕ) (p : S.ShellIdx k) :
    S.w (S.shellMap k p) =
      (((p.1 : ℤ) + 1 : ℤ) : ℝ) ^ (-6 : ℤ) * S.w p.2.1.1 := by
  have hm : 0 < ((p.1 : ℤ) + 1) := by omega
  have hd : S.Reduced p.2.1.1 := p.2.1.2
  have hQ : S.Qr p.2.1.1 ≠ 0 := ne_of_gt (S.Qr_pos (S.reduced_chamber hd))
  unfold shellMap
  by_cases hb : p.2.2
  · simp only [hb, if_true]
    have hQx : S.Qr (S.Mpow k p.2.1.1) ≠ 0 := by
      rw [S.Qr_Mpow]; exact hQ
    rw [S.w_scale hm (S.Mpow k p.2.1.1) hQx, S.w_Mpow]
  · simp only [hb, if_false, Bool.false_eq_true]
    have hQx : S.Qr (sig (S.Mpow k p.2.1.1)) ≠ 0 := by
      rw [S.Qr_sig, S.Qr_Mpow]; exact hQ
    rw [S.w_scale hm (sig (S.Mpow k p.2.1.1)) hQx, S.w_sig, S.w_Mpow]

lemma shellMap_inj (k : ℕ) : Function.Injective (S.shellMap k) := by
  intro p q hpq
  have hm1 : 0 < ((p.1 : ℤ) + 1) := by omega
  have hm2 : 0 < ((q.1 : ℤ) + 1) := by omega
  have hprim1 : primitive (S.Mpow k p.2.1.1) := S.primitive_Mpow k p.2.1.2.1
  have hprim2 : primitive (S.Mpow k q.2.1.1) := S.primitive_Mpow k q.2.1.2.1
  have hg1 : Int.gcd (S.shellMap k p).1 (S.shellMap k p).2 =
      (((p.1 : ℤ) + 1).natAbs) := by
    unfold shellMap
    by_cases hb : p.2.2
    · simp only [hb, if_true]
      exact gcd_scale_primitive hprim1
    · simp only [hb, if_false, Bool.false_eq_true]
      exact gcd_scale_primitive ((primitive_sig _).mpr hprim1)
  have hg2 : Int.gcd (S.shellMap k q).1 (S.shellMap k q).2 =
      (((q.1 : ℤ) + 1).natAbs) := by
    unfold shellMap
    by_cases hb : q.2.2
    · simp only [hb, if_true]
      exact gcd_scale_primitive hprim2
    · simp only [hb, if_false, Bool.false_eq_true]
      exact gcd_scale_primitive ((primitive_sig _).mpr hprim2)
  have hgcd : (((p.1 : ℤ) + 1).natAbs) = (((q.1 : ℤ) + 1).natAbs) := by
    rw [← hg1, hpq, hg2]
  have hm_eq : ((p.1 : ℤ) + 1) = ((q.1 : ℤ) + 1) := by
    have h1 : ((((p.1 : ℤ) + 1).natAbs : ℤ)) = ((p.1 : ℤ) + 1) :=
      Int.natAbs_of_nonneg hm1.le
    have h2 : ((((q.1 : ℤ) + 1).natAbs : ℤ)) = ((q.1 : ℤ) + 1) :=
      Int.natAbs_of_nonneg hm2.le
    rw [← h1, ← h2, hgcd]
  have hn_eq : p.1 = q.1 := by omega
  rcases p with ⟨n, ⟨d, hd⟩, b⟩
  rcases q with ⟨n', ⟨d', hd'⟩, b'⟩
  simp only at hn_eq hpq
  subst hn_eq
  have hmpos : 0 < ((n : ℤ) + 1) := by omega
  simp only [shellMap] at hpq
  cases b <;> cases b' <;>
    simp only [Bool.false_eq_true, if_true, if_false] at hpq
  all_goals
    first
    | (have hpow : S.Mpow k d = S.Mpow k d' := scale_inj hmpos hpq
       have hdd : d = d' := by
         have := congrArg (S.MinvPow k) hpow
         simpa [S.MinvPow_Mpow] using this
       subst hdd; rfl)
    | (have hpow : sig (S.Mpow k d) = sig (S.Mpow k d') := scale_inj hmpos hpq
       have hpow' : S.Mpow k d = S.Mpow k d' := by
         have := congrArg sig hpow
         simpa [sig_sig] using this
       have hdd : d = d' := by
         have := congrArg (S.MinvPow k) hpow'
         simpa [S.MinvPow_Mpow] using this
       subst hdd; rfl)
    | (exfalso
       have h2 := congrArg Prod.snd (scale_inj hmpos hpq)
       simp only [sig] at h2
       have hpos1 := S.Mpow_second_pos k hd
       have hpos2 := S.Mpow_second_pos k hd'
       omega)

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma chamber_of_Ek {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) : S.chamber n := by
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, rfl⟩ | ⟨m, hm, d, hd, rfl⟩
  · exact (S.chamber_scale hm).mpr (S.chamber_Mpow k (S.reduced_chamber hd))
  · exact (S.chamber_scale hm).mpr
      ((S.chamber_sig_iff _).mpr (S.chamber_Mpow k (S.reduced_chamber hd)))

lemma n0_ne_zero_of_Ek {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) : n.2 ≠ 0 := by
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, rfl⟩ | ⟨m, hm, d, hd, rfl⟩
  · simp only [scale]
    have hpos := S.Mpow_second_pos k hd
    exact ne_of_gt (mul_pos hm hpos)
  · simp only [scale, sig]
    have hpos := S.Mpow_second_pos k hd
    have hneg : -((S.Mpow k d).2) < 0 := by omega
    exact ne_of_lt (mul_neg_of_pos_of_neg hm hneg)

lemma shellMap_surj (k : ℕ) :
    ∀ n : {n : ℤ × ℤ // n ∈ S.Ek k}, ∃ p : S.ShellIdx k, S.shellMap k p = n.1 := by
  intro n
  have hn := n.2
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, hnd⟩ | ⟨m, hm, d, hd, hnd⟩
  · have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
    have hpos : 1 ≤ m.toNat := by omega
    have hcast : (((m.toNat - 1 : ℕ) : ℤ) + 1) = m := by
      have hsub : (m.toNat - 1) + 1 = m.toNat := Nat.sub_add_cancel hpos
      have := congrArg (fun k : ℕ => (k : ℤ)) hsub
      push_cast at this
      rw [this, hm_nat]
    refine ⟨(m.toNat - 1, (⟨d, hd⟩, true)), ?_⟩
    unfold shellMap
    simp only [if_true]
    rw [hcast]
    exact hnd.symm
  · have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
    have hpos : 1 ≤ m.toNat := by omega
    have hcast : (((m.toNat - 1 : ℕ) : ℤ) + 1) = m := by
      have hsub : (m.toNat - 1) + 1 = m.toNat := Nat.sub_add_cancel hpos
      have := congrArg (fun k : ℕ => (k : ℤ)) hsub
      push_cast at this
      rw [this, hm_nat]
    refine ⟨(m.toNat - 1, (⟨d, hd⟩, false)), ?_⟩
    unfold shellMap
    simp only [Bool.false_eq_true, if_false]
    rw [hcast]
    exact hnd.symm

noncomputable def shellEquiv (k : ℕ) :
    S.ShellIdx k ≃ {n : ℤ × ℤ // n ∈ S.Ek k} := by
  refine Equiv.ofBijective
    (fun p : S.ShellIdx k => ⟨S.shellMap k p, S.shellMap_mem k p⟩) ?_
  constructor
  · intro p q hpq
    apply S.shellMap_inj k
    exact congrArg Subtype.val hpq
  · intro n
    obtain ⟨p, hp⟩ := S.shellMap_surj k n
    exact ⟨p, Subtype.ext hp⟩

lemma mem_Ek_iff_exists_shellMap (k : ℕ) (n : ℤ × ℤ) :
    n ∈ S.Ek k ↔ ∃ p : S.ShellIdx k, S.shellMap k p = n := by
  constructor
  · intro hn
    obtain ⟨p, hp⟩ := S.shellMap_surj k ⟨n, hn⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, rfl⟩
    exact S.shellMap_mem k p

theorem mem_Ek_unique {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : n.2 ≠ 0) :
    ∃! k : ℕ, n ∈ S.Ek k := by
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · -- n₀ < 0
    obtain ⟨t, ht, huniq⟩ := S.ladder_decomp_neg hn hneg
    rcases t with ⟨⟨m, hm⟩, k, ⟨d, hd⟩⟩
    simp only at ht huniq
    refine ⟨k, ?_, ?_⟩
    · change n ∈ S.Ek k
      rw [S.mem_Ek_iff]
      exact Or.inr ⟨m, hm, d, hd, ht.symm⟩
    · intro k' hk'
      rw [S.mem_Ek_iff] at hk'
      rcases hk' with ⟨m', hm', d', hd', h'⟩ | ⟨m', hm', d', hd', h'⟩
      · exfalso
        have hpos' := S.Mpow_second_pos k' hd'
        have h2 := congrArg Prod.snd h'
        simp only [scale] at h2
        have : (0 : ℤ) < m' * (S.Mpow k' d').2 := mul_pos hm' hpos'
        rw [← h2] at this
        omega
      · have ht' : scale m' (sig (S.Mpow k' d')) = n := h'.symm
        have heq := huniq (⟨m', hm'⟩, k', ⟨d', hd'⟩) ht'
        simpa using congrArg (fun t => t.2.1) heq
  · -- 0 < n₀
    obtain ⟨t, ht, huniq⟩ := S.ladder_decomp_pos hn hpos
    rcases t with ⟨⟨m, hm⟩, k, ⟨d, hd⟩⟩
    simp only [ladderPoint] at ht huniq
    refine ⟨k, ?_, ?_⟩
    · change n ∈ S.Ek k
      rw [S.mem_Ek_iff]
      exact Or.inl ⟨m, hm, d, hd, ht.symm⟩
    · intro k' hk'
      rw [S.mem_Ek_iff] at hk'
      rcases hk' with ⟨m', hm', d', hd', h'⟩ | ⟨m', hm', d', hd', h'⟩
      · have ht' : S.ladderPoint (⟨m', hm'⟩, k', ⟨d', hd'⟩) = n := by
          unfold ladderPoint
          simpa using h'.symm
        have heq := huniq (⟨m', hm'⟩, k', ⟨d', hd'⟩) ht'
        simpa using congrArg (fun t => t.2.1) heq
      · exfalso
        have hpos' := S.Mpow_second_pos k' hd'
        have h2 := congrArg Prod.snd h'
        simp only [scale, sig] at h2
        have : m' * (-(S.Mpow k' d').2) < 0 :=
          mul_neg_of_pos_of_neg hm' (by omega)
        rw [← h2] at this
        omega

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma summable_mterm : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-6 : ℤ)) := by
  have h : Summable ((fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) ∘ (fun n : ℕ => n + 1)) :=
    Summable.comp_injective (f := fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) summable_pow6 (by
      intro a b hab; exact Nat.succ.inj hab)
  refine h.congr (fun n => ?_)
  simp [Function.comp]

lemma tsum_mterm_eq_Z6 : (∑' n : ℕ, ((n : ℝ) + 1) ^ (-6 : ℤ)) = Z6 := by
  have h := Summable.tsum_eq_zero_add summable_pow6
  have h0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) = 0 := by norm_num
  rw [h0, zero_add] at h
  calc (∑' n : ℕ, ((n : ℝ) + 1) ^ (-6 : ℤ))
      = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) ^ (-6 : ℤ) := by
        congr 1; funext n; push_cast; ring
    _ = Z6 := h.symm

lemma w_shellMap' (k : ℕ) (p : S.ShellIdx k) :
    S.w (S.shellMap k p) = ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1 := by
  have hcast : (((p.1 : ℤ) + 1 : ℤ) : ℝ) = (p.1 : ℝ) + 1 := by push_cast; ring
  rw [S.w_shellMap k p, hcast]

lemma summable_prod_bool_of_nonneg {α : Type*} {f : α → ℝ}
    (hf : Summable f) (hnn : ∀ a, 0 ≤ f a) :
    Summable (fun p : α × Bool => f p.1) := by
  rw [summable_prod_of_nonneg (fun p => hnn p.1)]
  constructor
  · intro a
    exact Summable.of_finite
  · have h2 : ∀ a : α, (∑' b : Bool, f a) = 2 * f a := by
      intro a
      rw [tsum_bool]
      ring
    simp_rw [h2]
    exact Summable.mul_left 2 hf

lemma summable_shell_weight_index (k : ℕ) :
    Summable (fun p : S.ShellIdx k => S.w (S.shellMap k p)) := by
  have hf : (fun p : S.ShellIdx k => S.w (S.shellMap k p)) =
      (fun p : S.ShellIdx k => ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1) := by
    funext p
    exact S.w_shellMap' k p
  rw [hf]
  let R := {d : ℤ × ℤ // S.Reduced d}
  let fprod : ℕ × R → ℝ := fun a => ((a.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w a.2.1
  have hnn : ∀ a : ℕ × R, 0 ≤ fprod a := by
    intro a
    apply mul_nonneg
    · rw [zpow_neg]; positivity
    · exact S.w_nonneg a.2
  have hprod : Summable fprod := by
    rw [summable_prod_of_nonneg hnn]
    simp only [fprod]
    constructor
    · intro n
      exact Summable.mul_left (((n : ℝ) + 1) ^ (-6 : ℤ)) S.summable_w
    · have hts : ∀ n : ℕ,
          (∑' d : R, (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.w d.1) =
          (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.W := by
        intro n
        rw [tsum_mul_left]
        rfl
      simp_rw [hts]
      exact Summable.mul_right S.W summable_mterm
  have hleft : Summable (fun q : (ℕ × R) × Bool => fprod q.1) :=
    summable_prod_bool_of_nonneg hprod hnn
  let e : S.ShellIdx k ≃ (ℕ × R) × Bool := (Equiv.prodAssoc ℕ R Bool).symm
  have he := (Equiv.summable_iff (f := fun q : (ℕ × R) × Bool => fprod q.1) e).mpr hleft
  refine he.congr (fun p => ?_)
  simp [e, fprod, Equiv.prodAssoc]

lemma summable_shell_w (k : ℕ) :
    Summable (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => S.w n.1) := by
  have h := S.summable_shell_weight_index k
  have h' : Summable (fun p : S.ShellIdx k => S.w ((S.shellEquiv k p).1)) := by
    refine h.congr (fun p => ?_)
    rfl
  exact (Equiv.summable_iff (f := fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => S.w n.1)
    (S.shellEquiv k)).mp h'

/-- The constant shell mass `C_0 = 2 ζ(6) W`. -/
noncomputable def shellMass (k : ℕ) : ℝ :=
  ∑' n : {n : ℤ × ℤ // n ∈ S.Ek k}, S.w n.1

lemma shellMass_eq (k : ℕ) : S.shellMass k = 2 * Z6 * S.W := by
  unfold shellMass
  rw [← (S.shellEquiv k).tsum_eq (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => S.w n.1)]
  have hstep : (fun p : S.ShellIdx k => S.w ((S.shellEquiv k p).1)) =
      (fun p : S.ShellIdx k => S.w (S.shellMap k p)) := by
    funext p; rfl
  rw [hstep]
  simp_rw [S.w_shellMap']
  let R := {d : ℤ × ℤ // S.Reduced d}
  let f : S.ShellIdx k → ℝ := fun p => ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1
  have hsumm : Summable f := by
    refine (S.summable_shell_weight_index k).congr (fun p => ?_)
    exact S.w_shellMap' k p
  change (∑' p : S.ShellIdx k, f p) = 2 * Z6 * S.W
  rw [Summable.tsum_prod hsumm]
  have hinner : ∀ n : ℕ,
      (∑' q : R × Bool, f (n, q)) = 2 * (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.W := by
    intro n
    have hq : Summable (fun q : R × Bool => f (n, q)) := hsumm.prod_factor n
    rw [Summable.tsum_prod hq]
    have hb : ∀ d : R, (∑' b : Bool, f (n, (d, b))) =
        2 * ((((n : ℝ) + 1) ^ (-6 : ℤ)) * S.w d.1) := by
      intro d
      rw [tsum_bool]
      simp only [f]
      ring
    simp_rw [hb]
    rw [tsum_mul_left, tsum_mul_left]
    simp only [W]
    ring
  rw [tsum_congr hinner]
  have hconst : (fun n : ℕ => 2 * (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.W) =
      (fun n : ℕ => (2 * S.W) * (((n : ℝ) + 1) ^ (-6 : ℤ))) := by
    funext n; ring
  rw [hconst, tsum_mul_left, tsum_mterm_eq_Z6]
  ring

lemma C0_eq : 2 * Z6 * S.W = 2 * S.W * Z6 := by ring

end Setup
end TwistedOpen3

namespace TwistedOpen3

/-- Bounded twists on `ℤ²`. -/
def IsBoundedTwist (ε : ℤ × ℤ → ℝ) : Prop :=
  BddAbove (Set.range fun n => |ε n|)

/-- The sup norm `‖ε‖_∞` of a twist. -/
noncomputable def normInf (ε : ℤ × ℤ → ℝ) : ℝ := sSup (Set.range fun n => |ε n|)

lemma abs_le_normInf {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (n : ℤ × ℤ) :
    |ε n| ≤ normInf ε := le_csSup hε ⟨n, rfl⟩

lemma normInf_nonneg {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) : 0 ≤ normInf ε :=
  le_trans (abs_nonneg (ε 0)) (abs_le_normInf hε 0)

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma Qr_zpow_eq_inv_cube (n : ℤ × ℤ) :
    S.Qr n ^ (-3 : ℤ) = 1 / (S.Qr n) ^ 3 := by
  simp [zpow_neg]

lemma tanh_pos_of_pos {T : ℝ} (hT : 0 < T) : 0 < Real.tanh T := by
  have hmem0 : Real.tanh 0 ∈ Set.Ioo (-1) 1 := by
    rw [Real.tanh_zero]
    norm_num
  have hmemT : Real.tanh T ∈ Set.Ioo (-1) 1 := by
    have := Real.abs_tanh_lt_one T
    exact abs_lt.mp this
  have hlt : Real.artanh (Real.tanh 0) < Real.artanh (Real.tanh T) := by
    rw [Real.artanh_tanh, Real.artanh_tanh]
    exact hT
  have := (Real.artanh_lt_artanh_iff hmem0 hmemT).mp hlt
  simpa [Real.tanh_zero] using this

lemma abs_rap_lt_tanh {n : ℤ × ℤ} (hn : S.chamber n) {T : ℝ}
    (h : |S.rap n| < T) :
    |S.r * (n.2 : ℝ) / (n.1 : ℝ)| < Real.tanh T := by
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hc := S.chamber_components_pos hn
  have hxmem : S.r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Ioo (-1) 1 := by
    constructor
    · rw [lt_div_iff₀ hn4]; linarith [hc.2]
    · rw [div_lt_iff₀ hn4]; linarith [hc.1]
  have htmem : Real.tanh T ∈ Set.Ioo (-1) 1 := abs_lt.mp (Real.abs_tanh_lt_one T)
  have hnegmem : -Real.tanh T ∈ Set.Ioo (-1) 1 := by
    constructor
    · linarith [htmem.2]
    · linarith [htmem.1]
  have hup : S.r * (n.2 : ℝ) / (n.1 : ℝ) < Real.tanh T := by
    have h1 : Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ)) < T := (abs_lt.mp h).2
    have h2 : Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ)) < Real.artanh (Real.tanh T) := by
      rwa [Real.artanh_tanh]
    exact (Real.artanh_lt_artanh_iff hxmem htmem).mp h2
  have hlow : -Real.tanh T < S.r * (n.2 : ℝ) / (n.1 : ℝ) := by
    have h1 : -T < Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ)) := (abs_lt.mp h).1
    have hneg : Real.artanh (-Real.tanh T) = -T := by
      rw [show -Real.tanh T = Real.tanh (-T) from (Real.tanh_neg T).symm]
      exact Real.artanh_tanh (-T)
    rw [← hneg] at h1
    exact (Real.artanh_lt_artanh_iff hnegmem hxmem).mp h1
  exact abs_lt.mpr ⟨hlow, hup⟩

lemma Qr_lower_of_rap_lt {n : ℤ × ℤ} (hn : S.chamber n) {T : ℝ}
    (hT : 0 < T) (h : |S.rap n| < T) :
    (1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2 ≤ S.Qr n := by
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hx := S.abs_rap_lt_tanh hn h
  have hxlt : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| < 1 :=
    lt_trans hx (abs_lt.mp (Real.abs_tanh_lt_one T)).2
  have hsq' : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| ^ 2 ≤ (Real.tanh T) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hx) 2
  have hsqabs : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| ^ 2 =
      (S.r * (n.2 : ℝ)) ^ 2 / (n.1 : ℝ) ^ 2 := by
    rw [sq_abs, div_pow]
  have hQeq : S.Qr n = (n.1 : ℝ) ^ 2 * (1 - (S.r * (n.2 : ℝ) / (n.1 : ℝ)) ^ 2) := by
    unfold Qr
    field_simp [ne_of_gt hn4]
  rw [hQeq]
  have h1 : (S.r * (n.2 : ℝ) / (n.1 : ℝ)) ^ 2 ≤ (Real.tanh T) ^ 2 := by
    have := hsq'; rw [sq_abs] at this; exact this
  nlinarith [sq_nonneg (n.1 : ℝ), h1]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma Qr_inv_cube_bound {n : ℤ × ℤ} (hn : S.chamber n) {T : ℝ}
    (hT : 0 < T) (h : |S.rap n| < T) :
    S.Qr n ^ (-3 : ℤ) ≤
      (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
        ((1 / (1 + |(n.1 : ℝ)|) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3)) := by
  have hn1 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hx := S.abs_rap_lt_tanh hn h
  have htanh1 : |Real.tanh T| < 1 := Real.abs_tanh_lt_one T
  have hxlt : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| < 1 :=
    lt_trans hx (abs_lt.mp htanh1).2
  have habsx : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| =
      S.r * |(n.2 : ℝ)| / (n.1 : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos S.r_pos, abs_of_pos hn1]
  rw [habsx] at hxlt
  have hn2_le : |(n.2 : ℝ)| ≤ (n.1 : ℝ) := by
    have hr1 := S.one_lt_r
    have hmul : S.r * |(n.2 : ℝ)| < (n.1 : ℝ) := by
      have := (div_lt_iff₀ hn1).mp hxlt
      linarith
    nlinarith [S.r_pos, abs_nonneg (n.2 : ℝ)]
  have hn1_ge1 : 1 ≤ (n.1 : ℝ) := by
    have hZ : (1 : ℤ) ≤ n.1 := by
      have : (0 : ℤ) < n.1 := by exact_mod_cast hn1
      omega
    exact_mod_cast hZ
  have hcpos : 0 < 1 - (Real.tanh T) ^ 2 := by
    rw [abs_lt] at htanh1
    nlinarith
  have hQ := S.Qr_lower_of_rap_lt hn hT h
  have hQpos : 0 < S.Qr n := S.Qr_pos hn
  have hQ3 : ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 ≤ (S.Qr n) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hQ 3
  have hbasepos : 0 < ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 := by positivity
  have hstep1 : S.Qr n ^ (-3 : ℤ) ≤
      1 / ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 := by
    rw [S.Qr_zpow_eq_inv_cube]
    exact one_div_le_one_div_of_le hbasepos hQ3
  have hstep2 : 1 / ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 ≤
      (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
        ((1 / (1 + |(n.1 : ℝ)|) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3)) := by
    have habs1 : |(n.1 : ℝ)| = (n.1 : ℝ) := abs_of_pos hn1
    rw [habs1]
    have hfun2 : 1 / (1 + (n.1 : ℝ)) ^ 3 ≤ 1 / (1 + |(n.2 : ℝ)|) ^ 3 := by
      have hbase2 : 0 < 1 + |(n.2 : ℝ)| := by positivity
      have hle : (1 + |(n.2 : ℝ)|) ^ 3 ≤ (1 + (n.1 : ℝ)) ^ 3 := by
        exact pow_le_pow_left₀ (by linarith) (by linarith) 3
      exact one_div_le_one_div_of_le (pow_pos hbase2 3) hle
    have hprod : (1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + (n.1 : ℝ)) ^ 3) ≤
        (1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3) := by
      apply mul_le_mul_of_nonneg_left hfun2
      positivity
    have hden : (1 + (n.1 : ℝ)) ^ 6 ≤ 64 * (n.1 : ℝ) ^ 6 := by
      have h2 : 1 + (n.1 : ℝ) ≤ 2 * (n.1 : ℝ) := by linarith
      have h6 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (n.1 : ℝ)) h2 6
      have h2pow : (2 * (n.1 : ℝ)) ^ 6 = 64 * (n.1 : ℝ) ^ 6 := by ring
      rwa [h2pow] at h6
    have hinv : 1 / (n.1 : ℝ) ^ 6 ≤ 64 * (1 / (1 + (n.1 : ℝ)) ^ 6) := by
      have hd6 : 0 < (n.1 : ℝ) ^ 6 := pow_pos hn1 6
      have hq6 : 0 < (1 + (n.1 : ℝ)) ^ 6 := by positivity
      rw [show (64 : ℝ) * (1 / (1 + (n.1 : ℝ)) ^ 6) = 64 / (1 + (n.1 : ℝ)) ^ 6 by ring]
      rw [div_le_div_iff₀ hd6 hq6]
      simpa using hden
    have hsq : (1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + (n.1 : ℝ)) ^ 3) =
        1 / (1 + (n.1 : ℝ)) ^ 6 := by
      field_simp [ne_of_gt (by positivity : (0:ℝ) < 1 + (n.1 : ℝ))]
    calc 1 / ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3
        = (1 / (1 - (Real.tanh T) ^ 2) ^ 3) * (1 / (n.1 : ℝ) ^ 6) := by
          field_simp [ne_of_gt hcpos, ne_of_gt hn1]
      _ ≤ (1 / (1 - (Real.tanh T) ^ 2) ^ 3) *
            (64 * (1 / (1 + (n.1 : ℝ)) ^ 6)) := by
          apply mul_le_mul_of_nonneg_left hinv
          positivity
      _ = (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
            (1 / (1 + (n.1 : ℝ)) ^ 6) := by ring
      _ ≤ (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
            ((1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← hsq]
          exact hprod
  exact le_trans hstep1 hstep2

lemma summable_phi_base {T : ℝ} (hT : 0 < T) :
    Summable (fun n : ℤ × ℤ =>
      if S.chamber n ∧ |S.rap n| < T then S.Qr n ^ (-3 : ℤ) else 0) := by
  let C : ℝ := 64 / (1 - (Real.tanh T) ^ 2) ^ 3
  have hcpos : 0 < 1 - (Real.tanh T) ^ 2 := by
    have := Real.abs_tanh_lt_one T
    rw [abs_lt] at this
    nlinarith
  have hC : 0 ≤ C := by positivity
  have hmaj : Summable (fun n : ℤ × ℤ =>
      C * ((1 / (1 + |(n.1 : ℝ)|) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3))) :=
    Summable.mul_left C summable_hfun_prod
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmaj
  · by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos hn]
      have hQpos : 0 < S.Qr n := S.Qr_pos hn.1
      rw [S.Qr_zpow_eq_inv_cube]
      positivity
    · simp [hn]
  · by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos hn]
      exact S.Qr_inv_cube_bound hn.1 hT hn.2
    · simp only [if_neg hn]
      have h1 := hfun_pos n.1
      have h2 := hfun_pos n.2
      positivity

lemma summable_phi {T : ℝ} (hT : 0 < T) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    Summable (fun n : ℤ × ℤ =>
      if S.chamber n ∧ |S.rap n| < T then ε n * S.Qr n ^ (-3 : ℤ) else 0) := by
  have hbase := S.summable_phi_base hT
  refine Summable.of_norm_bounded (g := fun n : ℤ × ℤ =>
    normInf ε * (if S.chamber n ∧ |S.rap n| < T then S.Qr n ^ (-3 : ℤ) else 0)) ?_ ?_
  · exact Summable.mul_left (normInf ε) hbase
  · intro n
    by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos hn]
      rw [Real.norm_eq_abs, abs_mul]
      have hQpos := S.Qr_pos hn.1
      have hQp : 0 < S.Qr n ^ (-3 : ℤ) := by
        rw [S.Qr_zpow_eq_inv_cube]; positivity
      have hεle := abs_le_normInf hε n
      rw [abs_of_pos hQp]
      exact mul_le_mul_of_nonneg_right hεle hQp.le
    · simp [hn]

lemma summable_axis {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => normInf ε * (m : ℝ) ^ (-6 : ℤ)) ?_ ?_
  · exact Summable.mul_left (normInf ε) summable_pow6
  · intro m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have hle := abs_le_normInf hε ((m : ℤ), 0)
    calc (m : ℝ) ^ (-6 : ℤ) * |ε ((m : ℤ), 0)|
        ≤ (m : ℝ) ^ (-6 : ℤ) * normInf ε :=
          mul_le_mul_of_nonneg_left hle (pow6_term_nonneg m)
      _ = normInf ε * (m : ℝ) ^ (-6 : ℤ) := by ring

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### The ladder sums `g_O`, `c_O`, `G_ε`, `Σ_ε` and `Φ` -/

noncomputable def aEta : ℝ := 2 * Z6 * S.W / S.Delta

lemma aEta_pos : 0 < S.aEta := by
  unfold aEta
  have hW := S.W_pos
  have hZ := Z6_pos
  have hD := S.Delta_pos
  positivity

noncomputable def g (ε : ℤ × ℤ → ℝ) (d : ℤ × ℤ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
    (ε (scale (m : ℤ) (S.Mpow k d)) +
      ε (scale (m : ℤ) (sig (S.Mpow k d))))

lemma summable_g_term {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (k : ℕ) :
    Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ =>
    (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ)) ?_ ?_
  · exact Summable.mul_left (2 * normInf ε) summable_pow6
  · intro m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have h1 := abs_le_normInf hε (scale (m : ℤ) (S.Mpow k d))
    have h2 := abs_le_normInf hε (scale (m : ℤ) (sig (S.Mpow k d)))
    have habs : |ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d)))| ≤ 2 * normInf ε := by
      calc |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))|
          ≤ |ε (scale (m : ℤ) (S.Mpow k d))| +
            |ε (scale (m : ℤ) (sig (S.Mpow k d)))| := abs_add_le _ _
        _ ≤ normInf ε + normInf ε := add_le_add h1 h2
        _ = 2 * normInf ε := by ring
    calc (m : ℝ) ^ (-6 : ℤ) *
          |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))|
        ≤ (m : ℝ) ^ (-6 : ℤ) * (2 * normInf ε) :=
          mul_le_mul_of_nonneg_left habs (pow6_term_nonneg m)
      _ = (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ) := by ring

lemma g_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (k : ℕ) :
    |S.g ε d k| ≤ 2 * Z6 * normInf ε := by
  unfold g
  have hsumm := S.summable_g_term hε d k
  have habs : Summable (fun m : ℕ => |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|) := hsumm.abs
  have hnorm : |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  have hterm : ∀ m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|
      ≤ (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ) := by
    intro m
    rw [abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have h1 := abs_le_normInf hε (scale (m : ℤ) (S.Mpow k d))
    have h2 := abs_le_normInf hε (scale (m : ℤ) (sig (S.Mpow k d)))
    have habs2 : |ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d)))| ≤ 2 * normInf ε := by
      calc |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))|
          ≤ |ε (scale (m : ℤ) (S.Mpow k d))| +
            |ε (scale (m : ℤ) (sig (S.Mpow k d)))| := abs_add_le _ _
        _ ≤ normInf ε + normInf ε := add_le_add h1 h2
        _ = 2 * normInf ε := by ring
    calc (m : ℝ) ^ (-6 : ℤ) *
          |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))| 
        ≤ (m : ℝ) ^ (-6 : ℤ) * (2 * normInf ε) :=
          mul_le_mul_of_nonneg_left habs2 (pow6_term_nonneg m)
      _ = (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ) := by ring
  have hsum_le : (∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|)
      ≤ (∑' m : ℕ, (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ)) :=
    Summable.tsum_le_tsum hterm habs (Summable.mul_left (2 * normInf ε) summable_pow6)
  have hval : (∑' m : ℕ, (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ)) =
      (2 * normInf ε) * Z6 := by
    rw [tsum_mul_left]
    rfl
  calc |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
        (ε (scale (m : ℤ) (S.Mpow k d)) +
          ε (scale (m : ℤ) (sig (S.Mpow k d))))|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
        (ε (scale (m : ℤ) (S.Mpow k d)) +
          ε (scale (m : ℤ) (sig (S.Mpow k d))))| := hnorm
    _ ≤ (2 * normInf ε) * Z6 := by rw [← hval]; exact hsum_le
    _ = 2 * Z6 * normInf ε := by ring

noncomputable def c (ε : ℤ × ℤ → ℝ) (d : ℤ × ℤ) (K : ℕ) : ℝ :=
  ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, S.g ε d k

lemma c_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (K : ℕ) :
    |S.c ε d K| ≤ 2 * Z6 * normInf ε := by
  let B := 2 * Z6 * normInf ε
  have hB_nonneg : 0 ≤ B := by
    have := normInf_nonneg hε
    have hZ := Z6_pos
    positivity
  have hgB : ∀ k : ℕ, |S.g ε d k| ≤ B := fun k => S.g_bound hε d k
  have hsum_abs : |∑ k ∈ Finset.range K, S.g ε d k| ≤ (K : ℝ) * B := by
    calc |∑ k ∈ Finset.range K, S.g ε d k|
        ≤ ∑ k ∈ Finset.range K, |S.g ε d k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, B := Finset.sum_le_sum (fun k _ => hgB k)
      _ = (K : ℝ) * B := by simp
  by_cases hK : K = 0
  · subst hK
    unfold c
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, abs_zero]
    exact hB_nonneg
  · have hKpos : (0 : ℝ) < (K : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hK
    unfold c
    rw [abs_mul, abs_inv, abs_of_nonneg hKpos.le]
    calc ((K : ℝ)⁻¹) * |∑ k ∈ Finset.range K, S.g ε d k|
        ≤ ((K : ℝ)⁻¹) * ((K : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = B := by field_simp [ne_of_gt hKpos]

/-- The shell sum `G_ε(k) = Σ_O w_O g_O(k)`. -/
noncomputable def G (ε : ℤ × ℤ → ℝ) (k : ℕ) : ℝ :=
  ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.g ε d.1 k

lemma summable_G_term {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    Summable (fun d : {d : ℤ × ℤ // S.Reduced d} => S.w d.1 * S.g ε d.1 k) := by
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by
    have := normInf_nonneg hε; have := Z6_pos; positivity
  refine Summable.of_norm_bounded (g := fun d : {d : ℤ × ℤ // S.Reduced d} => B * S.w d.1) ?_ ?_
  · exact Summable.mul_left B S.summable_w
  · intro d
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hg := S.g_bound hε d.1 k
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.g ε d.1 k| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hg hw
      _ = B * S.w d.1 := by ring

lemma G_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    |S.G ε k| ≤ S.aEta * S.Delta * normInf ε := by
  unfold G
  have hsumm := S.summable_G_term hε k
  have habs := hsumm.abs
  have hnorm : |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.g ε d.1 k|
      ≤ ∑' d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.g ε d.1 k| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by have := normInf_nonneg hε; have := Z6_pos; positivity
  have hterm : ∀ d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.g ε d.1 k| ≤ B * S.w d.1 := by
    intro d
    rw [abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hg := S.g_bound hε d.1 k
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.g ε d.1 k| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hg hw
      _ = B * S.w d.1 := by ring
  have hsum_le := Summable.tsum_le_tsum hterm habs (Summable.mul_left B S.summable_w)
  have hval : (∑' d : {d : ℤ × ℤ // S.Reduced d}, B * S.w d.1) = B * S.W := by
    rw [tsum_mul_left]; rfl
  calc |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.g ε d.1 k|
      ≤ ∑' d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.g ε d.1 k| := hnorm
    _ ≤ B * S.W := by rw [← hval]; exact hsum_le
    _ = S.aEta * S.Delta * normInf ε := by
        unfold aEta
        unfold B
        field_simp [ne_of_gt S.Delta_pos]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The normalised ladder sum `Σ_ε(K) = Δ⁻¹ Σ_O w_O c_O(K)`. -/
noncomputable def SigmaEps (ε : ℤ × ℤ → ℝ) (K : ℕ) : ℝ :=
  S.Delta⁻¹ * ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K

lemma summable_sigma_term {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (K : ℕ) :
    Summable (fun d : {d : ℤ × ℤ // S.Reduced d} => S.w d.1 * S.c ε d.1 K) := by
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by have := normInf_nonneg hε; have := Z6_pos; positivity
  refine Summable.of_norm_bounded (g := fun d : {d : ℤ × ℤ // S.Reduced d} => B * S.w d.1) ?_ ?_
  · exact Summable.mul_left B S.summable_w
  · intro d
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hc := S.c_bound hε d.1 K
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.c ε d.1 K| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hc hw
      _ = B * S.w d.1 := by ring

lemma SigmaEps_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (K : ℕ) :
    |S.SigmaEps ε K| ≤ S.aEta * normInf ε := by
  unfold SigmaEps
  have hsumm := S.summable_sigma_term hε K
  have habs := hsumm.abs
  have hnorm : |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K|
      ≤ ∑' d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.c ε d.1 K| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by have := normInf_nonneg hε; have := Z6_pos; positivity
  have hterm : ∀ d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.c ε d.1 K| ≤ B * S.w d.1 := by
    intro d
    rw [abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hc := S.c_bound hε d.1 K
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.c ε d.1 K| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hc hw
      _ = B * S.w d.1 := by ring
  have hsum_le := Summable.tsum_le_tsum hterm habs (Summable.mul_left B S.summable_w)
  have hval : (∑' d : {d : ℤ × ℤ // S.Reduced d}, B * S.w d.1) = B * S.W := by
    rw [tsum_mul_left]; rfl
  have hDelta_inv : 0 ≤ S.Delta⁻¹ := inv_nonneg.mpr S.Delta_pos.le
  calc |S.Delta⁻¹ * ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K|
      = S.Delta⁻¹ * |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K| := by
        rw [abs_mul, abs_of_nonneg hDelta_inv]
    _ ≤ S.Delta⁻¹ * (B * S.W) := mul_le_mul_of_nonneg_left
        (le_trans hnorm (by rw [← hval]; exact hsum_le)) hDelta_inv
    _ = S.aEta * normInf ε := by
        unfold aEta B
        field_simp [ne_of_gt S.Delta_pos]

/-- The twisted staircase sum `Φ_C(T;ε)`. -/
noncomputable def Phi (T : ℝ) (ε : ℤ × ℤ → ℝ) : ℝ :=
  ∑' n : ℤ × ℤ,
    if S.chamber n ∧ |S.rap n| < T then ε n * S.Qr n ^ (-3 : ℤ) else 0

/-- The axis contribution `A_ε = Σ_{n₄≥1} ε(n₄,0) n₄⁻⁶`. -/
noncomputable def axis (ε : ℤ × ℤ → ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)

lemma axis_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    |axis ε| ≤ Z6 * normInf ε := by
  unfold axis
  have hsumm := summable_axis hε
  have habs := hsumm.abs
  have hnorm : |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  have hterm : ∀ m : ℕ, |(m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)|
      ≤ normInf ε * (m : ℝ) ^ (-6 : ℤ) := by
    intro m
    rw [abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have hle := abs_le_normInf hε ((m : ℤ), 0)
    calc (m : ℝ) ^ (-6 : ℤ) * |ε ((m : ℤ), 0)|
        ≤ (m : ℝ) ^ (-6 : ℤ) * normInf ε :=
          mul_le_mul_of_nonneg_left hle (pow6_term_nonneg m)
      _ = normInf ε * (m : ℝ) ^ (-6 : ℤ) := by ring
  have hsum_le := Summable.tsum_le_tsum hterm habs (Summable.mul_left (normInf ε) summable_pow6)
  have hval : (∑' m : ℕ, normInf ε * (m : ℝ) ^ (-6 : ℤ)) = normInf ε * Z6 := by
    rw [tsum_mul_left]; rfl
  calc |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)| := hnorm
    _ ≤ normInf ε * Z6 := by rw [← hval]; exact hsum_le
    _ = Z6 * normInf ε := by ring

end Setup
end TwistedOpen3

namespace TwistedOpen3

lemma summable_mul_prod_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))]
  constructor
  · intro a
    exact Summable.mul_left (f a) hg
  · have hts : ∀ a : α, (∑' b : β, f a * g b) = f a * (∑' b : β, g b) :=
      fun a => tsum_mul_left
    simp_rw [hts]
    exact Summable.mul_right (∑' b : β, g b) hf

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma g_eq_shift {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (k : ℕ) :
    S.g ε d k = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-6 : ℤ) *
      (ε (scale ((n : ℤ) + 1) (S.Mpow k d)) +
        ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d)))) := by
  unfold g
  have h := Summable.tsum_eq_zero_add (S.summable_g_term hε d k)
  have hw0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) = 0 := by norm_num
  rw [hw0, zero_mul, zero_add] at h
  rw [h]
  congr 1
  funext n
  have hcast1 : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by omega
  have hcast2 : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2]

lemma shell_sum_eq_G {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    (∑' n : {n : ℤ × ℤ // n ∈ S.Ek k}, ε n.1 * S.w n.1) = S.G ε k := by
  let R := {d : ℤ × ℤ // S.Reduced d}
  let F : S.ShellIdx k → ℝ := fun p =>
    ε (S.shellMap k p) * (((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1)
  have hw : Summable (fun p : S.ShellIdx k =>
      ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1) := by
    refine (S.summable_shell_weight_index k).congr (fun p => ?_)
    exact S.w_shellMap' k p
  have hF : Summable F := by
    refine Summable.of_norm_bounded (g := fun p : S.ShellIdx k =>
      normInf ε * (((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1)) ?_ ?_
    · exact Summable.mul_left (normInf ε) hw
    · intro p
      rw [Real.norm_eq_abs]
      dsimp [F]
      rw [abs_mul]
      have hnonneg : 0 ≤ (((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1.1 := by
        apply mul_nonneg
        · rw [zpow_neg]; positivity
        · exact S.w_nonneg p.2.1
      rw [abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_right (abs_le_normInf hε _) hnonneg
  -- rewrite LHS through the shell equivalence
  rw [← (S.shellEquiv k).tsum_eq (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} =>
    ε n.1 * S.w n.1)]
  have hstep : (fun p : S.ShellIdx k =>
      ε ((S.shellEquiv k p).1) * S.w ((S.shellEquiv k p).1)) = F := by
    funext p
    have hval : ((S.shellEquiv k p).1) = S.shellMap k p := rfl
    dsimp [F]
    rw [hval, S.w_shellMap' k p]
  rw [hstep]
  rw [Summable.tsum_prod hF]
  have hinner : ∀ n : ℕ, (∑' q : R × Bool, F (n, q)) =
      ∑' d : R, (((n : ℝ) + 1) ^ (-6 : ℤ) * S.w d.1) *
        (ε (scale ((n : ℤ) + 1) (S.Mpow k d.1)) +
          ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d.1)))) := by
    intro n
    have hq := hF.prod_factor n
    rw [Summable.tsum_prod hq]
    apply tsum_congr
    intro d
    rw [tsum_bool]
    dsimp [F, shellMap]
    push_cast
    ring
  rw [tsum_congr hinner]
  -- define H and prove summability
  let H : ℕ → R → ℝ := fun n d =>
    (((n : ℝ) + 1) ^ (-6 : ℤ) * S.w d.1) *
      (ε (scale ((n : ℤ) + 1) (S.Mpow k d.1)) +
        ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d.1))))
  have hH : Summable (Function.uncurry H) := by
    have hprod : Summable (fun p : ℕ × R =>
        (((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) := by
      refine summable_mul_prod_nonneg summable_mterm S.summable_w ?_ ?_
      · intro n; rw [zpow_neg]; positivity
      · intro d; exact S.w_nonneg d
    have hnonneg_prod : ∀ p : ℕ × R,
        0 ≤ ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) := by
      intro p
      apply mul_nonneg
      · rw [zpow_neg]; positivity
      · exact S.w_nonneg p.2
    refine Summable.of_norm_bounded (g := fun p : ℕ × R =>
      (2 * normInf ε) * ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1)) ?_ ?_
    · exact Summable.mul_left (2 * normInf ε) hprod
    · intro p
      rw [Real.norm_eq_abs]
      dsimp [Function.uncurry, H]
      rw [abs_mul, abs_of_nonneg (hnonneg_prod p)]
      have h1 := abs_le_normInf hε (scale (((p.1 : ℤ) + 1)) (S.Mpow k p.2.1))
      have h2 := abs_le_normInf hε (scale (((p.1 : ℤ) + 1)) (sig (S.Mpow k p.2.1)))
      have habs : |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1)) +
          ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))| ≤ 2 * normInf ε := by
        calc |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1)) +
              ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))|
            ≤ |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1))| +
              |ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))| := abs_add_le _ _
          _ ≤ normInf ε + normInf ε := add_le_add h1 h2
          _ = 2 * normInf ε := by ring
      calc ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) *
            |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1)) +
              ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))| 
          ≤ ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) * (2 * normInf ε) :=
            mul_le_mul_of_nonneg_left habs (hnonneg_prod p)
        _ = (2 * normInf ε) * ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) := by ring
  rw [← Summable.tsum_comm hH]
  have hgd : ∀ d : R, (∑' n : ℕ, H n d) = S.w d.1 * S.g ε d.1 k := by
    intro d
    rw [S.g_eq_shift hε d.1 k]
    have hfun : (fun n : ℕ => H n d) = fun n : ℕ =>
        S.w d.1 * (((n : ℝ) + 1) ^ (-6 : ℤ) *
          (ε (scale ((n : ℤ) + 1) (S.Mpow k d.1)) +
            ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d.1))))) := by
      funext n; dsimp [H]; ring
    rw [hfun, tsum_mul_left]
  simp_rw [hgd]
  rfl

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma w_eq_zpow (n : ℤ × ℤ) : S.w n = S.Qr n ^ (-3 : ℤ) := by
  unfold w
  simp [zpow_neg]

lemma w_nonneg_of_chamber {n : ℤ × ℤ} (hn : S.chamber n) : 0 ≤ S.w n := by
  unfold w
  have h := S.Qr_pos hn
  positivity

lemma rap_scale {m : ℤ} (hm : 0 < m) (n : ℤ × ℤ) :
    S.rap (scale m n) = S.rap n := by
  unfold rap scale
  push_cast
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have hratio : S.r * ((m : ℝ) * (n.2 : ℝ)) / ((m : ℝ) * (n.1 : ℝ)) =
      S.r * (n.2 : ℝ) / (n.1 : ℝ) := by
    by_cases h1 : (n.1 : ℝ) = 0
    · simp [h1]
    · field_simp [hmR, h1]
  rw [hratio]

lemma abs_rap_Ek {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) :
    ∃ d : ℤ × ℤ, S.Reduced d ∧ |S.rap n| = S.rap d + (k : ℝ) * S.Delta := by
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, hnd⟩ | ⟨m, hm, d, hd, hnd⟩
  · refine ⟨d, hd, ?_⟩
    rw [hnd, S.rap_scale hm (S.Mpow k d), S.rap_Mpow k (S.reduced_chamber hd)]
    have hpos : 0 < S.rap d + (k : ℝ) * S.Delta := by
      have h1 := S.reduced_rap_pos hd
      have h2 := S.Delta_pos
      positivity
    rw [abs_of_pos hpos]
  · refine ⟨d, hd, ?_⟩
    rw [hnd, S.rap_scale hm (sig (S.Mpow k d))]
    have hch := S.chamber_Mpow k (S.reduced_chamber hd)
    rw [S.rap_sig hch, S.rap_Mpow k (S.reduced_chamber hd)]
    have hpos : 0 < S.rap d + (k : ℝ) * S.Delta := by
      have h1 := S.reduced_rap_pos hd
      have h2 := S.Delta_pos
      positivity
    rw [abs_neg, abs_of_pos hpos]

lemma abs_rap_Ek_bounds {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) :
    (k : ℝ) * S.Delta < |S.rap n| ∧ |S.rap n| ≤ ((k : ℝ) + 1) * S.Delta := by
  obtain ⟨d, hd, heq⟩ := S.abs_rap_Ek hn
  rw [heq]
  have h1 := S.reduced_rap_pos hd
  have h2 := S.reduced_rap_le hd
  have hΔ := S.Delta_pos
  constructor <;> nlinarith

lemma summable_shell_eps_w {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    Summable (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => ε n.1 * S.w n.1) := by
  refine Summable.of_norm_bounded (g := fun n : {n : ℤ × ℤ // n ∈ S.Ek k} =>
    normInf ε * S.w n.1) ?_ ?_
  · exact Summable.mul_left (normInf ε) (S.summable_shell_w k)
  · intro n
    rw [Real.norm_eq_abs, abs_mul]
    have hwn : 0 ≤ S.w n.1 := S.w_nonneg_of_chamber (S.chamber_of_Ek n.2)
    rw [abs_of_nonneg hwn]
    exact mul_le_mul_of_nonneg_right (abs_le_normInf hε n.1) hwn

lemma summable_cut_w {T : ℝ} (hT : 0 < T) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    Summable (fun n : ℤ × ℤ =>
      if S.chamber n ∧ |S.rap n| < T then ε n * S.w n else 0) := by
  have h := S.summable_phi hT hε
  refine h.congr (fun n => ?_)
  by_cases hn : S.chamber n ∧ |S.rap n| < T
  · simp only [if_pos hn]
    rw [S.w_eq_zpow]
  · simp [hn]

end Setup
end TwistedOpen3

namespace TwistedOpen3

/-- The equivalence `ℕ ≃ {m : ℕ // 0 < m}`, `n ↦ n+1`. -/
def natSuccEquiv : ℕ ≃ {m : ℕ // 0 < m} where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun m := m.1 - 1
  left_inv n := by simp
  right_inv m := by
    apply Subtype.ext
    have h1 : 1 ≤ m.1 := m.2
    exact Nat.sub_add_cancel h1

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The axis contribution written as a sum over `ℤ²`. -/
noncomputable def axisTerm (ε : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  if S.chamber n ∧ n.2 = 0 then ε n * S.Qr n ^ (-3 : ℤ) else 0

noncomputable def axisEquiv :
    {m : ℕ // 0 < m} ≃ {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} where
  toFun m := ⟨((m.1 : ℤ), 0), by
    constructor
    · unfold chamber
      simp only [Int.cast_zero, abs_zero, mul_zero]
      exact_mod_cast m.2
    · rfl⟩
  invFun n := ⟨n.1.1.toNat, by
    have hpos : (0 : ℝ) < (n.1.1 : ℝ) := S.chamber_n4_pos n.2.1
    have hZ : (0 : ℤ) < n.1.1 := by exact_mod_cast hpos
    omega⟩
  left_inv m := by
    apply Subtype.ext
    have hm : (0 : ℤ) < (m.1 : ℤ) := by exact_mod_cast m.2
    simp only
    have h := Int.toNat_of_nonneg (a := (m.1 : ℤ)) hm.le
    omega
  right_inv n := by
    apply Subtype.ext
    have hpos : (0 : ℤ) < n.1.1 := by
      have := S.chamber_n4_pos n.2.1
      exact_mod_cast this
    ext
    · simp only
      exact Int.toNat_of_nonneg hpos.le
    · simp only
      exact n.2.2.symm

lemma axisTerm_eq_indicator (ε : ℤ × ℤ → ℝ) :
    S.axisTerm ε = ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0}.indicator
      (fun n => ε n * S.Qr n ^ (-3 : ℤ))) := by
  funext n
  unfold axisTerm
  by_cases hn : S.chamber n ∧ n.2 = 0
  · have hmem : n ∈ ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0} : Set (ℤ × ℤ)) := hn
    simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
  · have hnot : n ∉ ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0} : Set (ℤ × ℤ)) := hn
    simp only [Set.indicator_apply, if_neg hn, if_neg hnot]

lemma axisEquiv_term (ε : ℤ × ℤ → ℝ) (m : {m : ℕ // 0 < m}) :
    ε ((S.axisEquiv m).1) * S.Qr ((S.axisEquiv m).1) ^ (-3 : ℤ) =
      (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0)) := by
  have hval : (S.axisEquiv m).1 = ((m.1 : ℤ), 0) := rfl
  rw [hval]
  have hQ : S.Qr (((m.1 : ℤ)), 0) = (m.1 : ℝ) ^ 2 := by
    unfold Qr
    push_cast
    ring
  have hQz : S.Qr (((m.1 : ℤ)), 0) = (m.1 : ℝ) ^ (2 : ℤ) := by
    rw [hQ]
    exact (zpow_natCast (m.1 : ℝ) 2).symm
  rw [hQz, ← zpow_mul]
  norm_num
  ring

lemma axis_eq_tsum_axisTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    (∑' n : ℤ × ℤ, S.axisTerm ε n) = axis ε := by
  have hind : S.axisTerm ε = ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0}.indicator
      (fun n => ε n * S.Qr n ^ (-3 : ℤ))) := S.axisTerm_eq_indicator ε
  rw [hind, ← tsum_subtype ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0} : Set (ℤ × ℤ))
    (fun n => ε n * S.Qr n ^ (-3 : ℤ))]
  change (∑' x : {x : ℤ × ℤ // S.chamber x ∧ x.2 = 0},
    ε x.1 * S.Qr x.1 ^ (-3 : ℤ)) = axis ε
  rw [← (S.axisEquiv).tsum_eq
    (fun x : {x : ℤ × ℤ // S.chamber x ∧ x.2 = 0} => ε x.1 * S.Qr x.1 ^ (-3 : ℤ))]
  rw [tsum_congr (fun m : {m : ℕ // 0 < m} => S.axisEquiv_term ε m)]
  rw [← (natSuccEquiv).tsum_eq (fun m : {m : ℕ // 0 < m} =>
    (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0)))]
  have h := Summable.tsum_eq_zero_add (summable_axis hε)
  have h0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) * ε (((0 : ℕ) : ℤ), 0) = 0 := by
    norm_num
  rw [h0, zero_add] at h
  have hcongr : (fun n : ℕ => (((natSuccEquiv n).1 : ℝ) ^ (-6 : ℤ)) *
      ε (((natSuccEquiv n).1 : ℤ), 0)) =
      fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
        ε ((((n + 1 : ℕ)) : ℤ), 0) := by
    funext n; rfl
  rw [hcongr]
  exact h.symm

lemma summable_axisTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    Summable (S.axisTerm ε) := by
  have hg := summable_axis hε
  have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      ε ((((n + 1 : ℕ)) : ℤ), 0)) :=
    Summable.comp_injective (f := fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) * ε (((m : ℤ)), 0))
      hg (by intro a b hab; exact Nat.succ.inj hab)
  have hpos : Summable (fun m : {m : ℕ // 0 < m} =>
      (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0))) := by
    have hcomp : Summable ((fun m : {m : ℕ // 0 < m} =>
        (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0))) ∘ natSuccEquiv) := by
      refine hshift.congr (fun n => ?_)
      simp [Function.comp, natSuccEquiv]
    exact (Equiv.summable_iff (f := fun m : {m : ℕ // 0 < m} =>
      (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0))) (natSuccEquiv)).mp hcomp
  have hsub : Summable (fun n : {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} =>
      ε n.1 * S.Qr n.1 ^ (-3 : ℤ)) := by
    have hcomp : Summable ((fun n : {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} =>
        ε n.1 * S.Qr n.1 ^ (-3 : ℤ)) ∘ S.axisEquiv) := by
      refine hpos.congr (fun m => ?_)
      exact (S.axisEquiv_term ε m).symm
    exact (Equiv.summable_iff (f := fun n : {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} =>
      ε n.1 * S.Qr n.1 ^ (-3 : ℤ)) (S.axisEquiv)).mp hcomp
  have hind := (summable_subtype_iff_indicator (f := fun n : ℤ × ℤ => ε n * S.Qr n ^ (-3 : ℤ))
    (s := {n : ℤ × ℤ | S.chamber n ∧ n.2 = 0})).mp hsub
  exact hind.congr (fun n => by
    rw [← S.axisTerm_eq_indicator ε])

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

noncomputable def shellTerm (ε : ℤ × ℤ → ℝ) (k : ℕ) (n : ℤ × ℤ) : ℝ :=
  if n ∈ S.Ek k then ε n * S.w n else 0

lemma summable_shellTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    Summable (S.shellTerm ε k) := by
  have hsub := S.summable_shell_eps_w hε k
  have hind := (summable_subtype_iff_indicator
    (f := fun n : ℤ × ℤ => ε n * S.w n) (s := {n : ℤ × ℤ | n ∈ S.Ek k})).mp ?_
  · refine hind.congr (fun n => ?_)
    unfold shellTerm
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  · exact hsub

lemma tsum_shellTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    (∑' n : ℤ × ℤ, S.shellTerm ε k n) = S.G ε k := by
  have hind : S.shellTerm ε k = ({n : ℤ × ℤ | n ∈ S.Ek k}.indicator
      (fun n => ε n * S.w n)) := by
    funext n
    unfold shellTerm
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  rw [hind, ← tsum_subtype ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ))
    (fun n => ε n * S.w n)]
  exact S.shell_sum_eq_G hε k

/-- `N = ⌊T/Δ⌋` (as a natural number). -/
noncomputable def Nshell (T : ℝ) : ℕ := (Int.floor (T / S.Delta)).toNat

lemma Nshell_spec {T : ℝ} (hT : 0 < T) :
    (S.Nshell T : ℝ) * S.Delta ≤ T ∧
      T < ((S.Nshell T : ℝ) + 1) * S.Delta := by
  let q := T / S.Delta
  have hq : 0 ≤ q := by
    unfold q
    exact div_nonneg hT.le S.Delta_pos.le
  have hfl : 0 ≤ Int.floor q := Int.floor_nonneg.mpr hq
  have hcast : ((S.Nshell T : ℕ) : ℤ) = Int.floor q := by
    unfold Nshell
    exact Int.toNat_of_nonneg hfl
  have hcastR : (S.Nshell T : ℝ) = (Int.floor q : ℝ) := by
    rw [← hcast]
    push_cast
    ring
  have hqmul : q * S.Delta = T := by
    unfold q
    field_simp [ne_of_gt S.Delta_pos]
  constructor
  · have h := mul_le_mul_of_nonneg_right (Int.floor_le q) S.Delta_pos.le
    rw [hqmul, ← hcastR] at h
    exact h
  · have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one q) S.Delta_pos
    rw [hqmul, ← hcastR] at h
    exact h

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

noncomputable def cutTerm (ε : ℤ × ℤ → ℝ) (T : ℝ) (n : ℤ × ℤ) : ℝ :=
  if S.chamber n ∧ |S.rap n| < T then ε n * S.w n else 0

lemma Phi_eq_tsum_cut (T : ℝ) (ε : ℤ × ℤ → ℝ) :
    S.Phi T ε = ∑' n : ℤ × ℤ, S.cutTerm ε T n := by
  unfold Phi cutTerm
  apply tsum_congr
  intro n
  by_cases hn : S.chamber n ∧ |S.rap n| < T
  · simp only [if_pos hn]
    rw [S.w_eq_zpow]
  · simp [hn]

lemma summable_shellW (k : ℕ) :
    Summable (fun n : ℤ × ℤ => if n ∈ S.Ek k then S.w n else 0) := by
  have hsub := (summable_subtype_iff_indicator
    (f := fun n : ℤ × ℤ => S.w n) (s := {n : ℤ × ℤ | n ∈ S.Ek k})).mp ?_
  · refine hsub.congr (fun n => ?_)
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  · have h := S.summable_shell_w k
    exact h

lemma tsum_shellW (k : ℕ) :
    (∑' n : ℤ × ℤ, (if n ∈ S.Ek k then S.w n else 0)) = S.shellMass k := by
  have hind : (fun n : ℤ × ℤ => if n ∈ S.Ek k then S.w n else 0) =
      ({n : ℤ × ℤ | n ∈ S.Ek k}.indicator (fun n => S.w n)) := by
    funext n
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  rw [hind, ← tsum_subtype ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ))
    (fun n => S.w n)]
  rfl

lemma shell_diff_pointwise_lt {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ}
    (hT : 0 < T) {N : ℕ} (hlo : (N : ℝ) * S.Delta < T)
    (hhi : T < ((N : ℝ) + 1) * S.Delta) (n : ℤ × ℤ) :
    |S.cutTerm ε T n - S.axisTerm ε n -
        ∑ k ∈ Finset.range N, S.shellTerm ε k n|
      ≤ normInf ε * (if n ∈ S.Ek N then S.w n else 0) := by
  by_cases hnch : S.chamber n
  · by_cases hn0 : n.2 = 0
    · have hrap0 : S.rap n = 0 := by
        unfold rap
        rw [hn0]
        simp
      have hcut : S.cutTerm ε T n = ε n * S.w n := by
        unfold cutTerm
        rw [if_pos ⟨hnch, by rw [hrap0, abs_zero]; exact hT⟩]
      have haxis : S.axisTerm ε n = ε n * S.w n := by
        unfold axisTerm
        rw [if_pos ⟨hnch, hn0⟩, S.w_eq_zpow]
      have hshell0 : ∀ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
        intro k hk
        unfold shellTerm
        have hnot : n ∉ S.Ek k := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
        rw [if_neg hnot]
      have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
        Finset.sum_eq_zero hshell0
      have hind0 : n ∉ S.Ek N := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
      rw [hcut, haxis, hsum0, if_neg hind0]
      simp
    · obtain ⟨k0, hk0, huniq⟩ := S.mem_Ek_unique hnch hn0
      have hshellk : ∀ k : ℕ, S.shellTerm ε k n =
          if k = k0 then ε n * S.w n else 0 := by
        intro k
        unfold shellTerm
        by_cases h : k = k0
        · subst h
          rw [if_pos hk0, if_pos rfl]
        · have hnot : n ∉ S.Ek k := fun hmem => h (huniq k hmem)
          rw [if_neg hnot, if_neg h]
      have hsum : ∑ k ∈ Finset.range N, S.shellTerm ε k n =
          if k0 < N then ε n * S.w n else 0 := by
        by_cases hkN : k0 < N
        · rw [if_pos hkN]
          have hmem := Finset.mem_range.mpr hkN
          rw [Finset.sum_eq_single k0]
          · simp [hshellk k0]
          · intro k hk hne
            rw [hshellk k, if_neg hne]
          · intro hnot
            exact absurd hmem hnot
        · rw [if_neg hkN]
          refine Finset.sum_eq_zero (fun k hk => ?_)
          have hkne : k ≠ k0 := by
            intro h; subst h; exact hkN (Finset.mem_range.mp hk)
          rw [hshellk k, if_neg hkne]
      have haxis0 : S.axisTerm ε n = 0 := by
        unfold axisTerm
        rw [if_neg]
        intro h
        exact hn0 h.2
      have hcutdef : S.cutTerm ε T n = if |S.rap n| < T then ε n * S.w n else 0 := by
        unfold cutTerm
        by_cases h : |S.rap n| < T <;> simp [hnch, h]
      by_cases hlt : k0 < N
      · have hcut1 : S.cutTerm ε T n = ε n * S.w n := by
          rw [hcutdef, if_pos]
          have hb := S.abs_rap_Ek_bounds hk0
          have hk1 : (k0 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have hΔ := S.Delta_pos
          have hle : |S.rap n| ≤ (N : ℝ) * S.Delta := by
            calc |S.rap n| ≤ ((k0 : ℝ) + 1) * S.Delta := hb.2
              _ ≤ (N : ℝ) * S.Delta := mul_le_mul_of_nonneg_right hk1 hΔ.le
          linarith
        have hsum1 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = ε n * S.w n := by
          rw [hsum, if_pos hlt]
        rw [hcut1, haxis0, hsum1]
        have hindN : n ∉ S.Ek N := by
          intro hmem
          have := huniq N hmem
          omega
        rw [if_neg hindN]
        ring_nf
        simp
      · by_cases hgt : N < k0
        · have hcut0 : S.cutTerm ε T n = 0 := by
            rw [hcutdef, if_neg]
            have hb := S.abs_rap_Ek_bounds hk0
            have hk1 : (N : ℝ) + 1 ≤ (k0 : ℝ) := by
              have : N + 1 ≤ k0 := Nat.succ_le_of_lt hgt
              exact_mod_cast this
            have hΔ := S.Delta_pos
            have hmul : ((N : ℝ) + 1) * S.Delta ≤ (k0 : ℝ) * S.Delta :=
              mul_le_mul_of_nonneg_right hk1 hΔ.le
            linarith [hb.1, hhi, hmul]
          have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
            rw [hsum, if_neg (by omega)]
          have hindN : n ∉ S.Ek N := by
            intro hmem
            have := huniq N hmem
            omega
          rw [hcut0, haxis0, hsum0, if_neg hindN]
          simp
        · have hk0N : k0 = N := by omega
          rw [hk0N] at hk0 hsum
          have hsumN : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
            rw [hsum, if_neg (lt_irrefl N)]
          rw [if_pos hk0, hsumN, haxis0, hcutdef]
          by_cases hcut : |S.rap n| < T
          · rw [if_pos hcut]
            have hwnn := S.w_nonneg_of_chamber hnch
            simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hwnn]
            exact mul_le_mul_of_nonneg_right (abs_le_normInf hε n) hwnn
          · rw [if_neg hcut]
            simp
            exact mul_nonneg (normInf_nonneg hε) (S.w_nonneg_of_chamber hnch)
  · have hcut0 : S.cutTerm ε T n = 0 := by
      unfold cutTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have haxis0 : S.axisTerm ε n = 0 := by
      unfold axisTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have hshell0 : ∀ k, S.shellTerm ε k n = 0 := by
      intro k
      unfold shellTerm
      have hnot : n ∉ S.Ek k := fun hmem => hnch (S.chamber_of_Ek hmem)
      rw [if_neg hnot]
    have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
      Finset.sum_eq_zero (fun k hk => hshell0 k)
    have hind0 : n ∉ S.Ek N := fun hmem => hnch (S.chamber_of_Ek hmem)
    rw [hcut0, haxis0, hsum0, if_neg hind0]
    simp

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma shell_diff_pointwise_eq {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ}
    {N : ℕ} (hNpos : 1 ≤ N) (hT : T = (N : ℝ) * S.Delta) (n : ℤ × ℤ) :
    |S.cutTerm ε T n - S.axisTerm ε n -
        ∑ k ∈ Finset.range N, S.shellTerm ε k n|
      ≤ normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
  by_cases hnch : S.chamber n
  · by_cases hn0 : n.2 = 0
    · have hrap0 : S.rap n = 0 := by
        unfold rap
        rw [hn0]
        simp
      have hTpos : 0 < T := by
        rw [hT]
        have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : N ≠ 0))
        exact mul_pos hN S.Delta_pos
      have hcut : S.cutTerm ε T n = ε n * S.w n := by
        unfold cutTerm
        rw [if_pos ⟨hnch, by rw [hrap0, abs_zero]; exact hTpos⟩]
      have haxis : S.axisTerm ε n = ε n * S.w n := by
        unfold axisTerm
        rw [if_pos ⟨hnch, hn0⟩, S.w_eq_zpow]
      have hshell0 : ∀ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
        intro k hk
        unfold shellTerm
        have hnot : n ∉ S.Ek k := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
        rw [if_neg hnot]
      have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
        Finset.sum_eq_zero hshell0
      have hind0 : n ∉ S.Ek (N - 1) := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
      rw [hcut, haxis, hsum0, if_neg hind0]
      simp
    · obtain ⟨k0, hk0, huniq⟩ := S.mem_Ek_unique hnch hn0
      have hshellk : ∀ k : ℕ, S.shellTerm ε k n =
          if k = k0 then ε n * S.w n else 0 := by
        intro k
        unfold shellTerm
        by_cases h : k = k0
        · subst h
          rw [if_pos hk0, if_pos rfl]
        · have hnot : n ∉ S.Ek k := fun hmem => h (huniq k hmem)
          rw [if_neg hnot, if_neg h]
      have hsum : ∑ k ∈ Finset.range N, S.shellTerm ε k n =
          if k0 < N then ε n * S.w n else 0 := by
        by_cases hkN : k0 < N
        · rw [if_pos hkN]
          have hmem := Finset.mem_range.mpr hkN
          rw [Finset.sum_eq_single k0]
          · simp [hshellk k0]
          · intro k hk hne
            rw [hshellk k, if_neg hne]
          · intro hnot
            exact absurd hmem hnot
        · rw [if_neg hkN]
          refine Finset.sum_eq_zero (fun k hk => ?_)
          have hkne : k ≠ k0 := by
            intro h; subst h; exact hkN (Finset.mem_range.mp hk)
          rw [hshellk k, if_neg hkne]
      have haxis0 : S.axisTerm ε n = 0 := by
        unfold axisTerm
        rw [if_neg]
        intro h
        exact hn0 h.2
      have hcutdef : S.cutTerm ε T n = if |S.rap n| < T then ε n * S.w n else 0 := by
        unfold cutTerm
        by_cases h : |S.rap n| < T <;> simp [hnch, h]
      by_cases hlt : k0 < N - 1
      · have hk0N : k0 < N := by omega
        have hcut1 : S.cutTerm ε T n = ε n * S.w n := by
          rw [hcutdef, if_pos]
          have hb := S.abs_rap_Ek_bounds hk0
          have hk1 : (k0 : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by
            have : k0 + 1 ≤ N - 1 := Nat.succ_le_of_lt hlt
            exact_mod_cast this
          have hΔ := S.Delta_pos
          have hle : |S.rap n| ≤ ((N - 1 : ℕ) : ℝ) * S.Delta := by
            calc |S.rap n| ≤ ((k0 : ℝ) + 1) * S.Delta := hb.2
              _ ≤ ((N - 1 : ℕ) : ℝ) * S.Delta := mul_le_mul_of_nonneg_right hk1 hΔ.le
          have hltT : ((N - 1 : ℕ) : ℝ) * S.Delta < T := by
            have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
              have : (N - 1) + 1 = N := Nat.sub_add_cancel hNpos
              exact_mod_cast this
            rw [hT]
            nlinarith
          linarith
        have hsum1 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = ε n * S.w n := by
          rw [hsum, if_pos hk0N]
        have hindN : n ∉ S.Ek (N - 1) := by
          intro hmem
          have := huniq (N - 1) hmem
          omega
        rw [hcut1, haxis0, hsum1, if_neg hindN]
        ring_nf
        simp
      · by_cases heq : k0 = N - 1
        · have hk0N : k0 < N := by omega
          have hsum1 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = ε n * S.w n := by
            rw [hsum, if_pos hk0N]
          have hind : n ∈ S.Ek (N - 1) := by rwa [← heq]
          rw [if_pos hind]
          have hwnn := S.w_nonneg_of_chamber hnch
          rw [hsum1, haxis0]
          by_cases hcut : |S.rap n| < T
          · have hdiff : S.cutTerm ε T n - 0 - ε n * S.w n = 0 := by
              rw [hcutdef, if_pos hcut]; ring
            rw [hdiff, abs_zero]
            exact mul_nonneg (normInf_nonneg hε) hwnn
          · have hdiff : S.cutTerm ε T n - 0 - ε n * S.w n = -(ε n * S.w n) := by
              rw [hcutdef, if_neg hcut]; ring
            rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hwnn]
            exact mul_le_mul_of_nonneg_right (abs_le_normInf hε n) hwnn
        · have hk0N : ¬ k0 < N := by omega
          have hcut0 : S.cutTerm ε T n = 0 := by
            rw [hcutdef, if_neg]
            have hb := S.abs_rap_Ek_bounds hk0
            have hk1 : (N : ℝ) ≤ (k0 : ℝ) := by
              have : N ≤ k0 := by omega
              exact_mod_cast this
            have hΔ := S.Delta_pos
            have hge : T ≤ (k0 : ℝ) * S.Delta := by
              rw [hT]
              exact mul_le_mul_of_nonneg_right hk1 hΔ.le
            linarith [hb.1, hge]
          have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
            rw [hsum, if_neg hk0N]
          have hindN : n ∉ S.Ek (N - 1) := by
            intro hmem
            have := huniq (N - 1) hmem
            omega
          rw [hcut0, haxis0, hsum0, if_neg hindN]
          simp
  · have hcut0 : S.cutTerm ε T n = 0 := by
      unfold cutTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have haxis0 : S.axisTerm ε n = 0 := by
      unfold axisTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have hshell0 : ∀ k, S.shellTerm ε k n = 0 := by
      intro k
      unfold shellTerm
      have hnot : n ∉ S.Ek k := fun hmem => hnch (S.chamber_of_Ek hmem)
      rw [if_neg hnot]
    have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
      Finset.sum_eq_zero (fun k hk => hshell0 k)
    have hind0 : n ∉ S.Ek (N - 1) := fun hmem => hnch (S.chamber_of_Ek hmem)
    rw [hcut0, haxis0, hsum0, if_neg hind0]
    simp

end Setup
end TwistedOpen3


/-! ===== merged from TwistedDefs.lean ===== -/


/-!
# Shared definitions for `results/tex/twisted-open.tex`

This file is the common base for the Lean formalisation of the note
*The twisted amplitude of the cone-restricted indefinite sum: the four open problems*
(`results/tex/twisted-open.tex`).  It contains definitions only (no theorem is claimed
here), so that the analytic theorems of the note can be stated against one fixed set of
symbols.

Conventions.  A lattice point is a pair `n : ℤ × ℤ`; `n.1 = n₄` and `n.2 = n₀` as in the
note, so the chamber is `n₄ > r |n₀|` and `Q_r(n) = n₄² − r² n₀²`.

Sections:

1. `TwistedOpen.Basic` — `Q`, `Chamber`, `vartheta`, `Phi`, `HasAmplitude`, `S`.
2. `TwistedOpen.Ladder` — the unit matrix `M`, its action, the mirror `σ`, the reduced
   directions, the ray sums `g_O`, the averages `c_O`, the weighted sum `Σ_ε` and `W`.
3. `TwistedOpen.DualTorus` — `χ_θ`, `F`, `H`, `U = Mᵀ`, `B_K`.
4. `TwistedOpen.PhiCase` — the norm form `N_R` at `φ`, its chamber and rapidity, the
   reduced directions, the norm-form staircase `Φ` and the character `χ₅`.
-/

open scoped BigOperators Topology goldenRatio Matrix
open Filter

namespace TwistedOpen

/-- A lattice point `n = (n₄, n₀)`. -/
abbrev Pt := ℤ × ℤ

/-- A real twist `ε : ℤ² → ℝ`. -/
abbrev Twist := Pt → ℝ

/-! ## 1. The form, the chamber, the rapidity and the staircase -/

/-- `Q_r(n) = n₄² − r² n₀²`. -/
noncomputable def Q (r : ℝ) (n : Pt) : ℝ :=
  (n.1 : ℝ) ^ 2 - r ^ 2 * (n.2 : ℝ) ^ 2

/-- The chamber `C = {n : n₄ > r |n₀|}`. -/
def Chamber (r : ℝ) (n : Pt) : Prop :=
  r * |(n.2 : ℝ)| < (n.1 : ℝ)

/-- The rapidity `ϑ(n) = artanh(r n₀ / n₄)` (meaningful on the chamber, where
`|r n₀ / n₄| < 1`). -/
noncomputable def vartheta (r : ℝ) (n : Pt) : ℝ :=
  Real.artanh (r * (n.2 : ℝ) / (n.1 : ℝ))

/-- Indicator form of the twisted chamber sum
`Φ_C(T; ε) = Σ_{n ∈ C, |ϑ(n)| < T} ε(n) Q_r(n)⁻³`. -/
noncomputable def Phi (r T : ℝ) (ε : Twist) : ℝ := by
  classical
  exact ∑' n : Pt,
    if Chamber r n ∧ |vartheta r n| < T then ε n * (Q r n)⁻¹ ^ 3 else 0

/-- Subtype form of the same sum over the truncated chamber. -/
noncomputable def PhiSub (r T : ℝ) (ε : Twist) : ℝ :=
  ∑' p : {n : Pt // Chamber r n ∧ |vartheta r n| < T}, ε p.1 * (Q r p.1)⁻¹ ^ 3

/-- `a_η(ε) = L`: the limit `Φ_C(T; ε)/T → L`. -/
noncomputable def HasAmplitude (r : ℝ) (ε : Twist) (L : ℝ) : Prop :=
  Tendsto (fun T : ℝ => Phi r T ε / T) atTop (𝓝 L)

/-- The convergence class `S = {ε ∈ ℓ^∞(ℤ²) : a_η(ε) exists}`.  Boundedness is not built
into the type of `ε` here; `BoundedTwist` records it separately. -/
def S (r : ℝ) : Set Twist :=
  {ε | ∃ L : ℝ, HasAmplitude r ε L}

/-- A bounded twist: `|ε(n)| ≤ C` for all `n`. -/
def BoundedTwist (ε : Twist) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Pt, |ε n| ≤ C

/-- The normalised staircase `Φ_C(T; ε)/T`. -/
noncomputable def normStair (r T : ℝ) (ε : Twist) : ℝ :=
  Phi r T ε / T

/-- The `limsup` of the normalised staircase `Φ_C(T; ε)/T` as `T → ∞`. -/
noncomputable def limsupStair (r : ℝ) (ε : Twist) : ℝ :=
  Filter.limsup (fun T : ℝ => normStair r T ε) atTop

/-- The `liminf` of the normalised staircase `Φ_C(T; ε)/T` as `T → ∞`. -/
noncomputable def liminfStair (r : ℝ) (ε : Twist) : ℝ :=
  Filter.liminf (fun T : ℝ => normStair r T ε) atTop

/-- A twist bounded by `C`. -/
def BoundedBy (C : ℝ) (ε : Twist) : Prop :=
  ∀ n : Pt, |ε n| ≤ C

/-! ## 2. The unit action, the ladders and the reduction -/

/-- The matrix `M = [[u, Dv], [v, u]]` of multiplication by `u + v√D` on `(n₄, n₀)`.
In the paper `D = r²`, `u + v√D` is the fundamental totally positive unit `ε_r`. -/
def unitMat (D u v : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![u, D * v; v, u]

/-- The action of `M` on `(n₄, n₀)`: `(n₄, n₀) ↦ (u n₄ + Dv n₀, v n₄ + u n₀)`. -/
def Mact (D u v : ℤ) (n : Pt) : Pt :=
  (u * n.1 + D * v * n.2, v * n.1 + u * n.2)

/-- The mirror `σ(n₄, n₀) = (n₄, −n₀)` of the `r = √D` case. -/
def sigma (n : Pt) : Pt :=
  (n.1, -n.2)

/-- Primitivity: `gcd(n₄, n₀) = 1`. -/
def Primitive (n : Pt) : Prop :=
  Nat.Coprime n.1.natAbs n.2.natAbs

/-- A primitive reduced direction at `r`, with unit step `Δ`:
`d₀ ≥ 1`, `n₄ > r n₀`, `gcd(d₄, d₀) = 1` and `0 < ϑ(d) ≤ Δ`. -/
def IsReduced (r Δ : ℝ) (d : Pt) : Prop :=
  1 ≤ d.2 ∧ r * (d.2 : ℝ) < (d.1 : ℝ) ∧ Primitive d ∧
    0 < vartheta r d ∧ vartheta r d ≤ Δ

/-- The reduced condition in the form of the note's Lemma 3.1 (`lem:f2`):
`gcd(d₄, d₀) = 1`, `d₀ ≥ 1`, `d₄ ≥ (u/v) d₀`. -/
def IsReducedUV (u v : ℤ) (d : Pt) : Prop :=
  1 ≤ d.2 ∧ (u : ℝ) * (d.2 : ℝ) ≤ (v : ℝ) * (d.1 : ℝ) ∧ Primitive d

/-- The diagonal `m`-ray of a direction `d`: `m d`, `m ≥ 1`. -/
def rayPoint (m : ℕ) (d : Pt) : Pt :=
  ((m : ℤ) * d.1, (m : ℤ) * d.2)

/-- The ray sum on the ladder through `d`:
`g_O(k) = Σ_{m ≥ 1} m⁻⁶ [ε(m M^k d_O) + ε(m σ M^k d_O)]`. -/
noncomputable def gO (M σ : Pt → Pt) (ε : Twist) (d : Pt) (k : ℕ) : ℝ :=
  ∑' m : ℕ,
    (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      (ε (rayPoint (m + 1) ((M^[k]) d)) +
        ε (rayPoint (m + 1) (σ ((M^[k]) d))))

/-- The Cesàro average `c_O(K) = K⁻¹ Σ_{k < K} g_O(k)`. -/
noncomputable def cO (M σ : Pt → Pt) (ε : Twist) (d : Pt) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, gO M σ ε d k

/-- The ladder weight `w_O = Q_r(d_O)⁻³`. -/
noncomputable def wO (r : ℝ) (d : Pt) : ℝ :=
  (Q r d)⁻¹ ^ 3

/-- The weighted ladder sum `Σ_ε(K) = Δ⁻¹ Σ_{O ∈ P} w_O c_O(K)` over a finite family `P`
of reduced directions (for the infinite family take the limit over finite subfamilies). -/
noncomputable def Sigma (r Δ : ℝ) (M σ : Pt → Pt) (P : Finset Pt) (ε : Twist) (K : ℕ) : ℝ :=
  Δ⁻¹ * ∑ d ∈ P, wO r d * cO M σ ε d K

/-- `W = Σ_{O ∈ P} w_O` for a finite family `P` of reduced directions. -/
noncomputable def Wsum (r : ℝ) (P : Finset Pt) : ℝ :=
  ∑ d ∈ P, wO r d

/-- The shell position `E_k`: the chamber points whose rapidity lies in
`(k Δ, (k+1) Δ]`-type shells (paper: `E_k = {m M^k d_O, m σ M^k d_O}`). -/
def shell (M σ : Pt → Pt) (P : Finset Pt) (k : ℕ) : Set Pt :=
  {n | ∃ d ∈ P, ∃ m : ℕ, 1 ≤ m ∧
    n = rayPoint m ((M^[k]) d) ∨ n = rayPoint m (σ ((M^[k]) d))}

/-- The shell sum `G_ε(k) = Σ_{n ∈ E_k} ε(n) Q_r(n)⁻³`. -/
noncomputable def Gshell (r : ℝ) (M σ : Pt → Pt) (P : Finset Pt) (ε : Twist) (k : ℕ) : ℝ :=
  ∑ d ∈ P, wO r d * gO M σ ε d k

/-! ## 3. The dual torus -/

/-- The complex character `χ_θ(n) = e(⟨θ, n⟩) = exp(2πi (θ₄ n₄ + θ₀ n₀))`, with
`θ ∈ ℝ²/ℤ²` represented by `(θ₄, θ₀) ∈ ℝ²`. -/
noncomputable def chi (θ : ℝ × ℝ) (n : Pt) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((θ.1 : ℂ) * (n.1 : ℂ) + (θ.2 : ℂ) * (n.2 : ℂ)))

/-- The real additive character `ε_θ = Re χ_θ`. -/
noncomputable def epsTheta (θ : ℝ × ℝ) (n : Pt) : ℝ :=
  (chi θ n).re

/-- The series `F(t) = Σ_{m ≥ 1} m⁻⁶ e(mt)`. -/
noncomputable def F (t : ℝ) : ℂ :=
  ∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℝ) * t))

/-- The function `H(x) = Σ_{O ∈ P} w_O F(⟨x, d_O⟩)` on the dual torus, for a finite
family `P` of directions. -/
noncomputable def H (r : ℝ) (P : Finset Pt) (x : ℝ × ℝ) : ℂ :=
  ∑ d ∈ P, (((wO r d : ℝ) : ℂ)) *
    F ((x.1 : ℝ) * (d.1 : ℝ) + (x.2 : ℝ) * (d.2 : ℝ))

/-- `U = Mᵀ = [[u, v], [Dv, u]]`. -/
def Umat (D u v : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (unitMat D u v)ᵀ

/-- The action of `U = Mᵀ` on `θ = (θ₄, θ₀)`: `U θ = (u θ₄ + v θ₀, Dv θ₄ + u θ₀)`. -/
def Uact (D u v : ℤ) (θ : ℝ × ℝ) : ℝ × ℝ :=
  (u * θ.1 + v * θ.2, D * v * θ.1 + u * θ.2)

/-- The mirror on the dual torus: `σ(θ₄, θ₀) = (θ₄, −θ₀)`. -/
def sigmaDual (θ : ℝ × ℝ) : ℝ × ℝ :=
  (θ.1, -θ.2)

/-- The Birkhoff sum `B_K(θ) = K⁻¹ Σ_{k < K} Re(H(U^k θ) + H(U^k σ θ))`. -/
noncomputable def BK (r : ℝ) (P : Finset Pt) (D u v : ℤ) (θ : ℝ × ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
    ((H r P ((Uact D u v)^[k] θ)).re +
      (H r P (sigmaDual ((Uact D u v)^[k] θ))).re)

/-- A set of admissible exponents, such as the divergence set `D` of Theorem 5.7(iv):
`limsup B_K ≥ H(0)` and `liminf B_K ≤ 0`.  Stated as a predicate on `θ` and `B`. -/
def IsDivergentPoint (H0 : ℝ) (B : ℕ → ℝ) : Prop :=
  H0 ≤ Filter.limsup B Filter.atTop ∧ Filter.liminf B Filter.atTop ≤ 0

/-! ## 4. The norm form at `φ` -/

/-- The norm form of the maximal order `ℤ[φ]`:
`N_R(n) = N(n₄ + φ n₀) = n₄² + n₄ n₀ − n₀²`. -/
def NR (n : Pt) : ℤ :=
  n.1 ^ 2 + n.1 * n.2 - n.2 ^ 2

/-- The multiplication-by-`φ²` map `M = [[1,1],[1,2]]` on `(n₄, n₀)` (so that
`N_R(M n) = N_R(n)`). -/
def Mphi (n : Pt) : Pt :=
  (n.1 + n.2, n.1 + 2 * n.2)

/-- The conjugate `φ' = (1 − √5)/2 = 1 − φ`. -/
noncomputable def phiConj : ℝ :=
  1 - φ

/-- The rapidity at `φ`: `ϑ(n) = ½ log((n₄ + φ n₀)/(n₄ + φ' n₀))`. -/
noncomputable def phiRap (n : Pt) : ℝ :=
  Real.log (((n.1 : ℝ) + φ * (n.2 : ℝ)) /
    ((n.1 : ℝ) + phiConj * (n.2 : ℝ))) / 2

/-- The chamber at `φ`: `N_R > 0` and `ϑ > 0`. -/
def PhiChamber (n : Pt) : Prop :=
  0 < NR n ∧ 0 < phiRap n

/-- A primitive reduced direction at `φ` in the sense of Theorem 7.1 (`thm:phi1`):
`N_R > 0`, `0 < d₀ ≤ d₄`, and `d` primitive. -/
def IsReducedPhi (d : Pt) : Prop :=
  0 < NR d ∧ 0 < d.2 ∧ d.2 ≤ d.1 ∧ Primitive d

/-- The mirror at `φ`: `n ↦ −n`. -/
def negPt (n : Pt) : Pt :=
  (-n.1, -n.2)

/-- The norm-form chamber sum at `φ`:
`Φ(T; ε) = Σ_{n : N_R(n) > 0, |ϑ(n)| < T} ε(n) N_R(n)⁻³` (with `N_R > 0` and `ϑ > 0` on
one half, the mirror giving the other half). -/
noncomputable def PhiNorm (T : ℝ) (ε : Pt → ℝ) : ℝ := by
  classical
  exact ∑' n : Pt,
    if 0 < NR n ∧ |phiRap n| < T then ε n * ((NR n : ℝ)⁻¹) ^ 3 else 0

/-- The quadratic character `χ₅` of conductor `5` on `ℕ`. -/
def chi5 (n : ℕ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1
  else if n % 5 = 2 ∨ n % 5 = 3 then -1
  else 0

/-- The untwisted amplitude at `φ` as the constant of Theorem 7.2 (`thm:phi2`), kept as a
named real number: `ζ(3) L(3, χ₅) / log φ`.  The `L`-value is the `LSeries` of `χ₅`. -/
noncomputable def aEtaPhi : ℝ :=
  (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re / Real.log φ

end TwistedOpen


/-! ===== merged from Base.lean ===== -/


set_option maxHeartbeats 3000000

open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

/-- A `PellData` (the `ℕ`-indexed setup of `TorusCore`) viewed as a `TwistedOpen3.Setup`. -/
def setupOfPell (P : PellData) : TwistedOpen3.Setup where
  D := (P.D : ℤ)
  hD := by exact_mod_cast P.D_gt_one
  hnsq := by
    intro h
    rcases h with ⟨z, hz⟩
    apply P.D_nonsquare
    refine ⟨z.natAbs, ?_⟩
    have h' := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul] using h'
  u := P.u
  v := P.v
  hu := P.u_pos
  hv := P.v_pos
  hpell := P.norm

lemma setup_r (P : PellData) : (setupOfPell P).r = P.r := by
  simp [setupOfPell, TwistedOpen3.Setup.r, PellData.r]

lemma setup_Delta (P : PellData) : (setupOfPell P).Delta = P.Delta := by
  have hr : (setupOfPell P).r = P.r := setup_r P
  simp only [TwistedOpen3.Setup.Delta, TwistedOpen3.Setup.epsr, PellData.Delta]
  change Real.log ((P.u : ℝ) + (setupOfPell P).r * (P.v : ℝ)) =
    Real.log ((P.u : ℝ) + (P.v : ℝ) * P.r)
  rw [hr]
  ring_nf

lemma setup_Qr (P : PellData) (n : ℤ × ℤ) :
    (setupOfPell P).Qr n = (n.1 : ℝ) ^ 2 - (P.D : ℝ) * (n.2 : ℝ) ^ 2 := by
  simp [TwistedOpen3.Setup.Qr, setup_r, P.r_sq]

lemma setup_chamber (P : PellData) (n : ℤ × ℤ) :
    (setupOfPell P).chamber n ↔ P.r * |(n.2 : ℝ)| < (n.1 : ℝ) := by
  simp [TwistedOpen3.Setup.chamber, setup_r]

lemma setup_rap (P : PellData) (n : ℤ × ℤ) :
    (setupOfPell P).rap n = Real.artanh (P.r * (n.2 : ℝ) / (n.1 : ℝ)) := by
  simp [TwistedOpen3.Setup.rap, setup_r]

end T7

namespace T7
open TwistedTorus TwistedOpen3

lemma int_gcd_nat_eq (a b : ℕ) : Int.gcd (a : ℤ) (b : ℤ) = Nat.gcd a b := by
  rw [Int.gcd_eq_natAbs]
  simp

lemma setup_chamber_of_uv (P : PellData) {d : ℤ × ℤ}
    (hb : 1 ≤ d.2) (huv : P.u * d.2 ≤ P.v * d.1) :
    (setupOfPell P).chamber d := by
  have hbR : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have huvR : (P.u : ℝ) * (d.2 : ℝ) ≤ (P.v : ℝ) * (d.1 : ℝ) := by exact_mod_cast huv
  have hrv : P.r * (P.v : ℝ) < (P.u : ℝ) := by
    have h := P.r_lt_c
    rw [PellData.c, lt_div_iff₀ P.v_real_pos] at h
    exact h
  have hv := P.v_real_pos
  have hu := P.u_real_pos
  have hstep : P.r * (P.v : ℝ) * (d.2 : ℝ) < (P.v : ℝ) * (d.1 : ℝ) := by
    calc P.r * (P.v : ℝ) * (d.2 : ℝ) < (P.u : ℝ) * (d.2 : ℝ) := by
          exact mul_lt_mul_of_pos_right hrv hbR
      _ ≤ (P.v : ℝ) * (d.1 : ℝ) := huvR
  have hd1 : 0 < (d.1 : ℝ) := by nlinarith
  have hlt : P.r * (d.2 : ℝ) < (d.1 : ℝ) := by nlinarith
  rw [setup_chamber]
  rw [abs_of_pos hbR]
  exact hlt

lemma setup_Reduced_natToInt_iff (P : PellData) (d : ℕ × ℕ) :
    (setupOfPell P).Reduced (natToInt d) ↔ P.Reduced d := by
  constructor
  · intro h
    have hp := h.1
    unfold primitive at hp
    have hg := int_gcd_nat_eq d.1 d.2
    simp only [natToInt] at hp
    rw [hg] at hp
    have hb_int : (1 : ℤ) ≤ (d.2 : ℤ) := (setupOfPell P).reduced_n0_ge_one h
    have hb : 1 ≤ d.2 := by exact_mod_cast hb_int
    have huv := (setupOfPell P).reduced_u_mul_le_v_mul h
    simp only [setupOfPell, natToInt] at huv
    exact ⟨hp, hb, huv⟩
  · intro h
    have hprim : primitive (natToInt d) := by
      unfold primitive
      simp only [natToInt]
      rw [int_gcd_nat_eq]
      exact h.1
    have hb : 1 ≤ (natToInt d).2 := by
      simp only [natToInt]
      exact_mod_cast h.2.1
    have huv : (setupOfPell P).u * (natToInt d).2 ≤ (setupOfPell P).v * (natToInt d).1 := by
      simp only [setupOfPell, natToInt]
      exact h.2.2
    have hrap := (setupOfPell P).lem_f2 (natToInt d) hprim hb huv
    refine ⟨hprim, ?_, hrap⟩
    exact setup_chamber_of_uv P hb huv

end T7

namespace T7
open TwistedTorus TwistedOpen3

lemma setup_w_eq (P : PellData) (d : ℕ × ℕ) :
    P.w d = (setupOfPell P).w (natToInt d) := by
  have hQ : P.Q d = (setupOfPell P).Qr (natToInt d) := by
    simp [PellData.Q, TwistedOpen3.Setup.Qr, natToInt, setup_r, P.r_sq]
  unfold PellData.w TwistedOpen3.Setup.w
  rw [hQ]
  simp [inv_pow]

lemma mmul_eq_Mact (P : PellData) (n : ℤ × ℤ) :
    Mmul P n = (setupOfPell P).Mact n := by
  simp only [TwistedTorus.Mmul, TwistedOpen3.Setup.Mact, setupOfPell]

lemma mmul_iter_eq (P : PellData) (k : ℕ) (n : ℤ × ℤ) :
    (Mmul P)^[k] n = (setupOfPell P).Mpow k n := by
  have hfun : Mmul P = (setupOfPell P).Mact := funext (mmul_eq_Mact P)
  unfold TwistedOpen3.Setup.Mpow
  rw [hfun]

lemma gReal_eq (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (k : ℕ) :
    gReal P ε d k = (setupOfPell P).g ε (natToInt d) k := by
  unfold TwistedTorus.gReal TwistedTorus.gTerm TwistedOpen3.Setup.g
  refine tsum_congr (fun m => ?_)
  simp only [TwistedTorus.fcoef, smulInt, scale, sigInt, sig,
    mmul_iter_eq P k (natToInt d)]

lemma cReal_eq (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (K : ℕ) :
    cReal P ε d K = (setupOfPell P).c ε (natToInt d) K := by
  unfold TwistedTorus.cReal TwistedOpen3.Setup.c
  congr 1

lemma natToInt_toNat {d : ℤ × ℤ} (h1 : 0 < d.1) (h2 : 0 < d.2) :
    natToInt (d.1.toNat, d.2.toNat) = d := by
  ext <;> simp [natToInt, Int.toNat_of_nonneg (le_of_lt h1), Int.toNat_of_nonneg (le_of_lt h2)]

def redEquiv (P : PellData) :
    {d : ℕ × ℕ // P.Reduced d} ≃ {d : ℤ × ℤ // (setupOfPell P).Reduced d} where
  toFun d := ⟨natToInt d.1, (setup_Reduced_natToInt_iff P d.1).mpr d.2⟩
  invFun d := by
    have h := d.2
    have h1 : 0 < d.1.1 := by
      have := (setupOfPell P).chamber_n4_pos ((setupOfPell P).reduced_chamber h)
      exact_mod_cast this
    have h2 : 0 < d.1.2 := by
      have := (setupOfPell P).reduced_n0_pos h
      exact_mod_cast this
    have heq : natToInt (d.1.1.toNat, d.1.2.toNat) = d.1 := natToInt_toNat h1 h2
    have hS : (setupOfPell P).Reduced (natToInt (d.1.1.toNat, d.1.2.toNat)) := by
      rw [heq]; exact h
    exact ⟨(d.1.1.toNat, d.1.2.toNat), (setup_Reduced_natToInt_iff P _).mp hS⟩
  left_inv d := by
    apply Subtype.ext
    ext <;> simp [natToInt]
  right_inv d := by
    apply Subtype.ext
    have h := d.2
    have h1 : 0 < d.1.1 := by
      have := (setupOfPell P).chamber_n4_pos ((setupOfPell P).reduced_chamber h)
      exact_mod_cast this
    have h2 : 0 < d.1.2 := by
      have := (setupOfPell P).reduced_n0_pos h
      exact_mod_cast this
    exact natToInt_toNat h1 h2

lemma Sigma_eq_SigmaEps (P : PellData) (ε : ℤ × ℤ → ℝ) (K : ℕ) :
    Sigma P ε K = (setupOfPell P).SigmaEps ε K := by
  unfold TwistedTorus.Sigma TwistedOpen3.Setup.SigmaEps
  rw [setup_Delta]
  congr 1
  have hL : (∑' d : ℕ × ℕ, if P.Reduced d then P.w d * cReal P ε d K else 0)
      = ∑' d : {d : ℕ × ℕ // P.Reduced d}, P.w d.1 * cReal P ε d.1 K := by
    have hsub : (∑' d : {d : ℕ × ℕ // P.Reduced d}, P.w d.1 * cReal P ε d.1 K)
        = ∑' d : ({d : ℕ × ℕ | P.Reduced d} : Set (ℕ × ℕ)),
            P.w d.1 * cReal P ε d.1 K := rfl
    rw [hsub, tsum_subtype {d : ℕ × ℕ | P.Reduced d}
      (fun d => P.w d * cReal P ε d K)]
    congr 1
    funext d
    by_cases hd : P.Reduced d <;> simp [Set.indicator, hd]
  rw [hL]
  rw [← Equiv.tsum_eq (redEquiv P)
    (fun d : {d : ℤ × ℤ // (setupOfPell P).Reduced d} =>
      (setupOfPell P).w d.1 * (setupOfPell P).c ε d.1 K)]
  refine tsum_congr (fun d => ?_)
  simp only [redEquiv, Equiv.coe_fn_mk]
  rw [setup_w_eq P, cReal_eq P]

end T7

namespace T7
open TwistedTorus TwistedOpen3



/-! ===== merged from Shell.lean ===== -/


set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma shell_cut_summable (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    Summable (fun n : ℤ × ℤ => S.cutTerm ε T n) := by
  have h := S.summable_cut_w hT hε
  refine h.congr (fun n => ?_)
  unfold TwistedOpen3.Setup.cutTerm
  by_cases hn : S.chamber n ∧ |S.rap n| < T
  · simp only [if_pos hn]
  · simp [hn]

lemma shell_tsum_eq (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    S.Phi T ε - TwistedOpen3.Setup.axis ε -
        ∑ k ∈ Finset.range (S.Nshell T), S.G ε k
      = ∑' n : ℤ × ℤ, (S.cutTerm ε T n - S.axisTerm ε n -
          ∑ k ∈ Finset.range (S.Nshell T), S.shellTerm ε k n) := by
  let N := S.Nshell T
  let diff : ℤ × ℤ → ℝ := fun n =>
    S.cutTerm ε T n - S.axisTerm ε n -
      ∑ k ∈ Finset.range N, S.shellTerm ε k n
  have hsumShell : Summable (fun n : ℤ × ℤ =>
      ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    summable_sum (fun k _ => S.summable_shellTerm hε k)
  have hcut_sum : Summable (fun n : ℤ × ℤ => S.cutTerm ε T n) :=
    shell_cut_summable S hε hT
  have hax_sum : Summable (fun n : ℤ × ℤ => S.axisTerm ε n) :=
    S.summable_axisTerm hε
  have hG : (∑ k ∈ Finset.range N, S.G ε k)
      = ∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n := by
    rw [Summable.tsum_finsetSum (fun k _ => S.summable_shellTerm hε k)]
    exact Finset.sum_congr rfl (fun k _ => (S.tsum_shellTerm hε k).symm)
  rw [S.Phi_eq_tsum_cut T ε, ← S.axis_eq_tsum_axisTerm hε, hG]
  have h1 : (∑' n : ℤ × ℤ, S.cutTerm ε T n) -
        (∑' n : ℤ × ℤ, S.axisTerm ε n) -
        (∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n)
      = (∑' n : ℤ × ℤ, S.cutTerm ε T n) -
        ((∑' n : ℤ × ℤ, S.axisTerm ε n) +
         (∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n)) := by ring
  rw [h1]
  rw [← Summable.tsum_add hax_sum hsumShell]
  rw [← Summable.tsum_sub hcut_sum (hax_sum.add hsumShell)]
  refine tsum_congr (fun n => ?_)
  dsimp only [diff, N]
  ring

end T7

namespace T7
open TwistedTorus TwistedOpen3

lemma shell_bound (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    |S.Phi T ε - TwistedOpen3.Setup.axis ε -
        ∑ k ∈ Finset.range (S.Nshell T), S.G ε k|
      ≤ normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
  classical
  let N := S.Nshell T
  obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
  let F : ℤ × ℤ → ℝ := fun n =>
    S.cutTerm ε T n - S.axisTerm ε n -
      ∑ k ∈ Finset.range N, S.shellTerm ε k n
  have hsumShell : Summable (fun n : ℤ × ℤ =>
      ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    summable_sum (fun k _ => S.summable_shellTerm hε k)
  have hcut_sum : Summable (fun n : ℤ × ℤ => S.cutTerm ε T n) :=
    shell_cut_summable S hε hT
  have hax_sum : Summable (fun n : ℤ × ℤ => S.axisTerm ε n) :=
    S.summable_axisTerm hε
  have hF_sum : Summable F := by
    have h := (hcut_sum.sub hax_sum).sub hsumShell
    exact h.congr (fun n => by simp only [F])
  have hEq : S.Phi T ε - TwistedOpen3.Setup.axis ε -
        ∑ k ∈ Finset.range N, S.G ε k = ∑' n : ℤ × ℤ, F n := by
    have h := shell_tsum_eq S hε hT
    dsimp only [N]
    exact h
  rw [hEq]
  have hnorm : |∑' n : ℤ × ℤ, F n| ≤ ∑' n : ℤ × ℤ, |F n| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm (f := F) (by simpa only [Real.norm_eq_abs] using hF_sum.abs)
  have hmain : (∑' n : ℤ × ℤ, |F n|) ≤ normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
    by_cases hTeq : T = (N : ℝ) * S.Delta
    · have hNpos : 1 ≤ N := by
        by_contra h
        have hN0 : N = 0 := by omega
        rw [hN0] at hTeq
        simp at hTeq
        linarith
      have hpoint : ∀ n : ℤ × ℤ, |F n| ≤
          normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
        intro n
        have hb := S.shell_diff_pointwise_eq hε hNpos hTeq n
        simpa only [F] using hb
      have hbound_sum : Summable (fun n : ℤ × ℤ =>
          normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0)) :=
        (S.summable_shellW (N - 1)).mul_left (normInf ε)
      calc (∑' n, |F n|)
          ≤ ∑' n, normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) :=
            Summable.tsum_le_tsum hpoint hF_sum.abs hbound_sum
        _ = normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
            rw [tsum_mul_left, S.tsum_shellW, S.shellMass_eq]
    · have hlt : (N : ℝ) * S.Delta < T := lt_of_le_of_ne hlo (Ne.symm hTeq)
      have hpoint : ∀ n : ℤ × ℤ, |F n| ≤
          normInf ε * (if n ∈ S.Ek N then S.w n else 0) := by
        intro n
        have hb := S.shell_diff_pointwise_lt hε hT hlt hhi n
        simpa only [F] using hb
      have hbound_sum : Summable (fun n : ℤ × ℤ =>
          normInf ε * (if n ∈ S.Ek N then S.w n else 0)) :=
        (S.summable_shellW N).mul_left (normInf ε)
      calc (∑' n, |F n|)
          ≤ ∑' n, normInf ε * (if n ∈ S.Ek N then S.w n else 0) :=
            Summable.tsum_le_tsum hpoint hF_sum.abs hbound_sum
        _ = normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
            rw [tsum_mul_left, S.tsum_shellW, S.shellMass_eq]
  exact le_trans hnorm hmain

end T7


/-! ===== merged from Next.lean ===== -/


set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

noncomputable def CesaroG (S : TwistedOpen3.Setup) (ε : ℤ × ℤ → ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.G ε k

lemma SigmaEps_eq_CesaroG (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) (K : ℕ) :
    S.SigmaEps ε K = S.Delta⁻¹ * CesaroG S ε K := by
  have hsumG : ∀ k ∈ Finset.range K, Summable (fun d : {d : ℤ × ℤ // S.Reduced d} =>
      S.w d.1 * S.g ε d.1 k) := fun k _ => S.summable_G_term hε k
  have hmid : (∑' d : {d : ℤ × ℤ // S.Reduced d},
        S.w d.1 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.g ε d.1 k))
      = (K : ℝ)⁻¹ * (∑' d : {d : ℤ × ℤ // S.Reduced d},
          ∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k) := by
    have hsum : Summable (fun d : {d : ℤ × ℤ // S.Reduced d} =>
        ∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k) :=
      summable_sum hsumG
    have h1 : (∑' d : {d : ℤ × ℤ // S.Reduced d},
        S.w d.1 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.g ε d.1 k))
        = ∑' d : {d : ℤ × ℤ // S.Reduced d},
          (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k) := by
      refine tsum_congr (fun d => ?_)
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [h1]
    exact Summable.tsum_mul_left (a := (K : ℝ)⁻¹) hsum
  have hexch : (∑' d : {d : ℤ × ℤ // S.Reduced d},
        ∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k)
      = ∑ k ∈ Finset.range K, S.G ε k := by
    rw [Summable.tsum_finsetSum hsumG]
    rfl
  unfold TwistedOpen3.Setup.SigmaEps CesaroG TwistedOpen3.Setup.c
  rw [hmid, hexch]

lemma bounded_of_torus (θ : Torus) : IsBoundedTwist (varepsilonTorus θ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact abs_varepsilonTorus_le_one θ n

lemma B_eq_CesaroG (P : PellData) (θ : Torus) (K : ℕ) :
    B P K θ = CesaroG (setupOfPell P) (varepsilonTorus θ) K := by
  let S := setupOfPell P
  have hε := bounded_of_torus θ
  have h1 : Sigma P (varepsilonTorus θ) K = S.SigmaEps (varepsilonTorus θ) K :=
    Sigma_eq_SigmaEps P (varepsilonTorus θ) K
  have h2 : S.SigmaEps (varepsilonTorus θ) K = S.Delta⁻¹ * CesaroG S (varepsilonTorus θ) K :=
    SigmaEps_eq_CesaroG S hε K
  have h3 : Sigma P (varepsilonTorus θ) K = (P.Delta)⁻¹ * B P K θ :=
    Sigma_varepsilonTorus_eq P θ K
  rw [setup_Delta] at h2
  have hΔ : (P.Delta)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Delta_pos P))
  -- h1 : Sigma = S.SigmaEps, h2, h3
  have : (P.Delta)⁻¹ * B P K θ = (P.Delta)⁻¹ * CesaroG S (varepsilonTorus θ) K := by
    rw [← h3, h1, h2]
  exact mul_left_cancel₀ hΔ this

end T7


/-! ===== merged from Amp.lean ===== -/


set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma Nshell_mul_Delta (S : TwistedOpen3.Setup) {K : ℕ} (hK : 1 ≤ K) :
    S.Nshell ((K : ℝ) * S.Delta) = K := by
  have hT : 0 < (K : ℝ) * S.Delta := by
    have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    exact mul_pos hK0 S.Delta_pos
  obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
  have h1 : ((S.Nshell ((K : ℝ) * S.Delta) : ℕ) : ℝ) ≤ (K : ℝ) := by
    have h := mul_le_mul_iff_of_pos_right S.Delta_pos |>.mp hlo
    exact h
  have h2 : (K : ℝ) ≤ ((S.Nshell ((K : ℝ) * S.Delta) : ℕ) : ℝ) := by
    have h := mul_lt_mul_iff_of_pos_right S.Delta_pos |>.mp hhi
    have h2n : K < S.Nshell ((K : ℝ) * S.Delta) + 1 := by exact_mod_cast h
    have : K ≤ S.Nshell ((K : ℝ) * S.Delta) := by omega
    exact_mod_cast this
  exact_mod_cast le_antisymm h1 h2

lemma tendsto_mul_Delta_atTop (S : TwistedOpen3.Setup) :
    Tendsto (fun K : ℕ => (K : ℝ) * S.Delta) atTop atTop :=
  Filter.Tendsto.atTop_mul_const S.Delta_pos
    (tendsto_natCast_atTop_atTop (R := ℝ))

lemma tendsto_CesaroG_of_amplitude (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {L : ℝ}
    (h : Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L)) :
    Tendsto (CesaroG S ε) atTop (𝓝 (L * S.Delta)) := by
  have hphiK : Tendsto (fun K : ℕ => S.Phi ((K : ℝ) * S.Delta) ε / (K : ℝ))
      atTop (𝓝 (L * S.Delta)) := by
    have hm := (h.comp (tendsto_mul_Delta_atTop S)).mul_const S.Delta
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    simp only [Function.comp_apply]
    field_simp [hK0, S.Delta_pos.ne']
  let err : ℕ → ℝ := fun K =>
    S.Phi ((K : ℝ) * S.Delta) ε - TwistedOpen3.Setup.axis ε -
      ∑ k ∈ Finset.range K, S.G ε k
  let C : ℝ := normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W)
  have hC : 0 ≤ C := by
    apply mul_nonneg (normInf_nonneg hε)
    have hZ : (0:ℝ) < TwistedOpen3.Setup.Z6 := TwistedOpen3.Setup.Z6_pos
    have hW := S.W_pos
    positivity
  have herr : Tendsto (fun K : ℕ => err K / (K : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun K : ℕ => C / (K : ℝ)) ?_
      (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hT : 0 < (K : ℝ) * S.Delta := mul_pos hKposR S.Delta_pos
    have hb := shell_bound S hε hT
    rw [Nshell_mul_Delta S hK] at hb
    have hb' : |err K| ≤ C := by simpa only [err, C] using hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hKposR]
    exact div_le_div_of_nonneg_right hb' hKposR.le
  have haxis : Tendsto (fun K : ℕ => TwistedOpen3.Setup.axis ε / (K : ℝ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hcomb : Tendsto (fun K : ℕ =>
      S.Phi ((K : ℝ) * S.Delta) ε / (K : ℝ) -
        TwistedOpen3.Setup.axis ε / (K : ℝ) - err K / (K : ℝ))
      atTop (𝓝 (L * S.Delta)) := by
    have := (hphiK.sub haxis).sub herr
    simpa using this
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold CesaroG
  simp only [err]
  field_simp [hK0]
  ring

end T7


/-! ===== merged from Amp2.lean ===== -/


set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma tendsto_const_div_atTop_real (c : ℝ) :
    Tendsto (fun T : ℝ => c / T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

lemma Nshell_tendsto_atTop (S : TwistedOpen3.Setup) :
    Tendsto (fun T : ℝ => S.Nshell T) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [Filter.eventually_ge_atTop (max (M : ℝ) 0 * S.Delta + 1)] with T hT
  have hTpos : 0 < T := by
    have hM0 : (0 : ℝ) ≤ (max (M : ℝ) 0) := le_max_right _ _
    have := mul_nonneg hM0 S.Delta_pos.le
    linarith
  obtain ⟨hlo, hhi⟩ := S.Nshell_spec hTpos
  have hMle : (M : ℝ) * S.Delta < T := by
    have h1 : (M : ℝ) ≤ max (M : ℝ) 0 := le_max_left _ _
    have h2 : 0 < S.Delta := S.Delta_pos
    nlinarith
  have hlt : (M : ℝ) < ((S.Nshell T : ℕ) : ℝ) + 1 := by
    have := mul_lt_mul_iff_of_pos_right S.Delta_pos |>.mp (lt_trans hMle hhi)
    exact this
  have hMn : M < S.Nshell T + 1 := by exact_mod_cast hlt
  omega

lemma Nshell_div_tendsto (S : TwistedOpen3.Setup) :
    Tendsto (fun T : ℝ => (S.Nshell T : ℝ) / T) atTop (𝓝 S.Delta⁻¹) := by
  have hlow : Tendsto (fun T : ℝ => S.Delta⁻¹ - 1 / T) atTop (𝓝 S.Delta⁻¹) := by
    have := (tendsto_const_nhds (x := S.Delta⁻¹)).sub (tendsto_const_div_atTop_real 1)
    simpa using this
  have hup : Tendsto (fun T : ℝ => S.Delta⁻¹) atTop (𝓝 S.Delta⁻¹) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
    have hlt1 : T / S.Delta - 1 < (S.Nshell T : ℝ) := by
      have h := (div_lt_iff₀ S.Delta_pos).mpr hhi
      linarith
    have hdiv := div_lt_div_of_pos_right hlt1 hT
    have hleft : (T / S.Delta - 1) / T = S.Delta⁻¹ - 1 / T := by
      field_simp [hT.ne', S.Delta_pos.ne']
    rw [hleft] at hdiv
    exact hdiv.le
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
    have hN : (S.Nshell T : ℝ) ≤ T / S.Delta := (le_div_iff₀ S.Delta_pos).mpr hlo
    calc (S.Nshell T : ℝ) / T ≤ (T / S.Delta) / T :=
          div_le_div_of_nonneg_right hN hT.le
      _ = S.Delta⁻¹ := by
          field_simp [hT.ne', S.Delta_pos.ne']

lemma tendsto_amplitude_of_CesaroG (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {C : ℝ}
    (h : Tendsto (CesaroG S ε) atTop (𝓝 C)) :
    Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 (C / S.Delta)) := by
  have hNtop := Nshell_tendsto_atTop S
  have hNT := Nshell_div_tendsto S
  have hCG_N : Tendsto (fun T : ℝ => CesaroG S ε (S.Nshell T)) atTop (𝓝 C) :=
    h.comp hNtop
  have hprod : Tendsto (fun T : ℝ =>
      ((S.Nshell T : ℝ) / T) * CesaroG S ε (S.Nshell T))
      atTop (𝓝 (C / S.Delta)) := by
    have hp := hNT.mul hCG_N
    have heq : S.Delta⁻¹ * C = C / S.Delta := by
      rw [div_eq_mul_inv, mul_comm]
    rwa [heq] at hp
  have haxis : Tendsto (fun T : ℝ => TwistedOpen3.Setup.axis ε / T)
      atTop (𝓝 0) := tendsto_const_div_atTop_real _
  let Cerr : ℝ := normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W)
  have hCerr : 0 ≤ Cerr := by
    apply mul_nonneg (normInf_nonneg hε)
    have hZ : (0:ℝ) < TwistedOpen3.Setup.Z6 := TwistedOpen3.Setup.Z6_pos
    have hW := S.W_pos
    positivity
  let err : ℝ → ℝ := fun T =>
    S.Phi T ε - TwistedOpen3.Setup.axis ε -
      ∑ k ∈ Finset.range (S.Nshell T), S.G ε k
  have herr : Tendsto (fun T : ℝ => err T / T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ => Cerr / T) ?_
      (tendsto_const_div_atTop_real Cerr)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hb := shell_bound S hε hT
    have hb' : |err T| ≤ Cerr := by simpa only [err, Cerr] using hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
    exact div_le_div_of_nonneg_right hb' hT.le
  have hcomb : Tendsto (fun T : ℝ =>
      TwistedOpen3.Setup.axis ε / T +
        ((S.Nshell T : ℝ) / T) * CesaroG S ε (S.Nshell T) + err T / T)
      atTop (𝓝 (C / S.Delta)) := by
    have := (haxis.add hprod).add herr
    simpa using this
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  have hsum_eq : (∑ k ∈ Finset.range (S.Nshell T), S.G ε k)
      = (S.Nshell T : ℝ) * CesaroG S ε (S.Nshell T) := by
    by_cases hN0 : S.Nshell T = 0
    · rw [hN0]
      simp [CesaroG]
    · have hNr : ((S.Nshell T : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast hN0
      unfold CesaroG
      field_simp [hNr]
  simp only [err]
  rw [hsum_eq]
  field_simp [hT.ne']
  ring

end T7


/-! ===== merged from Link.lean ===== -/


set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma setup_Phi_eq (P : PellData) (T : ℝ) (ε : ℤ × ℤ → ℝ) :
    (setupOfPell P).Phi T ε = TwistedOpen.Phi P.r T ε := by
  unfold TwistedOpen3.Setup.Phi TwistedOpen.Phi
  refine tsum_congr (fun n => ?_)
  have hch : (setupOfPell P).chamber n ↔ TwistedOpen.Chamber P.r n := by
    rw [setup_chamber]; rfl
  have hrap : (setupOfPell P).rap n = TwistedOpen.vartheta P.r n := by
    rw [setup_rap]; rfl
  have hQ : (setupOfPell P).Qr n = TwistedOpen.Q P.r n := by
    rw [setup_Qr]; unfold TwistedOpen.Q; rw [P.r_sq]
  by_cases hn : (setupOfPell P).chamber n ∧ |(setupOfPell P).rap n| < T
  · have hn' : TwistedOpen.Chamber P.r n ∧ |TwistedOpen.vartheta P.r n| < T := by
      exact ⟨hch.mp hn.1, by rw [← hrap]; exact hn.2⟩
    rw [if_pos hn, if_pos hn', hQ]
    have hz : (TwistedOpen.Q P.r n) ^ (-3 : ℤ) =
        (TwistedOpen.Q P.r n)⁻¹ ^ 3 := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, inv_pow]
    rw [hz]
  · have hn' : ¬(TwistedOpen.Chamber P.r n ∧ |TwistedOpen.vartheta P.r n| < T) := by
      intro h
      exact hn ⟨hch.mpr h.1, by rw [hrap]; exact h.2⟩
    rw [if_neg hn, if_neg hn']

lemma amplitude_iff_CesaroG (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) (L : ℝ) :
    Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L) ↔
      Tendsto (CesaroG S ε) atTop (𝓝 (L * S.Delta)) := by
  constructor
  · exact tendsto_CesaroG_of_amplitude S hε
  · intro hC
    have h := tendsto_amplitude_of_CesaroG S hε hC
    have hΔ : S.Delta ≠ 0 := ne_of_gt S.Delta_pos
    have : L * S.Delta / S.Delta = L := by field_simp
    simpa [this] using h

lemma TwistedOpen_S_iff (P : PellData) (ε : ℤ × ℤ → ℝ) :
    ε ∈ TwistedOpen.S P.r ↔
      ∃ L : ℝ, Tendsto (fun T : ℝ => (setupOfPell P).Phi T ε / T) atTop (𝓝 L) := by
  have hEq : (fun T : ℝ => (setupOfPell P).Phi T ε / T) =
      (fun T : ℝ => TwistedOpen.Phi P.r T ε / T) := by
    funext T; rw [setup_Phi_eq]
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [hEq]
    simpa only [TwistedOpen.HasAmplitude, TwistedOpen.normStair, TwistedOpen.Phi] using hL
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [hEq] at hL
    simpa only [TwistedOpen.HasAmplitude, TwistedOpen.normStair, TwistedOpen.Phi] using hL

end T7


/-! ===== merged from Erg.lean ===== -/


set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

def UAddHom (P : PellData) : Torus →+ Torus where
  toFun := U P
  map_zero' := by
    ext <;> simp [U]
  map_add' := by
    intro x y
    ext <;> simp [U, smul_add, add_smul] <;> abel

lemma UAddHom_coe (P : PellData) : ⇑(UAddHom P) = U P := rfl

instance isAddHaar_μT2 : μT2.IsAddHaarMeasure := by
  unfold μT2 μT
  infer_instance

lemma measurePreserving_U (P : PellData) : MeasurePreserving (U P) μT2 μT2 := by
  have hcont : Continuous ⇑(UAddHom P) := continuous_U P
  have hsurj : Function.Surjective ⇑(UAddHom P) := by
    intro x
    exact ⟨Uinv P x, U_Uinv P x⟩
  have h := AddMonoidHom.measurePreserving (μ := μT2) (ν := μT2) hcont hsurj
    (by simp)
  simpa [UAddHom_coe] using h

end T7

namespace T7
open TwistedTorus TwistedOpen3

def eT : Torus ≃ᵐ UnitAddTorus (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := AddT)).symm

/-- The product Haar (probability) measure on `UnitAddTorus (Fin 2)`, matching the
measure used by Mathlib's multivariate Fourier basis. -/
noncomputable def νU : Measure (UnitAddTorus (Fin 2)) :=
  (volume : Measure (UnitAddTorus (Fin 2)))

lemma measurePreserving_eT : MeasurePreserving eT μT2 νU := by
  change MeasurePreserving eT μT2 (volume : Measure (UnitAddTorus (Fin 2)))
  have h := (MeasureTheory.measurePreserving_piFinTwo
      (α := fun _ : Fin 2 => AddT)
      (μ := fun _ : Fin 2 => AddCircle.haarAddCircle)).symm
  have hfun : ⇑eT = ⇑(MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddT)).symm := by
    funext x
    ext i
    fin_cases i <;> simp [eT, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo]
  rw [hfun]
  have hvol : (volume : Measure (UnitAddTorus (Fin 2))) =
      Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle) := rfl
  rw [hvol]
  exact h

lemma continuous_Uinv (P : PellData) : Continuous (Uinv P) := by
  unfold Uinv
  fun_prop

def UPEquiv (P : PellData) : Torus ≃ᵐ Torus where
  toFun := U P
  invFun := Uinv P
  left_inv := Uinv_U P
  right_inv := U_Uinv P
  measurable_toFun := (continuous_U P).measurable
  measurable_invFun := (continuous_Uinv P).measurable

def U2Equiv (P : PellData) : UnitAddTorus (Fin 2) ≃ᵐ UnitAddTorus (Fin 2) :=
  (eT.symm.trans (UPEquiv P)).trans eT

abbrev U2 (P : PellData) (v : UnitAddTorus (Fin 2)) : UnitAddTorus (Fin 2) := U2Equiv P v

lemma U2_apply (P : PellData) (v : UnitAddTorus (Fin 2)) :
    U2 P v = eT (U P (eT.symm v)) := rfl

lemma mp_U2 (P : PellData) : MeasurePreserving (U2 P) νU νU := by
  have h1 : MeasurePreserving eT.symm νU μT2 := measurePreserving_eT.symm
  have h2 : MeasurePreserving (UPEquiv P) μT2 μT2 := measurePreserving_U P
  have h3 : MeasurePreserving eT μT2 νU := measurePreserving_eT
  exact (h1.trans h2).trans h3

end T7

namespace T7
open TwistedTorus TwistedOpen3

def funToPair (n : Fin 2 → ℤ) : ℤ × ℤ := (n 0, n 1)

def pairToFun (p : ℤ × ℤ) : Fin 2 → ℤ := fun i => if i = 0 then p.1 else p.2

def Mfun (P : PellData) (n : Fin 2 → ℤ) : Fin 2 → ℤ :=
  pairToFun (Mmul P (funToPair n))

lemma pairToFun_funToPair (n : Fin 2 → ℤ) : pairToFun (funToPair n) = n := by
  funext i
  fin_cases i <;> simp [pairToFun, funToPair]

lemma funToPair_pairToFun (p : ℤ × ℤ) : funToPair (pairToFun p) = p := by
  ext <;> simp [funToPair, pairToFun]

lemma mFourier_eT (x : Torus) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourier n (eT x) = torusChar x (funToPair n) := by
  simp [UnitAddTorus.mFourier, eT, funToPair, torusChar_eq_fourier,
    MeasurableEquiv.finTwoArrow_symm_apply]

lemma torusChar_U (P : PellData) (x : Torus) (n : ℤ × ℤ) :
    torusChar (U P x) n = torusChar x (Mmul P n) := by
  unfold torusChar
  rw [pair_U]

lemma mFourier_U2 (P : PellData) (v : UnitAddTorus (Fin 2)) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourier n (U2 P v) = UnitAddTorus.mFourier (Mfun P n) v := by
  rw [U2_apply, mFourier_eT, torusChar_U]
  conv_rhs => rw [← eT.apply_symm_apply v]
  rw [mFourier_eT]
  simp [Mfun, funToPair_pairToFun]

end T7

end


/-! ===== merged from Orbit.lean ===== -/


set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma PellData_u_gt_one (P : PellData) : 1 < P.u := by
  have hu := P.u_pos
  have hv := P.v_pos
  have hD : (0 : ℤ) < (P.D : ℤ) := by exact_mod_cast (lt_trans zero_lt_one P.D_gt_one)
  have hu_ge : 1 ≤ P.u := by omega
  have hu_ne : P.u ≠ 1 := by
    intro h1
    have hv2 : (0 : ℤ) < P.v ^ 2 := pow_pos hv 2
    have hmul : (0 : ℤ) < (P.D : ℤ) * P.v ^ 2 := mul_pos hD hv2
    have hnorm := P.norm
    rw [h1] at hnorm
    nlinarith
  omega

lemma Mmul_iter_form (P : PellData) (k : ℕ) :
    ∃ A B : ℤ, A ^ 2 - (P.D : ℤ) * B ^ 2 = 1 ∧
      (1 ≤ k → 1 < A ∧ 0 < B) ∧
      (∀ a b : ℤ, (Mmul P)^[k] (a, b) =
        (A * a + (P.D : ℤ) * B * b, B * a + A * b)) := by
  induction k with
  | zero =>
      refine ⟨1, 0, by norm_num, by omega, fun a b => ?_⟩
      simp
  | succ k ih =>
      obtain ⟨A, B, hnorm, hpos, hform⟩ := ih
      by_cases hk : k = 0
      · subst k
        refine ⟨P.u, P.v, P.norm, ?_, fun a b => ?_⟩
        · intro _
          exact ⟨PellData_u_gt_one P, P.v_pos⟩
        · change Mmul P (a, b) =
            (P.u * a + (P.D : ℤ) * P.v * b, P.v * a + P.u * b)
          rfl
      · have hk1 : 1 ≤ k := by omega
        obtain ⟨hA, hB⟩ := hpos hk1
        let A' : ℤ := P.u * A + (P.D : ℤ) * P.v * B
        let B' : ℤ := P.v * A + P.u * B
        have hu := PellData_u_gt_one P
        have hDpos : (0 : ℤ) < (P.D : ℤ) := by
          exact_mod_cast (lt_trans zero_lt_one P.D_gt_one)
        have hv := P.v_pos
        have hu0 := P.u_pos
        have hA' : 1 < A' := by
          have h1 : 1 < P.u * A := by nlinarith
          have hrest : 0 ≤ (P.D : ℤ) * P.v * B := by positivity
          dsimp [A']
          nlinarith
        have hB' : 0 < B' := by
          have h1 : 0 < P.v * A := mul_pos hv (by omega)
          have h2 : 0 < P.u * B := mul_pos hu0 hB
          dsimp [B']
          linarith
        have hnorm' : A' ^ 2 - (P.D : ℤ) * B' ^ 2 = 1 := by
          have hident : A' ^ 2 - (P.D : ℤ) * B' ^ 2 =
              (P.u ^ 2 - (P.D : ℤ) * P.v ^ 2) * (A ^ 2 - (P.D : ℤ) * B ^ 2) := by
            dsimp [A', B']
            ring
          rw [P.norm, hnorm] at hident
          simpa using hident
        refine ⟨A', B', hnorm', ?_, fun a b => ?_⟩
        · intro _
          exact ⟨hA', hB'⟩
        · rw [Function.iterate_succ_apply']
          rw [hform a b]
          simp only [Mmul]
          dsimp [A', B']
          ring

lemma Mmul_iter_form_no_period (P : PellData) {k : ℕ} (hk : 1 ≤ k)
    {a b : ℤ} (hab : (a, b) ≠ 0) :
    (Mmul P)^[k] (a, b) ≠ (a, b) := by
  obtain ⟨A, B, hnorm, hpos, hform⟩ := Mmul_iter_form P k
  obtain ⟨hA, hB⟩ := hpos hk
  intro heq
  have h := hform a b
  rw [heq] at h
  have hx : A * a + (P.D : ℤ) * B * b = a := (congrArg Prod.fst h).symm
  have hy : B * a + A * b = b := (congrArg Prod.snd h).symm
  have h1 : (A - 1) * a + (P.D : ℤ) * B * b = 0 := by linarith
  have h2 : B * a + (A - 1) * b = 0 := by linarith
  have hmul : ((A - 1) ^ 2 - (P.D : ℤ) * B ^ 2) * a = 0 := by
    have hcalc : ((A - 1) ^ 2 - (P.D : ℤ) * B ^ 2) * a =
        (A - 1) * ((A - 1) * a + (P.D : ℤ) * B * b) -
          ((P.D : ℤ) * B) * (B * a + (A - 1) * b) := by ring
    rw [hcalc, h1, h2]
    ring
  have hcoef : (A - 1) ^ 2 - (P.D : ℤ) * B ^ 2 = -2 * (A - 1) := by
    have h := hnorm
    nlinarith
  rw [hcoef] at hmul
  have hA1 : A - 1 ≠ 0 := by omega
  have ha : a = 0 := by
    have hne : (-2 * (A - 1)) ≠ 0 := by
      intro h0
      have : A - 1 = 0 := by nlinarith
      exact hA1 this
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hb : b = 0 := by
    have hDpos : (0 : ℤ) < (P.D : ℤ) := by
      exact_mod_cast (lt_trans zero_lt_one P.D_gt_one)
    have hDB : (P.D : ℤ) * B ≠ 0 := by positivity
    have h3 := h1
    rw [ha] at h3
    have : (P.D : ℤ) * B * b = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hDB
  apply hab
  ext <;> simp [ha, hb]

lemma funToPair_Mfun (P : PellData) (n : Fin 2 → ℤ) :
    funToPair (Mfun P n) = Mmul P (funToPair n) := by
  simp [Mfun, funToPair_pairToFun]

lemma funToPair_Mfun_iter (P : PellData) (k : ℕ) (n : Fin 2 → ℤ) :
    funToPair ((Mfun P)^[k] n) = (Mmul P)^[k] (funToPair n) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', funToPair_Mfun, ih]

lemma Mmul_injective (P : PellData) : Function.Injective (Mmul P) := by
  intro x y hxy
  have hleft : ∀ z : ℤ × ℤ,
      (P.u * (Mmul P z).1 - (P.D : ℤ) * P.v * (Mmul P z).2,
        -P.v * (Mmul P z).1 + P.u * (Mmul P z).2) = z := by
    intro z
    obtain ⟨a, b⟩ := z
    simp only [Mmul]
    have h1 : P.u * (P.u * a + (P.D : ℤ) * P.v * b) -
        (P.D : ℤ) * P.v * (P.v * a + P.u * b) = a := by
      linear_combination a * P.norm
    have h2 : -P.v * (P.u * a + (P.D : ℤ) * P.v * b) +
        P.u * (P.v * a + P.u * b) = b := by
      linear_combination b * P.norm
    exact Prod.ext h1 h2
  have h := congrArg (fun z : ℤ × ℤ =>
    (P.u * z.1 - (P.D : ℤ) * P.v * z.2,
      -P.v * z.1 + P.u * z.2)) hxy
  calc x = (P.u * (Mmul P x).1 - (P.D : ℤ) * P.v * (Mmul P x).2,
        -P.v * (Mmul P x).1 + P.u * (Mmul P x).2) := (hleft x).symm
    _ = (P.u * (Mmul P y).1 - (P.D : ℤ) * P.v * (Mmul P y).2,
        -P.v * (Mmul P y).1 + P.u * (Mmul P y).2) := h
    _ = y := hleft y

lemma Mfun_iter_injective_of_ne_zero (P : PellData) {n : Fin 2 → ℤ} (hn : n ≠ 0) :
    Function.Injective (fun k : ℕ => (Mfun P)^[k] n) := by
  have hp : funToPair n ≠ 0 := by
    intro h
    apply hn
    funext i
    fin_cases i <;> simp [funToPair] at h <;> simp [h.1, h.2]
  suffices h : ∀ k l : ℕ, k < l → (Mfun P)^[k] n = (Mfun P)^[l] n → k = l by
    intro k l hkl
    rcases lt_trichotomy k l with hlt | heq | hgt
    · exact h k l hlt hkl
    · exact heq
    · exact (h l k hgt hkl.symm).symm
  intro k l hlt hkl
  by_contra hne
  have hpair := congrArg funToPair hkl
  rw [funToPair_Mfun_iter, funToPair_Mfun_iter] at hpair
  let d := l - k
  have hl : l = k + d := by omega
  rw [hl, Function.iterate_add_apply] at hpair
  have hinj : ∀ m : ℕ, Function.Injective ((Mmul P)^[m]) := by
    intro m
    induction m with
    | zero => exact Function.injective_id
    | succ m ih =>
        have heq : (Mmul P)^[m + 1] = (Mmul P) ∘ (Mmul P)^[m] := by
          funext x
          rw [Function.iterate_succ_apply']
          rfl
        rw [heq]
        exact (Mmul_injective P).comp ih
  have hfix : (Mmul P)^[d] (funToPair n) = funToPair n := by
    apply hinj k
    rw [hpair]
  have hd1 : 1 ≤ d := by omega
  exact Mmul_iter_form_no_period P hd1 hp hfix

end T7

end


/-! ===== merged from Erg2.lean ===== -/


set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma Mfun_neg (P : PellData) (n : Fin 2 → ℤ) : Mfun P (-n) = - Mfun P n := by
  funext i
  fin_cases i <;> simp [Mfun, pairToFun, funToPair, Mmul] <;> ring

lemma mFourierCoeff_toLp_eq {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 νU) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (MemLp.toLp f hf) n =
      UnitAddTorus.mFourierCoeff f n := by
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  have hcoef : (fun x => (MemLp.toLp f hf : UnitAddTorus (Fin 2) → ℂ) x) =ᵐ[νU] f :=
    MemLp.coeFn_toLp hf
  filter_upwards [hcoef] with x hx
  rw [hx]

lemma hasSum_sq_mFourierCoeff_fun {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 νU) :
    HasSum (fun n : Fin 2 → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2)
      (∫ x, ‖f x‖ ^ 2 ∂νU) := by
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (MemLp.toLp f hf)
  have hint : ∫ x, ‖(MemLp.toLp f hf : UnitAddTorus (Fin 2) → ℂ) x‖ ^ 2 ∂νU =
      ∫ x, ‖f x‖ ^ 2 ∂νU := by
    apply integral_congr_ae
    have hcoef : (fun x => (MemLp.toLp f hf : UnitAddTorus (Fin 2) → ℂ) x) =ᵐ[νU] f :=
      MemLp.coeFn_toLp hf
    filter_upwards [hcoef] with x hx
    rw [hx]
  rw [← hint]
  refine h.congr_fun (fun n => ?_)
  rw [← mFourierCoeff_toLp_eq hf n]
  rfl

lemma mFourierCoeff_invariant (P : PellData) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 νU)
    (hinv : (fun x => f (U2 P x)) =ᵐ[νU] f) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff f n =
      UnitAddTorus.mFourierCoeff f (Mfun P n) := by
  have hmp : MeasurePreserving (U2Equiv P) νU νU := mp_U2 P
  have hchange := hmp.integral_comp'
    (g := fun x : UnitAddTorus (Fin 2) => UnitAddTorus.mFourier (-n) x • f x)
  unfold UnitAddTorus.mFourierCoeff
  calc ∫ x, UnitAddTorus.mFourier (-n) x • f x
      = ∫ x, UnitAddTorus.mFourier (-n) (U2 P x) • f (U2 P x) := hchange.symm
    _ = ∫ x, UnitAddTorus.mFourier (-Mfun P n) x • f x := by
        apply integral_congr_ae
        filter_upwards [hinv] with x hx
        have hchar := mFourier_U2 P x (-n)
        rw [Mfun_neg] at hchar
        rw [hchar, hx]
    _ = ∫ x, UnitAddTorus.mFourier (-(Mfun P n)) x • f x := rfl

lemma preErgodic_U2 (P : PellData) : PreErgodic (U2 P) νU := by
  classical
  have hvolU : νU = Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle) := rfl
  haveI : IsProbabilityMeasure νU := by
    rw [hvolU]
    infer_instance
  refine ⟨fun s hs hpre => ?_⟩
  let g : UnitAddTorus (Fin 2) → ℂ := s.indicator (fun _ => (1 : ℂ))
  have hg_meas : Measurable g := by
    exact measurable_const.indicator hs
  have hg_bound : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ s <;> simp [g, Set.indicator, hx]
  have hg_mem : MemLp g 2 νU :=
    MemLp.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bound)
  have hiff : ∀ x, U2 P x ∈ s ↔ x ∈ s := by
    intro x
    have := Set.ext_iff.mp hpre x
    simpa using this
  have hinv : (fun x => g (U2 P x)) =ᵐ[νU] g := by
    filter_upwards with x
    by_cases hx : x ∈ s
    · have hx' : U2 P x ∈ s := (hiff x).mpr hx
      simp [g, Set.indicator, hx, hx']
    · have hx' : U2 P x ∉ s := fun h => hx ((hiff x).mp h)
      simp [g, Set.indicator, hx, hx']
  have hcoeff_zero : ∀ n : Fin 2 → ℤ, n ≠ 0 →
      UnitAddTorus.mFourierCoeff g n = 0 := by
    intro n hn
    by_contra hcn
    have hiter : ∀ k : ℕ, UnitAddTorus.mFourierCoeff g ((Mfun P)^[k] n) =
        UnitAddTorus.mFourierCoeff g n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          have hstep := mFourierCoeff_invariant P hg_mem hinv ((Mfun P)^[k] n)
          rw [← hstep, ih]
    have hsum := (hasSum_sq_mFourierCoeff_fun hg_mem).summable
    have hinj := Mfun_iter_injective_of_ne_zero P hn
    have hsumOrbit := hsum.comp_injective hinj
    simp only [Function.comp_def] at hsumOrbit
    have hconst : (fun k : ℕ => ‖UnitAddTorus.mFourierCoeff g ((Mfun P)^[k] n)‖ ^ 2) =
        fun _ => ‖UnitAddTorus.mFourierCoeff g n‖ ^ 2 := by
      funext k
      rw [hiter k]
    rw [hconst] at hsumOrbit
    have hzero := hsumOrbit.tendsto_atTop_zero
    have hval0 : ‖UnitAddTorus.mFourierCoeff g n‖ ^ 2 = 0 := by
      have hlim := tendsto_nhds_unique hzero tendsto_const_nhds
      simpa using hlim.symm
    have hnorm0 : ‖UnitAddTorus.mFourierCoeff g n‖ = 0 := by
      nlinarith [norm_nonneg (UnitAddTorus.mFourierCoeff g n)]
    exact hcn (norm_eq_zero.mp hnorm0)
  -- show g is a.e. constant
  let G : Lp ℂ 2 νU := MemLp.toLp g hg_mem
  let c0 : ℂ := UnitAddTorus.mFourierCoeff g 0
  have hcoeffG : ∀ n : Fin 2 → ℤ, UnitAddTorus.mFourierCoeff G n =
      UnitAddTorus.mFourierCoeff g n := fun n => mFourierCoeff_toLp_eq hg_mem n
  have hseries := UnitAddTorus.hasSum_mFourier_series_L2 G
  have hterm : ∀ n : Fin 2 → ℤ,
      UnitAddTorus.mFourierCoeff G n • UnitAddTorus.mFourierLp (d := Fin 2) 2 n =
        if n = 0 then c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 else 0 := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp only [if_true]
      dsimp only [c0]
      rw [hcoeffG 0]
    · have hz : UnitAddTorus.mFourierCoeff G n = 0 := by
        rw [hcoeffG n]
        exact hcoeff_zero n hn
      rw [if_neg hn, hz, zero_smul]
  have hseries' : HasSum (fun n : Fin 2 → ℤ =>
      if n = 0 then c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 else 0) G :=
    hseries.congr_fun (fun n => (hterm n).symm)
  have hsingle : HasSum (fun n : Fin 2 → ℤ =>
      if n = 0 then c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 else 0)
      (c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0) :=
    hasSum_ite_eq (β := Fin 2 → ℤ) (b := (0 : Fin 2 → ℤ)) (a := c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0)
  have hG_eq : G = c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 := hseries'.unique hsingle
  -- translate to g =ᵐ const c0
  have hGg : (fun x => G x) =ᵐ[νU] g := MemLp.coeFn_toLp hg_mem
  have hsmul_ae : (fun x => (c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 : Lp ℂ 2 νU) x) =ᵐ[νU]
      (fun x => c0 • (UnitAddTorus.mFourierLp (d := Fin 2) 2 0 x)) := Lp.coeFn_smul c0 _
  have hmlp_ae : UnitAddTorus.mFourierLp (d := Fin 2) 2 0 =ᵐ[νU] UnitAddTorus.mFourier (d := Fin 2) 0 :=
    UnitAddTorus.coeFn_mFourierLp (d := Fin 2) 2 0
  have hg_const : g =ᵐ[νU] fun _ => c0 := by
    have h1 : g =ᵐ[νU] fun x => G x := hGg.symm
    have h2 : (fun x => G x) =ᵐ[νU] fun x => c0 • (UnitAddTorus.mFourierLp (d := Fin 2) 2 0 x) := by
      rw [hG_eq]
      exact hsmul_ae
    refine h1.trans (h2.trans ?_)
    filter_upwards [hmlp_ae] with x hx
    rw [hx]
    simp [UnitAddTorus.mFourier_zero]
  -- c0 is 0 or 1
  have hc0_mem : c0 = 0 ∨ c0 = 1 := by
    have hne : νU ≠ 0 := by
      intro h0
      have h1 : νU Set.univ = 1 := by
        rw [hvolU]
        simp
      rw [h0] at h1
      simp at h1
    haveI : (ae νU).NeBot := ae_neBot.mpr hne
    have hEv : ∀ᵐ x ∂νU, g x = c0 := hg_const
    obtain ⟨x, hx⟩ := hEv.exists
    have hgx : g x = 1 ∨ g x = 0 := by
      by_cases hxs : x ∈ s
      · left; simp [g, Set.indicator, hxs]
      · right; simp [g, Set.indicator, hxs]
    rcases hgx with hg1 | hg0
    · right; exact hx.symm.trans hg1
    · left; exact hx.symm.trans hg0
  rw [Filter.eventuallyConst_set]
  rcases hc0_mem with h0 | h1
  · right
    filter_upwards [hg_const] with x hx
    intro hxs
    have : g x = 1 := by simp [g, Set.indicator, hxs]
    rw [this] at hx
    exact one_ne_zero (hx.trans h0)
  · left
    filter_upwards [hg_const] with x hx
    by_contra hxs
    have : g x = 0 := by simp [g, Set.indicator, hxs]
    rw [this] at hx
    exact zero_ne_one (hx.trans h1)

lemma ergodic_U2 (P : PellData) : Ergodic (U2 P) νU :=
  ⟨mp_U2 P, preErgodic_U2 P⟩

lemma ergodic_U (P : PellData) : Ergodic (U P) μT2 := by
  have hleft : Ergodic (eT ∘ U P ∘ eT.symm) νU := by
    convert ergodic_U2 P using 1
    funext v
    simp [Function.comp_apply, U2_apply]
  exact (MeasurePreserving.ergodic_conjugate_iff (e := eT) (f := U P)
    measurePreserving_eT).mp hleft

end T7

end


/-! ===== merged from Hom.lean ===== -/


set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

/-- The real point `(x,y) ↦ (x mod 1, y mod 1)` in `𝕋²`. -/
def ptR (w : ℝ × ℝ) : Torus := ((w.1 : AddT), (w.2 : AddT))

lemma continuous_ptR : Continuous ptR := by
  unfold ptR
  fun_prop

lemma ptR_add (w u : ℝ × ℝ) : ptR (w + u) = ptR w + ptR u := by
  ext <;> simp [ptR, AddCircle.coe_add]

lemma ptR_zero : ptR (0, 0) = 0 := by
  ext <;> simp [ptR]

lemma ptR_one_zero : ptR (1, 0) = 0 := by
  ext
  · simp [ptR, AddCircle.coe_eq_zero_iff]
  · simp [ptR]

def Ureal (P : PellData) (w : ℝ × ℝ) : ℝ × ℝ :=
  ((P.u : ℝ) * w.1 + (P.v : ℝ) * w.2,
    ((P.D : ℝ) * (P.v : ℝ)) * w.1 + (P.u : ℝ) * w.2)

lemma addT_zsmul_coe (n : ℤ) (x : ℝ) :
    n • (x : AddT) = (((n : ℝ) * x) : AddT) := by
  rw [← AddCircle.coe_zsmul (p := (1 : ℝ)) (n := n) (x := x)]
  congr 1
  simp

lemma ptR_U (P : PellData) (w : ℝ × ℝ) :
    ptR (Ureal P w) = U P (ptR w) := by
  ext
  · change ((((P.u : ℝ) * w.1 + (P.v : ℝ) * w.2 : ℝ)) : AddT) =
      P.u • (w.1 : AddT) + P.v • (w.2 : AddT)
    rw [AddCircle.coe_add, addT_zsmul_coe, addT_zsmul_coe]
  · change (((((P.D : ℝ) * (P.v : ℝ)) * w.1 + (P.u : ℝ) * w.2 : ℝ)) : AddT) =
      ((P.D : ℤ) * P.v) • (w.1 : AddT) + P.u • (w.2 : AddT)
    rw [AddCircle.coe_add, addT_zsmul_coe, addT_zsmul_coe]
    congr 1
    push_cast
    ring

lemma ptR_U_iter (P : PellData) (k : ℕ) (w : ℝ × ℝ) :
    ptR ((Ureal P)^[k] w) = (U P)^[k] (ptR w) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ptR_U, ih]

lemma Ureal_smul (P : PellData) (c : ℝ) (w : ℝ × ℝ) :
    Ureal P (c • w) = c • Ureal P w := by
  ext <;> simp [Ureal] <;> ring

lemma Ureal_iter_smul (P : PellData) (k : ℕ) (c : ℝ) (w : ℝ × ℝ) :
    (Ureal P)^[k] (c • w) = c • (Ureal P)^[k] w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Ureal_smul]

lemma sigT_ptR (w : ℝ × ℝ) : sigT (ptR w) = ptR (w.1, -w.2) := by
  ext <;> simp [sigT, ptR]

def vs (P : PellData) : ℝ × ℝ := (1, -P.r)

def lamInv (P : PellData) : ℝ := (P.u : ℝ) - (P.v : ℝ) * P.r

lemma lamInv_mul_lam (P : PellData) :
    lamInv P * ((P.u : ℝ) + (P.v : ℝ) * P.r) = 1 := by
  unfold lamInv
  have h := P.norm_real
  have hr := P.r_sq
  nlinarith [hr]

lemma lam_pos (P : PellData) : 0 < (P.u : ℝ) + (P.v : ℝ) * P.r := by
  have hu : (1 : ℝ) < (P.u : ℝ) := by exact_mod_cast PellData_u_gt_one P
  have hv : 0 < (P.v : ℝ) := by exact_mod_cast P.v_pos
  have hr : 0 < P.r := P.r_pos
  nlinarith [mul_pos hv hr]

lemma lam_gt_one (P : PellData) : 1 < (P.u : ℝ) + (P.v : ℝ) * P.r := by
  have hu : (1 : ℝ) < (P.u : ℝ) := by exact_mod_cast PellData_u_gt_one P
  have hv : 0 < (P.v : ℝ) := by exact_mod_cast P.v_pos
  have hr : 0 < P.r := P.r_pos
  nlinarith [mul_pos hv hr]

lemma lamInv_eq_inv (P : PellData) :
    lamInv P = ((P.u : ℝ) + (P.v : ℝ) * P.r)⁻¹ := by
  have h := lamInv_mul_lam P
  have hpos := lam_pos P
  field_simp [ne_of_gt hpos]
  linarith

lemma lamInv_pos (P : PellData) : 0 < lamInv P := by
  rw [lamInv_eq_inv]
  exact inv_pos.mpr (lam_pos P)

lemma lamInv_lt_one (P : PellData) : lamInv P < 1 := by
  rw [lamInv_eq_inv]
  have hgt := lam_gt_one P
  have hpos := lam_pos P
  rw [inv_lt_one₀ hpos]
  exact hgt

lemma Ureal_vs (P : PellData) : Ureal P (vs P) = lamInv P • vs P := by
  ext
  · simp [Ureal, vs, lamInv]
    ring
  · change ((P.D : ℝ) * (P.v : ℝ) * 1 + (P.u : ℝ) * (-P.r)) =
      ((P.u : ℝ) - (P.v : ℝ) * P.r) * (-P.r)
    have hr : P.r ^ 2 = (P.D : ℝ) := P.r_sq
    rw [← hr]
    ring

lemma Ureal_iter_vs (P : PellData) (k : ℕ) :
    (Ureal P)^[k] (vs P) = (lamInv P)^k • vs P := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Ureal_smul, Ureal_vs]
      simp [smul_smul, pow_succ, mul_comm, mul_left_comm, mul_assoc]

def thetaStar (P : PellData) : Torus := ptR (1 / 2, P.r / 2)

lemma thetaStar_eq_neg_half (P : PellData) :
    thetaStar P = ptR ((-1 / 2 : ℝ) • vs P) := by
  have hvec : ((-1 / 2 : ℝ) • vs P) + (1, 0) = (1 / 2, P.r / 2) := by
    ext <;> simp [vs] <;> ring
  unfold thetaStar
  rw [← hvec, ptR_add, ptR_one_zero, add_zero]

lemma sigT_thetaStar_eq_half (P : PellData) :
    sigT (thetaStar P) = ptR ((1 / 2 : ℝ) • vs P) := by
  unfold thetaStar
  rw [sigT_ptR]
  congr 1
  ext <;> simp [vs] <;> ring

lemma lamInv_pow_tendsto_zero (P : PellData) :
    Tendsto (fun k : ℕ => (lamInv P)^k) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
  rw [abs_of_pos (lamInv_pos P)]
  exact lamInv_lt_one P

lemma U_iter_thetaStar_tendsto_zero (P : PellData) :
    Tendsto (fun k : ℕ => (U P)^[k] (thetaStar P)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun k : ℕ => (Ureal P)^[k] ((-1 / 2 : ℝ) • vs P))
      atTop (𝓝 (0, 0)) := by
    have hcoord : ∀ k : ℕ, (Ureal P)^[k] ((-1 / 2 : ℝ) • vs P) =
        (((-1 / 2 : ℝ) * (lamInv P)^k), ((-1 / 2 : ℝ) * (lamInv P)^k * (-P.r))) := by
      intro k
      rw [Ureal_iter_smul, Ureal_iter_vs]
      ext <;> simp [vs] <;> ring
    have h1 : Tendsto (fun k : ℕ => (-(2 : ℝ)⁻¹) * (lamInv P)^k) atTop (𝓝 0) := by
      simpa using (lamInv_pow_tendsto_zero P).const_mul (-(2 : ℝ)⁻¹)
    have h2 : Tendsto (fun k : ℕ => ((-(2 : ℝ)⁻¹) * (lamInv P)^k) * (-P.r)) atTop (𝓝 0) := by
      simpa using h1.mul_const (-P.r)
    have hpair : Tendsto (fun k : ℕ =>
        (((-(2 : ℝ)⁻¹) * (lamInv P)^k), ((-(2 : ℝ)⁻¹) * (lamInv P)^k) * (-P.r)))
        atTop (𝓝 (0, 0)) := by
      exact h1.prodMk_nhds h2
    refine hpair.congr (fun k => ?_)
    rw [hcoord k]
    ext <;> ring
  have hcomp := continuous_ptR.tendsto (0, 0) |>.comp hreal
  have hzero : ptR (0, 0) = 0 := ptR_zero
  rw [hzero] at hcomp
  refine hcomp.congr (fun k => ?_)
  rw [thetaStar_eq_neg_half, ← ptR_U_iter]
  rfl

lemma U_iter_sigT_thetaStar_tendsto_zero (P : PellData) :
    Tendsto (fun k : ℕ => (U P)^[k] (sigT (thetaStar P))) atTop (𝓝 0) := by
  have hreal : Tendsto (fun k : ℕ => (Ureal P)^[k] ((1 / 2 : ℝ) • vs P))
      atTop (𝓝 (0, 0)) := by
    have hcoord : ∀ k : ℕ, (Ureal P)^[k] ((1 / 2 : ℝ) • vs P) =
        (((1 / 2 : ℝ) * (lamInv P)^k), (((1 / 2 : ℝ) * (lamInv P)^k) * (-P.r))) := by
      intro k
      rw [Ureal_iter_smul, Ureal_iter_vs]
      ext <;> simp [vs] <;> ring
    have h1 : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ * (lamInv P)^k) atTop (𝓝 0) := by
      simpa using (lamInv_pow_tendsto_zero P).const_mul (2 : ℝ)⁻¹
    have h2 : Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹ * (lamInv P)^k) * (-P.r)) atTop (𝓝 0) := by
      simpa using h1.mul_const (-P.r)
    have hpair : Tendsto (fun k : ℕ =>
        (((2 : ℝ)⁻¹ * (lamInv P)^k), ((2 : ℝ)⁻¹ * (lamInv P)^k) * (-P.r)))
        atTop (𝓝 (0, 0)) := by
      exact h1.prodMk_nhds h2
    refine hpair.congr (fun k => ?_)
    rw [hcoord k]
    ext <;> ring
  have hcomp := continuous_ptR.tendsto (0, 0) |>.comp hreal
  have hzero : ptR (0, 0) = 0 := ptR_zero
  rw [hzero] at hcomp
  refine hcomp.congr (fun k => ?_)
  rw [sigT_thetaStar_eq_half, ← ptR_U_iter]
  rfl

lemma tendsto_B_thetaStar (P : PellData) :
    Tendsto (fun K : ℕ => B P K (thetaStar P)) atTop
      (𝓝 (2 * (TwistedOpen3.Setup.Z6 * P.W))) := by
  have h1 := (continuous_H P).tendsto 0 |>.comp (U_iter_thetaStar_tendsto_zero P)
  have h2 := (continuous_H P).tendsto 0 |>.comp (U_iter_sigT_thetaStar_tendsto_zero P)
  have hsum := h1.add h2
  have hre : Tendsto (fun k : ℕ =>
      (H P ((U P)^[k] (thetaStar P)) +
        H P ((U P)^[k] (sigT (thetaStar P)))).re) atTop
      (𝓝 ((H P 0 + H P 0).re)) :=
    Complex.continuous_re.tendsto _ |>.comp hsum
  have hlim : (H P 0 + H P 0).re = 2 * (TwistedOpen3.Setup.Z6 * P.W) := by
    have hz : zeta6 = TwistedOpen3.Setup.Z6 := rfl
    rw [H_zero, hz]
    simp [Complex.add_re]
    ring
  rw [hlim] at hre
  have hces := hre.cesaro
  refine hces.congr (fun K => ?_)
  rfl

end T7

end


/-! ===== merged from Dense.lean ===== -/


set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma sigT_U (P : PellData) (x : Torus) :
    sigT (U P x) = Uinv P (sigT x) := by
  ext <;> simp [sigT, U, Uinv, smul_add, add_smul] <;> abel

lemma U_sigT (P : PellData) (x : Torus) :
    U P (sigT x) = sigT (Uinv P x) := by
  ext <;> simp [sigT, U, Uinv, smul_add, add_smul] <;> abel

lemma U_iter_Uinv (P : PellData) {k : ℕ} (hk : 1 ≤ k) (y : Torus) :
    (U P)^[k] (Uinv P y) = (U P)^[k - 1] y := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [hm, show (m + 1) - 1 = m by omega, Function.iterate_succ_apply, U_Uinv]

lemma sum_iter_Uinv (P : PellData) (f : Torus → ℝ) (m : ℕ) (w : Torus) :
    (∑ k ∈ Finset.range (m + 1), f ((U P)^[k] (Uinv P w))) =
      f (Uinv P w) + ∑ k ∈ Finset.range m, f ((U P)^[k] w) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hterm : f ((U P)^[m + 1] (Uinv P w)) = f ((U P)^[m] w) := by
        simpa using congrArg f (U_iter_Uinv P (by omega : 1 ≤ m + 1) w)
      rw [hterm]
      ring

lemma B_shift_eq (P : PellData) (K : ℕ) (hK : 1 ≤ K) (θ : Torus) :
    B P K (U P θ) - B P K θ =
      (1 / (K : ℝ)) *
        (((H P ((U P)^[K] θ)).re - (H P θ).re) +
          ((H P (Uinv P (sigT θ))).re -
            (H P ((U P)^[K - 1] (sigT θ))).re)) := by
  unfold B
  simp_rw [Complex.add_re]
  have hfirst : (∑ k ∈ Finset.range K, (H P ((U P)^[k] (U P θ))).re) -
      (∑ k ∈ Finset.range K, (H P ((U P)^[k] θ)).re) =
      (H P ((U P)^[K] θ)).re - (H P θ).re := by
    have hstep : ∀ k : ℕ, (H P ((U P)^[k] (U P θ))).re =
        (H P ((U P)^[(k + 1)] θ)).re := by
      intro k
      rw [Function.iterate_succ_apply]
    simp_rw [hstep]
    have hsub := Finset.sum_range_sub (fun k : ℕ => (H P ((U P)^[k] θ)).re) K
    rw [Finset.sum_sub_distrib] at hsub
    simpa using hsub
  have hsecond : (∑ k ∈ Finset.range K, (H P ((U P)^[k] (sigT (U P θ)))).re) -
      (∑ k ∈ Finset.range K, (H P ((U P)^[k] (sigT θ))).re) =
      (H P (Uinv P (sigT θ))).re -
        (H P ((U P)^[K - 1] (sigT θ))).re := by
    rw [sigT_U P θ]
    obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    rw [hm, show m + 1 - 1 = m by omega]
    rw [sum_iter_Uinv P (fun x => (H P x).re) m (sigT θ), Finset.sum_range_succ]
    ring
  have hsumdiff : (∑ k ∈ Finset.range K,
      ((H P ((U P)^[k] (U P θ))).re +
        (H P ((U P)^[k] (sigT (U P θ)))).re)) -
      (∑ k ∈ Finset.range K,
      ((H P ((U P)^[k] θ)).re +
        (H P ((U P)^[k] (sigT θ))).re)) =
      ((H P ((U P)^[K] θ)).re - (H P θ).re) +
      ((H P (Uinv P (sigT θ))).re -
        (H P ((U P)^[K - 1] (sigT θ))).re) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [hfirst, hsecond]
  rw [← mul_sub, hsumdiff]
  rw [one_div]

lemma B_shift_bound (P : PellData) (K : ℕ) (hK : 1 ≤ K) (θ : Torus) :
    |B P K (U P θ) - B P K θ| ≤
      4 * (zeta6 * P.W) / (K : ℝ) := by
  rw [B_shift_eq P K hK θ]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hC : 0 ≤ zeta6 * P.W := by
    have hz : (0:ℝ) < zeta6 := zeta6_pos
    exact mul_nonneg hz.le P.W_pos.le
  have hbound : ∀ x : Torus, |(H P x).re| ≤ zeta6 * P.W := by
    intro x
    exact le_trans (Complex.abs_re_le_norm (H P x)) (norm_H_le P x)
  have h1 : |(H P ((U P)^[K] θ)).re - (H P θ).re| ≤ 2 * (zeta6 * P.W) := by
    calc |(H P ((U P)^[K] θ)).re - (H P θ).re|
        ≤ |(H P ((U P)^[K] θ)).re| + |(H P θ).re| := abs_sub _ _
      _ ≤ _ := by nlinarith [hbound ((U P)^[K] θ), hbound θ]
  have h2 : |(H P (Uinv P (sigT θ))).re -
      (H P ((U P)^[K - 1] (sigT θ))).re| ≤ 2 * (zeta6 * P.W) := by
    calc |(H P (Uinv P (sigT θ))).re -
          (H P ((U P)^[K - 1] (sigT θ))).re|
        ≤ |(H P (Uinv P (sigT θ))).re| +
          |(H P ((U P)^[K - 1] (sigT θ))).re| := abs_sub _ _
      _ ≤ _ := by nlinarith [hbound (Uinv P (sigT θ)), hbound ((U P)^[K - 1] (sigT θ))]
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hKpos)]
  have hsum : |((H P ((U P)^[K] θ)).re - (H P θ).re) +
      ((H P (Uinv P (sigT θ))).re -
        (H P ((U P)^[K - 1] (sigT θ))).re)| ≤
      4 * (zeta6 * P.W) := by
    calc |((H P ((U P)^[K] θ)).re - (H P θ).re) +
          ((H P (Uinv P (sigT θ))).re -
            (H P ((U P)^[K - 1] (sigT θ))).re)|
        ≤ |(H P ((U P)^[K] θ)).re - (H P θ).re| +
          |(H P (Uinv P (sigT θ))).re -
            (H P ((U P)^[K - 1] (sigT θ))).re| := abs_add_le _ _
      _ ≤ 2 * (zeta6 * P.W) + 2 * (zeta6 * P.W) := add_le_add h1 h2
      _ = _ := by ring
  calc (1 / (K : ℝ)) * |((H P ((U P)^[K] θ)).re - (H P θ).re) +
        ((H P (Uinv P (sigT θ))).re -
          (H P ((U P)^[K - 1] (sigT θ))).re)|
      ≤ (1 / (K : ℝ)) * (4 * (zeta6 * P.W)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * (zeta6 * P.W) / (K : ℝ) := by ring

lemma B_bound (P : PellData) (K : ℕ) (θ : Torus) :
    |B P K θ| ≤ 2 * (zeta6 * P.W) := by
  by_cases hK : K = 0
  · subst K
    simp [B]
    have hz : (0:ℝ) < zeta6 := zeta6_pos
    have hW : 0 < P.W := P.W_pos
    positivity
  · have hKpos : (0 : ℝ) < (K : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero hK)
    unfold B
    rw [abs_mul, abs_inv, abs_of_pos hKpos]
    have hC : 0 ≤ zeta6 * P.W := by
      have hz : (0:ℝ) < zeta6 := zeta6_pos
      exact mul_nonneg hz.le P.W_pos.le
    have hterm : ∀ k ∈ Finset.range K,
        |(H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re| ≤
          2 * (zeta6 * P.W) := by
      intro k hk
      have h1 : |(H P ((U P)^[k] θ)).re| ≤ zeta6 * P.W :=
        le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)
      have h2 : |(H P ((U P)^[k] (sigT θ))).re| ≤ zeta6 * P.W :=
        le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)
      calc |(H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re|
          ≤ |(H P ((U P)^[k] θ)).re| + |(H P ((U P)^[k] (sigT θ))).re| :=
            abs_add_le _ _
        _ ≤ 2 * (zeta6 * P.W) := by nlinarith
    have hsum : |∑ k ∈ Finset.range K,
        ((H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re)| ≤
        (K : ℝ) * (2 * (zeta6 * P.W)) := by
      calc |∑ k ∈ Finset.range K,
            ((H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re)|
          ≤ ∑ k ∈ Finset.range K,
            |(H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K, 2 * (zeta6 * P.W) :=
            Finset.sum_le_sum hterm
        _ = (K : ℝ) * (2 * (zeta6 * P.W)) := by simp
    calc (K : ℝ)⁻¹ * |∑ k ∈ Finset.range K,
          ((H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re)|
        ≤ (K : ℝ)⁻¹ * ((K : ℝ) * (2 * (zeta6 * P.W))) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKpos.le)
      _ = 2 * (zeta6 * P.W) := by field_simp [hKpos.ne']

lemma tendsto_eventually_abs_lt' {α : Type*} {l : Filter α} {f : α → ℝ} {c η : ℝ}
    (h : Tendsto f l (𝓝 c)) (hη : 0 < η) : ∀ᶠ x in l, |f x - c| < η := by
  rcases (tendsto_order.1 h) with ⟨hlo, hhi⟩
  filter_upwards [hlo (c - η) (by linarith), hhi (c + η) (by linarith)] with x h1 h2
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma liminf_eq_neg_limsup' {α : Type*} {l : Filter α} [NeBot l] {u : α → ℝ} {B : ℝ}
    (hu : ∀ᶠ x in l, |u x| ≤ B) :
    Filter.liminf u l = - Filter.limsup (fun x => -u x) l := by
  have hle : ∀ᶠ x in l, u x ≤ B := hu.mono fun x hx => (abs_le.mp hx).2
  have hge : ∀ᶠ x in l, -B ≤ u x := hu.mono fun x hx => (abs_le.mp hx).1
  have hbdd : l.IsBoundedUnder (· ≤ ·) u := isBoundedUnder_of_eventually_le hle
  have hcob : l.IsCoboundedUnder (· ≤ ·) u := isCoboundedUnder_le_of_eventually_le l hge
  have hbdd_ge : l.IsCoboundedUnder (· ≥ ·) u := isCoboundedUnder_ge_of_eventually_le l hle
  have hcob_ge : l.IsBoundedUnder (· ≥ ·) u := isBoundedUnder_of_eventually_ge hge
  have hle' : ∀ᶠ x in l, -u x ≤ B := hu.mono fun x hx => by rw [abs_le] at hx; linarith [hx.1]
  have hge' : ∀ᶠ x in l, -B ≤ -u x := hu.mono fun x hx => by rw [abs_le] at hx; linarith [hx.2]
  have hbu : l.IsBoundedUnder (· ≤ ·) (fun x => -u x) := isBoundedUnder_of_eventually_le hle'
  have hcu : l.IsCoboundedUnder (· ≤ ·) (fun x => -u x) :=
    isCoboundedUnder_le_of_eventually_le l hge'
  apply le_antisymm
  · rw [Filter.liminf_le_iff hbdd_ge hcob_ge]
    intro y hy
    have hx : (-y + Filter.limsup (fun x => -u x) l) / 2 ≤ Filter.limsup (fun x => -u x) l := by
      linarith
    have hf := (Filter.le_limsup_iff hcu hbu).1 hx (-y) (by linarith)
    exact hf.mono (fun x hx => by linarith)
  · rw [Filter.le_liminf_iff hbdd_ge hcob_ge]
    intro y hy
    have hlt : Filter.limsup (fun x => -u x) l < -y := by linarith
    have hev := eventually_lt_of_limsup_lt hlt hbu
    exact hev.mono (fun x hx => by linarith)

lemma limsup_eq_of_sub_tendsto_zero' {u v : ℕ → ℝ} {B C : ℝ}
    (h : Tendsto (fun T => u T - v T) atTop (𝓝 0))
    (hu : ∀ᶠ T in atTop, |u T| ≤ B) (hv : ∀ᶠ T in atTop, |v T| ≤ C) :
    Filter.limsup u atTop = Filter.limsup v atTop := by
  have hub : atTop.IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of_eventually_le (hu.mono fun T hT => (abs_le.mp hT).2)
  have huc : atTop.IsCoboundedUnder (· ≤ ·) u :=
    isCoboundedUnder_le_of_eventually_le atTop (hu.mono fun T hT => (abs_le.mp hT).1)
  have hvb : atTop.IsBoundedUnder (· ≤ ·) v :=
    isBoundedUnder_of_eventually_le (hv.mono fun T hT => (abs_le.mp hT).2)
  have hvc : atTop.IsCoboundedUnder (· ≤ ·) v :=
    isCoboundedUnder_le_of_eventually_le atTop (hv.mono fun T hT => (abs_le.mp hT).1)
  apply le_antisymm
  · rw [Filter.limsup_le_iff huc hub]
    intro y hy
    obtain ⟨z, hz1, hz2⟩ := exists_between hy
    have hvz : ∀ᶠ T in atTop, v T < z := eventually_lt_of_limsup_lt hz1 hvb
    have huv : ∀ᶠ T in atTop, |(u T - v T) - 0| < y - z :=
      tendsto_eventually_abs_lt' h (by linarith)
    filter_upwards [hvz, huv] with T h1 h2
    have h3 := (abs_lt.mp h2).2
    simp only [sub_zero] at h3
    linarith
  · rw [Filter.limsup_le_iff hvc hvb]
    intro y hy
    obtain ⟨z, hz1, hz2⟩ := exists_between hy
    have huz : ∀ᶠ T in atTop, u T < z := eventually_lt_of_limsup_lt hz1 hub
    have hneg : Tendsto (fun T => v T - u T) atTop (𝓝 0) := by
      have := h.neg
      simpa [neg_sub] using this
    have hvu : ∀ᶠ T in atTop, |(v T - u T) - 0| < y - z :=
      tendsto_eventually_abs_lt' hneg (by linarith)
    filter_upwards [huz, hvu] with T h1 h2
    have h3 := (abs_lt.mp h2).2
    simp only [sub_zero] at h3
    linarith

lemma liminf_eq_of_sub_tendsto_zero' {u v : ℕ → ℝ} {B C : ℝ}
    (h : Tendsto (fun T => u T - v T) atTop (𝓝 0))
    (hu : ∀ᶠ T in atTop, |u T| ≤ B) (hv : ∀ᶠ T in atTop, |v T| ≤ C) :
    Filter.liminf u atTop = Filter.liminf v atTop := by
  have hneg0 : Tendsto (fun T => v T - u T) atTop (𝓝 0) := by
    have := h.neg
    simpa using this
  have hneg : Tendsto (fun T => (-u) T - (-v) T) atTop (𝓝 0) := by
    refine hneg0.congr' (Filter.Eventually.of_forall fun T => ?_)
    show v T - u T = -u T - -v T
    ring
  have hu' : ∀ᶠ T in atTop, |(-u) T| ≤ B := by
    filter_upwards [hu] with T hT
    simpa [abs_neg] using hT
  have hv' : ∀ᶠ T in atTop, |(-v) T| ≤ C := by
    filter_upwards [hv] with T hT
    simpa [abs_neg] using hT
  have hsup : Filter.limsup (fun T => -u T) atTop = Filter.limsup (fun T => -v T) atTop :=
    limsup_eq_of_sub_tendsto_zero' (u := fun T => -u T) (v := fun T => -v T) hneg hu' hv'
  have h1 := liminf_eq_neg_limsup' (l := atTop) hu
  have h2 := liminf_eq_neg_limsup' (l := atTop) hv
  rw [h1, h2, hsup]

lemma tendsto_B_shift_zero (P : PellData) (θ : Torus) :
    Tendsto (fun K : ℕ => B P K (U P θ) - B P K θ) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun K : ℕ =>
    4 * (zeta6 * P.W) / (K : ℝ)) ?_ (tendsto_const_div_atTop_nhds_zero_nat _)
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  rw [Real.norm_eq_abs]
  exact B_shift_bound P K hK θ

lemma limsup_B_U_eq (P : PellData) (θ : Torus) :
    Filter.limsup (fun K : ℕ => B P K (U P θ)) atTop =
      Filter.limsup (fun K : ℕ => B P K θ) atTop := by
  refine limsup_eq_of_sub_tendsto_zero' (B := 2 * (zeta6 * P.W)) (C := 2 * (zeta6 * P.W)) (tendsto_B_shift_zero P θ) ?_ ?_
  · exact Filter.Eventually.of_forall fun K => B_bound P K (U P θ)
  · exact Filter.Eventually.of_forall fun K => B_bound P K θ

lemma liminf_B_U_eq (P : PellData) (θ : Torus) :
    Filter.liminf (fun K : ℕ => B P K (U P θ)) atTop =
      Filter.liminf (fun K : ℕ => B P K θ) atTop := by
  refine liminf_eq_of_sub_tendsto_zero' (B := 2 * (zeta6 * P.W)) (C := 2 * (zeta6 * P.W)) (tendsto_B_shift_zero P θ) ?_ ?_
  · exact Filter.Eventually.of_forall fun K => B_bound P K (U P θ)
  · exact Filter.Eventually.of_forall fun K => B_bound P K θ

end T7

end


/-! ===== merged from Dense2.lean ===== -/


set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

def H0 (P : PellData) : ℝ := zeta6 * P.W

lemma H0_pos (P : PellData) : 0 < H0 P := by
  unfold H0
  exact mul_pos zeta6_pos P.W_pos

def Ueta (P : PellData) (η : ℝ) : Set Torus :=
  {θ | H0 P - η ≤ Filter.limsup (fun K : ℕ => B P K θ) atTop}

def Leta (P : PellData) (η : ℝ) : Set Torus :=
  {θ | Filter.liminf (fun K : ℕ => B P K θ) atTop ≤ η}

def DivSet (P : PellData) : Set Torus :=
  {θ | H0 P ≤ Filter.limsup (fun K : ℕ => B P K θ) atTop ∧
    Filter.liminf (fun K : ℕ => B P K θ) atTop ≤ 0}

lemma boundedUnder_B (P : PellData) (θ : Torus) :
    atTop.IsBoundedUnder (· ≤ ·) (fun K : ℕ => B P K θ) :=
  isBoundedUnder_of_eventually_le
    (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).2)

lemma coboundedUnder_B (P : PellData) (θ : Torus) :
    atTop.IsCoboundedUnder (· ≤ ·) (fun K : ℕ => B P K θ) :=
  isCoboundedUnder_le_of_eventually_le atTop
    (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).1)

lemma isGδ_le_limsup_B (P : PellData) (a : ℝ) :
    IsGδ {θ : Torus | a ≤ Filter.limsup (fun K : ℕ => B P K θ) atTop} := by
  classical
  have heq : {θ : Torus | a ≤ Filter.limsup (fun K : ℕ => B P K θ) atTop} =
      ⋂ n : ℕ, ⋂ N : ℕ, ⋃ K : ℕ, ⋃ (_ : N ≤ K),
        {θ : Torus | a - 1 / ((n : ℝ) + 1) < B P K θ} := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hθ n N
      by_contra hcon
      push_neg at hcon
      have hle : Filter.limsup (fun K : ℕ => B P K θ) atTop ≤
          a - 1 / ((n : ℝ) + 1) := by
        rw [Filter.limsup_le_iff (coboundedUnder_B P θ) (boundedUnder_B P θ)]
        intro y hy
        filter_upwards [Filter.eventually_ge_atTop N] with K hK
        exact lt_of_le_of_lt (hcon K hK) hy
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro h
      rw [Filter.le_limsup_iff (coboundedUnder_B P θ) (boundedUnder_B P θ)]
      intro y hy
      have hy' : 0 < a - y := by linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy'
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨K, hKN, hK⟩ := h n N
      refine ⟨K, hKN, ?_⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  refine IsGδ.iInter (fun n => ?_)
  refine IsGδ.iInter_of_isOpen (fun N => ?_)
  exact isOpen_iUnion (fun K => isOpen_iUnion (fun _ => isOpen_lt continuous_const (continuous_B P K)))

lemma isGδ_liminf_le_B (P : PellData) (b : ℝ) :
    IsGδ {θ : Torus | Filter.liminf (fun K : ℕ => B P K θ) atTop ≤ b} := by
  classical
  have heq : {θ : Torus | Filter.liminf (fun K : ℕ => B P K θ) atTop ≤ b} =
      ⋂ n : ℕ, ⋂ N : ℕ, ⋃ K : ℕ, ⋃ (_ : N ≤ K),
        {θ : Torus | B P K θ < b + 1 / ((n : ℝ) + 1)} := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hθ n N
      by_contra hcon
      push_neg at hcon
      have hbdd_ge : atTop.IsCoboundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
        isCoboundedUnder_ge_of_eventually_le atTop
          (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).2)
      have hcob_ge : atTop.IsBoundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
        isBoundedUnder_of_eventually_ge
          (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).1)
      have hle : b + 1 / ((n : ℝ) + 1) ≤
          Filter.liminf (fun K : ℕ => B P K θ) atTop := by
        rw [Filter.le_liminf_iff hbdd_ge hcob_ge]
        intro y hy
        filter_upwards [Filter.eventually_ge_atTop N] with K hK
        exact lt_of_lt_of_le hy (hcon K hK)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro h
      by_contra hcon
      push_neg at hcon
      have hδ : 0 < Filter.liminf (fun K : ℕ => B P K θ) atTop - b := by linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      let x : ℝ := b + 1 / ((n : ℝ) + 1)
      have hxlt : x < Filter.liminf (fun K : ℕ => B P K θ) atTop := by
        dsimp [x]; linarith
      obtain ⟨y, hy1, hy2⟩ := exists_between hxlt
      have hbdd_ge : atTop.IsCoboundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
        isCoboundedUnder_ge_of_eventually_le atTop
          (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).2)
      have hcob_ge : atTop.IsBoundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
        isBoundedUnder_of_eventually_ge
          (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).1)
      have hev : ∀ᶠ K : ℕ in atTop, x < B P K θ :=
        (Filter.le_liminf_iff hbdd_ge hcob_ge).mp (le_of_lt hy2) x hy1
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨K, hKN, hK⟩ := h n N
      have hKx : x < B P K θ := hN K hKN
      have hKx' : B P K θ < x := by simpa [x] using hK
      linarith
  rw [heq]
  refine IsGδ.iInter (fun n => ?_)
  refine IsGδ.iInter_of_isOpen (fun N => ?_)
  exact isOpen_iUnion (fun K => isOpen_iUnion (fun _ => isOpen_lt (continuous_B P K) continuous_const))

end T7

end


/-! ===== merged from Dense3.lean ===== -/


set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma PellData_irrational_r (P : PellData) : Irrational P.r := by
  rw [PellData.r]
  exact irrational_sqrt_natCast_iff.mpr P.D_nonsquare

def Bset (P : PellData) : AddSubgroup ℝ :=
  AddSubgroup.closure ({1 / 2, 1 / (2 * P.r)} : Set ℝ)

lemma Bset_mem_half (P : PellData) : (1 / 2 : ℝ) ∈ Bset P :=
  AddSubgroup.subset_closure (by simp)

lemma Bset_mem_inv (P : PellData) : (1 / (2 * P.r) : ℝ) ∈ Bset P :=
  AddSubgroup.subset_closure (by simp)

lemma Bset_mem_iff (P : PellData) {b : ℝ} :
    b ∈ Bset P ↔ ∃ m n : ℤ, (m : ℝ) * (1 / 2) + (n : ℝ) * (1 / (2 * P.r)) = b := by
  unfold Bset
  rw [AddSubgroup.mem_closure_pair]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    rw [zsmul_eq_mul, zsmul_eq_mul] at h
    linarith
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    rw [zsmul_eq_mul, zsmul_eq_mul]
    linarith

lemma Bset_dense (P : PellData) : Dense (Bset P : Set ℝ) := by
  rcases AddSubgroup.dense_or_cyclic (Bset P) with h | ⟨a, ha⟩
  · exact h
  · exfalso
    have h1 : (1 / 2 : ℝ) ∈ Bset P := Bset_mem_half P
    have h2 : (1 / (2 * P.r) : ℝ) ∈ Bset P := Bset_mem_inv P
    rw [ha] at h1 h2
    obtain ⟨m, hm⟩ := AddSubgroup.mem_closure_singleton.mp h1
    obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.mp h2
    rw [zsmul_eq_mul] at hm hn
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      norm_num at hm
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hn
      have hrpos := P.r_pos
      have hpos : (0 : ℝ) < 1 / (2 * P.r) := by positivity
      linarith
    have hr0 : P.r ≠ 0 := ne_of_gt P.r_pos
    have h1'' : (m : ℝ) * (a * 2) = 1 := by
      have : (m : ℝ) * a * 2 = 1 := by rw [hm]; ring
      ring_nf at this ⊢
      exact this
    have h2' : (n : ℝ) * P.r * (a * 2) = 1 := by
      have h2raw : (n : ℝ) * a * (2 * P.r) = 1 := by
        rw [hn]
        field_simp [P.r_pos.ne']
      ring_nf at h2raw ⊢
      exact h2raw
    have heq : (n : ℝ) * P.r = (m : ℝ) := by
      calc (n : ℝ) * P.r
          = (n : ℝ) * P.r * ((m : ℝ) * (a * 2)) := by rw [h1'']; ring
        _ = (m : ℝ) * ((n : ℝ) * P.r * (a * 2)) := by ring
        _ = (m : ℝ) := by rw [h2']; ring
    have hratio : P.r = (m : ℝ) / (n : ℝ) := by
      field_simp [hn0]
      linarith
    exact (PellData_irrational_r P) ⟨(m : ℚ) / (n : ℚ), by
      push_cast
      rw [hratio]⟩

lemma ptR_int_eq_zero (z : ℤ × ℤ) : ptR ((z.1 : ℝ), (z.2 : ℝ)) = 0 := by
  ext
  · change (((z.1 : ℤ) : ℝ) : AddT) = 0
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨z.1, ?_⟩
    simp
  · change (((z.2 : ℤ) : ℝ) : AddT) = 0
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨z.2, ?_⟩
    simp

lemma Ureal_add (P : PellData) (w u : ℝ × ℝ) :
    Ureal P (w + u) = Ureal P w + Ureal P u := by
  ext <;> simp [Ureal] <;> ring

lemma Ureal_iter_add (P : PellData) (k : ℕ) (w u : ℝ × ℝ) :
    (Ureal P)^[k] (w + u) = (Ureal P)^[k] w + (Ureal P)^[k] u := by
  induction k generalizing w u with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      rw [ih, Ureal_add]

lemma Ureal_iter_int (P : PellData) (k : ℕ) (z : ℤ × ℤ) :
    ∃ z' : ℤ × ℤ, (Ureal P)^[k] ((z.1 : ℝ), (z.2 : ℝ)) =
      ((z'.1 : ℝ), (z'.2 : ℝ)) := by
  induction k with
  | zero => exact ⟨z, by simp⟩
  | succ k ih =>
      obtain ⟨z', hz'⟩ := ih
      refine ⟨(P.u * z'.1 + P.v * z'.2,
          ((P.D : ℤ) * P.v) * z'.1 + P.u * z'.2), ?_⟩
      rw [Function.iterate_succ_apply', hz']
      ext <;> simp [Ureal] <;> push_cast <;> ring

def vu (P : PellData) : ℝ × ℝ := (1, P.r)

lemma Bset_decomp_vu (P : PellData) {b : ℝ} (hb : b ∈ Bset P) :
    ∃ m n : ℤ, b • vu P = ((m : ℝ), (n : ℝ)) + (b - m) • vs P := by
  obtain ⟨m, n, hmn⟩ := (Bset_mem_iff P).mp hb
  refine ⟨m, n, ?_⟩
  ext
  · change b * 1 = (m : ℝ) + (b - (m : ℝ)) * 1
    ring
  · change b * P.r = (n : ℝ) + (b - (m : ℝ)) * (-P.r)
    have hr : P.r ≠ 0 := ne_of_gt P.r_pos
    have h2 : 2 * b * P.r = (n : ℝ) + (m : ℝ) * P.r := by
      have hb' := hmn
      field_simp [hr] at hb'
      nlinarith
    nlinarith

lemma Ureal_iter_b_vs_tendsto (P : PellData) {b : ℝ} (hb : b ∈ Bset P) :
    Tendsto (fun k : ℕ => (Ureal P)^[k] (b • vs P)) atTop (𝓝 (0, 0)) := by
  have hcoord : ∀ k : ℕ, (Ureal P)^[k] (b • vs P) =
      ((b * (lamInv P)^k), ((b * (lamInv P)^k) * (-P.r))) := by
    intro k
    rw [Ureal_iter_smul, Ureal_iter_vs]
    ext <;> simp [vs] <;> ring
  have h1 : Tendsto (fun k : ℕ => b * (lamInv P)^k) atTop (𝓝 0) := by
    simpa using (lamInv_pow_tendsto_zero P).const_mul b
  have h2 : Tendsto (fun k : ℕ => (b * (lamInv P)^k) * (-P.r)) atTop (𝓝 0) := by
    simpa using h1.mul_const (-P.r)
  have hpair : Tendsto (fun k : ℕ =>
      ((b * (lamInv P)^k), (b * (lamInv P)^k) * (-P.r))) atTop (𝓝 (0, 0)) :=
    h1.prodMk_nhds h2
  refine hpair.congr (fun k => ?_)
  rw [hcoord k]

lemma Ureal_iter_b_vs_ptR_tendsto (P : PellData) {b : ℝ} (hb : b ∈ Bset P) :
    Tendsto (fun k : ℕ => ptR ((Ureal P)^[k] (b • vs P))) atTop (𝓝 0) := by
  have hcomp := continuous_ptR.tendsto (0, 0) |>.comp (Ureal_iter_b_vs_tendsto P hb)
  rw [ptR_zero] at hcomp
  exact hcomp

lemma Ureal_iter_b_vu_ptR_tendsto (P : PellData) {b : ℝ} (hb : b ∈ Bset P) :
    Tendsto (fun k : ℕ => ptR ((Ureal P)^[k] (b • vu P))) atTop (𝓝 0) := by
  obtain ⟨m, n, hdecomp⟩ := Bset_decomp_vu P hb
  have hcoord : ∀ k : ℕ, (Ureal P)^[k] (b • vu P) =
      (Ureal P)^[k] ((m : ℝ), (n : ℝ)) + (b - m) • (Ureal P)^[k] (vs P) := by
    intro k
    rw [hdecomp, Ureal_iter_add, Ureal_iter_smul]
  have hzero_int : ∀ k : ℕ, ptR ((Ureal P)^[k] ((m : ℝ), (n : ℝ))) = 0 := by
    intro k
    obtain ⟨z', hz'⟩ := Ureal_iter_int P k (m, n)
    rw [hz']
    exact ptR_int_eq_zero z'
  have hsecond : Tendsto (fun k : ℕ =>
      ptR (((b - m) * (lamInv P)^k) • vs P)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun k : ℕ =>
        (((b - m) * (lamInv P)^k), (((b - m) * (lamInv P)^k) * (-P.r))))
        atTop (𝓝 (0, 0)) := by
      have h1 : Tendsto (fun k : ℕ => (b - m) * (lamInv P)^k) atTop (𝓝 0) := by
        simpa using (lamInv_pow_tendsto_zero P).const_mul (b - m)
      have h2 : Tendsto (fun k : ℕ => ((b - m) * (lamInv P)^k) * (-P.r))
          atTop (𝓝 0) := by simpa using h1.mul_const (-P.r)
      exact h1.prodMk_nhds h2
    have hcomp := continuous_ptR.tendsto (0, 0) |>.comp hreal
    rw [ptR_zero] at hcomp
    refine hcomp.congr (fun k => ?_)
    apply congrArg ptR
    ext <;> simp [vs] <;> ring
  have hfirst : Tendsto (fun k : ℕ =>
      ptR ((Ureal P)^[k] ((m : ℝ), (n : ℝ)))) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => (0 : Torus)) atTop (𝓝 0) := tendsto_const_nhds
    refine hconst.congr (fun k => ?_)
    exact (hzero_int k).symm
  have hsum : Tendsto (fun k : ℕ =>
      ptR ((Ureal P)^[k] ((m : ℝ), (n : ℝ))) +
        ptR (((b - m) * (lamInv P)^k) • vs P)) atTop (𝓝 0) := by
    simpa using hfirst.add hsecond
  refine hsum.congr (fun k => ?_)
  rw [hcoord k, ptR_add]
  rw [hzero_int k, zero_add]
  congr 1
  rw [Ureal_iter_vs, smul_smul]
  simp

lemma int_cast_addT (n : ℤ) : (((n : ℝ)) : AddT) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  simp

def phiVs (P : PellData) (t : ℝ) : Torus := ptR (t • vs P)

lemma denseRange_phiVs (P : PellData) : DenseRange (phiVs P) := by
  change Dense (Set.range (phiVs P))
  rw [dense_iff_inter_open]
  intro O hO hne
  rcases hne with ⟨z, hz⟩
  obtain ⟨z1, z2⟩ := z
  obtain ⟨u, v, hu, hv, hzu, hzv, hsub⟩ := (isOpen_prod_iff.mp hO) z1 z2 hz
  obtain ⟨t0, ht0⟩ := QuotientAddGroup.mk_surjective z1
  let c : AddT := ((-(P.r * t0) : ℝ) : AddT)
  let W : Set AddT := {y : AddT | y + c ∈ v}
  have hWopen : IsOpen W := by
    have hcont : Continuous (fun y : AddT => y + c) := continuous_id.add continuous_const
    exact IsOpen.preimage hcont hv
  have hWne : W.Nonempty := by
    refine ⟨z2 - c, ?_⟩
    have : z2 - c + c = z2 := sub_add_cancel z2 c
    simpa [W, this] using hzv
  have hdense : DenseRange (fun n : ℤ => n • ((-P.r : ℝ) : AddT)) := by
    have h := (AddCircle.denseRange_zsmul_coe_iff (a := -P.r) (p := 1)).mpr (by
      have hneg : Irrational (-P.r) := (PellData_irrational_r P).neg
      simpa using hneg)
    simpa using h
  obtain ⟨n, hnW⟩ := hdense.exists_mem_open hWopen hWne
  refine ⟨phiVs P (t0 + (n : ℝ)), hsub ?_, ?_⟩
  · constructor
    · -- first coordinate
      have hcoord : (phiVs P (t0 + (n : ℝ))).1 = (((t0 + (n : ℝ)) : ℝ) : AddT) := by
        simp [phiVs, ptR, vs]
      rw [hcoord]
      have h1 : (((t0 + (n : ℝ)) : ℝ) : AddT) = ((t0 : ℝ) : AddT) := by
        rw [AddCircle.coe_add, int_cast_addT, add_zero]
      rw [h1, ht0]
      exact hzu
    · -- second coordinate
      have hcoord2 : (phiVs P (t0 + (n : ℝ))).2 =
          (((-(P.r * (t0 + (n : ℝ)))) : ℝ) : AddT) := by
        simp [phiVs, ptR, vs]
        ring_nf
      rw [hcoord2]
      have hcoeff : n • ((-P.r : ℝ) : AddT) = ((((n : ℝ) * (-P.r)) : ℝ) : AddT) := by
        rw [addT_zsmul_coe]
      have hsecond : (((-(P.r * (t0 + (n : ℝ)))) : ℝ) : AddT) =
          n • ((-P.r : ℝ) : AddT) + c := by
        rw [hcoeff]
        dsimp [c]
        rw [← sub_eq_add_neg, ← AddCircle.coe_sub, ← AddCircle.coe_neg]
        congr 1
        ring
      rw [hsecond]
      exact hnW
  · exact ⟨t0 + (n : ℝ), rfl⟩

lemma continuous_phiVs (P : PellData) : Continuous (phiVs P) := by
  unfold phiVs
  exact continuous_ptR.comp (continuous_id.smul continuous_const)

lemma denseRange_phiVs_Bset (P : PellData) :
    DenseRange (fun b : (Bset P : Set ℝ) => phiVs P b.1) := by
  have hd : Dense (Bset P : Set ℝ) := Bset_dense P
  have hcont := continuous_phiVs P
  have hsub : Set.range (phiVs P) ⊆
      closure (Set.range (fun b : (Bset P : Set ℝ) => phiVs P b.1)) := by
    intro x hx
    obtain ⟨t, rfl⟩ := hx
    have ht : t ∈ closure (Bset P : Set ℝ) := by
      rw [hd.closure_eq]
      trivial
    have himg := image_closure_subset_closure_image hcont (s := (Bset P : Set ℝ))
    have hmem : phiVs P t ∈ phiVs P '' closure (Bset P : Set ℝ) := ⟨t, ht, rfl⟩
    have h2 := himg hmem
    have hrange_eq : Set.range (fun b : (Bset P : Set ℝ) => phiVs P b.1) =
        phiVs P '' (Bset P : Set ℝ) := by
      ext y
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨b.1, b.2, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, rfl⟩
    rw [hrange_eq]
    exact h2
  have hrange : closure (Set.range (fun b : (Bset P : Set ℝ) => phiVs P b.1)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ closure (Set.range (phiVs P)) := by
      rw [(denseRange_iff_closure_range.mp (denseRange_phiVs P))]
      trivial
    have := closure_mono hsub hx
    rwa [closure_closure] at this
  exact denseRange_iff_closure_range.mpr hrange

lemma tendsto_B_of_orbits_zero (P : PellData) (x : Torus)
    (h1 : Tendsto (fun k : ℕ => (U P)^[k] x) atTop (𝓝 0))
    (h2 : Tendsto (fun k : ℕ => (U P)^[k] (sigT x)) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ => B P K x) atTop
      (𝓝 (2 * (TwistedOpen3.Setup.Z6 * P.W))) := by
  have hc1 := (continuous_H P).tendsto 0 |>.comp h1
  have hc2 := (continuous_H P).tendsto 0 |>.comp h2
  have hsum := hc1.add hc2
  have hre : Tendsto (fun k : ℕ =>
      (H P ((U P)^[k] x) + H P ((U P)^[k] (sigT x))).re) atTop
      (𝓝 ((H P 0 + H P 0).re)) :=
    Complex.continuous_re.tendsto _ |>.comp hsum
  have hlim : (H P 0 + H P 0).re = 2 * (TwistedOpen3.Setup.Z6 * P.W) := by
    have hz : zeta6 = TwistedOpen3.Setup.Z6 := rfl
    rw [H_zero, hz]
    simp [Complex.add_re]
    ring
  rw [hlim] at hre
  have hces := hre.cesaro
  refine hces.congr (fun K => ?_)
  rfl

lemma Ueta_dense (P : PellData) {η : ℝ} (hη : 0 < η) : Dense (Ueta P η) := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨b, hbW⟩ := (denseRange_phiVs_Bset P).exists_mem_open hW hWne
  have hb : (b : ℝ) ∈ Bset P := b.2
  let x : Torus := phiVs P b.1
  have hxW : x ∈ W := hbW
  -- orbits of x and sigT x tend to 0
  have h1 : Tendsto (fun k : ℕ => (U P)^[k] x) atTop (𝓝 0) := by
    have := Ureal_iter_b_vs_ptR_tendsto P hb
    refine this.congr (fun k => ?_)
    dsimp [x, phiVs]
    exact ptR_U_iter P k (b.1 • vs P)
  have hsig : sigT x = ptR ((b : ℝ) • vu P) := by
    dsimp [x, phiVs]
    rw [sigT_ptR]
    congr 1
    ext <;> simp [vs, vu] <;> ring
  have h2 : Tendsto (fun k : ℕ => (U P)^[k] (sigT x)) atTop (𝓝 0) := by
    rw [hsig]
    have := Ureal_iter_b_vu_ptR_tendsto P hb
    refine this.congr (fun k => ?_)
    exact ptR_U_iter P k ((b : ℝ) • vu P)
  have hB := tendsto_B_of_orbits_zero P x h1 h2
  have hH0z : TwistedOpen3.Setup.Z6 = zeta6 := rfl
  have hlim : 2 * (TwistedOpen3.Setup.Z6 * P.W) = 2 * H0 P := by
    simp [H0, hH0z]
  rw [hlim] at hB
  have hlim_eq : Filter.limsup (fun K : ℕ => B P K x) atTop = 2 * H0 P :=
    hB.limsup_eq
  have hpos := H0_pos P
  refine ⟨x, hxW, ?_⟩
  show H0 P - η ≤ Filter.limsup (fun K : ℕ => B P K x) atTop
  rw [hlim_eq]
  linarith

end T7

end


/-! ===== merged from IntB.lean ===== -/


set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma integral_comp_U (P : PellData) (g : Torus → ℝ) :
    ∫ x, g (U P x) ∂μT2 = ∫ x, g x ∂μT2 := by
  have hmp : MeasurePreserving (UPEquiv P) μT2 μT2 := measurePreserving_U P
  exact hmp.integral_comp' g

lemma integral_comp_U_iter (P : PellData) (k : ℕ) (g : Torus → ℝ) :
    ∫ x, g ((U P)^[k] x) ∂μT2 = ∫ x, g x ∂μT2 := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
      have hstep : (fun x : Torus => g ((U P)^[k + 1] x)) =
          fun x => (fun y => g (U P y)) ((U P)^[k] x) := by
        funext x
        rw [Function.iterate_succ_apply']
      rw [hstep, ih (fun y => g (U P y)), integral_comp_U P g]

def sigTAddHom : Torus →+ Torus where
  toFun := sigT
  map_zero' := by ext <;> simp [sigT]
  map_add' := by
    intro x y
    ext <;> simp [sigT] <;> abel

lemma sigTAddHom_coe : ⇑sigTAddHom = sigT := rfl

lemma measurePreserving_sigT : MeasurePreserving sigT μT2 μT2 := by
  have hsurj : Function.Surjective ⇑sigTAddHom := by
    intro x
    refine ⟨sigT x, ?_⟩
    change sigT (sigT x) = x
    ext <;> simp [sigT]
  have h := AddMonoidHom.measurePreserving (μ := μT2) (ν := μT2)
    continuous_sigT hsurj (by simp)
  simpa [sigTAddHom_coe] using h

def sigTEquiv : Torus ≃ᵐ Torus where
  toFun := sigT
  invFun := sigT
  left_inv := by intro x; ext <;> simp [sigT]
  right_inv := by intro x; ext <;> simp [sigT]
  measurable_toFun := continuous_sigT.measurable
  measurable_invFun := continuous_sigT.measurable

lemma integral_comp_sigT (g : Torus → ℝ) :
    ∫ x, g (sigT x) ∂μT2 = ∫ x, g x ∂μT2 := by
  have hmp : MeasurePreserving (sigTEquiv) μT2 μT2 := measurePreserving_sigT
  exact hmp.integral_comp' g

lemma integrable_H (P : PellData) : Integrable (H P) μT2 := by
  refine Integrable.of_bound (continuous_H P).aestronglyMeasurable (zeta6 * P.W) ?_
  filter_upwards with x
  exact norm_H_le P x

lemma integral_re_H_zero (P : PellData) :
    ∫ x, (H P x).re ∂μT2 = 0 := by
  have h := integral_re (integrable_H P)
  rw [integral_H_zero P] at h
  simpa using h

lemma integrable_re_H_comp (P : PellData) (k : ℕ) :
    Integrable (fun x : Torus => (H P ((U P)^[k] x)).re) μT2 := by
  have hcont : Continuous (fun x : Torus => (H P ((U P)^[k] x)).re) :=
    Complex.continuous_re.comp ((continuous_H P).comp (continuous_U_iter P k))
  refine Integrable.of_bound hcont.aestronglyMeasurable (zeta6 * P.W) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)

lemma integrable_re_H_comp_sigT (P : PellData) (k : ℕ) :
    Integrable (fun x : Torus => (H P ((U P)^[k] (sigT x))).re) μT2 := by
  have hcont : Continuous (fun x : Torus => (H P ((U P)^[k] (sigT x))).re) :=
    Complex.continuous_re.comp ((continuous_H P).comp
      ((continuous_U_iter P k).comp continuous_sigT))
  refine Integrable.of_bound hcont.aestronglyMeasurable (zeta6 * P.W) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)

lemma integral_re_H_U_iter (P : PellData) (k : ℕ) :
    ∫ x, (H P ((U P)^[k] x)).re ∂μT2 = 0 := by
  rw [integral_comp_U_iter P k (fun y => (H P y).re)]
  exact integral_re_H_zero P

lemma integral_re_H_iter_sigT (P : PellData) (k : ℕ) :
    ∫ x, (H P ((U P)^[k] (sigT x))).re ∂μT2 = 0 := by
  simpa [Function.comp_def] using
    integral_comp_sigT (fun y : Torus => (H P ((U P)^[k] y)).re) |>.trans
      (integral_re_H_U_iter P k)

lemma integral_B_zero (P : PellData) (K : ℕ) :
    ∫ x : Torus, B P K x ∂μT2 = 0 := by
  by_cases hK : K = 0
  · subst K
    simp [B]
  · unfold B
    simp_rw [Complex.add_re]
    rw [integral_const_mul]
    rw [integral_finsetSum]
    · have hterm : ∀ k ∈ Finset.range K,
          ∫ a : Torus, ((H P ((U P)^[k] a)).re +
            (H P ((U P)^[k] (sigT a))).re) ∂μT2 = 0 := by
        intro k hk
        rw [integral_add (integrable_re_H_comp P k) (integrable_re_H_comp_sigT P k),
          integral_re_H_U_iter P k, integral_re_H_iter_sigT P k, add_zero]
      have hsum0 : (∑ k ∈ Finset.range K,
          ∫ a : Torus, ((H P ((U P)^[k] a)).re +
            (H P ((U P)^[k] (sigT a))).re) ∂μT2) = 0 :=
        Finset.sum_eq_zero hterm
      simp [hK, hsum0]
    · intro k hk
      have hcont : Continuous (fun x : Torus =>
          (H P ((U P)^[k] x)).re + (H P ((U P)^[k] (sigT x))).re) :=
        (Complex.continuous_re.comp ((continuous_H P).comp (continuous_U_iter P k))).add
          (Complex.continuous_re.comp ((continuous_H P).comp
            ((continuous_U_iter P k).comp continuous_sigT)))
      refine Integrable.of_bound hcont.aestronglyMeasurable
        (2 * (zeta6 * P.W)) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      have h1 : |(H P ((U P)^[k] x)).re| ≤ zeta6 * P.W :=
        le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)
      have h2 : |(H P ((U P)^[k] (sigT x))).re| ≤ zeta6 * P.W :=
        le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)
      calc |(H P ((U P)^[k] x)).re + (H P ((U P)^[k] (sigT x))).re|
          ≤ |(H P ((U P)^[k] x)).re| + |(H P ((U P)^[k] (sigT x))).re| := abs_add_le _ _
        _ ≤ 2 * (zeta6 * P.W) := by nlinarith

end T7

end


/-! ===== merged from Leta.lean ===== -/


set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

def gLiminf (P : PellData) (θ : Torus) : ℝ :=
  Filter.liminf (fun K : ℕ => B P K θ) atTop

lemma measurable_gLiminf (P : PellData) : Measurable (gLiminf P) := by
  unfold gLiminf
  exact Measurable.liminf (fun K : ℕ => (continuous_B P K).measurable)

lemma gLiminf_comp_U (P : PellData) : gLiminf P ∘ U P = gLiminf P := by
  funext θ
  exact liminf_B_U_eq P θ

lemma eventually_gt_half_of_liminf_B_eq (P : PellData) {θ : Torus} {c : ℝ}
    (h : gLiminf P θ = c) (hc : 0 < c) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K → c / 2 < B P K θ := by
  have h1 : atTop.IsCoboundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
    isCoboundedUnder_ge_of_eventually_le atTop
      (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).2)
  have h2 : atTop.IsBoundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
    isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).1)
  obtain ⟨x, hx1, hx2⟩ := exists_between (show c / 2 < c by linarith)
  have hxle : x ≤ gLiminf P θ := by rw [h]; exact le_of_lt hx2
  have hev : ∀ᶠ K : ℕ in atTop, c / 2 < B P K θ :=
    (Filter.le_liminf_iff h1 h2).mp hxle (c / 2) hx1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N, hN⟩

lemma gLiminf_ae_eq_const (P : PellData) :
    ∃ c : ℝ, gLiminf P =ᵐ[μT2] Function.const Torus c := by
  have hgm : AEStronglyMeasurable (gLiminf P) μT2 :=
    (measurable_gLiminf P).aestronglyMeasurable
  have hgeq : gLiminf P ∘ U P =ᵐ[μT2] gLiminf P :=
    Filter.Eventually.of_forall (fun θ => liminf_B_U_eq P θ)
  exact (ergodic_U P).ae_eq_const_of_ae_eq_comp_ae hgm hgeq

lemma gLiminf_const_le_zero (P : PellData) {c : ℝ}
    (hc : gLiminf P =ᵐ[μT2] Function.const Torus c) : c ≤ 0 := by
  by_contra hcpos
  push_neg at hcpos
  let C : ℝ := 2 * (zeta6 * P.W)
  have hC : 0 ≤ C := by
    have hz : (0:ℝ) < zeta6 := zeta6_pos
    have hW : 0 < P.W := P.W_pos
    dsimp [C]; positivity
  let δ : ℝ := c / (2 * (c + 2 * C + 1))
  have hden : 0 < c + 2 * C + 1 := by linarith
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδbound : δ * (c / 2 + C) < c / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < 2 * (c + 2*C + 1)) (by norm_num)]
    nlinarith
  let E : ℕ → Set Torus := fun N => {θ | ∀ K : ℕ, N ≤ K → c / 2 < B P K θ}
  have hEmeas : ∀ N, MeasurableSet (E N) := by
    intro N
    have hset : E N = ⋂ K : ℕ, ⋂ (_ : N ≤ K), {θ : Torus | c / 2 < B P K θ} := by
      ext θ
      simp [E]
    rw [hset]
    exact MeasurableSet.iInter (fun K =>
      MeasurableSet.iInter (fun hK =>
        (isOpen_lt continuous_const (continuous_B P K)).measurableSet))
  have hEmono : Monotone E := by
    intro N M hNM θ hθ K hK
    exact hθ K (le_trans hNM hK)
  have hcover : ∀ᵐ θ ∂μT2, θ ∈ ⋃ N, E N := by
    filter_upwards [hc] with θ hθ
    obtain ⟨N, hN⟩ := eventually_gt_half_of_liminf_B_eq P hθ hcpos
    exact Set.mem_iUnion.mpr ⟨N, hN⟩
  have hcompl0 : μT2 {θ : Torus | gLiminf P θ ≠ c} = 0 := by
    have hce : ∀ᵐ θ ∂μT2, gLiminf P θ = c := hc
    rwa [MeasureTheory.ae_iff] at hce
  have hmeas_eq : MeasurableSet {θ : Torus | gLiminf P θ = c} :=
    (measurableSet_singleton c).preimage (measurable_gLiminf P)
  have hfull : μT2.real {θ : Torus | gLiminf P θ = c} = 1 := by
    have hzeroReal : μT2.real {θ : Torus | gLiminf P θ ≠ c} = 0 := by
      rw [MeasureTheory.measureReal_eq_zero_iff]
      exact hcompl0
    have hcompSet : ({θ : Torus | gLiminf P θ = c}ᶜ) =
        {θ : Torus | gLiminf P θ ≠ c} := by ext θ; simp
    have hcompl := MeasureTheory.measureReal_compl (μ := μT2) hmeas_eq
    rw [hcompSet, MeasureTheory.probReal_univ] at hcompl
    linarith
  have hsubset : {θ : Torus | gLiminf P θ = c} ⊆ ⋃ N, E N := by
    intro θ hθ
    obtain ⟨N, hN⟩ := eventually_gt_half_of_liminf_B_eq P hθ hcpos
    exact Set.mem_iUnion.mpr ⟨N, hN⟩
  have hunionReal : μT2.real (⋃ N, E N) = 1 := by
    apply le_antisymm
    · have := MeasureTheory.measureReal_mono (μ := μT2) (s₁ := ⋃ N, E N) (s₂ := Set.univ)
        (Set.subset_univ _)
      simpa [MeasureTheory.probReal_univ] using this
    · have hsubm := MeasureTheory.measureReal_mono hsubset (measure_ne_top μT2 _)
      simpa [hfull] using hsubm
  have hENN := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μT2) hEmono
  have hunion_ne_top : μT2 (⋃ N, E N) ≠ ⊤ := by
    have hle : μT2 (⋃ N, E N) ≤ μT2 Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
    exact ne_top_of_le_ne_top (by simp) hle
  have hrealTend : Tendsto (fun N => μT2.real (E N)) atTop (𝓝 1) := by
    have hcomp := (ENNReal.tendsto_toReal hunion_ne_top).comp hENN
    have hval : (μT2 (⋃ N, E N)).toReal = 1 := by
      rw [MeasureTheory.measureReal_def] at hunionReal
      exact hunionReal
    simpa [Function.comp_def, MeasureTheory.measureReal_def, hval] using hcomp
  have hev : ∀ᶠ N : ℕ in atTop, 1 - δ < μT2.real (E N) :=
    (tendsto_order.1 hrealTend).1 (1 - δ) (by linarith)
  obtain ⟨N, hN⟩ := hev.exists
  let K := N
  have hKmem : E N = {θ : Torus | ∀ K : ℕ, N ≤ K → c / 2 < B P K θ} := rfl
  have hBint : Integrable (B P K) μT2 := by
    have hcont : Continuous (B P K) := continuous_B P K
    refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs]
    exact B_bound P K θ
  have hbound_global : ∀ θ : Torus, -C ≤ B P K θ := by
    intro θ
    have := (abs_le.mp (B_bound P K θ)).1
    dsimp [C] at this ⊢
    linarith
  have hset_lower : (c / 2) * μT2.real (E N) ≤ ∫ θ in E N, B P K θ ∂μT2 := by
    have hconst_int : IntegrableOn (fun _ : Torus => c / 2) (E N) μT2 :=
      integrableOn_const (by simp)
    have hB_int : IntegrableOn (B P K) (E N) μT2 := hBint.integrableOn
    calc (c / 2) * μT2.real (E N)
        = ∫ θ in E N, (c / 2) ∂μT2 := by
          rw [MeasureTheory.setIntegral_const]
          simp [smul_eq_mul, mul_comm]
      _ ≤ ∫ θ in E N, B P K θ ∂μT2 := by
          refine MeasureTheory.setIntegral_mono_on hconst_int hB_int (hEmeas N) ?_
          intro θ hθ
          exact le_of_lt (hθ K le_rfl)
  have hcompl_lower : -C * μT2.real (E N)ᶜ ≤ ∫ θ in (E N)ᶜ, B P K θ ∂μT2 := by
    have hconst_int : IntegrableOn (fun _ : Torus => -C) (E N)ᶜ μT2 :=
      integrableOn_const (by simp)
    have hB_int : IntegrableOn (B P K) (E N)ᶜ μT2 := hBint.integrableOn
    calc -C * μT2.real (E N)ᶜ
        = ∫ θ in (E N)ᶜ, (-C) ∂μT2 := by
          rw [MeasureTheory.setIntegral_const]
          simp [smul_eq_mul, mul_comm]
      _ ≤ ∫ θ in (E N)ᶜ, B P K θ ∂μT2 := by
          refine MeasureTheory.setIntegral_mono_on hconst_int hB_int (hEmeas N).compl ?_
          intro θ hθ
          exact hbound_global θ
  have hcompReal : μT2.real (E N)ᶜ = 1 - μT2.real (E N) := by
    have h := MeasureTheory.measureReal_compl (μ := μT2) (hEmeas N)
    rwa [MeasureTheory.probReal_univ] at h
  have hint_zero : ∫ θ : Torus, B P K θ ∂μT2 = 0 := integral_B_zero P K
  have hadd := MeasureTheory.integral_add_compl (μ := μT2) (f := B P K) (hEmeas N) hBint
  -- Combine
  have hcombine : (c / 2) * μT2.real (E N) - C * μT2.real (E N)ᶜ ≤ 0 := by
    rw [← hint_zero]
    rw [← hadd]
    linarith [hset_lower, hcompl_lower]
  rw [hcompReal] at hcombine
  have hp : 1 - δ < μT2.real (E N) := hN
  have : 0 < (c / 2) * (1 - δ) - C * (1 - (1 - δ)) := by
    have := hδbound
    nlinarith
  nlinarith

lemma Leta_measure_one (P : PellData) {η : ℝ} (hη : 0 < η) :
    μT2 (Leta P η) = 1 := by
  obtain ⟨c, hc⟩ := gLiminf_ae_eq_const P
  have hc0 : c ≤ 0 := gLiminf_const_le_zero P hc
  have hae : ∀ᵐ θ ∂μT2, gLiminf P θ ≤ η := by
    filter_upwards [hc] with θ hθ
    rw [hθ]
    exact le_trans hc0 hη.le
  have hcompl0 : μT2 {θ : Torus | ¬ gLiminf P θ ≤ η} = 0 := by
    rwa [MeasureTheory.ae_iff] at hae
  have hset : (Leta P η)ᶜ = {θ : Torus | ¬ gLiminf P θ ≤ η} := by
    ext θ
    simp [Leta, gLiminf]
  have hmeas : MeasurableSet (Leta P η) := (isGδ_liminf_le_B P η).measurableSet
  have hcompl : μT2 (Leta P η)ᶜ = 0 := by rwa [hset]
  have hsum := MeasureTheory.measure_add_measure_compl (μ := μT2) hmeas
  rw [hcompl, add_zero] at hsum
  simpa using hsum

lemma Leta_dense (P : PellData) {η : ℝ} (hη : 0 < η) : Dense (Leta P η) := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  by_contra h
  have hWpos : 0 < μT2 W := hW.measure_pos μT2 hWne
  have hsub : W ⊆ (Leta P η)ᶜ := by
    intro x hx hxL
    exact h ⟨x, hx, hxL⟩
  have hcompl0 : μT2 (Leta P η)ᶜ = 0 := by
    obtain ⟨c, hc⟩ := gLiminf_ae_eq_const P
    have hc0 : c ≤ 0 := gLiminf_const_le_zero P hc
    have hae : ∀ᵐ θ ∂μT2, gLiminf P θ ≤ η := by
      filter_upwards [hc] with θ hθ
      rw [hθ]
      exact le_trans hc0 hη.le
    have hzero : μT2 {θ : Torus | ¬ gLiminf P θ ≤ η} = 0 := by
      rwa [MeasureTheory.ae_iff] at hae
    have hset : (Leta P η)ᶜ = {θ : Torus | ¬ gLiminf P θ ≤ η} := by
      ext θ; simp [Leta, gLiminf]
    rwa [hset]
  have hWzero : μT2 W = 0 := MeasureTheory.measure_mono_null hsub hcompl0
  exact hWpos.ne' hWzero

lemma DivSet_eq_inter_components (P : PellData) :
    DivSet P = ⋂ n : ℕ, (Ueta P (1 / ((n : ℝ) + 1)) ∩
      Leta P (1 / ((n : ℝ) + 1))) := by
  ext θ
  simp only [DivSet, Ueta, Leta, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · rintro ⟨hsup, hinf⟩ n
    have hηpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    constructor
    · linarith
    · linarith
  · intro h
    constructor
    · by_contra hlt
      push_neg at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < H0 P - Filter.limsup
        (fun K : ℕ => B P K θ) atTop by linarith)
      have := (h n).1
      linarith
    · by_contra hgt
      push_neg at hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgt
      have := (h n).2
      linarith

lemma DivSet_isGδ (P : PellData) : IsGδ (DivSet P) := by
  rw [DivSet_eq_inter_components P]
  exact IsGδ.iInter (fun n => (isGδ_le_limsup_B P (H0 P - 1 / ((n : ℝ) + 1))).inter
    (isGδ_liminf_le_B P (1 / ((n : ℝ) + 1))))

lemma single_component_dense (P : PellData) (n : ℕ) :
    Dense (Ueta P (1 / ((n : ℝ) + 1)) ∩ Leta P (1 / ((n : ℝ) + 1))) := by
  have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hU : IsGδ (Ueta P (1 / ((n : ℝ) + 1))) :=
    isGδ_le_limsup_B P (H0 P - 1 / ((n : ℝ) + 1))
  have hL : IsGδ (Leta P (1 / ((n : ℝ) + 1))) :=
    isGδ_liminf_le_B P (1 / ((n : ℝ) + 1))
  have hUd : Dense (Ueta P (1 / ((n : ℝ) + 1))) := Ueta_dense P hη
  have hLd : Dense (Leta P (1 / ((n : ℝ) + 1))) := Leta_dense P hη
  have h := dense_iInter_of_Gδ (X := Torus) (ι := Bool)
    (f := fun b : Bool => if b then Ueta P (1 / ((n : ℝ) + 1))
      else Leta P (1 / ((n : ℝ) + 1)))
    (by intro b; cases b <;> assumption)
    (by intro b; cases b <;> assumption)
  convert h using 1
  ext x
  simp [Set.mem_iInter, Bool.forall_bool, and_comm]

lemma DivSet_dense (P : PellData) : Dense (DivSet P) := by
  rw [DivSet_eq_inter_components P]
  exact dense_iInter_of_Gδ
    (fun n => (isGδ_le_limsup_B P (H0 P - 1 / ((n : ℝ) + 1))).inter
      (isGδ_liminf_le_B P (1 / ((n : ℝ) + 1))))
    (fun n => single_component_dense P n)

end T7

end


/-! ===== merged from Final.lean ===== -/


set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma mem_S_iff_CesaroG {P : PellData} {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    ε ∈ TwistedOpen.S P.r ↔ ∃ C : ℝ,
      Tendsto (CesaroG (setupOfPell P) ε) atTop (𝓝 C) := by
  constructor
  · intro hS
    obtain ⟨L, hL⟩ := (TwistedOpen_S_iff P ε).mp hS
    refine ⟨L * (setupOfPell P).Delta, (amplitude_iff_CesaroG (setupOfPell P) hε L).mp hL⟩
  · rintro ⟨C, hC⟩
    refine (TwistedOpen_S_iff P ε).mpr ⟨C / (setupOfPell P).Delta, ?_⟩
    have hΔ : (setupOfPell P).Delta ≠ 0 := ne_of_gt (setupOfPell P).Delta_pos
    have hC' : Tendsto (CesaroG (setupOfPell P) ε) atTop
        (𝓝 ((C / (setupOfPell P).Delta) * (setupOfPell P).Delta)) := by
      simpa [div_mul_cancel₀ C hΔ] using hC
    exact (amplitude_iff_CesaroG (setupOfPell P) hε (C / (setupOfPell P).Delta)).mpr hC'

lemma not_mem_S_of_divSet (P : PellData) {θ : Torus} (hθ : θ ∈ DivSet P) :
    varepsilonTorus θ ∉ TwistedOpen.S P.r := by
  intro hS
  have hε : IsBoundedTwist (varepsilonTorus θ) := bounded_of_torus θ
  obtain ⟨C, hC⟩ := (mem_S_iff_CesaroG hε).mp hS
  have hB : Tendsto (fun K : ℕ => B P K θ) atTop (𝓝 C) := by
    refine hC.congr (fun K => ?_)
    exact (B_eq_CesaroG P θ K).symm
  have hsup : Filter.limsup (fun K : ℕ => B P K θ) atTop = C := hB.limsup_eq
  have hinf : Filter.liminf (fun K : ℕ => B P K θ) atTop = C := hB.liminf_eq
  have hH0 := H0_pos P
  have hsup_ge : H0 P ≤ Filter.limsup (fun K : ℕ => B P K θ) atTop := hθ.1
  have hinf_le : Filter.liminf (fun K : ℕ => B P K θ) atTop ≤ 0 := hθ.2
  rw [hsup] at hsup_ge
  rw [hinf] at hinf_le
  linarith

lemma torusChar_ptR_eq_exp (θ : ℝ × ℝ) (n : ℤ × ℤ) :
    torusChar (ptR θ) n =
      Complex.exp (2 * Real.pi * Complex.I *
        ((θ.1 * n.1 + θ.2 * n.2 : ℝ) : ℂ)) := by
  rw [torusChar_eq_fourier]
  have h1 : (fourier (T := 1) n.1 (ptR θ).1 : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (θ.1 : ℂ)) := by
    change (fourier (T := 1) n.1 (θ.1 : AddT) : ℂ) = _
    rw [fourier_coe_apply]
    norm_num
  have h2 : (fourier (T := 1) n.2 (ptR θ).2 : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (n.2 : ℂ) * (θ.2 : ℂ)) := by
    change (fourier (T := 1) n.2 (θ.2 : AddT) : ℂ) = _
    rw [fourier_coe_apply]
    norm_num
  rw [h1, h2, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma torusChar_ptR_re (θ : ℝ × ℝ) (n : ℤ × ℤ) :
    (torusChar (ptR θ) n).re =
      Real.cos (2 * Real.pi * (θ.1 * n.1 + θ.2 * n.2)) := by
  rw [torusChar_ptR_eq_exp]
  have h : (2 * Real.pi * Complex.I * ((θ.1 * n.1 + θ.2 * n.2 : ℝ) : ℂ)) =
      ((2 * Real.pi * (θ.1 * n.1 + θ.2 * n.2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

lemma exists_analytic_twist_not_mem_S (P : PellData) :
    ∃ w : ℝ × ℝ, (∃ F : ℝ × ℝ → ℝ,
        AnalyticOnNhd ℝ F Set.univ ∧
          ∀ n : ℤ × ℤ, Real.cos (2 * Real.pi * (w.1 * n.1 + w.2 * n.2)) = F (n.1, n.2)) ∧
      (fun n : ℤ × ℤ => Real.cos (2 * Real.pi * (w.1 * n.1 + w.2 * n.2))) ∉ TwistedOpen.S P.r := by
  have hne : (DivSet P).Nonempty := (DivSet_dense P).nonempty
  obtain ⟨θ, hθ⟩ := hne
  obtain ⟨w1, hw1⟩ := QuotientAddGroup.mk_surjective θ.1
  obtain ⟨w2, hw2⟩ := QuotientAddGroup.mk_surjective θ.2
  let w : ℝ × ℝ := (w1, w2)
  have hw : ptR w = θ := by
    ext
    · exact hw1
    · exact hw2
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    (2 * Real.pi * w1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * Real.pi * w2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hLapply : ∀ x : ℝ × ℝ, L x = 2 * Real.pi * (w1 * x.1 + w2 * x.2) := by
    intro x
    simp [L]
    ring
  let F : ℝ × ℝ → ℝ := fun x => Real.cos (L x)
  have hF : AnalyticOnNhd ℝ F Set.univ := by
    have hLin : AnalyticOnNhd ℝ L Set.univ := L.analyticOnNhd Set.univ
    have hcomp := (Real.analyticOnNhd_cos (s := Set.univ)).comp hLin
      (Set.mapsTo_univ L Set.univ)
    simpa [F, Function.comp_def] using hcomp
  let ε : ℤ × ℤ → ℝ := fun n => Real.cos (2 * Real.pi * (w1 * n.1 + w2 * n.2))
  have hεeq : ε = varepsilonTorus θ := by
    funext n
    unfold ε varepsilonTorus
    rw [← hw, torusChar_ptR_re]
  refine ⟨w, ⟨F, hF, fun n => ?_⟩, ?_⟩
  · simp only [F, hLapply, w]
  · have hεeq2 : (fun n : ℤ × ℤ => Real.cos (2 * Real.pi * (w.1 * n.1 + w.2 * n.2))) = ε := by
      funext n
      simp [ε, w]
    rw [hεeq2, hεeq]
    exact not_mem_S_of_divSet P hθ

end T7

end



set_option linter.unusedSectionVars false
set_option linter.dupNamespace false

open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

namespace T7
open TwistedTorus TwistedOpen3

/-! ## Bridge between the `TwistedOpen` definitions and the torus development -/

lemma ptR_sigmaDual (w : ℝ × ℝ) : ptR (TwistedOpen.sigmaDual w) = sigT (ptR w) := by
  ext <;> simp [ptR, TwistedOpen.sigmaDual, sigT]

lemma ptR_Uact (P : PellData) (w : ℝ × ℝ) :
    ptR (TwistedOpen.Uact P.D P.u P.v w) = U P (ptR w) := by
  apply Prod.ext
  · simp only [ptR, TwistedOpen.Uact, U, Prod.fst]
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
    congr 1
    simp only [zsmul_eq_mul]
  · simp only [ptR, TwistedOpen.Uact, U]
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
    congr 1
    simp only [zsmul_eq_mul]
    push_cast
    ring

lemma ptR_Uact_iter (P : PellData) (k : ℕ) (w : ℝ × ℝ) :
    ptR ((TwistedOpen.Uact P.D P.u P.v)^[k] w) = (U P)^[k] (ptR w) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ptR_Uact, ih]

lemma chi_eq_torusChar (θ : ℝ × ℝ) (n : ℤ × ℤ) :
    TwistedOpen.chi θ n = torusChar (ptR θ) n := by
  rw [torusChar_ptR_eq_exp]
  unfold TwistedOpen.chi
  congr 1
  push_cast
  ring

lemma epsTheta_eq_varepsilonTorus (θ : ℝ × ℝ) (n : ℤ × ℤ) :
    TwistedOpen.epsTheta θ n = varepsilonTorus (ptR θ) n := by
  simp only [TwistedOpen.epsTheta, varepsilonTorus, chi_eq_torusChar]

lemma fourier_coe_real (m : ℤ) (t : ℝ) :
    (fourier (T := 1) m ((t : ℝ) : AddT) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (t : ℂ))) := by
  rw [fourier_coe_apply]
  norm_num
  congr 1
  push_cast
  ring

lemma TwistedOpen_F_eq (t : ℝ) :
    TwistedOpen.F t = TwistedTorus.F ((t : ℝ) : AddT) := by
  let f : ℕ → ℂ := fun m => (TwistedTorus.fcoef m : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (t : ℂ)))
  have hsumm : Summable f := by
    refine Summable.of_norm_bounded (g := TwistedTorus.fcoef) TwistedTorus.summable_fcoef
      (fun m => ?_)
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (TwistedTorus.fcoef_nonneg m)]
    have hz : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (t : ℂ)) =
        (((2 * Real.pi * ((m : ℝ) * t)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hR : (∑' m : ℕ, (TwistedTorus.fcoef m : ℂ) *
      (fourier (T := 1) (m : ℤ) ((t : ℝ) : AddT) : ℂ)) = ∑' m : ℕ, f m := by
    refine tsum_congr (fun m => ?_)
    rw [fourier_coe_real]
    simp [f]
  have hL : TwistedOpen.F t = ∑' m : ℕ, f (m + 1) := by
    unfold TwistedOpen.F
    refine tsum_congr (fun m => ?_)
    dsimp [f, TwistedTorus.fcoef]
  have h0 : f 0 = 0 := by
    dsimp [f]
    simp [TwistedTorus.fcoef]
  rw [hL]
  unfold TwistedTorus.F
  rw [hR, hsumm.tsum_eq_zero_add, h0, zero_add]


/-- `H` evaluated at a real representative `θ ∈ ℝ²` via `ptR`. -/
def Hred (P : PellData) (x : ℝ × ℝ) : ℂ := H P (ptR x)

/-- `B_K` evaluated at a real representative `θ ∈ ℝ²` via `ptR`. -/
def Bred (P : PellData) (θ : ℝ × ℝ) (K : ℕ) : ℝ := B P K (ptR θ)

lemma pair_ptR_natToInt (x : ℝ × ℝ) (d : ℕ × ℕ) :
    pair (ptR x) (natToInt d) = ((x.1 * (d.1 : ℝ) + x.2 * (d.2 : ℝ) : ℝ) : AddT) := by
  simp only [pair, natToInt, ptR, Prod.fst, Prod.snd]
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
  congr 1
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- `H` in the vocabulary of `TwistedOpen`: the reduced-direction series with
`TwistedOpen.F` and `TwistedOpen.wO`. -/
lemma Hred_eq_tsum (P : PellData) (x : ℝ × ℝ) :
    Hred P x = ∑' d : ℕ × ℕ,
      if P.Reduced d then (P.w d : ℂ) *
        TwistedOpen.F (x.1 * (d.1 : ℝ) + x.2 * (d.2 : ℝ)) else 0 := by
  unfold Hred H Hterm
  refine tsum_congr (fun d => ?_)
  by_cases hd : P.Reduced d
  · simp only [hd, if_true]
    rw [TwistedOpen_F_eq, ← pair_ptR_natToInt]
  · simp [hd]

lemma natToInt_injective : Function.Injective natToInt := by
  intro a b h
  ext
  · simpa [natToInt] using congrArg Prod.fst h
  · simpa [natToInt] using congrArg Prod.snd h

/-- The finite-family definition `TwistedOpen.H` of `twisted_open_defs.lean` is the
finite partial sum of the infinite reduced-direction series `Hred`. -/
lemma Hred_finset_eq (P : PellData) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ d ∈ Q, P.Reduced d) (x : ℝ × ℝ) :
    (∑ d ∈ Q, (TwistedOpen.wO P.r (natToInt d) : ℂ) *
        TwistedOpen.F (x.1 * (d.1 : ℝ) + x.2 * (d.2 : ℝ)))
      = TwistedOpen.H P.r (Q.image natToInt) x := by
  unfold TwistedOpen.H
  rw [Finset.sum_image (fun a _ b _ h => natToInt_injective h)]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp [natToInt]

lemma w_eq_wO (P : PellData) (d : ℕ × ℕ) :
    P.w d = TwistedOpen.wO P.r (natToInt d) := by
  unfold PellData.w TwistedOpen.wO TwistedOpen.Q
  simp only [natToInt]
  have hQ : P.Q d = (d.1 : ℝ) ^ 2 - P.r ^ 2 * (d.2 : ℝ) ^ 2 := by
    simp [PellData.Q, P.r_sq]
  rw [hQ]
  push_cast
  ring

lemma Hred_eq_tsum_wO (P : PellData) (x : ℝ × ℝ) :
    Hred P x = ∑' d : ℕ × ℕ,
      if P.Reduced d then (TwistedOpen.wO P.r (natToInt d) : ℂ) *
        TwistedOpen.F (x.1 * (d.1 : ℝ) + x.2 * (d.2 : ℝ)) else 0 := by
  rw [Hred_eq_tsum]
  refine tsum_congr (fun d => ?_)
  by_cases hd : P.Reduced d <;> simp [hd, w_eq_wO P d]

lemma Bred_eq (P : PellData) (θ : ℝ × ℝ) (K : ℕ) :
    Bred P θ K = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      ((Hred P ((TwistedOpen.Uact P.D P.u P.v)^[k] θ)).re +
        (Hred P ((TwistedOpen.Uact P.D P.u P.v)^[k]
          (TwistedOpen.sigmaDual θ))).re) := by
  unfold Bred B Hred
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [ptR_Uact_iter, ptR_Uact_iter, ptR_sigmaDual]
  simp [Complex.add_re]

/-- If `B_K(θ)` converges to `L`, then `ε_θ ∈ S` with amplitude `Δ⁻¹ L`. -/
lemma hasAmplitude_of_tendsto_B (P : PellData) {θ : Torus} {L : ℝ}
    (hB : Tendsto (fun K : ℕ => B P K θ) atTop (𝓝 L)) :
    TwistedOpen.HasAmplitude P.r (varepsilonTorus θ) (P.Delta⁻¹ * L) := by
  have hε : IsBoundedTwist (varepsilonTorus θ) := bounded_of_torus θ
  have hCG : Tendsto (CesaroG (setupOfPell P) (varepsilonTorus θ)) atTop
      (𝓝 ((P.Delta⁻¹ * L) * (setupOfPell P).Delta)) := by
    rw [setup_Delta]
    have hΔ : P.Delta ≠ 0 := ne_of_gt (Delta_pos P)
    have : (P.Delta⁻¹ * L) * P.Delta = L := by field_simp
    rw [this]
    refine hB.congr (fun K => ?_)
    exact B_eq_CesaroG P θ K
  have h := (amplitude_iff_CesaroG (setupOfPell P) hε (P.Delta⁻¹ * L)).mpr hCG
  -- transport `setupOfPell P` back to `TwistedOpen.Phi P.r`
  unfold TwistedOpen.HasAmplitude
  have hEq : (fun T : ℝ => (setupOfPell P).Phi T (varepsilonTorus θ) / T) =
      (fun T : ℝ => TwistedOpen.Phi P.r T (varepsilonTorus θ) / T) := by
    funext T
    rw [setup_Phi_eq]
  rwa [hEq] at h

lemma U_iter_sigT_eq (P : PellData) (k : ℕ) (θ : Torus) :
    (U P)^[k] (sigT θ) = sigT ((Uinv P)^[k] θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, U_sigT, Function.iterate_succ_apply']

/-- **Theorem 5.7(ii)**: for a.e. `θ`, `B_K(θ) → 0`. -/
theorem ae_tendsto_B_zero (P : PellData) :
    ∀ᵐ θ ∂μT2, Tendsto (fun K : ℕ => B P K θ) atTop (𝓝 0) := by
  -- first average
  let f : Torus → ℝ := fun x => (H P x).re
  have hf_meas : Measurable f :=
    Complex.continuous_re.measurable.comp (continuous_H P).measurable
  have hf_bound : ∀ x, |f x| ≤ zeta6 * P.W := fun x =>
    le_trans (Complex.abs_re_le_norm _) (norm_H_le P x)
  have h1 := TestD4.ae_tendsto_birkhoffAverage_of_bounded (T := U P)
    (measurePreserving_U P) (ergodic_U P) hf_meas hf_bound
  have h1' : ∀ᵐ θ ∂μT2, Tendsto (fun K : ℕ =>
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (H P ((U P)^[k] θ)).re) atTop (𝓝 0) := by
    filter_upwards [h1] with θ hθ
    simpa [f, BirkhoffTO.bavg, BirkhoffTO.bsum, integral_re_H_zero P] using hθ
  -- second average (via `U⁻¹` and `σ`)
  let g : Torus → ℝ := fun x => (H P (sigT x)).re
  have hg_cont : Continuous (fun x => H P (sigT x)) :=
    (continuous_H P).comp continuous_sigT
  have hg_meas : Measurable g :=
    Complex.continuous_re.measurable.comp hg_cont.measurable
  have hg_bound : ∀ x, |g x| ≤ zeta6 * P.W := fun x =>
    le_trans (Complex.abs_re_le_norm _) (norm_H_le P (sigT x))
  have hg_int : ∫ x, g x ∂μT2 = 0 := by
    have h := integral_comp_sigT g
    have hsig2 : (fun x => g (sigT x)) = fun x => (H P x).re := by
      funext x; simp [g, sigT]
    rw [hsig2, integral_re_H_zero P] at h
    exact h.symm
  have hmpEquiv : MeasurePreserving (UPEquiv P) μT2 μT2 := measurePreserving_U P
  have hmpInv : MeasurePreserving (Uinv P) μT2 μT2 := by
    have h := MeasurePreserving.symm (UPEquiv P) hmpEquiv
    simpa [UPEquiv] using h
  have hergEquiv : Ergodic (UPEquiv P) μT2 := by
    simpa [UPEquiv] using ergodic_U P
  have hergInv : Ergodic (Uinv P) μT2 := by
    have h := Ergodic.symm hergEquiv
    simpa [UPEquiv] using h
  have h2 := TestD4.ae_tendsto_birkhoffAverage_of_bounded (T := Uinv P)
    hmpInv hergInv hg_meas hg_bound
  have h2' : ∀ᵐ θ ∂μT2, Tendsto (fun K : ℕ =>
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (H P ((U P)^[k] (sigT θ))).re) atTop (𝓝 0) := by
    filter_upwards [h2] with θ hθ
    have hEq : (fun K : ℕ => BirkhoffTO.bavg (Uinv P) g K θ) =
        fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          (H P ((U P)^[k] (sigT θ))).re := by
      funext K
      unfold BirkhoffTO.bavg BirkhoffTO.bsum
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp [g]
      rw [← U_iter_sigT_eq P k θ]
    rw [hEq] at hθ
    simpa [hg_int] using hθ
  -- combine
  filter_upwards [h1', h2'] with θ hθ1 hθ2
  have hsum := hθ1.add hθ2
  have hEq : (fun K : ℕ => B P K θ) = fun K : ℕ =>
      ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (H P ((U P)^[k] θ)).re +
       (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          (H P ((U P)^[k] (sigT θ))).re) := by
    funext K
    unfold B
    simp only [Complex.add_re, Finset.sum_add_distrib, mul_add]
  rw [hEq]
  simpa using hsum

/-- **Theorem 5.7(ii)**, in the vocabulary of `TwistedOpen`: for Lebesgue-a.e. `θ`,
`ε_θ ∈ S` and `a_η(ε_θ) = 0`. -/
theorem ae_mem_S_amp_zero (P : PellData) :
    ∀ᵐ θ ∂μT2, varepsilonTorus θ ∈ TwistedOpen.S P.r ∧
      TwistedOpen.HasAmplitude P.r (varepsilonTorus θ) 0 := by
  filter_upwards [ae_tendsto_B_zero P] with θ hB
  have hε : IsBoundedTwist (varepsilonTorus θ) := bounded_of_torus θ
  have hCG : Tendsto (CesaroG (setupOfPell P) (varepsilonTorus θ)) atTop (𝓝 0) := by
    refine hB.congr (fun K => ?_)
    exact B_eq_CesaroG P θ K
  refine ⟨(mem_S_iff_CesaroG hε).mpr ⟨0, hCG⟩, ?_⟩
  simpa using hasAmplitude_of_tendsto_B P hB


/-- The normalised functional `ρ(ε_θ) = (2H(0))⁻¹ lim_K B_K(θ)` of Corollary 5.6. -/
noncomputable def rhoTorus (P : PellData) (θ : Torus) : ℝ :=
  (2 * H0 P)⁻¹ * Filter.limUnder atTop (fun K : ℕ => B P K θ)

/-- **Theorem 5.7(i)**: rational characters are periodic and have an amplitude. -/
theorem thm_torus_i (P : PellData) {θ : Torus} (hθ : IsRationalTorus θ) :
    ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] θ = θ ∧ (U P)^[h] (sigT θ) = sigT θ ∧
      varepsilonTorus θ ∈ TwistedOpen.S P.r ∧
      TwistedOpen.HasAmplitude P.r (varepsilonTorus θ)
        ((P.Delta * (h : ℝ))⁻¹ *
          ∑ j ∈ Finset.range h, Bsummand P θ j) := by
  obtain ⟨h, hh1, hper, hperσ, hlim⟩ := rational_torus_convergence P hθ
  have hΔ : P.Delta ≠ 0 := ne_of_gt (Delta_pos P)
  set S : ℝ := ∑ j ∈ Finset.range h, Bsummand P θ j with hS
  -- `Sigma = Δ⁻¹ B`, so `B → h⁻¹ S`
  have hB' : Tendsto (fun K : ℕ => P.Delta⁻¹ * B P K θ) atTop
      (𝓝 (P.Delta⁻¹ * ((h : ℝ)⁻¹ * S))) := by
    refine hlim.congr' ?_
    exact Filter.Eventually.of_forall (fun K => Sigma_varepsilonTorus_eq P θ K)
  have hB : Tendsto (fun K : ℕ => B P K θ) atTop (𝓝 ((h : ℝ)⁻¹ * S)) := by
    have hTend := hB'.const_mul P.Delta
    have heq : (fun K : ℕ => P.Delta * (P.Delta⁻¹ * B P K θ)) =
        fun K : ℕ => B P K θ := by
      funext K
      field_simp
    rw [heq] at hTend
    have hlim' : P.Delta * (P.Delta⁻¹ * ((h : ℝ)⁻¹ * S)) = (h : ℝ)⁻¹ * S := by
      field_simp
    rwa [hlim'] at hTend
  have hAmp := hasAmplitude_of_tendsto_B P hB
  have hAmpEq : P.Delta⁻¹ * ((h : ℝ)⁻¹ * S) =
      (P.Delta * (h : ℝ))⁻¹ * S := by
    field_simp
  rw [hAmpEq] at hAmp
  exact ⟨h, hh1, hper, hperσ, ⟨_, hAmp⟩, hAmp⟩

/-- `θ_*` is not rational. -/
theorem thetaStar_not_rational (P : PellData) : ¬ IsRationalTorus (thetaStar P) := by
  intro hrat
  have hfin : IsOfFinAddOrder ((P.r / 2 : ℝ) : AddT) := by
    have h2 := hrat.2
    simpa [thetaStar, ptR] using h2
  rw [AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div] at hfin
  obtain ⟨q, hq⟩ := hfin
  have hq' : (q : ℝ) = P.r / 2 := by simpa using hq
  have hPr : P.r = 2 * (q : ℝ) := by rw [hq']; ring
  exact (PellData_irrational_r P) ⟨q + q, by
    push_cast
    rw [hPr]
    ring⟩

/-- **Theorem 5.7(iii)**: `θ_*` has `ρ(ε_{θ_*}) = 1`. -/
theorem thm_torus_iii (P : PellData) :
    ¬ IsRationalTorus (thetaStar P) ∧ rhoTorus P (thetaStar P) = 1 ∧
      TwistedOpen.HasAmplitude P.r (varepsilonTorus (thetaStar P))
        ((2 * H0 P) / P.Delta) := by
  have hBlim : Tendsto (fun K : ℕ => B P K (thetaStar P)) atTop (𝓝 (2 * H0 P)) := by
    have h := tendsto_B_thetaStar P
    have hz : TwistedOpen3.Setup.Z6 = zeta6 := rfl
    have hlim : 2 * (TwistedOpen3.Setup.Z6 * P.W) = 2 * H0 P := by
      simp [H0, hz]
    rwa [hlim] at h
  have hH0pos : 0 < H0 P := H0_pos P
  have hlimUnder : Filter.limUnder atTop (fun K : ℕ => B P K (thetaStar P)) = 2 * H0 P :=
    tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, hBlim⟩) hBlim
  have hrho : rhoTorus P (thetaStar P) = 1 := by
    unfold rhoTorus
    rw [hlimUnder]
    field_simp
  have hAmp := hasAmplitude_of_tendsto_B P hBlim
  have hAmpEq : P.Delta⁻¹ * (2 * H0 P) = (2 * H0 P) / P.Delta := by
    rw [div_eq_mul_inv, mul_comm]
  rw [hAmpEq] at hAmp
  exact ⟨thetaStar_not_rational P, hrho, hAmp⟩

/-- **Theorem 5.7(iv)**: the divergence set is a dense `G_δ` disjoint from `S`. -/
theorem thm_torus_iv (P : PellData) :
    IsGδ (DivSet P) ∧ Dense (DivSet P) ∧
      ∀ θ : Torus, θ ∈ DivSet P → varepsilonTorus θ ∉ TwistedOpen.S P.r :=
  ⟨DivSet_isGδ P, DivSet_dense P, fun θ hθ => not_mem_S_of_divSet P hθ⟩

/-- **Theorem 5.7**, bundled: additive characters (i)–(iv), with the `a_η` and `ρ`
normalisations of Corollary 5.6. -/
theorem thm_torus (P : PellData) :
    (∀ θ : Torus, IsRationalTorus θ →
      ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] θ = θ ∧ (U P)^[h] (sigT θ) = sigT θ ∧
        varepsilonTorus θ ∈ TwistedOpen.S P.r ∧
        TwistedOpen.HasAmplitude P.r (varepsilonTorus θ)
          ((P.Delta * (h : ℝ))⁻¹ *
            ∑ j ∈ Finset.range h, Bsummand P θ j)) ∧
    (∀ᵐ θ ∂μT2, varepsilonTorus θ ∈ TwistedOpen.S P.r ∧
      TwistedOpen.HasAmplitude P.r (varepsilonTorus θ) 0) ∧
    (¬ IsRationalTorus (thetaStar P) ∧ rhoTorus P (thetaStar P) = 1 ∧
      TwistedOpen.HasAmplitude P.r (varepsilonTorus (thetaStar P))
        ((2 * H0 P) / P.Delta)) ∧
    (IsGδ (DivSet P) ∧ Dense (DivSet P) ∧
      ∀ θ : Torus, θ ∈ DivSet P → varepsilonTorus θ ∉ TwistedOpen.S P.r) :=
  ⟨fun θ hθ => thm_torus_i P hθ, ae_mem_S_amp_zero P, thm_torus_iii P, thm_torus_iv P⟩

/-- **Theorem 5.7 in real coordinates**, using the vocabulary of `twisted_open_defs.lean`
(`epsTheta`, `Hred`, `Bred`, `Uact`, `sigmaDual`, `S`, `HasAmplitude`). -/
theorem thm_torus_real (P : PellData) :
    (∀ w : ℝ × ℝ, IsRationalTorus (ptR w) →
      ∃ h : ℕ, 1 ≤ h ∧
        ptR ((TwistedOpen.Uact P.D P.u P.v)^[h] w) = ptR w ∧
        ptR ((TwistedOpen.Uact P.D P.u P.v)^[h] (TwistedOpen.sigmaDual w)) =
          ptR (TwistedOpen.sigmaDual w) ∧
        TwistedOpen.epsTheta w ∈ TwistedOpen.S P.r ∧
        TwistedOpen.HasAmplitude P.r (TwistedOpen.epsTheta w)
          ((P.Delta * (h : ℝ))⁻¹ *
            ∑ j ∈ Finset.range h,
              (Hred P ((TwistedOpen.Uact P.D P.u P.v)^[j] w) +
                Hred P ((TwistedOpen.Uact P.D P.u P.v)^[j]
                  (TwistedOpen.sigmaDual w))).re)) ∧
    (∀ w : ℝ × ℝ, TwistedOpen.epsTheta w = varepsilonTorus (ptR w)) ∧
    (¬ IsRationalTorus (thetaStar P) ∧ rhoTorus P (thetaStar P) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hw' : IsRationalTorus (ptR w) := hw
    obtain ⟨h, hh1, hper, hperσ, hS, hAmp⟩ := thm_torus_i P hw'
    refine ⟨h, hh1, ?_, ?_, ?_, ?_⟩
    · -- ptR (Uact^[h] w) = ptR w
      rw [ptR_Uact_iter]
      exact hper
    · rw [ptR_Uact_iter, ptR_sigmaDual]
      exact hperσ
    · -- epsTheta w ∈ S
      have hfun : TwistedOpen.epsTheta w = varepsilonTorus (ptR w) :=
        funext (fun n => epsTheta_eq_varepsilonTorus w n)
      rw [hfun]
      exact hS
    · have hfun : TwistedOpen.epsTheta w = varepsilonTorus (ptR w) :=
        funext (fun n => epsTheta_eq_varepsilonTorus w n)
      rw [hfun]
      -- rewrite the sum in `Hred` form
      have hsum : (∑ j ∈ Finset.range h, Bsummand P (ptR w) j) =
          ∑ j ∈ Finset.range h,
            (Hred P ((TwistedOpen.Uact P.D P.u P.v)^[j] w) +
              Hred P ((TwistedOpen.Uact P.D P.u P.v)^[j]
                (TwistedOpen.sigmaDual w))).re := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        unfold Bsummand Hred
        rw [ptR_Uact_iter, ptR_Uact_iter, ptR_sigmaDual]
      rw [hsum] at hAmp
      exact hAmp
  · intro w
    funext n
    exact epsTheta_eq_varepsilonTorus w n
  · exact ⟨thetaStar_not_rational P, (thm_torus_iii P).2.1⟩

end T7
