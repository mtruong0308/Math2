import Mathlib

/-!
# No scale of slow variation

Formalisation of Theorem 6.1 (`thm:scale`) and Remark 6.2 (`rem:scale-means`)
of `results/tex/twisted-open.tex`, for the cone-restricted indefinite sum.

Main results:
* `exists_bounded_contDiff_interpolate` : on a strictly increasing unbounded
  sequence of real numbers, every bounded sequence is the restriction of a
  bounded `C^∞` function.
* `ladder_radius_strictMono_tendsto` : along a ladder `p_k = M^k d` the Euclidean
  radius `|p_k|` is strictly increasing and tends to infinity.
* `thm_scale` : for every strictly increasing continuous unbounded scale `v`
  and every bounded sequence `x`, there is a bounded `C^∞` twist `ε = F ∘ v`
  with `ε(p_k) = F(v(|p_k|)) = x_k` on every ladder.
* `abs_cO_succ_sub_le` and `not_exists_cO_alternating` : the running ladder
  means have increments bounded by `4 ζ(6) ‖ε‖_∞ / (K+1)`, so `x_K = (-1)^K`
  is not of the form `c_O(K)` for any bounded twist.
-/

open scoped BigOperators Topology ContDiff
open Filter

namespace TwistedOpen

/-! ## Definitions copied from `twisted_open_defs.lean` -/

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

/-- The diagonal `m`-ray of a direction `d`: `m d`, `m ≥ 1`. -/
def rayPoint (m : ℕ) (d : Pt) : Pt :=
  ((m : ℤ) * d.1, (m : ℤ) * d.2)

/-- The ray sum on the ladder through `d`. -/
noncomputable def gO (M σ : Pt → Pt) (ε : Twist) (d : Pt) (k : ℕ) : ℝ :=
  ∑' m : ℕ,
    (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      (ε (rayPoint (m + 1) ((M^[k]) d)) +
        ε (rayPoint (m + 1) (σ ((M^[k]) d))))

/-- The Cesàro average `c_O(K) = K⁻¹ Σ_{k < K} g_O(k)`. -/
noncomputable def cO (M σ : Pt → Pt) (ε : Twist) (d : Pt) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, gO M σ ε d k

/-- A bounded twist: `|ε(n)| ≤ C` for all `n`. -/
def BoundedTwist (ε : Twist) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Pt, |ε n| ≤ C

/-- A twist bounded by `C`. -/
def BoundedBy (C : ℝ) (ε : Twist) : Prop :=
  ∀ n : Pt, |ε n| ≤ C

/-! ## Smooth interpolation on a closed discrete sequence -/

/-- On a strictly increasing unbounded sequence of reals, every bounded sequence is
the restriction of a bounded `C^∞` function. -/
theorem exists_bounded_contDiff_interpolate
    (t : ℕ → ℝ) (ht : StrictMono t) (htend : Tendsto t atTop atTop)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |x k| ≤ C) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |F y| ≤ C) ∧
      ∀ k : ℕ, F (t k) = x k := by
  classical
  obtain ⟨C, hC0, hxC⟩ := hx
  -- The closed intervals around `t k` on which the bumps live.
  let a : ℕ → ℝ := fun k => if k = 0 then t 0 - 1 else (2 * t k + t (k - 1)) / 3
  let b : ℕ → ℝ := fun k => (2 * t k + t (k + 1)) / 3
  have ht_succ : ∀ k : ℕ, t k < t (k + 1) := fun k => ht (Nat.lt_succ_self k)
  have ha0 : a 0 = t 0 - 1 := by simp [a]
  have hasucc : ∀ k : ℕ, a (k + 1) = (2 * t (k + 1) + t k) / 3 := by
    intro k; simp [a]
  have ha_lt_t : ∀ k : ℕ, a k < t k := by
    intro k
    cases k with
    | zero => rw [ha0]; linarith
    | succ k =>
      rw [hasucc k]
      have := ht_succ k
      linarith
  have ht_lt_b : ∀ k : ℕ, t k < b k := by
    intro k
    have := ht_succ k
    simp only [b]
    linarith
  have hb_lt_a : ∀ k : ℕ, b k < a (k + 1) := by
    intro k
    rw [hasucc k]
    have := ht_succ k
    simp only [b]
    linarith
  have ha_strict : StrictMono a := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    exact (ha_lt_t k).trans ((ht_lt_b k).trans (hb_lt_a k))
  -- Radii of the bumps.
  let ρ : ℕ → ℝ := fun k => min (t k - a k) (b k - t k) / 2
  have hρ_pos : ∀ k : ℕ, 0 < ρ k := by
    intro k
    have h1 : 0 < t k - a k := sub_pos.mpr (ha_lt_t k)
    have h2 : 0 < b k - t k := sub_pos.mpr (ht_lt_b k)
    simp only [ρ]
    positivity
  let φ : ∀ k : ℕ, ContDiffBump (t k) := fun k =>
    { rIn := ρ k / 2
      rOut := ρ k
      rIn_pos := by linarith [hρ_pos k]
      rIn_lt_rOut := by linarith [hρ_pos k] }
  have hφ_smooth : ∀ k : ℕ, ContDiff ℝ ∞ (φ k) := by
    intro k
    exact (φ k).contDiff (n := ⊤)
  have hφ_support : ∀ k : ℕ, ∀ y : ℝ, φ k y ≠ 0 → a k < y ∧ y < b k := by
    intro k y hy
    have hmem : y ∈ Function.support (φ k) := hy
    rw [(φ k).support_eq, Metric.mem_ball, Real.dist_eq] at hmem
    have habs : |y - t k| < ρ k := hmem
    have hpk1 : 0 < t k - a k := sub_pos.mpr (ha_lt_t k)
    have hpk2 : 0 < b k - t k := sub_pos.mpr (ht_lt_b k)
    have h1 : ρ k ≤ t k - a k := by
      simp only [ρ]
      have hmin : min (t k - a k) (b k - t k) ≤ t k - a k := min_le_left _ _
      linarith
    have h2 : ρ k ≤ b k - t k := by
      simp only [ρ]
      have hmin : min (t k - a k) (b k - t k) ≤ b k - t k := min_le_right _ _
      linarith
    rw [abs_lt] at habs
    constructor <;> linarith
  have hφ_disjoint : ∀ k j : ℕ, k ≠ j → ∀ y : ℝ, φ k y ≠ 0 → φ j y = 0 := by
    intro k j hkj y hyk
    rcases lt_or_gt_of_ne hkj with hlt | hlt
    · by_contra hyj
      have hk := hφ_support k y hyk
      have hj := hφ_support j y hyj
      have hka : a (k + 1) ≤ a j := ha_strict.monotone (Nat.succ_le_of_lt hlt)
      have hgap : b k < a j := (hb_lt_a k).trans_le hka
      linarith [hk.2, hj.1]
    · by_contra hyj
      have hk := hφ_support k y hyk
      have hj := hφ_support j y hyj
      have hja : a (j + 1) ≤ a k := ha_strict.monotone (Nat.succ_le_of_lt hlt)
      have hgap : b j < a k := (hb_lt_a j).trans_le hja
      linarith [hj.2, hk.1]
  -- The interpolating function.
  let F : ℝ → ℝ := fun y => ∑' k : ℕ, x k * (φ k) y
  have hF_on : ∀ K : ℕ, ∀ z : ℝ, z < t K →
      F z = ∑ k ∈ Finset.range (K + 1), x k * (φ k) z := by
    intro K z hz
    apply tsum_eq_sum
    intro k hk
    have hk' : K + 1 ≤ k := by
      simpa [Finset.mem_range] using hk
    have hkpos : 1 ≤ k := by omega
    have hza : t K < a k := by
      have hk1 : K ≤ k - 1 := by omega
      have hmono : t K ≤ t (k - 1) := ht.monotone hk1
      have hprev : t (k - 1) < a k := by
        cases k with
        | zero => omega
        | succ m =>
          -- k = m + 1
          simp only [Nat.add_sub_cancel]
          rw [hasucc m]
          have := ht_succ m
          linarith
      linarith
    have hzero : φ k z = 0 := by
      by_contra hne
      have hmem := hφ_support k z hne
      linarith [hmem.1]
    simp [hzero]
  have hF_smooth : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    -- choose K with y < t K
    obtain ⟨K, hK⟩ : ∃ K : ℕ, y < t K := by
      have := (tendsto_atTop.1 htend) (y + 1)
      obtain ⟨K, hK⟩ := eventually_atTop.1 this
      exact ⟨K, by have := hK K le_rfl; linarith⟩
    have hfin : ContDiff ℝ ∞ (fun z : ℝ => ∑ k ∈ Finset.range (K + 1), x k * (φ k) z) := by
      apply ContDiff.sum
      intro k hk
      exact contDiff_const.mul (hφ_smooth k)
    have hF_eq : F =ᶠ[𝓝 y] (fun z : ℝ => ∑ k ∈ Finset.range (K + 1), x k * (φ k) z) := by
      have hopen : Set.Iio (t K) ∈ 𝓝 y := isOpen_Iio.mem_nhds hK
      filter_upwards [hopen] with z hz
      exact hF_on K z hz
    exact hfin.contDiffAt.congr_of_eventuallyEq hF_eq
  refine ⟨F, hF_smooth, ?_, ?_⟩
  · -- boundedness by C
    refine ⟨C, hC0, fun y => ?_⟩
    -- at most one bump is nonzero at y
    have hAtMost : ∀ k j : ℕ, φ k y ≠ 0 → φ j y ≠ 0 → k = j := by
      intro k j hk hj
      by_contra hkj
      exact hj (hφ_disjoint k j hkj y hk)
    -- F y equals x k * φ k y for the unique index with φ k y ≠ 0, or 0
    by_cases hex : ∃ k : ℕ, φ k y ≠ 0
    · obtain ⟨k, hk⟩ := hex
      have hsum : F y = x k * (φ k) y := by
        simp only [F]
        rw [tsum_eq_sum (s := {k}) (f := fun j : ℕ => x j * (φ j) y)]
        · simp
        · intro j hj
          have hjk : j ≠ k := by simpa using hj
          have hφj : φ j y = 0 := hφ_disjoint k j (Ne.symm hjk) y hk
          simp [hφj]
      rw [hsum, abs_mul]
      have hφle : |(φ k) y| ≤ 1 := by
        rw [abs_of_nonneg (φ k).nonneg]
        exact (φ k).le_one
      have hxle : |x k| ≤ C := hxC k
      calc |x k| * |(φ k) y| ≤ C * 1 := by
            apply mul_le_mul hxle hφle (abs_nonneg _) hC0
        _ = C := mul_one C
    · push Not at hex
      have hsum : F y = 0 := by
        simp [F, hex]
      rw [hsum, abs_zero]
      exact hC0
  · intro k
    -- value at the nodes
    have hsum : F (t k) = x k * (φ k) (t k) := by
      simp only [F]
      rw [tsum_eq_sum (s := {k}) (f := fun j : ℕ => x j * (φ j) (t k))]
      · simp
      · intro j hj
        have hjk : j ≠ k := by simpa using hj
        have hkval : (φ k) (t k) = 1 := by
          apply (φ k).one_of_mem_closedBall
          simp [Metric.mem_closedBall, (φ k).rIn_pos.le]
        have hφj : φ j (t k) = 0 :=
          hφ_disjoint k j (Ne.symm hjk) (t k) (by rw [hkval]; exact one_ne_zero)
        simp [hφj]
    have hφk : (φ k) (t k) = 1 := by
      apply (φ k).one_of_mem_closedBall
      simp [Metric.mem_closedBall, (φ k).rIn_pos.le]
    rw [hsum, hφk, mul_one]

/-! ## The ladder radius grows strictly and tends to infinity -/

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


/-! ## Theorem 6.1 (`thm:scale`) -/

/-- The abstract form of Theorem 6.1 (`thm:scale`): if a ladder `p_k = M^k d` has
strictly increasing unbounded Euclidean radius, then every bounded sequence is
the profile of a bounded `C^∞` twist `ε = F ∘ w` along the ladder. -/
theorem thm_scale_of_radius
    (M : Pt → Pt) (d : Pt)
    (hr : StrictMono (fun k : ℕ => radius ((M^[k]) d)) ∧
      Tendsto (fun k : ℕ => radius ((M^[k]) d)) atTop atTop)
    (w : ℝ → ℝ)
    (hw_mono : StrictMonoOn w (Set.Ici (0 : ℝ)))
    (hw_cont : ContinuousOn w (Set.Ici (0 : ℝ)))
    (hw_unb : ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B ≤ w t)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |x k| ≤ C) :
    ∃ (F : ℝ → ℝ) (ε : Twist),
      ContDiff ℝ ∞ F ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |F t| ≤ C) ∧
      (∀ n : Pt, ε n = F (w (radius n))) ∧
      BoundedTwist ε ∧
      (∀ k : ℕ, ε ((M^[k]) d) = x k) ∧
      (∀ k : ℕ, F (w (radius ((M^[k]) d))) = x k) := by
  have _ := hw_cont
  obtain ⟨hr_strict, hr_tend⟩ := hr
  -- `w ∘ radius` is strictly increasing and unbounded, hence tends to infinity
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
  -- interpolate the sequence `x` by a bounded smooth function on `ℝ`
  obtain ⟨F, hF_smooth, hF_bound, hF_vals⟩ :=
    exists_bounded_contDiff_interpolate t ht_strict ht_tend x hx
  -- the twist attached to `F`
  let ε : Twist := fun n => F (w (radius n))
  obtain ⟨C, hC0, hFC⟩ := hF_bound
  have hε_bound : BoundedTwist ε := by
    refine ⟨C, hC0, fun n => ?_⟩
    exact hFC (w (radius n))
  refine ⟨F, ε, hF_smooth, ⟨C, hC0, hFC⟩, ?_, hε_bound, ?_, ?_⟩
  · intro n
    rfl
  · intro k
    exact hF_vals k
  · intro k
    exact hF_vals k

/-- Theorem 6.1 (`thm:scale`) for a `√D`-ladder: no scale of slow variation
controls the values of a twist along a ladder.  For every strictly increasing
continuous unbounded scale `w : [0,∞) → ℝ` and every bounded sequence `(x_k)`,
there is a bounded `C^∞` twist `ε = F ∘ w` with `ε(p_k) = F(w(|p_k|)) = x_k`
on the ladder `p_k = M^k d`. -/
theorem thm_scale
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
    ∃ (F : ℝ → ℝ) (ε : Twist),
      ContDiff ℝ ∞ F ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |F t| ≤ C) ∧
      (∀ n : Pt, ε n = F (w (radius n))) ∧
      BoundedTwist ε ∧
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
  exact thm_scale_of_radius (Mact D u v) d
    (ladder_radius_strictMono_tendsto D u v hD hu2 hv d hd1pos hd2pos)
    w hw_mono hw_cont hw_unb x hx

/-- Theorem 6.1 (`thm:scale`) for a `φ`-ladder `p_k = Mphi^k d`, with `d` a
reduced direction at `φ` in the sense of Theorem 7.1. -/
theorem thm_scale_phi
    (d : Pt) (hd : IsReducedPhi d)
    (w : ℝ → ℝ)
    (hw_mono : StrictMonoOn w (Set.Ici (0 : ℝ)))
    (hw_cont : ContinuousOn w (Set.Ici (0 : ℝ)))
    (hw_unb : ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B ≤ w t)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |x k| ≤ C) :
    ∃ (F : ℝ → ℝ) (ε : Twist),
      ContDiff ℝ ∞ F ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |F t| ≤ C) ∧
      (∀ n : Pt, ε n = F (w (radius n))) ∧
      BoundedTwist ε ∧
      (∀ k : ℕ, ε ((Mphi^[k]) d) = x k) ∧
      (∀ k : ℕ, F (w (radius ((Mphi^[k]) d))) = x k) := by
  have hd2 : 0 < d.2 := hd.2.1
  have hd1 : 0 < d.1 := lt_of_lt_of_le hd2 hd.2.2.1
  exact thm_scale_of_radius Mphi d (ladder_radius_phi_strictMono_tendsto d hd1 hd2)
    w hw_mono hw_cont hw_unb x hx

/-! ## Remark 6.2 (`rem:scale-means`): the increments of the running means -/

/-- `ζ(6) = Σ_{m ≥ 1} m⁻⁶`, indexed by `m + 1`. -/
noncomputable def zeta6 : ℝ :=
  ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))

lemma summable_zeta6_weight :
    Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 6)
  have hbase' : Summable (fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) := by
    simp [zpow_neg]
  exact (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-6 : ℤ)) 1).mpr hbase'

lemma zeta6_nonneg : 0 ≤ zeta6 := by
  unfold zeta6
  exact tsum_nonneg (fun m => by positivity)

/-- Uniform bound on a ray sum: `|g_O(k)| ≤ 2 ζ(6) ‖ε‖_∞`. -/
lemma abs_gO_le (M σ : Pt → Pt) {C : ℝ} (hC : 0 ≤ C) {ε : Twist}
    (hε : BoundedBy C ε) (d : Pt) (k : ℕ) :
    |gO M σ ε d k| ≤ 2 * zeta6 * C := by
  have _ := hC
  classical
  unfold gO
  let wt : ℕ → ℝ := fun m => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))
  let term : ℕ → ℝ := fun m =>
    wt m * (ε (rayPoint (m + 1) ((M^[k]) d)) +
      ε (rayPoint (m + 1) (σ ((M^[k]) d))))
  have hwt_nonneg : ∀ m : ℕ, 0 ≤ wt m := by
    intro m
    simp only [wt]
    positivity
  have hsum_wt : Summable wt := by
    simpa [wt] using summable_zeta6_weight
  have hbound : ∀ m : ℕ, |term m| ≤ (2 * C) * wt m := by
    intro m
    have h1 : |ε (rayPoint (m + 1) ((M^[k]) d)) +
        ε (rayPoint (m + 1) (σ ((M^[k]) d)))| ≤ 2 * C := by
      calc |ε (rayPoint (m + 1) ((M^[k]) d)) +
            ε (rayPoint (m + 1) (σ ((M^[k]) d)))|
          ≤ |ε (rayPoint (m + 1) ((M^[k]) d))| +
            |ε (rayPoint (m + 1) (σ ((M^[k]) d)))| := abs_add_le _ _
        _ ≤ C + C := add_le_add (hε _) (hε _)
        _ = 2 * C := by ring
    calc |term m| = wt m * |ε (rayPoint (m + 1) ((M^[k]) d)) +
          ε (rayPoint (m + 1) (σ ((M^[k]) d)))| := by
          simp only [term, abs_mul, abs_of_nonneg (hwt_nonneg m)]
      _ ≤ wt m * (2 * C) :=
          mul_le_mul_of_nonneg_left h1 (hwt_nonneg m)
      _ = (2 * C) * wt m := by ring
  have hsum_abs : Summable (fun m : ℕ => |term m|) :=
    Summable.of_nonneg_of_le (fun m => abs_nonneg _) hbound (hsum_wt.mul_left (2 * C))
  calc |∑' m : ℕ, term m|
      ≤ ∑' m : ℕ, |term m| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := term) hsum_abs
    _ ≤ ∑' m : ℕ, (2 * C) * wt m :=
        Summable.tsum_le_tsum hbound hsum_abs (hsum_wt.mul_left (2 * C))
    _ = (2 * C) * ∑' m : ℕ, wt m := tsum_mul_left
    _ = 2 * zeta6 * C := by
        simp only [wt, zeta6]
        ring

/-- Uniform bound on the Cesàro means: `|c_O(K)| ≤ 2 ζ(6) ‖ε‖_∞`. -/
lemma abs_cO_le (M σ : Pt → Pt) {C : ℝ} (hC : 0 ≤ C) {ε : Twist}
    (hε : BoundedBy C ε) (d : Pt) (K : ℕ) :
    |cO M σ ε d K| ≤ 2 * zeta6 * C := by
  by_cases hK : K = 0
  · subst hK
    have hb : 0 ≤ 2 * zeta6 * C := by nlinarith [zeta6_nonneg, hC]
    simpa [cO] using hb
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    unfold cO
    rw [abs_mul, abs_inv, abs_of_nonneg hKpos.le]
    have hsum_le : |∑ k ∈ Finset.range K, gO M σ ε d k| ≤ (K : ℝ) * (2 * zeta6 * C) := by
      calc |∑ k ∈ Finset.range K, gO M σ ε d k|
          ≤ ∑ k ∈ Finset.range K, |gO M σ ε d k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K, (2 * zeta6 * C) := by
            apply Finset.sum_le_sum
            intro k hk
            exact abs_gO_le M σ hC hε d k
        _ = (K : ℝ) * (2 * zeta6 * C) := by simp
    have hnonneg : 0 ≤ 2 * zeta6 * C := by nlinarith [zeta6_nonneg, hC]
    calc (K : ℝ)⁻¹ * |∑ k ∈ Finset.range K, gO M σ ε d k|
        ≤ (K : ℝ)⁻¹ * ((K : ℝ) * (2 * zeta6 * C)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hKpos.le)
      _ = 2 * zeta6 * C := by field_simp

/-- The elementary identity `c_O(K+1) - c_O(K) = (g_O(K) - c_O(K)) / (K+1)`. -/
theorem cO_succ_sub (M σ : Pt → Pt) (ε : Twist) (d : Pt) (K : ℕ) :
    cO M σ ε d (K + 1) - cO M σ ε d K =
      (gO M σ ε d K - cO M σ ε d K) / (K + 1) := by
  unfold cO
  rw [Finset.sum_range_succ]
  push_cast
  by_cases hK : K = 0
  · subst hK
    simp
  · have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hKne, hK1]
    ring

/-- Remark 6.2 (`rem:scale-means`): the increments of the running ladder means
are bounded by `4 ζ(6) ‖ε‖_∞ / (K+1)`. -/
theorem abs_cO_succ_sub_le (M σ : Pt → Pt) {C : ℝ} (hC : 0 ≤ C) {ε : Twist}
    (hε : BoundedBy C ε) (d : Pt) (K : ℕ) :
    |cO M σ ε d (K + 1) - cO M σ ε d K| ≤ 4 * zeta6 * C / (K + 1) := by
  rw [cO_succ_sub, abs_div]
  have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  rw [abs_of_pos hK1pos]
  have hnonneg : 0 ≤ zeta6 := zeta6_nonneg
  have hg : |gO M σ ε d K| ≤ 2 * zeta6 * C := abs_gO_le M σ hC hε d K
  have hc : |cO M σ ε d K| ≤ 2 * zeta6 * C := abs_cO_le M σ hC hε d K
  have hdiff : |gO M σ ε d K - cO M σ ε d K| ≤ 4 * zeta6 * C := by
    calc |gO M σ ε d K - cO M σ ε d K|
        ≤ |gO M σ ε d K| + |cO M σ ε d K| := abs_sub _ _
      _ ≤ 2 * zeta6 * C + 2 * zeta6 * C := add_le_add hg hc
      _ = 4 * zeta6 * C := by ring
  calc |gO M σ ε d K - cO M σ ε d K| / ((K : ℝ) + 1)
      ≤ (4 * zeta6 * C) / ((K : ℝ) + 1) :=
        div_le_div_of_nonneg_right hdiff hK1pos.le

/-- `x_K = (-1)^K` is not of the form `c_O(K)` for any bounded twist `ε`. -/
theorem not_exists_cO_alternating (M σ : Pt → Pt) (d : Pt) :
    ¬ ∃ ε : Twist, BoundedTwist ε ∧
      ∀ K : ℕ, cO M σ ε d K = (-1 : ℝ) ^ K := by
  rintro ⟨ε, ⟨C, hC0, hC⟩, hε⟩
  -- choose K large enough that 4 ζ(6) C / (K+1) < 2
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 ≤ K ∧ 4 * zeta6 * C / (K + 1) < 2 := by
    have hz : 0 ≤ 4 * zeta6 * C := by nlinarith [zeta6_nonneg, hC0]
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * zeta6 * C)
    refine ⟨max 1 n, le_max_left _ _, ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((max 1 n : ℕ) : ℝ) + 1)]
    have hn' : 2 * zeta6 * C < (n : ℝ) := hn
    have hle : (n : ℝ) ≤ ((max 1 n : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 n
    nlinarith
  have hstep := abs_cO_succ_sub_le M σ hC0 hC d K
  have heq1 : cO M σ ε d (K + 1) = (-1 : ℝ) ^ (K + 1) := hε (K + 1)
  have heq0 : cO M σ ε d K = (-1 : ℝ) ^ K := hε K
  have hdiff : |cO M σ ε d (K + 1) - cO M σ ε d K| = 2 := by
    rw [heq1, heq0]
    have hpow : (-1 : ℝ) ^ (K + 1) - (-1 : ℝ) ^ K = -2 * (-1 : ℝ) ^ K := by
      rw [pow_succ]
      ring
    rw [hpow, abs_mul]
    have habs : |(-1 : ℝ) ^ K| = 1 := by
      rw [abs_pow]
      simp
    rw [habs, mul_one]
    norm_num
  rw [hdiff] at hstep
  linarith [hK.2, hstep]


end TwistedOpen

/-! ## Axiom audit -/

#print axioms TwistedOpen.exists_bounded_contDiff_interpolate
#print axioms TwistedOpen.ladder_radius_strictMono_tendsto
#print axioms TwistedOpen.thm_scale_of_radius
#print axioms TwistedOpen.thm_scale
#print axioms TwistedOpen.thm_scale_phi
#print axioms TwistedOpen.abs_gO_le
#print axioms TwistedOpen.abs_cO_le
#print axioms TwistedOpen.cO_succ_sub
#print axioms TwistedOpen.abs_cO_succ_sub_le
#print axioms TwistedOpen.not_exists_cO_alternating
