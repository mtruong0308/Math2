/-
  The abstract ladder of Proposition 14.2 (`thm:ladder`) of `results/tex/rapidity.tex`.

  Content:  a unit orbit of a real quadratic `r` meets the chamber in a ray
  `{(p_k, q_k) : k ≥ 0}` with Jacobi invariant `m_𝒪`, rapidity `η_k` spaced by
  `Δ = log ε`, weight `w_k = (p_k² - r²q_k²)^{-3} → w_𝒪` geometrically, and near-null
  coordinate `ξ_k = q_k(p_k - r q_k) ↑ L_𝒪`.  Proposition 14.2 says that the Cesàro mean
  of the `ξ`-truncated staircase `ξ_k ≤ C` has a limit, but a strictly smaller one:

    (1/T) Σ_{k : ξ_k ≤ C, η_k < T} w_k  →  w_𝒪/Δ  if L_𝒪 ≤ C,   and  → 0  if C < L_𝒪,

  because `ξ_k ↑ L_𝒪` keeps all but finitely many points of the orbit in the first case and
  only finitely many in the second.  This file proves that alternative, per orbit, with
  explicit bounds, sums it over a finite family of orbits, proves the resulting strict
  deficit `(1/Δ) Σ_{L_𝒪 ≤ C} w_𝒪 < (1/Δ) Σ_𝒪 w_𝒪`, and shows that the deficit is not
  recovered by any `T` but is recovered by `C → ∞` (monotone convergence of the orbit sum).

  What is *not* here, and is analysis rather than algebra: the interchange of the `T → ∞`
  limit with the sum over infinitely many orbits (step (b) of the paper's proof, which needs
  the orbit-counting bound `#{𝒪 : m_𝒪 ∈ [X, 2X)} = O(X)`).  Over a finite family the
  interchange is proved; over a countable family the ladder limit is stated for the orbit-sum
  amplitude `(1/Δ) Σ_{L_𝒪 ≤ C} w_𝒪` directly, not for `lim Φ/C`.
-/
import Mathlib

open Filter Finset
open scoped Topology BigOperators

namespace RapidityLadder

/-! ## 1. The rapidity clock

`idx η T` is the least `k` with `T ≤ η k`; for strictly increasing `η` the ladder points with
rapidity `< T` are exactly `k < idx η T`. -/

/-- The first index whose rapidity reaches `T`. -/
noncomputable def idx (η : ℕ → ℝ) (hunb : ∀ T : ℝ, ∃ k, T ≤ η k) (T : ℝ) : ℕ :=
  Nat.find (hunb T)

lemma idx_spec (η : ℕ → ℝ) (hunb : ∀ T : ℝ, ∃ k, T ≤ η k) (T : ℝ) :
    T ≤ η (idx η hunb T) := Nat.find_spec (hunb T)

lemma idx_min (η : ℕ → ℝ) (hunb : ∀ T : ℝ, ∃ k, T ≤ η k) {T : ℝ} {k : ℕ}
    (hk : k < idx η hunb T) : η k < T := by
  by_contra h
  exact absurd (Nat.find_min' (hunb T) (not_lt.mp h)) (not_le.mpr hk)

lemma lt_idx_iff (η : ℕ → ℝ) (hunb : ∀ T : ℝ, ∃ k, T ≤ η k) (hη : StrictMono η)
    (T : ℝ) (k : ℕ) : k < idx η hunb T ↔ η k < T := by
  refine ⟨idx_min η hunb, fun h => ?_⟩
  by_contra hk
  have h1 : η (idx η hunb T) ≤ η k := hη.monotone (not_lt.mp hk)
  linarith [idx_spec η hunb T]

/-- The clock `idx η ·` tends to infinity: a strictly increasing unbounded `η` passes every
level. -/
lemma tendsto_idx_atTop (η : ℕ → ℝ) (hunb : ∀ T : ℝ, ∃ k, T ≤ η k) (hη : StrictMono η) :
    Tendsto (fun T : ℝ => idx η hunb T) atTop atTop := by
  rw [tendsto_atTop]
  intro n
  rcases Nat.eq_zero_or_pos n with h | hn
  · subst h
    exact Eventually.of_forall (fun T => Nat.zero_le _)
  · filter_upwards [eventually_gt_atTop (η (n - 1))] with T hT
    have h : n - 1 < idx η hunb T := (lt_idx_iff η hunb hη T (n - 1)).2 hT
    omega

lemma tendsto_nat_sub_one_atTop {α : Type*} {l : Filter α} {f : α → ℕ}
    (hf : Tendsto f l atTop) : Tendsto (fun x => f x - 1) l atTop := by
  rw [tendsto_atTop] at hf ⊢
  intro n
  filter_upwards [hf (n + 1)] with x hx
  omega

/-- `(f x - 1)/f x → 1` for `f x → ∞`. -/
lemma tendsto_nat_sub_one_div_self {α : Type*} {l : Filter α} {f : α → ℕ}
    (hf : Tendsto f l atTop) : Tendsto (fun x => ((f x - 1 : ℕ) : ℝ) / (f x : ℝ)) l (𝓝 1) := by
  have hcast : Tendsto (fun x => ((f x : ℕ) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hf
  have hinv : Tendsto (fun x => (((f x : ℕ) : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have h1 : Tendsto (fun x => 1 - (((f x : ℕ) : ℝ))⁻¹) l (𝓝 (1 - 0)) := hinv.const_sub 1
  have h2 : Tendsto (fun x => 1 - (((f x : ℕ) : ℝ))⁻¹) l (𝓝 1) := by simpa using h1
  refine h2.congr' ?_
  filter_upwards [hf.eventually (eventually_ge_atTop 1)] with x hx
  have hx' : (1 : ℕ) ≤ f x := hx
  rw [Nat.cast_sub hx', Nat.cast_one]
  have hne : ((f x : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℕ) < f x := lt_of_lt_of_le Nat.zero_lt_one hx'
    exact_mod_cast Nat.pos_iff_ne_zero.mp this
  field_simp

/-- **The clock ratio**: if the rapidity gaps converge to `Δ`, the number of ladder points
below `T` is asymptotic to `T/Δ`. -/
theorem tendsto_idx_div (η : ℕ → ℝ) (hunb : ∀ T : ℝ, ∃ k, T ≤ η k) (hη : StrictMono η)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hdiv : Tendsto (fun k : ℕ => η k / (k : ℝ)) atTop (𝓝 Δ)) :
    Tendsto (fun T : ℝ => (idx η hunb T : ℝ) / T) atTop (𝓝 Δ⁻¹) := by
  have hidx := tendsto_idx_atTop η hunb hη
  -- the reciprocal ratio `T / idx T → Δ`, by squeezing between consecutive gaps
  have hupper : Tendsto (fun T : ℝ => η (idx η hunb T) / (idx η hunb T : ℝ)) atTop (𝓝 Δ) :=
    hdiv.comp hidx
  have hlower' : Tendsto
      (fun T : ℝ => η (idx η hunb T - 1) / ((idx η hunb T - 1 : ℕ) : ℝ)) atTop (𝓝 Δ) :=
    hdiv.comp (tendsto_nat_sub_one_atTop hidx)
  have hratio : Tendsto
      (fun T : ℝ => ((idx η hunb T - 1 : ℕ) : ℝ) / (idx η hunb T : ℝ)) atTop (𝓝 1) :=
    tendsto_nat_sub_one_div_self hidx
  have hlower : Tendsto (fun T : ℝ => η (idx η hunb T - 1) / (idx η hunb T : ℝ)) atTop (𝓝 Δ) := by
    have hmul := hlower'.mul hratio
    have hmul' : Tendsto (fun T : ℝ => η (idx η hunb T - 1) / ((idx η hunb T - 1 : ℕ) : ℝ)
        * (((idx η hunb T - 1 : ℕ) : ℝ) / (idx η hunb T : ℝ))) atTop (𝓝 Δ) := by
      simpa using hmul
    refine hmul'.congr' ?_
    filter_upwards [hidx.eventually (eventually_ge_atTop 2)] with T hT
    have hT' : (2 : ℕ) ≤ idx η hunb T := hT
    have hne : ((idx η hunb T - 1 : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℕ) < idx η hunb T - 1 := by omega
      exact_mod_cast Nat.pos_iff_ne_zero.mp this
    have hne2 : ((idx η hunb T : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℕ) < idx η hunb T := by omega
      exact_mod_cast Nat.pos_iff_ne_zero.mp this
    field_simp
  -- squeeze `η (idx-1)/idx ≤ T/idx ≤ η idx/idx`
  have hbound : Tendsto (fun T : ℝ => T / (idx η hunb T : ℝ)) atTop (𝓝 Δ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [hidx.eventually (eventually_ge_atTop 1)] with T hT
      have hT' : (1 : ℕ) ≤ idx η hunb T := hT
      have hpos : (0 : ℝ) < (idx η hunb T : ℝ) := by
        exact_mod_cast hT'
      have h1 : idx η hunb T - 1 < idx η hunb T := by omega
      have h2 : η (idx η hunb T - 1) < T := idx_min η hunb h1
      exact div_le_div_of_nonneg_right (le_of_lt h2) (le_of_lt hpos)
    · filter_upwards [hidx.eventually (eventually_ge_atTop 1)] with T hT
      have hT' : (1 : ℕ) ≤ idx η hunb T := hT
      have hpos : (0 : ℝ) < (idx η hunb T : ℝ) := by exact_mod_cast hT'
      exact div_le_div_of_nonneg_right (idx_spec η hunb T) (le_of_lt hpos)
  -- invert
  have hinv := hbound.inv₀ (ne_of_gt hΔ)
  refine hinv.congr' ?_
  filter_upwards [hidx.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0 : ℝ)] with T hT hT0
  have hT' : (1 : ℕ) ≤ idx η hunb T := hT
  have hpos : (0 : ℝ) < (idx η hunb T : ℝ) := by exact_mod_cast hT'
  have hne : T / (idx η hunb T : ℝ) ≠ 0 := by
    have : T ≠ 0 := ne_of_gt hT0
    positivity
  field_simp

/-! ## 2. The untruncated staircase

Along one orbit the weights `w_k = (p_k² - r²q_k²)^{-3}` converge to `w_𝒪` geometrically,
`|w_k - w_𝒪| ≤ A ρ^k`.  Then the mean weight up to the clock is `w_𝒪/Δ`. -/

/-- Geometric control of the partial sums of the weight errors. -/
lemma abs_sum_sub_le {w : ℕ → ℝ} {wlim A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hw : ∀ k, |w k - wlim| ≤ A * ρ ^ k) (n : ℕ) :
    |∑ k ∈ range n, (w k - wlim)| ≤ A * (1 - ρ)⁻¹ := by
  have hsum : Summable (fun k : ℕ => A * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left A
  calc |∑ k ∈ range n, (w k - wlim)| ≤ ∑ k ∈ range n, |w k - wlim| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range n, A * ρ ^ k := Finset.sum_le_sum (fun k _ => hw k)
    _ ≤ A * (1 - ρ)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hρ0 hρ1, ← tsum_mul_left]
        exact hsum.sum_le_tsum (range n) (fun i _ => mul_nonneg hA (pow_nonneg hρ0 i))

lemma sum_range_eq (w : ℕ → ℝ) (wlim : ℝ) (n : ℕ) :
    ∑ k ∈ range n, w k = (n : ℝ) * wlim + ∑ k ∈ range n, (w k - wlim) := by
  have h : ∑ k ∈ range n, w k = ∑ k ∈ range n, (wlim + (w k - wlim)) :=
    Finset.sum_congr rfl (fun k _ => by ring)
  rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The untruncated staircase.**  `(1/T) Σ_{k < idx η T} w_k → w_𝒪/Δ`. -/
theorem tendsto_orbit_staircase {Δ A ρ : ℝ} (hΔ : 0 < Δ) (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {η : ℕ → ℝ} {hunb : ∀ T : ℝ, ∃ k, T ≤ η k} (hη : StrictMono η)
    (hdiv : Tendsto (fun k : ℕ => η k / (k : ℝ)) atTop (𝓝 Δ))
    {w : ℕ → ℝ} {wlim : ℝ} (hw : ∀ k, |w k - wlim| ≤ A * ρ ^ k) :
    Tendsto (fun T : ℝ => (1 / T) * ∑ k ∈ range (idx η hunb T), w k) atTop (𝓝 (wlim / Δ)) := by
  have hB : 0 ≤ A * (1 - ρ)⁻¹ := by
    have : (0:ℝ) < 1 - ρ := by linarith
    positivity
  -- the error term divided by `T` vanishes
  have herr : Tendsto
      (fun T : ℝ => (1 / T) * ∑ k ∈ range (idx η hunb T), (w k - wlim)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    change Tendsto (fun T : ℝ => |1 / T * ∑ k ∈ range (idx η hunb T), (w k - wlim)|)
      atTop (𝓝 0)
    have hBdiv : Tendsto (fun T : ℝ => (A * (1 - ρ)⁻¹) / T) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds (x := A * (1 - ρ)⁻¹) |>.div_atTop
        (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => (0:ℝ)) (h := fun T : ℝ => (A * (1 - ρ)⁻¹) / T)
      tendsto_const_nhds hBdiv ?_ ?_
    · exact Eventually.of_forall (fun T => abs_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hE := abs_sum_sub_le hA hρ0 hρ1 hw (idx η hunb T)
      have hEq : |(1 / T) * ∑ k ∈ range (idx η hunb T), (w k - wlim)|
          = |∑ k ∈ range (idx η hunb T), (w k - wlim)| / T := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / T)]
        ring
      rw [hEq]
      exact div_le_div_of_nonneg_right hE (le_of_lt hT)
  -- the count term
  have hcount : Tendsto (fun T : ℝ => wlim * ((idx η hunb T : ℝ) / T)) atTop
      (𝓝 (wlim * Δ⁻¹)) :=
    (tendsto_idx_div η hunb hη hΔ hdiv).const_mul wlim
  have hmain : Tendsto (fun T : ℝ => wlim * ((idx η hunb T : ℝ) / T)
      + (1 / T) * ∑ k ∈ range (idx η hunb T), (w k - wlim)) atTop (𝓝 (wlim * Δ⁻¹ + 0)) :=
    hcount.add herr
  have hEq : (fun T : ℝ => (1 / T) * ∑ k ∈ range (idx η hunb T), w k)
      = (fun T : ℝ => wlim * ((idx η hunb T : ℝ) / T)
          + (1 / T) * ∑ k ∈ range (idx η hunb T), (w k - wlim)) := by
    funext T
    rw [sum_range_eq w wlim (idx η hunb T)]
    simp only [div_eq_mul_inv]
    ring
  rw [hEq, div_eq_mul_inv]
  simpa using hmain

/-! ## 3. The ξ-ladder

The near-null coordinate of the paper is `ξ_k = q_k (p_k - r q_k)`, and along an orbit it
increases to `L_𝒪 = m_𝒪/(r - r')`.  Truncating at `ξ ≤ C` therefore keeps the whole ray when
`L_𝒪 ≤ C` and only an initial segment when `C < L_𝒪`, where an initial segment does not
survive division by `T`. -/

/-- **Ladder, kept orbits** (`L_𝒪 ≤ C`): the truncation is vacuous. -/
theorem tendsto_truncated_staircase_keep {Δ A ρ : ℝ} (hΔ : 0 < Δ) (hA : 0 ≤ A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {η : ℕ → ℝ} {hunb : ∀ T : ℝ, ∃ k, T ≤ η k} (hη : StrictMono η)
    (hdiv : Tendsto (fun k : ℕ => η k / (k : ℝ)) atTop (𝓝 Δ))
    {w : ℕ → ℝ} {wlim : ℝ} (hw : ∀ k, |w k - wlim| ≤ A * ρ ^ k)
    {ξ : ℕ → ℝ} {L C : ℝ} (hξle : ∀ k, ξ k ≤ L) (hLC : L ≤ C) :
    Tendsto (fun T : ℝ => (1 / T) * ∑ k ∈ (range (idx η hunb T)).filter (fun k => ξ k ≤ C), w k)
      atTop (𝓝 (wlim / Δ)) := by
  have hfun : (fun T : ℝ => (1 / T) * ∑ k ∈ (range (idx η hunb T)).filter (fun k => ξ k ≤ C), w k)
      = (fun T : ℝ => (1 / T) * ∑ k ∈ range (idx η hunb T), w k) := by
    funext T
    have hspec : (range (idx η hunb T)).filter (fun k => ξ k ≤ C) = range (idx η hunb T) :=
      Finset.filter_true_of_mem (fun k _ => le_trans (hξle k) hLC)
    rw [hspec]
  rw [hfun]
  exact tendsto_orbit_staircase hΔ hA hρ0 hρ1 hη hdiv hw

/-- **Ladder, dropped orbits** (`C < L_𝒪`): only finitely many points survive, so the mean
weight is `0` — the orbit's full share `w_𝒪/Δ` is lost. -/
theorem tendsto_truncated_staircase_drop
    {η : ℕ → ℝ} {hunb : ∀ T : ℝ, ∃ k, T ≤ η k} (hη : StrictMono η)
    {w : ℕ → ℝ} {ξ : ℕ → ℝ} {L C : ℝ} (hξ : Tendsto ξ atTop (𝓝 L)) (hCL : C < L) :
    Tendsto (fun T : ℝ => (1 / T) * ∑ k ∈ (range (idx η hunb T)).filter (fun k => ξ k ≤ C), w k)
      atTop (𝓝 0) := by
  -- eventually `ξ k > C`
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ≥ N, ¬ ξ k ≤ C := by
    have hmid : C < (C + L) / 2 ∧ (C + L) / 2 < L := by constructor <;> linarith
    have hev : ∀ᶠ k : ℕ in atTop, (C + L) / 2 < ξ k := hξ.eventually (Ioi_mem_nhds hmid.2)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, fun k hk => not_le.mpr (lt_trans hmid.1 (hN k hk))⟩
  -- the kept set stabilises
  have hstab : ∀ n ≥ N, (range n).filter (fun k => ξ k ≤ C) = (range N).filter (fun k => ξ k ≤ C) := by
    intro n hn
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hpk⟩
      refine ⟨?_, hpk⟩
      by_contra h
      exact hN k (not_lt.mp h) hpk
    · rintro ⟨hk, hpk⟩
      exact ⟨lt_of_lt_of_le hk hn, hpk⟩
  have hconst : Tendsto
      (fun T : ℝ => (1 / T) * ∑ k ∈ (range N).filter (fun k => ξ k ≤ C), w k) atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun T : ℝ => (∑ k ∈ (range N).filter (fun k => ξ k ≤ C), w k) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    refine h1.congr' (Eventually.of_forall (fun T => ?_))
    simp only [div_eq_mul_inv]
    ring
  refine hconst.congr' ?_
  filter_upwards [tendsto_idx_atTop η hunb hη |>.eventually (eventually_ge_atTop N)] with T hT
  rw [hstab (idx η hunb T) hT]

/-- **Proposition 14.2 (`thm:ladder`), per orbit.**  For a strictly increasing unbounded clock
`η_k` with `η_k/k → Δ`, geometric weights `w_k → w_𝒪`, and a monotone near-null coordinate
`ξ_k ↑ L_𝒪`, the `ξ`-truncated staircase has Cesàro limit `w_𝒪/Δ` when the orbit is kept
(`L_𝒪 ≤ C`) and `0` when it is dropped (`C < L_𝒪`). -/
theorem tendsto_truncated_staircase {Δ A ρ : ℝ} (hΔ : 0 < Δ) (hA : 0 ≤ A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {η : ℕ → ℝ} {hunb : ∀ T : ℝ, ∃ k, T ≤ η k} (hη : StrictMono η)
    (hdiv : Tendsto (fun k : ℕ => η k / (k : ℝ)) atTop (𝓝 Δ))
    {w : ℕ → ℝ} {wlim : ℝ} (hw : ∀ k, |w k - wlim| ≤ A * ρ ^ k)
    {ξ : ℕ → ℝ} {L C : ℝ} (hξmono : Monotone ξ) (hξ : Tendsto ξ atTop (𝓝 L)) :
    Tendsto (fun T : ℝ => (1 / T) * ∑ k ∈ (range (idx η hunb T)).filter (fun k => ξ k ≤ C), w k)
      atTop (𝓝 (if L ≤ C then wlim / Δ else 0)) := by
  by_cases hLC : L ≤ C
  · have := tendsto_truncated_staircase_keep (hunb := hunb) hΔ hA hρ0 hρ1 hη hdiv hw
      (w := w) (ξ := ξ) (L := L) (C := C) (fun k => hξmono.ge_of_tendsto hξ k) hLC
    simpa only [if_pos hLC] using this
  · have := tendsto_truncated_staircase_drop (hunb := hunb) hη (w := w) (ξ := ξ)
      (L := L) (C := C) hξ (not_le.mp hLC)
    simpa only [if_neg hLC] using this

/-- **A truncation that keeps a tail of the ray is harmless.**  Any per-orbit cut-off that keeps
all but finitely many points leaves the slope `w_𝒪/Δ` unchanged — this is the paper's "the
truncation that is harmless is [not by ξ]" side of the dichotomy: a norm cut-off keeps whole
orbits (or whole tails), while the near-null cut-off removes the tail. -/
theorem tendsto_mean_of_keeps_tail {Δ A ρ : ℝ} (hΔ : 0 < Δ) (hA : 0 ≤ A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {η : ℕ → ℝ} {hunb : ∀ T : ℝ, ∃ k, T ≤ η k} (hη : StrictMono η)
    (hdiv : Tendsto (fun k : ℕ => η k / (k : ℝ)) atTop (𝓝 Δ))
    {w : ℕ → ℝ} {wlim : ℝ} (hw : ∀ k, |w k - wlim| ≤ A * ρ ^ k)
    {kept : ℕ → Prop} [DecidablePred kept] (hK : ∃ K, ∀ k ≥ K, kept k) :
    Tendsto (fun T : ℝ => (1 / T) * ∑ k ∈ (range (idx η hunb T)).filter kept, w k)
      atTop (𝓝 (wlim / Δ)) := by
  obtain ⟨K, hK⟩ := hK
  -- only the first `K` points can ever be removed
  have hcompl : ∀ n : ℕ, (range n).filter (fun k => ¬ kept k) ⊆ range K := by
    intro n k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    by_contra h
    exact hk.2 (hK k (not_lt.mp h))
  have hB : ∀ n : ℕ, |∑ k ∈ (range n).filter (fun k => ¬ kept k), w k|
      ≤ ∑ k ∈ range K, |w k| := by
    intro n
    calc |∑ k ∈ (range n).filter (fun k => ¬ kept k), w k|
        ≤ ∑ k ∈ (range n).filter (fun k => ¬ kept k), |w k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range K, |w k| :=
          Finset.sum_le_sum_of_subset_of_nonneg (hcompl n) (fun k _ _ => abs_nonneg _)
  have h0 : (0 : ℝ) ≤ ∑ k ∈ range K, |w k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  -- the removed part has vanishing mean
  have hrem : Tendsto
      (fun T : ℝ => (1 / T) * ∑ k ∈ (range (idx η hunb T)).filter (fun k => ¬ kept k), w k)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    change Tendsto (fun T : ℝ =>
      |1 / T * ∑ k ∈ (range (idx η hunb T)).filter (fun k => ¬ kept k), w k|) atTop (𝓝 0)
    have hb : Tendsto (fun T : ℝ => (∑ k ∈ range K, |w k|) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => (0:ℝ)) (h := fun T : ℝ => (∑ k ∈ range K, |w k|) / T)
      tendsto_const_nhds hb (Eventually.of_forall (fun T => abs_nonneg _)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hEq : |1 / T * ∑ k ∈ (range (idx η hunb T)).filter (fun k => ¬ kept k), w k|
        = |∑ k ∈ (range (idx η hunb T)).filter (fun k => ¬ kept k), w k| / T := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / T)]
      ring
    rw [hEq]
    exact div_le_div_of_nonneg_right (hB (idx η hunb T)) (le_of_lt hT)
  have hmain := (tendsto_orbit_staircase (hunb := hunb) hΔ hA hρ0 hρ1 hη hdiv hw).sub hrem
  have hsplit : ∀ T : ℝ, (1 / T) * ∑ k ∈ (range (idx η hunb T)).filter kept, w k
      = (1 / T) * ∑ k ∈ range (idx η hunb T), w k
        - (1 / T) * ∑ k ∈ (range (idx η hunb T)).filter (fun k => ¬ kept k), w k := by
    intro T
    have hs := Finset.sum_filter_add_sum_filter_not (range (idx η hunb T)) kept w
    have h2 := congrArg (fun x : ℝ => (1 / T) * x) hs
    rw [mul_add] at h2
    linarith
  have hmain' : Tendsto (fun T : ℝ => (1 / T) * ∑ k ∈ range (idx η hunb T), w k
        - (1 / T) * ∑ k ∈ (range (idx η hunb T)).filter (fun k => ¬ kept k), w k)
      atTop (𝓝 (wlim / Δ)) := by
    simpa using hmain
  refine Tendsto.congr' ?_ hmain'
  exact Eventually.of_forall (fun T => (hsplit T).symm)


/-! ## 4. Finitely many orbits: the truncated amplitude and the strict deficit

Summing the per-orbit law over a finite family gives the paper's limit
`(1/Δ) Σ_{L_𝒪 ≤ C} w_𝒪`, and if any orbit is dropped with positive weight the limit is
*strictly* below the untruncated one — `a_η` is not computed by any near-null truncation below
`sup_𝒪 L_𝒪`. -/

/-- **Proposition 14.2 over a finite family of orbits.** -/
theorem tendsto_truncated_family {m : ℕ} {Δ A ρ : ℝ} (hΔ : 0 < Δ) (hA : 0 ≤ A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (η : Fin m → ℕ → ℝ) (hunb : ∀ i, ∀ T : ℝ, ∃ k, T ≤ η i k)
    (hη : ∀ i, StrictMono (η i))
    (hdiv : ∀ i, Tendsto (fun k : ℕ => η i k / (k : ℝ)) atTop (𝓝 Δ))
    (w : Fin m → ℕ → ℝ) (wlim : Fin m → ℝ)
    (hw : ∀ i k, |w i k - wlim i| ≤ A * ρ ^ k)
    (ξ : Fin m → ℕ → ℝ) (L : Fin m → ℝ) (C : ℝ)
    (hξmono : ∀ i, Monotone (ξ i)) (hξ : ∀ i, Tendsto (ξ i) atTop (𝓝 (L i))) :
    Tendsto (fun T : ℝ => (1 / T) * ∑ i : Fin m,
        ∑ k ∈ (range (idx (η i) (hunb i) T)).filter (fun k => ξ i k ≤ C), w i k)
      atTop (𝓝 ((1 / Δ) * ∑ i ∈ univ.filter (fun i => L i ≤ C), wlim i)) := by
  have hper : ∀ i : Fin m, Tendsto
      (fun T : ℝ => (1 / T) *
        ∑ k ∈ (range (idx (η i) (hunb i) T)).filter (fun k => ξ i k ≤ C), w i k)
      atTop (𝓝 (if L i ≤ C then wlim i / Δ else 0)) :=
    fun i => tendsto_truncated_staircase hΔ hA hρ0 hρ1 (hη i) (hdiv i) (hw i) (hξmono i) (hξ i)
  have hsum := tendsto_finsetSum (univ : Finset (Fin m)) (fun i _ => hper i)
  have hval : (∑ i : Fin m, (if L i ≤ C then wlim i / Δ else 0))
      = (1 / Δ) * ∑ i ∈ univ.filter (fun i => L i ≤ C), wlim i := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [div_eq_mul_inv, mul_comm]
  have hfun : (fun T : ℝ => (1 / T) * ∑ i : Fin m,
        ∑ k ∈ (range (idx (η i) (hunb i) T)).filter (fun k => ξ i k ≤ C), w i k)
      =ᶠ[atTop] (fun T : ℝ => ∑ i : Fin m, (1 / T) *
        ∑ k ∈ (range (idx (η i) (hunb i) T)).filter (fun k => ξ i k ≤ C), w i k) :=
    Eventually.of_forall (fun T => by simp only [Finset.mul_sum])
  rw [show ((1 / Δ) * ∑ i ∈ univ.filter (fun i => L i ≤ C), wlim i)
      = (∑ i : Fin m, (if L i ≤ C then wlim i / Δ else 0)) from hval.symm]
  exact Tendsto.congr' hfun.symm hsum

/-- **The strict deficit.**  If the family drops an orbit of positive weight (`C < L j`) then
the near-null truncated amplitude is strictly below the untruncated one. -/
theorem truncated_family_lt_full {m : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (wlim : Fin m → ℝ) (L : Fin m → ℝ) (C : ℝ)
    (hpos : ∀ i, 0 < wlim i) (hdrop : ∃ j, C < L j) :
    (1 / Δ) * ∑ i ∈ univ.filter (fun i => L i ≤ C), wlim i
      < (1 / Δ) * ∑ i : Fin m, wlim i := by
  have hlt : (∑ i ∈ univ.filter (fun i => L i ≤ C), wlim i) < ∑ i : Fin m, wlim i := by
    rw [Finset.sum_filter]
    refine Finset.sum_lt_sum (fun i _ => ?_) ?_
    · by_cases h : L i ≤ C <;> simp [h, le_of_lt (hpos i)]
    · obtain ⟨j, hj⟩ := hdrop
      exact ⟨j, Finset.mem_univ j, by simp [not_le.mpr hj, hpos j]⟩
  exact mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hΔ)

/-- The `C`-truncated orbit-sum amplitude as a function of the cutoff. -/
noncomputable def ladderAmp (Δ : ℝ) (w L : ℕ → ℝ) (C : ℝ) : ℝ :=
  (1 / Δ) * ∑' n, if L n ≤ C then w n else 0


/-! ## 4b. Countably many orbits: the interchange of the Cesàro limit with the orbit sum

The finite-family theorem is the `T → ∞` limit of a finite sum.  For infinitely many orbits the
paper needs its step (b): the per-orbit remainder `O(w_𝒪)` is *uniform* in `T`, so the remainders
sum.  That uniformity is the hypothesis `hbound` below; with it, Tannery's theorem
(`tendsto_tsum_of_dominated_convergence`) gives the printed limit over all orbits. -/

/-- **Proposition 14.2 (`thm:ladder`) over countably many orbits.**  Given the uniform
remainder bound of the paper's step (b) — `|mean_𝒪(T)| ≤ bound_𝒪` with `Σ bound_𝒪 < ∞` — the
Cesàro mean of the `ξ`-truncated staircase summed over all orbits tends to
`(1/Δ) Σ_{L_𝒪 ≤ C} w_𝒪`.  (Summability of the orbit weights makes `ladderAmp` the honest
amplitude; it is not needed for the limit identity itself.) -/
theorem tendsto_truncated_orbits {Δ A ρ : ℝ} (hΔ : 0 < Δ) (hA : 0 ≤ A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (η : ℕ → ℕ → ℝ) (hunb : ∀ n : ℕ, ∀ T : ℝ, ∃ k, T ≤ η n k)
    (hη : ∀ n, StrictMono (η n))
    (hdiv : ∀ n, Tendsto (fun k : ℕ => η n k / (k : ℝ)) atTop (𝓝 Δ))
    (w : ℕ → ℕ → ℝ) (wlim : ℕ → ℝ)
    (hw : ∀ n k, |w n k - wlim n| ≤ A * ρ ^ k)
    (ξ : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (C : ℝ)
    (hξmono : ∀ n, Monotone (ξ n)) (hξ : ∀ n, Tendsto (ξ n) atTop (𝓝 (L n)))
    (bound : ℕ → ℝ) (hbound_sum : Summable bound)
    (hbound : ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      |(1 / T) * ∑ k ∈ (range (idx (η n) (hunb n) T)).filter (fun k => ξ n k ≤ C), w n k|
        ≤ bound n) :
    Tendsto (fun T : ℝ => (1 / T) * ∑' n : ℕ,
        ∑ k ∈ (range (idx (η n) (hunb n) T)).filter (fun k => ξ n k ≤ C), w n k)
      atTop (𝓝 (ladderAmp Δ wlim L C)) := by
  -- the per-orbit laws
  have hper : ∀ n : ℕ, Tendsto
      (fun T : ℝ => (1 / T) * ∑ k ∈ (range (idx (η n) (hunb n) T)).filter (fun k => ξ n k ≤ C),
        w n k)
      atTop (𝓝 (if L n ≤ C then wlim n / Δ else 0)) :=
    fun n => tendsto_truncated_staircase (hunb := hunb n) hΔ hA hρ0 hρ1 (hη n) (hdiv n)
      (hw n) (hξmono n) (hξ n)
  -- Tannery
  have hTan := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun T : ℝ => fun n : ℕ => (1 / T) *
      ∑ k ∈ (range (idx (η n) (hunb n) T)).filter (fun k => ξ n k ≤ C), w n k)
    (g := fun n : ℕ => if L n ≤ C then wlim n / Δ else 0)
    (bound := bound) hbound_sum hper hbound
  -- move the factor `1/T` inside the sum
  have hsplit : ∀ T : ℝ, (1 / T) * ∑' n : ℕ,
        ∑ k ∈ (range (idx (η n) (hunb n) T)).filter (fun k => ξ n k ≤ C), w n k
      = ∑' n : ℕ, (1 / T) *
        ∑ k ∈ (range (idx (η n) (hunb n) T)).filter (fun k => ξ n k ≤ C), w n k :=
    fun T => (tsum_mul_left (a := 1 / T)
      (f := fun n : ℕ =>
        ∑ k ∈ (range (idx (η n) (hunb n) T)).filter (fun k => ξ n k ≤ C), w n k)).symm
  -- the value of the limit is the truncated orbit sum
  have hval : (∑' n : ℕ, (if L n ≤ C then wlim n / Δ else 0))
      = ladderAmp Δ wlim L C := by
    have h1 : (∑' n : ℕ, (if L n ≤ C then wlim n / Δ else 0))
        = ∑' n : ℕ, (1 / Δ) * (if L n ≤ C then wlim n else 0) :=
      tsum_congr (fun n => by by_cases h : L n ≤ C <;> simp [h, div_eq_mul_inv, mul_comm])
    rw [h1, tsum_mul_left, ladderAmp]
  have hTan' : Tendsto (fun T : ℝ => ∑' n : ℕ, (1 / T) *
        ∑ k ∈ (range (idx (η n) (hunb n) T)).filter (fun k => ξ n k ≤ C), w n k)
      atTop (𝓝 (ladderAmp Δ wlim L C)) := by
    rw [← hval]
    exact hTan
  exact Tendsto.congr' (Eventually.of_forall (fun T => (hsplit T).symm)) hTan'


/-! ## 5. The orbit sum: monotone convergence in `C`

The paper's `sup_𝒪 L_𝒪 = ∞` (the invariants `m_𝒪` are unbounded), so every finite `C` drops
some orbit.  The ladder nevertheless recovers the full amplitude in the limit `C → ∞`: the
truncated amplitude is the monotone limit of a summable family. -/

/-- **The ladder recovers the amplitude as `C → ∞`.**  `sup_𝒪 L_𝒪 = ∞`, so no finite `C`
keeps every orbit, yet the truncated amplitudes converge up to the full orbit sum. -/
theorem tendsto_ladderAmp_full {Δ : ℝ} (hΔ : 0 < Δ) {w L : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) :
    Tendsto (fun C : ℝ => ladderAmp Δ w L C) atTop (𝓝 ((1 / Δ) * ∑' n, w n)) := by
  have hΔpos : (0 : ℝ) < 1 / Δ := one_div_pos.mpr hΔ
  -- the truncated piece is summable, with mass at most the full mass
  have hpiece : ∀ C : ℝ, Summable (fun n => if L n ≤ C then w n else 0) := by
    intro C
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum
    · by_cases h : L n ≤ C <;> simp [h, hw n]
    · by_cases h : L n ≤ C <;> simp [h, hw n]
  have hupper : ∀ C : ℝ, ladderAmp Δ w L C ≤ (1 / Δ) * ∑' n, w n := by
    intro C
    exact mul_le_mul_of_nonneg_left
      (Summable.tsum_le_tsum (fun n => by by_cases h : L n ≤ C <;> simp [h, hw n])
        (hpiece C) hsum) (le_of_lt hΔpos)
  rw [tendsto_order]
  constructor
  · -- every level below the full amplitude is eventually exceeded
    intro a ha
    have ha' : a / (1 / Δ) < ∑' n, w n := by
      rw [div_lt_iff₀ hΔpos, mul_comm]
      exact ha
    -- a partial sum already exceeds it
    have hev : ∀ᶠ N : ℕ in atTop, a / (1 / Δ) < ∑ n ∈ range N, w n :=
      hsum.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds ha')
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    -- eventually all the first `N` levels are kept
    have hC : ∀ᶠ C : ℝ in atTop, ∀ n ∈ range N, L n ≤ C :=
      (Finset.eventually_all (range N)).2 (fun n _ => eventually_ge_atTop (L n))
    filter_upwards [hC] with C hC
    have hpartial : ∑ n ∈ range N, w n = ∑ n ∈ range N, (if L n ≤ C then w n else 0) :=
      Finset.sum_congr rfl (fun n hn => by rw [if_pos (hC n hn)])
    have hle : ∑ n ∈ range N, (if L n ≤ C then w n else 0)
        ≤ ∑' n, (if L n ≤ C then w n else 0) :=
      (hpiece C).sum_le_tsum (range N) (fun i _ => by
        by_cases h : L i ≤ C <;> simp [h, hw i])
    have hN' : a / (1 / Δ) < ∑ n ∈ range N, w n := hN N le_rfl
    have hlt : a / (1 / Δ) < ∑' n, (if L n ≤ C then w n else 0) := by
      rw [hpartial] at hN'
      exact lt_of_lt_of_le hN' hle
    have hres := mul_lt_mul_of_pos_left hlt hΔpos
    have h2 : (1 / Δ) * (a / (1 / Δ)) = a := by
      rw [mul_comm, div_mul_cancel₀ a (ne_of_gt hΔpos)]
    rw [h2] at hres
    simpa [ladderAmp] using hres
  · intro a ha
    filter_upwards with C
    exact lt_of_le_of_lt (hupper C) ha

/-- **Every finite cutoff loses a full share.**  With positive orbit weights and an unbounded
ladder `L n → ∞` there is, for every `C`, an orbit with `L n > C`, and the truncated amplitude
is strictly below the full one. -/
theorem ladderAmp_lt_full {Δ : ℝ} (hΔ : 0 < Δ) {w L : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hpos : ∀ n, 0 < w n) (hsum : Summable w) {C : ℝ} (hdrop : ∃ n, C < L n) :
    ladderAmp Δ w L C < (1 / Δ) * ∑' n, w n := by
  have hΔpos : (0 : ℝ) < 1 / Δ := one_div_pos.mpr hΔ
  have hpiece : Summable (fun n => if L n ≤ C then w n else 0) :=
    Summable.of_nonneg_of_le (fun n => by by_cases h : L n ≤ C <;> simp [h, hw n])
      (fun n => by by_cases h : L n ≤ C <;> simp [h, hw n]) hsum
  obtain ⟨n₀, hn₀⟩ := hdrop
  have hstrict : (∑' n, (if L n ≤ C then w n else 0)) < ∑' n, w n := by
    refine Summable.tsum_lt_tsum (f := fun n => if L n ≤ C then w n else 0) (g := w)
      (i := n₀) (fun n => ?_) ?_ hpiece hsum
    · by_cases h : L n ≤ C <;> simp [h, hw n]
    · simp [not_le.mpr hn₀, hpos n₀]
  exact mul_lt_mul_of_pos_left hstrict hΔpos

/-! ## 6. Where the hypotheses come from

Two bridges to the paper's data.  First the clock: the orbit spacing is
`η_{k+1} - η_k = log ε + O(ε^{-2k})`, and any such geometric increment sequence satisfies
`η_k/k → Δ`.  Second the near-null coordinate: with `u_k = p_k - r q_k = u₀ ε^{-k}` and
`m = (p-rq)(p-r'q)`, the paper's `ξ_k = q_k u_k` equals `(m - u_k²)/(r - r')` and increases to
`L_𝒪 = m/(r - r')`. -/

/-- **The clock from the spacing.**  Geometric increments about `Δ` force `η_k/k → Δ`. -/
theorem tendsto_div_of_geometric_increments {η : ℕ → ℝ} {Δ A ρ : ℝ} (hA : 0 ≤ A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hinc : ∀ k, |η (k + 1) - η k - Δ| ≤ A * ρ ^ k) :
    Tendsto (fun k : ℕ => η k / (k : ℝ)) atTop (𝓝 Δ) := by
  -- the increments telescope
  have htel : ∀ n : ℕ, η n = η 0 + (n : ℝ) * Δ + ∑ k ∈ range n, (η (k + 1) - η k - Δ) := by
    intro n
    have h1 : ∑ k ∈ range n, (η (k + 1) - η k - Δ)
        = (η n - η 0) - ∑ k ∈ range n, Δ := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub]
    rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hbound : ∀ n : ℕ, |∑ k ∈ range n, (η (k + 1) - η k - Δ)| ≤ A * (1 - ρ)⁻¹ :=
    fun n => abs_sum_sub_le (A := A) (w := fun k => η (k + 1) - η k) (wlim := Δ) hA hρ0 hρ1
      (fun k => hinc k) n
  have herr : Tendsto (fun n : ℕ => (∑ k ∈ range n, (η (k + 1) - η k - Δ)) / (n : ℝ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    change Tendsto (fun n : ℕ => |(∑ k ∈ range n, (η (k + 1) - η k - Δ)) / (n : ℝ)|
      ) atTop (𝓝 0)
    have h2 : Tendsto (fun n : ℕ => (A * (1 - ρ)⁻¹) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => (0:ℝ)) (h := fun n : ℕ => (A * (1 - ρ)⁻¹) / (n : ℝ))
      tendsto_const_nhds h2 (Eventually.of_forall (fun n => abs_nonneg _)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (hbound n) (le_of_lt hn')
  have hmain : Tendsto (fun n : ℕ => η 0 / (n : ℝ) + Δ
      + (∑ k ∈ range n, (η (k + 1) - η k - Δ)) / (n : ℝ)) atTop (𝓝 (0 + Δ + 0)) := by
    refine Tendsto.add (Tendsto.add ?_ tendsto_const_nhds) herr
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hmain' : Tendsto (fun n : ℕ => η 0 / (n : ℝ) + Δ
      + (∑ k ∈ range n, (η (k + 1) - η k - Δ)) / (n : ℝ)) atTop (𝓝 Δ) := by
    simpa using hmain
  refine hmain'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  rw [htel n, add_div, add_div]
  field_simp

/-- The paper's near-null coordinate: from `m = (p - rq)(p - r'q)` and
`p - r'q = (p - rq) + (r - r')q` one gets `q(p - rq) = (m - (p-rq)²)/(r - r')`. -/
lemma xi_eq {m r r' q u : ℝ} (hm : m = u * (u + (r - r') * q)) (hrr : r - r' ≠ 0) :
    q * u = (m - u ^ 2) / (r - r') := by
  rw [hm]
  field_simp
  ring

/-- **The `ξ`-ladder along a unit orbit.**  With `u_k = p_k - r q_k = u₀ ρ^k` (`0 < ρ < 1`, as
for `ρ = ε^{-1}`), the near-null coordinate `ξ_k = (m_𝒪 - u_k²)/(r - r')` is monotone and
increases to `L_𝒪 = m_𝒪/(r - r')`, never exceeding it.  These are exactly the hypotheses of
`tendsto_truncated_staircase` on `ξ`. -/
theorem xi_ladder {r r' m u₀ ρ : ℝ} (hrr : 0 < r - r') (hu₀ : 0 < u₀)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Monotone (fun k : ℕ => (m - (u₀ * ρ ^ k) ^ 2) / (r - r')) ∧
      Tendsto (fun k : ℕ => (m - (u₀ * ρ ^ k) ^ 2) / (r - r')) atTop (𝓝 (m / (r - r'))) ∧
      ∀ k, (m - (u₀ * ρ ^ k) ^ 2) / (r - r') ≤ m / (r - r') := by
  have hAnti : Antitone (fun k : ℕ => u₀ * ρ ^ k) := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    have h : ρ ^ (n + 1) ≤ ρ ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hρ0.le n) hρ1.le
    exact mul_le_mul_of_nonneg_left h hu₀.le
  have hAnti2 : Antitone (fun k : ℕ => (u₀ * ρ ^ k) ^ 2) := by
    intro a b hab
    have h1 : u₀ * ρ ^ b ≤ u₀ * ρ ^ a := hAnti hab
    have h2 : 0 ≤ u₀ * ρ ^ b := by positivity
    exact pow_le_pow_left₀ h2 h1 2
  have hmono : Monotone (fun k : ℕ => (m - (u₀ * ρ ^ k) ^ 2) / (r - r')) := by
    intro a b hab
    have h1 : (u₀ * ρ ^ b) ^ 2 ≤ (u₀ * ρ ^ a) ^ 2 := hAnti2 hab
    exact div_le_div_of_nonneg_right (by linarith) hrr.le
  have h1 : Tendsto (fun k : ℕ => u₀ * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul u₀
  have h2 : Tendsto (fun k : ℕ => (u₀ * ρ ^ k) ^ 2) atTop (𝓝 0) := by
    simpa using h1.pow 2
  have h3 : Tendsto (fun k : ℕ => m - (u₀ * ρ ^ k) ^ 2) atTop (𝓝 (m - 0)) :=
    tendsto_const_nhds.sub h2
  have hlim : Tendsto (fun k : ℕ => (m - (u₀ * ρ ^ k) ^ 2) / (r - r')) atTop (𝓝 (m / (r - r'))) := by
    simpa [div_eq_mul_inv] using h3.mul_const ((r - r')⁻¹)
  exact ⟨hmono, hlim, fun k => hmono.ge_of_tendsto hlim k⟩

/-! ## 7. A worked instance

Two model orbits with the paper's shape: unit rapidity spacing, weight `m_𝒪^{-3}` approached
geometrically, ladder limits `L_𝒪 = m_𝒪/2`.  At `C = 1` the orbits of invariants `1` and `2`
are kept and the orbit of invariant `3` is dropped — exactly the combinatorics of
Remark~`rem:deficit` at `r = √2`, where `L_𝒪 = m_𝒪/(2√2)` also puts `m = 1, 2` below `C = 1`
and `m = 3` above: the truncated limit is `1 + 1/8`, the full amplitude is `1 + 1/8 + 1/27`. -/

/-- Unit rapidity spacing: `η_k = k + 1`. -/
def toyη (k : ℕ) : ℝ := (k : ℝ) + 1

theorem toyunb : ∀ T : ℝ, ∃ k : ℕ, T ≤ toyη k := by
  intro T
  obtain ⟨n, hn⟩ := exists_nat_ge T
  refine ⟨n + 1, ?_⟩
  simp only [toyη]
  push_cast
  linarith

/-- Ladder coordinate with limit `L`: `ξ_k = L(1 - 2^{-(k+1)})`, increasing to `L`. -/
noncomputable def toyξ (L : ℝ) (k : ℕ) : ℝ := L * (1 - ((2 : ℝ) ^ (k + 1))⁻¹)

/-- Weight of the model orbit of invariant `m`: `m^{-3}` approached geometrically. -/
noncomputable def toyw (m : ℝ) (k : ℕ) : ℝ := (m ^ 3)⁻¹ * (1 + ((2 : ℝ) ^ (k + 1))⁻¹)

lemma toyη_strictMono : StrictMono toyη := by
  intro a b hab
  simp only [toyη]
  exact_mod_cast Nat.add_lt_add_right hab 1

lemma toyη_div : Tendsto (fun k : ℕ => toyη k / (k : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => (((k : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => 1 + (((k : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add h1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (((k : ℕ)) : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hk)
  simp only [toyη]
  field_simp

lemma two_inv_pow_anti : Antitone (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  have h : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]
  have h2 : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
  calc ((2 : ℝ) ^ (n + 1))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := by
        exact inv_anti₀ h2 h

lemma two_inv_pow_succ_le (k : ℕ) : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
  two_inv_pow_anti (Nat.le_succ k)

lemma two_inv_pow_tendsto : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (k + 1))⁻¹) atTop (𝓝 0) := by
  have hp : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have := hp.mul_const (1 / 2)
  have hlim : (0 : ℝ) * (1 / 2) = 0 := by norm_num
  rw [hlim] at this
  refine this.congr' (Eventually.of_forall (fun k => ?_))
  simp [pow_succ, mul_comm]

lemma toyξ_mono {L : ℝ} (hL : 0 ≤ L) : Monotone (toyξ L) := by
  intro a b hab
  have h : ((2 : ℝ) ^ (b + 1))⁻¹ ≤ ((2 : ℝ) ^ (a + 1))⁻¹ :=
    two_inv_pow_anti (Nat.succ_le_succ hab)
  have h' : 1 - ((2 : ℝ) ^ (a + 1))⁻¹ ≤ 1 - ((2 : ℝ) ^ (b + 1))⁻¹ := by linarith
  exact mul_le_mul_of_nonneg_left h' hL

lemma toyξ_tendsto (L : ℝ) : Tendsto (toyξ L) atTop (𝓝 L) := by
  have h2 : Tendsto (fun k : ℕ => 1 - ((2 : ℝ) ^ (k + 1))⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub two_inv_pow_tendsto
  have h4 := h2.const_mul L
  have h3 : Tendsto (fun k : ℕ => L * (1 - ((2 : ℝ) ^ (k + 1))⁻¹)) atTop (𝓝 L) := by
    simpa using h4
  have hfun : toyξ L = fun k : ℕ => L * (1 - ((2 : ℝ) ^ (k + 1))⁻¹) := rfl
  rw [hfun]
  exact h3

lemma toyξ_le {L : ℝ} (hL : 0 ≤ L) (k : ℕ) : toyξ L k ≤ L := by
  have hp : (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
  simp only [toyξ]
  nlinarith

lemma toyw_bound {m : ℝ} (hm1 : 1 ≤ m) (k : ℕ) :
    |toyw m k - (m ^ 3)⁻¹| ≤ 1 * ((2 : ℝ) ^ k)⁻¹ := by
  have hm3 : (0 : ℝ) < m ^ 3 := by positivity
  have hc0 : (0 : ℝ) ≤ (m ^ 3)⁻¹ := by positivity
  have hc1 : (m ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm1)
  have hp0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
  have hEq : toyw m k - (m ^ 3)⁻¹ = (m ^ 3)⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹ := by
    simp only [toyw]
    ring
  rw [hEq, abs_of_nonneg (by positivity), one_mul]
  calc (m ^ 3)⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 * ((2 : ℝ) ^ (k + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hc1 hp0
    _ ≤ ((2 : ℝ) ^ k)⁻¹ := by
        simpa using two_inv_pow_succ_le k

/-! ### The three-orbit model

Orbits of invariants `1, 2, 3`, with ladder limits `L_𝒪 = m_𝒪/2` and weights `m_𝒪^{-3}`. -/

/-- The invariants of the model orbits. -/
noncomputable def toyM : Fin 3 → ℝ := ![1, 2, 3]

/-- The ladder limits `L_𝒪 = m_𝒪/2` of the model orbits. -/
noncomputable def toyL : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]

/-- The orbit weights `m_𝒪^{-3}` of the model orbits. -/
noncomputable def toyW : Fin 3 → ℝ := ![1, 1 / 8, 1 / 27]

lemma toyM_ge_one (i : Fin 3) : (1 : ℝ) ≤ toyM i := by
  fin_cases i <;> norm_num [toyM]

lemma toyW_eq (i : Fin 3) : toyW i = (toyM i ^ 3)⁻¹ := by
  fin_cases i <;> norm_num [toyM, toyW]

lemma toyL_nonneg (i : Fin 3) : (0 : ℝ) ≤ toyL i := by
  fin_cases i <;> norm_num [toyL]

lemma toy_weight_bound (i : Fin 3) (k : ℕ) :
    |toyw (toyM i) k - toyW i| ≤ 1 * (1 / 2 : ℝ) ^ k := by
  rw [toyW_eq i]
  simpa [one_div, inv_pow] using toyw_bound (toyM_ge_one i) k

/-- **The model family at `C = 1`.**  The orbits of invariants `1` and `2` are kept, that of
invariant `3` is dropped, so the Cesàro limit is `1 + 1/8` — the paper's `1.125`. -/
theorem toy_family_kept :
    Tendsto (fun T : ℝ => (1 / T) * ∑ i : Fin 3,
        ∑ k ∈ (range (idx toyη toyunb T)).filter (fun k => toyξ (toyL i) k ≤ 1),
          toyw (toyM i) k)
      atTop (𝓝 ((1 / 1) * ∑ i ∈ univ.filter (fun i : Fin 3 => toyL i ≤ 1), toyW i)) :=
  tendsto_truncated_family (m := 3) (Δ := 1) (A := 1) (ρ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => toyη) (fun _ => toyunb) (fun _ => toyη_strictMono) (fun _ => toyη_div)
    (fun i k => toyw (toyM i) k) toyW toy_weight_bound
    (fun i k => toyξ (toyL i) k) toyL 1
    (fun i => toyξ_mono (toyL_nonneg i)) (fun i => toyξ_tendsto (toyL i))

/-- The kept orbits sum to `1 + 1/8`. -/
theorem toy_family_kept_value :
    (∑ i ∈ univ.filter (fun i : Fin 3 => toyL i ≤ 1), toyW i) = 1 + 1 / 8 := by
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [toyL, toyW]
  norm_num

/-- The full orbit sum `1 + 1/8 + 1/27`. -/
theorem toy_family_full_value : (∑ i : Fin 3, toyW i) = 1 + 1 / 8 + 1 / 27 := by
  rw [Fin.sum_univ_three]
  simp [toyW]

/-- **The model family at `C = 1`, in numbers.**  The Cesàro limit is `1 + 1/8`. -/
theorem toy_family_kept_limit :
    Tendsto (fun T : ℝ => (1 / T) * ∑ i : Fin 3,
        ∑ k ∈ (range (idx toyη toyunb T)).filter (fun k => toyξ (toyL i) k ≤ 1),
          toyw (toyM i) k)
      atTop (𝓝 (1 + 1 / 8)) := by
  have h := toy_family_kept
  rw [toy_family_kept_value] at h
  simpa using h

/-- **The strict deficit at the model cutoff.**  `C = 1` loses the whole share `1/27` of the
third orbit: `1 + 1/8 < 1 + 1/8 + 1/27`. -/
theorem toy_family_deficit :
    (1 / 1) * ∑ i ∈ univ.filter (fun i : Fin 3 => toyL i ≤ 1), toyW i
      < (1 / 1) * ∑ i : Fin 3, toyW i := by
  have hpos : ∀ i : Fin 3, 0 < toyW i := by
    intro i; fin_cases i <;> simp [toyW]
  have hdrop : ∃ j : Fin 3, (1 : ℝ) < toyL j := ⟨2, by simp [toyL]; norm_num⟩
  exact truncated_family_lt_full (by norm_num : (0:ℝ) < 1) toyW toyL 1 hpos hdrop

/-- The deficit in numbers: `9/8 < 163/216`. -/
theorem toy_family_deficit_value : (1 + 1 / 8 : ℝ) < 1 + 1 / 8 + 1 / 27 := by norm_num

end RapidityLadder

/-! ## Axiom audit -/

#print axioms RapidityLadder.idx_spec
#print axioms RapidityLadder.idx_min
#print axioms RapidityLadder.lt_idx_iff
#print axioms RapidityLadder.tendsto_idx_atTop
#print axioms RapidityLadder.tendsto_nat_sub_one_div_self
#print axioms RapidityLadder.tendsto_idx_div
#print axioms RapidityLadder.abs_sum_sub_le
#print axioms RapidityLadder.sum_range_eq
#print axioms RapidityLadder.tendsto_mean_of_keeps_tail
#print axioms RapidityLadder.tendsto_orbit_staircase
#print axioms RapidityLadder.tendsto_truncated_staircase_keep
#print axioms RapidityLadder.tendsto_truncated_staircase_drop
#print axioms RapidityLadder.tendsto_truncated_staircase
#print axioms RapidityLadder.tendsto_truncated_family
#print axioms RapidityLadder.tendsto_truncated_orbits
#print axioms RapidityLadder.truncated_family_lt_full
#print axioms RapidityLadder.tendsto_ladderAmp_full
#print axioms RapidityLadder.ladderAmp_lt_full
#print axioms RapidityLadder.tendsto_div_of_geometric_increments
#print axioms RapidityLadder.xi_eq
#print axioms RapidityLadder.xi_ladder
#print axioms RapidityLadder.toyη_strictMono
#print axioms RapidityLadder.toyη_div
#print axioms RapidityLadder.toyξ_mono
#print axioms RapidityLadder.toyξ_tendsto
#print axioms RapidityLadder.toyξ_le
#print axioms RapidityLadder.toyw_bound
#print axioms RapidityLadder.toy_family_kept
#print axioms RapidityLadder.toy_family_kept_limit
#print axioms RapidityLadder.toy_family_kept_value
#print axioms RapidityLadder.toy_family_full_value
#print axioms RapidityLadder.toy_family_deficit
#print axioms RapidityLadder.toy_family_deficit_value
