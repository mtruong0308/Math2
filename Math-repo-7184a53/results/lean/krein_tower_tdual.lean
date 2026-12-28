/-
T-duality of the indefinite-mass Kaluza–Klein tower (paper P, §8; the identity
used in the companion paper's Proposition "shifts and reciprocals" (ii)).

The tower mass formula is

  M²_{n₄n₀} = m² + c² (n₄² − r² n₀²),      c = 2π/L₄,   r = L₄/L₀ ,

formalised below as `M2 m c r n4 n0`, with `Q r n4 n0 = n₄² − r² n₀²`.
T-duality on the 4-circle exchanges the two circles: L₄' = L₀, so that
c' = 2π/L₀ = r·c and r' = L₄'/L₀' = 1/r, and (n₄,n₀) ↦ (n₀,n₄).

Conventions.  Paper P writes `Q` with the argument order `Q(n₀,n₄) = n₄² − r²n₀²`;
in this file the *first* argument is `n₄`, so `Q r n4 n0` below **is** the paper's
`Q(n₀,n₄)`.  With that reading `swap_Q` is the paper's line
`Q_s(n₄,n₀) = −s² Q_{1/s}(n₀,n₄)` and `swap_abs_weight` is `|Q_s|⁻³ = s⁶ |Q_{1/s}|⁻³`
on corresponding pairs, up to the evident renaming of the bound variables.

What is proved here is the algebra of the mode summands and of the lattice swap.
Nothing analytic: neither the convergence of `∑ Q⁻³` nor the identification of the
sector sums with the coefficients `a_η`, `a_η⁻` is formalised.  See `REPORT.md`.
-/
import Mathlib

set_option linter.unusedVariables false

namespace KreinTower

/-- The paper's mode mass `M²_{n₄n₀} = m² + c²(n₄² − r²n₀²)`. -/
def M2 (m c r : ℝ) (n4 n0 : ℤ) : ℝ := m ^ 2 + c ^ 2 * ((n4 : ℝ) ^ 2 - r ^ 2 * (n0 : ℝ) ^ 2)

/-- The quadratic form `Q r n₄ n₀ = n₄² − r²n₀²`, i.e. paper P's `Q(n₀,n₄)`. -/
def Q (r : ℝ) (n4 n0 : ℤ) : ℝ := (n4 : ℝ) ^ 2 - r ^ 2 * (n0 : ℝ) ^ 2

/-- The sign function `κ_* = sgn` of paper P, §7. -/
noncomputable def kappaStar (x : ℝ) : ℝ := if 0 < x then 1 else -1

lemma M2_eq (m c r : ℝ) (n4 n0 : ℤ) : M2 m c r n4 n0 = m ^ 2 + c ^ 2 * Q r n4 n0 := rfl

/-- The definition is literally paper P's `M²_{n₀n₄} = m² + (2πn₄/L₄)² − (2πn₀/L₀)²`
(`eq:mass`), with `c = 2π/L₄` and `r = L₄/L₀`. -/
theorem M2_eq_dimensionful (m L4 L0 : ℝ) (h4 : L4 ≠ 0) (h0 : L0 ≠ 0) (n4 n0 : ℤ) :
    M2 m (2 * Real.pi / L4) (L4 / L0) n4 n0
      = m ^ 2 + (2 * Real.pi * (n4 : ℝ) / L4) ^ 2 - (2 * Real.pi * (n0 : ℝ) / L0) ^ 2 := by
  unfold M2
  field_simp
  ring

/-! ### 1. The mass identity -/

/-- **T-duality leaves `2m² − M²`.**  `M²` of the dual tower (`c' = r·c`, `r' = 1/r`)
at the swapped mode `(n₀,n₄)` equals `2m² − M²` of the original tower at `(n₄,n₀)`. -/
theorem tdual_mass (m c r : ℝ) (n4 n0 : ℤ) (hr : r ≠ 0) :
    M2 m (r * c) r⁻¹ n0 n4 = 2 * m ^ 2 - M2 m c r n4 n0 := by
  unfold M2
  field_simp
  ring

/-- The hypothesis `r ≠ 0` in `tdual_mass` is necessary: at `r = 0` (where Lean's
`0⁻¹ = 0`) the identity fails.  Counterexample: `m = 0`, `c = 1`, `n₄ = 1`, `n₀ = 0`,
where the left side is `0` and the right side is `−1`. -/
theorem tdual_mass_needs_r_ne_zero :
    ¬ ∀ (m c : ℝ) (n4 n0 : ℤ), M2 m (0 * c) (0:ℝ)⁻¹ n0 n4 = 2 * m ^ 2 - M2 m c 0 n4 n0 := by
  intro h
  have h2 := h 0 1 1 0
  unfold M2 at h2
  norm_num at h2

/-- Applying T-duality twice returns the original tower and the original mode. -/
theorem tdual_involutive (m c r : ℝ) (n4 n0 : ℤ) (hr : r ≠ 0) :
    M2 m (r⁻¹ * (r * c)) r⁻¹⁻¹ n4 n0 = M2 m c r n4 n0 := by
  unfold M2
  field_simp

/-- **T-duality as the exchange of the two circles**, in the dimensionful
parameters: with `L₄' = L₀`, `L₀' = L₄` the dual mass at `(n₀,n₄)` is
`2m² − M²` of the original at `(n₄,n₀)`. -/
theorem tdual_mass_dimensionful (m L4 L0 : ℝ) (h4 : L4 ≠ 0) (h0 : L0 ≠ 0) (n4 n0 : ℤ) :
    M2 m (2 * Real.pi / L0) (L0 / L4) n0 n4
      = 2 * m ^ 2 - M2 m (2 * Real.pi / L4) (L4 / L0) n4 n0 := by
  rw [M2_eq_dimensionful m L0 L4 h0 h4 n0 n4, M2_eq_dimensionful m L4 L0 h4 h0 n4 n0]
  ring

/-- At the self-dual ratio `r = 1` the tower maps to itself under `(n₄,n₀) ↦ (n₀,n₄)`. -/
theorem tdual_selfdual (m c : ℝ) (n4 n0 : ℤ) :
    M2 m c 1 n0 n4 = 2 * m ^ 2 - M2 m c 1 n4 n0 := by
  unfold M2
  ring

/-! ### 2. The ghost sets are exchanged -/

/-- **A mode is a ghost for the dual tower iff `m² < c² Q r n₄ n₀`.**
This is the pointwise content of `Ghost(T^∨) = DeepCone₊(T)`. -/
theorem tdual_ghost (m c r : ℝ) (n4 n0 : ℤ) (hr : r ≠ 0) :
    M2 m (r * c) r⁻¹ n0 n4 < 0 ↔ m ^ 2 < c ^ 2 * Q r n4 n0 := by
  rw [tdual_mass m c r n4 n0 hr, M2_eq]
  constructor <;> intro h <;> linarith

/-- The same in the paper's form `{Q > m²/c²}` (which needs `c ≠ 0`). -/
theorem tdual_ghost_deepcone (m c r : ℝ) (n4 n0 : ℤ) (hr : r ≠ 0) (hc : c ≠ 0) :
    M2 m (r * c) r⁻¹ n0 n4 < 0 ↔ m ^ 2 / c ^ 2 < Q r n4 n0 := by
  rw [tdual_ghost m c r n4 n0 hr]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  constructor
  · intro h
    rw [div_lt_iff₀ hc2]
    linarith
  · intro h
    have := (div_lt_iff₀ hc2).mp h
    linarith

/-- The same statement as an identity of sets of modes: `Ghost(T^∨) = DeepCone₊(T)`. -/
theorem tdual_ghost_set (m c r : ℝ) (hr : r ≠ 0) :
    {p : ℤ × ℤ | M2 m (r * c) r⁻¹ p.2 p.1 < 0}
      = {p : ℤ × ℤ | m ^ 2 < c ^ 2 * Q r p.1 p.2} := by
  ext p
  exact tdual_ghost m c r p.1 p.2 hr

/-- The ghost criterion in the dimensionful parameters: the mode `(n₀,n₄)` is a
ghost of the dual tower iff `m² < (2πn₄/L₄)² − (2πn₀/L₀)²`, i.e. iff it is a ghost
of the original tower. -/
theorem tdual_ghost_dimensionful (m L4 L0 : ℝ) (h4 : L4 ≠ 0) (h0 : L0 ≠ 0) (n4 n0 : ℤ) :
    M2 m (2 * Real.pi / L0) (L0 / L4) n0 n4 < 0
      ↔ m ^ 2 < (2 * Real.pi * (n4 : ℝ) / L4) ^ 2 - (2 * Real.pi * (n0 : ℝ) / L0) ^ 2 := by
  rw [M2_eq_dimensionful m L0 L4 h0 h4 n0 n4]
  constructor <;> intro h <;> linarith

/-! ### 3. The swap `(n₄,n₀) ↦ (n₀,n₄)` and the weight `r⁶` -/

/-- **The swap sends `Q r` to `−r² · Q r⁻¹`**, in the paper's own form
`Q_s(n₄,n₀) = −s² Q_{1/s}(n₀,n₄)`. -/
theorem swap_Q (r : ℝ) (hr : r ≠ 0) (n4 n0 : ℤ) :
    Q r n0 n4 = -(r ^ 2) * Q r⁻¹ n4 n0 := by
  unfold Q
  field_simp
  ring

/-- The same identity solved for the dual form: `Q r⁻¹` is `−r⁻² · Q r`.
(This is the form the summand computation uses.) -/
theorem swap_Q' (r : ℝ) (hr : r ≠ 0) (n4 n0 : ℤ) :
    Q r⁻¹ n0 n4 = -(r ^ 2)⁻¹ * Q r n4 n0 := by
  unfold Q
  field_simp
  ring

/-- Cubing `swap_Q'`: `(Q_{1/r}(n₄,n₀))³ = −r⁻⁶ (Q_r(n₀,n₄))³`.  (The factor is
`r⁻⁶` for the third *power*; see `swap_weight` for the `r⁶` of the third *inverse*
power.) -/
theorem swap_cube (r : ℝ) (hr : r ≠ 0) (n4 n0 : ℤ) :
    (Q r⁻¹ n0 n4) ^ 3 = -(r ^ 6)⁻¹ * (Q r n4 n0) ^ 3 := by
  have h := swap_Q' r hr n4 n0
  rw [h, mul_pow]
  field_simp

/-- **The weight identity behind the reciprocity `a_η(1/r) = r⁶ a_η⁻(r)`.**
The summands of the one-loop sum are `(Q)⁻³`, and under the swap the *inverse*
cube picks up the factor `−r⁶`:
`(Q_{1/r}(n₄,n₀))⁻³ = −r⁶ (Q_r(n₀,n₄))⁻³`.  Stated with the sign;
`swap_abs_weight` is the paper's unsigned form. -/
theorem swap_weight (r : ℝ) (hr : r ≠ 0) (n4 n0 : ℤ) :
    ((Q r⁻¹ n0 n4) ^ 3)⁻¹ = -(r ^ 6) * ((Q r n4 n0) ^ 3)⁻¹ := by
  have h := swap_Q' r hr n4 n0
  rw [h, mul_pow]
  field_simp

/-- The unsigned form of `swap_Q'`: `|Q_{1/r}(n₄,n₀)| = r⁻² |Q_r(n₀,n₄)|`. -/
theorem swap_abs_Q (r : ℝ) (hr : r ≠ 0) (n4 n0 : ℤ) :
    |Q r⁻¹ n0 n4| = (r ^ 2)⁻¹ * |Q r n4 n0| := by
  rw [swap_Q' r hr n4 n0, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < (r ^ 2)⁻¹)]

/-- **The paper's line** "`|Q_s|⁻³ = s⁶ |Q_{1/s}|⁻³` on corresponding pairs", read
in the direction that makes `eq:reciprocity` come out with the plus sign: the
summand of `a_η(1/r)` at a mode of the chamber of `Q_{1/r}` is `r⁶` times the
summand of `a_η(r)` at the corresponding (swapped, hence wedge) mode,
`|Q_{1/r}(n₄,n₀)|⁻³ = r⁶ |Q_r(n₀,n₄)|⁻³`. -/
theorem swap_abs_weight (r : ℝ) (hr : r ≠ 0) (n4 n0 : ℤ) :
    (|Q r⁻¹ n0 n4| ^ 3)⁻¹ = r ^ 6 * (|Q r n4 n0| ^ 3)⁻¹ := by
  have hrw : ((r ^ 2)⁻¹ ^ 3)⁻¹ = r ^ 6 := by
    rw [← inv_pow, inv_inv]
    ring
  rw [swap_abs_Q r hr n4 n0, mul_pow, mul_inv_rev, hrw]
  ring

/-- A finite set of modes closed under the swap: the sum of the swapped summands is
the sum of the original ones (the swap is a bijection of the lattice, restricted to
a window it is one exactly when the window is invariant). -/
theorem sum_swap_invariant (g : ℤ × ℤ → ℝ) (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S, (p.2, p.1) ∈ S) :
    ∑ p ∈ S, g (p.2, p.1) = ∑ p ∈ S, g p := by
  refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) hS hS ?_ ?_ ?_
  · intro p _; simp
  · intro p _; simp
  · intro p _; rfl

/-- **Finite-window reciprocity.**  For a swap-invariant finite set `S` of modes,
the sum of the dual summands `|Q_{1/r}|⁻³` equals `r⁶` times the sum of the
original summands `|Q_r|⁻³`. -/
theorem sum_reciprocity (r : ℝ) (hr : r ≠ 0) (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S, (p.2, p.1) ∈ S) :
    ∑ p ∈ S, (|Q r⁻¹ p.1 p.2| ^ 3)⁻¹ = r ^ 6 * ∑ p ∈ S, (|Q r p.1 p.2| ^ 3)⁻¹ := by
  calc ∑ p ∈ S, (|Q r⁻¹ p.1 p.2| ^ 3)⁻¹
      = ∑ p ∈ S, (|Q r⁻¹ p.2 p.1| ^ 3)⁻¹ :=
        sum_swap_invariant (fun q => (|Q r⁻¹ q.2 q.1| ^ 3)⁻¹) S hS
    _ = ∑ p ∈ S, r ^ 6 * (|Q r p.1 p.2| ^ 3)⁻¹ :=
        Finset.sum_congr rfl (fun p _ => swap_abs_weight r hr p.1 p.2)
    _ = r ^ 6 * ∑ p ∈ S, (|Q r p.1 p.2| ^ 3)⁻¹ := (Finset.mul_sum S _ (r ^ 6)).symm

/-! ### 3b. The sector-resolved finite-window reciprocity (chamber ↔ wedge) -/

open Finset

/-- The mode box `|n₄| ≤ N`, `|n₀| ≤ N`; it is invariant under the swap. -/
noncomputable def box (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- The chamber of `Q_ρ`: the cone `ρ|n₀| < n₄` (one of the two halves of `Q > 0`). -/
noncomputable def chamber (ρ : ℝ) (N : ℕ) : Finset (ℤ × ℤ) :=
  (box N).filter (fun p => ρ * |(p.2 : ℝ)| < (p.1 : ℝ))

/-- The wedge of `Q_r`: the cone `|n₄| < r n₀` (one of the two halves of `Q < 0`). -/
noncomputable def wedge (r : ℝ) (N : ℕ) : Finset (ℤ × ℤ) :=
  (box N).filter (fun p => |(p.1 : ℝ)| < r * (p.2 : ℝ))

lemma mem_box {N : ℕ} {p : ℤ × ℤ} :
    p ∈ box N ↔ p.1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
      p.2 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  simp [box]

lemma mem_chamber {ρ : ℝ} {N : ℕ} {p : ℤ × ℤ} :
    p ∈ chamber ρ N ↔ p ∈ box N ∧ ρ * |(p.2 : ℝ)| < (p.1 : ℝ) := by
  simp [chamber]

lemma mem_wedge {r : ℝ} {N : ℕ} {p : ℤ × ℤ} :
    p ∈ wedge r N ↔ p ∈ box N ∧ |(p.1 : ℝ)| < r * (p.2 : ℝ) := by
  simp [wedge]

/-- The swap `(n₄,n₀) ↦ (n₀,n₄)` carries the chamber of `Q_{1/r}` into the wedge of `Q_r`
(for `r > 0`; with `swap_mem_chamber` this is a bijection, see `sum_swap_chamber_wedge`). -/
lemma swap_mem_wedge {r : ℝ} (hr : 0 < r) {N : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ chamber r⁻¹ N) : (p.2, p.1) ∈ wedge r N := by
  rw [mem_chamber] at hp
  rw [mem_wedge]
  refine ⟨?_, ?_⟩
  · rw [mem_box] at hp ⊢
    exact ⟨hp.1.2, hp.1.1⟩
  · have h1 : r⁻¹ * |(p.2 : ℝ)| < (p.1 : ℝ) := hp.2
    have h2 : r * (r⁻¹ * |(p.2 : ℝ)|) < r * (p.1 : ℝ) :=
      mul_lt_mul_of_pos_left h1 hr
    have h3 : r * (r⁻¹ * |(p.2 : ℝ)|) = |(p.2 : ℝ)| := by
      field_simp
    rwa [h3] at h2

/-- Conversely, the swap carries the wedge of `Q_r` into the chamber of `Q_{1/r}`. -/
lemma swap_mem_chamber {r : ℝ} (hr : 0 < r) {N : ℕ} {q : ℤ × ℤ}
    (hq : q ∈ wedge r N) : (q.2, q.1) ∈ chamber r⁻¹ N := by
  rw [mem_wedge] at hq
  rw [mem_chamber]
  refine ⟨?_, ?_⟩
  · rw [mem_box] at hq ⊢
    exact ⟨hq.1.2, hq.1.1⟩
  · have h1 : |(q.1 : ℝ)| < r * (q.2 : ℝ) := hq.2
    have h2 : r⁻¹ * |(q.1 : ℝ)| < r⁻¹ * (r * (q.2 : ℝ)) :=
      mul_lt_mul_of_pos_left h1 (inv_pos.mpr hr)
    have h3 : r⁻¹ * (r * (q.2 : ℝ)) = (q.2 : ℝ) := by
      field_simp
    rwa [h3] at h2

/-- The swap identifies the chamber sum of `Q_{1/r}` with the wedge sum of `Q_r`. -/
theorem sum_swap_chamber_wedge (r : ℝ) (hr : 0 < r) (N : ℕ) (g : ℤ × ℤ → ℝ) :
    ∑ p ∈ chamber r⁻¹ N, g (p.2, p.1) = ∑ q ∈ wedge r N, g q := by
  refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun q => (q.2, q.1))
    (fun p hp => swap_mem_wedge hr hp) (fun q hq => swap_mem_chamber hr hq) ?_ ?_ ?_
  · intro p _; simp
  · intro q _; simp
  · intro p _; rfl

/-- **The finite-window reciprocity, sector by sector** (`eq:reciprocity` of paper P at
a finite window): the sum of the summands `|Q_{1/r}|⁻³` over the chamber of `Q_{1/r}`
equals `r⁶` times the sum over the corresponding wedge of `Q_r`. -/
theorem sum_reciprocity_chamber (r : ℝ) (hr : 0 < r) (N : ℕ) :
    ∑ p ∈ chamber r⁻¹ N, (|Q r⁻¹ p.1 p.2| ^ 3)⁻¹
      = r ^ 6 * ∑ q ∈ wedge r N, (|Q r q.1 q.2| ^ 3)⁻¹ := by
  calc ∑ p ∈ chamber r⁻¹ N, (|Q r⁻¹ p.1 p.2| ^ 3)⁻¹
      = ∑ p ∈ chamber r⁻¹ N, r ^ 6 * (|Q r p.2 p.1| ^ 3)⁻¹ :=
        Finset.sum_congr rfl (fun p _ => swap_abs_weight r (ne_of_gt hr) p.2 p.1)
    _ = r ^ 6 * ∑ p ∈ chamber r⁻¹ N, (|Q r p.2 p.1| ^ 3)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
    _ = r ^ 6 * ∑ q ∈ wedge r N, (|Q r q.1 q.2| ^ 3)⁻¹ := by
        rw [sum_swap_chamber_wedge r hr N (fun q => (|Q r q.1 q.2| ^ 3)⁻¹)]

/-- The chamber is non-empty (so `sum_reciprocity_chamber` is not a statement about
an empty sum). -/
theorem chamber_nonempty (r : ℝ) (hr : 0 < r) {N : ℕ} (hN : 1 ≤ N) :
    (chamber r N).Nonempty := by
  refine ⟨(1, 0), ?_⟩
  rw [mem_chamber, mem_box]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc]; omega
  · simp

/-- The wedge is non-empty likewise. -/
theorem wedge_nonempty (r : ℝ) (hr : 0 < r) {N : ℕ} (hN : 1 ≤ N) :
    (wedge r N).Nonempty := by
  refine ⟨(0, 1), ?_⟩
  rw [mem_wedge, mem_box]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc]; omega
  · simpa using hr

/-! ### 4. `κ_*` is a sign -/

/-- `κ_*` squares to `1` away from `0`. -/
theorem sgn_sq (x : ℝ) (hx : x ≠ 0) : (kappaStar x) ^ 2 = 1 := by
  unfold kappaStar
  split_ifs <;> norm_num

/-- Consequently `κ_*` is an involution on its image: `κ_* ∘ κ_* = κ_*`. -/
theorem kappaStar_idem (x : ℝ) : kappaStar (kappaStar x) = kappaStar x := by
  unfold kappaStar
  split_ifs with h <;> norm_num at *

/-! ### 5. Two statements that are false as written

The specification supplied for this file asks for `swap_Q` as
`Q r⁻¹ n₀ n₄ = −r² · Q r n₄ n₀` and for `swap_weight` as
`(Q r⁻¹ n₀ n₄)³ = −r⁶ (Q r n₄ n₀)³`.  Both are false: the factor `−r²`
belongs to the *other* of the two forms (that is `swap_Q` above, the paper's own
line), and `−r⁶` is the factor of the third *inverse* power (`swap_weight`
above), not of the third power (`swap_cube`, factor `−r⁻⁶`).  The refutations
below are machine-checked; the counterexample in both cases is `r = 2`,
`n₄ = 1`, `n₀ = 0`. -/

/-- The brief's literal form `Q r⁻¹ n₀ n₄ = −r² · Q r n₄ n₀` is **false**;
the correct coefficient is `−r⁻²` (`swap_Q'`).  Counterexample: `r = 2`,
`n₄ = 1`, `n₀ = 0`, where the left side is `−1/4` and the right side is `−4`. -/
theorem swap_Q_literal_false :
    ¬ ∀ (r : ℝ) (n4 n0 : ℤ), Q r⁻¹ n0 n4 = -(r ^ 2) * Q r n4 n0 := by
  intro h
  have h2 := h 2 1 0
  unfold Q at h2
  norm_num at h2

/-- The brief's literal third-power form `(Q r⁻¹ n₀ n₄)³ = −r⁶ (Q r n₄ n₀)³` is
**false**.  For the third power the factor is `−r⁻⁶` (`swap_cube`); `−r⁶` is the
factor for the third *inverse* power (`swap_weight`), which is what the
reciprocity sums.  Counterexample: `r = 2`, `n₄ = 1`, `n₀ = 0`. -/
theorem swap_weight_literal_false :
    ¬ ∀ (r : ℝ) (n4 n0 : ℤ), (Q r⁻¹ n0 n4) ^ 3 = -(r ^ 6) * (Q r n4 n0) ^ 3 := by
  intro h
  have h2 := h 2 1 0
  unfold Q at h2
  norm_num at h2

end KreinTower

#print axioms KreinTower.M2_eq_dimensionful
#print axioms KreinTower.tdual_mass
#print axioms KreinTower.tdual_mass_needs_r_ne_zero
#print axioms KreinTower.tdual_involutive
#print axioms KreinTower.tdual_mass_dimensionful
#print axioms KreinTower.tdual_selfdual
#print axioms KreinTower.tdual_ghost
#print axioms KreinTower.tdual_ghost_deepcone
#print axioms KreinTower.tdual_ghost_set
#print axioms KreinTower.tdual_ghost_dimensionful
#print axioms KreinTower.swap_Q
#print axioms KreinTower.swap_Q'
#print axioms KreinTower.swap_cube
#print axioms KreinTower.swap_weight
#print axioms KreinTower.swap_abs_Q
#print axioms KreinTower.swap_abs_weight
#print axioms KreinTower.sum_swap_invariant
#print axioms KreinTower.sum_reciprocity
#print axioms KreinTower.sum_swap_chamber_wedge
#print axioms KreinTower.sum_reciprocity_chamber
#print axioms KreinTower.chamber_nonempty
#print axioms KreinTower.wedge_nonempty
#print axioms KreinTower.sgn_sq
#print axioms KreinTower.kappaStar_idem
#print axioms KreinTower.swap_Q_literal_false
#print axioms KreinTower.swap_weight_literal_false
