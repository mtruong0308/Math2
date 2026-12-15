import Mathlib

/-!
# T2 — the exact `φ` values as finite algebra

Target T2 of the swarm brief, formalised in Lean 4 / Mathlib.  Nothing here is analytic: every
statement is finite algebra over `ℤ/3`, `ℤ/2` and `ℝ` (concrete rationals), proved by
`decide` / `norm_num` / `ring` / `linarith`.  Namespace `TwistedPhiValues`.

## What is formalised

**Part 1 (`T2 (i)`: the four lines of `(ℤ/3)²` and the symmetrised value).**
`Lx, Lxy, Lxm, Ly` are the four lines (kernels of `x`, `x + y`, `x − y`, `y`), each holding two
of the eight nonzero classes (`Lx_eq_ker`, …, `Lx_card`, …); they are pairwise disjoint
(`lines_disjoint12`, `lines_disjoint123`, `lines_disjoint1234`), cover the eight nonzero
classes (`lines_union`, `nzClasses_eq_erase`), and every nonzero class lies on exactly one of
them (`existsUnique_line`).  Hence for **arbitrary** weights `w : (ℤ/3)² → ℝ` with `w ≥ 0` the
four line masses `M_x, M_xy, M_xm, M_y` add up to the total mass (`lineMass_partition`,
`lineMass_partition'`), and when the total is `1` the symmetrised value
`½[(M_x + M_xy) + (M_xm + M_y)]` is `½` (`symmetrised_value`, `symmetrised_eq_half_total`), the
pair sums lying in `[0,1]` (`pair_sums_bounds`, `symmetrised_value_of_probability`).  With
`c = −727/729` this gives the paper's `(1 + 3c)/4 = −121/243` (`symmetrised_value_at_cPhi`).

**Part 2 (`T2 (ii)`: the companion rationals).**  The twist `ε = 2·1_{3 ∣ n₄} − 1` has, by the
`q⁻⁶` law at `q = 3` (`thm:q6`; T3's `ray_average_normalised` computes the same value
`2·3⁻⁶ − 1 = −727/729` as the `q = 3` ray average off the rays with `3 ∣ n₄`), the class values
`1` on the line `Lx = {3 ∣ n₄}` and `c = 2·3⁻⁶ − 1 = −727/729` on the other three lines
(`cPhi_eq`).  With `M_x` the mass on `Lx` and `P = 2 M_x`:

* `massValue_two_level` : a class function taking `a` on `Lx` and `b` elsewhere has value
  `a M_x + b (M_xy + M_xm + M_y)`;
* `massValue_twistClass_eq_rhoTwist` : `ρ(ε) = M_x + (1 − M_x) c = (728 P − 727)/729`;
* `massValue_indClass_eq_rhoInd` : `ρ(1_{3 ∣ n₄}) = M_x + (1 − M_x)/729 = (364 P + 1)/729`;
* `rhoTwist_eq_two_rhoInd_sub_one` : `ρ(ε) = 2 ρ(1_{3 ∣ n₄}) − 1` (linearity in the twist);
* `rhoTwist_eq_sym_plus_defect` : `ρ(ε) = (1 + 3c)/4 + defect P`, where
  `defect P = (728/729)(P − ½)` is the defect of the symmetrised formula
  (`rhoTwist_eq_form` displays the same with `3⁻⁶` visible);
* `massValue_twistClass_of_quarter` : at the equidistributed masses `M_x = ¼` the value is
  `(1 + 3c)/4 = −121/243`, the paper's symmetrised value;
* `rhoTwist_eq_sym_iff` : `ρ(ε) = −121/243 ↔ P = ½` (the defect vanishes exactly there);
* `rhoInd_half` and `sixtyOne` : `ρ(1_{3 ∣ n₄}) = 61/243 = (1 − 121/243)/2` at `P = ½`;
* `rhoTwist_zero`, `rhoTwist_one`, `rhoTwist_half`, `rhoInd_zero`, `rhoInd_one`,
  `defect_half` : the endpoint and midpoint values;
* `rhoInd_bounds`, `defect_bounds`, `rhoTwist_bounds` : `0 ≤ ρ(1_{3 ∣ n₄}) ≤ 1`,
  `|defect| ≤ 364/729` and `−727/729 ≤ ρ(ε) ≤ 1/729` for `P ∈ [0,1]`.

**Part 3 (the paper's `cor:phi`: the golden-ratio column).**  At `r = φ` the matrix
`M = [[1,1],[1,2]]` acts on classes mod 2 as `(x,y) ↦ (x+y, x)`, with `M³ = 1` (`Mcls_cube`) and
a single 3-cycle on the three nonzero classes of `(ℤ/2)²` (`Mcls_cycle`, `Mcls_10`, `Mcls_11`,
`Mcls_01`).  For any primitive-ladder density `p ≥ 0` with `p(0) = 0` (automatic: a primitive
vector is never `≡ (0,0) mod 2`, `primitive_class_ne_zero`) and total mass `1`, the Birkhoff
average `q(g) = ⅓ ∑_{j<3} p(M^j g)` is `0` at `0` and `⅓` on the three nonzero classes
(`qavg_zero`, `qavg_ne_zero`), so the four-atom weight `c(g) = δ_{g0}/64 + (63/64) q(g)` of
`thm:fouratom` is:

* `phi_atoms` : `c(0) = 1/64`, `c(g) = 21/64` for `g ≠ 0`, `c ≥ 0`, `∑_g c(g) = 1`
  (with `atom_zero_eq`, `atom_ne_zero_eq`);
* `phi_rho_trivial` : `ρ(1) = 1`;
* `phi_rho_character` : `ρ(χ) = −5/16` for each of the three nontrivial characters `χ` of
  `(ℤ/2)²`;
* `epsQ0_eq` : `(−1)^{Q₀} = ½(χ₁₁ + χ₀₁ + χ₁₀ − 1)` on classes mod 2;
* `phi_rho_Q0` : `ρ((−1)^{Q₀}) = −31/32`;
* `phi_four_atom_check` : `ρ(1) + ρ(χ₁₀) + ρ(χ₀₁) + ρ(χ₁₁) = 1/16`, the note's "sharpest
  check" (`1 − 3·5/16`).

These are the two rows of the note's Table 1 at `r = φ`.

## Relation to the note

`results/tex/twisted.tex` proves `cor:phi` (`c = (1/64, 21/64, 21/64, 21/64)`,
`ρ(χ) = −5/16`, `ρ((−1)^{Q₀}) = −31/32`) from `thm:fouratom`, and in §7 prints, at `r = φ`,
the two values `ρ(ε) = −0.9877249…` and `ρ(ε ∘ M) = −0.4979424…` for `ε = 2·1_{3 ∣ n₄} − 1`.
Part 3 formalises `cor:phi` itself, at the paper's strength.  The constants `727, 728, 364,
61/243` of `T2 (ii)` are not printed in the note: they are the level-3 analogue, with the
`q⁻⁶` law `3⁻⁶ = 1/729` in place of the `2⁻⁶ = 1/64` atom, and the file derives the affine
family `(728 P − 727)/729` from the four-line masses and the `q = 3` ray values, rather than
positing it.  Note `−121/243 = −0.497942386…`, the note's `ρ(ε ∘ M)` at `r = φ` to the printed
digits, and `(1 + 3c)/4 = −121/243` is exactly the equidistributed value `M_x = ¼`.
-/

namespace TwistedPhiValues

noncomputable section

/-! ## 1. The four lines of `(ℤ/3)²` and the mass partition -/

section FourLines

abbrev G3 := ZMod 3 × ZMod 3

/-- The line `x = 0` (`3 ∣ n₄`), with its two nonzero classes. -/
def Lx : Finset G3 := {(0, 1), (0, 2)}
/-- The line `x + y = 0`. -/
def Lxy : Finset G3 := {(1, 2), (2, 1)}
/-- The line `x − y = 0`. -/
def Lxm : Finset G3 := {(1, 1), (2, 2)}
/-- The line `y = 0`. -/
def Ly : Finset G3 := {(1, 0), (2, 0)}

/-- The eight nonzero classes of `(ℤ/3)²`. -/
def nzClasses : Finset G3 := {(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)}

theorem Lx_eq_ker (g : G3) : g ∈ Lx ↔ g ≠ 0 ∧ g.1 = 0 := by decide +revert
theorem Lxy_eq_ker (g : G3) : g ∈ Lxy ↔ g ≠ 0 ∧ g.1 + g.2 = 0 := by decide +revert
theorem Lxm_eq_ker (g : G3) : g ∈ Lxm ↔ g ≠ 0 ∧ g.1 - g.2 = 0 := by decide +revert
theorem Ly_eq_ker (g : G3) : g ∈ Ly ↔ g ≠ 0 ∧ g.2 = 0 := by decide +revert

theorem Lx_card : Lx.card = 2 := by decide
theorem Lxy_card : Lxy.card = 2 := by decide
theorem Lxm_card : Lxm.card = 2 := by decide
theorem Ly_card : Ly.card = 2 := by decide

theorem nzClasses_card : nzClasses.card = 8 := by decide
theorem nzClasses_eq_erase : nzClasses = Finset.univ.erase (0 : G3) := by decide

theorem lines_union : Lx ∪ Lxy ∪ Lxm ∪ Ly = nzClasses := by decide
theorem lines_disjoint12 : Disjoint Lx Lxy := by decide
theorem lines_disjoint123 : Disjoint (Lx ∪ Lxy) Lxm := by decide
theorem lines_disjoint1234 : Disjoint ((Lx ∪ Lxy) ∪ Lxm) Ly := by decide

/-- Each nonzero class lies on exactly one of the four lines. -/
theorem existsUnique_line (g : G3) (hg : g ≠ 0) :
    (g ∈ Lx ∧ g ∉ Lxy ∧ g ∉ Lxm ∧ g ∉ Ly) ∨
    (g ∈ Lxy ∧ g ∉ Lx ∧ g ∉ Lxm ∧ g ∉ Ly) ∨
    (g ∈ Lxm ∧ g ∉ Lx ∧ g ∉ Lxy ∧ g ∉ Ly) ∨
    (g ∈ Ly ∧ g ∉ Lx ∧ g ∉ Lxy ∧ g ∉ Lxm) := by
  revert g hg
  decide

/-- The mass of a weight `w` on a finite set of classes. -/
def lineMass (w : G3 → ℝ) (s : Finset G3) : ℝ := ∑ g ∈ s, w g

theorem lineMass_nonneg {w : G3 → ℝ} (hw : ∀ g, 0 ≤ w g) (s : Finset G3) :
    0 ≤ lineMass w s :=
  Finset.sum_nonneg (fun g _ => hw g)

/-- The four line masses add up to the total mass on the eight nonzero classes. -/
theorem lineMass_partition (w : G3 → ℝ) :
    lineMass w Lx + lineMass w Lxy + lineMass w Lxm + lineMass w Ly
      = ∑ g ∈ nzClasses, w g := by
  have h1 : Disjoint Lx Lxy := by decide
  have h2 : Disjoint (Lx ∪ Lxy) Lxm := by decide
  have h3 : Disjoint ((Lx ∪ Lxy) ∪ Lxm) Ly := by decide
  have hun : Lx ∪ Lxy ∪ Lxm ∪ Ly = nzClasses := by decide
  simp only [lineMass]
  rw [← Finset.sum_union h1, ← Finset.sum_union h2, ← Finset.sum_union h3, hun]

/-- With `w(0,0) = 0` the total mass is the mass of the whole group. -/
theorem lineMass_partition' (w : G3 → ℝ) (h0 : w 0 = 0) :
    lineMass w Lx + lineMass w Lxy + lineMass w Lxm + lineMass w Ly
      = ∑ g : G3, w g := by
  rw [lineMass_partition, nzClasses_eq_erase, Finset.sum_erase (s := (Finset.univ : Finset G3)) h0]

/-- Any subset of the nonzero classes has mass at most the total mass `1`. -/
theorem lineMass_le_one {w : G3 → ℝ} (hw : ∀ g, 0 ≤ w g) (s : Finset G3)
    (hs : s ⊆ nzClasses)
    (h1 : lineMass w Lx + lineMass w Lxy + lineMass w Lxm + lineMass w Ly = 1) :
    lineMass w s ≤ 1 := by
  have h := lineMass_partition w
  have hle : lineMass w s ≤ ∑ g ∈ nzClasses, w g := by
    unfold lineMass
    exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun g _ _ => hw g)
  linarith

/-- **T2 (i)**: the symmetrised value of the two pair-sums of the four line masses. -/
theorem symmetrised_eq_half_total (w : G3 → ℝ) :
    (1/2 : ℝ) * ((lineMass w Lx + lineMass w Lxy) + (lineMass w Lxm + lineMass w Ly))
      = (1/2 : ℝ) * (lineMass w Lx + lineMass w Lxy + lineMass w Lxm + lineMass w Ly) := by
  ring

/-- **T2 (i)**, normalised: weights on the eight nonzero classes whose four line masses sum to
`1` have symmetrised value `½`. -/
theorem symmetrised_value (w : G3 → ℝ)
    (h1 : lineMass w Lx + lineMass w Lxy + lineMass w Lxm + lineMass w Ly = 1) :
    (1/2 : ℝ) * ((lineMass w Lx + lineMass w Lxy) + (lineMass w Lxm + lineMass w Ly)) = 1/2 := by
  rw [symmetrised_eq_half_total, h1]; norm_num

/-- **T2 (i)**, with the nonnegativity of the weights: the two pair-sums of the four line masses
are probabilities, lying in `[0,1]`. -/
theorem pair_sums_bounds {w : G3 → ℝ} (hw : ∀ g, 0 ≤ w g)
    (h1 : lineMass w Lx + lineMass w Lxy + lineMass w Lxm + lineMass w Ly = 1) :
    0 ≤ lineMass w Lx + lineMass w Lxy ∧ lineMass w Lx + lineMass w Lxy ≤ 1 ∧
      0 ≤ lineMass w Lxm + lineMass w Ly ∧ lineMass w Lxm + lineMass w Ly ≤ 1 := by
  have hx := lineMass_nonneg hw Lx
  have hxy := lineMass_nonneg hw Lxy
  have hxm := lineMass_nonneg hw Lxm
  have hy := lineMass_nonneg hw Ly
  refine ⟨by linarith, ?_, by linarith, ?_⟩ <;> linarith

/-- **T2 (i)** in probability form: a nonnegative weight supported off `(0,0)` with total mass
`1`, read through the four line masses. -/
theorem symmetrised_value_of_probability {w : G3 → ℝ} (hw : ∀ g, 0 ≤ w g) (h0 : w 0 = 0)
    (htot : ∑ g : G3, w g = 1) :
    lineMass w Lx + lineMass w Lxy + lineMass w Lxm + lineMass w Ly = 1 ∧
      0 ≤ lineMass w Lx + lineMass w Lxy ∧ lineMass w Lx + lineMass w Lxy ≤ 1 ∧
      (1/2 : ℝ) * ((lineMass w Lx + lineMass w Lxy) + (lineMass w Lxm + lineMass w Ly)) = 1/2 := by
  have h := lineMass_partition' w h0
  have h1 : lineMass w Lx + lineMass w Lxy + lineMass w Lxm + lineMass w Ly = 1 := by
    rw [h, htot]
  obtain ⟨ha, hb, -, -⟩ := pair_sums_bounds hw h1
  exact ⟨h1, ha, hb, symmetrised_value w h1⟩

end FourLines

/-! ## 2. The exact values: `c = −727/729`, the defect, and the affine family -/

section Constants

/-- `c = −727/729`, the `q = 3` ray average of the twist `ε = 2·1_{3 ∣ n₄} − 1` off the
rays with `3 ∣ n₄`. -/
def cPhi : ℝ := -727/729

/-- `c = 2·3⁻⁶ − 1`: the `q⁻⁶` law (`thm:q6`) at `q = 3` applied to `ε = 2·1_{3 ∣ n₄} − 1`. -/
theorem cPhi_eq : cPhi = 2 * (3:ℝ)^(-6:ℤ) - 1 := by
  unfold cPhi; norm_num

/-- The paper's `(1 + 3c)/4` at `c = −727/729`. -/
theorem symmetrised_value_at_cPhi : (1 + 3*cPhi)/4 = -121/243 := by
  unfold cPhi; norm_num

/-- `61/243 = (1 − 121/243)/2`. -/
theorem sixtyOne : (61:ℝ)/243 = (1 - 121/243)/2 := by norm_num

/-- `ρ` of the twist `ε = 2·1_{3 ∣ n₄} − 1` as a function of the parameter `P = 2 M_x`. -/
def rhoTwist (P : ℝ) : ℝ := (728*P - 727)/729

/-- `ρ` of the indicator `1_{3 ∣ n₄}` as a function of `P = 2 M_x`. -/
def rhoInd (P : ℝ) : ℝ := (364*P + 1)/729

/-- The defect of the symmetrised formula. -/
def defect (P : ℝ) : ℝ := (728/729) * (P - 1/2)

theorem rhoTwist_eq_two_rhoInd_sub_one (P : ℝ) : rhoTwist P = 2*rhoInd P - 1 := by
  unfold rhoTwist rhoInd; ring

/-- **T2 (ii)**: the defect of the symmetrised formula is `(728/729)(P − ½)`. -/
theorem rhoTwist_eq_sym_plus_defect (P : ℝ) :
    rhoTwist P = (1 + 3*cPhi)/4 + defect P := by
  unfold rhoTwist defect cPhi; ring

/-- The same identity with the `q⁻⁶` law displayed: `ρ = (1 − 3⁻⁶) P − 1 + 2·3⁻⁶`. -/
theorem rhoTwist_eq_form (P : ℝ) :
    rhoTwist P = (1 - (3:ℝ)^(-6:ℤ)) * P - 1 + 2*(3:ℝ)^(-6:ℤ) := by
  unfold rhoTwist; norm_num; ring

theorem rhoTwist_zero : rhoTwist 0 = cPhi := by unfold rhoTwist cPhi; norm_num
theorem rhoTwist_one : rhoTwist 1 = 1/729 := by unfold rhoTwist; norm_num
theorem rhoTwist_half : rhoTwist (1/2) = -121/243 := by unfold rhoTwist; norm_num
theorem rhoInd_half : rhoInd (1/2) = 61/243 := by unfold rhoInd; norm_num
theorem rhoInd_zero : rhoInd 0 = 1/729 := by unfold rhoInd; norm_num
theorem rhoInd_one : rhoInd 1 = 365/729 := by unfold rhoInd; norm_num
theorem defect_half : defect (1/2) = 0 := by unfold defect; norm_num

theorem defect_bounds {P : ℝ} (h0 : 0 ≤ P) (h1 : P ≤ 1) :
    -(364/729) ≤ defect P ∧ defect P ≤ 364/729 := by
  constructor <;> unfold defect <;> nlinarith

theorem rhoInd_bounds {P : ℝ} (h0 : 0 ≤ P) (h1 : P ≤ 1) :
    0 ≤ rhoInd P ∧ rhoInd P ≤ 1 := by
  constructor <;> unfold rhoInd <;> nlinarith

theorem rhoTwist_bounds {P : ℝ} (h0 : 0 ≤ P) (h1 : P ≤ 1) :
    -(727/729) ≤ rhoTwist P ∧ rhoTwist P ≤ 1/729 := by
  constructor <;> unfold rhoTwist <;> nlinarith

/-- The symmetrised value `−121/243` is attained exactly at `P = ½`. -/
theorem rhoTwist_eq_sym_iff (P : ℝ) : rhoTwist P = -121/243 ↔ P = 1/2 := by
  unfold rhoTwist
  constructor
  · intro h
    have h' : (728:ℝ)*P - 727 = 729*(-121/243) := by
      have h2 : 728*P - 727 = (-121/243)*729 := by rw [← h]; field_simp
      linarith
    have : (729:ℝ)*(-121/243) = -363 := by norm_num
    nlinarith
  · intro h; subst h; norm_num

/-- The mass-weighted value of a class function on the eight nonzero classes. -/
def massValue (w : G3 → ℝ) (v : G3 → ℝ) : ℝ := ∑ g ∈ nzClasses, w g * v g

theorem nzClasses_eq_union : nzClasses = Lx ∪ (Lxy ∪ (Lxm ∪ Ly)) := by decide

/-- Summing over the partition of the nonzero classes by the four lines. -/
theorem sum_over_partition (f : G3 → ℝ) :
    ∑ g ∈ nzClasses, f g
      = ∑ g ∈ Lx, f g + (∑ g ∈ Lxy, f g + (∑ g ∈ Lxm, f g + ∑ g ∈ Ly, f g)) := by
  have h1 : Disjoint Lx (Lxy ∪ (Lxm ∪ Ly)) := by decide
  have h2 : Disjoint Lxy (Lxm ∪ Ly) := by decide
  have h3 : Disjoint Lxm Ly := by decide
  rw [nzClasses_eq_union, Finset.sum_union h1, Finset.sum_union h2, Finset.sum_union h3]

theorem mem_Lx_not_of_mem_rest {g : G3} (hg : g ∈ Lxy ∪ (Lxm ∪ Ly)) : g ∉ Lx := by
  have h : Disjoint Lx (Lxy ∪ (Lxm ∪ Ly)) := by decide
  exact Finset.disjoint_right.mp h hg

/-- A class function taking `a` on the line `x = 0` and `b` elsewhere has mass-weighted value
`a M_x + b (M_xy + M_xm + M_y)`. -/
theorem massValue_two_level (w : G3 → ℝ) (a b : ℝ) :
    massValue w (fun g => if g ∈ Lx then a else b)
      = a * lineMass w Lx + b * (lineMass w Lxy + lineMass w Lxm + lineMass w Ly) := by
  unfold massValue lineMass
  rw [sum_over_partition (fun g => w g * (if g ∈ Lx then a else b))]
  have hx : ∑ g ∈ Lx, w g * (if g ∈ Lx then a else b) = ∑ g ∈ Lx, w g * a := by
    exact Finset.sum_congr rfl (fun g hg => by simp [hg])
  have hxy : ∑ g ∈ Lxy, w g * (if g ∈ Lx then a else b) = (∑ g ∈ Lxy, w g) * b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun g hg => by
      have h : g ∉ Lx := mem_Lx_not_of_mem_rest (by simp [hg])
      simp [h])
  have hxm : ∑ g ∈ Lxm, w g * (if g ∈ Lx then a else b) = (∑ g ∈ Lxm, w g) * b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun g hg => by
      have h : g ∉ Lx := mem_Lx_not_of_mem_rest (by simp [hg])
      simp [h])
  have hy : ∑ g ∈ Ly, w g * (if g ∈ Lx then a else b) = (∑ g ∈ Ly, w g) * b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun g hg => by
      have h : g ∉ Lx := mem_Lx_not_of_mem_rest (by simp [hg])
      simp [h])
  rw [hx, hxy, hxm, hy]
  have hx' : ∑ g ∈ Lx, w g * a = (∑ g ∈ Lx, w g) * a := (Finset.sum_mul ..).symm
  rw [hx']
  ring

/-- The twist `ε = 2·1_{3 ∣ n₄} − 1` read on classes mod 3: its `q = 3` ray average is `1` on
the line `3 ∣ n₄` and `c = −727/729` on the other three lines (T3's `ray_average_normalised`). -/
def twistClass : G3 → ℝ := fun g => if g ∈ Lx then 1 else cPhi

/-- The indicator `1_{3 ∣ n₄}` read on classes mod 3: ray average `1` on `Lx`, `3⁻⁶` elsewhere. -/
def indClass : G3 → ℝ := fun g => if g ∈ Lx then 1 else (3:ℝ)^(-6:ℤ)

theorem massValue_twistClass (w : G3 → ℝ) :
    massValue w twistClass
      = lineMass w Lx + cPhi * (lineMass w Lxy + lineMass w Lxm + lineMass w Ly) := by
  have h := massValue_two_level w 1 cPhi
  have h1 : (fun g => if g ∈ Lx then (1:ℝ) else cPhi) = twistClass := rfl
  rw [h1] at h
  simpa [one_mul] using h

theorem massValue_indClass (w : G3 → ℝ) :
    massValue w indClass
      = lineMass w Lx + (3:ℝ)^(-6:ℤ) * (lineMass w Lxy + lineMass w Lxm + lineMass w Ly) := by
  have h := massValue_two_level w 1 ((3:ℝ)^(-6:ℤ))
  have h1 : (fun g => if g ∈ Lx then (1:ℝ) else (3:ℝ)^(-6:ℤ)) = indClass := rfl
  rw [h1] at h
  simpa [one_mul] using h

/-- **T2 (ii)**: the mass-weighted value of the twist is `(728 P − 727)/729` with `P = 2 M_x`. -/
theorem massValue_twistClass_eq_rhoTwist (w : G3 → ℝ)
    (hsum : lineMass w Lx + lineMass w Lxy + lineMass w Lxm + lineMass w Ly = 1) :
    massValue w twistClass = rhoTwist (2 * lineMass w Lx) := by
  rw [massValue_twistClass]
  have h : lineMass w Lxy + lineMass w Lxm + lineMass w Ly = 1 - lineMass w Lx := by linarith
  rw [h]; unfold rhoTwist cPhi; ring

/-- **T2 (ii)**: the mass-weighted value of `1_{3 ∣ n₄}` is `(364 P + 1)/729` with `P = 2 M_x`. -/
theorem massValue_indClass_eq_rhoInd (w : G3 → ℝ)
    (hsum : lineMass w Lx + lineMass w Lxy + lineMass w Lxm + lineMass w Ly = 1) :
    massValue w indClass = rhoInd (2 * lineMass w Lx) := by
  rw [massValue_indClass]
  have h : lineMass w Lxy + lineMass w Lxm + lineMass w Ly = 1 - lineMass w Lx := by linarith
  rw [h]; unfold rhoInd
  norm_num
  ring

/-- At the equidistributed masses `M_x = ¼` the twist value is the paper's symmetrised value
`(1 + 3c)/4 = −121/243`. -/
theorem massValue_twistClass_of_quarter (w : G3 → ℝ)
    (hsum : lineMass w Lx + lineMass w Lxy + lineMass w Lxm + lineMass w Ly = 1)
    (hq : lineMass w Lx = 1/4) :
    massValue w twistClass = -121/243 := by
  rw [massValue_twistClass]
  have hrest : lineMass w Lxy + lineMass w Lxm + lineMass w Ly = 3/4 := by linarith
  rw [hq, hrest]
  have h : (1 + 3*cPhi)/4 = -121/243 := symmetrised_value_at_cPhi
  unfold cPhi at h ⊢
  linarith

end Constants

/-! ## 3. The four-atom weight at `r = φ` (`cor:phi`) -/

section FourAtoms

abbrev G2 := ZMod 2 × ZMod 2

@[simp] theorem z2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
@[simp] theorem z2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

/-- The character `χ_a(x) = (−1)^{a·x}` of `(ℤ/2)²`. -/
def chi (a x : G2) : ℝ := if a.1 * x.1 + a.2 * x.2 = 0 then 1 else -1

/-- `M = [[1,1],[1,2]]` acting on classes mod 2: `(x,y) ↦ (x+y, x)`. -/
def Mcls (x : G2) : G2 := (x.1 + x.2, x.1)

theorem Mcls_00 : Mcls 0 = 0 := by decide
theorem Mcls_10 : Mcls (1,0) = (1,1) := by decide
theorem Mcls_11 : Mcls (1,1) = (0,1) := by decide
theorem Mcls_01 : Mcls (0,1) = (1,0) := by decide
theorem Mcls2_00 : Mcls (Mcls 0) = 0 := by decide
theorem Mcls2_10 : Mcls (Mcls (1,0)) = (0,1) := by decide
theorem Mcls2_11 : Mcls (Mcls (1,1)) = (1,0) := by decide
theorem Mcls2_01 : Mcls (Mcls (0,1)) = (1,1) := by decide

/-- `M` has order `3` on the classes mod 2. -/
theorem Mcls_cube (x : G2) : Mcls (Mcls (Mcls x)) = x := by decide +revert

/-- `M` is a single 3-cycle on the three nonzero classes of `(ℤ/2)²`. -/
theorem Mcls_cycle : Mcls (1,0) = (1,1) ∧ Mcls (1,1) = (0,1) ∧ Mcls (0,1) = (1,0) := by decide

theorem univ_G2 : (Finset.univ : Finset G2) = {0, (1,0), (0,1), (1,1)} := by decide

theorem sum_univ_G2 (f : G2 → ℝ) :
    ∑ g : G2, f g = f 0 + f (1,0) + f (0,1) + f (1,1) := by
  rw [univ_G2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  ring

theorem quad_cases (g : G2) : g = 0 ∨ g = (1,0) ∨ g = (0,1) ∨ g = (1,1) := by decide +revert
theorem ne_zero_cases {g : G2} (hg : g ≠ 0) : g = (1,0) ∨ g = (0,1) ∨ g = (1,1) := by
  revert g hg; decide

/-- The Birkhoff average `q(g) = (1/3) ∑_{j<3} p(M^j g)` of `thm:fouratom`. -/
def qavg (p : G2 → ℝ) (g : G2) : ℝ := (p g + p (Mcls g) + p (Mcls (Mcls g)))/3

/-- The four-atom weight `c(g) = δ_{g0}/64 + (63/64) q(g)` of `thm:fouratom`. -/
def atom (q : G2 → ℝ) (g : G2) : ℝ := (if g = 0 then 1/64 else 0) + (63/64) * q g

/-- `(−1)^{Q₀}` read on classes mod 2, where `Q₀ = n₄² + n₄ n₀ − n₀²` is the norm form of
`ℤ[φ]`. -/
def epsQ0 (g : G2) : ℝ := if g.1*g.1 + g.1*g.2 - g.2*g.2 = 0 then 1 else -1

/-- A primitive vector is never `≡ (0,0) mod 2`; hence `p(0) = 0` for a primitive-ladder
density. -/
theorem primitive_class_ne_zero (a b : ℤ) (h : Int.gcd a b = 1) :
    ((a : ZMod 2), (b : ZMod 2)) ≠ 0 := by
  intro hab
  have ha : (a : ZMod 2) = 0 := by simpa using congrArg Prod.fst hab
  have hb : (b : ZMod 2) = 0 := by simpa using congrArg Prod.snd hab
  have h2a : (2:ℤ) ∣ a := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha
    simpa using this
  have h2b : (2:ℤ) ∣ b := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb
    simpa using this
  have h2g : (2:ℤ) ∣ (Int.gcd a b : ℤ) := by
    exact_mod_cast Int.dvd_gcd h2a h2b
  rw [h] at h2g
  norm_num at h2g

theorem qavg_zero (p : G2 → ℝ) (hp0 : p 0 = 0) : qavg p 0 = 0 := by
  unfold qavg; simp [hp0, Mcls_00]

/-- At `r = φ` the matrix has order 3 and cycles the nonzero classes, so the Birkhoff average
is `⅓` on each nonzero class and `0` at `(0,0)`. -/
theorem qavg_ne_zero (p : G2 → ℝ) (hsum : ∑ g : G2, p g = 1) (hp0 : p 0 = 0)
    {g : G2} (hg : g ≠ 0) : qavg p g = 1/3 := by
  have hsum' : p 0 + p (1,0) + p (0,1) + p (1,1) = 1 := by
    rw [← sum_univ_G2]; exact hsum
  rcases ne_zero_cases hg with rfl | rfl | rfl
  · unfold qavg; rw [Mcls_10, Mcls_11]; linarith
  · unfold qavg; rw [Mcls_01, Mcls_10]; linarith
  · unfold qavg; rw [Mcls_11, Mcls_01]; linarith

theorem atom_zero (q : G2 → ℝ) : atom q 0 = 1/64 + (63/64) * q 0 := by
  unfold atom; norm_num

theorem atom_of_ne_zero (q : G2 → ℝ) {g : G2} (hg : g ≠ 0) : atom q g = (63/64) * q g := by
  unfold atom; rw [if_neg hg]; ring

theorem atom_nonneg {q : G2 → ℝ} (hq : ∀ g, 0 ≤ q g) (g : G2) : 0 ≤ atom q g := by
  unfold atom
  split_ifs with h
  · have := hq g; positivity
  · have := hq g; positivity

theorem qavg_nonneg {p : G2 → ℝ} (hp : ∀ g, 0 ≤ p g) (g : G2) : 0 ≤ qavg p g := by
  unfold qavg
  have := hp g; have := hp (Mcls g); have := hp (Mcls (Mcls g))
  positivity

theorem sum_compose_Mcls (p : G2 → ℝ) : ∑ g : G2, p (Mcls g) = ∑ g : G2, p g := by
  rw [sum_univ_G2 (fun g => p (Mcls g)), sum_univ_G2 p, Mcls_00, Mcls_10, Mcls_11, Mcls_01]
  ring

theorem sum_compose_Mcls2 (p : G2 → ℝ) : ∑ g : G2, p (Mcls (Mcls g)) = ∑ g : G2, p g := by
  rw [sum_univ_G2 (fun g => p (Mcls (Mcls g))), sum_univ_G2 p,
    Mcls2_00, Mcls2_10, Mcls2_11, Mcls2_01]
  ring

theorem qavg_sum (p : G2 → ℝ) (hsum : ∑ g : G2, p g = 1) : ∑ g : G2, qavg p g = 1 := by
  unfold qavg
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_compose_Mcls, sum_compose_Mcls2, hsum]
  norm_num

theorem atom_sum (q : G2 → ℝ) (hq : ∑ g : G2, q g = 1) : ∑ g : G2, atom q g = 1 := by
  rw [sum_univ_G2, atom_zero, atom_of_ne_zero q (by decide), atom_of_ne_zero q (by decide),
    atom_of_ne_zero q (by decide)]
  have hq' : q 0 + q (1,0) + q (0,1) + q (1,1) = 1 := by rw [← sum_univ_G2]; exact hq
  linarith

/-- **`cor:phi`, the four atoms**: `c = (1/64, 21/64, 21/64, 21/64)`, nonnegative, total mass
`1`. -/
theorem phi_atoms (p : G2 → ℝ) (hp : ∀ g, 0 ≤ p g) (hp0 : p 0 = 0)
    (hsum : ∑ g : G2, p g = 1) :
    atom (qavg p) 0 = 1/64 ∧ (∀ g : G2, g ≠ 0 → atom (qavg p) g = 21/64) ∧
      (∀ g : G2, 0 ≤ atom (qavg p) g) ∧ (∑ g : G2, atom (qavg p) g = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [atom_zero, qavg_zero p hp0]; norm_num
  · intro g hg
    rw [atom_of_ne_zero _ hg, qavg_ne_zero p hsum hp0 hg]
    norm_num
  · intro g
    exact atom_nonneg (qavg_nonneg hp) g
  · exact atom_sum (qavg p) (qavg_sum p hsum)

theorem atom_zero_eq (p : G2 → ℝ) (hp0 : p 0 = 0) : atom (qavg p) 0 = 1/64 := by
  rw [atom_zero, qavg_zero p hp0]; norm_num

theorem atom_ne_zero_eq (p : G2 → ℝ) (hsum : ∑ g : G2, p g = 1) (hp0 : p 0 = 0)
    {g : G2} (hg : g ≠ 0) : atom (qavg p) g = 21/64 := by
  rw [atom_of_ne_zero _ hg, qavg_ne_zero p hsum hp0 hg]; norm_num

theorem chi_zero_right (a : G2) : chi a 0 = 1 := by unfold chi; norm_num

theorem chi_trivial (g : G2) : chi 0 g = 1 := by unfold chi; norm_num

/-- The nontrivial characters are orthogonal on `(ℤ/2)²`. -/
theorem sum_chi_nontriv (a : G2) (ha : a ≠ 0) : ∑ g : G2, chi a g = 0 := by
  rcases ne_zero_cases ha with rfl | rfl | rfl <;> (rw [sum_univ_G2]; simp [chi])

/-- `ρ(1) = 1`. -/
theorem phi_rho_trivial (p : G2 → ℝ) (hsum : ∑ g : G2, p g = 1) :
    ∑ g : G2, atom (qavg p) g * chi 0 g = 1 := by
  simp only [chi_trivial, mul_one]
  exact atom_sum (qavg p) (qavg_sum p hsum)

/-- **`cor:phi`**: `ρ(χ) = −5/16` for each of the three nontrivial characters at `r = φ`. -/
theorem phi_rho_character (p : G2 → ℝ) (hp0 : p 0 = 0) (hsum : ∑ g : G2, p g = 1)
    (a : G2) (ha : a ≠ 0) :
    ∑ g : G2, atom (qavg p) g * chi a g = -5/16 := by
  rw [sum_univ_G2, atom_zero_eq p hp0, atom_ne_zero_eq p hsum hp0 (by decide),
    atom_ne_zero_eq p hsum hp0 (by decide), atom_ne_zero_eq p hsum hp0 (by decide),
    chi_zero_right]
  have hchi : chi a (1,0) + chi a (0,1) + chi a (1,1) = -1 := by
    have h := sum_chi_nontriv a ha
    rw [sum_univ_G2, chi_zero_right] at h
    linarith
  have : (1/64 : ℝ) * 1 + 21/64 * chi a (1,0) + 21/64 * chi a (0,1) + 21/64 * chi a (1,1)
      = 1/64 + 21/64 * (chi a (1,0) + chi a (0,1) + chi a (1,1)) := by ring
  rw [this, hchi]; norm_num

/-- `(−1)^{Q₀} = ½(χ₁₁ + χ₀₁ + χ₁₀ − 1)` on classes mod 2. -/
theorem epsQ0_eq (g : G2) :
    epsQ0 g = (chi (1,1) g + chi (0,1) g + chi (1,0) g - 1)/2 := by
  rcases quad_cases g with rfl | rfl | rfl | rfl <;> simp [epsQ0, chi] <;> norm_num

/-- **`cor:phi`, the last entry**: `ρ((−1)^{Q₀}) = −31/32` at `r = φ`. -/
theorem phi_rho_Q0 (p : G2 → ℝ) (hp0 : p 0 = 0) (hsum : ∑ g : G2, p g = 1) :
    ∑ g : G2, atom (qavg p) g * epsQ0 g = -31/32 := by
  have e : ∀ g : G2, atom (qavg p) g * epsQ0 g
      = (1/2) * (atom (qavg p) g * chi (1,1) g + atom (qavg p) g * chi (0,1) g
          + atom (qavg p) g * chi (1,0) g - atom (qavg p) g) := by
    intro g; rw [epsQ0_eq g]; ring
  simp only [e, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [phi_rho_character p hp0 hsum (1,1) (by decide),
    phi_rho_character p hp0 hsum (0,1) (by decide),
    phi_rho_character p hp0 hsum (1,0) (by decide),
    atom_sum (qavg p) (qavg_sum p hsum)]
  norm_num

/-- **`thm:fouratom`, the sharpest check, at `r = φ`**: `ρ(1) + ρ(χ₁₀) + ρ(χ₀₁) + ρ(χ₁₁) = 1/16`
(the note's `1 − 3·5/16`). -/
theorem phi_four_atom_check (p : G2 → ℝ) (hp0 : p 0 = 0) (hsum : ∑ g : G2, p g = 1) :
    (∑ g : G2, atom (qavg p) g * chi 0 g) + (∑ g : G2, atom (qavg p) g * chi (1,0) g)
      + (∑ g : G2, atom (qavg p) g * chi (0,1) g) + (∑ g : G2, atom (qavg p) g * chi (1,1) g)
      = 1/16 := by
  rw [phi_rho_trivial p hsum, phi_rho_character p hp0 hsum (1,0) (by decide),
    phi_rho_character p hp0 hsum (0,1) (by decide),
    phi_rho_character p hp0 hsum (1,1) (by decide)]
  norm_num

end FourAtoms

/-! ## Audit -/

section Audit

#print axioms TwistedPhiValues.lines_union
#print axioms TwistedPhiValues.existsUnique_line
#print axioms TwistedPhiValues.lineMass_partition
#print axioms TwistedPhiValues.symmetrised_value
#print axioms TwistedPhiValues.cPhi_eq
#print axioms TwistedPhiValues.symmetrised_value_at_cPhi
#print axioms TwistedPhiValues.sixtyOne
#print axioms TwistedPhiValues.rhoTwist_eq_two_rhoInd_sub_one
#print axioms TwistedPhiValues.rhoTwist_eq_sym_plus_defect
#print axioms TwistedPhiValues.rhoTwist_eq_form
#print axioms TwistedPhiValues.rhoTwist_eq_sym_iff
#print axioms TwistedPhiValues.rhoInd_bounds
#print axioms TwistedPhiValues.defect_bounds
#print axioms TwistedPhiValues.rhoTwist_bounds
#print axioms TwistedPhiValues.massValue_two_level
#print axioms TwistedPhiValues.massValue_twistClass_eq_rhoTwist
#print axioms TwistedPhiValues.massValue_indClass_eq_rhoInd
#print axioms TwistedPhiValues.massValue_twistClass_of_quarter
#print axioms TwistedPhiValues.Mcls_cube
#print axioms TwistedPhiValues.Mcls_cycle
#print axioms TwistedPhiValues.primitive_class_ne_zero
#print axioms TwistedPhiValues.qavg_ne_zero
#print axioms TwistedPhiValues.phi_atoms
#print axioms TwistedPhiValues.phi_rho_trivial
#print axioms TwistedPhiValues.phi_rho_character
#print axioms TwistedPhiValues.phi_rho_Q0
#print axioms TwistedPhiValues.phi_four_atom_check
#print axioms TwistedPhiValues.symmetrised_value_of_probability
#print axioms TwistedPhiValues.pair_sums_bounds

end Audit

end

end TwistedPhiValues
