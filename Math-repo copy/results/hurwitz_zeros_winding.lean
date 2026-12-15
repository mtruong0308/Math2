/-
# Cone-subdivision argument tracking

The direct contour count for `N 39.5 ≤ 6` needs to turn *pointwise* enclosures of `ζ` on the
boundary of a rectangle into a *count of zeros*.  The missing step is geometric, and it is the
content of this file.

The idea: suppose the boundary curve is cut at parameter values `t_0 < t_1 < … < t_m` and the
sample `c i = f (t i)` satisfies

    ‖f t − c i‖ < ‖c i‖      for t in the i-th piece.                       (cone condition)

Then, on that piece, `f t` lies in the open half-plane `{w | 0 < (w * conj (c i)).re}` through the
origin, which contains `c i` and has aperture `π`.  Consequently

* every `f t` is nonzero on the piece (the whole segment from `c i` to `f t` is in the half-plane);
* the principal argument of the ratio `f t / c i` is confined to `(-π/2, π/2)`, so the argument
  change of `f` over the piece is the *real* number `(f (t (i+1)) / c i).arg - (f (t i) / c i).arg`;
* the argument change over a piece is therefore `< π` in modulus, which is exactly what makes the
  sampled polygon and the true curve homotopic in `ℂ ∖ {0}` (no winding can be lost or gained
  inside a piece).

The last theorem here extracts the arithmetic consequence that a *count* needs: for a closed
polygon satisfying the cone condition, the sum of the principal ratio-arguments is an integral
multiple of `2π`.  That sum is what a rigorous numerical certificate has to evaluate.

Everything in this file is proved; nothing is assumed.  The remaining (classical, and planned)
step — that this integer is the winding number of the curve, hence via the argument principle the
number of zeros of `ζ` — is *not* proved here and is stated at the end as `WindingBridge`.

Compile with:  `lean cone.lean`
-/
import Mathlib

open Complex
open scoped ComplexConjugate

namespace ZetaNumerics

/-! ## 1. The half-plane test

The single geometric fact on which everything rests: `z` is closer to `c` than `c` is to the
origin, so `z` and `c` lie on the same side of the line through the origin perpendicular to `c`.
-/

/-- For any `w`, `c`: `-(‖w‖ * ‖c‖) ≤ re (w * conj c)`.  (Two-dimensional Cauchy–Schwarz.) -/
theorem neg_norm_mul_norm_le_re_mul_conj (w c : ℂ) : -(‖w‖ * ‖c‖) ≤ (w * conj c).re := by
  have h : |(w * conj c).re| ≤ ‖w * conj c‖ := Complex.abs_re_le_norm _
  rw [norm_mul, norm_conj] at h
  linarith [neg_abs_le ((w * conj c).re)]

/-- **The half-plane test.**  If `‖z - c‖ < ‖c‖` then `0 < (z * conj c).re`, i.e. the angle
between `z` and `c` is less than `π/2`; in particular `z ≠ 0`. -/
theorem re_mul_conj_pos_of_norm_sub_lt {z c : ℂ} (h : ‖z - c‖ < ‖c‖) : 0 < (z * conj c).re := by
  have hc : 0 < ‖c‖ := lt_of_le_of_lt (norm_nonneg _) h
  have hsplit : z * conj c = (z - c) * conj c + c * conj c := by ring
  have hc2 : (c * conj c).re = ‖c‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsplit, Complex.add_re, hc2]
  have := neg_norm_mul_norm_le_re_mul_conj (z - c) c
  nlinarith

/-- The half-plane test, with the zero excluded explicitly. -/
theorem ne_zero_of_norm_sub_lt {z c : ℂ} (h : ‖z - c‖ < ‖c‖) : z ≠ 0 := by
  intro h0
  have hlt : (0 : ℝ) < (z * conj c).re := re_mul_conj_pos_of_norm_sub_lt h
  rw [h0] at hlt
  simp at hlt

/-- `‖c‖ > 0` is forced by the half-plane test. -/
theorem norm_pos_of_norm_sub_lt {z c : ℂ} (h : ‖z - c‖ < ‖c‖) : 0 < ‖c‖ :=
  lt_of_le_of_lt (norm_nonneg _) h

/-- The ratio `z / c` has positive real part under the half-plane test. -/
theorem div_re_pos_of_norm_sub_lt {z c : ℂ} (h : ‖z - c‖ < ‖c‖) : 0 < (z / c).re := by
  have hc : 0 < Complex.normSq c := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_of_norm_sub_lt h) 2
  have hsplit : z / c = (z * conj c) * ((Complex.normSq c)⁻¹ : ℝ) := by
    rw [div_eq_mul_inv, Complex.inv_def]
    ring
  have hre : ((z * conj c) * ((Complex.normSq c)⁻¹ : ℝ)).re
      = (z * conj c).re * (Complex.normSq c)⁻¹ := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hsplit, hre]
  exact mul_pos (re_mul_conj_pos_of_norm_sub_lt h) (inv_pos.mpr hc)

/-- **Argument confinement.**  Under the half-plane test the principal argument of the ratio
`z / c` is confined to `(-π/2, π/2)`; this is the branch-free statement, since `z / c` stays in
the right half-plane and the principal branch has no cut there. -/
theorem abs_arg_div_lt_pi_div_two {z c : ℂ} (h : ‖z - c‖ < ‖c‖) :
    |(z / c).arg| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (div_re_pos_of_norm_sub_lt h))

/-! ## 2. Convexity: the test propagates along a segment

The set `{w | 0 < (w * conj c).re}` is an open half-plane, hence convex, so the whole segment
between two points passing the test passes it too.  This is what makes the linear interpolant of
the samples avoid `0`, and hence what makes the sampled polygon homotopic to the true curve.
-/

/-- The half-plane condition is convex. -/
theorem re_mul_conj_pos_segment {a b c : ℂ} (ha : ‖a - c‖ < ‖c‖) (hb : ‖b - c‖ < ‖c‖)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < (((1 - u) * a + u * b) * conj c).re := by
  have hkey : (((1 - u) * a + u * b) * conj c).re
      = (1 - u) * (a * conj c).re + u * (b * conj c).re := by
    have hsplit : ((1 - u) * a + u * b) * conj c
        = (1 - u) * (a * conj c) + u * (b * conj c) := by ring
    rw [hsplit]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul]
  rw [hkey]
  have h1 := re_mul_conj_pos_of_norm_sub_lt ha
  have h2 := re_mul_conj_pos_of_norm_sub_lt hb
  rcases eq_or_lt_of_le hu1 with rfl | hlt
  · simpa using h2
  · have h3 : 0 < 1 - u := by linarith
    have h4 : 0 < (1 - u) * (a * conj c).re := mul_pos h3 h1
    have h5 : 0 ≤ u * (b * conj c).re := mul_nonneg hu h2.le
    linarith

/-! ## 3. The sampled polygon misses `0`

With the *step* condition `‖c (i+1) - c i‖ < ‖c i‖`, each sample passes the test with base point
`c i`, so both ends of the segment pass it, so the whole segment does.
-/

/-- Each side of the sampled polygon misses the origin. -/
theorem polygon_seg_nonzero {c : ℕ → ℂ} {m : ℕ}
    (hstep : ∀ i < m, ‖c (i + 1) - c i‖ < ‖c i‖) {i : ℕ} (hi : i < m)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < (((1 - u) * c i + u * c (i + 1)) * conj (c i)).re := by
  have hb := hstep i hi
  have ha : ‖c i - c i‖ < ‖c i‖ := by
    simpa using lt_of_le_of_lt (norm_nonneg _) hb
  exact re_mul_conj_pos_segment ha hb hu hu1

/-- Consequently every point of the sampled polygon is nonzero. -/
theorem polygon_seg_ne_zero {c : ℕ → ℂ} {m : ℕ}
    (hstep : ∀ i < m, ‖c (i + 1) - c i‖ < ‖c i‖) {i : ℕ} (hi : i < m)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u) * c i + u * c (i + 1) ≠ 0 := by
  intro h0
  have hpos := polygon_seg_nonzero hstep hi hu hu1
  rw [h0] at hpos
  simp at hpos

/-! ## 4. The sampling budget: how an enclosure turns into a cone test

In practice `ζ` is not known exactly: a rigorous computation produces a *model* `p` (a polynomial
with rational coefficients) with `‖ζ s - p s‖ ≤ ε` on the piece, and a bound `ρ` on how much `p`
moves across the piece.  Then the cone test holds as soon as `ρ + 3ε < ‖p s₀‖`.  This is the
exact quantity a certificate has to verify with rational arithmetic.
-/

/-- **Sampling budget.**  If `p` is within `ε` of `f` at both ends of a piece and moves by at most
`ρ` across it, then `ρ + 3 * ε < ‖p s₀‖` forces the cone condition at `s₀`. -/
theorem cone_test_of_approx {f p : ℂ → ℂ} {s s₀ : ℂ} {ε ρ : ℝ}
    (hε : ‖f s - p s‖ ≤ ε) (hε₀ : ‖f s₀ - p s₀‖ ≤ ε) (hρ : ‖p s - p s₀‖ ≤ ρ)
    (h : ρ + 3 * ε < ‖p s₀‖) : ‖f s - f s₀‖ < ‖f s₀‖ := by
  have h1 : ‖f s - f s₀‖ ≤ ρ + 2 * ε := by
    have hdecomp : f s - f s₀ = (f s - p s) + (p s - p s₀) + (p s₀ - f s₀) := by ring
    have ha : ‖f s - f s₀‖ ≤ ‖(f s - p s) + (p s - p s₀)‖ + ‖p s₀ - f s₀‖ := by
      rw [hdecomp]; exact norm_add_le _ _
    have hb : ‖(f s - p s) + (p s - p s₀)‖ ≤ ‖f s - p s‖ + ‖p s - p s₀‖ := norm_add_le _ _
    have hc : ‖p s₀ - f s₀‖ = ‖f s₀ - p s₀‖ := norm_sub_rev _ _
    linarith
  have h2 : ‖p s₀‖ - ε ≤ ‖f s₀‖ := by
    have h3 : ‖p s₀‖ = ‖(p s₀ - f s₀) + f s₀‖ := by ring_nf
    have h4 : ‖(p s₀ - f s₀) + f s₀‖ ≤ ‖p s₀ - f s₀‖ + ‖f s₀‖ := norm_add_le _ _
    have h5 : ‖p s₀ - f s₀‖ = ‖f s₀ - p s₀‖ := norm_sub_rev _ _
    linarith
  linarith

/-! ## 5. The count: the winding sum is an integral multiple of `2π`

For a *closed* sampled polygon satisfying the cone condition, each ratio `c (i+1) / c i` lies in the
open disc of radius `1` about `1`, so its principal argument lies in `(-π/2, π/2)`; the product of
the ratios telescopes to `1`, so the sum of the principal arguments is `2π k` for an integer `k`.
This `k` is the number the certificate computes.
-/

/-- The angle homomorphism, iterated: the sum of the principal ratio-arguments is the argument of
the telescoped ratio, as an element of `ℝ/2πℤ`. -/
theorem sum_arg_ratio_coe_angle (c : ℕ → ℂ) (m : ℕ) (hc : ∀ i ≤ m, c i ≠ 0) :
    ((∑ i ∈ Finset.range m, (c (i + 1) / c i).arg : ℝ) : Real.Angle)
      = Complex.arg (c m / c 0) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hc' : ∀ i ≤ k, c i ≠ 0 := fun i hi => hc i (Nat.le_trans hi (Nat.le_succ k))
    have hk : c k ≠ 0 := hc' k le_rfl
    have hk1 : c (k + 1) ≠ 0 := hc (k + 1) le_rfl
    rw [Finset.sum_range_succ, Real.Angle.coe_add, ih hc']
    have hmul : ((Complex.arg (c k / c 0) : Real.Angle) + Complex.arg (c (k + 1) / c k))
        = (Complex.arg (c (k + 1) / c 0) : Real.Angle) := by
      rw [← Complex.arg_mul_coe_angle (div_ne_zero hk (hc' 0 (Nat.zero_le k)))
        (div_ne_zero hk1 hk)]
      congr 1
      field_simp
    rw [hmul]

/-- **The winding sum is an integer multiple of `2π`.**  Given the cone condition at every side of
a closed sampled polygon, the sum of the principal ratio-arguments is `2 π k` for some `k : ℤ`. -/
theorem exists_int_sum_arg_ratio {c : ℕ → ℂ} {m : ℕ} (hm : 0 < m) (hclosed : c m = c 0)
    (hstep : ∀ i < m, ‖c (i + 1) - c i‖ < ‖c i‖) :
    ∃ k : ℤ, ∑ i ∈ Finset.range m, (c (i + 1) / c i).arg = 2 * Real.pi * k := by
  have hne : ∀ i < m, c i ≠ 0 := by
    intro i hi h0
    have h := hstep i hi
    rw [h0] at h
    simp only [sub_zero, norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  have hne' : ∀ i ≤ m, c i ≠ 0 := by
    intro i hi
    rcases lt_or_eq_of_le hi with h | h
    · exact hne i h
    · rw [h, hclosed]
      exact hne 0 hm
  have hsum := sum_arg_ratio_coe_angle c m hne'
  rw [hclosed, div_self (hne' 0 (Nat.zero_le m)), Complex.arg_one] at hsum
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.1 hsum
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul] at hk
  rw [← hk]
  ring

/-- Each principal ratio-argument is confined to `(-π/2, π/2)` by the step condition. -/
theorem abs_arg_ratio_lt_pi_div_two {c : ℕ → ℂ} {m i : ℕ}
    (hstep : ∀ i < m, ‖c (i + 1) - c i‖ < ‖c i‖) (hi : i < m) :
    |(c (i + 1) / c i).arg| < Real.pi / 2 :=
  abs_arg_div_lt_pi_div_two (hstep i hi)

/-- Hence the winding sum of `m` cone-constrained samples is at most `m/4` turns in modulus. -/
theorem abs_sum_arg_ratio_le {c : ℕ → ℂ} {m : ℕ}
    (hstep : ∀ i < m, ‖c (i + 1) - c i‖ < ‖c i‖) :
    |∑ i ∈ Finset.range m, (c (i + 1) / c i).arg| ≤ (m : ℝ) * (Real.pi / 2) := by
  have hbound : ∀ i ∈ Finset.range m, |(c (i + 1) / c i).arg| ≤ Real.pi / 2 := by
    intro i hi
    exact le_of_lt (abs_arg_ratio_lt_pi_div_two hstep (Finset.mem_range.1 hi))
  calc |∑ i ∈ Finset.range m, (c (i + 1) / c i).arg|
      ≤ ∑ i ∈ Finset.range m, |(c (i + 1) / c i).arg| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range m, Real.pi / 2 := Finset.sum_le_sum hbound
    _ = (m : ℝ) * (Real.pi / 2) := by simp [Finset.sum_const, nsmul_eq_mul]

/-! ## 6. No branch jump on a piece

On a piece satisfying the cone condition with base point `c`, the ratio `f t / c` stays in the open
right half-plane, so `Complex.arg` is continuous there: there is no branch jump inside a piece, and
hence the argument change over one piece is a genuine real number of modulus `< π`.
-/

/-- A complex number with positive real part is off the branch cut of `Complex.arg`. -/
theorem mem_slitPlane_of_re_pos {w : ℂ} (h : 0 < w.re) : w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨?_, ?_⟩
  · intro hpi
    have := (Complex.arg_eq_pi_iff.1 hpi).1
    linarith
  · intro h0
    rw [h0] at h
    simp at h

/-- **No branch jump.**  Along a piece where the cone condition with base point `c` holds, the
principal argument of the ratio is continuous, so the argument change over the piece is the plain
difference of its endpoint values. -/
theorem continuousOn_arg_div {γ : ℝ → ℂ} {c : ℂ} {a b : ℝ}
    (hγ : ContinuousOn γ (Set.Icc a b)) (h : ∀ t ∈ Set.Icc a b, ‖γ t - c‖ < ‖c‖) :
    ContinuousOn (fun t => (γ t / c).arg) (Set.Icc a b) := by
  intro t ht
  have hpos : 0 < (γ t / c).re := div_re_pos_of_norm_sub_lt (h t ht)
  have hwcont : ContinuousWithinAt (fun x => γ x / c) (Set.Icc a b) t :=
    ContinuousOn.div_const hγ c t ht
  have harg : ContinuousAt Complex.arg (γ t / c) :=
    Complex.continuousAt_arg (mem_slitPlane_of_re_pos hpos)
  exact harg.comp_continuousWithinAt (g := Complex.arg) (f := fun x => γ x / c) (x := t) hwcont

/-- The values of that continuous argument lie in `(-π/2, π/2)`, so the change over one piece is
less than `π` in modulus: a piece can never contribute a full turn. -/
theorem abs_arg_div_sub_lt_pi {γ : ℝ → ℂ} {c : ℂ} {a b : ℝ}
    (ha : a ∈ Set.Icc a b) (hb : b ∈ Set.Icc a b)
    (h : ∀ t ∈ Set.Icc a b, ‖γ t - c‖ < ‖c‖) :
    |(γ b / c).arg - (γ a / c).arg| < Real.pi := by
  have h1 := abs_arg_div_lt_pi_div_two (h a ha)
  have h2 := abs_arg_div_lt_pi_div_two (h b hb)
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

/-! ## 7. What remains (planned, not proved here)

The bridge from the integer above to the project's `rectArgumentPrinciple` is the existence of a
*global* continuous argument for a closed nonvanishing curve, obtained by gluing the local
arguments proved in §6 across the partition.  The comparison of the sampled sum with the argument
change is then immediate from §6 (a continuous argument differs from `arg (f · / f tᵢ)` by a
constant on each piece, because the difference is continuous and `2πℤ`-valued).  We state the
gluing statement, without proof and without assuming anything, as the target of the next step.
-/

/-- **Target of the next step** (stated, not proved, not assumed).  A continuous closed curve that
never vanishes and satisfies the cone condition on every piece of a partition admits a continuous
argument whose total change is the sampled winding sum of `exists_int_sum_arg_ratio`.  Composed with
`rectArgumentPrinciple` this turns the sampled winding sum into a count of zeros of `ζ`. -/
def ArgGluingTarget : Prop :=
  ∀ (f : ℝ → ℂ) (m : ℕ) (t : ℕ → ℝ),
    ContinuousOn f (Set.Icc 0 1) → f 1 = f 0 →
      (∀ i < m, ∀ s ∈ Set.Icc (t i) (t (i + 1)), ‖f s - f (t i)‖ < ‖f (t i)‖) →
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc 0 1) ∧
        (∀ s ∈ Set.Icc 0 1, f s = (‖f s‖ : ℂ) * Complex.exp (θ s * Complex.I)) ∧
        θ 1 - θ 0 = ∑ i ∈ Finset.range m, (f (t (i + 1)) / f (t i)).arg

#print axioms ZetaNumerics.re_mul_conj_pos_of_norm_sub_lt
#print axioms ZetaNumerics.abs_arg_div_lt_pi_div_two
#print axioms ZetaNumerics.cone_test_of_approx
#print axioms ZetaNumerics.exists_int_sum_arg_ratio
#print axioms ZetaNumerics.continuousOn_arg_div
#print axioms ZetaNumerics.abs_sum_arg_ratio_le

end ZetaNumerics
