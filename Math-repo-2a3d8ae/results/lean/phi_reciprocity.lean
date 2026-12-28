import Mathlib

/-!
# Paper R (rapidity), Proposition 14.5(ii): the reciprocity algebra of the swap

The paper defines the amplitude `a_η(r)` as the coefficient of a weighted sum over the
*chamber* `n₄ > r|n₀|` of the indefinite form `Q_r(n₀,n₄) = n₄² - r²n₀²`, truncated by
rapidity, and the wedge coefficient `a_η⁻(r)` as the coefficient of the same sum over *one
half of the wedge* `|n₄| < r n₀`, `n₀ > 0`.  Proposition 14.5(ii) asserts

  `a_η(1/s) = s⁶ · a_η⁻(s)`.

Its proof is exact algebra: the swap `(n₀,n₄) ↦ (n₄,n₀)` is a bijection of the lattice
which (a) carries the positive chamber of `Q_{1/s}` onto one half of the wedge of `Q_s`,
(b) satisfies `Q_s(n₄,n₀) = -s²·Q_{1/s}(n₀,n₄)`, so the reciprocal weight `|Q|⁻³` picks up
exactly `s⁶`, and (c) preserves the rapidity.  The paper's Step then says "the chamber
staircase of `1/s` is the wedge staircase of `s` multiplied by `s⁶`", which is what is
proved here for *every* truncation level, with no analysis: see `stair_reciprocity`
(rapidity truncation), `box_reciprocity` (magnitude truncation), and the limit transfer
`reciprocity_limit`, `reciprocity_limit_iff`, `special_form_iff`.

The analytic statement that the amplitudes exist is *not* proved here.
-/

namespace PhiReciprocity

attribute [local instance] Classical.propDecidable

open Filter
open scoped Topology goldenRatio

/-! ## 1. Lattice points, the form `Q`, the two sectors, the weights and the rapidities -/

/-- A lattice point `(n₀, n₄)`. -/
abbrev Pt := ℤ × ℤ

/-- The indefinite form `Q_r(n) = n₄² - r² n₀²` of the paper. -/
def Q (r : ℝ) (n : Pt) : ℝ := (n.2 : ℝ) ^ 2 - r ^ 2 * (n.1 : ℝ) ^ 2

/-- The positive chamber `n₄ > r|n₀|`, on which `Q_r > 0`. -/
def Chamber (r : ℝ) : Set Pt := {n | r * |(n.1 : ℝ)| < (n.2 : ℝ)}

/-- One half of the wedge `|n₄| < r|n₀|`, on which `Q_r < 0`, namely the half `n₀ > 0`. -/
def WedgeHalf (r : ℝ) : Set Pt := {n | 0 < (n.1 : ℝ) ∧ |(n.2 : ℝ)| < r * (n.1 : ℝ)}

/-- The reciprocal weight `|Q_r(n)|⁻³` of the paper. -/
noncomputable def wt (r : ℝ) (n : Pt) : ℝ := (1 / |Q r n|) ^ 3

/-- The rapidity of a point of the positive chamber: `η = artanh (r n₀ / n₄)`. -/
noncomputable def etaC (r : ℝ) (n : Pt) : ℝ := Real.artanh (r * (n.1 : ℝ) / (n.2 : ℝ))

/-- The rapidity of a point of the wedge half: the distance from the null ray read in the
reciprocal orientation, `η = artanh (n₄ / (r n₀))`.  With this normalisation the swap
preserves the rapidity exactly (`eta_transfer`). -/
noncomputable def etaW (r : ℝ) (n : Pt) : ℝ := Real.artanh ((n.2 : ℝ) / (r * (n.1 : ℝ)))

/-- The swap `(n₀,n₄) ↦ (n₄,n₀)` of Proposition 14.5(ii), as an equivalence of the lattice. -/
def swapP : Pt ≃ Pt := Equiv.prodComm ℤ ℤ

@[simp] theorem swapP_apply (n : Pt) : swapP n = (n.2, n.1) := rfl

@[simp] theorem swapP_apply_apply (n : Pt) : swapP (swapP n) = n := rfl

/-! ## 2. The form transforms by `-s²`: sign bookkeeping -/

/-- **The identity of the proof of 14.5(ii)**: `Q_s(n₄,n₀) = -s² Q_{1/s}(n₀,n₄)`. -/
theorem Q_swap {r : ℝ} (hr : r ≠ 0) (n : Pt) :
    Q r (swapP n) = -(r ^ 2) * Q r⁻¹ n := by
  rw [swapP_apply, Q, Q]
  field_simp
  ring

/-- To the third power the form picks up `-s⁶`: this is the sign that the paper's absolute
value removes. -/
theorem Q_swap_cube {r : ℝ} (hr : 0 < r) (n : Pt) :
    (Q r (swapP n)) ^ 3 = -(r ^ 6) * (Q r⁻¹ n) ^ 3 := by
  rw [Q_swap (ne_of_gt hr)]
  ring

/-- The absolute value of the form picks up `s²`, hence the cube of the reciprocal picks up
`s⁶` with the sign gone. -/
theorem abs_Q_swap {r : ℝ} (hr : 0 < r) (n : Pt) :
    |Q r (swapP n)| = r ^ 2 * |Q r⁻¹ n| := by
  have h2 : (0 : ℝ) < r ^ 2 := by positivity
  rw [Q_swap (ne_of_gt hr), abs_mul, abs_neg, abs_of_pos h2]

/-- **The weight relation of 14.5(ii)**, in the direction in which the paper uses it: the
weight of the point `n` in the `1/r`-sum equals `r⁶` times the weight of the swapped point
in the `r`-sum. -/
theorem wt_swap {r : ℝ} (hr : 0 < r) (n : Pt) : wt r⁻¹ n = r ^ 6 * wt r (swapP n) := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have habs := abs_Q_swap hr n
  unfold wt
  rw [habs]
  by_cases hx : |Q r⁻¹ n| = 0
  · rw [hx, mul_zero]
    simp
  · field_simp


/-! ## 3. The sector bijection: chamber of `Q_{1/s}` ↔ one half of the wedge of `Q_s` -/

/-- **The sector statement of 14.5(ii)**: the swap carries the positive chamber of `Q_{1/s}`
onto one half of the wedge of `Q_s`.

(Note on the printed text: the paper writes the image as `{m₄ = n₀ > 0, |m₀| = |n₄| < s m₄}`,
which interchanges the two coordinates; the image of `n₄ > (1/s)|n₀|` is
`{m₀ = n₄ > 0, |m₄| = |n₀| < s m₀}`, as below.  The point `n = (0,1)`, `s = 2` lies in the
chamber but its image `(1,0)` is not in the paper's displayed set.) -/
theorem chamber_swap_iff {r : ℝ} (hr : 0 < r) (n : Pt) :
    n ∈ Chamber r⁻¹ ↔ swapP n ∈ WedgeHalf r := by
  simp only [Chamber, WedgeHalf, Set.mem_ofPred_eq, swapP_apply]
  constructor
  · intro h
    have h₁ : 0 < (n.2 : ℝ) := lt_of_le_of_lt (by positivity) h
    have h₂ : |(n.1 : ℝ)| < r * (n.2 : ℝ) := by
      have := mul_lt_mul_of_pos_left h hr
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr), one_mul] at this
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [inv_mul_eq_div, div_lt_iff₀ hr]
    linarith [mul_comm r (n.2 : ℝ)]

/-- The same statement read through `Q`: on the chamber of `Q_{1/s}` the form `Q_{1/s}` is
positive and the swapped point has `Q_s < 0`. -/
theorem chamber_Q_recip {r : ℝ} (hr : 0 < r) {n : Pt} (h : n ∈ Chamber r⁻¹) :
    0 < Q r⁻¹ n ∧ Q r (swapP n) < 0 := by
  have h' : r⁻¹ * |(n.1 : ℝ)| < (n.2 : ℝ) := h
  have hnn : 0 ≤ r⁻¹ * |(n.1 : ℝ)| := by positivity
  have hsq : (r⁻¹ * |(n.1 : ℝ)|) ^ 2 < ((n.2 : ℝ)) ^ 2 := by
    simpa [pow_two] using mul_self_lt_mul_self hnn h'
  have hQ : 0 < Q r⁻¹ n := by
    have hkey : r⁻¹ ^ 2 * (n.1 : ℝ) ^ 2 = (r⁻¹ * |(n.1 : ℝ)|) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [Q, hkey]
    linarith
  refine ⟨hQ, ?_⟩
  rw [Q_swap (ne_of_gt hr)]
  exact mul_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hr]) hQ

/-! ## 4. The rapidity is preserved -/

/-- The rapidity of `n` in the chamber of `Q_{1/r}` equals the rapidity of the swapped point
in the wedge half of `Q_r`, since `(1/r)·n₀/n₄ = n₀/(r n₄)`. -/
theorem eta_transfer {r : ℝ} (hr : 0 < r) {n : Pt} (h : n ∈ Chamber r⁻¹) :
    etaC r⁻¹ n = etaW r (swapP n) := by
  have h' : r⁻¹ * |(n.1 : ℝ)| < (n.2 : ℝ) := h
  have h1 : 0 < (n.2 : ℝ) := lt_of_le_of_lt (by positivity) h'
  have hn : (n.2 : ℝ) ≠ 0 := ne_of_gt h1
  have hr0 : r ≠ 0 := ne_of_gt hr
  unfold etaC etaW
  rw [swapP_apply]
  congr 1
  field_simp

/-! ## 5. The staircase identity, at every truncation level -/

/-- The chamber staircase: the weighted sum over the positive chamber truncated at rapidity
`T`.  This is the paper's `Φ` up to the factor `2` counting the two signs of `n₀`. -/
noncomputable def chamberStair (r T : ℝ) : ℝ := by
  classical
  exact ∑' n : Pt, if (n ∈ Chamber r ∧ etaC r n < T) then wt r n else 0

/-- The wedge staircase: the weighted sum over one half of the wedge truncated at rapidity
`T`; this is the truncation whose coefficient is `a_η⁻`. -/
noncomputable def wedgeStair (r T : ℝ) : ℝ := by
  classical
  exact ∑' n : Pt, if (n ∈ WedgeHalf r ∧ etaW r n < T) then wt r n else 0

/-- The two truncation conditions are exchanged by the swap. -/
theorem trunc_swap_iff {r T : ℝ} (hr : 0 < r) (n : Pt) :
    (n ∈ Chamber r⁻¹ ∧ etaC r⁻¹ n < T) ↔ (swapP n ∈ WedgeHalf r ∧ etaW r (swapP n) < T) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(chamber_swap_iff hr n).1 h1, ?_⟩
    rw [← eta_transfer hr h1]
    exact h2
  · rintro ⟨h1, h2⟩
    have h1' : n ∈ Chamber r⁻¹ := (chamber_swap_iff hr n).2 h1
    refine ⟨h1', ?_⟩
    rw [eta_transfer hr h1']
    exact h2

/-- **Proposition 14.5(ii), exact staircase form**: for every truncation level `T`, the
chamber staircase of `1/s` is the wedge staircase of `s` multiplied by `s⁶`.  No analysis is
used: the swap is a bijection of the lattice, it exchanges the two truncation regions, and
`wt (1/s) n = s⁶ · wt s (swap n)`. -/
theorem stair_reciprocity (r T : ℝ) (hr : 0 < r) :
    chamberStair r⁻¹ T = r ^ 6 * wedgeStair r T := by
  classical
  have hterm : ∀ n : Pt, (if (n ∈ Chamber r⁻¹ ∧ etaC r⁻¹ n < T) then wt r⁻¹ n else 0)
      = r ^ 6 * (if (swapP n ∈ WedgeHalf r ∧ etaW r (swapP n) < T) then wt r (swapP n) else 0) := by
    intro n
    by_cases h : (n ∈ Chamber r⁻¹ ∧ etaC r⁻¹ n < T)
    · have h' : (swapP n ∈ WedgeHalf r ∧ etaW r (swapP n) < T) := (trunc_swap_iff hr n).1 h
      rw [if_pos h, if_pos h', wt_swap hr n]
    · have h' : ¬ (swapP n ∈ WedgeHalf r ∧ etaW r (swapP n) < T) :=
        fun hh => h ((trunc_swap_iff hr n).2 hh)
      rw [if_neg h, if_neg h', mul_zero]
  unfold chamberStair wedgeStair
  calc ∑' n : Pt, (if (n ∈ Chamber r⁻¹ ∧ etaC r⁻¹ n < T) then wt r⁻¹ n else 0)
      = ∑' n : Pt, r ^ 6 *
          (if (swapP n ∈ WedgeHalf r ∧ etaW r (swapP n) < T) then wt r (swapP n) else 0) :=
        tsum_congr hterm
    _ = r ^ 6 * ∑' n : Pt,
          (if (swapP n ∈ WedgeHalf r ∧ etaW r (swapP n) < T) then wt r (swapP n) else 0) :=
        tsum_mul_left
    _ = r ^ 6 * ∑' n : Pt,
          (if (n ∈ WedgeHalf r ∧ etaW r n < T) then wt r n else 0) := by
        congr 1
        exact Equiv.tsum_eq swapP
          (fun m : Pt => if (m ∈ WedgeHalf r ∧ etaW r m < T) then wt r m else 0)


/-! ## 6. The magnitude-truncated (box) form of the same identity -/

/-- The lattice box `|n₀| ≤ N`, `|n₄| ≤ N`, the finite truncation used in the paper's
`eq:sectors` / `eq:sectors-wedge`. -/
noncomputable def box (N : ℕ) : Finset Pt :=
  Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- The swap preserves the box (it only exchanges the coordinates). -/
theorem swapP_mem_box {N : ℕ} {n : Pt} (h : n ∈ box N) : swapP n ∈ box N := by
  simp only [box, Finset.mem_product, Finset.mem_Icc] at h ⊢
  exact ⟨h.2, h.1⟩

/-- **Proposition 14.5(ii), exact box form**: at every magnitude cutoff `N` the chamber sum
of `1/s` is the wedge sum of `s` multiplied by `s⁶`.  This is the truncated identity behind
`eq:sectors-wedge`; both sides are finite sums. -/
theorem box_reciprocity (r : ℝ) (hr : 0 < r) (N : ℕ) :
    (∑ n ∈ (box N).filter (fun n => n ∈ Chamber r⁻¹), wt r⁻¹ n)
      = r ^ 6 * ∑ n ∈ (box N).filter (fun n => n ∈ WedgeHalf r), wt r n := by
  classical
  have himage : ((box N).filter (fun n => n ∈ Chamber r⁻¹)).image swapP.toEmbedding
      = (box N).filter (fun n => n ∈ WedgeHalf r) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨n, ⟨hn, hch⟩, hnm⟩
      rw [← hnm]
      exact ⟨swapP_mem_box hn, (chamber_swap_iff hr n).1 hch⟩
    · rintro ⟨hm, hw⟩
      refine ⟨swapP m, ⟨swapP_mem_box hm, ?_⟩, swapP_apply_apply m⟩
      exact (chamber_swap_iff hr (swapP m)).2 (by simpa using hw)
  calc (∑ n ∈ (box N).filter (fun n => n ∈ Chamber r⁻¹), wt r⁻¹ n)
      = ∑ n ∈ (box N).filter (fun n => n ∈ Chamber r⁻¹), r ^ 6 * wt r (swapP n) :=
        Finset.sum_congr rfl fun n _ => wt_swap hr n
    _ = r ^ 6 * ∑ n ∈ (box N).filter (fun n => n ∈ Chamber r⁻¹), wt r (swapP n) := by
        rw [Finset.mul_sum]
    _ = r ^ 6 * ∑ m ∈ (box N).filter (fun m => m ∈ WedgeHalf r), wt r m := by
        congr 1
        calc ∑ n ∈ (box N).filter (fun n => n ∈ Chamber r⁻¹), wt r (swapP n)
            = ∑ m ∈ ((box N).filter (fun n => n ∈ Chamber r⁻¹)).image swapP.toEmbedding,
                wt r m := (Finset.sum_image (fun x _ y _ h => swapP.injective h)).symm
          _ = ∑ m ∈ (box N).filter (fun m => m ∈ WedgeHalf r), wt r m := by rw [himage]

/-! ## 7. The amplitudes: transferring existence from the wedge to the chamber -/

/-- `ChamberLimit r a` says that the chamber amplitude exists at `r` with value `a`:
`a_η(r) = lim (1/T) · (chamber staircase)`.  This is the paper's definition with the factor
`2` of the two signs of `n₀` absorbed into the sum. -/
def ChamberLimit (r a : ℝ) : Prop :=
  Tendsto (fun T : ℝ => (1 / T) * chamberStair r T) atTop (𝓝 a)

/-- `WedgeLimit r a` says that the wedge amplitude `a_η⁻(r)` exists with value `a`. -/
def WedgeLimit (r a : ℝ) : Prop :=
  Tendsto (fun T : ℝ => (1 / T) * wedgeStair r T) atTop (𝓝 a)

/-- **Proposition 14.5(ii)**: if the wedge amplitude at `s` exists, then the chamber
amplitude at `1/s` exists and equals `s⁶ · a_η⁻(s)`. -/
theorem reciprocity_limit {r a : ℝ} (hr : 0 < r) (h : WedgeLimit r a) :
    ChamberLimit r⁻¹ (r ^ 6 * a) := by
  unfold WedgeLimit at h
  unfold ChamberLimit
  have hfun : (fun T : ℝ => (1 / T) * chamberStair r⁻¹ T)
      = fun T : ℝ => r ^ 6 * ((1 / T) * wedgeStair r T) := by
    funext T
    rw [stair_reciprocity r T hr]
    ring
  rw [hfun]
  exact h.const_mul _

/-- The transfer is an equivalence: `a_η(1/s) = a` exactly when `a_η⁻(s) = a/s⁶`. -/
theorem reciprocity_limit_iff {r a : ℝ} (hr : 0 < r) :
    ChamberLimit r⁻¹ a ↔ WedgeLimit r (a / r ^ 6) := by
  constructor
  · intro h
    have h6 : r ^ 6 ≠ 0 := by positivity
    have hfun : (fun T : ℝ => (1 / T) * wedgeStair r T)
        = fun T : ℝ => (1 / r ^ 6) * ((1 / T) * chamberStair r⁻¹ T) := by
      funext T
      rw [stair_reciprocity r T hr]
      field_simp
    unfold ChamberLimit at h
    unfold WedgeLimit
    rw [hfun]
    have h' := h.const_mul (1 / r ^ 6)
    simpa [div_eq_inv_mul, one_div] using h'
  · intro h
    have := reciprocity_limit hr h
    rwa [show r ^ 6 * (a / r ^ 6) = a by field_simp] at this

/-- **The "special form" clause of 14.5(ii)**: if both coefficients exist at `s`, then
`a_η(1/s) = s⁶ a_η(s)` if and only if `a_η⁻(s) = a_η(s)`. -/
theorem special_form_iff {r a a' : ℝ} (hr : 0 < r) (hch : ChamberLimit r a)
    (hw : WedgeLimit r a') :
    ChamberLimit r⁻¹ (r ^ 6 * a) ↔ a' = a := by
  constructor
  · intro h
    have h1 : WedgeLimit r (r ^ 6 * a / r ^ 6) := (reciprocity_limit_iff hr).1 h
    rw [show r ^ 6 * a / r ^ 6 = a by field_simp] at h1
    unfold WedgeLimit at hw
    exact tendsto_nhds_unique hw h1
  · rintro rfl
    exact reciprocity_limit hr hw

/-! ## 8. The exact arithmetic step of 14.5(i) that survives formalisation -/

/-- In 14.5(i) the denominators and the clock are unchanged by an integer shift because
`frac (q(r+k)) = frac (qr)`: the shift moves `qr` by the integer `qk`.  (The rest of (i) is
the summability of the residual weight factor, which is analysis.) -/
theorem fract_shift (q : ℤ) (x : ℝ) (k : ℤ) :
    Int.fract ((q : ℝ) * (x + k)) = Int.fract ((q : ℝ) * x) := by
  have h : (q : ℝ) * (x + k) = (q : ℝ) * x + ((q * k : ℤ) : ℝ) := by push_cast; ring
  rw [h, Int.fract_add_intCast]

/-- The specialisation of 14.5(ii) to `s = φ`, the instance used in Corollary 14.6:
`a_η(1/φ) = φ⁶ · a_η⁻(φ)`, at every truncation level. -/
theorem stair_reciprocity_phi (T : ℝ) :
    chamberStair φ⁻¹ T = φ ^ 6 * wedgeStair φ T :=
  stair_reciprocity φ T Real.goldenRatio_pos

end PhiReciprocity

/-! ## Axiom audit -/

#print axioms PhiReciprocity.Q_swap
#print axioms PhiReciprocity.Q_swap_cube
#print axioms PhiReciprocity.abs_Q_swap
#print axioms PhiReciprocity.wt_swap
#print axioms PhiReciprocity.chamber_swap_iff
#print axioms PhiReciprocity.chamber_Q_recip
#print axioms PhiReciprocity.eta_transfer
#print axioms PhiReciprocity.trunc_swap_iff
#print axioms PhiReciprocity.stair_reciprocity
#print axioms PhiReciprocity.box_reciprocity
#print axioms PhiReciprocity.reciprocity_limit
#print axioms PhiReciprocity.reciprocity_limit_iff
#print axioms PhiReciprocity.special_form_iff
#print axioms PhiReciprocity.stair_reciprocity_phi
#print axioms PhiReciprocity.fract_shift
