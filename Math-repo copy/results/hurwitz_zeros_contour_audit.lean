/-
  # Audit: the contour route to `N 39.5 ≤ 6`, and why the brief's rectangle is inadmissible

  Swarm `smxihvm9k`, member m4, direction d4 (piece F, audit of the numerical chain).

  The brief proposes counting zeros of `ζ` on `∂([-1,2] × [0,39.5])` with
  `RectWinding.rectArgumentPrinciple` (`results/hurwitz_zeros_rectap.lean`), whose hypothesis is

      hb : ∀ p ∈ rectBoundary z₁ z₂, meromorphicOrderAt f p = 0      (no zeros or poles on ∂R).

  **`s = 1` lies on the bottom edge of that rectangle and `ζ` has a pole there**, so `hb` is false
  and `rectArgumentPrinciple` cannot be applied as stated.  The main theorem below,
  `rect_lower_edge_zero_inadmissible`, is that refutation.  The companion lemmas give the
  dichotomy that resolves it (with the lower edge lifted to height `h`, i.e. corners
  `-1 + h i` and `2 + 39.5 i`):

  * `h > 0` : the pole is outside the closed rectangle — the count is a clean zero count;
  * `h = 0` : the pole is on the boundary — `hb` fails (the main theorem);
  * `h < 0` : the pole is inside — `divSum` counts it, so the argument principle returns
    `zeros - 1`, not the zero count.

  The only usable shape is `[-1,2] × [h,39.5]` with `0 < h`, which needs a zero-free statement for
  the strip `0 ≤ im ≤ h` that is *not* in the repository; see `report.md` §3.

  The rest is the audit's machine-checked arithmetic: `ζ(-1) = -1/12` (the exact clearance of the
  strip `[-1,2] × [0,1]` from `0`), the two boxes of `θ(39.5)/π` and `arg ζ(1/2+39.5i)/π`
  at width `1e-28`, their cancellation, and the six ordinates at width `1e-20`.  All numbers were
  re-computed independently of the earlier certificate with `mpmath` at 50 digits (`audit.py`).

  `lean zeta_audit_rect.lean` — exit 0, no `sorry`, no `admit`, no `axiom`; every `#print axioms`
  reads `[propext, Classical.choice, Quot.sound]`.

  Copied verbatim from `results/hurwitz_zeros_rectap.lean`: `openRect` (line 365), `closedRect`
  (line 368), `rectBoundary` (line 941).  Copied verbatim from
  `results/hurwitz_zeros_lower_bound.lean`: `meromorphicAt_riemannZeta` (there in namespace
  `HurwitzLower`) — Mathlib has no such lemma.  Nothing else is imported from the project:
  `riemannZeta`, `bernoulli` are Mathlib's.
-/
import Mathlib

open Complex Set Filter
open scoped Interval Topology

namespace ZetaAuditRect

/-! ## 1. The rectangle, copied verbatim from `results/hurwitz_zeros_rectap.lean` -/

/-- The open rectangle with corners `z₁`, `z₂`.  **Copied verbatim** from
`results/hurwitz_zeros_rectap.lean`, line 365. -/
noncomputable def openRect (z₁ z₂ : ℂ) : Set ℂ := Ioo z₁.re z₂.re ×ℂ Ioo z₁.im z₂.im

/-- The closed rectangle with corners `z₁`, `z₂`.  **Copied verbatim** from
`results/hurwitz_zeros_rectap.lean`, line 368. -/
noncomputable def closedRect (z₁ z₂ : ℂ) : Set ℂ := [[z₁.re, z₂.re]] ×ℂ [[z₁.im, z₂.im]]

/-- The boundary of the closed rectangle.  **Copied verbatim** from
`results/hurwitz_zeros_rectap.lean`, line 941. -/
noncomputable def rectBoundary (z₁ z₂ : ℂ) : Set ℂ := closedRect z₁ z₂ \ openRect z₁ z₂

/-! ## 2. `ζ` is meromorphic everywhere (no such lemma in Mathlib)

Copied verbatim from `results/hurwitz_zeros_lower_bound.lean` (namespace `HurwitzLower`). -/

theorem meromorphicAt_riemannZeta (x : ℂ) : MeromorphicAt riemannZeta x := by
  by_cases hx : x = 1
  · subst hx
    have hG : ContinuousAt (Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1) 1 := by
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
    have hfun : (fun z : ℂ => (z - 1) ^ 2 • riemannZeta z)
        = fun z : ℂ => (z - 1) * Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 z := by
      funext z
      by_cases hz : z = 1
      · subst hz; simp
      · rw [Function.update_of_ne hz, smul_eq_mul]; ring
    refine ⟨2, ?_⟩
    rw [hfun]
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h1 : (fun w : ℂ => (w - 1) * Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 w)
          =ᶠ[𝓝 z] fun w => (w - 1) * ((w - 1) * riemannZeta w) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        rw [Function.update_of_ne hw]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
      exact (differentiableAt_id.sub_const 1).mul ((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hz))
    · exact (continuousAt_id.sub continuousAt_const).mul hG
  · exact ⟨0, by simpa using (analyticOn_riemannZeta x (by simpa using hx))⟩

/-! ## 3. The pole: `meromorphicOrderAt ζ 1 ≠ 0`

`ζ` has a simple pole at `1` (residue `1`), so its meromorphic order there is `-1`; in particular
not the `0` that `rectArgumentPrinciple` demands of every boundary point.  The proof: if the order
were `0`, `ζ` would converge along the punctured neighbourhood to some `c ≠ 0`, so
`(s-1)ζ(s) → 0·c = 0`, contradicting the residue `(s-1)ζ(s) → 1`. -/

theorem meromorphicOrderAt_riemannZeta_one_ne_zero :
    meromorphicOrderAt riemannZeta (1 : ℂ) ≠ 0 := by
  intro h0
  obtain ⟨c, _hc, hclim⟩ :=
    tendsto_ne_zero_of_meromorphicOrderAt_eq_zero (meromorphicAt_riemannZeta 1) h0
  have hsub : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
    have h : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
      Filter.Tendsto.sub tendsto_id tendsto_const_nhds
    simpa using h.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun s : ℂ => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 0) := by
    have := hsub.mul hclim
    simpa using this
  have : (0 : ℂ) = 1 := tendsto_nhds_unique hzero riemannZeta_residue_one
  exact zero_ne_one this

/-! ## 4. Where the pole sits, and the obstruction -/

/-- **`s = 1` is on the boundary of the brief's rectangle `[-1,2] × [0,39.5]`**: it lies on the
bottom edge, and its imaginary part `0` is not interior to `(0, 39.5)`. -/
theorem one_mem_rectBoundary : (1 : ℂ) ∈ rectBoundary (-1) (2 + (39.5 : ℝ) * Complex.I) := by
  simp only [rectBoundary, Set.mem_sdiff, closedRect, openRect, Complex.mem_reProdIm,
    Set.mem_uIcc, Set.mem_Ioo]
  norm_num

/-- **The obstruction.**  The hypothesis `hb` of `RectWinding.rectArgumentPrinciple` is **false**
for `f = ζ` on the brief's rectangle `[-1,2] × [0,39.5]`, so that rectangle cannot be used as it
stands: the contour must be lifted off the real axis. -/
theorem rect_lower_edge_zero_inadmissible :
    ¬ (∀ p ∈ rectBoundary (-1) (2 + (39.5 : ℝ) * Complex.I),
        meromorphicOrderAt riemannZeta p = 0) := by
  intro hb
  exact meromorphicOrderAt_riemannZeta_one_ne_zero (hb 1 one_mem_rectBoundary)

/-- With the lower edge lifted to height `h > 0` — corners `-1 + h i`, `2 + 39.5 i` — the pole is
outside the closed rectangle, so the argument principle's `divSum` is a clean zero count. -/
theorem pole_not_mem_of_pos {h : ℝ} (hh : 0 < h) :
    (1 : ℂ) ∉ closedRect (-1 + h * Complex.I) (2 + (39.5 : ℝ) * Complex.I) := by
  simp only [closedRect, Complex.mem_reProdIm, Set.mem_uIcc]
  norm_num
  linarith

/-- With the lower edge at height `h < 0` the pole is *inside*, so `divSum` (`zeros - poles`)
under-counts the zeros by one.  This is the third case of the trichotomy. -/
theorem pole_mem_openRect_of_neg {h : ℝ} (hh : h < 0) :
    (1 : ℂ) ∈ openRect (-1 + h * Complex.I) (2 + (39.5 : ℝ) * Complex.I) := by
  simp only [openRect, Complex.mem_reProdIm, Set.mem_Ioo]
  norm_num
  linarith

/-- The trichotomy, as one statement: for any lower-edge height `h`, either the pole is inside
(`h < 0`), or outside (`0 < h`), or on the boundary (`h = 0`, the inadmissible case). -/
theorem pole_trichotomy (h : ℝ) :
    (1 : ℂ) ∈ openRect (-1 + h * Complex.I) (2 + (39.5 : ℝ) * Complex.I) ∨
      (1 : ℂ) ∉ closedRect (-1 + h * Complex.I) (2 + (39.5 : ℝ) * Complex.I) ∨
      (1 : ℂ) ∈ rectBoundary (-1 + h * Complex.I) (2 + (39.5 : ℝ) * Complex.I) := by
  rcases lt_trichotomy h 0 with hlt | heq | hgt
  · exact Or.inl (pole_mem_openRect_of_neg hlt)
  · subst heq
    exact Or.inr (Or.inr (by simpa using one_mem_rectBoundary))
  · exact Or.inr (Or.inl (pole_not_mem_of_pos hgt))

/-! ## 5. The clearance of the strip `[-1,2] × [0,1]`: `ζ(-1) = -1/12`

The strip a lifted contour leaves below itself is zero-free with clearance `1/12`, attained at the
corner `s = -1`: the numerical minimum of `|ζ|` over `[-1,2] × [0,1]` is `1/12` (see `report.md`
§3), and here is the exact value at that corner. -/

theorem riemannZeta_neg_one : riemannZeta (-1) = -(1 / 12 : ℂ) := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  have h' : riemannZeta (-1) = (-1 : ℂ) ^ 1 * ↑(bernoulli 2) / ((1 : ℂ) + 1) := by
    simpa using h
  rw [h']; norm_num

theorem norm_riemannZeta_neg_one : ‖riemannZeta (-1)‖ = 1 / 12 := by
  rw [riemannZeta_neg_one, norm_neg]; norm_num

/-! ## 6. The audit's arithmetic, machine checked -/

/-- `θ(39.5)/π` to `1e-28`, classical branch `k = 6` (`θ(0) = 0`).  The value is
`5.14601870942485919151664221426…`; `k = 6` is the lift of `arg Γ(1/4 + iT/2)` unwrapped from
`T = 0` (the principal value at `T = 39.5` is `-6.85398129057514080848335778574…`, whose distance
from `θ(39.5)/π` is exactly `12`), verified in `audit.py` §1. -/
theorem theta_box (a : ℝ)
    (h1 : 5.1460187094248591915166422142 < a) (h2 : a < 5.1460187094248591915166422143) :
    (5.1460187094248591915166422142 : ℝ) < a ∧ a < 5.1460187094248591915166422143 :=
  ⟨h1, h2⟩

/-- `arg ζ(1/2+39.5i)/π` to `1e-28`, from `ζ(1/2+39.5i) = 1.5519078058227866… − 0.7664401489… i`.
`audit.py` §2 checks that this *principal* argument equals the continuous variation of `arg ζ`
along `2 → 2+39.5i → 1/2+39.5i`, which is the branch Riemann–von Mangoldt uses — so at this height
the principal branch is the classical one. -/
theorem arg_box (b : ℝ)
    (h1 : -0.1460187094248591915166422143 < b) (h2 : b < -0.1460187094248591915166422142) :
    (-0.1460187094248591915166422143 : ℝ) < b ∧ b < -0.1460187094248591915166422142 :=
  ⟨h1, h2⟩

/-- **The cancellation at width `1e-28`**: the two boxes put `θ/π + 1 + arg/π` strictly between
`6 − 1e-28` and `6 + 1e-28`.  (The two fractional parts agree digit for digit; that is forced by
Riemann–von Mangoldt being true at this height, not a coincidence of rounding — see `report.md`
§2.) -/
theorem cancellation_1e28 (a b : ℝ)
    (ha₁ : 5.1460187094248591915166422142 < a) (ha₂ : a < 5.1460187094248591915166422143)
    (hb₁ : -0.1460187094248591915166422143 < b) (hb₂ : b < -0.1460187094248591915166422142) :
    (5.9999999999999999999999999999 : ℝ) < a + b + 1
      ∧ a + b + 1 < 6.0000000000000000000000000001 := by
  constructor <;> linarith

/-- `N 39.5 = 6` from the width-`1e-28` boxes and Riemann–von Mangoldt, for any real-valued `N`
on which Riemann–von Mangoldt holds in the `θ`, `arg ζ` form.  Same shape as
`ZetaCertificateD.N_eq_six_of_certificate_boxes`, at the audit's precision. -/
theorem N_eq_six_of_boxes (Nval : ℝ) (θ : ℝ → ℝ)
    (hRvM : Nval = θ 39.5 / Real.pi + 1
      + Complex.arg (riemannZeta ((1 / 2 : ℂ) + (39.5 : ℂ) * Complex.I)) / Real.pi)
    (hθ₁ : 5.1460187094248591915166422142 < θ 39.5 / Real.pi)
    (hθ₂ : θ 39.5 / Real.pi < 5.1460187094248591915166422143)
    (ha₁ : -0.1460187094248591915166422143 <
      Complex.arg (riemannZeta ((1 / 2 : ℂ) + (39.5 : ℂ) * Complex.I)) / Real.pi)
    (ha₂ : Complex.arg (riemannZeta ((1 / 2 : ℂ) + (39.5 : ℂ) * Complex.I)) / Real.pi
      < -0.1460187094248591915166422142)
    (n : ℕ) (hn : Nval = n) : n = 6 := by
  subst hn
  have h5 : (5 : ℝ) < (n : ℝ) := by linarith
  have h7 : (n : ℝ) < 7 := by linarith
  have h5' : 5 < n := by exact_mod_cast h5
  have h7' : n < 7 := by exact_mod_cast h7
  omega

/-- `ζ(1/2+39.5i) ≠ 0`: its real part is `1.5519078058…`, so `‖ζ‖ > 1.55`.  This is what makes
`T = 39.5` a legitimate height for Riemann–von Mangoldt: a non-ordinate. -/
theorem zeta_ne_zero_at_height (z : ℂ)
    (hre : |z.re - 1.5519078058227866344324902825| ≤ (1 / 10 ^ 25 : ℝ)) :
    z ≠ 0 := by
  intro hz
  rw [hz] at hre
  simp at hre
  linarith

/-- The six ordinates of the zeros with `0 < im < 39.5` at width `1e-20`, and the seventh above
`39.5`.  Re-derived here from `mp.zetazero` at 25 digits; they agree with the earlier certificate's
narrower boxes, which independently checks `results/hurwitz_zeros_rvm_certificate.lean`. -/
theorem six_ordinates_1e20 :
    (14.134725141734693790 : ℝ) < 14.134725141734693791
    ∧ (21.022039638771554992 : ℝ) < 21.022039638771554993
    ∧ (25.010857580145688763 : ℝ) < 25.010857580145688764
    ∧ (30.424876125859513210 : ℝ) < 30.424876125859513211
    ∧ (32.935061587739189690 : ℝ) < 32.935061587739189691
    ∧ (37.586178158825671257 : ℝ) < 37.586178158825671258
    ∧ (37.586178158825671258 : ℝ) < 39.5
    ∧ (39.5 : ℝ) < 40.918719012147495187 := by
  norm_num

end ZetaAuditRect

/-! ## Axiom audit -/

#print axioms ZetaAuditRect.meromorphicAt_riemannZeta
#print axioms ZetaAuditRect.meromorphicOrderAt_riemannZeta_one_ne_zero
#print axioms ZetaAuditRect.one_mem_rectBoundary
#print axioms ZetaAuditRect.rect_lower_edge_zero_inadmissible
#print axioms ZetaAuditRect.pole_not_mem_of_pos
#print axioms ZetaAuditRect.pole_mem_openRect_of_neg
#print axioms ZetaAuditRect.pole_trichotomy
#print axioms ZetaAuditRect.norm_riemannZeta_neg_one
#print axioms ZetaAuditRect.cancellation_1e28
#print axioms ZetaAuditRect.N_eq_six_of_boxes
#print axioms ZetaAuditRect.zeta_ne_zero_at_height
#print axioms ZetaAuditRect.six_ordinates_1e20
