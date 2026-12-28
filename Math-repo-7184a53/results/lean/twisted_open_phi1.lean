import Mathlib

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


open TwistedOpen
open scoped goldenRatio BigOperators
open Filter
open scoped Topology

namespace Phi2

noncomputable def DeltaPhi : ℝ := 2 * Real.log φ

lemma phi_pos : (0:ℝ) < φ := Real.goldenRatio_pos
lemma phi_ne : (φ:ℝ) ≠ 0 := Real.goldenRatio_ne_zero
lemma phic_eq : phiConj = 1 - φ := rfl
lemma phic_neg : phiConj < 0 := by
  rw [phic_eq]; linarith [Real.one_lt_goldenRatio]
lemma phic_ne : phiConj ≠ 0 := ne_of_lt phic_neg
lemma phic_sq_eq : phiConj ^ 2 = (φ ^ 2)⁻¹ := by
  rw [phic_eq]
  generalize hφ : (φ:ℝ) = x
  have hx : x^2 = x + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  have hxne : x ≠ 0 := by rw [← hφ]; exact Real.goldenRatio_ne_zero
  field_simp
  have hx1 : x * (1 - x) = -1 := by nlinarith [hx]
  calc x ^ 2 * (1 - x) ^ 2 = (x * (1 - x)) ^ 2 := by ring
    _ = 1 := by rw [hx1]; norm_num
lemma phi_pow_neg2 : φ ^ (-2 : ℤ) = (φ ^ 2)⁻¹ := by rw [zpow_neg]; norm_num
lemma phic_sq_zpow : phiConj ^ 2 = φ ^ (-2 : ℤ) := by rw [phic_sq_eq, phi_pow_neg2]
lemma DeltaPhi_pos : 0 < DeltaPhi := by
  unfold DeltaPhi
  have := Real.log_pos Real.one_lt_goldenRatio
  positivity

noncomputable def alphaR (n : Pt) : ℝ := (n.1 : ℝ) + φ * (n.2 : ℝ)
noncomputable def alphaC (n : Pt) : ℝ := (n.1 : ℝ) + phiConj * (n.2 : ℝ)

lemma alphaR_mul_alphaC (n : Pt) : alphaR n * alphaC n = (NR n : ℝ) := by
  unfold alphaR alphaC NR
  rw [phic_eq]
  generalize hφ : (φ:ℝ) = x
  have hx : x^2 = x + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  push_cast
  ring_nf
  rw [hx]
  ring

lemma alphaR_sub_alphaC (n : Pt) : alphaR n - alphaC n = Real.sqrt 5 * (n.2 : ℝ) := by
  unfold alphaR alphaC
  rw [phic_eq]
  have hs : Real.sqrt 5 = 2 * φ - 1 := by
    have hφ : φ = (1 + Real.sqrt 5)/2 := rfl
    linarith
  rw [hs]
  ring

lemma alphaR_Mphi (n : Pt) : alphaR (Mphi n) = φ ^ 2 * alphaR n := by
  unfold alphaR Mphi
  generalize hφ : (φ:ℝ) = x
  have hx : x^2 = x + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  push_cast
  have hx3 : x^3 = 2*x+1 := by nlinarith [hx]
  ring_nf
  rw [hx3, hx]
  ring

lemma alphaC_Mphi (n : Pt) : alphaC (Mphi n) = phiConj ^ 2 * alphaC n := by
  unfold alphaC Mphi
  rw [phic_eq]
  generalize hφ : (φ:ℝ) = x
  have hx : x^2 = x + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  push_cast
  have hx3 : x^3 = 2*x+1 := by nlinarith [hx]
  ring_nf
  rw [hx3, hx]
  ring

lemma phiRap_Mphi (n : Pt) (h : 0 < NR n) : phiRap (Mphi n) = phiRap n + DeltaPhi := by
  unfold phiRap DeltaPhi
  change Real.log (alphaR (Mphi n) / alphaC (Mphi n)) / 2 = Real.log (alphaR n / alphaC n) / 2 + 2 * Real.log φ
  rw [alphaR_Mphi, alphaC_Mphi]
  have hprod : 0 < alphaR n * alphaC n := by rw [alphaR_mul_alphaC]; exact_mod_cast h
  have hpos : 0 < alphaR n / alphaC n := by
    rcases mul_pos_iff.mp hprod with ⟨ha,hc⟩ | ⟨ha,hc⟩
    · exact div_pos ha hc
    · exact div_pos_of_neg_of_neg ha hc
  have hphi2 : (0:ℝ) < φ^2 := pow_pos phi_pos 2
  have hc2 : (0:ℝ) < phiConj^2 := sq_pos_of_ne_zero phic_ne
  have : (φ^2 * alphaR n) / (phiConj^2 * alphaC n) = (φ^2 / phiConj^2) * (alphaR n / alphaC n) := by ring
  rw [this]
  rw [Real.log_mul (by positivity) (ne_of_gt hpos)]
  congr 1
  -- log((φ^2)/(phiConj^2)) = 4 log φ
  have hr : (φ^2) / (phiConj^2) = φ^4 := by
    rw [phic_sq_eq]
    have hne : (φ^2) ≠ 0 := pow_ne_zero 2 phi_ne
    field_simp
  rw [hr, Real.log_pow]
  norm_num
  ring

end Phi2

namespace Phi2

lemma NR_negPt (n : Pt) : NR (negPt n) = NR n := by
  unfold NR negPt; ring

lemma primitive_negPt {n : Pt} : Primitive (negPt n) ↔ Primitive n := by
  unfold Primitive negPt
  simp only [Int.natAbs_neg]

lemma alphaR_negPt (n : Pt) : alphaR (negPt n) = -alphaR n := by
  unfold alphaR negPt; push_cast; ring

lemma alphaC_negPt (n : Pt) : alphaC (negPt n) = -alphaC n := by
  unfold alphaC negPt; push_cast; ring

lemma phiRap_eq (n : Pt) : phiRap n = Real.log (alphaR n / alphaC n) / 2 := rfl

lemma phiRap_negPt (n : Pt) : phiRap (negPt n) = phiRap n := by
  rw [phiRap_eq, phiRap_eq, alphaR_negPt, alphaC_negPt]
  have h : (-alphaR n) / (-alphaC n) = alphaR n / alphaC n := by ring
  rw [h]

lemma alphaR_ne_zero_of_NR_pos {n : Pt} (h : 0 < NR n) : alphaR n ≠ 0 := by
  intro hz
  have hprod := alphaR_mul_alphaC n
  rw [hz, zero_mul] at hprod
  have : (NR n : ℝ) = 0 := hprod.symm
  exact (ne_of_gt (by exact_mod_cast h)) this

lemma alphaC_ne_zero_of_NR_pos {n : Pt} (h : 0 < NR n) : alphaC n ≠ 0 := by
  intro hz
  have hprod := alphaR_mul_alphaC n
  rw [hz, mul_zero] at hprod
  have : (NR n : ℝ) = 0 := hprod.symm
  exact (ne_of_gt (by exact_mod_cast h)) this

lemma alphaR_mul_alphaC_pos {n : Pt} (h : 0 < NR n) : 0 < alphaR n * alphaC n := by
  rw [alphaR_mul_alphaC]; exact_mod_cast h

lemma alphaR_pos_iff_alphaC_pos {n : Pt} (h : 0 < NR n) : 0 < alphaR n ↔ 0 < alphaC n := by
  have hp := alphaR_mul_alphaC_pos h
  constructor
  · intro ha
    by_contra hc
    push_neg at hc
    have hc' : alphaC n < 0 := lt_of_le_of_ne hc (alphaC_ne_zero_of_NR_pos h)
    nlinarith
  · intro hc
    by_contra ha
    push_neg at ha
    have ha' : alphaR n < 0 := lt_of_le_of_ne ha (alphaR_ne_zero_of_NR_pos h)
    nlinarith

lemma phiRap_pos_iff_of_alphaR_pos {n : Pt} (h : 0 < NR n) (ha : 0 < alphaR n) :
    0 < phiRap n ↔ 0 < n.2 := by
  rw [phiRap_eq]
  have hc : 0 < alphaC n := (alphaR_pos_iff_alphaC_pos h).mp ha
  have hratio : 0 < alphaR n / alphaC n := div_pos ha hc
  have hhalf : 0 < Real.log (alphaR n / alphaC n) / 2 ↔ 0 < Real.log (alphaR n / alphaC n) := by
    constructor <;> intro hh <;> nlinarith
  rw [hhalf, Real.log_pos_iff (le_of_lt hratio)]
  have hdiv : 1 < alphaR n / alphaC n ↔ alphaC n < alphaR n := by
    rw [lt_div_iff₀ hc]; constructor <;> intro hh <;> nlinarith
  rw [hdiv]
  have hs : alphaR n - alphaC n = Real.sqrt 5 * (n.2 : ℝ) := alphaR_sub_alphaC n
  have hsqrt : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro hh
    have hpos : 0 < Real.sqrt 5 * (n.2 : ℝ) := by linarith [hs, hh]
    have hreal : 0 < (n.2 : ℝ) := pos_of_mul_pos_right hpos (le_of_lt hsqrt)
    exact_mod_cast hreal
  · intro hh
    have hreal : (0:ℝ) < (n.2 : ℝ) := by exact_mod_cast hh
    have hpos : 0 < Real.sqrt 5 * (n.2 : ℝ) := mul_pos hsqrt hreal
    linarith [hs]

lemma phiRap_pos_iff_of_alphaR_neg {n : Pt} (h : 0 < NR n) (ha : alphaR n < 0) :
    0 < phiRap n ↔ n.2 < 0 := by
  rw [phiRap_eq]
  have hcneg : alphaC n < 0 := by
    by_contra hc
    have hcpos : 0 < alphaC n := lt_of_le_of_ne (le_of_not_gt hc) (alphaC_ne_zero_of_NR_pos h).symm
    have := (alphaR_pos_iff_alphaC_pos h).mpr hcpos
    linarith
  have hratio : 0 < alphaR n / alphaC n := div_pos_of_neg_of_neg ha hcneg
  have hhalf : 0 < Real.log (alphaR n / alphaC n) / 2 ↔ 0 < Real.log (alphaR n / alphaC n) := by
    constructor <;> intro hh <;> nlinarith
  rw [hhalf, Real.log_pos_iff (le_of_lt hratio)]
  have hdiv : 1 < alphaR n / alphaC n ↔ alphaR n < alphaC n := by
    rw [lt_div_iff_of_neg hcneg]
    constructor <;> intro hh <;> nlinarith
  rw [hdiv]
  have hs : alphaR n - alphaC n = Real.sqrt 5 * (n.2 : ℝ) := alphaR_sub_alphaC n
  have hsqrt : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro hh
    have hneg : Real.sqrt 5 * (n.2 : ℝ) < 0 := by linarith [hs, hh]
    have hreal : (n.2 : ℝ) < 0 := by
      by_contra hge
      have hge' : (0:ℝ) ≤ (n.2 : ℝ) := le_of_not_gt hge
      have : 0 ≤ Real.sqrt 5 * (n.2 : ℝ) := mul_nonneg (le_of_lt hsqrt) hge'
      linarith
    exact_mod_cast hreal
  · intro hh
    have hreal : (n.2 : ℝ) < 0 := by exact_mod_cast hh
    have hneg : Real.sqrt 5 * (n.2 : ℝ) < 0 := mul_neg_of_pos_of_neg hsqrt hreal
    linarith [hs]

end Phi2

namespace Phi2

def MphiInv (n : Pt) : Pt := (2 * n.1 - n.2, -n.1 + n.2)

@[simp] lemma MphiInv_fst (n : Pt) : (MphiInv n).1 = 2 * n.1 - n.2 := rfl
@[simp] lemma MphiInv_snd (n : Pt) : (MphiInv n).2 = -n.1 + n.2 := rfl

lemma MphiInv_Mphi (n : Pt) : MphiInv (Mphi n) = n := by
  ext <;> simp [MphiInv, Mphi] <;> ring

lemma Mphi_MphiInv (n : Pt) : Mphi (MphiInv n) = n := by
  ext <;> simp [MphiInv, Mphi] <;> ring

lemma Mphi_injective : Function.Injective Mphi := Function.LeftInverse.injective MphiInv_Mphi
lemma MphiInv_injective : Function.Injective MphiInv := Function.LeftInverse.injective Mphi_MphiInv

lemma Mphi_iter_MphiInv_iter (k : ℕ) (n : Pt) : (Mphi^[k]) ((MphiInv^[k]) n) = n :=
  (Function.LeftInverse.iterate (fun x => Mphi_MphiInv x) k) n

lemma MphiInv_iter_Mphi_iter (k : ℕ) (n : Pt) : (MphiInv^[k]) ((Mphi^[k]) n) = n :=
  (Function.LeftInverse.iterate (fun x => MphiInv_Mphi x) k) n

lemma NR_Mphi (n : Pt) : NR (Mphi n) = NR n := by
  unfold NR Mphi; ring

lemma NR_MphiInv (n : Pt) : NR (MphiInv n) = NR n := by
  unfold NR MphiInv; ring

lemma NR_Mphi_iter (k : ℕ) (n : Pt) : NR ((Mphi^[k]) n) = NR n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', NR_Mphi, ih]

lemma NR_MphiInv_iter (k : ℕ) (n : Pt) : NR ((MphiInv^[k]) n) = NR n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', NR_MphiInv, ih]

lemma phi_sq_neg_sub : (φ ^ 2) * (2 - φ) = 1 := by
  generalize hφ : (φ:ℝ) = x
  have hx : x^2 = x + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  have hx3 : x^3 = 2*x+1 := by nlinarith [hx]
  ring_nf
  rw [hx3, hx]
  ring

lemma phi_sq_sub_one : (φ ^ 2) * (φ - 1) = φ := by
  generalize hφ : (φ:ℝ) = x
  have hx : x^2 = x + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  have hx3 : x^3 = 2*x+1 := by nlinarith [hx]
  ring_nf
  rw [hx3, hx]
  ring

lemma alphaR_MphiInv (n : Pt) : alphaR (MphiInv n) = (φ ^ 2)⁻¹ * alphaR n := by
  unfold alphaR MphiInv
  dsimp only
  have hne : (φ ^ 2) ≠ 0 := pow_ne_zero 2 phi_ne
  rw [eq_inv_mul_iff_mul_eq₀ hne]
  push_cast
  calc (φ ^ 2) * (2 * (n.1 : ℝ) - (n.2 : ℝ) + φ * (-(n.1 : ℝ) + (n.2 : ℝ)))
      = (n.1 : ℝ) * ((φ ^ 2) * (2 - φ)) + (n.2 : ℝ) * ((φ ^ 2) * (φ - 1)) := by ring
    _ = (n.1 : ℝ) * 1 + (n.2 : ℝ) * φ := by rw [phi_sq_neg_sub, phi_sq_sub_one]
    _ = (n.1 : ℝ) + φ * (n.2 : ℝ) := by ring

lemma alphaC_MphiInv (n : Pt) : alphaC (MphiInv n) = φ ^ 2 * alphaC n := by
  unfold alphaC MphiInv
  rw [phic_eq]
  generalize hφ : (φ:ℝ) = x
  have hx : x^2 = x + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  have hx3 : x^3 = 2*x+1 := by nlinarith [hx]
  push_cast
  ring_nf
  rw [hx3, hx]
  ring

lemma div_mul_div_comm' (a b x y : ℝ) (hb : b ≠ 0) (hy : y ≠ 0) :
    (a * x) / (b * y) = (a / b) * (x / y) := by
  field_simp

lemma phiRap_MphiInv (n : Pt) (h : 0 < NR n) : phiRap (MphiInv n) = phiRap n - DeltaPhi := by
  rw [phiRap_eq, phiRap_eq, alphaR_MphiInv, alphaC_MphiInv]
  have hprod : 0 < alphaR n * alphaC n := alphaR_mul_alphaC_pos h
  have hpos : 0 < alphaR n / alphaC n := by
    rcases mul_pos_iff.mp hprod with ⟨ha,hc⟩ | ⟨ha,hc⟩
    · exact div_pos ha hc
    · exact div_pos_of_neg_of_neg ha hc
  have hphi2 : (0:ℝ) < φ^2 := pow_pos phi_pos 2
  have hne : (φ^2) ≠ 0 := ne_of_gt hphi2
  have hcne : alphaC n ≠ 0 := alphaC_ne_zero_of_NR_pos h
  have hratio : ((φ^2)⁻¹ * alphaR n) / (φ^2 * alphaC n)
      = ((φ^2)⁻¹ / φ^2) * (alphaR n / alphaC n) :=
    div_mul_div_comm' (φ^2)⁻¹ (φ^2) (alphaR n) (alphaC n) hne hcne
  rw [hratio, Real.log_mul (by positivity) (ne_of_gt hpos)]
  have hr : (φ^2)⁻¹ / (φ^2) = (φ^4)⁻¹ := by
    rw [div_eq_mul_inv]
    have h : (φ^2)⁻¹ * (φ^2)⁻¹ = (φ^2 * φ^2)⁻¹ := by rw [mul_inv]
    rw [h]
    congr 1
    ring
  rw [hr, Real.log_inv, Real.log_pow]
  unfold DeltaPhi
  ring

lemma phiRap_Mphi_iter (k : ℕ) (n : Pt) (h : 0 < NR n) :
    phiRap ((Mphi^[k]) n) = phiRap n + k * DeltaPhi := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', phiRap_Mphi _ (by rw [NR_Mphi_iter]; exact h), ih]
      push_cast
      ring

lemma phiRap_MphiInv_iter (k : ℕ) (n : Pt) (h : 0 < NR n) :
    phiRap ((MphiInv^[k]) n) = phiRap n - k * DeltaPhi := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', phiRap_MphiInv _ (by rw [NR_MphiInv_iter]; exact h), ih]
      push_cast
      ring

end Phi2

namespace Phi2

lemma primitive_iff_isCoprime (n : Pt) : Primitive n ↔ IsCoprime n.1 n.2 := by
  unfold Primitive
  rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_eq_natAbs, Int.isCoprime_iff_gcd_eq_one]

lemma isCoprime_Mphi_iff (a b : ℤ) : IsCoprime (a + b) (a + 2 * b) ↔ IsCoprime a b := by
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨u + v, u + 2 * v, ?_⟩
    calc (u + v) * a + (u + 2 * v) * b = u * (a + b) + v * (a + 2 * b) := by ring
      _ = 1 := huv
  · rintro ⟨u, v, huv⟩
    refine ⟨2 * u - v, v - u, ?_⟩
    calc (2 * u - v) * (a + b) + (v - u) * (a + 2 * b)
        = u * a + v * b := by ring
      _ = 1 := huv

lemma primitive_Mphi {n : Pt} : Primitive (Mphi n) ↔ Primitive n := by
  rw [primitive_iff_isCoprime, primitive_iff_isCoprime]
  simpa [Mphi] using isCoprime_Mphi_iff n.1 n.2

lemma primitive_MphiInv {n : Pt} : Primitive (MphiInv n) ↔ Primitive n := by
  have h := (primitive_Mphi (n := MphiInv n))
  rw [Mphi_MphiInv] at h
  exact h.symm

lemma primitive_Mphi_iter (k : ℕ) (n : Pt) : Primitive ((Mphi^[k]) n) ↔ Primitive n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', primitive_Mphi, ih]

lemma primitive_MphiInv_iter (k : ℕ) (n : Pt) : Primitive ((MphiInv^[k]) n) ↔ Primitive n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', primitive_MphiInv, ih]

lemma alphaR_sub_phi4_mul_alphaC (n : Pt) :
    alphaR n - φ ^ 4 * alphaC n = (3 * φ + 1) * ((n.2 : ℝ) - (n.1 : ℝ)) := by
  unfold alphaR alphaC
  rw [phic_eq]
  generalize hφ : (φ:ℝ) = x
  have hx : x^2 = x + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  have hx3 : x^3 = 2*x+1 := by nlinarith [hx]
  have hx4 : x^4 = 3*x+2 := by
    have : x^4 = x * x^3 := by ring
    rw [this, hx3]; nlinarith [hx]
  have hx5 : x^5 = 5*x+3 := by
    have : x^5 = x * x^4 := by ring
    rw [this, hx4]; nlinarith [hx]
  push_cast
  ring_nf
  rw [hx5, hx4]
  ring

lemma three_phi_add_one_pos : (0:ℝ) < 3 * φ + 1 := by
  have := Real.one_lt_goldenRatio
  linarith

lemma phiRap_le_DeltaPhi_iff {n : Pt} (h : 0 < NR n) (ha : 0 < alphaR n) :
    phiRap n ≤ DeltaPhi ↔ n.2 ≤ n.1 := by
  rw [phiRap_eq]
  have hc : 0 < alphaC n := (alphaR_pos_iff_alphaC_pos h).mp ha
  have hratio : 0 < alphaR n / alphaC n := div_pos ha hc
  have hφ4pos : (0:ℝ) < φ^4 := pow_pos phi_pos 4
  have hlog : Real.log (alphaR n / alphaC n) / 2 ≤ DeltaPhi ↔ alphaR n / alphaC n ≤ φ^4 := by
    rw [show DeltaPhi = Real.log (φ^4) / 2 by unfold DeltaPhi; rw [Real.log_pow]; norm_num; ring]
    constructor
    · intro hh
      have h1 : Real.log (alphaR n / alphaC n) ≤ Real.log (φ^4) := by nlinarith
      exact (Real.log_le_log_iff hratio hφ4pos).mp h1
    · intro hh
      have h1 : Real.log (alphaR n / alphaC n) ≤ Real.log (φ^4) :=
        (Real.log_le_log_iff hratio hφ4pos).mpr hh
      nlinarith
  rw [hlog]
  have hdiv : alphaR n / alphaC n ≤ φ^4 ↔ alphaR n ≤ φ^4 * alphaC n := by
    rw [div_le_iff₀ hc]
  rw [hdiv]
  have hid := alphaR_sub_phi4_mul_alphaC n
  have hcoef := three_phi_add_one_pos
  constructor
  · intro hh
    have hprod : (3 * φ + 1) * ((n.2 : ℝ) - (n.1 : ℝ)) ≤ 0 := by linarith [hid, hh]
    have hnn : (n.2 : ℝ) - (n.1 : ℝ) ≤ 0 := by
      by_contra hcon
      have hpos : 0 < (n.2 : ℝ) - (n.1 : ℝ) := lt_of_not_ge hcon
      have := mul_pos hcoef hpos
      linarith
    have hsubZ : n.2 - n.1 ≤ 0 := by
      have : ((n.2 - n.1 : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
      exact_mod_cast this
    omega
  · intro hh
    have hsubZ : (0:ℤ) ≤ n.1 - n.2 := by omega
    have hsub : (0:ℝ) ≤ (n.1 : ℝ) - (n.2 : ℝ) := by
      have h' : (0:ℝ) ≤ ((n.1 - n.2 : ℤ) : ℝ) := by exact_mod_cast hsubZ
      simpa using h'
    have hprod : (3 * φ + 1) * ((n.2 : ℝ) - (n.1 : ℝ)) ≤ 0 := by
      have : (n.2 : ℝ) - (n.1 : ℝ) ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcoef) this
    linarith [hid]

lemma isReducedPhi_iff {d : Pt} (h : 0 < NR d) (ha : 0 < alphaR d) :
    IsReducedPhi d ↔ Primitive d ∧ 0 < phiRap d ∧ phiRap d ≤ DeltaPhi := by
  unfold IsReducedPhi
  constructor
  · rintro ⟨hN, hq, hqp, hprim⟩
    refine ⟨hprim, ?_, ?_⟩
    · exact (phiRap_pos_iff_of_alphaR_pos h ha).mpr (by exact_mod_cast hq)
    · exact (phiRap_le_DeltaPhi_iff h ha).mpr hqp
  · rintro ⟨hprim, hrap, hle⟩
    have hq : 0 < d.2 := by
      have := (phiRap_pos_iff_of_alphaR_pos h ha).mp hrap
      exact_mod_cast this
    have hqp : d.2 ≤ d.1 := (phiRap_le_DeltaPhi_iff h ha).mp hle
    exact ⟨h, hq, hqp, hprim⟩

end Phi2

namespace Phi2

def content (n : Pt) : ℕ := Int.gcd n.1 n.2

def primDiv (n : Pt) : Pt := (n.1 / (content n : ℤ), n.2 / (content n : ℤ))

lemma content_pos {n : Pt} (hn : n ≠ 0) : 0 < content n := by
  unfold content
  rw [Nat.pos_iff_ne_zero]
  intro h
  rw [Int.gcd_eq_zero_iff] at h
  exact hn (Prod.ext h.1 h.2)

lemma content_dvd_left (n : Pt) : (content n : ℤ) ∣ n.1 := by
  unfold content; exact Int.gcd_dvd_left n.1 n.2

lemma content_dvd_right (n : Pt) : (content n : ℤ) ∣ n.2 := by
  unfold content; exact Int.gcd_dvd_right n.1 n.2

lemma rayPoint_content_primDiv {n : Pt} (hn : n ≠ 0) :
    rayPoint (content n) (primDiv n) = n := by
  have hpos : (content n : ℤ) ≠ 0 := by
    have := content_pos hn; exact_mod_cast (ne_of_gt this)
  ext
  · simp only [rayPoint, primDiv]
    rw [mul_comm, Int.ediv_mul_cancel (content_dvd_left n)]
  · simp only [rayPoint, primDiv]
    rw [mul_comm, Int.ediv_mul_cancel (content_dvd_right n)]

lemma primitive_primDiv {n : Pt} (hn : n ≠ 0) : Primitive (primDiv n) := by
  unfold Primitive
  have hpos : 0 < content n := content_pos hn
  have hmZpos : (0:ℤ) < (content n : ℤ) := by exact_mod_cast hpos
  have hmZne : (content n : ℤ) ≠ 0 := ne_of_gt hmZpos
  have h1 : n.1 = (content n : ℤ) * (n.1 / (content n : ℤ)) := by
    rw [mul_comm, Int.ediv_mul_cancel (content_dvd_left n)]
  have h2 : n.2 = (content n : ℤ) * (n.2 / (content n : ℤ)) := by
    rw [mul_comm, Int.ediv_mul_cancel (content_dvd_right n)]
  have hg : Int.gcd n.1 n.2 = content n := rfl
  rw [h1, h2, Int.gcd_mul_left] at hg
  have hnatabs : ((content n : ℤ)).natAbs = content n := Int.natAbs_natCast _
  rw [hnatabs] at hg
  have hmul : content n * Nat.gcd ((n.1 / (content n : ℤ)).natAbs)
      ((n.2 / (content n : ℤ)).natAbs) = content n := hg
  have hcancel : Nat.gcd ((n.1 / (content n : ℤ)).natAbs)
      ((n.2 / (content n : ℤ)).natAbs) = 1 := by
    have := hmul
    exact Nat.eq_of_mul_eq_mul_left hpos (by simpa using this)
  rw [Nat.coprime_iff_gcd_eq_one]
  exact hcancel

lemma content_rayPoint_of_primitive {m : ℕ} {d : Pt} (hm : 1 ≤ m) (hd : Primitive d) :
    content (rayPoint m d) = m := by
  unfold content rayPoint Primitive at *
  have hd1 : Int.gcd d.1 d.2 = 1 := by
    rw [Int.gcd_def]
    exact Nat.coprime_iff_gcd_eq_one.mp hd
  have h : Int.gcd ((m:ℤ) * d.1) ((m:ℤ) * d.2) = ((m:ℤ)).natAbs * Int.gcd d.1 d.2 :=
    Int.gcd_mul_left (m:ℤ) d.1 d.2
  rw [h, hd1, mul_one, Int.natAbs_natCast]

lemma primDiv_rayPoint_of_primitive {m : ℕ} {d : Pt} (hm : 1 ≤ m) (hd : Primitive d) :
    primDiv (rayPoint m d) = d := by
  have hc : content (rayPoint m d) = m := content_rayPoint_of_primitive hm hd
  have hmne : (m : ℤ) ≠ 0 := by omega
  ext
  · change ((m : ℤ) * d.1) / (content (rayPoint m d) : ℤ) = d.1
    rw [hc]
    rw [mul_comm]
    exact Int.mul_ediv_cancel d.1 hmne
  · change ((m : ℤ) * d.2) / (content (rayPoint m d) : ℤ) = d.2
    rw [hc]
    rw [mul_comm]
    exact Int.mul_ediv_cancel d.2 hmne

lemma content_eq_of_rayPoint {n : Pt} {m : ℕ} {d : Pt} (hm : 1 ≤ m) (hd : Primitive d)
    (h : rayPoint m d = n) : content n = m := by
  rw [← h]; exact content_rayPoint_of_primitive hm hd

lemma primDiv_eq_of_rayPoint {n : Pt} {m : ℕ} {d : Pt} (hm : 1 ≤ m) (hd : Primitive d)
    (h : rayPoint m d = n) : primDiv n = d := by
  rw [← h]; exact primDiv_rayPoint_of_primitive hm hd

lemma NR_rayPoint (m : ℕ) (d : Pt) : NR (rayPoint m d) = (m : ℤ)^2 * NR d := by
  unfold NR rayPoint; ring

lemma alphaR_rayPoint (m : ℕ) (d : Pt) : alphaR (rayPoint m d) = (m : ℝ) * alphaR d := by
  unfold alphaR rayPoint; simp; ring

lemma alphaC_rayPoint (m : ℕ) (d : Pt) : alphaC (rayPoint m d) = (m : ℝ) * alphaC d := by
  unfold alphaC rayPoint; simp; ring

lemma phiRap_rayPoint {m : ℕ} (hm : 1 ≤ m) (d : Pt) : phiRap (rayPoint m d) = phiRap d := by
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [phiRap_eq, phiRap_eq, alphaR_rayPoint, alphaC_rayPoint]
  have h : ((m : ℝ) * alphaR d) / ((m : ℝ) * alphaC d) = alphaR d / alphaC d := by
    field_simp [hmne]
  rw [h]

lemma NR_rayPoint_pos_iff {m : ℕ} (hm : 1 ≤ m) (d : Pt) : 0 < NR (rayPoint m d) ↔ 0 < NR d := by
  rw [NR_rayPoint]
  have hm2 : (0:ℤ) < (m:ℤ)^2 := by
    have : (1:ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  constructor
  · intro h
    by_contra hd
    push_neg at hd
    nlinarith
  · intro h
    exact mul_pos hm2 h

end Phi2

namespace Phi2

lemma alphaR_MphiInv_iter (k : ℕ) (n : Pt) :
    alphaR ((MphiInv^[k]) n) = ((φ ^ 2)⁻¹) ^ k * alphaR n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', alphaR_MphiInv, ih]
      ring

lemma alphaC_MphiInv_iter (k : ℕ) (n : Pt) :
    alphaC ((MphiInv^[k]) n) = (φ ^ 2) ^ k * alphaC n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', alphaC_MphiInv, ih]
      ring

lemma alphaR_pos_of_isReducedPhi {d : Pt} (hd : IsReducedPhi d) : 0 < alphaR d := by
  unfold IsReducedPhi at hd
  rcases hd with ⟨hN, hq, hqp, hprim⟩
  unfold alphaR
  have hqpos : (0:ℝ) < (d.2 : ℝ) := by exact_mod_cast hq
  have hd1 : (0:ℝ) < (d.1 : ℝ) := by
    have : (d.2 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast hqp
    linarith
  nlinarith [phi_pos]

lemma alphaR_MphiInv_iter_pos (k : ℕ) {n : Pt} (ha : 0 < alphaR n) :
    0 < alphaR ((MphiInv^[k]) n) := by
  rw [alphaR_MphiInv_iter]
  have hbase : (0:ℝ) < (φ ^ 2)⁻¹ := inv_pos.mpr (pow_pos phi_pos 2)
  exact mul_pos (pow_pos hbase k) ha

lemma exists_unique_rapidity_wrap (r : ℝ) (hr : 0 < r) :
    ∃! k : ℕ, 0 < r - k * DeltaPhi ∧ r - k * DeltaPhi ≤ DeltaPhi := by
  have hΔ : 0 < DeltaPhi := DeltaPhi_pos
  have harch : ∃ N : ℕ, 0 < N ∧ r ≤ N * DeltaPhi := by
    obtain ⟨n, hn⟩ := exists_nat_gt (r / DeltaPhi)
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    have h2 : r / DeltaPhi < (n : ℝ) + 1 := by
      have hn' : r / DeltaPhi < n := hn
      linarith
    have h3 : r < (↑n + 1) * DeltaPhi := (div_lt_iff₀ hΔ).mp h2
    have h4 : r < ((n + 1 : ℕ) : ℝ) * DeltaPhi := by
      simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using h3
    exact le_of_lt h4
  classical
  let N := Nat.find harch
  have hNspec : 0 < N ∧ r ≤ N * DeltaPhi := Nat.find_spec harch
  have hNpos : 0 < N := hNspec.1
  let k := N - 1
  have hk : k + 1 = N := Nat.sub_add_cancel hNpos
  refine ⟨k, ?_, ?_⟩
  · constructor
    · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0]; simpa using hr
      · by_contra hle
        have hrle : r ≤ k * DeltaPhi := by linarith
        have hklt : k < N := by omega
        have hp : 0 < k ∧ r ≤ k * DeltaPhi := ⟨hkpos, hrle⟩
        exact Nat.find_min harch hklt hp
    · have hrN : r ≤ N * DeltaPhi := hNspec.2
      rw [← hk] at hrN
      push_cast at hrN
      nlinarith
  · intro k' hk'
    have hNle : N ≤ k' + 1 := by
      have hp : 0 < k' + 1 ∧ r ≤ ((k' + 1 : ℕ) : ℝ) * DeltaPhi := by
        refine ⟨Nat.succ_pos k', ?_⟩
        have h := hk'.2
        push_cast
        nlinarith
      exact Nat.find_min' harch hp
    have hk'le : k' + 1 ≤ N := by
      by_contra hgt
      have hNle' : N ≤ k' := by omega
      have hpos : 0 < r - k' * DeltaPhi := hk'.1
      have hup : r ≤ N * DeltaPhi := hNspec.2
      have hk'pos : 0 < k' := by omega
      have hcast : (N : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hNle'
      have hmul : (N : ℝ) * DeltaPhi ≤ (k' : ℝ) * DeltaPhi :=
        mul_le_mul_of_nonneg_right hcast (le_of_lt hΔ)
      linarith
    omega

lemma exists_unique_positive_reduced {n : Pt} (hN : 0 < NR n) (ha : 0 < alphaR n)
    (hrap : 0 < phiRap n) (hprim : Primitive n) :
    ∃! kd : ℕ × Pt, (Mphi^[kd.1]) kd.2 = n ∧ IsReducedPhi kd.2 ∧ 0 < alphaR kd.2 := by
  classical
  have hΔ : 0 < DeltaPhi := DeltaPhi_pos
  obtain ⟨k, hk, hkuniq⟩ := exists_unique_rapidity_wrap (phiRap n) hrap
  let d := (MphiInv^[k]) n
  have hdk : (Mphi^[k]) d = n := Mphi_iter_MphiInv_iter k n
  have hNd : 0 < NR d := by
    rw [show d = (MphiInv^[k]) n from rfl, NR_MphiInv_iter]; exact hN
  have had : 0 < alphaR d := alphaR_MphiInv_iter_pos k ha
  have hrapd : phiRap d = phiRap n - k * DeltaPhi := phiRap_MphiInv_iter k n hN
  have hprimd : Primitive d := by
    have := primitive_MphiInv_iter k n
    rw [this]; exact hprim
  have hredd : IsReducedPhi d := by
    rw [isReducedPhi_iff hNd had]
    exact ⟨hprimd, by rw [hrapd]; exact hk.1, by rw [hrapd]; exact hk.2⟩
  refine ⟨(k, d), ⟨hdk, hredd, had⟩, ?_⟩
  rintro ⟨k', d'⟩ ⟨hdk', hred', had'⟩
  have hNd' : 0 < NR d' := by
    unfold IsReducedPhi at hred'; exact hred'.1
  have hrapd' := (isReducedPhi_iff hNd' had').mp hred'
  have hrapn' : phiRap n = phiRap d' + k' * DeltaPhi := by
    rw [← hdk', phiRap_Mphi_iter k' d' hNd']
  have hwrap' : 0 < phiRap n - k' * DeltaPhi ∧ phiRap n - k' * DeltaPhi ≤ DeltaPhi := by
    constructor <;> nlinarith [hrapd'.2.1, hrapd'.2.2]
  have hkk' : k' = k := hkuniq k' hwrap'
  have hdk'' : (Mphi^[k]) d' = n := by rwa [hkk'] at hdk'
  have hd'd : d' = d := by
    have h := congrArg (fun x => (MphiInv^[k]) x) hdk''
    rw [MphiInv_iter_Mphi_iter] at h
    exact h
  exact Prod.ext hkk' hd'd

end Phi2

namespace Phi2

def signPt (b : Bool) (n : Pt) : Pt := if b then negPt n else n

@[simp] lemma signPt_false (n : Pt) : signPt false n = n := rfl
@[simp] lemma signPt_true (n : Pt) : signPt true n = negPt n := rfl
lemma signPt_invol (b : Bool) (n : Pt) : signPt b (signPt b n) = n := by
  cases b <;> simp [signPt, negPt]

lemma NR_signPt (b : Bool) (n : Pt) : NR (signPt b n) = NR n := by
  cases b <;> simp [signPt, NR_negPt]

lemma alphaR_signPt (b : Bool) (n : Pt) :
    alphaR (signPt b n) = if b then -alphaR n else alphaR n := by
  cases b <;> simp [signPt, alphaR_negPt]

lemma phiRap_signPt (b : Bool) (n : Pt) : phiRap (signPt b n) = phiRap n := by
  cases b <;> simp [signPt, phiRap_negPt]

lemma primitive_signPt (b : Bool) (n : Pt) : Primitive (signPt b n) ↔ Primitive n := by
  cases b <;> simp [signPt, primitive_negPt]

lemma content_negPt (n : Pt) : content (negPt n) = content n := by
  unfold content negPt
  rw [Int.gcd_def, Int.gcd_def]
  simp [Int.natAbs_neg]

lemma content_signPt (b : Bool) (n : Pt) : content (signPt b n) = content n := by
  cases b
  · rfl
  · change content (negPt n) = content n
    exact content_negPt n

lemma primDiv_negPt (n : Pt) : primDiv (negPt n) = negPt (primDiv n) := by
  by_cases hn : n = 0
  · subst hn
    ext <;> simp [primDiv, content, negPt]
  · have hc : content (negPt n) = content n := content_negPt n
    have hgne : (content n : ℤ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (content_pos hn))
    ext
    · change (-n.1) / (content (negPt n) : ℤ) = -(n.1 / (content n : ℤ))
      rw [hc]
      have h1 : (content n : ℤ) * ((-n.1) / (content n : ℤ)) = -n.1 := by
        rw [mul_comm, Int.ediv_mul_cancel (dvd_neg.mpr (content_dvd_left n))]
      have h2 : (content n : ℤ) * (-(n.1 / (content n : ℤ))) = -n.1 := by
        rw [mul_neg, mul_comm, Int.ediv_mul_cancel (content_dvd_left n)]
      exact mul_left_cancel₀ hgne (h1.trans h2.symm)
    · change (-n.2) / (content (negPt n) : ℤ) = -(n.2 / (content n : ℤ))
      rw [hc]
      have h1 : (content n : ℤ) * ((-n.2) / (content n : ℤ)) = -n.2 := by
        rw [mul_comm, Int.ediv_mul_cancel (dvd_neg.mpr (content_dvd_right n))]
      have h2 : (content n : ℤ) * (-(n.2 / (content n : ℤ))) = -n.2 := by
        rw [mul_neg, mul_comm, Int.ediv_mul_cancel (content_dvd_right n)]
      exact mul_left_cancel₀ hgne (h1.trans h2.symm)

lemma primDiv_signPt (b : Bool) (n : Pt) :
    primDiv (signPt b n) = signPt b (primDiv n) := by
  cases b
  · rfl
  · change primDiv (negPt n) = negPt (primDiv n)
    exact primDiv_negPt n

lemma rayPoint_signPt (b : Bool) (m : ℕ) (d : Pt) :
    signPt b (rayPoint m d) = rayPoint m (signPt b d) := by
  cases b
  · rfl
  · change negPt (rayPoint m d) = rayPoint m (negPt d)
    ext <;> simp [negPt, rayPoint] <;> ring

structure NormalForm where
  b : Bool
  m : ℕ
  k : ℕ
  d : Pt

def NormalForm.pt (nf : NormalForm) : Pt :=
  signPt nf.b (rayPoint nf.m ((Mphi^[nf.k]) nf.d))

def NormalForm.Valid (nf : NormalForm) : Prop :=
  1 ≤ nf.m ∧ IsReducedPhi nf.d

lemma normalForm_exists {n : Pt} (hN : 0 < NR n) (hrap : 0 < phiRap n) :
    ∃ nf : NormalForm, nf.Valid ∧ nf.pt = n := by
  classical
  have hn0 : n ≠ 0 := by
    intro h; subst h; unfold NR at hN; norm_num at hN
  let m := content n
  let n' := primDiv n
  have hm1 : 1 ≤ m := content_pos hn0
  have hmpos : 0 < m := hm1
  have hn' : rayPoint m n' = n := rayPoint_content_primDiv hn0
  have hNRn' : 0 < NR n' := by
    rw [← NR_rayPoint_pos_iff hm1 n']; rwa [hn']
  have hrapn' : 0 < phiRap n' := by
    rw [← phiRap_rayPoint hm1 n']; rwa [hn']
  have hprimn' : Primitive n' := primitive_primDiv hn0
  have ha_ne : alphaR n' ≠ 0 := alphaR_ne_zero_of_NR_pos hNRn'
  let b : Bool := if 0 < alphaR n' then false else true
  let y := signPt b n'
  have hy_alpha : 0 < alphaR y := by
    dsimp [y, b]
    split_ifs with hpos
    · simpa [signPt] using hpos
    · have hneg : alphaR n' < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha_ne
      simp [signPt, alphaR_negPt, hneg]
  have hy_N : 0 < NR y := by simpa [y, NR_signPt] using hNRn'
  have hy_rap : 0 < phiRap y := by simpa [y, phiRap_signPt] using hrapn'
  have hy_prim : Primitive y := (primitive_signPt b n').mpr hprimn'
  obtain ⟨⟨k, d⟩, ⟨hdk, hred, _⟩, huniq⟩ :=
    exists_unique_positive_reduced hy_N hy_alpha hy_rap hy_prim
  have hy_eq : (Mphi^[k]) d = y := hdk
  refine ⟨⟨b, m, k, d⟩, ⟨hm1, hred⟩, ?_⟩
  unfold NormalForm.pt
  -- n = rayPoint m n' and n' = signPt b y
  have hn'_eq : n' = signPt b y := by
    dsimp [y]; rw [signPt_invol]
  calc signPt b (rayPoint m ((Mphi^[k]) d)) = signPt b (rayPoint m y) := by rw [hy_eq]
    _ = rayPoint m (signPt b y) := by rw [rayPoint_signPt]
    _ = rayPoint m n' := by rw [hn'_eq]
    _ = n := hn'

end Phi2

namespace Phi2

lemma alphaR_Mphi_iter (k : ℕ) (n : Pt) :
    alphaR ((Mphi^[k]) n) = (φ ^ 2) ^ k * alphaR n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', alphaR_Mphi, ih]
      ring

lemma primitive_iter_of_isReducedPhi {d : Pt} (hred : IsReducedPhi d) (k : ℕ) :
    Primitive ((Mphi^[k]) d) := by
  have hprim : Primitive d := hred.2.2.2
  exact (primitive_Mphi_iter k d).mpr hprim

lemma alphaR_Mphi_iter_pos {d : Pt} (hred : IsReducedPhi d) (k : ℕ) :
    0 < alphaR ((Mphi^[k]) d) := by
  rw [alphaR_Mphi_iter]
  exact mul_pos (pow_pos (pow_pos phi_pos 2) k) (alphaR_pos_of_isReducedPhi hred)

lemma normalForm_content_eq {n : Pt} {nf : NormalForm} (hv : nf.Valid) (heq : nf.pt = n) :
    nf.m = content n := by
  rcases hv with ⟨hm1, hred⟩
  unfold NormalForm.pt at heq
  rw [← heq, content_signPt, content_rayPoint_of_primitive hm1 (primitive_iter_of_isReducedPhi hred nf.k)]

lemma normalForm_y_eq {n : Pt} {nf : NormalForm} (hv : nf.Valid) (heq : nf.pt = n) :
    (Mphi^[nf.k]) nf.d = signPt nf.b (primDiv n) := by
  rcases hv with ⟨hm1, hred⟩
  have hc : nf.m = content n := normalForm_content_eq ⟨hm1, hred⟩ heq
  have hprim : Primitive ((Mphi^[nf.k]) nf.d) := primitive_iter_of_isReducedPhi hred nf.k
  have h1 : rayPoint nf.m ((Mphi^[nf.k]) nf.d) = signPt nf.b n := by
    have h := congrArg (signPt nf.b) heq
    unfold NormalForm.pt at h
    rw [signPt_invol] at h
    exact h
  have h2 := congrArg primDiv h1
  rw [primDiv_rayPoint_of_primitive hm1 hprim, primDiv_signPt] at h2
  exact h2

lemma normalForm_eq_of_valid {n : Pt} (hN : 0 < NR n) (hrap : 0 < phiRap n)
    {nf1 nf2 : NormalForm} (hv1 : nf1.Valid) (hv2 : nf2.Valid)
    (heq1 : nf1.pt = n) (heq2 : nf2.pt = n) : nf1 = nf2 := by
  classical
  have hn0 : n ≠ 0 := by
    intro h; subst h; unfold NR at hN; norm_num at hN
  have hm_eq : nf1.m = nf2.m :=
    (normalForm_content_eq hv1 heq1).trans (normalForm_content_eq hv2 heq2).symm
  have hy1 := normalForm_y_eq hv1 heq1
  have hy2 := normalForm_y_eq hv2 heq2
  -- alphaR of primDiv n is nonzero
  have hNRn' : 0 < NR (primDiv n) := by
    have h := NR_rayPoint_pos_iff (content_pos hn0) (primDiv n)
    rw [rayPoint_content_primDiv hn0] at h
    exact h.mp hN
  have hane : alphaR (primDiv n) ≠ 0 := alphaR_ne_zero_of_NR_pos hNRn'
  have hb1 : nf1.b = (if 0 < alphaR (primDiv n) then false else true) := by
    have hypos : 0 < alphaR ((Mphi^[nf1.k]) nf1.d) :=
      alphaR_Mphi_iter_pos hv1.2 nf1.k
    rw [hy1] at hypos
    cases hb : nf1.b
    · simp only [hb, signPt_false] at hypos
      simp [hb, hypos]
    · simp only [hb, signPt_true, alphaR_negPt] at hypos
      have hneg : alphaR (primDiv n) < 0 := by linarith
      have hnpos : ¬ (0 < alphaR (primDiv n)) := by linarith
      simp [hb, hnpos]
  have hb2 : nf2.b = (if 0 < alphaR (primDiv n) then false else true) := by
    have hypos : 0 < alphaR ((Mphi^[nf2.k]) nf2.d) :=
      alphaR_Mphi_iter_pos hv2.2 nf2.k
    rw [hy2] at hypos
    cases hb : nf2.b
    · simp only [hb, signPt_false] at hypos
      simp [hb, hypos]
    · simp only [hb, signPt_true, alphaR_negPt] at hypos
      have hneg : alphaR (primDiv n) < 0 := by linarith
      have hnpos : ¬ (0 < alphaR (primDiv n)) := by linarith
      simp [hb, hnpos]
  have hb_eq : nf1.b = nf2.b := hb1.trans hb2.symm
  -- define canonical y
  let b0 := if 0 < alphaR (primDiv n) then false else true
  let y0 := signPt b0 (primDiv n)
  have hy0_alpha : 0 < alphaR y0 := by
    dsimp [y0, b0]
    split_ifs with hpos
    · simpa [signPt] using hpos
    · have hneg : alphaR (primDiv n) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hane
      simp [signPt, alphaR_negPt, hneg]
  have hy0_N : 0 < NR y0 := by
    have h := NR_signPt b0 (primDiv n); rw [h]; exact hNRn'
  have hy0_rap : 0 < phiRap y0 := by
    have hrapn' : phiRap (primDiv n) = phiRap n := by
      have h := phiRap_rayPoint (content_pos hn0) (primDiv n)
      rw [rayPoint_content_primDiv hn0] at h
      exact h.symm
    simpa [y0, phiRap_signPt] using (by rw [hrapn']; exact hrap)
  have hy0_prim : Primitive y0 := by
    have := (primitive_signPt b0 (primDiv n))
    exact this.mpr (primitive_primDiv hn0)
  obtain ⟨kd0, hkd0, huniq⟩ := exists_unique_positive_reduced hy0_N hy0_alpha hy0_rap hy0_prim
  have hy1' : (Mphi^[nf1.k]) nf1.d = y0 := by
    rw [hy1, hb1]
  have hy2' : (Mphi^[nf2.k]) nf2.d = y0 := by
    rw [hy2, hb2]
  have hP1 : ((Mphi^[nf1.k]) nf1.d = y0) ∧ IsReducedPhi nf1.d ∧ 0 < alphaR nf1.d :=
    ⟨hy1', hv1.2, alphaR_pos_of_isReducedPhi hv1.2⟩
  have hP2 : ((Mphi^[nf2.k]) nf2.d = y0) ∧ IsReducedPhi nf2.d ∧ 0 < alphaR nf2.d :=
    ⟨hy2', hv2.2, alphaR_pos_of_isReducedPhi hv2.2⟩
  have hpair1 : (nf1.k, nf1.d) = kd0 := huniq (nf1.k, nf1.d) hP1
  have hpair2 : (nf2.k, nf2.d) = kd0 := huniq (nf2.k, nf2.d) hP2
  have hk_eq : nf1.k = nf2.k := (congrArg Prod.fst hpair1).trans (congrArg Prod.fst hpair2).symm
  have hd_eq : nf1.d = nf2.d := (congrArg Prod.snd hpair1).trans (congrArg Prod.snd hpair2).symm
  cases nf1; cases nf2
  simp only at hm_eq hb_eq hk_eq hd_eq
  rw [hm_eq, hb_eq, hk_eq, hd_eq]

end Phi2

namespace Phi2

lemma phiRap_pos_of_isReducedPhi {d : Pt} (hd : IsReducedPhi d) : 0 < phiRap d := by
  have hN : 0 < NR d := hd.1
  have ha : 0 < alphaR d := alphaR_pos_of_isReducedPhi hd
  have hred := (isReducedPhi_iff hN ha).mp hd
  exact hred.2.1

lemma phiRap_normalForm_pt (nf : NormalForm) (hv : 1 ≤ nf.m ∧ IsReducedPhi nf.d) :
    phiRap nf.pt = phiRap nf.d + nf.k * DeltaPhi := by
  unfold NormalForm.pt
  rw [phiRap_signPt, phiRap_rayPoint hv.1]
  exact phiRap_Mphi_iter nf.k nf.d hv.2.1

lemma weight_normalForm_pt (nf : NormalForm) (hv : 1 ≤ nf.m ∧ IsReducedPhi nf.d) :
    ((NR nf.pt : ℝ)⁻¹) ^ 3 =
      ((NR nf.d : ℝ)⁻¹) ^ 3 * ((nf.m : ℝ)⁻¹) ^ 6 := by
  unfold NormalForm.pt
  have hNR : NR (signPt nf.b (rayPoint nf.m ((Mphi^[nf.k]) nf.d)))
      = (nf.m : ℤ) ^ 2 * NR nf.d := by
    rw [NR_signPt, NR_rayPoint, NR_Mphi_iter]
  have hNRpos : 0 < NR nf.d := hv.2.1
  have hmpos : 0 < nf.m := by omega
  have hreal : (NR (signPt nf.b (rayPoint nf.m ((Mphi^[nf.k]) nf.d))) : ℝ)
      = (nf.m : ℝ) ^ 2 * (NR nf.d : ℝ) := by
    rw [hNR]
    push_cast
    ring
  rw [hreal]
  have hmne : (nf.m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
  have hnd : (NR nf.d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNRpos)
  field_simp [hmne, hnd]

end Phi2

namespace Phi2

def ChamberSet (T : ℝ) : Set Pt := {n | 0 < NR n ∧ 0 < phiRap n ∧ phiRap n < T}

def NFSet (T : ℝ) : Set NormalForm :=
  {nf | 1 ≤ nf.m ∧ IsReducedPhi nf.d ∧ phiRap nf.d + nf.k * DeltaPhi < T}

lemma NR_pt_pos_of_valid {nf : NormalForm} (hv : 1 ≤ nf.m ∧ IsReducedPhi nf.d) :
    0 < NR nf.pt := by
  unfold NormalForm.pt
  rw [NR_signPt, NR_rayPoint, NR_Mphi_iter]
  have hmpos : (0:ℤ) < (nf.m : ℤ) := by
    have : (1:ℤ) ≤ nf.m := by exact_mod_cast hv.1
    omega
  have hd : 0 < NR nf.d := hv.2.1
  have hsq : 0 < (nf.m : ℤ)^2 := by nlinarith
  exact mul_pos hsq hd

lemma phiRap_pt_pos_of_valid {nf : NormalForm} (hv : 1 ≤ nf.m ∧ IsReducedPhi nf.d) :
    0 < phiRap nf.pt := by
  rw [phiRap_normalForm_pt nf hv]
  have hd : 0 < phiRap nf.d := phiRap_pos_of_isReducedPhi hv.2
  have hk : (0:ℝ) ≤ nf.k * DeltaPhi := by
    have : (0:ℝ) ≤ nf.k := Nat.cast_nonneg _
    exact mul_nonneg this (le_of_lt DeltaPhi_pos)
  linarith

noncomputable def chamberToNF (T : ℝ) :
    {n : Pt // n ∈ ChamberSet T} → {nf : NormalForm // nf ∈ NFSet T} := by
  classical
  rintro ⟨n, hn⟩
  rcases hn with ⟨hN, hrap, hT⟩
  let nf := Classical.choose (normalForm_exists hN hrap)
  have hspec := Classical.choose_spec (normalForm_exists hN hrap)
  refine ⟨nf, ?_⟩
  refine ⟨hspec.1.1, hspec.1.2, ?_⟩
  rw [← phiRap_normalForm_pt nf hspec.1, hspec.2]
  exact hT

noncomputable def nfToChamber (T : ℝ) :
    {nf : NormalForm // nf ∈ NFSet T} → {n : Pt // n ∈ ChamberSet T} := by
  rintro ⟨nf, hnf⟩
  have hv : 1 ≤ nf.m ∧ IsReducedPhi nf.d := ⟨hnf.1, hnf.2.1⟩
  refine ⟨nf.pt, ?_⟩
  refine ⟨NR_pt_pos_of_valid hv, phiRap_pt_pos_of_valid hv, ?_⟩
  rw [phiRap_normalForm_pt nf hv]
  exact hnf.2.2

lemma chamberToNF_pt (T : ℝ) (x : {n : Pt // n ∈ ChamberSet T}) :
    (chamberToNF T x).1.pt = x.1 := by
  rcases x with ⟨n, hn⟩
  rcases hn with ⟨hN, hrap, hT⟩
  unfold chamberToNF
  simp only
  exact Classical.choose_spec (normalForm_exists hN hrap) |>.2

noncomputable def chamberEquivNF (T : ℝ) :
    {n : Pt // n ∈ ChamberSet T} ≃ {nf : NormalForm // nf ∈ NFSet T} where
  toFun := chamberToNF T
  invFun := nfToChamber T
  left_inv := by
    intro x
    apply Subtype.ext
    exact chamberToNF_pt T x
  right_inv := by
    rintro ⟨nf, hnf⟩
    apply Subtype.ext
    have hv : 1 ≤ nf.m ∧ IsReducedPhi nf.d := ⟨hnf.1, hnf.2.1⟩
    have hn' : nf.pt ∈ ChamberSet T := by
      refine ⟨NR_pt_pos_of_valid hv, phiRap_pt_pos_of_valid hv, ?_⟩
      rw [phiRap_normalForm_pt nf hv]
      exact hnf.2.2
    change (chamberToNF T ⟨nf.pt, hn'⟩).1 = nf
    let nf' := chamberToNF T ⟨nf.pt, hn'⟩
    have hval : nf'.1.Valid := ⟨nf'.2.1, nf'.2.2.1⟩
    have hpt : nf'.1.pt = nf.pt := chamberToNF_pt T ⟨nf.pt, hn'⟩
    exact normalForm_eq_of_valid (n := nf.pt) hn'.1 hn'.2.1 hval hv hpt rfl

end Phi2

namespace Phi2

abbrev RType := {d : Pt // IsReducedPhi d}

noncomputable def kFinset (T : ℝ) (d : RType) : Finset ℕ := by
  classical
  exact (Finset.range (Nat.ceil (T / DeltaPhi) + 1)).filter
    (fun k => phiRap d.1 + (k : ℝ) * DeltaPhi < T)

noncomputable def kCount (T : ℝ) (d : RType) : ℕ := (kFinset T d).card

lemma mem_kFinset_iff {T : ℝ} (hT : 0 < T) (d : RType) (k : ℕ) :
    k ∈ kFinset T d ↔ phiRap d.1 + (k : ℝ) * DeltaPhi < T := by
  unfold kFinset
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro hk
    refine ⟨?_, hk⟩
    have hΔ := DeltaPhi_pos
    have hrap := phiRap_pos_of_isReducedPhi d.2
    have hkΔ : (k : ℝ) * DeltaPhi < T := by linarith
    have hklt : (k : ℝ) < T / DeltaPhi := by
      rw [lt_div_iff₀ hΔ]; linarith
    have hkceil : k < Nat.ceil (T / DeltaPhi) := Nat.lt_ceil.mpr hklt
    omega

noncomputable def kEquivFin {T : ℝ} (hT : 0 < T) (d : RType) :
    {k : ℕ // phiRap d.1 + (k : ℝ) * DeltaPhi < T} ≃ Fin (kCount T d) := by
  let e := Finset.equivFin (kFinset T d)
  refine
  { toFun := fun k => e ⟨k.1, (mem_kFinset_iff hT d k.1).mpr k.2⟩
    invFun := fun f =>
      let x := e.symm f
      ⟨x.1, (mem_kFinset_iff hT d x.1).mp x.2⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro k
    apply Subtype.ext
    simpa using congrArg Subtype.val (e.symm_apply_apply ⟨k.1, (mem_kFinset_iff hT d k.1).mpr k.2⟩)
  · intro f
    exact e.apply_symm_apply f

abbrev NFIndex (T : ℝ) := Σ d : RType, Σ n : ℕ, Σ b : Bool, Fin (kCount T d)

noncomputable def nfToIndex {T : ℝ} (hT : 0 < T) (x : {nf : NormalForm // nf ∈ NFSet T}) :
    NFIndex T :=
  let d : RType := ⟨x.1.d, x.2.2.1⟩
  let kk : {k : ℕ // phiRap d.1 + (k : ℝ) * DeltaPhi < T} := ⟨x.1.k, x.2.2.2⟩
  ⟨d, x.1.m - 1, x.1.b, kEquivFin hT d kk⟩

noncomputable def indexToNF {T : ℝ} (hT : 0 < T) (idx : NFIndex T) :
    {nf : NormalForm // nf ∈ NFSet T} := by
  rcases idx with ⟨d, n, b, f⟩
  let kk := (kEquivFin hT d).symm f
  refine ⟨⟨b, n + 1, kk.1, d.1⟩, ?_⟩
  refine ⟨show 1 ≤ n + 1 by omega, d.2, ?_⟩
  exact kk.2

noncomputable def nfEquivIndex {T : ℝ} (hT : 0 < T) :
    {nf : NormalForm // nf ∈ NFSet T} ≃ NFIndex T where
  toFun := nfToIndex hT
  invFun := indexToNF hT
  left_inv := by
    rintro ⟨⟨b, m, k, d⟩, hnf⟩
    simp only [NFSet, Set.mem_setOf_eq] at hnf
    have hkk : (((kEquivFin hT ⟨d, hnf.2.1⟩).symm
        ((kEquivFin hT ⟨d, hnf.2.1⟩) ⟨k, hnf.2.2⟩)).1) = k := by
      exact congrArg Subtype.val (Equiv.symm_apply_apply _ _)
    apply Subtype.ext
    simp only [nfToIndex, indexToNF]
    change (⟨b, m - 1 + 1, (((kEquivFin hT ⟨d, hnf.2.1⟩).symm
        ((kEquivFin hT ⟨d, hnf.2.1⟩) ⟨k, hnf.2.2⟩)).1), d⟩ : NormalForm) = ⟨b, m, k, d⟩
    rw [Nat.sub_add_cancel hnf.1, hkk]
  right_inv := by
    rintro ⟨d, n, b, f⟩
    simp only [nfToIndex, indexToNF]
    let e := kEquivFin hT d
    let x := e.symm f
    have hx : e x = f := e.apply_symm_apply f
    change (⟨⟨d, _⟩, n + 1 - 1, b, (kEquivFin hT ⟨d, d.2⟩) x⟩ : NFIndex T) = ⟨d, n, b, f⟩
    rw [Nat.add_sub_cancel]
    -- need handle proof of d and x
    have hx' : (kEquivFin hT ⟨d, d.2⟩) x = f := by simpa using hx
    rw [hx']

end Phi2

namespace Phi2

noncomputable def RType.toPair (d : RType) : ℕ × ℕ :=
  ((d.1.1).toNat, (d.1.2).toNat)

lemma RType.toPair_injective : Function.Injective RType.toPair := by
  intro d e h
  apply Subtype.ext
  have hp_d : 0 ≤ d.1.1 := by
    have hq : 0 < d.1.2 := d.2.2.1
    have hqp : d.1.2 ≤ d.1.1 := d.2.2.2.1
    omega
  have hq_d : 0 ≤ d.1.2 := le_of_lt d.2.2.1
  have hp_e : 0 ≤ e.1.1 := by
    have hq : 0 < e.1.2 := e.2.2.1
    have hqp : e.1.2 ≤ e.1.1 := e.2.2.2.1
    omega
  have hq_e : 0 ≤ e.1.2 := le_of_lt e.2.2.1
  have h1 : (d.1.1).toNat = (e.1.1).toNat := congrArg Prod.fst h
  have h2 : (d.1.2).toNat = (e.1.2).toNat := congrArg Prod.snd h
  have h1' : d.1.1 = e.1.1 := by
    have := Int.toNat_of_nonneg hp_d
    have := Int.toNat_of_nonneg hp_e
    have hh : ((d.1.1).toNat : ℤ) = ((e.1.1).toNat : ℤ) := by exact_mod_cast h1
    omega
  have h2' : d.1.2 = e.1.2 := by
    have := Int.toNat_of_nonneg hq_d
    have := Int.toNat_of_nonneg hq_e
    have hh : ((d.1.2).toNat : ℤ) = ((e.1.2).toNat : ℤ) := by exact_mod_cast h2
    omega
  exact Prod.ext h1' h2'

lemma summable_nat_inv_cube : Summable (fun n : ℕ => ((n : ℝ)⁻¹) ^ 3) := by
  have h := (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)
  refine h.congr ?_
  intro n
  rw [inv_pow]

lemma summable_pair_inv_cube :
    Summable (fun p : ℕ × ℕ => ((p.1 : ℝ)⁻¹) ^ 3 * ((p.2 : ℝ)⁻¹) ^ 3) := by
  have h := summable_mul_of_summable_norm
    (f := fun n : ℕ => ((n : ℝ)⁻¹) ^ 3)
    (g := fun n : ℕ => ((n : ℝ)⁻¹) ^ 3)
  have hf : Summable (fun n : ℕ => ‖((n : ℝ)⁻¹) ^ 3‖) := by
    refine summable_nat_inv_cube.congr ?_
    intro n
    rw [Real.norm_eq_abs]
    exact (abs_of_nonneg (show (0:ℝ) ≤ ((n : ℝ)⁻¹) ^ 3 by positivity)).symm
  exact h hf hf

lemma W_nonneg (d : RType) : 0 ≤ ((NR d.1 : ℝ)⁻¹) ^ 3 := by
  have h : 0 < (NR d.1 : ℝ) := by exact_mod_cast d.2.1
  positivity

lemma W_le_pair (d : RType) :
    ((NR d.1 : ℝ)⁻¹) ^ 3 ≤
      (((RType.toPair d).1 : ℝ)⁻¹) ^ 3 * (((RType.toPair d).2 : ℝ)⁻¹) ^ 3 := by
  have hqpos : 0 < d.1.2 := d.2.2.1
  have hqle : d.1.2 ≤ d.1.1 := d.2.2.2.1
  have hNRge : d.1.2 * d.1.1 ≤ NR d.1 := by
    unfold NR
    have hsq : d.1.2 ^ 2 ≤ d.1.1 ^ 2 := by nlinarith
    nlinarith
  have h1posZ : 0 ≤ d.1.1 := by omega
  have h1pos : (0:ℝ) < (d.1.1 : ℝ) := by
    have : (0:ℝ) < (d.1.2 : ℝ) := by exact_mod_cast hqpos
    have : (d.1.2 : ℝ) ≤ (d.1.1 : ℝ) := by exact_mod_cast hqle
    linarith
  have h2pos : (0:ℝ) < (d.1.2 : ℝ) := by exact_mod_cast hqpos
  have hNRgeR : (d.1.2 : ℝ) * (d.1.1 : ℝ) ≤ (NR d.1 : ℝ) := by exact_mod_cast hNRge
  have hNRpos : (0:ℝ) < (NR d.1 : ℝ) := by exact_mod_cast d.2.1
  have hcast1 : (((d.1.1).toNat : ℕ) : ℝ) = (d.1.1 : ℝ) := by
    have h := Int.toNat_of_nonneg h1posZ
    exact_mod_cast h
  have hcast2 : (((d.1.2).toNat : ℕ) : ℝ) = (d.1.2 : ℝ) := by
    have h := Int.toNat_of_nonneg (le_of_lt hqpos)
    exact_mod_cast h
  unfold RType.toPair
  simp only
  rw [hcast1, hcast2]
  have hinv : ((NR d.1 : ℝ)⁻¹) ^ 3 ≤ (((d.1.2 : ℝ) * (d.1.1 : ℝ))⁻¹) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    exact inv_anti₀ (mul_pos h2pos h1pos) hNRgeR
  calc ((NR d.1 : ℝ)⁻¹) ^ 3 ≤ (((d.1.2 : ℝ) * (d.1.1 : ℝ))⁻¹) ^ 3 := hinv
    _ = ((d.1.1 : ℝ)⁻¹) ^ 3 * ((d.1.2 : ℝ)⁻¹) ^ 3 := by
      rw [mul_inv]; ring

lemma summable_W : Summable (fun d : RType => ((NR d.1 : ℝ)⁻¹) ^ 3) := by
  have hcomp := summable_pair_inv_cube.comp_injective RType.toPair_injective
  exact Summable.of_nonneg_of_le (fun d => W_nonneg d) (fun d => W_le_pair d) hcomp

end Phi2

namespace Phi2

noncomputable def W (d : RType) : ℝ := ((NR d.1 : ℝ)⁻¹) ^ 3

noncomputable def zeta6R : ℝ := ∑' m : ℕ, ((m : ℝ)⁻¹) ^ 6

lemma summable_base6 : Summable (fun m : ℕ => ((m : ℝ)⁻¹) ^ 6) := by
  have h := (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  refine h.congr ?_
  intro m
  rw [inv_pow]

lemma summable_shift6 : Summable (fun n : ℕ => ((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6) := by
  have h := (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  have h2 := h.comp_injective (Nat.succ_injective)
  exact h2.congr (fun n => by simp [Function.comp_apply, inv_pow])

lemma tsum_shift6 : (∑' n : ℕ, ((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6) = zeta6R := by
  have h := tsum_eq_zero_add' (f := fun m : ℕ => ((m : ℝ)⁻¹) ^ 6) summable_shift6
  have h0 : (((0 : ℕ) : ℝ)⁻¹) ^ 6 = 0 := by norm_num
  rw [h0, zero_add] at h
  simpa [zeta6R] using h.symm

lemma zeta6R_nonneg : 0 ≤ zeta6R := by
  unfold zeta6R
  exact tsum_nonneg (fun m : ℕ => by positivity)

lemma kCount_le (T : ℝ) (d : RType) :
    kCount T d ≤ Nat.ceil (T / DeltaPhi) + 1 := by
  classical
  unfold kCount kFinset
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

lemma tsum_bool_fin_const (K : ℕ) (c : ℝ) :
    (∑' z : Σ _ : Bool, Fin K, c) = (2 * K : ℝ) * c := by
  rw [tsum_fintype]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  simp [Fintype.card_sigma, Fintype.card_fin]

end Phi2

namespace Phi2

noncomputable def gIndex (T : ℝ) (y : NFIndex T) : ℝ :=
  W y.1 * (((((y.2.1 + 1 : ℕ)) : ℝ)⁻¹) ^ 6)

lemma gIndex_nonneg (T : ℝ) (y : NFIndex T) : 0 ≤ gIndex T y := by
  unfold gIndex
  exact mul_nonneg (W_nonneg y.1) (by positivity)

lemma summable_inner_d (T : ℝ) (d : RType) :
    Summable (fun z : Σ n : ℕ, Σ b : Bool, Fin (kCount T d) =>
      W d * (((((z.1 + 1 : ℕ)) : ℝ)⁻¹) ^ 6)) := by
  classical
  have hf : ∀ z : Σ n : ℕ, Σ b : Bool, Fin (kCount T d),
      0 ≤ W d * (((((z.1 + 1 : ℕ)) : ℝ)⁻¹) ^ 6) := by
    intro z
    exact mul_nonneg (W_nonneg d) (by positivity)
  rw [summable_sigma_of_nonneg hf]
  constructor
  · intro n
    exact Summable.of_finite
  · -- outer summable
    have hterm : ∀ n : ℕ,
        (∑' z2 : Σ b : Bool, Fin (kCount T d),
          W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6))
        = (2 * (kCount T d : ℝ)) * (W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6)) := by
      intro n
      rw [tsum_bool_fin_const (kCount T d) (W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6))]
    have hsumm : Summable (fun n : ℕ =>
        (2 * (kCount T d : ℝ)) * (W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6))) := by
      have := summable_shift6.mul_left ((2 * (kCount T d : ℝ)) * W d)
      refine this.congr ?_
      intro n
      ring
    refine hsumm.congr ?_
    intro n
    exact (hterm n).symm

lemma summable_outer_d (T : ℝ) :
    Summable (fun d : RType =>
      ∑' z : Σ n : ℕ, Σ b : Bool, Fin (kCount T d),
        W d * (((((z.1 + 1 : ℕ)) : ℝ)⁻¹) ^ 6)) := by
  classical
  have hinner : ∀ d : RType,
      (∑' z : Σ n : ℕ, Σ b : Bool, Fin (kCount T d),
        W d * (((((z.1 + 1 : ℕ)) : ℝ)⁻¹) ^ 6))
      = (2 * (kCount T d : ℝ)) * W d * zeta6R := by
    intro d
    have hs := summable_inner_d T d
    rw [hs.tsum_sigma]
    have hstep : ∀ n : ℕ,
        (∑' z2 : Σ b : Bool, Fin (kCount T d),
          W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6))
        = (2 * (kCount T d : ℝ)) * (W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6)) := by
      intro n
      rw [tsum_bool_fin_const (kCount T d) (W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6))]
    simp_rw [hstep]
    have hmul : (fun n : ℕ => (2 * (kCount T d : ℝ)) * (W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6)))
        = fun n : ℕ => ((2 * (kCount T d : ℝ)) * W d) * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6) := by
      funext n; ring
    rw [hmul, tsum_mul_left, tsum_shift6]
  simp_rw [hinner]
  let C : ℝ := 2 * ((Nat.ceil (T / DeltaPhi) + 1 : ℕ) : ℝ) * zeta6R
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    have hk : (0:ℝ) ≤ ((Nat.ceil (T / DeltaPhi) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg (by norm_num) hk) zeta6R_nonneg
  have hbound : ∀ d : RType,
      0 ≤ (2 * (kCount T d : ℝ)) * W d * zeta6R ∧
      (2 * (kCount T d : ℝ)) * W d * zeta6R ≤ C * W d := by
    intro d
    have hW := W_nonneg d
    have hz := zeta6R_nonneg
    have hk : (kCount T d : ℝ) ≤ ((Nat.ceil (T / DeltaPhi) + 1 : ℕ) : ℝ) := by
      exact_mod_cast kCount_le T d
    constructor
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hW) hz
    · dsimp [C, W]
      have hkz : (kCount T d : ℝ) * zeta6R
          ≤ ((Nat.ceil (T / DeltaPhi) + 1 : ℕ) : ℝ) * zeta6R :=
        mul_le_mul_of_nonneg_right hk hz
      have hthis := mul_le_mul_of_nonneg_right hkz hW
      linarith
  refine Summable.of_nonneg_of_le (fun d => (hbound d).1) (fun d => (hbound d).2) ?_
  exact (summable_W.mul_left C)

lemma summable_gIndex (T : ℝ) : Summable (gIndex T) := by
  classical
  have hf : ∀ y : NFIndex T, 0 ≤ gIndex T y := gIndex_nonneg T
  rw [summable_sigma_of_nonneg hf]
  constructor
  · intro d
    exact summable_inner_d T d
  · refine (summable_outer_d T).congr ?_
    intro d
    rfl

lemma tsum_gIndex (T : ℝ) :
    (∑' y : NFIndex T, gIndex T y)
      = (2 * zeta6R) * (∑' d : RType, W d * (kCount T d : ℝ)) := by
  classical
  have hs := summable_gIndex T
  rw [hs.tsum_sigma]
  have hinner : ∀ d : RType,
      (∑' z : Σ n : ℕ, Σ b : Bool, Fin (kCount T d),
        gIndex T ⟨d, z⟩)
      = (2 * (kCount T d : ℝ)) * W d * zeta6R := by
    intro d
    -- same computation as summable_outer_d
    have hs' := summable_inner_d T d
    have heq : (fun z : Σ n : ℕ, Σ b : Bool, Fin (kCount T d) => gIndex T ⟨d, z⟩)
        = fun z : Σ n : ℕ, Σ b : Bool, Fin (kCount T d) =>
          W d * (((((z.1 + 1 : ℕ)) : ℝ)⁻¹) ^ 6) := rfl
    rw [heq, hs'.tsum_sigma]
    have hstep : ∀ n : ℕ,
        (∑' z2 : Σ b : Bool, Fin (kCount T d),
          W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6))
        = (2 * (kCount T d : ℝ)) * (W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6)) := by
      intro n
      rw [tsum_bool_fin_const (kCount T d) (W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6))]
    simp_rw [hstep]
    have hmul : (fun n : ℕ => (2 * (kCount T d : ℝ)) * (W d * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6)))
        = fun n : ℕ => ((2 * (kCount T d : ℝ)) * W d) * (((((n + 1 : ℕ)) : ℝ)⁻¹) ^ 6) := by
      funext n; ring
    rw [hmul, tsum_mul_left, tsum_shift6]
  simp_rw [hinner]
  have hfac : (fun d : RType => (2 * (kCount T d : ℝ)) * W d * zeta6R)
      = fun d : RType => (2 * zeta6R) * (W d * (kCount T d : ℝ)) := by
    funext d; ring
  rw [hfac, tsum_mul_left]

end Phi2

namespace Phi2

noncomputable def weightPoint (n : Pt) : ℝ := ((NR n : ℝ)⁻¹) ^ 3

noncomputable def PhiChamberSum (T : ℝ) : ℝ := by
  classical
  exact ∑' n : Pt, if n ∈ ChamberSet T then weightPoint n else 0

lemma PhiChamberSum_eq_tsum_subtype (T : ℝ) :
    PhiChamberSum T = ∑' n : {n : Pt // n ∈ ChamberSet T}, weightPoint n.1 := by
  classical
  unfold PhiChamberSum
  rw [tsum_subtype (ChamberSet T) weightPoint]
  apply tsum_congr
  intro n
  by_cases h : n ∈ ChamberSet T <;> simp [Set.indicator, h]

lemma weightPoint_indexToNF {T : ℝ} (hT : 0 < T) (z : NFIndex T) :
    weightPoint ((nfEquivIndex hT).symm z).1.pt = gIndex T z := by
  rcases z with ⟨d, n, b, f⟩
  -- simplify symm to indexToNF
  have hsymm : (nfEquivIndex hT).symm ⟨d, n, b, f⟩ = indexToNF hT ⟨d, n, b, f⟩ := rfl
  rw [hsymm]
  unfold indexToNF gIndex weightPoint
  dsimp only
  have hv : 1 ≤ n + 1 ∧ IsReducedPhi d.1 := ⟨show 1 ≤ n + 1 by omega, d.2⟩
  have hw := weight_normalForm_pt (nf := ⟨b, n + 1, ((kEquivFin hT d).symm f).1, d.1⟩) hv
  -- hw : ((NR pt)⁻¹)^3 = ((NR d)⁻¹)^3 * ((n+1)⁻¹)^6
  simpa [W] using hw

lemma PhiChamberSum_eq (T : ℝ) (hT : 0 < T) :
    PhiChamberSum T = (2 * zeta6R) * (∑' d : RType, W d * (kCount T d : ℝ)) := by
  classical
  rw [PhiChamberSum_eq_tsum_subtype]
  -- reindex chamber subtype -> NFSubtype
  have h1 : (∑' x : {n : Pt // n ∈ ChamberSet T}, weightPoint x.1)
      = ∑' y : {nf : NormalForm // nf ∈ NFSet T}, weightPoint y.1.pt := by
    have h := (chamberEquivNF T).tsum_eq (fun y : {nf : NormalForm // nf ∈ NFSet T} => weightPoint y.1.pt)
    rw [← h]
    apply tsum_congr
    intro x
    change weightPoint x.1 = weightPoint (chamberToNF T x).1.pt
    rw [chamberToNF_pt T x]
  rw [h1]
  have h2 : (∑' y : {nf : NormalForm // nf ∈ NFSet T}, weightPoint y.1.pt)
      = ∑' z : NFIndex T, weightPoint ((nfEquivIndex hT).symm z).1.pt := by
    have h := (nfEquivIndex hT).tsum_eq
      (fun z : NFIndex T => weightPoint ((nfEquivIndex hT).symm z).1.pt)
    rw [← h]
    apply tsum_congr
    intro y
    simp
  rw [h2]
  simp_rw [weightPoint_indexToNF hT]
  exact tsum_gIndex T

end Phi2

namespace Phi2

lemma kCount_lower {T : ℝ} (hT : 0 < T) (d : RType) :
    Nat.ceil (T / DeltaPhi) ≤ kCount T d + 1 := by
  classical
  let c := Nat.ceil (T / DeltaPhi)
  have hΔ := DeltaPhi_pos
  have hcpos : 0 < c := Nat.ceil_pos.mpr (div_pos hT hΔ)
  have hsub : Finset.range (c - 1) ⊆ kFinset T d := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [mem_kFinset_iff hT d k]
    have hkc : k + 1 ≤ c - 1 := by omega
    have hc_lt : (c : ℝ) < T / DeltaPhi + 1 :=
      Nat.ceil_lt_add_one (le_of_lt (div_pos hT hΔ))
    have hc1 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ c)]
      norm_num
    have hk1le : ((k + 1 : ℕ) : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := by exact_mod_cast hkc
    have hcminus : (c : ℝ) - 1 < T / DeltaPhi := by linarith
    have h1 : ((c : ℝ) - 1) * DeltaPhi < T := (lt_div_iff₀ hΔ).mp hcminus
    have hk1Δ : ((k + 1 : ℕ) : ℝ) * DeltaPhi < T := by
      have : ((k + 1 : ℕ) : ℝ) ≤ (c : ℝ) - 1 := by
        rw [← hc1]; exact hk1le
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right this (le_of_lt hΔ)) h1
    have hrap_le : phiRap d.1 ≤ DeltaPhi := by
      have hN := d.2.1
      have ha := alphaR_pos_of_isReducedPhi d.2
      exact (phiRap_le_DeltaPhi_iff hN ha).mpr d.2.2.2.1
    have hkcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    nlinarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  change c ≤ (kFinset T d).card + 1
  omega

lemma kCount_div_bounds {T : ℝ} (hT : 0 < T) (d : RType) :
    |(kCount T d : ℝ) / T - 1 / DeltaPhi| ≤ 2 / T := by
  have hΔ := DeltaPhi_pos
  let c := Nat.ceil (T / DeltaPhi)
  have hcle : T / DeltaPhi ≤ (c : ℝ) := Nat.le_ceil _
  have hclt : (c : ℝ) < T / DeltaPhi + 1 := Nat.ceil_lt_add_one (le_of_lt (div_pos hT hΔ))
  have hup : (kCount T d : ℝ) ≤ (c : ℝ) + 1 := by
    have := kCount_le T d
    exact_mod_cast this
  have hlow : (c : ℝ) ≤ (kCount T d : ℝ) + 1 := by
    have := kCount_lower hT d
    exact_mod_cast this
  have hTne : T ≠ 0 := ne_of_gt hT
  have hΔne : DeltaPhi ≠ 0 := ne_of_gt hΔ
  have hbound1 : (kCount T d : ℝ) / T - 1 / DeltaPhi ≤ 2 / T := by
    have hdiv : (kCount T d : ℝ) / T ≤ ((c : ℝ) + 1) / T :=
      div_le_div_of_nonneg_right hup (le_of_lt hT)
    have hcT : (c : ℝ) / T ≤ (T / DeltaPhi + 1) / T :=
      div_le_div_of_nonneg_right (le_of_lt hclt) (le_of_lt hT)
    have hsimp : (T / DeltaPhi + 1) / T = 1 / DeltaPhi + 1 / T := by
      field_simp [hTne, hΔne]
    have hcT' : (c : ℝ) / T ≤ 1 / DeltaPhi + 1 / T := by rwa [hsimp] at hcT
    have hplus : ((c : ℝ) + 1) / T = (c : ℝ) / T + 1 / T := by
      field_simp [hTne]
    rw [hplus] at hdiv
    have htwo : (2:ℝ) / T = 1 / T + 1 / T := by ring
    linarith
  have hbound2 : -(2 / T) ≤ (kCount T d : ℝ) / T - 1 / DeltaPhi := by
    have hdiv : ((c : ℝ) - 1) / T ≤ (kCount T d : ℝ) / T := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hT)
      linarith
    have hcT : (T / DeltaPhi - 1) / T ≤ ((c : ℝ) - 1) / T :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hT)
    have hsimp : (T / DeltaPhi - 1) / T = 1 / DeltaPhi - 1 / T := by
      field_simp [hTne, hΔne]
    have hcT' : 1 / DeltaPhi - 1 / T ≤ ((c : ℝ) - 1) / T := by rwa [hsimp] at hcT
    have htwo : -(2 / T) = -(1 / T) - 1 / T := by ring
    have hposT : 0 ≤ 1 / T := by positivity
    linarith
  rw [abs_le]
  exact ⟨hbound2, hbound1⟩

end Phi2

namespace Phi2

noncomputable def Sfunc (T : ℝ) : ℝ :=
  ∑' d : RType, W d * (kCount T d : ℝ)

noncomputable def Rsum : ℝ := ∑' d : RType, W d

lemma summable_W_mul_kCount_div {T : ℝ} (hT : 0 < T) :
    Summable (fun d : RType => W d * ((kCount T d : ℝ) / T)) := by
  classical
  let C : ℝ := ((Nat.ceil (T / DeltaPhi) + 1 : ℕ) : ℝ) / T
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hT)
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_W.mul_left C)
  · intro d
    exact mul_nonneg (W_nonneg d) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hT))
  · intro d
    have hk : (kCount T d : ℝ) / T ≤ C := by
      dsimp [C]
      exact div_le_div_of_nonneg_right (by exact_mod_cast kCount_le T d) (le_of_lt hT)
    calc W d * ((kCount T d : ℝ) / T) ≤ W d * C :=
        mul_le_mul_of_nonneg_left hk (W_nonneg d)
      _ = C * W d := by ring

lemma Sfunc_div_eq_tsum {T : ℝ} (hT : 0 < T) :
    Sfunc T / T = ∑' d : RType, W d * ((kCount T d : ℝ) / T) := by
  unfold Sfunc
  calc (∑' d : RType, W d * (kCount T d : ℝ)) / T
      = (∑' d : RType, W d * (kCount T d : ℝ)) * (1 / T) := by ring
    _ = ∑' d : RType, (W d * (kCount T d : ℝ)) * (1 / T) := by rw [tsum_mul_right]
    _ = ∑' d : RType, W d * ((kCount T d : ℝ) / T) := by
      apply tsum_congr
      intro d
      ring

lemma Rsum_eq_tsum_div_Delta :
    (1 / DeltaPhi) * Rsum = ∑' d : RType, W d * (1 / DeltaPhi) := by
  unfold Rsum W
  rw [mul_comm]
  exact (tsum_mul_right (f := fun d : RType => ((NR d.1 : ℝ)⁻¹) ^ 3)
    (a := 1 / DeltaPhi)).symm

lemma Sfunc_div_sub_eq_tsum {T : ℝ} (hT : 0 < T) :
    Sfunc T / T - (1 / DeltaPhi) * Rsum
      = ∑' d : RType, W d * ((kCount T d : ℝ) / T - 1 / DeltaPhi) := by
  rw [Sfunc_div_eq_tsum hT, Rsum_eq_tsum_div_Delta]
  have hA := summable_W_mul_kCount_div hT
  have hB : Summable (fun d : RType => W d * (1 / DeltaPhi)) := by
    have := summable_W.mul_left (1 / DeltaPhi)
    refine this.congr ?_
    intro d; unfold W; ring
  rw [← hA.tsum_sub hB]
  apply tsum_congr
  intro d
  ring

lemma Sfunc_div_sub_bound {T : ℝ} (hT : 0 < T) :
    |Sfunc T / T - (1 / DeltaPhi) * Rsum| ≤ (2 / T) * Rsum := by
  rw [Sfunc_div_sub_eq_tsum hT]
  have hWsum := summable_W
  have hnorm : Summable (fun d : RType =>
      |W d * ((kCount T d : ℝ) / T - 1 / DeltaPhi)|) := by
    refine Summable.of_nonneg_of_le (fun d => abs_nonneg _) ?_ (hWsum.mul_left (2 / T))
    intro d
    have hW := W_nonneg d
    have hWabs : |W d| = W d := abs_of_nonneg hW
    have hk := kCount_div_bounds hT d
    rw [abs_mul, hWabs]
    calc W d * |(kCount T d : ℝ) / T - 1 / DeltaPhi| ≤ W d * (2 / T) :=
        mul_le_mul_of_nonneg_left hk hW
      _ = (2 / T) * W d := by ring
  have hle1 : |∑' d : RType, W d * ((kCount T d : ℝ) / T - 1 / DeltaPhi)|
      ≤ ∑' d : RType, |W d * ((kCount T d : ℝ) / T - 1 / DeltaPhi)| := by
    have := norm_tsum_le_tsum_norm (E := ℝ)
      (f := fun d : RType => W d * ((kCount T d : ℝ) / T - 1 / DeltaPhi))
      (by simpa [Real.norm_eq_abs] using hnorm)
    simpa [Real.norm_eq_abs] using this
  have hle2 : (∑' d : RType, |W d * ((kCount T d : ℝ) / T - 1 / DeltaPhi)|)
      ≤ ∑' d : RType, (2 / T) * W d := by
    apply Summable.tsum_le_tsum ?_ hnorm (hWsum.mul_left (2 / T))
    intro d
    have hW := W_nonneg d
    have hWabs : |W d| = W d := abs_of_nonneg hW
    have hk := kCount_div_bounds hT d
    rw [abs_mul, hWabs]
    calc W d * |(kCount T d : ℝ) / T - 1 / DeltaPhi| ≤ W d * (2 / T) :=
        mul_le_mul_of_nonneg_left hk hW
      _ = (2 / T) * W d := by ring
  have hle3 : (∑' d : RType, (2 / T) * W d) = (2 / T) * Rsum := by
    unfold Rsum
    rw [tsum_mul_left]
  exact hle1.trans (hle2.trans_eq hle3)

lemma tendsto_Sfunc_div :
    Tendsto (fun T : ℝ => Sfunc T / T) atTop (𝓝 ((1 / DeltaPhi) * Rsum)) := by
  have hzero : Tendsto (fun T : ℝ => Sfunc T / T - (1 / DeltaPhi) * Rsum) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_tend : Tendsto (fun T : ℝ => (2 / T) * Rsum) atTop (𝓝 0) := by
      have h : (fun T : ℝ => (2 / T) * Rsum) = fun T : ℝ => (2 * Rsum) / T := by
        funext T; ring
      rw [h]
      exact Filter.Tendsto.div_atTop tendsto_const_nhds tendsto_id
    refine squeeze_zero_norm' ?_ hbound_tend
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa [Real.norm_eq_abs] using Sfunc_div_sub_bound hT
  have h := hzero.add_const ((1 / DeltaPhi) * Rsum)
  simpa [sub_add_cancel] using h

lemma PhiChamberSum_div_tendsto :
    Tendsto (fun T : ℝ => PhiChamberSum T / T) atTop
      (𝓝 ((2 / DeltaPhi) * zeta6R * Rsum)) := by
  have hconst : Tendsto (fun T : ℝ => (2 * zeta6R) * (Sfunc T / T)) atTop
      (𝓝 ((2 * zeta6R) * ((1 / DeltaPhi) * Rsum))) :=
    tendsto_const_nhds.mul tendsto_Sfunc_div
  have hrewrite : (fun T : ℝ => (2 * zeta6R) * (Sfunc T / T))
      =ᶠ[atTop] fun T : ℝ => PhiChamberSum T / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [PhiChamberSum_eq T hT]
    unfold Sfunc
    ring
  have hlim : (2 * zeta6R) * ((1 / DeltaPhi) * Rsum) = (2 / DeltaPhi) * zeta6R * Rsum := by ring
  rw [hlim] at hconst
  exact hconst.congr' hrewrite

end Phi2

namespace Phi2

lemma normalForm_b_eq_false_of_alphaR_pos {n : Pt} {nf : NormalForm}
    (hv : nf.Valid) (heq : nf.pt = n) (ha : 0 < alphaR n) : nf.b = false := by
  have hred := hv.2
  have hypos : 0 < alphaR ((Mphi^[nf.k]) nf.d) := alphaR_Mphi_iter_pos hred nf.k
  have hmpos : 0 < nf.m := lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hv.1
  have h := congrArg alphaR heq
  unfold NormalForm.pt at h
  rw [← h] at ha
  rw [alphaR_signPt] at ha
  cases hb : nf.b
  · rfl
  · simp only [hb, if_true, alphaR_rayPoint] at ha
    have hmR : (0:ℝ) < (nf.m : ℝ) := by exact_mod_cast hmpos
    nlinarith

theorem thm_phi1_corrected :
    ∀ n : Pt, 0 < NR n → 0 < n.1 → 0 < n.2 →
      ∃! t : ℕ × (ℕ × Pt), 1 ≤ t.1 ∧ IsReducedPhi t.2.2 ∧
        n = rayPoint t.1 ((Mphi^[t.2.1]) t.2.2) := by
  intro n hN hn1 hn2
  classical
  -- n is in the chamber
  have ha : 0 < alphaR n := by
    unfold alphaR
    have h1 : (0:ℝ) < (n.1 : ℝ) := by exact_mod_cast hn1
    have h2 : (0:ℝ) < (n.2 : ℝ) := by exact_mod_cast hn2
    nlinarith [phi_pos]
  have hrap : 0 < phiRap n := (phiRap_pos_iff_of_alphaR_pos hN ha).mpr hn2
  obtain ⟨nf, hnf, hpt⟩ := normalForm_exists hN hrap
  have hb : nf.b = false := normalForm_b_eq_false_of_alphaR_pos hnf hpt ha
  refine ⟨(nf.m, nf.k, nf.d), ⟨hnf.1, hnf.2, ?_⟩, ?_⟩
  · unfold NormalForm.pt at hpt
    rw [hb] at hpt
    simpa [signPt] using hpt.symm
  · rintro ⟨m', k', d'⟩ ⟨hm', hred', heq'⟩
    -- build normal form with b=false
    let nf' : NormalForm := ⟨false, m', k', d'⟩
    have hv' : nf'.Valid := ⟨hm', hred'⟩
    have hpt' : nf'.pt = n := by
      unfold NormalForm.pt nf'
      simpa [signPt] using heq'.symm
    have heqnf : nf' = nf := normalForm_eq_of_valid hN hrap hv' hnf hpt' hpt
    have h1 : nf'.m = nf.m := congrArg (fun x : NormalForm => x.m) heqnf
    have h2 : nf'.k = nf.k := congrArg (fun x : NormalForm => x.k) heqnf
    have h3 : nf'.d = nf.d := congrArg (fun x : NormalForm => x.d) heqnf
    exact Prod.ext h1 (Prod.ext h2 h3)

theorem counterexample_phi1_literal :
    ∃ n : Pt, 0 < NR n ∧ 0 < n.2 ∧
      ¬ ∃ (m k : ℕ) (d : Pt), 1 ≤ m ∧ IsReducedPhi d ∧
        n = rayPoint m ((Mphi^[k]) d) := by
  let n : Pt := (-2, 1)
  refine ⟨n, ?_, by norm_num [n], ?_⟩
  · norm_num [n, NR]
  · rintro ⟨m, k, d, hm, hred, hnd⟩
    have hNRd : 0 < NR d := hred.1
    have hrapd : 0 < phiRap d := phiRap_pos_of_isReducedPhi hred
    have hrapn : 0 < phiRap n := by
      rw [show n = rayPoint m ((Mphi^[k]) d) from hnd, phiRap_rayPoint hm,
        phiRap_Mphi_iter k d hNRd]
      have hk : (0:ℝ) ≤ k * DeltaPhi :=
        mul_nonneg (Nat.cast_nonneg k) (le_of_lt DeltaPhi_pos)
      linarith
    have hneg : phiRap n < 0 := by
      rw [phiRap_eq]
      have hα : alphaR n = -2 + φ := by unfold alphaR n; norm_num
      have hβ : alphaC n = -2 + phiConj := by unfold alphaC n; norm_num
      have hnum : -2 + φ < 0 := by linarith [Real.goldenRatio_lt_two]
      have hden : -2 + phiConj < 0 := by
        rw [phic_eq]; linarith [Real.one_lt_goldenRatio]
      have hratio_pos : 0 < (-2 + φ) / (-2 + phiConj) := div_pos_of_neg_of_neg hnum hden
      have hratio_lt1 : (-2 + φ) / (-2 + phiConj) < 1 := by
        rw [div_lt_one_of_neg hden]
        have hlt : phiConj < φ := by
          rw [phic_eq]; linarith [Real.one_lt_goldenRatio]
        linarith
      have hlog : Real.log ((-2 + φ) / (-2 + phiConj)) < 0 :=
        Real.log_neg hratio_pos hratio_lt1
      rw [hα, hβ]
      linarith
    linarith

end Phi2

namespace Phi2

theorem thm_phi2_conditional
    (hZ : zeta6R * Rsum =
      (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re) :
    Tendsto (fun T : ℝ => PhiChamberSum T / T) atTop (𝓝 aEtaPhi) := by
  have hC : (2 / DeltaPhi) * zeta6R * Rsum = aEtaPhi := by
    unfold aEtaPhi DeltaPhi
    have hre : (2 / (2 * Real.log (φ : ℝ))) * zeta6R * Rsum
        = (2 / (2 * Real.log (φ : ℝ))) * (zeta6R * Rsum) := by ring
    rw [hre, hZ]
    have hlog : Real.log (φ : ℝ) ≠ 0 := ne_of_gt (Real.log_pos Real.one_lt_goldenRatio)
    field_simp [hlog]
  rw [← hC]
  exact PhiChamberSum_div_tendsto

end Phi2
