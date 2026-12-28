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

lemma normalForm_unique {n : Pt} (hN : 0 < NR n) (hrap : 0 < phiRap n)
    {nf : NormalForm} (hv : nf.Valid) (heq : nf.pt = n) : True := by
  trivial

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

open TwistedOpen
open scoped goldenRatio
open Filter
open QuadraticAlgebra
open Phi2

namespace PhiArith

abbrev R := QuadraticAlgebra ℤ 1 1
abbrev K := QuadraticAlgebra ℚ 1 1

/-- The norm `N(z)` of `z = a + b φ` in `ℤ[φ]`, valued in `ℤ`. -/
def N (z : R) : ℤ := QuadraticAlgebra.norm z

/-- The norm on `K = ℚ(φ)`. -/
def NK (z : K) : ℚ := QuadraticAlgebra.norm z

def toR (n : Pt) : R := ⟨n.1, n.2⟩

def toK (z : R) : K := ⟨(z.re : ℚ), (z.im : ℚ)⟩

lemma N_eq_NR (z : R) : N z = NR (z.re, z.im) := by
  unfold N NR
  rw [QuadraticAlgebra.norm_def]
  norm_num
  ring

lemma N_toR (n : Pt) : N (toR n) = NR n := by
  simp [toR, N_eq_NR]

lemma N_def_apply (z : R) : N z = z.re ^ 2 + z.re * z.im - z.im ^ 2 := by
  unfold N
  rw [QuadraticAlgebra.norm_def]
  norm_num
  ring

lemma NK_def_apply (z : K) : NK z = z.re ^ 2 + z.re * z.im - z.im ^ 2 := by
  unfold NK
  rw [QuadraticAlgebra.norm_def]
  norm_num
  ring

lemma rat_no_root (r : ℚ) : r ^ 2 ≠ 1 + r := by
  intro h
  have hR : (r : ℝ) ^ 2 = 1 + (r : ℝ) := by exact_mod_cast h
  have h5 : (2 * (r : ℝ) - 1) ^ 2 = 5 := by nlinarith
  have hsqrt : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : (2 * (r : ℝ) - 1) ^ 2 = (Real.sqrt 5) ^ 2 := by rw [h5, hsqrt]
  have hirr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by norm_num)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · apply hirr
    refine ⟨2 * r - 1, ?_⟩
    push_cast
    linarith
  · apply hirr
    refine ⟨1 - 2 * r, ?_⟩
    push_cast
    linarith

instance instFactRatNoRoot : Fact (∀ r : ℚ, r ^ 2 ≠ 1 + 1 * r) :=
  ⟨fun r => by simpa using rat_no_root r⟩

lemma K_norm_zero_iff (z : K) : NK z = 0 ↔ z = 0 :=
  QuadraticAlgebra.norm_eq_zero_iff_eq_zero

lemma NK_mul (x y : K) : NK (x * y) = NK x * NK y := by
  unfold NK
  exact map_mul _ x y

lemma iota_norm (z : R) : NK (toK z) = ((N z : ℤ) : ℚ) := by
  rw [NK_def_apply, N_def_apply]
  simp only [toK]
  push_cast
  ring

def iota : R →+* K where
  toFun := toK
  map_zero' := by ext <;> simp [toK]
  map_one' := by ext <;> simp [toK]
  map_add' := by intro x y; ext <;> simp [toK]
  map_mul' := by
    intro x y
    ext <;> simp [toK] <;> ring

lemma iota_apply (z : R) : iota z = toK z := rfl

lemma N_eq_zero_iff (z : R) : N z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hK : NK (toK z) = 0 := by
      rw [iota_norm, h]; norm_num
    have hzK : toK z = 0 := (K_norm_zero_iff (toK z)).mp hK
    ext
    · have := congrArg (fun w : K => w.re) hzK
      simpa [toK] using this
    · have := congrArg (fun w : K => w.im) hzK
      simpa [toK] using this
  · intro h; subst h; simp [N]

lemma toK_zero : toK 0 = 0 := rfl

lemma toK_injective : Function.Injective toK := by
  intro x y h
  have hxy : x - y = 0 := by
    apply (N_eq_zero_iff (x - y)).mp
    have h0 : toK (x - y) = 0 := by
      rw [show toK (x - y) = toK x - toK y from by ext <;> simp [toK], h, sub_self]
    have hN : NK (toK (x - y)) = 0 := by rw [h0]; simp [NK]
    rw [iota_norm] at hN
    exact_mod_cast hN
  exact sub_eq_zero.mp hxy

lemma toK_add (x y : R) : toK (x + y) = toK x + toK y := by ext <;> simp [toK]
lemma toK_sub (x y : R) : toK (x - y) = toK x - toK y := by ext <;> simp [toK]
lemma toK_mul (x y : R) : toK (x * y) = toK x * toK y := by
  ext <;> simp [toK] <;> ring
lemma toK_eq_zero_iff (x : R) : toK x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact toK_injective (by simpa [toK_zero] using h)
  · intro h; subst h; exact toK_zero

def normNat (z : R) : ℕ := (N z).natAbs

lemma normNat_pos {z : R} (hz : z ≠ 0) : 0 < normNat z := by
  unfold normNat
  rw [Nat.pos_iff_ne_zero, Int.natAbs_ne_zero]
  exact (N_eq_zero_iff z).not.mpr hz

lemma normNat_mul (x y : R) : normNat (x * y) = normNat x * normNat y := by
  unfold normNat
  rw [show N (x * y) = N x * N y from map_mul _ x y, Int.natAbs_mul]

lemma abs_N_eq_normNat (z : R) : |((N z : ℤ) : ℝ)| = (normNat z : ℝ) := by
  unfold normNat
  rw [← Int.cast_abs]
  norm_num

lemma norm_natAbs_lt_of_abs_lt {x y : ℤ} (h : |(x : ℝ)| < |(y : ℝ)|) :
    x.natAbs < y.natAbs := by
  have hx : |(x : ℝ)| = (x.natAbs : ℝ) := by
    rw [← Int.cast_abs]; simp
  have hy : |(y : ℝ)| = (y.natAbs : ℝ) := by
    rw [← Int.cast_abs]; simp
  rw [hx, hy] at h
  exact_mod_cast h

noncomputable def divQuot (b a : R) : R :=
  if a = 0 then 0 else
    ⟨round (toK b / toK a).re, round (toK b / toK a).im⟩

lemma division_lemma (b a : R) (ha : a ≠ 0) :
    normNat (b - a * divQuot b a) < normNat a := by
  classical
  simp only [divQuot, if_neg ha]
  set z : K := toK b / toK a with hzdef
  set q : R := ⟨round z.re, round z.im⟩
  let w : K := z - toK q
  have hwre : |(w.re : ℝ)| ≤ 1 / 2 := by
    have hQ := abs_sub_round z.re
    have hR : |((z.re - (round z.re : ℚ) : ℚ) : ℝ)| ≤ (1 / 2 : ℝ) := by
      have hcast : ((|z.re - (round z.re : ℚ)| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
        exact_mod_cast hQ
      simpa [Rat.cast_abs] using hcast
    simpa [w, toK, q, sub_eq_add_neg, abs_sub_comm] using hR
  have hwim : |(w.im : ℝ)| ≤ 1 / 2 := by
    have hQ := abs_sub_round z.im
    have hR : |((z.im - (round z.im : ℚ) : ℚ) : ℝ)| ≤ (1 / 2 : ℝ) := by
      have hcast : ((|z.im - (round z.im : ℚ)| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
        exact_mod_cast hQ
      simpa [Rat.cast_abs] using hcast
    simpa [w, toK, q, sub_eq_add_neg, abs_sub_comm] using hR
  have hNw_bound : |((NK w : ℚ) : ℝ)| ≤ 3 / 4 := by
    have hx := abs_le.mp hwre
    have hy := abs_le.mp hwim
    set x : ℝ := (w.re : ℝ)
    set y : ℝ := (w.im : ℝ)
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
    have hxy : |x * y| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h1 : |x ^ 2 + y * x - y ^ 2| ≤ |x ^ 2| + |y * x| + |y ^ 2| := by
      calc |x ^ 2 + y * x - y ^ 2| ≤ |x ^ 2 + y * x| + |y ^ 2| := abs_sub _ _
        _ ≤ |x ^ 2| + |y * x| + |y ^ 2| := by linarith [abs_add_le (x ^ 2) (y * x)]
    have hx2abs : |x ^ 2| = x ^ 2 := abs_of_nonneg (sq_nonneg x)
    have hy2abs : |y ^ 2| = y ^ 2 := abs_of_nonneg (sq_nonneg y)
    have hxyabs : |y * x| = |x * y| := by rw [mul_comm]
    rw [hx2abs, hy2abs, hxyabs] at h1
    have hcast : ((NK w : ℚ) : ℝ) = x ^ 2 + y * x - y ^ 2 := by
      rw [NK_def_apply]
      simp [x, y]
      ring
    rw [hcast]
    linarith
  have hres : toK (b - a * q) = toK a * w := by
    simp only [w, z]
    rw [toK_sub, toK_mul]
    have hane : toK a ≠ 0 := by
      intro h; exact ha ((toK_eq_zero_iff a).mp h)
    field_simp [hane]
  have hresN : ((N (b - a * q) : ℤ) : ℚ) = ((N a : ℤ) : ℚ) * NK w := by
    calc ((N (b - a * q) : ℤ) : ℚ) = NK (toK (b - a * q)) := (iota_norm _).symm
      _ = NK (toK a * w) := by rw [hres]
      _ = NK (toK a) * NK w := NK_mul _ _
      _ = ((N a : ℤ) : ℚ) * NK w := by rw [iota_norm]
  have hNa_pos : (0 : ℝ) < |((N a : ℤ) : ℝ)| := by
    have haN : N a ≠ 0 := (N_eq_zero_iff a).not.mpr ha
    exact abs_pos.mpr (by exact_mod_cast haN)
  have hres_abs : |((N (b - a * q) : ℤ) : ℝ)|
      = |((N a : ℤ) : ℝ)| * |((NK w : ℚ) : ℝ)| := by
    have hcast := congrArg (fun x : ℚ => |(x : ℝ)|) hresN
    simp only [Rat.cast_mul, abs_mul] at hcast
    exact hcast
  have hlt : |((N (b - a * q) : ℤ) : ℝ)| < |((N a : ℤ) : ℝ)| := by
    rw [hres_abs]
    nlinarith
  exact norm_natAbs_lt_of_abs_lt hlt

end PhiArith

namespace PhiArith

noncomputable def eucRem (a b : R) : R := a - b * divQuot a b

lemma eucRem_lt (a b : R) (hb : b ≠ 0) : normNat (eucRem a b) < normNat b :=
  division_lemma a b hb

lemma euc_mul_left_not_lt (a b : R) (hb : b ≠ 0) :
    ¬ normNat (a * b) < normNat a := by
  rw [normNat_mul]
  have hbpos : 0 < normNat b := normNat_pos hb
  have hle : normNat a ≤ normNat a * normNat b := Nat.le_mul_of_pos_right _ hbpos
  exact not_lt.mpr hle

noncomputable instance euclideanDomainR : EuclideanDomain R :=
{ quotient := divQuot
  quotient_zero := by intro a; simp [divQuot]
  remainder := eucRem
  quotient_mul_add_remainder_eq := by
    intro a b
    unfold eucRem
    ring
  r := fun x y => normNat x < normNat y
  r_wellFounded := InvImage.wf normNat wellFounded_lt
  remainder_lt := by intro a b hb; exact eucRem_lt a b hb
  mul_left_not_lt := by intro a b hb; exact euc_mul_left_not_lt a b hb }

example : UniqueFactorizationMonoid R := inferInstance
example : IsPrincipalIdealRing R := inferInstance
example : IsDomain R := inferInstance

end PhiArith


namespace PhiArith

open Phi2

def ptOf (z : R) : Pt := (z.re, z.im)

lemma ptOf_toR (n : Pt) : ptOf (toR n) = n := rfl
lemma toR_ptOf (z : R) : toR (ptOf z) = z := by cases z; rfl
lemma NR_ptOf (z : R) : NR (ptOf z) = N z := (N_eq_NR z).symm

def φR : R := ⟨0, 1⟩
def Munit : R := ⟨1, 1⟩

lemma φR_re : φR.re = 0 := rfl
lemma φR_im : φR.im = 1 := rfl
lemma Munit_re : Munit.re = 1 := rfl
lemma Munit_im : Munit.im = 1 := rfl

lemma N_φR : N φR = -1 := by norm_num [N, φR, QuadraticAlgebra.norm_def]
lemma N_Munit : N Munit = 1 := by norm_num [N, Munit, QuadraticAlgebra.norm_def]

lemma N_neg (z : R) : N (-z) = N z := by simp [N]
lemma N_mul (x y : R) : N (x * y) = N x * N y := map_mul _ x y

lemma isUnit_of_N_eq_one {z : R} (h : N z = 1) : IsUnit z := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  show IsUnit (QuadraticAlgebra.norm z)
  rw [show QuadraticAlgebra.norm z = N z from rfl, h]
  exact isUnit_one

lemma isUnit_of_N_eq_neg_one {z : R} (h : N z = -1) : IsUnit z := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  rw [show QuadraticAlgebra.norm z = N z from rfl, h]
  exact Int.isUnit_iff.mpr (Or.inr rfl)

lemma isUnit_iff_N_abs_eq_one {z : R} : IsUnit z ↔ |N z| = 1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  rw [show QuadraticAlgebra.norm z = N z from rfl]
  rw [Int.isUnit_iff]
  constructor
  · rintro (h | h) <;> simp [h]
  · intro h
    have h' : N z = 1 ∨ N z = -1 := by
      simpa using (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp h
    exact h'

lemma isUnit_φR : IsUnit φR := isUnit_of_N_eq_neg_one N_φR
lemma isUnit_Munit : IsUnit Munit := isUnit_of_N_eq_one N_Munit
lemma isUnit_neg_one : IsUnit (-1 : R) := isUnit_of_N_eq_one (by simp [N])

noncomputable def uφ : Rˣ :=
  Units.mkOfMulEqOne φR ⟨-1, 1⟩ (by ext <;> simp [φR] <;> ring)

noncomputable def uM : Rˣ :=
  Units.mkOfMulEqOne Munit ⟨2, -1⟩ (by ext <;> simp [Munit] <;> ring)

lemma uφ_val : (uφ : R) = φR := rfl
lemma uM_val : (uM : R) = Munit := rfl

lemma toR_Mphi (n : Pt) : toR (Mphi n) = Munit * toR n := by
  ext <;> simp [toR, Mphi, Munit] <;> ring

lemma toR_Mphi_iter (k : ℕ) (n : Pt) : toR ((Mphi^[k]) n) = Munit ^ k * toR n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', toR_Mphi, ih]
      ring

lemma toR_rayPoint (m : ℕ) (d : Pt) : toR (rayPoint m d) = (m : R) * toR d := by
  ext <;> simp [toR, rayPoint] <;> ring

lemma toR_negPt (n : Pt) : toR (negPt n) = -toR n := by
  ext <;> simp [toR, negPt]

lemma toR_signPt (b : Bool) (n : Pt) :
    toR (signPt b n) = (if b then (-1 : R) else 1) * toR n := by
  cases b <;> simp [signPt, toR_negPt]

lemma N_mul_NR (x y : R) : NR (ptOf (x * y)) = N x * N y := by
  rw [NR_ptOf, N_mul]

lemma re_mul_apply (x y : R) : (x * y).re = x.re * y.re + x.im * y.im := by simp
lemma im_mul_apply (x y : R) : (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := by simp

def InD (z : R) : Prop := 0 < z.im ∧ z.im ≤ z.re

lemma N_pos_of_InD {z : R} (hz : InD z) : 0 < N z := by
  rw [N_def_apply]
  have h1 : 0 < z.im := hz.1
  have h2 : z.im ≤ z.re := hz.2
  nlinarith

lemma N_eq_one_of_InD {z : R} (hz : InD z) (hN : N z = 1) : z = Munit := by
  have h1 : 0 < z.im := hz.1
  have h2 : z.im ≤ z.re := hz.2
  have hre : 1 ≤ z.re := by omega
  rw [N_def_apply] at hN
  have him_le : z.im ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have : 2 ≤ z.im := by omega
    have hre2 : z.re ^ 2 ≥ z.im ^ 2 := by nlinarith
    nlinarith
  have him_eq : z.im = 1 := by omega
  have hre_eq : z.re = 1 := by
    rw [him_eq] at hN
    nlinarith
  ext <;> simp [Munit, hre_eq, him_eq]

end PhiArith

namespace PhiArith

noncomputable def embR (z : R) : ℝ := (z.re : ℝ) + φ * (z.im : ℝ)
noncomputable def embC (z : R) : ℝ := (z.re : ℝ) + phiConj * (z.im : ℝ)

lemma embR_mul (x y : R) : embR (x * y) = embR x * embR y := by
  unfold embR
  rw [re_mul_apply, im_mul_apply]
  push_cast
  generalize hφ : (φ:ℝ) = u
  have hx : u^2 = u + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  ring_nf
  rw [hx]
  ring

lemma embC_mul (x y : R) : embC (x * y) = embC x * embC y := by
  unfold embC
  rw [re_mul_apply, im_mul_apply]
  push_cast
  generalize hψ : (phiConj:ℝ) = v
  have hv : v^2 = v + 1 := by
    rw [← hψ, phic_eq]
    generalize hφ : (φ:ℝ) = u
    have hx : u^2 = u + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
    ring_nf
    rw [hx]
    ring
  ring_nf
  rw [hv]
  ring

noncomputable def embRHom : R →+* ℝ where
  toFun := embR
  map_zero' := by simp [embR]
  map_one' := by simp [embR]
  map_add' := by intro x y; simp [embR]; ring
  map_mul' := embR_mul

noncomputable def embCHom : R →+* ℝ where
  toFun := embC
  map_zero' := by simp [embC]
  map_one' := by simp [embC]
  map_add' := by intro x y; simp [embC]; ring
  map_mul' := embC_mul

lemma embR_Munit : embR Munit = φ ^ 2 := by
  unfold embR Munit
  norm_num
  ring

lemma embC_Munit : embC Munit = phiConj ^ 2 := by
  unfold embC Munit
  norm_num
  rw [phic_eq]
  generalize hφ : (φ:ℝ) = u
  have hx : u^2 = u + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  ring_nf
  rw [hx]
  ring

lemma N_eq_embR_mul_embC (z : R) : (N z : ℝ) = embR z * embC z := by
  rw [N_def_apply, embR, embC]
  rw [phic_eq]
  generalize hφ : (φ:ℝ) = u
  have hx : u^2 = u + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  push_cast
  ring_nf
  rw [hx]
  ring

lemma embR_pos_of_InD {z : R} (hz : InD z) : 0 < embR z := by
  unfold embR
  have h1 : (0:ℝ) < (z.im : ℝ) := by exact_mod_cast hz.1
  have h2 : (z.im : ℝ) ≤ (z.re : ℝ) := by exact_mod_cast hz.2
  nlinarith [phi_pos]

lemma embC_pos_of_InD {z : R} (hz : InD z) : 0 < embC z := by
  unfold embC
  have h1 : (0:ℝ) < (z.im : ℝ) := by exact_mod_cast hz.1
  have h2 : (z.im : ℝ) ≤ (z.re : ℝ) := by exact_mod_cast hz.2
  have hlt : phiConj < 0 := Phi2.phic_neg
  -- re + phiConj*im >= im + phiConj*im = (1+phiConj)im >0
  have hcoef : 0 < 1 + phiConj := by
    rw [phic_eq]; linarith [Real.goldenRatio_lt_two]
  nlinarith

lemma phiConj_sq_eq_inv_phi_sq : phiConj ^ 2 = (φ ^ 2)⁻¹ := by
  rw [phic_eq]
  generalize hφ : (φ:ℝ) = u
  have hx : u^2 = u + 1 := by rw [← hφ]; exact Real.goldenRatio_sq
  have hxne : u ≠ 0 := by rw [← hφ]; exact Real.goldenRatio_ne_zero
  field_simp
  have hx1 : u * (1 - u) = -1 := by nlinarith [hx]
  calc u ^ 2 * (1 - u) ^ 2 = (u * (1 - u)) ^ 2 := by ring
    _ = 1 := by rw [hx1]; norm_num

end PhiArith

namespace PhiArith

lemma embR_uM_zpow (k : ℤ) :
    embR (((uM : Rˣ) ^ k : Rˣ) : R) = (φ ^ 2 : ℝ) ^ k := by
  have hmap : (((Units.map embRHom.toMonoidHom (uM ^ k)) : ℝˣ) : ℝ) = embR (((uM ^ k : Rˣ) : R)) := by
    rfl
  rw [← hmap]
  have hval : ((Units.map embRHom.toMonoidHom uM : ℝˣ) : ℝ) = (φ ^ 2 : ℝ) := by
    change embR (uM : R) = φ ^ 2
    rw [uM_val, embR_Munit]
  have hz : Units.map embRHom.toMonoidHom (uM ^ k) = (Units.map embRHom.toMonoidHom uM) ^ k :=
    map_zpow (Units.map embRHom.toMonoidHom) uM k
  rw [hz]
  have := Units.val_zpow_eq_zpow_val (Units.map embRHom.toMonoidHom uM) k
  rw [show (((Units.map embRHom.toMonoidHom uM) ^ k : ℝˣ) : ℝ) = ((Units.map embRHom.toMonoidHom uM : ℝ) ^ k) from this]
  rw [hval]

lemma embC_uM_zpow (k : ℤ) :
    embC (((uM : Rˣ) ^ k : Rˣ) : R) = (phiConj ^ 2 : ℝ) ^ k := by
  have hmap : (((Units.map embCHom.toMonoidHom (uM ^ k)) : ℝˣ) : ℝ) = embC (((uM ^ k : Rˣ) : R)) := by
    rfl
  rw [← hmap]
  have hval : ((Units.map embCHom.toMonoidHom uM : ℝˣ) : ℝ) = (phiConj ^ 2 : ℝ) := by
    change embC (uM : R) = phiConj ^ 2
    rw [uM_val, embC_Munit]
  have hz : Units.map embCHom.toMonoidHom (uM ^ k) = (Units.map embCHom.toMonoidHom uM) ^ k :=
    map_zpow (Units.map embCHom.toMonoidHom) uM k
  rw [hz]
  have := Units.val_zpow_eq_zpow_val (Units.map embCHom.toMonoidHom uM) k
  rw [show (((Units.map embCHom.toMonoidHom uM) ^ k : ℝˣ) : ℝ) = ((Units.map embCHom.toMonoidHom uM : ℝ) ^ k) from this]
  rw [hval]

lemma phi_sq_gt_one : (1 : ℝ) < φ ^ 2 := by
  have h1 := Real.one_lt_goldenRatio
  have h0 := Real.goldenRatio_pos
  nlinarith

lemma phi_sq_sub_inv : φ ^ 2 - (phiConj ^ 2) = Real.sqrt 5 := by
  have h := Real.goldenRatio_sub_goldenConj
  rw [phic_eq]
  have hsum : (φ : ℝ) + (1 - φ) = 1 := by ring
  nlinarith [Real.goldenRatio_add_goldenConj]

lemma unit_totally_positive_eq_Mpow {u : R} (hu : IsUnit u)
    (he : 0 < embR u) (hec : 0 < embC u) :
    ∃ k : ℤ, u = (((uM : Rˣ) ^ k : Rˣ) : R) := by
  classical
  let q : ℝ := φ ^ 2
  have hq : 0 < q := pow_pos Real.goldenRatio_pos 2
  have hq1 : 1 < q := phi_sq_gt_one
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  let c : ℝ := Real.log (embR u) / Real.log q
  let k : ℤ := Int.floor c
  have hkle : (k : ℝ) ≤ c := Int.floor_le c
  have hklt : c < (k : ℝ) + 1 := Int.lt_floor_add_one c
  have hlog_le : (k : ℝ) * Real.log q ≤ Real.log (embR u) := by
    have := mul_le_mul_of_nonneg_right hkle (le_of_lt hlogq)
    dsimp [c] at this
    field_simp [ne_of_gt hlogq] at this
    linarith
  have hlog_lt : Real.log (embR u) < ((k : ℝ) + 1) * Real.log q := by
    have := mul_lt_mul_of_pos_right hklt hlogq
    dsimp [c] at this
    field_simp [ne_of_gt hlogq] at this
    linarith
  -- q^k ≤ embR u < q^(k+1)
  have hqpow_le : q ^ k ≤ embR u := by
    rw [Real.zpow_le_iff_le_log hq he]
    exact hlog_le
  have hqpow_lt : embR u < q ^ (k + 1) := by
    rw [Real.lt_zpow_iff_log_lt he hq]
    simpa [Int.cast_add, Int.cast_one] using hlog_lt
  -- define v = u * uM^{-k}
  let w : Rˣ := (uM : Rˣ) ^ (-k)
  let v : R := u * (w : R)
  have hv_unit : IsUnit v := hu.mul w.isUnit
  have hembR_v : embR v = embR u * q ^ (-k) := by
    unfold v
    rw [embR_mul]
    congr 1
    dsimp [w, q]
    rw [embR_uM_zpow, zpow_neg]
  have hembC_v : embC v = embC u * (phiConj ^ 2 : ℝ) ^ (-k) := by
    unfold v
    rw [embC_mul]
    congr 1
    dsimp [w]
    rw [embC_uM_zpow]
  have hphiConj_sq_pos : 0 < (phiConj ^ 2 : ℝ) := sq_pos_of_ne_zero (Phi2.phic_ne)
  have hembC_v_pos : 0 < embC v := by
    rw [hembC_v]
    exact mul_pos hec (zpow_pos hphiConj_sq_pos _)
  -- compute N v = 1
  have hNv_abs : |N v| = 1 := (isUnit_iff_N_abs_eq_one).mp hv_unit
  have hNv_pos : 0 < N v := by
    have hRv : (0 : ℝ) < (N v : ℝ) := by
      rw [N_eq_embR_mul_embC v]
      exact mul_pos (by
        rw [hembR_v]
        exact mul_pos he (zpow_pos hq _)) hembC_v_pos
    exact_mod_cast hRv
  have hNv : N v = 1 := by
    rw [abs_of_pos hNv_pos] at hNv_abs
    exact hNv_abs
  -- bounds on embR v
  have hqinv : (0:ℝ) < q ^ (-k) := zpow_pos hq _
  have hvR_ge1 : 1 ≤ embR v := by
    rw [hembR_v]
    have := mul_le_mul_of_nonneg_right hqpow_le (le_of_lt hqinv)
    -- q^k * q^{-k} =1
    rw [show q ^ k * q ^ (-k) = 1 from by
      rw [← zpow_add₀ (ne_of_gt hq)]
      norm_num] at this
    simpa using this
  have hvR_lt : embR v < q := by
    rw [hembR_v]
    have := mul_lt_mul_of_pos_right hqpow_lt hqinv
    rw [show q ^ (k + 1) * q ^ (-k) = q from by
      rw [← zpow_add₀ (ne_of_gt hq)]
      have hk1 : k + 1 + -k = 1 := by ring
      rw [hk1]; simp
      ] at this
    simpa using this
  -- embC v = 1 / embR v and bounds
  have hrpos : 0 < embR v := lt_of_lt_of_le zero_lt_one hvR_ge1
  have hembC_eq : embC v = 1 / embR v := by
    have hN := N_eq_embR_mul_embC v
    rw [hNv] at hN
    norm_num at hN
    rw [eq_div_iff (ne_of_gt hrpos)]
    rw [mul_comm]
    linarith
  have hqinv' : 1 / q < embC v := by
    rw [hembC_eq]
    exact one_div_lt_one_div_of_lt hrpos hvR_lt
  have hvC_le1 : embC v ≤ 1 := by
    rw [hembC_eq, div_le_iff₀ hrpos]
    linarith
  -- v = 1 by coordinate bound
  have hv_eq_one : v = 1 := by
    have hcoord : v = ⟨v.re, v.im⟩ := by cases v; rfl
    have hdiff : embR v - embC v = (v.im : ℝ) * Real.sqrt 5 := by
      unfold embR embC
      have hsqrt : Real.sqrt 5 = 2 * φ - 1 := by
        have hφ : φ = (1 + Real.sqrt 5) / 2 := rfl
        linarith
      rw [hsqrt, phic_eq]
      push_cast
      ring
    have hq_sub : q - 1 / q = Real.sqrt 5 := by
      have hqinv : 1 / q = phiConj ^ 2 := by
        dsimp [q]
        rw [phiConj_sq_eq_inv_phi_sq]
        rw [one_div]
      rw [hqinv, phi_sq_sub_inv]
    have him_nonneg : 0 ≤ v.im := by
      by_contra hneg
      push_neg at hneg
      have himR : (v.im : ℝ) < 0 := by exact_mod_cast hneg
      have hsqrtpos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
      have : embR v - embC v < 0 := by nlinarith
      linarith
    have him_lt1 : v.im < 1 := by
      have hltR : (v.im : ℝ) < 1 := by
        have hdiff_lt : embR v - embC v < Real.sqrt 5 := by
          have := sub_lt_sub hvR_lt hqinv'
          rwa [hq_sub] at this
        have hsqrtpos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
        nlinarith
      exact_mod_cast hltR
    have him_eq0 : v.im = 0 := by omega
    have hre_eq : v.re = 1 := by
      have hembR_eq : embR v = (v.re : ℝ) := by
        unfold embR; rw [him_eq0]; norm_num
      have hembC_eq' : embC v = (v.re : ℝ) := by
        unfold embC; rw [him_eq0]; norm_num
      rw [hembR_eq] at hvR_ge1
      have hre_ge1 : (1:ℤ) ≤ v.re := by exact_mod_cast hvR_ge1
      have hre_le1 : v.re ≤ 1 := by
        have : (v.re : ℝ) ≤ 1 := by rw [← hembC_eq']; exact hvC_le1
        exact_mod_cast this
      omega
    ext <;> simp [him_eq0, hre_eq]
  -- conclude u = (uM^k)
  refine ⟨k, ?_⟩
  have h := congrArg (fun x : R => x * ((w⁻¹ : Rˣ) : R)) hv_eq_one
  have hu_eq : u = ((w⁻¹ : Rˣ) : R) := by
    simpa [v, mul_assoc] using h
  rw [hu_eq]
  have hwinv : w⁻¹ = (uM : Rˣ) ^ k := by
    dsimp [w]
    rw [← zpow_neg]
    congr 1
    ring
  rw [hwinv]

end PhiArith

namespace PhiArith

lemma toR_normalForm_pt (nf : NormalForm) :
    toR nf.pt = (if nf.b then (-1 : R) else 1) * (nf.m : R) * Munit ^ nf.k * toR nf.d := by
  unfold NormalForm.pt
  rw [toR_signPt, toR_rayPoint, toR_Mphi_iter]
  ring

lemma natCast_R_re (m : ℕ) : ((m : R)).re = (m : ℤ) := rfl
lemma natCast_R_im (m : ℕ) : ((m : R)).im = 0 := rfl

lemma InD_scalar_mul {d : Pt} (hd : IsReducedPhi d) {m : ℕ} (hm : 1 ≤ m) :
    InD ((m : R) * toR d) := by
  unfold InD
  rw [re_mul_apply, im_mul_apply]
  simp only [toR, natCast_R_re, natCast_R_im, zero_mul, add_zero, zero_add]
  constructor
  · have h1 : 0 < d.2 := hd.2.1
    have hmpos : (0:ℤ) < (m:ℤ) := by exact_mod_cast (show 0 < m by omega)
    exact mul_pos hmpos h1
  · have h1 : d.2 ≤ d.1 := hd.2.2.1
    have hmnn : (0:ℤ) ≤ (m:ℤ) := by exact_mod_cast Nat.zero_le m
    exact mul_le_mul_of_nonneg_left h1 hmnn

lemma associated_normalForm_d {n : Pt} {nf : NormalForm} (hv : nf.Valid) (hpt : nf.pt = n) :
    Associated (toR n) ((nf.m : R) * toR nf.d) := by
  classical
  let u0 : R := (if nf.b then (-1 : R) else 1) * Munit ^ nf.k
  have hu0 : IsUnit u0 := by
    dsimp [u0]
    apply IsUnit.mul
    · split_ifs
      · exact isUnit_neg_one
      · exact isUnit_one
    · exact isUnit_Munit.pow nf.k
  have hx : toR n = ((nf.m : R) * toR nf.d) * u0 := by
    rw [← hpt, toR_normalForm_pt]
    dsimp [u0]
    ring
  let uu : Rˣ := hu0.unit
  refine ⟨uu⁻¹, ?_⟩
  have hcancel : u0 * ((uu⁻¹ : Rˣ) : R) = 1 := by
    have huval : (uu : R) = u0 := IsUnit.unit_spec hu0
    calc u0 * ((uu⁻¹ : Rˣ) : R) = (uu : R) * ((uu⁻¹ : Rˣ) : R) := by rw [huval]
      _ = 1 := by simp
  calc toR n * ((uu⁻¹ : Rˣ) : R) = ((nf.m : R) * toR nf.d * u0) * ((uu⁻¹ : Rˣ) : R) := by rw [hx]
    _ = ((nf.m : R) * toR nf.d) * (u0 * ((uu⁻¹ : Rˣ) : R)) := by ring
    _ = ((nf.m : R) * toR nf.d) * 1 := by rw [hcancel]
    _ = (nf.m : R) * toR nf.d := by rw [mul_one]

lemma exists_nat_wrap_nonpos (r : ℝ) (hr : r ≤ 0) :
    ∃ j : ℕ, 0 < r + j * DeltaPhi ∧ r + j * DeltaPhi ≤ DeltaPhi := by
  have hΔ : 0 < DeltaPhi := Phi2.DeltaPhi_pos
  let c : ℝ := (-r) / DeltaPhi
  have hc : 0 ≤ c := div_nonneg (by linarith) (le_of_lt hΔ)
  let j : ℕ := Nat.floor c + 1
  have hfloor_le : (Nat.floor c : ℝ) ≤ c := Nat.floor_le hc
  have hfloor_lt : c < (Nat.floor c : ℝ) + 1 := Nat.lt_floor_add_one c
  have hjpos : (0:ℝ) < (j : ℝ) := by dsimp [j]; push_cast; linarith
  refine ⟨j, ?_, ?_⟩
  · have hlt : -r < (j : ℝ) * DeltaPhi := by
      have h2 : (-r) / DeltaPhi < (Nat.floor c : ℝ) + 1 := hfloor_lt
      have h3 := (div_lt_iff₀ hΔ).mp h2
      dsimp [j]
      push_cast
      linarith
    linarith
  · have hjle : (j : ℝ) * DeltaPhi ≤ -r + DeltaPhi := by
      have h2 : (Nat.floor c : ℝ) ≤ (-r) / DeltaPhi := hfloor_le
      have h3 := (le_div_iff₀ hΔ).mp h2
      dsimp [j]
      push_cast
      linarith
    linarith

lemma associated_of_mul_unit {a b : R} (u : Rˣ) (h : a * (u : R) = b) : Associated a b :=
  ⟨u, h⟩

end PhiArith

namespace PhiArith

lemma alphaR_ptOf (z : R) : alphaR (ptOf z) = embR z := rfl
lemma alphaC_ptOf (z : R) : alphaC (ptOf z) = embC z := rfl

noncomputable def rapR (z : R) : ℝ := Real.log (embR z / embC z) / 2

lemma rapR_eq_phiRap (z : R) : rapR z = phiRap (ptOf z) := rfl

lemma rapR_bounds {d : R} (hd : InD d) :
    0 < rapR d ∧ rapR d ≤ DeltaPhi := by
  rw [rapR_eq_phiRap]
  have hN : 0 < NR (ptOf d) := by rw [NR_ptOf]; exact N_pos_of_InD hd
  have ha : 0 < alphaR (ptOf d) := by rw [alphaR_ptOf]; exact embR_pos_of_InD hd
  constructor
  · rw [phiRap_pos_iff_of_alphaR_pos hN ha]
    exact hd.1
  · rw [phiRap_le_DeltaPhi_iff hN ha]
    exact hd.2

lemma rapR_mul_uM_zpow {d : R} (hd : InD d) (k : ℤ) :
    rapR (d * (((uM : Rˣ) ^ k : Rˣ) : R)) = rapR d + k * DeltaPhi := by
  unfold rapR
  have hdR : 0 < embR d := embR_pos_of_InD hd
  have hdC : 0 < embC d := embC_pos_of_InD hd
  have hphi : 0 < (φ : ℝ) := Phi2.phi_pos
  have hphi2 : 0 < (φ ^ 2 : ℝ) := pow_pos hphi 2
  have hphiC2 : 0 < (phiConj ^ 2 : ℝ) := sq_pos_of_ne_zero Phi2.phic_ne
  rw [embR_mul, embC_mul, embR_uM_zpow, embC_uM_zpow]
  have hnum : 0 < embR d * (φ ^ 2 : ℝ) ^ k := mul_pos hdR (zpow_pos hphi2 k)
  have hden : 0 < embC d * (phiConj ^ 2 : ℝ) ^ k := mul_pos hdC (zpow_pos hphiC2 k)
  rw [Real.log_div (ne_of_gt hnum) (ne_of_gt hden)]
  have hlogC : Real.log (phiConj ^ 2 : ℝ) = - Real.log (φ ^ 2 : ℝ) := by
    rw [phiConj_sq_eq_inv_phi_sq, Real.log_inv]
  have hlogphi2 : Real.log (φ ^ 2 : ℝ) = 2 * Real.log φ := by
    rw [Real.log_pow]; norm_num
  rw [Real.log_mul (ne_of_gt hdR) (ne_of_gt (zpow_pos hphi2 k)),
      Real.log_mul (ne_of_gt hdC) (ne_of_gt (zpow_pos hphiC2 k)),
      Real.log_zpow, Real.log_zpow, hlogC]
  unfold DeltaPhi
  rw [hlogphi2]
  rw [Real.log_div (ne_of_gt hdR) (ne_of_gt hdC)]
  ring

lemma exists_assoc_InD_of_N_pos {z : R} (hz : z ≠ 0) (hN : 0 < N z) :
    ∃ d : R, InD d ∧ Associated z d := by
  classical
  let n := ptOf z
  have hNRn : 0 < NR n := by rw [show NR n = N z from NR_ptOf z]; exact hN
  by_cases hrap : 0 < phiRap n
  · obtain ⟨nf, hv, hpt⟩ := normalForm_exists hNRn hrap
    have hznt : toR n = z := toR_ptOf z
    have hassoc_nf : Associated (toR n) ((nf.m : R) * toR nf.d) :=
      associated_normalForm_d hv hpt
    exact ⟨_, InD_scalar_mul hv.2 hv.1, by simpa [hznt] using hassoc_nf⟩
  · have hrle : phiRap n ≤ 0 := le_of_not_gt hrap
    obtain ⟨j, hj1, hj2⟩ := exists_nat_wrap_nonpos (phiRap n) hrle
    let y := (Mphi^[j]) n
    have hNRy : 0 < NR y := by
      dsimp [y]; rw [NR_Mphi_iter]; exact hNRn
    have hrapy : 0 < phiRap y := by
      dsimp [y]; rw [phiRap_Mphi_iter j n hNRn]; exact hj1
    obtain ⟨nf, hv, hpt⟩ := normalForm_exists hNRy hrapy
    have hz_y : Associated z (toR y) := by
      refine ⟨(uM : Rˣ) ^ j, ?_⟩
      have hval : ((((uM : Rˣ) ^ j : Rˣ) : R)) = Munit ^ j := by
        simp [uM_val]
      rw [hval]
      have hty : toR y = Munit ^ j * toR n := by
        dsimp [y]; exact toR_Mphi_iter j n
      rw [hty, toR_ptOf z]
      ring
    have hy_d : Associated (toR y) ((nf.m : R) * toR nf.d) :=
      associated_normalForm_d hv hpt
    exact ⟨_, InD_scalar_mul hv.2 hv.1, hz_y.trans hy_d⟩

lemma exists_assoc_InD {z : R} (hz : z ≠ 0) : ∃ d : R, InD d ∧ Associated z d := by
  have hNne : N z ≠ 0 := (N_eq_zero_iff z).not.mpr hz
  rcases lt_or_gt_of_ne hNne with hneg | hpos
  · have hNpos : 0 < N (z * φR) := by
      rw [N_mul, N_φR]; nlinarith
    have hz' : z * φR ≠ 0 := by
      intro h0
      rw [h0] at hNpos
      simp [N] at hNpos
    obtain ⟨d, hd, hassoc⟩ := exists_assoc_InD_of_N_pos hz' hNpos
    have hzz' : Associated z (z * φR) := ⟨uφ, by rw [uφ_val]⟩
    exact ⟨d, hd, hzz'.trans hassoc⟩
  · exact exists_assoc_InD_of_N_pos hz hpos

lemma assoc_InD_eq {d e : R} (hd : InD d) (he : InD e) (h : Associated d e) : d = e := by
  rcases h with ⟨u, hu⟩
  have hu_unit : IsUnit (u : R) := u.isUnit
  have hdR : 0 < embR d := embR_pos_of_InD hd
  have hdC : 0 < embC d := embC_pos_of_InD hd
  have heR : 0 < embR e := embR_pos_of_InD he
  have heC : 0 < embC e := embC_pos_of_InD he
  have huR : 0 < embR (u : R) := by
    have hEq : embR e = embR d * embR (u : R) := by rw [← hu, embR_mul]
    rw [hEq] at heR
    exact pos_of_mul_pos_right heR (le_of_lt hdR)
  have huC : 0 < embC (u : R) := by
    have hEq : embC e = embC d * embC (u : R) := by rw [← hu, embC_mul]
    rw [hEq] at heC
    exact pos_of_mul_pos_right heC (le_of_lt hdC)
  obtain ⟨k, hk⟩ := unit_totally_positive_eq_Mpow hu_unit huR huC
  -- e = d * uM^k
  have he_eq : e = d * (((uM : Rˣ) ^ k : Rˣ) : R) := by
    rw [← hu, hk]
  have hrapd := rapR_bounds hd
  have hrape := rapR_bounds he
  have hrabe : rapR e = rapR d + k * DeltaPhi := by
    rw [he_eq]
    exact rapR_mul_uM_zpow hd k
  have hk_zero : k = 0 := by
    have hΔ : 0 < DeltaPhi := Phi2.DeltaPhi_pos
    have h1 : rapR e - rapR d = k * DeltaPhi := by linarith
    have h2 : |rapR e - rapR d| < DeltaPhi := by
      rw [abs_lt]; constructor <;> linarith
    rw [h1, abs_mul, abs_of_pos hΔ] at h2
    have hkabs : |(k:ℝ)| < 1 := by nlinarith
    have hklt : (k:ℝ) < 1 := (abs_lt.mp hkabs).2
    have hkgt : -(1:ℝ) < k := (abs_lt.mp hkabs).1
    have hkltZ : k < 1 := by exact_mod_cast hklt
    have hkgtZ : -1 < k := by exact_mod_cast hkgt
    omega
  subst hk_zero
  rw [he_eq]
  simp

end PhiArith

namespace PhiArith

lemma N_natCast_R (m : ℕ) : N (m : R) = (m : ℤ) ^ 2 := by
  rw [N_def_apply, natCast_R_re, natCast_R_im]
  ring

lemma z_dvd_natAbs_N (z : R) : z ∣ ((N z).natAbs : R) := by
  have hstar : z * star z = (N z : R) := by
    have h := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
    simpa [N] using h.symm
  rcases le_or_gt 0 (N z) with hnonneg | hneg
  · have hnat : ((N z).natAbs : ℤ) = N z := Int.natAbs_of_nonneg hnonneg
    have hcast : ((N z).natAbs : R) = (N z : R) := by
      rw [← hnat]
      exact (Int.cast_natCast _).symm
    rw [hcast, ← hstar]
    exact ⟨star z, by ring⟩
  · have hnat : ((N z).natAbs : ℤ) = - N z := by
      have h1 : ((N z).natAbs : ℤ) = ((-N z).natAbs : ℤ) := by
        rw [← Int.natAbs_neg (N z)]
      rw [h1]
      exact Int.natAbs_of_nonneg (by linarith)
    have hcast : ((N z).natAbs : R) = -(N z : R) := by
      rw [show ((N z).natAbs : R) = (((N z).natAbs : ℤ) : R) from (Int.cast_natCast _).symm]
      rw [hnat]
      simp
    rw [hcast, ← hstar]
    exact ⟨-star z, by rw [mul_neg]⟩

lemma exists_prime_of_prime_dvd_natCast {z : R} (hz : Prime z) {m : ℕ} (hm : m ≠ 0)
    (hdvd : z ∣ (m : R)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ z ∣ (q : R) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hprime : Nat.Prime m
    · exact ⟨m, hprime, dvd_refl m, hdvd⟩
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hm1 : m ≠ 1 := by
        intro h1
        rw [h1] at hdvd
        have hzu : IsUnit z := isUnit_iff_dvd_one.mpr (by simpa using hdvd)
        exact hz.not_isUnit hzu
      have hm2 : 2 ≤ m := by omega
      obtain ⟨d, hdvd_m, hd1, hdm⟩ := (Nat.not_prime_iff_exists_dvd_ne hm2).mp hprime
      have hdne : d ≠ 0 := by
        intro h0; subst h0; simp at hdvd_m; omega
      have hdpos : 0 < d := by omega
      have hdge2 : 2 ≤ d := by omega
      let b := m / d
      have hbpos : 0 < b := Nat.div_pos (Nat.le_of_dvd hmpos hdvd_m) hdpos
      have hmul : d * b = m := Nat.mul_div_cancel' hdvd_m
      have hdlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hmpos hdvd_m) hdm
      have hblt : b < m := by
        have hd2 : 1 < d := by omega
        have hb_lt_db : b < d * b := by
          calc b = 1 * b := by ring
            _ < d * b := Nat.mul_lt_mul_of_pos_right hd2 hbpos
        rwa [hmul] at hb_lt_db
      have hcast : (m : R) = (d : R) * (b : R) := by
        rw [← hmul]
        push_cast
        ring
      rw [hcast] at hdvd
      rcases hz.dvd_or_dvd hdvd with h | h
      · rcases ih d hdlt (by omega) h with ⟨q, hq, hqd, hzq⟩
        exact ⟨q, hq, dvd_trans hqd hdvd_m, hzq⟩
      · have hbm : b ∣ m := ⟨d, by rw [mul_comm, hmul]⟩
        rcases ih b hblt (by omega) h with ⟨q, hq, hqb, hzq⟩
        exact ⟨q, hq, dvd_trans hqb hbm, hzq⟩

lemma irreducible_norm_prime_or_sq {π : R} (hπ : Irreducible π) :
    ∃ q : ℕ, q.Prime ∧ ((N π).natAbs = q ∨ (N π).natAbs = q ^ 2) := by
  have hπne : π ≠ 0 := hπ.ne_zero
  have hNne : N π ≠ 0 := (N_eq_zero_iff π).not.mpr hπne
  have hmne : (N π).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]; exact hNne
  have hm1 : (N π).natAbs ≠ 1 := by
    intro h1
    have habs : |N π| = 1 := by
      rw [Int.abs_eq_natAbs, h1]; norm_num
    exact hπ.not_isUnit (isUnit_iff_N_abs_eq_one.mpr habs)
  have hprime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
  have hdvd : π ∣ (((N π).natAbs : ℕ) : R) := z_dvd_natAbs_N π
  obtain ⟨q, hqprime, hqdiv, hqvdvd⟩ :=
    exists_prime_of_prime_dvd_natCast hprime hmne hdvd
  have hqpos : 0 < q := hqprime.pos
  rcases hqvdvd with ⟨β, hβ⟩
  have hNq : N (q : R) = (q : ℤ)^2 := N_natCast_R q
  have hNprod : (q : ℤ)^2 = N π * N β := by
    rw [← hNq, hβ, N_mul]
  have hmulNat : (N π).natAbs * (N β).natAbs = q ^ 2 := by
    have h := congrArg Int.natAbs hNprod
    have hq2 : (q : ℤ)^2 = ((q ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hq2, Int.natAbs_natCast, Int.natAbs_mul] at h
    exact h.symm
  have hdiv : (N π).natAbs ∣ q ^ 2 := ⟨(N β).natAbs, hmulNat.symm⟩
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hqprime).mp hdiv
  have hkpos : k ≠ 0 := by
    intro hk0
    rw [hk0] at hk_eq
    simp at hk_eq
    exact hm1 hk_eq
  have hk1 : k = 1 ∨ k = 2 := by omega
  rcases hk1 with h1 | h2
  · exact ⟨q, hqprime, Or.inl (by simpa [h1] using hk_eq)⟩
  · exact ⟨q, hqprime, Or.inr (by simpa [h2] using hk_eq)⟩

end PhiArith

namespace PhiArith

noncomputable def evalR (p : ℕ) (r : ZMod p) (hr : r ^ 2 = 1 + r) : R →+* ZMod p where
  toFun z := (z.re : ZMod p) + (z.im : ZMod p) * r
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intro x y; simp; ring
  map_mul' := by
    intro x y
    simp only [re_mul_apply, im_mul_apply, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      map_add, map_mul]
    ring_nf
    rw [hr]
    ring

lemma evalR_apply (p : ℕ) (r : ZMod p) (hr : r ^ 2 = 1 + r) (z : R) :
    evalR p r hr z = (z.re : ZMod p) + (z.im : ZMod p) * r := rfl

instance factPrime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma exists_root_iff_isSquare_five {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ r : ZMod p, r ^ 2 = 1 + r) ↔ IsSquare (5 : ZMod p) := by
  have hp' : p.Prime := hp.out
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨2 * r - 1, ?_⟩
    have h : r ^ 2 - r = 1 := by rw [hr]; ring
    rw [show (2 * r - 1) * (2 * r - 1) = 4 * (r ^ 2 - r) + 1 by ring, h]
    norm_num
  · rintro ⟨s, hs⟩
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hp2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hp2dvd with h | h
      · rw [h] at hp'; exact Nat.not_prime_one hp'
      · exact hp2 h
    refine ⟨(1 + s) * (2 : ZMod p)⁻¹, ?_⟩
    have hs' : s ^ 2 = 5 := by rw [sq]; exact hs.symm
    field_simp [h2ne]
    ring_nf
    rw [hs']
    ring

lemma legendreSym_five_eq_chi5 (n : ℕ) : legendreSym 5 (n : ℤ) = chi5 n := by
  rw [legendreSym.mod, ← Int.natCast_emod]
  have hn : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 5 <;> simp [chi5, h] <;> decide

lemma chi5_eq_one_or_neg_one_of_not_dvd {n : ℕ} (hn : ¬ 5 ∣ n) :
    chi5 n = 1 ∨ chi5 n = -1 := by
  have hmod : n % 5 ≠ 0 := by
    intro h0; exact hn (Nat.dvd_of_mod_eq_zero h0)
  have hlt : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 5 <;> simp [chi5, h] at hmod ⊢

lemma chi5_eq_one_iff_five_square {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    chi5 p = 1 ↔ IsSquare (5 : ZMod p) := by
  have hp' : p.Prime := hp.out
  have h5ne : ((5 : ℤ) : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : (p : ℤ) ∣ 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd 5 p).mp hzero
    have hdvdN : p ∣ 5 := by exact_mod_cast hdvd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvdN with h | h
    · rw [h] at hp'; exact Nat.not_prime_one hp'
    · exact hp5 h
  have hrec : legendreSym p (5 : ℤ) = legendreSym 5 (p : ℤ) :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  rw [show (5 : ZMod p) = ((5 : ℤ) : ZMod p) by norm_num]
  rw [← legendreSym.eq_one_iff p (a := (5 : ℤ)) h5ne, hrec, legendreSym_five_eq_chi5]

end PhiArith

namespace PhiArith

lemma normNat_natCast_R (m : ℕ) : normNat (m : R) = m ^ 2 := by
  unfold normNat
  rw [N_natCast_R]
  rw [Int.natAbs_pow, Int.natAbs_natCast]

lemma exists_norm_prime_of_root {p : ℕ} [hp : Fact p.Prime] {r : ZMod p}
    (hr : r ^ 2 = 1 + r) :
    ∃ g : R, Irreducible g ∧ |N g| = (p : ℤ) ∧ evalR p r hr g = 0 ∧
      ∀ x : R, evalR p r hr x = 0 → g ∣ x := by
  classical
  have hp' : p.Prime := hp.out
  let ev := evalR p r hr
  have hev_p : ev (p : R) = 0 := by
    simp [ev, evalR]
  have hp_ne : (p : R) ≠ 0 := by
    intro h0
    have hN0 : N (p : R) = 0 := by rw [h0]; simp [N]
    rw [N_natCast_R] at hN0
    have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp'.ne_zero
    have hmul0 : (p : ℤ) * (p : ℤ) = 0 := by simpa [sq] using hN0
    rcases mul_eq_zero.mp hmul0 with h | h
    · exact hpZ h
    · exact hpZ h
  let Mset : Set ℕ := {n | ∃ x : R, ev x = 0 ∧ x ≠ 0 ∧ normNat x = n}
  have hMne : Mset.Nonempty := ⟨normNat (p : R), (p : R), hev_p, hp_ne, rfl⟩
  let m := Nat.find hMne
  obtain ⟨g, hg_ev, hg_ne, hg_norm⟩ := Nat.find_spec hMne
  change normNat g = m at hg_norm
  have hmin : ∀ x : R, ev x = 0 → x ≠ 0 → m ≤ normNat x := by
    intro x hx hxne
    exact Nat.find_min' hMne ⟨x, hx, hxne, rfl⟩
  have hdvd : ∀ x : R, ev x = 0 → g ∣ x := by
    intro x hx
    let r0 : R := x - g * divQuot x g
    have hr0_ev : ev r0 = 0 := by
      dsimp [r0]
      simp [hx, hg_ev]
    have hr0_lt : normNat r0 < normNat g := division_lemma x g hg_ne
    have hr0_zero : r0 = 0 := by
      by_contra hne
      have hle := hmin r0 hr0_ev hne
      rw [hg_norm] at hr0_lt
      linarith
    refine ⟨divQuot x g, ?_⟩
    dsimp [r0] at hr0_zero
    exact sub_eq_zero.mp hr0_zero
  obtain ⟨h, hgh⟩ := hdvd (p : R) hev_p
  have hNp : N (p : R) = (p : ℤ)^2 := N_natCast_R p
  have hNgh : N (p : R) = N g * N h := by rw [hgh, N_mul]
  have hgNabs : (N g).natAbs = m := by
    simpa [normNat] using hg_norm
  have hmlt : m * normNat h = p ^ 2 := by
    have h := congrArg Int.natAbs hNgh
    rw [hNp] at h
    rw [show (p : ℤ)^2 = ((p ^ 2 : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast, Int.natAbs_mul] at h
    rw [hgNabs] at h
    exact h.symm
  have hm_dvd : m ∣ p ^ 2 := ⟨normNat h, hmlt.symm⟩
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    have hNabs : (N g).natAbs = 1 := by
      have := hg_norm
      unfold normNat at this
      rw [this, hm1]
    have hgu : IsUnit g := by
      rw [isUnit_iff_N_abs_eq_one]
      rw [Int.abs_eq_natAbs, hNabs]
      norm_num
    have hgu_ev : IsUnit (ev g) := hgu.map ev
    rw [hg_ev] at hgu_ev
    exact not_isUnit_zero hgu_ev
  have hm_ne_p2 : m ≠ p ^ 2 := by
    intro hmp2
    have hnorm_h : normNat h = 1 := by
      have hp2pos : 0 < p ^ 2 := pow_pos hp'.pos 2
      rw [hmp2] at hmlt
      have h' : p ^ 2 * normNat h = p ^ 2 * 1 := by rw [hmlt, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hp2pos h'
    have hhu : IsUnit h := by
      rw [isUnit_iff_N_abs_eq_one]
      have hNabs : (N h).natAbs = 1 := by
        unfold normNat at hnorm_h
        exact hnorm_h
      rw [Int.abs_eq_natAbs, hNabs]
      norm_num
    have hassoc : Associated g (p : R) := by
      refine ⟨hhu.unit, ?_⟩
      rw [IsUnit.unit_spec hhu]
      exact hgh.symm
    obtain ⟨A, hA⟩ := ZMod.intCast_surjective (-r)
    let z0 : R := ⟨A, 1⟩
    have hz0_ev : ev z0 = 0 := by
      simp [ev, evalR, z0]
      rw [hA]
      simp
    have hg_dvd_z0 : g ∣ z0 := hdvd z0 hz0_ev
    have hp_dvd_z0 : (p : R) ∣ z0 := by
      rcases hassoc.symm with ⟨u, hu⟩
      rcases hg_dvd_z0 with ⟨c, hc⟩
      refine ⟨(u : R) * c, ?_⟩
      rw [hc, ← hu, mul_assoc]
    rcases hp_dvd_z0 with ⟨q, hq⟩
    have hqim : (1 : ℤ) = (p : ℤ) * q.im := by
      have := congrArg QuadraticAlgebra.im hq
      change (1 : ℤ) = ((p : R) * q).im at this
      rw [im_mul_apply, natCast_R_re, natCast_R_im] at this
      simpa using this
    have hunit : IsUnit (p : ℤ) := by
      rw [isUnit_iff_exists_inv]
      exact ⟨q.im, hqim.symm⟩
    rcases Int.isUnit_iff.mp hunit with hp1 | hp1
    · have := hp'.two_le; omega
    · have := hp'.two_le; omega
  have hm_eq : m = p := by
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp').mp hm_dvd
    interval_cases k
    · exact (hm_ne1 (by simpa using hk_eq)).elim
    · simpa using hk_eq
    · exact (hm_ne_p2 (by simpa using hk_eq)).elim
  have hg_abs : |N g| = (p : ℤ) := by
    have hNabs : (N g).natAbs = p := by rw [hgNabs, hm_eq]
    rw [Int.abs_eq_natAbs, hNabs]
  refine ⟨g, ?_, hg_abs, hg_ev, hdvd⟩
  constructor
  · intro hu
    have habs := isUnit_iff_N_abs_eq_one.mp hu
    rw [hg_abs] at habs
    have : p = 1 := by exact_mod_cast habs
    exact hp'.ne_one this
  · intro a b hab
    have hN : N g = N a * N b := by rw [hab, N_mul]
    have hNabs : (N a).natAbs * (N b).natAbs = p := by
      have := congrArg Int.natAbs hN
      rw [Int.natAbs_mul, hgNabs, hm_eq] at this
      exact this.symm
    have hdiv : (N a).natAbs ∣ p := ⟨(N b).natAbs, hNabs.symm⟩
    rcases hp'.eq_one_or_self_of_dvd _ hdiv with ha1 | hap
    · left
      rw [isUnit_iff_N_abs_eq_one]
      have : |N a| = 1 := by rw [Int.abs_eq_natAbs, ha1]; norm_num
      exact this
    · right
      rw [isUnit_iff_N_abs_eq_one]
      have hb1 : (N b).natAbs = 1 := by
        rw [hap] at hNabs
        have h' : p * (N b).natAbs = p * 1 := by rw [hNabs, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hp'.pos h'
      have : |N b| = 1 := by rw [Int.abs_eq_natAbs, hb1]; norm_num
      exact this

end PhiArith

namespace PhiArith

noncomputable def repD (z : R) : R :=
  if hz : z = 0 then 0 else Classical.choose (exists_assoc_InD hz)

lemma repD_InD {z : R} (hz : z ≠ 0) : InD (repD z) := by
  unfold repD
  rw [dif_neg hz]
  exact (Classical.choose_spec (exists_assoc_InD hz)).1

lemma repD_assoc {z : R} (hz : z ≠ 0) : Associated z (repD z) := by
  unfold repD
  rw [dif_neg hz]
  exact (Classical.choose_spec (exists_assoc_InD hz)).2

lemma repD_eq_of_InD {z : R} (hz : InD z) : repD z = z := by
  by_cases h0 : z = 0
  · subst h0; simp [repD]
  · exact assoc_InD_eq (repD_InD h0) hz (repD_assoc h0).symm

lemma repD_eq_of_assoc_InD {z d : R} (hz : z ≠ 0) (hd : InD d) (h : Associated z d) :
    repD z = d := by
  exact assoc_InD_eq (repD_InD hz) hd ((repD_assoc hz).symm.trans h)

lemma abs_N_repD {z : R} (hz : z ≠ 0) : |N (repD z)| = |N z| := by
  rcases repD_assoc hz with ⟨u, hu⟩
  -- z * u = repD z
  have hNu : |N (u : R)| = 1 := by
    have hu_unit : IsUnit (u : R) := u.isUnit
    exact isUnit_iff_N_abs_eq_one.mp hu_unit
  have hN : N (repD z) = N z * N (u : R) := by rw [← hu, N_mul]
  rw [hN, abs_mul, hNu, mul_one]

lemma irreducible_repD {z : R} (hz : z ≠ 0) (hI : Irreducible z) : Irreducible (repD z) :=
  (repD_assoc hz).irreducible_iff.mp hI

end PhiArith

namespace PhiArith

lemma irreducible_of_abs_N_prime {z : R} {p : ℕ} (hp : p.Prime) (hz : |N z| = (p : ℤ)) :
    Irreducible z := by
  constructor
  · intro hu
    have habs := isUnit_iff_N_abs_eq_one.mp hu
    rw [hz] at habs
    have : p = 1 := by exact_mod_cast habs
    exact hp.ne_one this
  · intro a b hab
    have hN : N z = N a * N b := by rw [hab, N_mul]
    have hgz : (N z).natAbs = p := by
      rw [Int.abs_eq_natAbs] at hz
      exact_mod_cast hz
    have hNabs : (N a).natAbs * (N b).natAbs = p := by
      have := congrArg Int.natAbs hN
      rw [Int.natAbs_mul, hgz] at this
      exact this.symm
    have hdiv : (N a).natAbs ∣ p := ⟨(N b).natAbs, hNabs.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdiv with ha1 | hap
    · left
      rw [isUnit_iff_N_abs_eq_one]
      have : |N a| = 1 := by rw [Int.abs_eq_natAbs, ha1]; norm_num
      exact this
    · right
      rw [isUnit_iff_N_abs_eq_one]
      have hb1 : (N b).natAbs = 1 := by
        rw [hap] at hNabs
        have h' : p * (N b).natAbs = p * 1 := by rw [hNabs, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hp.pos h'
      have : |N b| = 1 := by rw [Int.abs_eq_natAbs, hb1]; norm_num
      exact this

lemma root_exists_of_abs_N_eq_prime {x : R} {p : ℕ} [hp : Fact p.Prime]
    (hxN : |N x| = (p : ℤ)) :
    ∃ r : ZMod p, r ^ 2 = 1 + r := by
  classical
  have hp' : p.Prime := hp.out
  have hmodN : ((N x : ℤ) : ZMod p) = 0 := by
    have hdvd : (p : ℤ) ∣ N x := by
      have hcases : N x = (p : ℤ) ∨ N x = -(p : ℤ) := by
        have h := hxN
        rw [abs_eq (by positivity : (0 : ℤ) ≤ (p : ℤ))] at h
        exact h
      rcases hcases with h | h
      · exact ⟨1, by rw [h]; ring⟩
      · exact ⟨-1, by rw [h]; ring⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (N x) p).mpr hdvd
  have hxN_eq : (N x : ℤ) = x.re^2 + x.re * x.im - x.im^2 := N_def_apply x
  have hreim : (x.re : ZMod p) * (x.re : ZMod p) + (x.re : ZMod p) * (x.im : ZMod p)
      - (x.im : ZMod p) * (x.im : ZMod p) = 0 := by
    have := hmodN
    rw [hxN_eq] at this
    push_cast at this
    simpa [pow_two] using this
  by_cases hb : (x.im : ZMod p) = 0
  · have hre2 : (x.re : ZMod p) * (x.re : ZMod p) = 0 := by
      rw [hb] at hreim
      simpa using hreim
    have hre : (x.re : ZMod p) = 0 := mul_self_eq_zero.mp hre2
    have hdvd_re : (p : ℤ) ∣ x.re := (ZMod.intCast_zmod_eq_zero_iff_dvd x.re p).mp hre
    have hdvd_im : (p : ℤ) ∣ x.im := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd x.im p).mp (by simpa using hb)
    rcases hdvd_re with ⟨a, ha⟩
    rcases hdvd_im with ⟨b, hb'⟩
    have hNx : N x = (p : ℤ)^2 * N ⟨a, b⟩ := by
      have hxeq : x = (p : R) * ⟨a, b⟩ := by
        ext
        · simp [ha, natCast_R_re, natCast_R_im]
        · simp [hb', natCast_R_re, natCast_R_im]
      rw [hxeq, N_mul, N_natCast_R]
    have hnatabs := congrArg Int.natAbs hNx
    have hgz : (N x).natAbs = p := by
      rw [Int.abs_eq_natAbs] at hxN
      exact_mod_cast hxN
    rw [hgz] at hnatabs
    have hp2dvd : p ^ 2 ∣ p := by
      refine ⟨(N ⟨a, b⟩).natAbs, ?_⟩
      have h : (p : ℤ)^2 = ((p ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [h, Int.natAbs_mul, Int.natAbs_natCast] at hnatabs
      exact hnatabs
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp'.pos hp2dvd
    have := hp'.two_le
    nlinarith
  · refine ⟨-(x.re : ZMod p) * (x.im : ZMod p)⁻¹, ?_⟩
    have h := hreim
    field_simp [hb] at h ⊢
    ring_nf at h ⊢
    linear_combination h

end PhiArith

namespace PhiArith

abbrev P := {x : R // InD x ∧ Irreducible x}

lemma P.abs_N_eq_natAbs (x : P) : |N x.1| = ((N x.1).natAbs : ℤ) := by
  rw [Int.abs_eq_natAbs]

lemma one_sub_two_mul_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {r : ZMod p} (hr : r ^ 2 = 1 + r) : (1 : ZMod p) - 2 * r ≠ 0 := by
  intro hzero
  have hp' : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hp2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hp2dvd with h | h
    · rw [h] at hp'; exact Nat.not_prime_one hp'
    · exact hp2 h
  have hrval : r = (2 : ZMod p)⁻¹ := by
    field_simp [h2ne]
    linear_combination -hzero
  have h5zero : (5 : ZMod p) = 0 := by
    rw [hrval] at hr
    field_simp [h2ne] at hr
    linear_combination -hr
  have hdvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h5zero
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvd with h | h
  · rw [h] at hp'; exact Nat.not_prime_one hp'
  · exact hp5 h

lemma evalR_star_eq (p : ℕ) (r : ZMod p) (hr : r ^ 2 = 1 + r)
    (hr2 : (1 - r) ^ 2 = 1 + (1 - r)) (y : R) :
    evalR p (1 - r) hr2 (star y) = evalR p r hr y := by
  simp [evalR]
  ring

lemma associated_of_dvd_of_abs_N_eq {a b : R} {p : ℕ} (hp : p.Prime)
    (hab : a ∣ b) (hA : |N a| = (p : ℤ)) (hB : |N b| = (p : ℤ)) :
    Associated a b := by
  rcases hab with ⟨c, rfl⟩
  have hprod : |N a| * |N c| = (p : ℤ) := by
    rw [← abs_mul, ← N_mul, hB]
  have hcabs : |N c| = 1 := by
    have h : (p : ℤ) * |N c| = (p : ℤ) * 1 := by
      calc (p : ℤ) * |N c| = |N a| * |N c| := by rw [hA]
        _ = (p : ℤ) := hprod
        _ = (p : ℤ) * 1 := by ring
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) h
  have hcunit : IsUnit c := by
    rw [isUnit_iff_N_abs_eq_one]
    exact hcabs
  refine ⟨hcunit.unit, ?_⟩
  rw [IsUnit.unit_spec hcunit]

lemma split_classes {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hchi : chi5 p = 1) :
    ∃ a b : P, a ≠ b ∧ (N a.1).natAbs = p ∧ (N b.1).natAbs = p ∧
      ∀ x : P, p ∣ (N x.1).natAbs → x = a ∨ x = b := by
  classical
  have hp' : p.Prime := hp.out
  have hsq : IsSquare (5 : ZMod p) := (chi5_eq_one_iff_five_square hp2 hp5).mp hchi
  obtain ⟨r, hr⟩ := (exists_root_iff_isSquare_five (p := p) hp2).mpr hsq
  obtain ⟨g1, hI1, hg1abs, hg1ev, hg1dvd⟩ := exists_norm_prime_of_root hr
  have hr2 : (1 - r) ^ 2 = 1 + (1 - r) := by
    have h : (1 - r) ^ 2 = 1 + (1 - r) := by
      linear_combination hr
    exact h
  obtain ⟨g2, hI2, hg2abs, hg2ev, hg2dvd⟩ := exists_norm_prime_of_root hr2
  have hg1ne : g1 ≠ 0 := hI1.ne_zero
  have hg2ne : g2 ≠ 0 := hI2.ne_zero
  let a : P := ⟨repD g1, repD_InD hg1ne, irreducible_repD hg1ne hI1⟩
  let b : P := ⟨repD g2, repD_InD hg2ne, irreducible_repD hg2ne hI2⟩
  have haN : (N a.1).natAbs = p := by
    change (N (repD g1)).natAbs = p
    have h := abs_N_repD hg1ne
    rw [hg1abs, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hbN : (N b.1).natAbs = p := by
    change (N (repD g2)).natAbs = p
    have h := abs_N_repD hg2ne
    rw [hg2abs, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hne : a ≠ b := by
    intro hab
    have hrep : repD g1 = repD g2 := congrArg Subtype.val hab
    -- g1 and g2 are associates
    have hg12 : Associated g1 g2 := by
      have h1 : Associated g1 (repD g1) := repD_assoc hg1ne
      have h2 : Associated g2 (repD g2) := repD_assoc hg2ne
      exact h1.trans (by rw [hrep]; exact h2.symm)
    -- z0 in ker ev_r1, not in ker ev_r2
    obtain ⟨A0, hA0⟩ := ZMod.intCast_surjective (-r)
    let z0 : R := ⟨A0, 1⟩
    have hz0_r1 : evalR p r hr z0 = 0 := by
      simp [evalR, z0]
      rw [hA0]
      simp
    have hg1_dvd_z0 : g1 ∣ z0 := hg1dvd z0 hz0_r1
    have hg2_dvd_z0 : g2 ∣ z0 := by
      rcases hg12.symm with ⟨u, hu⟩
      rcases hg1_dvd_z0 with ⟨c, hc⟩
      refine ⟨(u : R) * c, ?_⟩
      rw [hc, ← hu, mul_assoc]
    have hz0_r2 : evalR p (1 - r) hr2 z0 = 0 := by
      rcases hg2_dvd_z0 with ⟨c, hc⟩
      rw [hc, map_mul, hg2ev, zero_mul]
    have hval : evalR p (1 - r) hr2 z0 = (1 : ZMod p) - 2 * r := by
      simp [evalR, z0]
      rw [hA0]
      ring
    rw [hval] at hz0_r2
    exact one_sub_two_mul_ne_zero hp2 hp5 hr hz0_r2
  refine ⟨a, b, hne, haN, hbN, ?_⟩
  intro x hxP
  rcases irreducible_norm_prime_or_sq x.2.2 with ⟨q, hqprime, hqnorm⟩
  have hpq_dvd : p ∣ q ∨ p ∣ q ^ 2 := by
    rcases hqnorm with hq1 | hq2
    · left; rw [← hq1]; exact hxP
    · right; rw [← hq2]; exact hxP
  have hpq : p ∣ q := by
    rcases hpq_dvd with h | h
    · exact h
    · exact hp'.dvd_of_dvd_pow h
  have hqeq : q = p := by
    rcases (Nat.dvd_prime hqprime).mp hpq with h1 | h1
    · rw [h1] at hp'; exact (Nat.not_prime_one hp').elim
    · exact h1.symm
  rw [hqeq] at hqnorm
  have hxabs : |N x.1| = (p : ℤ) ∨ |N x.1| = (p : ℤ)^2 := by
    rcases hqnorm with h | h
    · left
      rw [Int.abs_eq_natAbs, h]
    · right
      rw [Int.abs_eq_natAbs, h]
      push_cast
      ring
  have hev_p : evalR p r hr (p : R) = 0 := by simp [evalR]
  have hev_p2 : evalR p (1 - r) hr2 (p : R) = 0 := by simp [evalR]
  -- helper: if ev_r(y)=0 then g1 | y; if ev_{1-r}(y)=0 then g2 | y (already hdvd)
  have hnotp2 : |N x.1| ≠ (p : ℤ)^2 := by
    intro hx2
    have hx_dvd_p2 : x.1 ∣ (p : R) ^ 2 := by
      have hd := z_dvd_natAbs_N x.1
      have hnat : (N x.1).natAbs = p ^ 2 := by
        rw [Int.abs_eq_natAbs] at hx2
        exact_mod_cast hx2
      have hcast : (((N x.1).natAbs : ℕ) : R) = (p : R) ^ 2 := by
        rw [hnat]
        push_cast
        ring
      rwa [hcast] at hd
    have hx_dvd_p : x.1 ∣ (p : R) := by
      rw [sq] at hx_dvd_p2
      have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp x.2.2
      exact hprime.dvd_or_dvd hx_dvd_p2 |>.elim id id
    have hstar : x.1 * star x.1 = (N x.1 : R) := by
      have h := QuadraticAlgebra.algebraMap_norm_eq_mul_star x.1
      simpa [N] using h.symm
    have hdvdN : (p : ℤ) ∣ N x.1 := by
      have hcases : N x.1 = (p : ℤ)^2 ∨ N x.1 = -((p : ℤ)^2) := by
        have h := hx2
        rw [abs_eq (by positivity : (0 : ℤ) ≤ (p : ℤ)^2)] at h
        exact h
      rcases hcases with h | h
      · exact ⟨(p : ℤ), by rw [h]; ring⟩
      · exact ⟨-(p : ℤ), by rw [h]; ring⟩
    have hev_prod0 : evalR p r hr (x.1 * star x.1) = 0 := by
      rw [hstar]
      have hcast : evalR p r hr (N x.1 : R) = ((N x.1 : ℤ) : ZMod p) := by
        simp [evalR]
      rw [hcast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (N x.1) p).mpr hdvdN
    have hprod0 : evalR p r hr x.1 * evalR p r hr (star x.1) = 0 := by
      rw [← map_mul, hev_prod0]
    have hx_ker : evalR p r hr x.1 = 0 ∨ evalR p (1 - r) hr2 x.1 = 0 := by
      rcases mul_eq_zero.mp hprod0 with h | h
      · exact Or.inl h
      · right
        have hid := evalR_star_eq p r hr hr2 (star x.1)
        rw [star_star] at hid
        rw [hid]
        exact h
    rcases hx_ker with hker | hker
    · have hg1dvd : g1 ∣ x.1 := hg1dvd x.1 hker
      rcases hg1dvd with ⟨c, hc⟩
      have hNc_abs : |N c| = (p : ℤ) := by
        have hN : N x.1 = N g1 * N c := by rw [hc, N_mul]
        have h := congrArg Int.natAbs hN
        rw [Int.natAbs_mul] at h
        have hxnat : (N x.1).natAbs = p ^ 2 := by
          rw [Int.abs_eq_natAbs] at hx2; exact_mod_cast hx2
        have hgnat : (N g1).natAbs = p := by
          rw [Int.abs_eq_natAbs] at hg1abs; exact_mod_cast hg1abs
        rw [hxnat, hgnat] at h
        have hc1 : (N c).natAbs = p := by
          have : p * p = p * (N c).natAbs := by simpa [sq] using h
          exact (Nat.eq_of_mul_eq_mul_left hp'.pos this).symm
        rw [Int.abs_eq_natAbs, hc1]
      rcases x.2.2.isUnit_or_isUnit hc with hu | hu
      · exact hI1.not_isUnit hu
      · have habs := isUnit_iff_N_abs_eq_one.mp hu
        rw [hNc_abs] at habs
        have hp1 : p = 1 := by exact_mod_cast habs
        exact hp'.ne_one hp1
    · have hg2dvd : g2 ∣ x.1 := hg2dvd x.1 hker
      rcases hg2dvd with ⟨c, hc⟩
      have hNc_abs : |N c| = (p : ℤ) := by
        have hN : N x.1 = N g2 * N c := by rw [hc, N_mul]
        have h := congrArg Int.natAbs hN
        rw [Int.natAbs_mul] at h
        have hxnat : (N x.1).natAbs = p ^ 2 := by
          rw [Int.abs_eq_natAbs] at hx2; exact_mod_cast hx2
        have hgnat : (N g2).natAbs = p := by
          rw [Int.abs_eq_natAbs] at hg2abs; exact_mod_cast hg2abs
        rw [hxnat, hgnat] at h
        have hc1 : (N c).natAbs = p := by
          have : p * p = p * (N c).natAbs := by simpa [sq] using h
          exact (Nat.eq_of_mul_eq_mul_left hp'.pos this).symm
        rw [Int.abs_eq_natAbs, hc1]
      rcases x.2.2.isUnit_or_isUnit hc with hu | hu
      · exact hI2.not_isUnit hu
      · have habs := isUnit_iff_N_abs_eq_one.mp hu
        rw [hNc_abs] at habs
        have hp1 : p = 1 := by exact_mod_cast habs
        exact hp'.ne_one hp1
  have hxabs_p : |N x.1| = (p : ℤ) := by
    rcases hxabs with h | h
    · exact h
    · exact (hnotp2 h).elim
  -- x divides p and is in one of the two kernels
  have hx_dvd_p : x.1 ∣ (p : R) := by
    have hd := z_dvd_natAbs_N x.1
    have hnat : (N x.1).natAbs = p := by
      rw [Int.abs_eq_natAbs] at hxabs_p
      exact_mod_cast hxabs_p
    have hcast : (((N x.1).natAbs : ℕ) : R) = (p : R) := by
      rw [hnat]
    rwa [hcast] at hd
  have hstar : x.1 * star x.1 = (N x.1 : R) := by
    have h := QuadraticAlgebra.algebraMap_norm_eq_mul_star x.1
    simpa [N] using h.symm
  have hdvdN : (p : ℤ) ∣ N x.1 := by
    rcases (abs_eq (by positivity : (0 : ℤ) ≤ (p : ℤ))).mp hxabs_p with h | h
    · exact ⟨1, by rw [h]; ring⟩
    · exact ⟨-1, by rw [h]; ring⟩
  have hev_prod0 : evalR p r hr (x.1 * star x.1) = 0 := by
    rw [hstar]
    have hcast : evalR p r hr (N x.1 : R) = ((N x.1 : ℤ) : ZMod p) := by simp [evalR]
    rw [hcast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (N x.1) p).mpr hdvdN
  have hprod0 : evalR p r hr x.1 * evalR p r hr (star x.1) = 0 := by
    rw [← map_mul, hev_prod0]
  have hx_ker : evalR p r hr x.1 = 0 ∨ evalR p (1 - r) hr2 x.1 = 0 := by
    rcases mul_eq_zero.mp hprod0 with h | h
    · exact Or.inl h
    · right
      have hid := evalR_star_eq p r hr hr2 (star x.1)
      rw [star_star] at hid
      rw [hid]
      exact h
  rcases hx_ker with hker | hker
  · have hg1dvd : g1 ∣ x.1 := hg1dvd x.1 hker
    have hassoc : Associated g1 x.1 :=
      associated_of_dvd_of_abs_N_eq hp' hg1dvd hg1abs hxabs_p
    have hxeq : x.1 = repD g1 := by
      have := repD_eq_of_assoc_InD (z := g1) (d := x.1) hg1ne x.2.1 hassoc
      exact this.symm
    left
    apply Subtype.ext
    change x.1 = repD g1
    exact hxeq
  · have hg2dvd : g2 ∣ x.1 := hg2dvd x.1 hker
    have hassoc : Associated g2 x.1 :=
      associated_of_dvd_of_abs_N_eq hp' hg2dvd hg2abs hxabs_p
    have hxeq : x.1 = repD g2 := by
      have := repD_eq_of_assoc_InD (z := g2) (d := x.1) hg2ne x.2.1 hassoc
      exact this.symm
    right
    apply Subtype.ext
    change x.1 = repD g2
    exact hxeq

end PhiArith

namespace PhiArith

lemma chi5_five : chi5 5 = 0 := by norm_num [chi5]
lemma chi5_two : chi5 2 = -1 := by norm_num [chi5]

lemma no_root_of_chi5_neg {p : ℕ} [hp : Fact p.Prime] (hchi : chi5 p = -1) :
    ¬ ∃ r : ZMod p, r ^ 2 = 1 + r := by
  have hp' : p.Prime := hp.out
  by_cases hp2 : p = 2
  · subst hp2
    rintro ⟨r, hr⟩
    have h2 : ∀ r : ZMod 2, r ^ 2 ≠ 1 + r := by decide +revert
    exact h2 r hr
  · have hp5 : p ≠ 5 := by
      intro h5; subst h5; rw [chi5_five] at hchi; norm_num at hchi
    intro hroot
    have hsq : IsSquare (5 : ZMod p) :=
      (exists_root_iff_isSquare_five (p := p) hp2).mp hroot
    have hchi1 : chi5 p = 1 := (chi5_eq_one_iff_five_square (p := p) hp2 hp5).mpr hsq
    rw [hchi] at hchi1
    norm_num at hchi1

lemma irreducible_natCast_of_no_root {p : ℕ} [hp : Fact p.Prime]
    (hnr : ¬ ∃ r : ZMod p, r ^ 2 = 1 + r) : Irreducible (p : R) := by
  classical
  have hp' : p.Prime := hp.out
  have hNabs_p : |N (p : R)| = (p : ℤ)^2 := by
    rw [N_natCast_R]
    rw [abs_of_nonneg (sq_nonneg (p : ℤ))]
  constructor
  · intro hu
    have habs := isUnit_iff_N_abs_eq_one.mp hu
    rw [hNabs_p] at habs
    have hp2eq : p ^ 2 = 1 := by
      have : ((p : ℤ)^2) = ((1 : ℕ) : ℤ) := by simpa using habs
      exact_mod_cast this
    have hp2 : 2 ≤ p := hp'.two_le
    nlinarith
  · intro a b hab
    have hN : N (p : R) = N a * N b := by rw [hab, N_mul]
    have hmulNat : (N a).natAbs * (N b).natAbs = p ^ 2 := by
      have := congrArg Int.natAbs hN
      rw [N_natCast_R] at this
      have hq2 : ((p : ℤ)^2) = ((p ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hq2, Int.natAbs_natCast, Int.natAbs_mul] at this
      exact this.symm
    have hpa : (N a).natAbs ∣ p ^ 2 := ⟨(N b).natAbs, hmulNat.symm⟩
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp').mp hpa
    interval_cases k
    · left
      apply isUnit_iff_N_abs_eq_one.mpr
      rw [Int.abs_eq_natAbs, hk_eq]
      norm_num
    · exfalso
      have haabs : |N a| = (p : ℤ) := by
        rw [Int.abs_eq_natAbs, hk_eq]
        norm_num
      exact hnr (root_exists_of_abs_N_eq_prime (x := a) haabs)
    · right
      have haN : (N a).natAbs = p ^ 2 := by simpa using hk_eq
      have hbN : (N b).natAbs = 1 := by
        rw [haN] at hmulNat
        have h' : p ^ 2 * (N b).natAbs = p ^ 2 * 1 := by rw [hmulNat, mul_one]
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp'.pos 2) h'
      apply isUnit_iff_N_abs_eq_one.mpr
      rw [Int.abs_eq_natAbs, hbN]
      norm_num

theorem inert_class {p : ℕ} [hp : Fact p.Prime] (hchi : chi5 p = -1) :
    ∃ a : P, (N a.1).natAbs = p ^ 2 ∧
      ∀ x : P, p ∣ (N x.1).natAbs → x = a := by
  classical
  have hp' : p.Prime := hp.out
  have hnr := no_root_of_chi5_neg hchi
  have hpI : Irreducible (p : R) := irreducible_natCast_of_no_root hnr
  have hp_ne : (p : R) ≠ 0 := hpI.ne_zero
  let a : P := ⟨repD (p : R), repD_InD hp_ne, irreducible_repD hp_ne hpI⟩
  have haN : (N a.1).natAbs = p ^ 2 := by
    change (N (repD (p : R))).natAbs = p ^ 2
    have h := abs_N_repD hp_ne
    have hNp : |N (p : R)| = (p : ℤ)^2 := by
      rw [N_natCast_R]
      rw [abs_of_nonneg (sq_nonneg (p : ℤ))]
    have h' : |N (repD (p : R))| = ((p ^ 2 : ℕ) : ℤ) := by
      rw [h, hNp]
      push_cast
      ring
    rw [Int.abs_eq_natAbs] at h'
    exact_mod_cast h'
  refine ⟨a, haN, ?_⟩
  intro x hxP
  rcases irreducible_norm_prime_or_sq x.2.2 with ⟨q, hqprime, hqnorm⟩
  have hpq_dvd : p ∣ q ∨ p ∣ q ^ 2 := by
    rcases hqnorm with hq1 | hq2
    · left; rw [← hq1]; exact hxP
    · right; rw [← hq2]; exact hxP
  have hpq : p ∣ q := by
    rcases hpq_dvd with h | h
    · exact h
    · exact hp'.dvd_of_dvd_pow h
  have hqeq : q = p := by
    rcases (Nat.dvd_prime hqprime).mp hpq with h1 | h1
    · rw [h1] at hp'; exact (Nat.not_prime_one hp').elim
    · exact h1.symm
  rw [hqeq] at hqnorm
  have hxabs : |N x.1| = (p : ℤ) ∨ |N x.1| = (p : ℤ)^2 := by
    rcases hqnorm with h | h
    · left; rw [Int.abs_eq_natAbs, h]
    · right; rw [Int.abs_eq_natAbs, h]; push_cast; ring
  have hx_p2 : |N x.1| = (p : ℤ)^2 := by
    rcases hxabs with h | h
    · exact (hnr (root_exists_of_abs_N_eq_prime (x := x.1) h)).elim
    · exact h
  have hx_dvd_p2 : x.1 ∣ (p : R) ^ 2 := by
    have hd := z_dvd_natAbs_N x.1
    have hnat : (N x.1).natAbs = p ^ 2 := by
      rw [Int.abs_eq_natAbs] at hx_p2
      exact_mod_cast hx_p2
    have hcast : (((N x.1).natAbs : ℕ) : R) = (p : R) ^ 2 := by
      rw [hnat]; push_cast; ring
    rwa [hcast] at hd
  have hx_dvd_p : x.1 ∣ (p : R) := by
    rw [sq] at hx_dvd_p2
    have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp x.2.2
    exact hprime.dvd_or_dvd hx_dvd_p2 |>.elim id id
  have hassoc : Associated x.1 (p : R) := by
    rcases hx_dvd_p with ⟨c, hc⟩
    rcases hpI.isUnit_or_isUnit hc with hxu | hcu
    · exact (x.2.2.not_isUnit hxu).elim
    · refine ⟨hcu.unit, ?_⟩
      rw [IsUnit.unit_spec hcu]
      exact hc.symm
  have hxeq : x.1 = repD (p : R) := by
    have := repD_eq_of_assoc_InD (z := (p : R)) (d := x.1) hp_ne x.2.1 hassoc.symm
    exact this.symm
  apply Subtype.ext
  change x.1 = repD (p : R)
  exact hxeq

end PhiArith

open TwistedOpen PhiArith Phi2
open scoped BigOperators

namespace T5

noncomputable section

def PrimR (x : R) : Prop := Nat.Coprime x.re.natAbs x.im.natAbs

lemma isReducedPhi_iff_inD (d : Pt) :
    IsReducedPhi d ↔ InD (toR d) ∧ PrimR (toR d) := by
  constructor
  · rintro ⟨hNR, hpos, hle, hprim⟩
    refine ⟨⟨by simpa [toR], by simpa [toR] using hle⟩, ?_⟩
    simpa [PrimR, Primitive, toR] using hprim
  · rintro ⟨hd, hprim⟩
    have hNR : 0 < NR d := by
      rw [← N_toR]
      exact N_pos_of_InD hd
    refine ⟨hNR, by simpa [toR] using hd.1, by simpa [toR] using hd.2, ?_⟩
    simpa [PrimR, Primitive, toR] using hprim

def rTypeEquivRprim : RType ≃ {x : R // InD x ∧ PrimR x} where
  toFun d := ⟨toR d.1, (isReducedPhi_iff_inD d.1).mp d.2⟩
  invFun x := ⟨ptOf x.1, (isReducedPhi_iff_inD (ptOf x.1)).mpr (by
    simpa [toR_ptOf] using x.2)⟩
  left_inv d := by
    apply Subtype.ext
    exact ptOf_toR d.1
  right_inv x := by
    apply Subtype.ext
    exact toR_ptOf x.1

lemma natCast_mul_re (m : ℕ) (d : R) : ((m : R) * d).re = (m : ℤ) * d.re := by
  rw [re_mul_apply, natCast_R_re, natCast_R_im]
  ring

lemma natCast_mul_im (m : ℕ) (d : R) : ((m : R) * d).im = (m : ℤ) * d.im := by
  rw [im_mul_apply, natCast_R_re, natCast_R_im]
  ring

abbrev contentR (x : R) : ℕ := Int.gcd x.re x.im

lemma contentR_pos {x : R} (hx : InD x) : 0 < contentR x := by
  unfold contentR
  apply Int.gcd_pos_of_ne_zero_right
  linarith [hx.1, hx.2]

noncomputable def primPart (x : R) (hx : InD x) : R :=
  let hG : 0 < Int.gcd x.re x.im := contentR_pos hx
  ⟨Classical.choose (Int.exists_gcd_one hG),
   Classical.choose (Classical.choose_spec (Int.exists_gcd_one hG))⟩

lemma primPart_spec (x : R) (hx : InD x) :
    (primPart x hx).re.gcd (primPart x hx).im = 1 ∧
      x.re = (primPart x hx).re * (contentR x : ℤ) ∧
      x.im = (primPart x hx).im * (contentR x : ℤ) := by
  have h := Classical.choose_spec (Classical.choose_spec
    (Int.exists_gcd_one (contentR_pos hx)))
  exact h

lemma primPart_inD (x : R) (hx : InD x) : InD (primPart x hx) := by
  obtain ⟨hgcd, hre, him⟩ := primPart_spec x hx
  have hgpos : (0 : ℤ) < (contentR x : ℤ) := by exact_mod_cast contentR_pos hx
  have hre' : x.re = (primPart x hx).re * (contentR x : ℤ) := hre
  have him' : x.im = (primPart x hx).im * (contentR x : ℤ) := him
  have hpos : 0 < x.im := hx.1
  have himpos : 0 < (primPart x hx).im := by
    nlinarith [hpos, hgpos, him']
  constructor
  · exact himpos
  · have hle : x.im ≤ x.re := hx.2
    nlinarith [hle, hgpos, hre', him']

lemma primPart_primR (x : R) (hx : InD x) : PrimR (primPart x hx) := by
  obtain ⟨hgcd, hre, him⟩ := primPart_spec x hx
  unfold PrimR
  show Nat.Coprime (primPart x hx).re.natAbs (primPart x hx).im.natAbs
  rw [Nat.Coprime, ← Int.gcd_eq_natAbs]
  exact hgcd

lemma contentR_primitive {d : R} (hd : InD d) (hp : PrimR d) : contentR d = 1 := by
  unfold contentR PrimR at *
  rw [Int.gcd_eq_natAbs]
  simpa [Nat.Coprime] using hp

lemma eq_natCast_mul_primPart (x : R) (hx : InD x) :
    x = ((contentR x : ℕ) : R) * primPart x hx := by
  obtain ⟨hgcd, hre, him⟩ := primPart_spec x hx
  apply QuadraticAlgebra.ext
  · rw [natCast_mul_re]
    show x.re = (contentR x : ℤ) * (primPart x hx).re
    rw [hre]; ring
  · rw [natCast_mul_im]
    show x.im = (contentR x : ℤ) * (primPart x hx).im
    rw [him]; ring

lemma inD_natCast_mul {m : ℕ} (hm : 0 < m) {d : R} (hd : InD d) : InD ((m : R) * d) := by
  constructor
  · rw [natCast_mul_im]
    have h1 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    exact mul_pos h1 hd.1
  · rw [natCast_mul_im, natCast_mul_re]
    have h1 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left hd.2 (le_of_lt h1)

lemma natCast_ne_zero_R {m : ℕ} (hm : 0 < m) : (m : R) ≠ 0 := by
  intro h0
  have h := congrArg QuadraticAlgebra.re h0
  simp only [natCast_R_re, QuadraticAlgebra.re_zero] at h
  omega

lemma contentR_natCast_mul {m : ℕ} (hm : 0 < m) {d : R} (hd : InD d) (hprim : PrimR d) :
    contentR ((m : R) * d) = m := by
  have hxre : ((m : R) * d).re = (m : ℤ) * d.re := natCast_mul_re m d
  have hxim : ((m : R) * d).im = (m : ℤ) * d.im := natCast_mul_im m d
  have hnat_im : (((m : R) * d).im.natAbs) = m * d.im.natAbs := by
    rw [hxim, Int.natAbs_mul, Int.natAbs_natCast]
  have hnat_re : (((m : R) * d).re.natAbs) = m * d.re.natAbs := by
    rw [hxre, Int.natAbs_mul, Int.natAbs_natCast]
  change Int.gcd ((m : R) * d).re ((m : R) * d).im = m
  rw [Int.gcd_eq_natAbs, hnat_re, hnat_im, Nat.gcd_mul_left]
  have hgd : Nat.gcd d.re.natAbs d.im.natAbs = 1 := by
    exact Nat.coprime_iff_gcd_eq_one.mp hprim
  rw [hgd, mul_one]

lemma primPart_natCast_mul {m : ℕ} (hm : 0 < m) {d : R} (hd : InD d) (hprim : PrimR d) :
    primPart ((m : R) * d) (inD_natCast_mul hm hd) = d := by
  have hEq := eq_natCast_mul_primPart ((m : R) * d) (inD_natCast_mul hm hd)
  rw [contentR_natCast_mul hm hd hprim] at hEq
  have := mul_left_cancel₀ (natCast_ne_zero_R hm) hEq
  exact this.symm

def inDEquiv : {x : R // InD x} ≃ {m : ℕ // 0 < m} × {x : R // InD x ∧ PrimR x} where
  toFun x := ⟨⟨contentR x.1, contentR_pos x.2⟩, ⟨primPart x.1 x.2, primPart_inD x.1 x.2, primPart_primR x.1 x.2⟩⟩
  invFun p := ⟨((p.1.1 : ℕ) : R) * p.2.1, inD_natCast_mul p.1.2 p.2.2.1⟩
  left_inv x := by
    apply Subtype.ext
    exact (eq_natCast_mul_primPart x.1 x.2).symm
  right_inv p := by
    obtain ⟨⟨m, hm⟩, ⟨d, hd, hprim⟩⟩ := p
    apply Prod.ext
    · apply Subtype.ext
      exact contentR_natCast_mul hm hd hprim
    · apply Subtype.ext
      exact primPart_natCast_mul hm hd hprim


/-- The sum of `|N x|^{-3}` over all nonzero elements of `ℤ[φ]` in the fundamental domain. -/
def Sall : ℝ := ∑' x : {x : R // InD x}, ((N x.1 : ℝ)⁻¹) ^ 3

abbrev Rprim := {x : R // InD x ∧ PrimR x}

lemma weight_natCast_mul (m : ℕ) (d : R) (hNd : 0 < N d) :
    ((N (((m : ℕ) : R) * d) : ℝ)⁻¹) ^ 3 =
      ((m : ℝ)⁻¹) ^ 6 * ((N d : ℝ)⁻¹) ^ 3 := by
  have hN : N (((m : ℕ) : R) * d) = (m : ℤ) ^ 2 * N d := by
    rw [N_mul, N_natCast_R]
  have hNdR : (0 : ℝ) < (N d : ℝ) := by exact_mod_cast hNd
  rcases eq_or_ne m 0 with rfl | hm
  · have h0 : N (0 : R) = 0 := (N_eq_zero_iff 0).mpr rfl
    simp [h0]
  · have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [hN]
    push_cast
    field_simp [hNdR.ne', hmR.ne']

lemma summable_zeta6_pos :
    Summable (fun m : {m : ℕ // 0 < m} => ((m.1 : ℝ)⁻¹) ^ 6) :=
  Phi2.summable_base6.comp_injective Subtype.val_injective

lemma summable_W_prim :
    Summable (fun d : Rprim => ((N d.1 : ℝ)⁻¹) ^ 3) := by
  have h := Phi2.summable_W
  have h2 : Summable (fun d : RType => ((N (toR d.1) : ℝ)⁻¹) ^ 3) := by
    simpa [Phi2.W, N_toR] using h
  have h3 := (Equiv.summable_iff (rTypeEquivRprim.symm)).mpr h2
  -- h3 : Summable ((fun d : Rprim => ...) ∘ ⇪(rTypeEquivRprim.symm))
  refine h3.congr ?_
  intro d
  rfl

def posNatEquiv : ℕ ≃ {m : ℕ // 0 < m} where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun m := m.1 - 1
  left_inv n := Nat.succ_sub_one n
  right_inv m := by
    apply Subtype.ext
    exact Nat.sub_add_cancel m.2

lemma tsum_zeta6_pos :
    (∑' m : {m : ℕ // 0 < m}, ((m.1 : ℝ)⁻¹) ^ 6) = Phi2.zeta6R := by
  rw [← Equiv.tsum_eq posNatEquiv (fun m : {m : ℕ // 0 < m} => ((m.1 : ℝ)⁻¹) ^ 6)]
  simpa [posNatEquiv] using Phi2.tsum_shift6

lemma tsum_W_prim :
    (∑' d : Rprim, ((N d.1 : ℝ)⁻¹) ^ 3) = Phi2.Rsum := by
  have h := Equiv.tsum_eq rTypeEquivRprim.symm (fun d : RType => Phi2.W d)
  change (∑' d : Rprim, ((N d.1 : ℝ)⁻¹) ^ 3) = ∑' d : RType, Phi2.W d
  rw [← h]
  apply tsum_congr
  intro d
  change ((N d.1 : ℝ)⁻¹) ^ 3 = Phi2.W (rTypeEquivRprim.symm d)
  rw [Phi2.W]
  change ((N d.1 : ℝ)⁻¹) ^ 3 = ((NR (ptOf d.1) : ℝ)⁻¹) ^ 3
  rw [NR_ptOf]

lemma Sall_eq : Sall = Phi2.zeta6R * Phi2.Rsum := by
  unfold Sall
  rw [← Equiv.tsum_eq inDEquiv.symm (fun x : {x : R // InD x} => ((N x.1 : ℝ)⁻¹) ^ 3)]
  have hfun : (fun p : {m : ℕ // 0 < m} × Rprim =>
      ((N (inDEquiv.symm p).1 : ℝ)⁻¹) ^ 3)
      = fun p : {m : ℕ // 0 < m} × Rprim =>
        ((p.1.1 : ℝ)⁻¹) ^ 6 * ((N p.2.1 : ℝ)⁻¹) ^ 3 := by
    funext p
    obtain ⟨⟨m, hm⟩, ⟨d, hd, hp⟩⟩ := p
    change ((N (((m : ℕ) : R) * d) : ℝ)⁻¹) ^ 3 = _
    exact weight_natCast_mul m d (N_pos_of_InD hd)
  rw [hfun]
  rw [← tsum_mul_tsum_of_summable_norm
    (summable_zeta6_pos.norm) (summable_W_prim.norm)]
  rw [tsum_zeta6_pos, tsum_W_prim]

end

end T5

namespace T5

open TwistedOpen PhiArith Phi2
open scoped BigOperators

noncomputable section

/-- Norm (absolute value, as a natural number) of an irreducible class in `P`. -/
def normP (p : P) : ℕ := (N p.1).natAbs

lemma normP_ge_two (p : P) : 2 ≤ normP p := by
  unfold normP
  rcases irreducible_norm_prime_or_sq p.2.2 with ⟨q, hq, h | h⟩
  · rw [h]; exact hq.two_le
  · rw [h]
    have := hq.two_le
    nlinarith

/-- The canonical `InD` representative of an irreducible element, as an element of `P`. -/
def toP (z : R) (hz : Irreducible z) : P :=
  ⟨repD z, repD_InD hz.ne_zero, irreducible_repD hz.ne_zero hz⟩

lemma toP_eq_iff {z w : R} (hz : Irreducible z) (hw : Irreducible w) :
    toP z hz = toP w hw ↔ Associated z w := by
  constructor
  · intro h
    have hval : repD z = repD w := congrArg Subtype.val h
    have h2 : Associated w (repD z) := by
      rw [hval]
      exact repD_assoc hw.ne_zero
    exact (repD_assoc hz.ne_zero).trans h2.symm
  · intro hassoc
    apply Subtype.ext
    exact repD_eq_of_assoc_InD hz.ne_zero (repD_InD hw.ne_zero)
      (hassoc.trans (repD_assoc hw.ne_zero))

/-- Factorization of a nonzero element of `ℤ[φ]` into the canonical classes `P`. -/
def facP (x : R) : Multiset P :=
  (UniqueFactorizationMonoid.factors x).pmap
    (fun z hz => toP z hz)
    (fun z hz => UniqueFactorizationMonoid.irreducible_of_factor z hz)

lemma prod_pmap_toP_associated (s : Multiset R) (hs : ∀ z ∈ s, Irreducible z) :
    Associated ((s.pmap (fun z hz => toP z hz) hs).map Subtype.val).prod s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have hs_a : Irreducible a := hs a (Multiset.mem_cons_self a s)
      have hs_s : ∀ z ∈ s, Irreducible z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
      rw [Multiset.pmap_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
      exact (Associated.symm (repD_assoc hs_a.ne_zero)).mul_mul (ih hs_s)

lemma facP_prod_associated {x : R} (hx : x ≠ 0) :
    Associated ((facP x).map Subtype.val).prod x := by
  unfold facP
  have h1 := prod_pmap_toP_associated (UniqueFactorizationMonoid.factors x)
    (fun z hz => UniqueFactorizationMonoid.irreducible_of_factor z hz)
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hx)

lemma prod_map_P_ne_zero (m : Multiset P) : (m.map Subtype.val).prod ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      apply mul_ne_zero
      · intro h0
        have hIm := congrArg QuadraticAlgebra.im h0
        simp only [Subtype.coe_mk, QuadraticAlgebra.im_zero] at hIm
        exact (ne_of_gt p.2.1.1) hIm
      · exact ih

lemma pmap_toP_eq_of_rel {s t : Multiset R}
    (hs : ∀ z ∈ s, Irreducible z) (ht : ∀ z ∈ t, Irreducible z)
    (h : Multiset.Rel Associated s t) :
    s.pmap (fun z hz => toP z hz) hs = t.pmap (fun z hz => toP z hz) ht := by
  induction h using Multiset.Rel.rec with
  | zero => rfl
  | @cons a b as bs hab hrest ih =>
      have hs_a : Irreducible a := hs a (Multiset.mem_cons_self a as)
      have hs_as : ∀ z ∈ as, Irreducible z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
      have ht_b : Irreducible b := ht b (Multiset.mem_cons_self b bs)
      have ht_bs : ∀ z ∈ bs, Irreducible z := fun z hz => ht z (Multiset.mem_cons_of_mem hz)
      have hhead : toP a hs_a = toP b ht_b := (toP_eq_iff hs_a ht_b).mpr hab
      rw [Multiset.pmap_cons, Multiset.pmap_cons, hhead]
      congr 1
      exact ih hs_as ht_bs

lemma pmap_toP_map_val (m : Multiset P) :
    (m.map Subtype.val).pmap (fun z hz => toP z hz)
      (fun z hz => by
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hz
        exact p.2.2) = m := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons p m ih =>
      simp only [Multiset.map_cons, Multiset.pmap_cons]
      have hp : toP p.1 p.2.2 = p := by
        apply Subtype.ext
        simp [toP, repD_eq_of_InD p.2.1]
      rw [hp, ih]

lemma facP_prod_map (m : Multiset P) : facP ((m.map Subtype.val).prod) = m := by
  have hy : (m.map Subtype.val).prod ≠ 0 := prod_map_P_ne_zero m
  unfold facP
  have hfac : ∀ z ∈ UniqueFactorizationMonoid.factors ((m.map Subtype.val).prod),
      Irreducible z := fun z hz => UniqueFactorizationMonoid.irreducible_of_factor z hz
  have hmap : ∀ z ∈ m.map Subtype.val, Irreducible z := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hz
    exact p.2.2
  have hrel := UniqueFactorizationMonoid.factors_unique hfac hmap
    (UniqueFactorizationMonoid.factors_prod hy)
  rw [pmap_toP_eq_of_rel hfac hmap hrel]
  exact pmap_toP_map_val m

lemma facP_eq_of_associated {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (h : Associated x y) :
    facP x = facP y := by
  unfold facP
  have hfacx : ∀ z ∈ UniqueFactorizationMonoid.factors x, Irreducible z :=
    fun z hz => UniqueFactorizationMonoid.irreducible_of_factor z hz
  have hfacy : ∀ z ∈ UniqueFactorizationMonoid.factors y, Irreducible z :=
    fun z hz => UniqueFactorizationMonoid.irreducible_of_factor z hz
  have hrel := UniqueFactorizationMonoid.factors_unique hfacx hfacy
    ((UniqueFactorizationMonoid.factors_prod hx).trans
      (h.trans (UniqueFactorizationMonoid.factors_prod hy).symm))
  exact pmap_toP_eq_of_rel hfacx hfacy hrel

lemma repD_inD_ne_zero {z : R} (hz : InD (repD z)) : repD z ≠ 0 := by
  intro h0
  rw [h0] at hz
  simp [InD] at hz

/-- Associativity-class representatives in `InD` are equivalent to multisets of irreducible
classes `P`. -/
def inDEquivMultiset : {x : R // InD x} ≃ Multiset P where
  toFun x := facP x.1
  invFun m :=
    let hy : (m.map Subtype.val).prod ≠ 0 := prod_map_P_ne_zero m
    ⟨repD ((m.map Subtype.val).prod), repD_InD hy⟩
  left_inv x := by
    apply Subtype.ext
    have hxne : x.1 ≠ 0 := by
      intro h0
      have h := x.2.1
      rw [h0] at h
      simp at h
    have hprodne : ((facP x.1).map Subtype.val).prod ≠ 0 := prod_map_P_ne_zero (facP x.1)
    exact repD_eq_of_assoc_InD hprodne x.2 (facP_prod_associated hxne)
  right_inv m := by
    have hy : (m.map Subtype.val).prod ≠ 0 := prod_map_P_ne_zero m
    have hrepne : repD ((m.map Subtype.val).prod) ≠ 0 := by
      intro h0
      have := repD_InD hy
      rw [h0] at this
      simp [InD] at this
    -- facP (repD y) = facP y = m
    change facP (repD ((m.map Subtype.val).prod)) = m
    rw [facP_eq_of_associated hrepne hy (repD_assoc hy).symm]
    exact facP_prod_map m


lemma toR_one : toR (1, 0) = (1 : R) := rfl

lemma N_one : N (1 : R) = 1 := by
  rw [← toR_one]
  rw [N_toR]
  simp [NR]

lemma natAbs_N_prod_map (m : Multiset P) :
    (N ((m.map Subtype.val).prod)).natAbs = (m.map normP).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [N_one]
  | cons p m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, N_mul, Int.natAbs_mul, ih,
        Multiset.map_cons, Multiset.prod_cons]
      rfl

lemma N_pos_prod_map (m : Multiset P) : 0 < N ((m.map Subtype.val).prod) := by
  induction m using Multiset.induction_on with
  | empty => simp [N_one]
  | cons p m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, N_mul]
      exact mul_pos (N_pos_of_InD p.2.1) ih

lemma natAbs_N_eq_prod_facP {x : R} (hx : InD x) :
    (N x).natAbs = ((facP x).map normP).prod := by
  have hxne : x ≠ 0 := by
    intro h0
    have h := hx.1
    rw [h0] at h
    simp at h
  have hassoc := facP_prod_associated hxne
  rcases hassoc with ⟨u, hu⟩
  have hNu_abs : |N (u : R)| = 1 := by
    rw [isUnit_iff_N_abs_eq_one.mp u.isUnit]
  have hNx : N x = N ((facP x).map Subtype.val).prod * N (u : R) := by
    conv_lhs => rw [← hu]
    rw [N_mul]
  have hprodpos : 0 < N ((facP x).map Subtype.val).prod := N_pos_prod_map (facP x)
  have hxpos : 0 < N x := N_pos_of_InD hx
  have hNu : N (u : R) = 1 := by
    have hNu_pos : 0 < N (u : R) := by
      by_contra hle
      have hneg : N (u : R) < 0 := lt_of_le_of_ne (le_of_not_gt hle) (by
        intro h0; rw [h0] at hNu_abs; norm_num at hNu_abs)
      nlinarith [mul_neg_iff.mp (by nlinarith : N ((facP x).map Subtype.val).prod * N (u : R) < 0)]
    rw [abs_of_pos hNu_pos] at hNu_abs
    exact hNu_abs
  have hNx' : N x = N ((facP x).map Subtype.val).prod := by
    rw [hNx, hNu, mul_one]
  rw [hNx']
  exact natAbs_N_prod_map (facP x)

/-- The arithmetic function counting `InD` representatives of norm `n`. -/
def cR (n : ℕ) : ℕ := Nat.card {x : R // InD x ∧ (N x).natAbs = n}

def cMult (n : ℕ) : ℕ := Nat.card {m : Multiset P // (m.map normP).prod = n}

def cardEquiv (n : ℕ) :
    {x : R // InD x ∧ (N x).natAbs = n} ≃
      {m : Multiset P // (m.map normP).prod = n} where
  toFun x := ⟨facP x.1, by
    rw [← natAbs_N_eq_prod_facP x.2.1]
    exact x.2.2⟩
  invFun m := by
    let x := inDEquivMultiset.symm m.1
    refine ⟨x.1, x.2, ?_⟩
    have hfac : facP x.1 = m.1 := by
      have h := inDEquivMultiset.apply_symm_apply m.1
      simpa [inDEquivMultiset, x] using h
    rw [natAbs_N_eq_prod_facP x.2, hfac]
    exact m.2
  left_inv x := by
    apply Subtype.ext
    have h := inDEquivMultiset.symm_apply_apply ⟨x.1, x.2.1⟩
    change (inDEquivMultiset.symm (inDEquivMultiset ⟨x.1, x.2.1⟩)).1 = x.1
    exact congrArg Subtype.val h
  right_inv m := by
    apply Subtype.ext
    exact inDEquivMultiset.apply_symm_apply m.1

lemma card_cR_eq_cMult (n : ℕ) : cR n = cMult n :=
  Nat.card_congr (cardEquiv n)

lemma cR_zero : cR 0 = 0 := by
  unfold cR
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun x => ?_⟩
  have h := N_pos_of_InD x.2.1
  have h2 : (N x.1).natAbs = 0 := x.2.2
  rw [Int.natAbs_eq_zero] at h2
  omega

end

end T5

namespace T5

open TwistedOpen PhiArith Phi2
open scoped BigOperators

noncomputable section

def prodNorm (s : Multiset P) : ℕ := (s.map normP).prod

lemma prodNorm_add (s t : Multiset P) : prodNorm (s + t) = prodNorm s * prodNorm t := by
  simp [prodNorm, Multiset.map_add, Multiset.prod_add]

lemma normP_dvd_prodNorm {p : P} {s : Multiset P} (hp : p ∈ s) : normP p ∣ prodNorm s := by
  unfold prodNorm
  exact Multiset.dvd_prod (Multiset.mem_map_of_mem normP hp)

lemma prodNorm_eq_one_iff (s : Multiset P) : prodNorm s = 1 ↔ s = 0 := by
  constructor
  · intro h
    by_contra hs
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hs
    have hdvd := normP_dvd_prodNorm hp
    rw [h] at hdvd
    have hle : normP p ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    have := normP_ge_two p
    omega
  · intro h; simp [h, prodNorm]

lemma prodNorm_pos (s : Multiset P) : 0 < prodNorm s := by
  induction s using Multiset.induction_on with
  | empty => simp [prodNorm]
  | cons p s ih =>
      rw [prodNorm, Multiset.map_cons, Multiset.prod_cons]
      exact mul_pos (by have := normP_ge_two p; omega) ih

lemma normP_prime_or_sq (p : P) :
    ∃ q : ℕ, Nat.Prime q ∧ (normP p = q ∨ normP p = q ^ 2) := by
  rcases irreducible_norm_prime_or_sq p.2.2 with ⟨q, hq, h | h⟩
  · exact ⟨q, hq, Or.inl h⟩
  · exact ⟨q, hq, Or.inr h⟩

lemma normP_coprime_of_not_coprime {p : P} {m n : ℕ}
    (hmn : Nat.Coprime m n) (hdvd : normP p ∣ m * n)
    (hnot : ¬ Nat.Coprime (normP p) n) : Nat.Coprime (normP p) m := by
  rcases normP_prime_or_sq p with ⟨q, hq, h | h⟩
  · rw [h] at hnot hdvd ⊢
    have hqn : q ∣ n := by
      by_contra hqn
      exact hnot ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqn)
    exact (Nat.Coprime.coprime_dvd_right hqn hmn).symm
  · rw [h] at hnot hdvd ⊢
    have hqn : q ∣ n := by
      by_contra hqn
      apply hnot
      exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) q n).mpr
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqn)
    exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) q m).mpr
      (Nat.Coprime.coprime_dvd_right hqn hmn).symm

lemma coprime_prodNorm {s : Multiset P} {n : ℕ}
    (h : ∀ p ∈ s, Nat.Coprime (normP p) n) : Nat.Coprime (prodNorm s) n := by
  induction s using Multiset.induction_on with
  | empty => simp [prodNorm]
  | cons p s ih =>
      rw [prodNorm, Multiset.map_cons, Multiset.prod_cons]
      exact Nat.Coprime.mul_left (h p (by simp))
        (ih (fun q hq => h q (by simp [hq])))

lemma not_coprime_of_dvd_of_ge_two {a n : ℕ} (ha : 2 ≤ a) (hd : a ∣ n) :
    ¬ Nat.Coprime a n := by
  intro h
  have hg : Nat.gcd a n = 1 := Nat.coprime_iff_gcd_eq_one.mp h
  rw [Nat.gcd_eq_left hd] at hg
  omega

lemma eq_of_dvd_mul_eq {a b m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ha : a ∣ m) (hb : b ∣ n) (h : a * b = m * n) : a = m ∧ b = n := by
  have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha hm
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb hn
  have hab : 0 < a * b := mul_pos hapos hbpos
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  have hxy : x * y = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hab
    calc a * b * (x * y) = (a * x) * (b * y) := by ring
      _ = a * b := h.symm
      _ = a * b * 1 := by ring
  have hx : x = 1 := Nat.dvd_one.mp ⟨y, hxy.symm⟩
  have hy : y = 1 := Nat.dvd_one.mp ⟨x, by rw [mul_comm]; exact hxy.symm⟩
  subst hx; subst hy
  simp

/-- Splitting a multiset of irreducible classes by whether its norm is coprime to `n`. -/
def multEquiv (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    {s : Multiset P // prodNorm s = m * n} ≃
      {s : Multiset P // prodNorm s = m} × {s : Multiset P // prodNorm s = n} := by
  classical
  refine
  { toFun := fun s =>
      let s1 := s.1.filter (fun p => Nat.Coprime (normP p) n)
      let s2 := s.1.filter (fun p => ¬ Nat.Coprime (normP p) n)
      (⟨s1, ?h1⟩, ⟨s2, ?h2⟩)
    invFun := fun p =>
      ⟨p.1.1 + p.2.1, by
        rw [prodNorm_add, p.1.2, p.2.2]⟩
    left_inv := ?left
    right_inv := ?right }
  · -- h1
    set s1 := s.1.filter (fun p => Nat.Coprime (normP p) n) with hs1
    set s2 := s.1.filter (fun p => ¬ Nat.Coprime (normP p) n) with hs2
    have hsum : s1 + s2 = s.1 := Multiset.filter_add_not _ s.1
    have hprod : prodNorm s1 * prodNorm s2 = m * n := by
      rw [← prodNorm_add, hsum, s.2]
    have hcop1 : Nat.Coprime (prodNorm s1) n :=
      coprime_prodNorm (fun p hp => (Multiset.mem_filter.mp hp).2)
    have hdvd1 : prodNorm s1 ∣ m * n := ⟨prodNorm s2, hprod.symm⟩
    have hdvd1m : prodNorm s1 ∣ m := hcop1.dvd_of_dvd_mul_right hdvd1
    have hcop2m : Nat.Coprime (prodNorm s2) m := by
      apply coprime_prodNorm
      intro p hp
      have hnot : ¬ Nat.Coprime (normP p) n := (Multiset.mem_filter.mp hp).2
      have hp_in : p ∈ s.1 := (Multiset.mem_filter.mp hp).1
      have hdvd : normP p ∣ m * n := by
        rw [← s.2]
        exact normP_dvd_prodNorm hp_in
      exact normP_coprime_of_not_coprime hmn hdvd hnot
    have hdvd2 : prodNorm s2 ∣ m * n := ⟨prodNorm s1, hprod.symm.trans (mul_comm _ _)⟩
    have hdvd2n : prodNorm s2 ∣ n := hcop2m.dvd_of_dvd_mul_left hdvd2
    exact (eq_of_dvd_mul_eq hm hn hdvd1m hdvd2n hprod).1
  · -- h2
    set s1 := s.1.filter (fun p => Nat.Coprime (normP p) n) with hs1
    set s2 := s.1.filter (fun p => ¬ Nat.Coprime (normP p) n) with hs2
    have hsum : s1 + s2 = s.1 := Multiset.filter_add_not _ s.1
    have hprod : prodNorm s1 * prodNorm s2 = m * n := by
      rw [← prodNorm_add, hsum, s.2]
    have hcop1 : Nat.Coprime (prodNorm s1) n :=
      coprime_prodNorm (fun p hp => (Multiset.mem_filter.mp hp).2)
    have hdvd1 : prodNorm s1 ∣ m * n := ⟨prodNorm s2, hprod.symm⟩
    have hdvd1m : prodNorm s1 ∣ m := hcop1.dvd_of_dvd_mul_right hdvd1
    have hcop2m : Nat.Coprime (prodNorm s2) m := by
      apply coprime_prodNorm
      intro p hp
      have hnot : ¬ Nat.Coprime (normP p) n := (Multiset.mem_filter.mp hp).2
      have hp_in : p ∈ s.1 := (Multiset.mem_filter.mp hp).1
      have hdvd : normP p ∣ m * n := by
        rw [← s.2]
        exact normP_dvd_prodNorm hp_in
      exact normP_coprime_of_not_coprime hmn hdvd hnot
    have hdvd2 : prodNorm s2 ∣ m * n := ⟨prodNorm s1, hprod.symm.trans (mul_comm _ _)⟩
    have hdvd2n : prodNorm s2 ∣ n := hcop2m.dvd_of_dvd_mul_left hdvd2
    exact (eq_of_dvd_mul_eq hm hn hdvd1m hdvd2n hprod).2
  · -- left_inv
    intro s
    apply Subtype.ext
    have hsum := Multiset.filter_add_not (fun p : P => Nat.Coprime (normP p) n) s.1
    simpa using hsum
  · -- right_inv
    intro p
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    apply Prod.ext
    · apply Subtype.ext
      have hfilt : Multiset.filter (fun q : P => Nat.Coprime (normP q) n) (a + b) = a := by
        rw [Multiset.filter_add]
        have hfa : Multiset.filter (fun q : P => Nat.Coprime (normP q) n) a = a := by
          rw [Multiset.filter_eq_self]
          intro q hq
          have hdvd : normP q ∣ m := by
            rw [← ha]
            exact normP_dvd_prodNorm hq
          exact hmn.coprime_dvd_left hdvd
        have hfb : Multiset.filter (fun q : P => Nat.Coprime (normP q) n) b = 0 := by
          rw [Multiset.filter_eq_nil]
          intro q hq
          apply not_coprime_of_dvd_of_ge_two (normP_ge_two q)
          rw [← hb]
          exact normP_dvd_prodNorm hq
        rw [hfa, hfb, add_zero]
      simpa using hfilt
    · apply Subtype.ext
      have hfilt : Multiset.filter (fun q : P => ¬ Nat.Coprime (normP q) n) (a + b) = b := by
        rw [Multiset.filter_add]
        have hfa : Multiset.filter (fun q : P => ¬ Nat.Coprime (normP q) n) a = 0 := by
          rw [Multiset.filter_eq_nil]
          intro q hq hC
          have hdvd : normP q ∣ m := by
            rw [← ha]
            exact normP_dvd_prodNorm hq
          exact hC (hmn.coprime_dvd_left hdvd)
        have hfb : Multiset.filter (fun q : P => ¬ Nat.Coprime (normP q) n) b = b := by
          rw [Multiset.filter_eq_self]
          intro q hq
          apply not_coprime_of_dvd_of_ge_two (normP_ge_two q)
          rw [← hb]
          exact normP_dvd_prodNorm hq
        rw [hfa, hfb, zero_add]
      simpa using hfilt

lemma cMult_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    cMult (m * n) = cMult m * cMult n := by
  unfold cMult
  rw [← Nat.card_prod]
  exact Nat.card_congr (multEquiv m n hm hn hmn)

lemma cMult_one : cMult 1 = 1 := by
  unfold cMult
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, by simp [prodNorm]⟩, ?_⟩
  intro s
  apply Subtype.ext
  exact (prodNorm_eq_one_iff s.1).mp s.2

lemma card_cR_eq_cMult' (n : ℕ) : cR n = cMult n := card_cR_eq_cMult n

lemma cR_one : cR 1 = 1 := by
  rw [card_cR_eq_cMult, cMult_one]

lemma cR_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    cR (m * n) = cR m * cR n := by
  rw [card_cR_eq_cMult, card_cR_eq_cMult, card_cR_eq_cMult, cMult_mul hm hn hmn]

end

end T5

namespace T5

open TwistedOpen PhiArith Phi2
open scoped BigOperators

noncomputable section

lemma hr_five : (3 : ZMod 5) ^ 2 = 1 + 3 := by decide

lemma evalR_five_sq (x : R) :
    (evalR 5 3 hr_five x) ^ 2 = ((N x : ℤ) : ZMod 5) := by
  rw [evalR_apply, N_def_apply]
  push_cast
  have h5 : (5 : ZMod 5) = 0 := by decide
  linear_combination ((x.im : ZMod 5) * ((x.re : ZMod 5) + 2 * (x.im : ZMod 5))) * h5

lemma evalR_five_eq_zero {x : R} (hx : |N x| = 5) : evalR 5 3 hr_five x = 0 := by
  have hsq := evalR_five_sq x
  have hN0 : ((N x : ℤ) : ZMod 5) = 0 := by
    rcases eq_or_eq_neg_of_abs_eq hx with h | h
    · rw [h]; decide
    · rw [h]; decide
  rw [hN0] at hsq
  exact sq_eq_zero_iff.mp hsq

lemma mem_N_eq (x : R) : N x = x.re ^ 2 + x.re * x.im - x.im ^ 2 := N_def_apply x

lemma not_unit_of_N_eq_five (x : R) (hx : N x = 5) : ¬ IsUnit x := by
  intro hu
  have h := isUnit_iff_N_abs_eq_one.mp hu
  rw [hx] at h
  norm_num at h

lemma mul_21_3m1 : ((⟨2, 1⟩ : R) * ⟨3, -1⟩) = 5 := by
  apply QuadraticAlgebra.ext
  · change (2 * 3 + 1 * (-1) : ℤ) = 5
    norm_num
  · change (2 * (-1) + 1 * 3 + 1 * (-1) : ℤ) = 0
    norm_num

lemma N_21 : N (⟨2, 1⟩ : R) = 5 := by
  rw [N_def_apply]; norm_num

lemma N_3m1 : N (⟨3, -1⟩ : R) = 5 := by
  rw [N_def_apply]; norm_num

lemma not_irreducible_five : ¬ Irreducible (5 : R) := by
  intro hir
  have hfac : (5 : R) = (⟨2, 1⟩ : R) * ⟨3, -1⟩ := mul_21_3m1.symm
  rcases hir.isUnit_or_isUnit hfac with hu | hu
  · exact not_unit_of_N_eq_five _ N_21 hu
  · exact not_unit_of_N_eq_five _ N_3m1 hu

lemma ramified_class :
    ∃ a : P, normP a = 5 ∧ ∀ x : P, 5 ∣ normP x → x = a := by
  classical
  obtain ⟨g, hgI, hgabs, hgev, hgker⟩ :=
    exists_norm_prime_of_root (p := 5) (r := 3) hr_five
  let a : P := toP g hgI
  have haN : normP a = 5 := by
    unfold normP a toP
    have h := abs_N_repD hgI.ne_zero
    rw [hgabs, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  refine ⟨a, haN, ?_⟩
  intro x hx
  -- normP x is 5 or 25
  rcases normP_prime_or_sq x with ⟨q, hq, hqN⟩
  have hq5 : q = 5 := by
    rcases hqN with h | h
    · rw [h] at hx
      rcases (Nat.dvd_prime hq).mp hx with h1 | h5
      · omega
      · exact h5.symm
    · rw [h] at hx
      have h5q : 5 ∣ q := by
        have h5p : Nat.Prime 5 := by norm_num
        exact h5p.dvd_of_dvd_pow (n := 2) hx
      rcases (Nat.dvd_prime hq).mp h5q with h1 | h5
      · omega
      · exact h5.symm
  subst hq5
  rcases hqN with h5 | h25
  · -- normP x = 5
    have hxabs : |N x.1| = 5 := by
      unfold normP at h5
      rw [Int.abs_eq_natAbs, h5]; norm_num
    have hker : evalR 5 3 hr_five x.1 = 0 := evalR_five_eq_zero hxabs
    have hgdvd : g ∣ x.1 := hgker x.1 hker
    have hassoc : Associated g x.1 :=
      associated_of_dvd_of_abs_N_eq (by norm_num : Nat.Prime 5) hgdvd hgabs hxabs
    have hxrep : x.1 = repD g :=
      assoc_InD_eq x.2.1 (repD_InD hgI.ne_zero)
        (hassoc.symm.trans (repD_assoc hgI.ne_zero))
    apply Subtype.ext
    change x.1 = repD g
    exact hxrep
  · -- normP x = 25 impossible
    exfalso
    have hxN : N x.1 = 25 := by
      unfold normP at h25
      have hpos : 0 < N x.1 := N_pos_of_InD x.2.1
      have h := h25
      rw [Int.natAbs_eq_iff] at h
      rcases h with h | h
      · exact_mod_cast h
      · omega
    have hxdvd : x.1 ∣ (25 : R) := by
      have h := z_dvd_natAbs_N x.1
      unfold normP at h25
      rw [h25] at h
      exact_mod_cast h
    have hprime : Prime x.1 := UniqueFactorizationMonoid.irreducible_iff_prime.mp x.2.2
    have hxdvd5 : x.1 ∣ (5 : R) := by
      have h25eq : (25 : R) = (5 : R) * (5 : R) := by norm_num
      rw [h25eq] at hxdvd
      rcases hprime.dvd_or_dvd hxdvd with h | h
      · exact h
      · exact h
    rcases hxdvd5 with ⟨c, hc⟩
    have hN5 : N (5 : R) = 25 := by
      have h5' : (5 : R) = ((5 : ℕ) : R) := by norm_num
      rw [h5', N_natCast_R]; norm_num
    have hNc : N c = 1 := by
      have h := congrArg N hc
      rw [N_mul, hN5, hxN] at h
      have : (25 : ℤ) * N c = 25 * 1 := by simpa using h.symm
      exact mul_left_cancel₀ (by norm_num : (25 : ℤ) ≠ 0) this
    have hcunit : IsUnit c := isUnit_iff_N_abs_eq_one.mpr (by rw [hNc]; norm_num)
    have hassoc : Associated x.1 (5 : R) := by
      rcases hcunit with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [hu]
      exact hc.symm
    exact not_irreducible_five (hassoc.irreducible x.2.2)

end

end T5

namespace T5

open TwistedOpen PhiArith Phi2
open scoped BigOperators

noncomputable section

abbrev Fp (p : ℕ) := {x : P // p ∣ normP x}

lemma dvd_normP_of_dvd_prodNorm_prime_pow {p k : ℕ} (hp : Nat.Prime p) {s : Multiset P}
    (hs : prodNorm s = p ^ k) {x : P} (hx : x ∈ s) : p ∣ normP x := by
  have hdvd : normP x ∣ p ^ k := by
    rw [← hs]
    exact normP_dvd_prodNorm hx
  rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨j, hj, hj_eq⟩
  have hjpos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero] at hj_eq
    have := normP_ge_two x
    omega
  rw [hj_eq]
  exact dvd_pow_self p (by omega : j ≠ 0)

lemma prodNorm_eq_pow_card_of_forall_eq {s : Multiset P} {c : ℕ}
    (h : ∀ x ∈ s, normP x = c) : prodNorm s = c ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [prodNorm]
  | cons x t ih =>
      have hx : normP x = c := h x (by simp)
      have ht : ∀ y ∈ t, normP y = c := fun y hy => h y (by simp [hy])
      rw [prodNorm, Multiset.map_cons, Multiset.prod_cons]
      change normP x * prodNorm t = _
      rw [hx, ih ht, Multiset.card_cons, pow_succ]
      ring

lemma prodNorm_map_val_const {p c : ℕ} (u : Multiset (Fp p))
    (hc : ∀ x : Fp p, normP x.1 = c) :
    prodNorm (u.map Subtype.val) = c ^ u.card := by
  induction u using Multiset.induction_on with
  | empty => simp [prodNorm]
  | cons x u ih =>
      rw [Multiset.map_cons, prodNorm, Multiset.map_cons, Multiset.prod_cons]
      change normP x.1 * prodNorm (u.map Subtype.val) = _
      rw [hc x, ih, Multiset.card_cons, pow_succ]
      ring

def mkFp {p : ℕ} (default : Fp p) (x : P) : Fp p :=
  if h : p ∣ normP x then ⟨x, h⟩ else default

lemma mkFp_val {p : ℕ} (default : Fp p) {x : P} (h : p ∣ normP x) :
    (mkFp default x).1 = x := by
  simp [mkFp, h]

lemma mkFp_eq {p : ℕ} (default : Fp p) {x : P} (h : p ∣ normP x) :
    mkFp default x = ⟨x, h⟩ := by
  apply Subtype.ext
  exact mkFp_val default h

lemma card_solutions_of_normP_const {p k : ℕ} (hp : Nat.Prime p) (default : Fp p)
    (hc : ∀ x : Fp p, normP x.1 = p) :
    Nat.card {s : Multiset P // prodNorm s = p ^ k} = Nat.card (Sym (Fp p) k) := by
  classical
  let toF : {s : Multiset P // prodNorm s = p ^ k} → Sym (Fp p) k := fun s =>
    let t : Multiset (Fp p) := s.1.map (mkFp default)
    have hcard : t.card = k := by
      have hc' : ∀ x ∈ s.1, normP x = p := by
        intro x hx
        have hd := dvd_normP_of_dvd_prodNorm_prime_pow hp s.2 hx
        have := hc (mkFp default x)
        rwa [mkFp_val default hd] at this
      have hpow : prodNorm s.1 = p ^ s.1.card := prodNorm_eq_pow_card_of_forall_eq hc'
      have hpk : p ^ s.1.card = p ^ k := by rw [← hpow, s.2]
      have hcard0 : s.1.card = k := Nat.pow_right_injective hp.two_le hpk
      simpa [t, Multiset.card_map] using hcard0
    Sym.mk t hcard
  let fromF : Sym (Fp p) k → {s : Multiset P // prodNorm s = p ^ k} := fun t =>
    ⟨t.1.map Subtype.val, by rw [prodNorm_map_val_const t.1 hc, t.2]⟩
  have left : Function.LeftInverse fromF toF := by
    intro s
    apply Subtype.ext
    change (s.1.map (mkFp default)).map Subtype.val = s.1
    rw [Multiset.map_map]
    have hcongr : Multiset.map (Subtype.val ∘ mkFp default) s.1 = Multiset.map id s.1 := by
      apply Multiset.map_congr rfl
      intro x hx
      have hd := dvd_normP_of_dvd_prodNorm_prime_pow hp s.2 hx
      simp [Function.comp_apply, mkFp_val default hd]
    rw [hcongr, Multiset.map_id]
  have right : Function.RightInverse fromF toF := by
    intro t
    apply Subtype.ext
    change (t.1.map Subtype.val).map (mkFp default) = t.1
    rw [Multiset.map_map]
    have hcongr : Multiset.map (mkFp default ∘ Subtype.val) t.1 = Multiset.map id t.1 := by
      apply Multiset.map_congr rfl
      intro x hx
      simp [Function.comp_apply, mkFp_eq default x.2]
    rw [hcongr, Multiset.map_id]
  exact Nat.card_congr ⟨toF, fromF, left, right⟩

lemma card_solutions_of_normP_sq {p k : ℕ} (hp : Nat.Prime p) (default : Fp p)
    (hc : ∀ x : Fp p, normP x.1 = p ^ 2) :
    Nat.card {s : Multiset P // prodNorm s = p ^ k} =
      if Even k then Nat.card (Sym (Fp p) (k / 2)) else 0 := by
  classical
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hev : Even (2 * m) := ⟨m, by omega⟩
    rw [if_pos hev]
    have hdiv : (2 * m) / 2 = m := Nat.mul_div_cancel_left m (by norm_num)
    rw [hdiv]
    let toF : {s : Multiset P // prodNorm s = p ^ (2 * m)} → Sym (Fp p) m := fun s =>
      let t : Multiset (Fp p) := s.1.map (mkFp default)
      have hcard : t.card = m := by
        have hc' : ∀ x ∈ s.1, normP x = p ^ 2 := by
          intro x hx
          have hd := dvd_normP_of_dvd_prodNorm_prime_pow hp s.2 hx
          have := hc (mkFp default x)
          rwa [mkFp_val default hd] at this
        have hpow : prodNorm s.1 = (p ^ 2) ^ s.1.card :=
          prodNorm_eq_pow_card_of_forall_eq hc'
        have hpk' : p ^ (2 * s.1.card) = p ^ (2 * m) := by
          calc p ^ (2 * s.1.card) = (p ^ 2) ^ s.1.card := by rw [pow_mul]
            _ = prodNorm s.1 := hpow.symm
            _ = p ^ (2 * m) := s.2
        have hcard0 : s.1.card = m := by
          have := Nat.pow_right_injective hp.two_le hpk'
          omega
        simpa [t, Multiset.card_map] using hcard0
      Sym.mk t hcard
    let fromF : Sym (Fp p) m → {s : Multiset P // prodNorm s = p ^ (2 * m)} := fun t =>
      ⟨t.1.map Subtype.val, by
        rw [prodNorm_map_val_const t.1 hc, t.2, ← pow_mul]⟩
    have left : Function.LeftInverse fromF toF := by
      intro s
      apply Subtype.ext
      change (s.1.map (mkFp default)).map Subtype.val = s.1
      rw [Multiset.map_map]
      have hcongr : Multiset.map (Subtype.val ∘ mkFp default) s.1 = Multiset.map id s.1 := by
        apply Multiset.map_congr rfl
        intro x hx
        have hd := dvd_normP_of_dvd_prodNorm_prime_pow hp s.2 hx
        simp [Function.comp_apply, mkFp_val default hd]
      rw [hcongr, Multiset.map_id]
    have right : Function.RightInverse fromF toF := by
      intro t
      apply Subtype.ext
      change (t.1.map Subtype.val).map (mkFp default) = t.1
      rw [Multiset.map_map]
      have hcongr : Multiset.map (mkFp default ∘ Subtype.val) t.1 = Multiset.map id t.1 := by
        apply Multiset.map_congr rfl
        intro x hx
        simp [Function.comp_apply, mkFp_eq default x.2]
      rw [hcongr, Multiset.map_id]
    exact Nat.card_congr ⟨toF, fromF, left, right⟩
  · -- k = 2*m+1
    have hodd : ¬ Even (2 * m + 1) := by
      intro h
      rcases h with ⟨r, hr⟩
      omega
    rw [if_neg hodd]
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun s => ?_⟩
    by_cases hzero : s.1 = 0
    · have hprod1 : prodNorm s.1 = 1 := by rw [hzero]; simp [prodNorm]
      have hpk : p ^ (2 * m + 1) = 1 := by rw [← s.2, hprod1]
      have hle : p ≤ p ^ (2 * m + 1) := by
        rw [pow_succ]
        simpa [mul_comm] using Nat.le_mul_of_pos_right p (pow_pos hp.pos (2 * m))
      have hp2 : 2 ≤ p := hp.two_le
      omega
    · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hzero
      have hpow : prodNorm s.1 = (p ^ 2) ^ s.1.card :=
        prodNorm_eq_pow_card_of_forall_eq
          (fun y hy => hc ⟨y, dvd_normP_of_dvd_prodNorm_prime_pow hp s.2 hy⟩)
      have hpk' : p ^ (2 * s.1.card) = p ^ (2 * m + 1) := by
        calc p ^ (2 * s.1.card) = (p ^ 2) ^ s.1.card := by rw [pow_mul]
          _ = prodNorm s.1 := hpow.symm
          _ = p ^ (2 * m + 1) := s.2
      have := Nat.pow_right_injective hp.two_le hpk'
      omega

end

end T5

namespace T5

open TwistedOpen PhiArith Phi2
open scoped BigOperators

noncomputable section

lemma split_Fp {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hchi : chi5 p = 1) :
    ∃ e : Fp p ≃ Fin 2, ∀ x : Fp p, normP x.1 = p := by
  classical
  obtain ⟨a, b, hab, haN, hbN, hall⟩ := split_classes hp2 hp5 hchi
  have hnorm : ∀ x : Fp p, normP x.1 = p := by
    intro x
    rcases hall x.1 x.2 with h | h
    · rw [h]; exact haN
    · rw [h]; exact hbN
  let toFun : Fp p → Fin 2 := fun x => if x.1 = a then 0 else 1
  let invFun : Fin 2 → Fp p := fun i =>
    if i = 0 then ⟨a, by simp [normP, haN]⟩
    else ⟨b, by simp [normP, hbN]⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, hnorm⟩
  · intro x
    apply Subtype.ext
    rcases hall x.1 x.2 with h | h
    · simp [toFun, invFun, h]
    · have hba : b ≠ a := Ne.symm hab
      simp [toFun, invFun, h, hba]
  · intro i
    fin_cases i
    · simp [toFun, invFun]
    · have hba : b ≠ a := Ne.symm hab
      simp [toFun, invFun, hba]

lemma inert_Fp {p : ℕ} [Fact p.Prime] (hchi : chi5 p = -1) :
    ∃ e : Fp p ≃ Unit, ∀ x : Fp p, normP x.1 = p ^ 2 := by
  classical
  obtain ⟨a, haN, hall⟩ := inert_class hchi
  have hnorm : ∀ x : Fp p, normP x.1 = p ^ 2 := by
    intro x
    rw [hall x.1 x.2]
    simp [normP, haN]
  let invFun : Unit → Fp p := fun _ =>
    ⟨a, by simp [normP, haN]⟩
  refine ⟨⟨fun _ => (), invFun, ?_, ?_⟩, hnorm⟩
  · intro x
    apply Subtype.ext
    exact (hall x.1 x.2).symm
  · intro u
    cases u
    rfl

lemma ramified_Fp :
    ∃ e : Fp 5 ≃ Unit, ∀ x : Fp 5, normP x.1 = 5 := by
  classical
  obtain ⟨a, haN, hall⟩ := ramified_class
  have hnorm : ∀ x : Fp 5, normP x.1 = 5 := by
    intro x
    rw [hall x.1 x.2]
    exact haN
  let invFun : Unit → Fp 5 := fun _ =>
    ⟨a, by rw [haN]⟩
  refine ⟨⟨fun _ => (), invFun, ?_, ?_⟩, hnorm⟩
  · intro x
    apply Subtype.ext
    exact (hall x.1 x.2).symm
  · intro u
    cases u
    rfl

lemma natCard_sym_card {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) :
    Nat.card (Sym α k) = (Fintype.card α + k - 1).choose k := by
  rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]

lemma choose_two_add_sub_one (k : ℕ) : (2 + k - 1).choose k = k + 1 := by
  have h : 2 + k - 1 = k + 1 := by omega
  rw [h, ← Nat.choose_symm (n := k + 1) (k := k) (by omega)]
  have h1 : k + 1 - k = 1 := by omega
  rw [h1, Nat.choose_one_right]

lemma cMult_split {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hchi : chi5 p = 1) (k : ℕ) :
    cMult (p ^ k) = k + 1 := by
  classical
  obtain ⟨e, hnorm⟩ := split_Fp hp2 hp5 hchi
  letI : Fintype (Fp p) := Fintype.ofEquiv (Fin 2) e.symm
  have hcard : Fintype.card (Fp p) = 2 := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  unfold cMult
  change Nat.card {s : Multiset P // prodNorm s = p ^ k} = k + 1
  rw [card_solutions_of_normP_const Fact.out (e.symm 0) hnorm]
  rw [natCard_sym_card, hcard]
  exact choose_two_add_sub_one k

lemma cMult_inert {p : ℕ} [Fact p.Prime] (hchi : chi5 p = -1) (k : ℕ) :
    cMult (p ^ k) = if Even k then 1 else 0 := by
  classical
  obtain ⟨e, hnorm⟩ := inert_Fp hchi
  letI : Fintype (Fp p) := Fintype.ofEquiv Unit e.symm
  have hcard : Fintype.card (Fp p) = 1 := by
    rw [Fintype.card_congr e, Fintype.card_unit]
  unfold cMult
  change Nat.card {s : Multiset P // prodNorm s = p ^ k} = if Even k then 1 else 0
  rw [card_solutions_of_normP_sq Fact.out (e.symm ()) hnorm]
  by_cases hev : Even k
  · rw [if_pos hev, if_pos hev]
    rw [natCard_sym_card, hcard]
    have h : 1 + k / 2 - 1 = k / 2 := by omega
    rw [h, Nat.choose_self]
  · rw [if_neg hev, if_neg hev]

lemma cMult_ramified (k : ℕ) : cMult (5 ^ k) = 1 := by
  classical
  obtain ⟨e, hnorm⟩ := ramified_Fp
  letI : Fintype (Fp 5) := Fintype.ofEquiv Unit e.symm
  have hcard : Fintype.card (Fp 5) = 1 := by
    rw [Fintype.card_congr e, Fintype.card_unit]
  unfold cMult
  change Nat.card {s : Multiset P // prodNorm s = 5 ^ k} = 1
  rw [card_solutions_of_normP_const (by norm_num : Nat.Prime 5) (e.symm ()) hnorm]
  rw [natCard_sym_card, hcard]
  have h : 1 + k - 1 = k := by omega
  rw [h, Nat.choose_self]

end

end T5

namespace T5

open TwistedOpen PhiArith Phi2
open scoped BigOperators

noncomputable section

lemma cR_le_four_mul (n : ℕ) : cR n ≤ 4 * n := by
  classical
  by_cases hn : n = 0
  · subst hn
    simp [cR_zero]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let s := Nat.sqrt n
  let target := Sigma (fun a : Fin (s + 1) => Fin (a.1 + 1))
  let f : {x : R // InD x ∧ (N x).natAbs = n} → target := fun x => by
    have hx := x.2
    have hInD := hx.1
    have hrepos : 0 ≤ x.1.re := by
      have h1 : 0 < x.1.im := hInD.1
      have h2 : x.1.im ≤ x.1.re := hInD.2
      omega
    have himpos : 0 ≤ x.1.im := le_of_lt hInD.1
    let A := x.1.re.toNat
    let B := x.1.im.toNat
    have hAre : (A : ℤ) = x.1.re := Int.toNat_of_nonneg hrepos
    have hBim : (B : ℤ) = x.1.im := Int.toNat_of_nonneg himpos
    have hBn : (B : ℤ) ≤ (A : ℤ) := by
      rw [hAre, hBim]; exact hInD.2
    have hBA : B ≤ A := by exact_mod_cast hBn
    have hNpos : 0 < N x.1 := N_pos_of_InD hInD
    have hNn : N x.1 = (n : ℤ) := by
      have h := hx.2
      rw [Int.natAbs_eq_iff] at h
      rcases h with h | h
      · exact h
      · omega
    have hAA_int : (A : ℤ) * (A : ℤ) ≤ (n : ℤ) := by
      have hNform := N_def_apply x.1
      rw [← hAre, ← hBim] at hNform
      rw [← hNn, hNform]
      have hA0 : (0 : ℤ) ≤ A := by exact_mod_cast Nat.zero_le A
      have hB0 : (0 : ℤ) ≤ B := by exact_mod_cast Nat.zero_le B
      have hBAn : (0 : ℤ) ≤ (A : ℤ) - B := by omega
      nlinarith [mul_nonneg hB0 hBAn]
    have hAA : A * A ≤ n := by exact_mod_cast hAA_int
    have hAle : A ≤ s := by
      rw [show s = Nat.sqrt n from rfl]
      exact Nat.le_sqrt.mpr hAA
    exact ⟨⟨A, Nat.lt_succ_of_le hAle⟩, ⟨B, Nat.lt_succ_of_le hBA⟩⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hAeq : x.1.re.toNat = y.1.re.toNat := by
      have := congrArg (fun z : target => z.1.1) hxy
      exact this
    have hBeq : x.1.im.toNat = y.1.im.toNat := by
      have := congrArg (fun z : target => z.2.1) hxy
      exact this
    have hxrepos : 0 ≤ x.1.re := by
      have h1 : 0 < x.1.im := x.2.1.1
      have h2 : x.1.im ≤ x.1.re := x.2.1.2
      omega
    have hyrepos : 0 ≤ y.1.re := by
      have h1 : 0 < y.1.im := y.2.1.1
      have h2 : y.1.im ≤ y.1.re := y.2.1.2
      omega
    have hximpos : 0 ≤ x.1.im := le_of_lt x.2.1.1
    have hyimpos : 0 ≤ y.1.im := le_of_lt y.2.1.1
    have hre : x.1.re = y.1.re := by
      have h1 : (x.1.re.toNat : ℤ) = x.1.re := Int.toNat_of_nonneg hxrepos
      have h2 : (y.1.re.toNat : ℤ) = y.1.re := Int.toNat_of_nonneg hyrepos
      rw [← h1, ← h2, hAeq]
    have him : x.1.im = y.1.im := by
      have h1 : (x.1.im.toNat : ℤ) = x.1.im := Int.toNat_of_nonneg hximpos
      have h2 : (y.1.im.toNat : ℤ) = y.1.im := Int.toNat_of_nonneg hyimpos
      rw [← h1, ← h2, hBeq]
    exact QuadraticAlgebra.ext hre him
  have hcard_le : Nat.card {x : R // InD x ∧ (N x).natAbs = n} ≤ Nat.card target :=
    Nat.card_le_card_of_injective f hf_inj
  have htarget : Nat.card target ≤ 4 * n := by
    rw [Nat.card_eq_fintype_card]
    have htarget_eq : Fintype.card target = ∑ a : Fin (s + 1), (a.1 + 1) := by
      dsimp only [target]
      rw [Fintype.card_sigma]
      simp
    rw [htarget_eq]
    have hle1 := Finset.sum_le_card_nsmul Finset.univ
      (fun a : Fin (s + 1) => a.1 + 1) (s + 1) (by
        intro a ha
        omega)
    rw [Finset.card_univ, Fintype.card_fin] at hle1
    have hle2 : (s + 1) • (s + 1) = (s + 1) * (s + 1) := by
      simp
    have hs2 : s * s ≤ n := Nat.sqrt_le n
    have hsle : s ≤ n := by
      by_cases hs0 : s = 0
      · omega
      · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
        nlinarith [hs2, hs1]
    have hsquares : (s + 1) * (s + 1) ≤ 4 * n := by nlinarith [hs2, hsle, hnpos]
    exact le_trans hle1 hsquares
  unfold cR
  exact le_trans hcard_le htarget

end

end T5

namespace T5

open TwistedOpen PhiArith Phi2
open scoped BigOperators

noncomputable section

def aR : ArithmeticFunction ℝ :=
  ⟨fun n => (cR n : ℝ) * ((n : ℝ)⁻¹) ^ 3, by simp [cR_zero]⟩

lemma aR_apply (n : ℕ) : aR n = (cR n : ℝ) * ((n : ℝ)⁻¹) ^ 3 := rfl

lemma aR_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : Nat.Coprime m n) :
    aR (m * n) = aR m * aR n := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hc := cR_mul hmpos hnpos hmn
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [aR_apply, hc, Nat.cast_mul, mul_inv]
  ring

lemma aR_isMultiplicative : aR.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · simp [aR_apply, cR_one]
  · intro m n hm hn hmn
    exact aR_mul hm hn hmn

lemma summable_aR_norm : Summable (fun n : ℕ => ‖aR n‖) := by
  have hsum : Summable (fun n : ℕ => 4 * ((n : ℝ)⁻¹) ^ 2) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num : 1 < 2)
    have h2 : Summable (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) := by
      refine h.congr ?_
      intro n
      rw [inv_pow]
    exact h2.mul_left 4
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hsum
  intro n
  have hc := cR_le_four_mul n
  have hcR : (0 : ℝ) ≤ cR n := by positivity
  have hnn : 0 ≤ ((n : ℝ)⁻¹) ^ 3 := by positivity
  simp only [aR_apply, ArithmeticFunction.coe_mk, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hcR, abs_of_nonneg hnn]
  by_cases hn : n = 0
  · simp [hn, cR_zero]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hcast : (cR n : ℝ) ≤ 4 * n := by exact_mod_cast hc
    calc (cR n : ℝ) * ((n : ℝ)⁻¹) ^ 3 ≤ (4 * n : ℝ) * ((n : ℝ)⁻¹) ^ 3 := by
          gcongr
      _ = 4 * ((n : ℝ)⁻¹) ^ 2 := by
          field_simp [hnR.ne']

lemma summable_Sall_weight :
    Summable (fun x : {x : R // InD x} => ((N x.1 : ℝ)⁻¹) ^ 3) := by
  have hprod : Summable (fun p : {m : ℕ // 0 < m} × Rprim =>
      ((p.1.1 : ℝ)⁻¹) ^ 6 * ((N p.2.1 : ℝ)⁻¹) ^ 3) := by
    refine Summable.mul_of_nonneg summable_zeta6_pos summable_W_prim ?_ ?_
    · intro m
      have hm : (0 : ℝ) ≤ m.1 := by positivity
      exact pow_nonneg (inv_nonneg.mpr hm) 6
    · intro d
      have hN : (0 : ℝ) < (N d.1 : ℝ) := by exact_mod_cast N_pos_of_InD d.2.1
      exact pow_nonneg (inv_nonneg.mpr (le_of_lt hN)) 3
  have hcomp : Summable (fun p : {m : ℕ // 0 < m} × Rprim =>
      ((N (inDEquiv.symm p).1 : ℝ)⁻¹) ^ 3) := by
    refine hprod.congr ?_
    intro p
    obtain ⟨⟨m, hm⟩, ⟨d, hd, hp⟩⟩ := p
    change ((m : ℝ)⁻¹) ^ 6 * ((N d : ℝ)⁻¹) ^ 3 = ((N (((m : ℕ) : R) * d) : ℝ)⁻¹) ^ 3
    rw [weight_natCast_mul m d (N_pos_of_InD hd)]
  have h := (Equiv.summable_iff inDEquiv.symm
    (f := fun x : {x : R // InD x} => ((N x.1 : ℝ)⁻¹) ^ 3)).mp ?_
  · exact h
  · simpa [Function.comp_def] using hcomp

def fiberEquiv (c : ℕ) :
    {x : {x : R // InD x} // (N (x.1 : R)).natAbs = c} ≃
      {x : R // InD x ∧ (N x).natAbs = c} where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv x := rfl
  right_inv x := rfl

lemma N_eq_natCast_of_abs_eq {x : R} (hx : InD x) {c : ℕ} (h : (N x).natAbs = c) :
    N x = (c : ℤ) := by
  have hpos : 0 < N x := N_pos_of_InD hx
  rw [Int.natAbs_eq_iff] at h
  rcases h with h | h
  · exact h
  · omega

lemma Sall_eq_tsum_aR : Sall = ∑' n : ℕ, aR n := by
  unfold Sall
  have hsum := summable_Sall_weight
  have hfiber := hsum.hasSum.tsum_fiberwise
    (fun x : {x : R // InD x} => (N x.1).natAbs)
  rw [← hfiber.tsum_eq]
  apply tsum_congr
  intro c
  change (∑' b : {x : {x : R // InD x} // (N x.1).natAbs = c},
    ((N b.1.1 : ℝ)⁻¹) ^ 3) = aR c
  let e : {x : R // InD x ∧ (N x).natAbs = c} ≃
      {x : {x : R // InD x} // (N x.1).natAbs = c} := (fiberEquiv c).symm
  rw [← Equiv.tsum_eq e (fun b : {x : {x : R // InD x} // (N x.1).natAbs = c} =>
    ((N b.1.1 : ℝ)⁻¹) ^ 3)]
  have hconst : ∀ x : {x : R // InD x ∧ (N x).natAbs = c},
      ((N x.1 : ℝ)⁻¹) ^ 3 = ((c : ℝ)⁻¹) ^ 3 := by
    intro x
    have hN := N_eq_natCast_of_abs_eq x.2.1 x.2.2
    rw [hN]
    push_cast
    ring
  have hsummand : ∀ x : {x : R // InD x ∧ (N x).natAbs = c},
      ((N (e x).1.1 : ℝ)⁻¹) ^ 3 = ((c : ℝ)⁻¹) ^ 3 := by
    intro x
    simpa [e, fiberEquiv] using hconst x
  rw [tsum_congr hsummand]
  rw [tsum_const]
  simp only [aR_apply, cR]
  rw [nsmul_eq_mul]

lemma aR_eulerProduct :
    ∏' p : Nat.Primes, (∑' e : ℕ, aR (p.1 ^ e)) = ∑' n : ℕ, aR n :=
  aR_isMultiplicative.eulerProduct_tprod summable_aR_norm

end

end T5

namespace T5

open TwistedOpen PhiArith Phi2
open scoped BigOperators

noncomputable section

lemma inv_pow_cube_natCast_pow {p e : ℕ} (hp : p ≠ 0) :
    ((((p ^ e : ℕ) : ℝ)⁻¹)) ^ 3 = (((p : ℝ)⁻¹) ^ 3) ^ e := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [Nat.cast_pow, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
  congr 1
  ring

lemma aR_prime_pow (p e : ℕ) (hp : p ≠ 0) :
    aR (p ^ e) = (cR (p ^ e) : ℝ) * ((((p : ℝ)⁻¹) ^ 3) ^ e) := by
  rw [aR_apply, inv_pow_cube_natCast_pow hp]

def evenEquiv : ℕ ≃ {e : ℕ // Even e} where
  toFun m := ⟨m + m, ⟨m, rfl⟩⟩
  invFun e := e.1 / 2
  left_inv m := by
    change (m + m) / 2 = m
    omega
  right_inv e := by
    apply Subtype.ext
    rcases e.2 with ⟨m, hm⟩
    change (e.1 / 2) + (e.1 / 2) = e.1
    rw [hm]
    have h : (m + m) / 2 = m := by omega
    rw [h]

lemma tsum_even_geometric (x : ℝ) (hx : ‖x‖ < 1) :
    (∑' e : ℕ, (if Even e then (1 : ℝ) else 0) * x ^ e) = (1 - x ^ 2)⁻¹ := by
  have hsupp : Function.support (fun e : ℕ => (if Even e then (1 : ℝ) else 0) * x ^ e) ⊆
      {e : ℕ | Even e} := by
    intro e he
    simp only [Set.mem_setOf_eq]
    by_contra h
    exact he (by simp [h])
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  change (∑' e : {e : ℕ // Even e},
    (if Even (e : ℕ) then (1 : ℝ) else 0) * x ^ (e : ℕ)) = (1 - x ^ 2)⁻¹
  have heq : ∀ e : {e : ℕ // Even e},
      (if Even (e : ℕ) then (1 : ℝ) else 0) * x ^ (e : ℕ) = x ^ (e : ℕ) := by
    intro e
    rw [if_pos e.2, one_mul]
  rw [tsum_congr heq]
  rw [← Equiv.tsum_eq evenEquiv (fun e : {e : ℕ // Even e} => x ^ (e : ℕ))]
  have h2 : ∀ m : ℕ, x ^ ((evenEquiv m : ℕ)) = (x ^ 2) ^ m := by
    intro m
    change x ^ (m + m) = (x ^ 2) ^ m
    rw [pow_add, pow_two, mul_pow]
  rw [tsum_congr h2]
  have hx2 : ‖x ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  rw [tsum_geometric_of_norm_lt_one hx2]

end

end T5

namespace T5

open TwistedOpen PhiArith Phi2
open scoped BigOperators

noncomputable section

def localX (p : ℕ) : ℝ := ((p : ℝ)⁻¹) ^ 3

lemma localX_nonneg (p : ℕ) : 0 ≤ localX p := by
  unfold localX; positivity

lemma localX_lt_one {p : ℕ} (hp : Nat.Prime p) : ‖localX p‖ < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hinv0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hinvlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hx0 : 0 ≤ localX p := localX_nonneg p
  have hxlt : localX p < 1 := by
    unfold localX
    exact pow_lt_one₀ hinv0 hinvlt (by norm_num : 3 ≠ 0)
  rw [Real.norm_eq_abs, abs_of_nonneg hx0]
  exact hxlt

lemma localX_lt_one' {p : ℕ} (hp : Nat.Prime p) : localX p < 1 := by
  have h := localX_lt_one hp
  rw [Real.norm_eq_abs, abs_of_nonneg (localX_nonneg p)] at h
  exact h

lemma one_div_sq_eq_inv_mul (x : ℝ) (h : 1 - x ≠ 0) :
    1 / (1 - x) ^ 2 = (1 - x)⁻¹ * (1 - x)⁻¹ := by
  field_simp [h]

lemma inv_mul_inv_one_sub_sq (x : ℝ) (h1 : 1 - x ≠ 0) (h2 : 1 + x ≠ 0) :
    (1 - x ^ 2)⁻¹ = (1 - x)⁻¹ * (1 + x)⁻¹ := by
  have hsq : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [hsq, mul_inv]

lemma tsum_aR_split {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hchi : chi5 p = 1) :
    (∑' e : ℕ, aR (p ^ e)) =
      (1 - localX p)⁻¹ * (1 - (chi5 p : ℝ) * localX p)⁻¹ := by
  have hp : Nat.Prime p := Fact.out
  let x := localX p
  have hr : ‖x‖ < 1 := localX_lt_one hp
  have hx0 : 0 ≤ x := localX_nonneg p
  have hxlt : x < 1 := localX_lt_one' hp
  have h1x : (1 - x) ≠ 0 := by linarith
  have hc : ∀ e : ℕ, cR (p ^ e) = e + 1 := by
    intro e
    rw [card_cR_eq_cMult, cMult_split hp2 hp5 hchi e]
  have hsummand : ∀ e : ℕ, aR (p ^ e) = ((e + 1 : ℕ) : ℝ) * x ^ e := by
    intro e
    rw [aR_prime_pow p e hp.ne_zero]
    change (cR (p ^ e) : ℝ) * x ^ e = _
    rw [hc e]
  rw [tsum_congr hsummand]
  have hchoose : ∀ e : ℕ, ((e + 1 : ℕ) : ℝ) * x ^ e =
      ((e + 1).choose 1 : ℝ) * x ^ e := by
    intro e
    rw [Nat.choose_one_right]
  rw [tsum_congr hchoose]
  rw [tsum_choose_mul_geometric_of_norm_lt_one 1 hr]
  simp only [hchi, Int.cast_one, one_mul]
  have hpow : (1 - x) ^ (1 + 1) = (1 - x) ^ 2 := by norm_num
  rw [hpow]
  exact one_div_sq_eq_inv_mul x h1x

lemma tsum_aR_inert {p : ℕ} [Fact p.Prime] (hchi : chi5 p = -1) :
    (∑' e : ℕ, aR (p ^ e)) =
      (1 - localX p)⁻¹ * (1 - (chi5 p : ℝ) * localX p)⁻¹ := by
  have hp : Nat.Prime p := Fact.out
  let x := localX p
  have hr : ‖x‖ < 1 := localX_lt_one hp
  have hx0 : 0 ≤ x := localX_nonneg p
  have hxlt : x < 1 := localX_lt_one' hp
  have h1x : (1 - x) ≠ 0 := by linarith
  have h1px : (1 + x) ≠ 0 := by linarith
  have hc : ∀ e : ℕ, cR (p ^ e) = if Even e then 1 else 0 := by
    intro e
    rw [card_cR_eq_cMult, cMult_inert hchi e]
  have hsummand : ∀ e : ℕ, aR (p ^ e) =
      (if Even e then (1 : ℝ) else 0) * x ^ e := by
    intro e
    rw [aR_prime_pow p e hp.ne_zero]
    change (cR (p ^ e) : ℝ) * x ^ e = _
    rw [hc e]
    by_cases he : Even e <;> simp [he]
  rw [tsum_congr hsummand]
  rw [tsum_even_geometric x hr]
  simp only [hchi, Int.cast_neg, Int.cast_one]
  rw [inv_mul_inv_one_sub_sq x h1x h1px]
  simp [x]

lemma tsum_aR_five :
    (∑' e : ℕ, aR (5 ^ e)) =
      (1 - localX 5)⁻¹ * (1 - (chi5 5 : ℝ) * localX 5)⁻¹ := by
  have hp : Nat.Prime 5 := by norm_num
  let x := localX 5
  have hr : ‖x‖ < 1 := localX_lt_one hp
  have hc : ∀ e : ℕ, cR (5 ^ e) = 1 := by
    intro e
    rw [card_cR_eq_cMult, cMult_ramified e]
  have hsummand : ∀ e : ℕ, aR (5 ^ e) = x ^ e := by
    intro e
    rw [aR_prime_pow 5 e (by norm_num)]
    change (cR (5 ^ e) : ℝ) * x ^ e = _
    rw [hc e]
    simp
  rw [tsum_congr hsummand]
  rw [tsum_geometric_of_norm_lt_one hr]
  simp [chi5_five, x]

lemma aR_local_factor (p : Nat.Primes) :
    (∑' e : ℕ, aR (p.1 ^ e)) =
      (1 - localX p.1)⁻¹ * (1 - (chi5 p.1 : ℝ) * localX p.1)⁻¹ := by
  have hp : Nat.Prime p.1 := p.2
  haveI : Fact (Nat.Prime p.1) := ⟨hp⟩
  by_cases h5 : p.1 = 5
  · rw [h5]
    exact tsum_aR_five
  · have hndvd : ¬ 5 ∣ p.1 := by
      intro hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h5'
      · omega
      · exact h5 h5'.symm
    rcases chi5_eq_one_or_neg_one_of_not_dvd hndvd with hchi | hchi
    · have hp2 : p.1 ≠ 2 := by
        intro h2
        rw [h2] at hchi
        rw [chi5_two] at hchi
        norm_num at hchi
      exact tsum_aR_split hp2 h5 hchi
    · exact tsum_aR_inert hchi

end

end T5

namespace T5

open TwistedOpen PhiArith Phi2 Filter
open scoped BigOperators Topology goldenRatio

noncomputable section

lemma chi5_mul (m n : ℕ) : chi5 (m * n) = chi5 m * chi5 n := by
  rw [← legendreSym_five_eq_chi5 (m * n), ← legendreSym_five_eq_chi5 m,
    ← legendreSym_five_eq_chi5 n]
  have hcast : ((m * n : ℕ) : ℤ) = (m : ℤ) * (n : ℤ) := by push_cast; ring
  rw [hcast]
  exact legendreSym.mul 5 (m : ℤ) (n : ℤ)

lemma chi5_zero : chi5 0 = 0 := by norm_num [chi5]

lemma chi5_one : chi5 1 = 1 := by norm_num [chi5]

lemma abs_chi5_le_one (n : ℕ) : |(chi5 n : ℝ)| ≤ 1 := by
  unfold chi5
  split_ifs <;> norm_num

lemma cpow_neg_three_re (n : ℕ) :
    (((n : ℂ) ^ (-(3 : ℂ))).re) = ((n : ℝ)⁻¹) ^ 3 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hnat : (↑n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
    have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
    rw [Complex.cpow_neg, h3, Complex.cpow_natCast, hnat, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.ofReal_re, inv_pow]

def zeta3Hom : ℕ →*₀ ℝ :=
  { toFun := fun n => ((n : ℝ)⁻¹) ^ 3
    map_zero' := by simp
    map_one' := by simp
    map_mul' := fun m n => by
      rw [Nat.cast_mul, mul_inv]
      ring }

def chi5Hom : ℕ →*₀ ℝ :=
  { toFun := fun n => (chi5 n : ℝ) * ((n : ℝ)⁻¹) ^ 3
    map_zero' := by simp [chi5_zero]
    map_one' := by simp [chi5_one]
    map_mul' := fun m n => by
      rw [chi5_mul m n]
      simp only [Nat.cast_mul, mul_inv]
      push_cast
      ring }

lemma summable_zeta3Hom : Summable (fun n : ℕ => ‖zeta3Hom n‖) := by
  have h := (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num : 1 < 3)
  refine h.congr ?_
  intro n
  change ((n : ℝ) ^ 3)⁻¹ = ‖((n : ℝ)⁻¹) ^ 3‖
  have hnonneg : 0 ≤ ((n : ℝ)⁻¹) ^ 3 := by positivity
  rw [Real.norm_eq_abs, ← inv_pow, abs_of_nonneg hnonneg]

lemma summable_chi5Hom : Summable (fun n : ℕ => ‖chi5Hom n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ summable_zeta3Hom
  intro n
  change ‖(chi5 n : ℝ) * ((n : ℝ)⁻¹) ^ 3‖ ≤ ‖((n : ℝ)⁻¹) ^ 3‖
  have hnonneg : 0 ≤ ((n : ℝ)⁻¹) ^ 3 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg]
  calc |(chi5 n : ℝ)| * ((n : ℝ)⁻¹) ^ 3
      ≤ 1 * ((n : ℝ)⁻¹) ^ 3 := by
        exact mul_le_mul_of_nonneg_right (abs_chi5_le_one n) hnonneg
    _ = ((n : ℝ)⁻¹) ^ 3 := by ring

lemma cpow_three_inv_re (n : ℕ) :
    (((n : ℂ) ^ (3 : ℂ))⁻¹).re = ((n : ℝ)⁻¹) ^ 3 := by
  rw [← Complex.cpow_neg]
  exact cpow_neg_three_re n

lemma riemannZeta_three_re :
    (riemannZeta 3).re = ∑' n : ℕ, ((n : ℝ)⁻¹) ^ 3 := by
  rw [← LSeries_one_eq_riemannZeta (s := 3) (by norm_num)]
  have hsumm : LSeriesSummable (1 : ℕ → ℂ) 3 :=
    LSeriesSummable_one_iff.mpr (by norm_num)
  rw [LSeries, Complex.re_tsum hsumm]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero' (s := 3) (by norm_num) 1 n]
  simp only [Pi.one_apply, one_div]
  exact cpow_three_inv_re n

lemma LSeries_chi5_three_re :
    (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re =
      ∑' n : ℕ, (chi5 n : ℝ) * ((n : ℝ)⁻¹) ^ 3 := by
  have hf0 : (fun n : ℕ => (chi5 n : ℂ)) 0 = 0 := by simp [chi5_zero]
  have hsumm : LSeriesSummable (fun n : ℕ => (chi5 n : ℂ)) 3 := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) ?_ (s := 3) (by norm_num)
    intro n hn
    rw [Complex.norm_intCast]
    exact abs_chi5_le_one n
  rw [LSeries, Complex.re_tsum hsumm]
  apply tsum_congr
  intro n
  rw [LSeries.term_def₀ hf0 3 n]
  have hcast : (chi5 n : ℂ) = ((chi5 n : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.re_ofReal_mul, cpow_neg_three_re]

lemma zeta3_euler :
    ∏' p : Nat.Primes, (1 - localX p.1)⁻¹ = ∑' n : ℕ, ((n : ℝ)⁻¹) ^ 3 := by
  have h := EulerProduct.eulerProduct_completely_multiplicative_tprod summable_zeta3Hom
  simpa [zeta3Hom, localX] using h

lemma chi5_euler :
    ∏' p : Nat.Primes, (1 - (chi5 p.1 : ℝ) * localX p.1)⁻¹ =
      ∑' n : ℕ, (chi5 n : ℝ) * ((n : ℝ)⁻¹) ^ 3 := by
  have h := EulerProduct.eulerProduct_completely_multiplicative_tprod summable_chi5Hom
  simpa [chi5Hom, localX] using h

lemma zeta6R_mul_Rsum_eq :
    Phi2.zeta6R * Phi2.Rsum =
      (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re := by
  have hζmult : Multipliable (fun p : Nat.Primes => (1 - localX p.1)⁻¹) := by
    have h := (EulerProduct.eulerProduct_completely_multiplicative_hasProd
      summable_zeta3Hom).multipliable
    simpa [zeta3Hom, localX] using h
  have hχmult : Multipliable (fun p : Nat.Primes =>
      (1 - (chi5 p.1 : ℝ) * localX p.1)⁻¹) := by
    have h := (EulerProduct.eulerProduct_completely_multiplicative_hasProd
      summable_chi5Hom).multipliable
    simpa [chi5Hom, localX] using h
  have hprod : (∏' p : Nat.Primes,
      ((1 - localX p.1)⁻¹ * (1 - (chi5 p.1 : ℝ) * localX p.1)⁻¹)) =
      (∏' p : Nat.Primes, (1 - localX p.1)⁻¹) *
        ∏' p : Nat.Primes, (1 - (chi5 p.1 : ℝ) * localX p.1)⁻¹ :=
    hζmult.tprod_mul hχmult
  calc Phi2.zeta6R * Phi2.Rsum
      = Sall := Sall_eq.symm
    _ = ∑' n : ℕ, aR n := Sall_eq_tsum_aR
    _ = ∏' p : Nat.Primes, (∑' e : ℕ, aR (p.1 ^ e)) := aR_eulerProduct.symm
    _ = ∏' p : Nat.Primes,
          ((1 - localX p.1)⁻¹ * (1 - (chi5 p.1 : ℝ) * localX p.1)⁻¹) := by
        apply tprod_congr
        intro p
        exact aR_local_factor p
    _ = (∏' p : Nat.Primes, (1 - localX p.1)⁻¹) *
          ∏' p : Nat.Primes, (1 - (chi5 p.1 : ℝ) * localX p.1)⁻¹ := hprod
    _ = (∑' n : ℕ, ((n : ℝ)⁻¹) ^ 3) *
          ∑' n : ℕ, (chi5 n : ℝ) * ((n : ℝ)⁻¹) ^ 3 := by
        rw [zeta3_euler, chi5_euler]
    _ = (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re := by
        rw [← riemannZeta_three_re, ← LSeries_chi5_three_re]

def zetaDedekind3 : ℝ := Phi2.zeta6R * Phi2.Rsum

theorem zetaDedekind3_eq_zeta3_L :
    zetaDedekind3 = (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re :=
  zeta6R_mul_Rsum_eq

theorem thm_phi2_limit :
    Tendsto (fun T : ℝ => Phi2.PhiChamberSum T / T) atTop
      (𝓝 (2 * zetaDedekind3 / Phi2.DeltaPhi)) := by
  have h := Phi2.PhiChamberSum_div_tendsto
  convert h using 2
  unfold zetaDedekind3
  ring

theorem two_zetaDedekind3_div_DeltaPhi_eq_aEtaPhi :
    2 * zetaDedekind3 / Phi2.DeltaPhi = aEtaPhi := by
  unfold zetaDedekind3
  rw [zeta6R_mul_Rsum_eq]
  unfold aEtaPhi Phi2.DeltaPhi
  have hlog : Real.log (φ : ℝ) ≠ 0 := ne_of_gt (Real.log_pos Real.one_lt_goldenRatio)
  field_simp [hlog]

theorem thm_phi2_unconditional :
    Tendsto (fun T : ℝ => Phi2.PhiChamberSum T / T) atTop (𝓝 aEtaPhi) :=
  Phi2.thm_phi2_conditional zeta6R_mul_Rsum_eq

end

end T5
