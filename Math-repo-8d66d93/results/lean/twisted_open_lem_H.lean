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

open MeasureTheory
namespace TwistedOpen

noncomputable def Fterm (m : ℕ) (t : ℝ) : ℂ :=
  ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℝ) * t))

lemma F_eq_tsum (t : ℝ) : F t = ∑' m : ℕ, Fterm m t := rfl

lemma Fterm_norm (m : ℕ) (t : ℝ) : ‖Fterm m t‖ = 1 / (((m+1:ℕ):ℝ)^6) := by
  unfold Fterm
  rw [norm_mul]
  have ha : ‖((((m+1:ℕ):ℝ)^(-6:ℤ):ℝ):ℂ)‖ = 1 / (((m+1:ℕ):ℝ)^6) := by
    have h' : (((m+1:ℕ):ℝ)^(-6:ℤ)) = 1 / (((m+1:ℕ):ℝ)^6) := by
      rw [zpow_neg]; simp [one_div]
    rw [h', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [ha]
  have hb : ‖Complex.exp (2 * Real.pi * Complex.I * (((m+1:ℕ):ℝ) * t))‖ = 1 := by
    have : (2 * (Real.pi : ℂ) * Complex.I * (((m+1:ℕ):ℝ) * t)) =
        ((2 * Real.pi * (((m+1:ℕ):ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hb, mul_one]

lemma summable_inv_pow_nat : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (6:ℕ)) := by
  simpa [Complex.cpow_natCast] using (Complex.summable_one_div_nat_cpow (p := (6:ℂ))).mpr (by norm_num)

lemma summable_inv_pow_add_one : Summable (fun m : ℕ => 1 / (((m+1:ℕ):ℂ)^6)) := by
  simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℂ)^6) 1).mpr summable_inv_pow_nat

lemma summable_real_inv_pow_add_one : Summable (fun m : ℕ => (1 / (((m+1:ℕ):ℝ)^6))) := by
  rw [← Complex.summable_ofReal]
  convert summable_inv_pow_add_one using 2 with m
  push_cast; simp

lemma summable_norm_Fterm (t : ℝ) : Summable (fun m : ℕ => ‖Fterm m t‖) := by
  convert summable_real_inv_pow_add_one using 2 with m
  rw [Fterm_norm]

lemma ofReal_inv_pow (m : ℕ) :
    (((1 / (((m+1:ℕ):ℝ)^6)) : ℝ) : ℂ) = 1 / (((m+1:ℕ):ℂ)^6) := by
  push_cast; simp

lemma inv_pow_complex_re (m : ℕ) :
    (1 / (((m+1:ℕ):ℂ)^6)).re = 1 / (((m+1:ℕ):ℝ)^6) := by
  rw [← ofReal_inv_pow m, Complex.ofReal_re]

lemma tsum_real_inv_pow_add_one_complex :
    (∑' m : ℕ, (1 / (((m+1:ℕ):ℝ)^6) : ℝ)) = (riemannZeta (6:ℂ)).re := by
  have hzeta : riemannZeta (6:ℂ) = ∑' n : ℕ, 1 / (n : ℂ)^6 := zeta_nat_eq_tsum_of_gt_one (by norm_num)
  rw [hzeta]
  have hsplit : (∑' n : ℕ, 1 / (n : ℂ)^6) = ∑' m : ℕ, 1 / (((m+1:ℕ):ℂ)^6) := by
    rw [Summable.tsum_eq_zero_add summable_inv_pow_nat]
    simp
  rw [hsplit, Complex.re_tsum summable_inv_pow_add_one]
  apply tsum_congr
  intro m
  exact (inv_pow_complex_re m).symm

lemma zeta6_im : (riemannZeta (6:ℂ)).im = 0 := by
  simpa using riemannZeta_im_eq_zero_of_one_lt (x := (6:ℝ)) (by norm_num)

lemma zeta6_re_pos : 0 < (riemannZeta (6:ℂ)).re := by
  simpa using riemannZeta_re_pos_of_one_lt (x := (6:ℝ)) (by norm_num)

lemma zeta6_eq_ofReal_re : riemannZeta (6:ℂ) = (((riemannZeta (6:ℂ)).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [zeta6_im, Complex.ofReal_re]

lemma F_zero : F 0 = riemannZeta (6:ℂ) := by
  rw [F_eq_tsum]
  have hzeta : riemannZeta (6:ℂ) = ∑' n : ℕ, 1 / (n : ℂ)^6 := zeta_nat_eq_tsum_of_gt_one (by norm_num)
  have hsplit : (∑' n : ℕ, 1 / (n : ℂ)^6) = ∑' m : ℕ, 1 / (((m+1:ℕ):ℂ)^6) := by
    rw [Summable.tsum_eq_zero_add summable_inv_pow_nat]
    simp
  rw [hzeta, hsplit]
  apply tsum_congr
  intro m
  unfold Fterm
  have h' : (((m+1:ℕ):ℝ)^(-6:ℤ)) = 1 / (((m+1:ℕ):ℝ)^6) := by
    rw [zpow_neg]; simp [one_div]
  rw [h', ← ofReal_inv_pow m]
  -- need exp(2πi*(m+1)*0)=1
  have h0 : (2 * (Real.pi : ℂ) * Complex.I * (((m+1:ℕ):ℝ) * (0:ℝ))) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, mul_one]

lemma F_continuous : Continuous F := by
  rw [show F = fun t => ∑' m : ℕ, Fterm m t from funext F_eq_tsum]
  apply continuous_tsum (u := fun m : ℕ => 1 / (((m+1:ℕ):ℝ)^6))
  · intro m
    unfold Fterm
    fun_prop
  · exact summable_real_inv_pow_add_one
  · intro m t
    rw [Fterm_norm]

lemma zeta6_norm_eq_re : ‖riemannZeta (6:ℂ)‖ = (riemannZeta (6:ℂ)).re := by
  have h : ‖riemannZeta (6:ℂ)‖ = ‖(((riemannZeta (6:ℂ)).re : ℝ) : ℂ)‖ := by
    simpa using congrArg (fun z : ℂ => ‖z‖) zeta6_eq_ofReal_re
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg zeta6_re_pos.le]

lemma F_norm_le (t : ℝ) : ‖F t‖ ≤ ‖riemannZeta (6:ℂ)‖ := by
  rw [F_eq_tsum]
  calc ‖∑' m : ℕ, Fterm m t‖ ≤ ∑' m : ℕ, ‖Fterm m t‖ := norm_tsum_le_tsum_norm (summable_norm_Fterm t)
    _ = ∑' m : ℕ, (1 / (((m+1:ℕ):ℝ)^6)) := by
        apply tsum_congr; intro m; rw [Fterm_norm]
    _ = (riemannZeta (6:ℂ)).re := tsum_real_inv_pow_add_one_complex
    _ = ‖riemannZeta (6:ℂ)‖ := zeta6_norm_eq_re.symm

end TwistedOpen

namespace TwistedOpen

lemma H_continuous (r : ℝ) (P : Finset Pt) : Continuous (H r P) := by
  unfold H
  apply continuous_finsetSum
  intro d hd
  apply Continuous.mul continuous_const
  exact F_continuous.comp (by fun_prop)

lemma H_zero (r : ℝ) (P : Finset Pt) :
    H r P (0, 0) = riemannZeta (6:ℂ) * (Wsum r P : ℂ) := by
  unfold H Wsum
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp [F_zero]
  ring

lemma H_norm_le (r : ℝ) (P : Finset Pt) (hpos : ∀ d ∈ P, 0 ≤ wO r d) (x : ℝ × ℝ) :
    ‖H r P x‖ ≤ ‖riemannZeta (6:ℂ)‖ * Wsum r P := by
  unfold H Wsum
  calc ‖∑ d ∈ P, ((wO r d : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1 : ℝ) + (x.2 : ℝ) * (d.2 : ℝ))‖
      ≤ ∑ d ∈ P, ‖((wO r d : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1 : ℝ) + (x.2 : ℝ) * (d.2 : ℝ))‖ :=
        norm_sum_le P _
    _ ≤ ∑ d ∈ P, wO r d * ‖riemannZeta (6:ℂ)‖ := by
        apply Finset.sum_le_sum
        intro d hd
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos d hd)]
        exact mul_le_mul_of_nonneg_left (F_norm_le _) (hpos d hd)
    _ = (∑ d ∈ P, wO r d) * ‖riemannZeta (6:ℂ)‖ := by rw [Finset.sum_mul]
    _ = ‖riemannZeta (6:ℂ)‖ * ∑ d ∈ P, wO r d := by ring

end TwistedOpen

namespace TwistedOpen

lemma integral_exp_int_mul (n : ℤ) (hn : n ≠ 0) :
    (∫ x in Set.Ioc (0:ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) = 0 := by
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]
    simp [Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hn]
  have hcongr : (∫ x in (0:ℝ)..1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)))
      = ∫ x in (0:ℝ)..1, Complex.exp (c * (x : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x _
    rw [hcdef]
  rw [hcongr, integral_exp_mul_complex hc]
  have hexp : Complex.exp (c * (1:ℝ)) = 1 := by
    rw [hcdef]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((1:ℝ) : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  have hexp0 : Complex.exp (c * (0:ℝ)) = 1 := by simp
  rw [hexp, hexp0]
  simp

lemma char_term_integral_zero (m : ℕ) (d : Pt) (hd : d ≠ 0) :
    (∫ z in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * ((m+1:ℕ):ℂ) *
        (((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) : ℂ))) = 0 := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  set n1 : ℤ := ((m+1:ℕ) : ℤ) * d.1 with hn1
  set n2 : ℤ := ((m+1:ℕ) : ℤ) * d.2 with hn2
  let f : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (n1 : ℂ) * (x : ℂ))
  let g : ℝ → ℂ := fun y => Complex.exp (2 * Real.pi * Complex.I * (n2 : ℂ) * (y : ℂ))
  have hfg : (fun z : ℝ × ℝ => Complex.exp (2 * Real.pi * Complex.I * ((m+1:ℕ):ℂ) *
        (((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) : ℂ))) = fun z => f z.1 * g z.2 := by
    ext z
    simp only [f, g, hn1, hn2]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfg, setIntegral_prod_mul f g (Set.Ioc (0:ℝ) 1) (Set.Ioc (0:ℝ) 1)]
  by_cases h1 : n1 = 0
  · have hm : (((m+1:ℕ):ℤ) ≠ 0) := by omega
    have hd1 : d.1 = 0 := by
      rw [hn1] at h1
      exact (mul_eq_zero.mp h1).resolve_left hm
    have hd2 : d.2 ≠ 0 := by
      intro hd2
      apply hd
      ext
      · exact hd1
      · exact hd2
    have h2 : n2 ≠ 0 := by rw [hn2]; exact mul_ne_zero hm hd2
    have hg : (∫ x in Set.Ioc (0:ℝ) 1, g x) = 0 := integral_exp_int_mul n2 h2
    rw [hg, mul_zero]
  · have hf : (∫ x in Set.Ioc (0:ℝ) 1, f x) = 0 := integral_exp_int_mul n1 h1
    rw [hf, zero_mul]

lemma Fterm_lin_integral_zero (m : ℕ) (d : Pt) (hd : d ≠ 0) :
    (∫ z in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1,
      Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) = 0 := by
  have hpt : ∀ z : ℝ × ℝ, Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) =
      (((1 / (((m+1:ℕ):ℝ)^6)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((m+1:ℕ):ℂ) *
          (((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) : ℂ)) := by
    intro z
    unfold Fterm
    have h' : (((m+1:ℕ):ℝ)^(-6:ℤ)) = 1 / (((m+1:ℕ):ℝ)^6) := by
      rw [zpow_neg]; simp [one_div]
    rw [h']
    push_cast
    ring_nf
  simp_rw [hpt]
  rw [integral_const_mul, char_term_integral_zero m d hd, mul_zero]

end TwistedOpen

namespace TwistedOpen

lemma F_lin_integral_zero (d : Pt) (hd : d ≠ 0) :
    (∫ z in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1,
      F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) = 0 := by
  classical
  let S : Set (ℝ × ℝ) := Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1
  have hvolS : volume S = 1 := by
    simp [S, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc]
  change ∫ z, F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) ∂(volume.restrict S) = 0
  have hfun : (fun z : ℝ × ℝ => F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) =
      fun z : ℝ × ℝ => ∑' m : ℕ, Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) := by
    funext z; exact F_eq_tsum _
  rw [hfun]
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable
      (fun z : ℝ × ℝ => Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)))
      (volume.restrict S) := by
    intro m
    apply Continuous.aestronglyMeasurable
    unfold Fterm
    fun_prop
  have hlint : ∀ m : ℕ, ∫⁻ z, ‖Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))‖ₑ
      ∂(volume.restrict S) = ENNReal.ofReal (1 / (((m+1:ℕ):ℝ)^6)) := by
    intro m
    have hconst : ∀ z : ℝ × ℝ, ‖Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))‖ₑ =
        ENNReal.ofReal (1 / (((m+1:ℕ):ℝ)^6)) := by
      intro z
      rw [← ofReal_norm, Fterm_norm]
    calc ∫⁻ z, ‖Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))‖ₑ ∂(volume.restrict S)
        = ∫⁻ z, ENNReal.ofReal (1 / (((m+1:ℕ):ℝ)^6)) ∂(volume.restrict S) := by simp_rw [hconst]
      _ = ENNReal.ofReal (1 / (((m+1:ℕ):ℝ)^6)) := by
          rw [lintegral_const, Measure.restrict_apply_univ, hvolS, mul_one]
  have hne : (∑' m : ℕ, ∫⁻ z, ‖Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))‖ₑ
      ∂(volume.restrict S)) ≠ ⊤ := by
    rw [tsum_congr hlint, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) summable_real_inv_pow_add_one]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum (f := fun (m : ℕ) (z : ℝ × ℝ) => Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)))
      (μ := volume.restrict S) hmeas hne]
  have hzero : ∀ m : ℕ, (∫ z : ℝ × ℝ in S, Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) = 0 := by
    intro m
    exact Fterm_lin_integral_zero m d hd
  simp [hzero]

end TwistedOpen

namespace TwistedOpen

lemma H_integral_zero (r : ℝ) (P : Finset Pt) (hne : ∀ d ∈ P, d ≠ 0) :
    (∫ z in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1, H r P z) = 0 := by
  classical
  let S : Set (ℝ × ℝ) := Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1
  change ∫ z, H r P z ∂(volume.restrict S) = 0
  unfold H
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro d hd
    have hcont : Continuous (fun z : ℝ × ℝ => ((wO r d : ℝ) : ℂ) *
        F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) := by
      apply Continuous.mul continuous_const
      exact F_continuous.comp (by fun_prop)
    have hcomp : IntegrableOn (fun z : ℝ × ℝ => ((wO r d : ℝ) : ℂ) *
        F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)))
        (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) volume :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hcont.continuousOn
    have hsub : S ⊆ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 := by
      intro z hz
      exact ⟨⟨le_of_lt hz.1.1, hz.1.2⟩, ⟨le_of_lt hz.2.1, hz.2.2⟩⟩
    have hint : Integrable (fun z : ℝ × ℝ => ((wO r d : ℝ) : ℂ) *
        F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) (volume.restrict S) :=
      hcomp.mono_set hsub
    rw [integral_const_mul, F_lin_integral_zero d (hne d hd), mul_zero]
  · intro d hd
    have hcont : Continuous (fun z : ℝ × ℝ => ((wO r d : ℝ) : ℂ) *
        F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) := by
      apply Continuous.mul continuous_const
      exact F_continuous.comp (by fun_prop)
    have hcomp : IntegrableOn (fun z : ℝ × ℝ => ((wO r d : ℝ) : ℂ) *
        F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)))
        (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) volume :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hcont.continuousOn
    have hsub : S ⊆ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 := by
      intro z hz
      exact ⟨⟨le_of_lt hz.1.1, hz.1.2⟩, ⟨le_of_lt hz.2.1, hz.2.2⟩⟩
    exact hcomp.mono_set hsub

end TwistedOpen

namespace TwistedOpen

lemma F_add_int (t : ℝ) (n : ℤ) : F (t + (n : ℝ)) = F t := by
  rw [F_eq_tsum, F_eq_tsum]
  apply tsum_congr
  intro m
  unfold Fterm
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((((m+1:ℕ):ℝ) : ℂ) * ((t + (n : ℝ)) : ℂ))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((((m+1:ℕ):ℝ) : ℂ) * (t : ℂ))) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(((m+1:ℕ) : ℤ) * n), ?_⟩
    push_cast
    ring
  rw [Complex.ofReal_add, hexp]

lemma H_add_int (r : ℝ) (P : Finset Pt) (x : ℝ × ℝ) (n : Pt) :
    H r P (x.1 + (n.1 : ℝ), x.2 + (n.2 : ℝ)) = H r P x := by
  unfold H
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  have hlin : ((x.1 + (n.1 : ℝ)) * (d.1 : ℝ) + (x.2 + (n.2 : ℝ)) * (d.2 : ℝ)) =
      (x.1 * (d.1 : ℝ) + x.2 * (d.2 : ℝ)) + ((n.1 * d.1 + n.2 * d.2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hlin, F_add_int]

end TwistedOpen

namespace TwistedOpen

lemma isReduced_ne_zero {r Δ : ℝ} {d : Pt} (hd : IsReduced r Δ d) : d ≠ 0 := by
  unfold IsReduced at hd
  have h1 : 1 ≤ d.2 := hd.1
  intro h
  have : d.2 = 0 := by rw [h]; rfl
  omega

lemma isReduced_wO_nonneg {r Δ : ℝ} (hr : 0 < r) {d : Pt} (hd : IsReduced r Δ d) :
    0 ≤ wO r d := by
  unfold IsReduced at hd
  obtain ⟨hd0, hch, hprim, hth, hthle⟩ := hd
  have hd0r : (0:ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have hd1 : (0:ℝ) < (d.1 : ℝ) := by
    have : r * (d.2 : ℝ) < (d.1 : ℝ) := hch
    nlinarith [mul_pos hr hd0r]
  have hQ : 0 < Q r d := by
    unfold Q
    have h1 : 0 < (d.1 : ℝ) - r * (d.2 : ℝ) := by linarith
    have h2 : 0 < (d.1 : ℝ) + r * (d.2 : ℝ) := by nlinarith [mul_pos hr hd0r]
    have hq : ((d.1 : ℝ))^2 - r^2 * ((d.2 : ℝ))^2 =
        ((d.1:ℝ) - r * (d.2:ℝ)) * ((d.1:ℝ) + r * (d.2:ℝ)) := by ring
    rw [hq]
    positivity
  unfold wO
  positivity

/-- Finite-family version of the kernel lemma (supplementary; the paper's `lem:H` sums over
all reduced directions and is proved below as `lem_H` for `Hinf`). -/
theorem lem_H_finite (r Δ : ℝ) (hr : 0 < r) (P : Finset Pt)
    (hP : ∀ d ∈ P, IsReduced r Δ d) :
    Continuous (H r P) ∧
    (∀ (x : ℝ × ℝ) (n : Pt), H r P (x.1 + (n.1 : ℝ), x.2 + (n.2 : ℝ)) = H r P x) ∧
    (∫ x in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1, H r P x) = 0 ∧
    H r P (0, 0) = riemannZeta (6:ℂ) * (Wsum r P : ℂ) ∧
    (∀ x : ℝ × ℝ, ‖H r P x‖ ≤ (riemannZeta (6:ℂ)).re * Wsum r P) := by
  have hne : ∀ d ∈ P, d ≠ 0 := fun d hd => isReduced_ne_zero (hP d hd)
  have hpos : ∀ d ∈ P, 0 ≤ wO r d := fun d hd => isReduced_wO_nonneg hr (hP d hd)
  refine ⟨H_continuous r P, H_add_int r P, H_integral_zero r P hne, H_zero r P, ?_⟩
  intro x
  have h := H_norm_le r P hpos x
  rwa [zeta6_norm_eq_re] at h

end TwistedOpen

open MeasureTheory Filter Topology
namespace TwistedOpen

lemma isReduced_impossible_of_nonpos {r Δ : ℝ} (hΔ : Δ ≤ 0) (d : Pt)
    (hd : IsReduced r Δ d) : False := by
  unfold IsReduced at hd
  have h1 : 0 < vartheta r d := hd.2.2.2.1
  have h2 : vartheta r d ≤ Δ := hd.2.2.2.2
  linarith

lemma tanh_sq_complement (Δ : ℝ) :
    1 - (Real.tanh Δ) ^ 2 = 1 / (Real.cosh Δ) ^ 2 := by
  have hc : 0 < Real.cosh Δ := Real.cosh_pos Δ
  have hcne : (Real.cosh Δ) ^ 2 ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  field_simp [hcne]
  have h := Real.cosh_sq_sub_sinh_sq Δ
  nlinarith

lemma reduced_Q_ge {r Δ : ℝ} (hr : 0 < r) (_hΔ : 0 < Δ) {d : Pt} (hd : IsReduced r Δ d) :
    Q r d ≥ ((d.1 : ℝ) ^ 2) / (Real.cosh Δ) ^ 2 := by
  unfold IsReduced at hd
  obtain ⟨hd0, hch, hprim, hrap0, hraple⟩ := hd
  have hd2 : (0:ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have hd1 : (0:ℝ) < (d.1 : ℝ) := by
    have : r * (d.2 : ℝ) < (d.1 : ℝ) := hch
    nlinarith [mul_pos hr hd2]
  set x : ℝ := r * (d.2 : ℝ) / (d.1 : ℝ) with hxdef
  have hx0 : 0 < x := div_pos (mul_pos hr hd2) hd1
  have hx1 : x < 1 := by
    rw [hxdef, div_lt_one hd1]
    exact hch
  have hxI : x ∈ Set.Ioo (-1) 1 := ⟨by linarith, hx1⟩
  have hthI : Real.tanh Δ ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh Δ, Real.tanh_lt_one Δ⟩
  have hrap_eq : Real.artanh x = vartheta r d := rfl
  have hle_art : Real.artanh x ≤ Real.artanh (Real.tanh Δ) := by
    rw [Real.artanh_tanh Δ]
    rw [hrap_eq]
    exact hraple
  have hxle : x ≤ Real.tanh Δ := (Real.artanh_le_artanh_iff hxI hthI).mp hle_art
  have hxle_sq : x ^ 2 ≤ (Real.tanh Δ) ^ 2 := pow_le_pow_left₀ hx0.le hxle 2
  have hcomp := tanh_sq_complement Δ
  have hcosh_pos : 0 < Real.cosh Δ := Real.cosh_pos Δ
  have hQeq : Q r d = (d.1 : ℝ)^2 * (1 - x^2) := by
    unfold Q
    rw [hxdef]
    field_simp [ne_of_gt hd1]
  have hx2lt : x ^ 2 < 1 := by nlinarith
  have h1x : 1 - x ^ 2 ≥ 1 - (Real.tanh Δ)^2 := by linarith
  have h1xpos : 0 < 1 - x ^ 2 := by nlinarith
  have h1x' : 1 - x ^ 2 ≥ 1 / (Real.cosh Δ)^2 := by
    rw [← hcomp]; exact h1x
  rw [hQeq]
  calc (d.1 : ℝ)^2 * (1 - x ^ 2) ≥ (d.1 : ℝ)^2 * (1 / (Real.cosh Δ)^2) :=
        mul_le_mul_of_nonneg_left h1x' (sq_nonneg _)
    _ = (d.1 : ℝ)^2 / (Real.cosh Δ)^2 := by ring

end TwistedOpen

namespace TwistedOpen

lemma reduced_w_bound {r Δ : ℝ} (hr : 0 < r) (hΔ : 0 < Δ) {d : Pt} (hd : IsReduced r Δ d) :
    wO r d ≤ (64 * (Real.cosh Δ)^6 / (min r 1)^3) *
      ((1 / (1 + |(d.1 : ℝ)|)^3) * (1 / (1 + |(d.2 : ℝ)|)^3)) := by
  have hd' := hd
  unfold IsReduced at hd
  obtain ⟨hd0, hch, hprim, hrap0, hraple⟩ := hd
  have hd2 : (0:ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have hd1 : (0:ℝ) < (d.1 : ℝ) := by
    have : r * (d.2 : ℝ) < (d.1 : ℝ) := hch
    nlinarith [mul_pos hr hd2]
  have hd1ge1 : (1:ℝ) ≤ (d.1 : ℝ) := by
    have : (1:ℤ) ≤ d.1 := by
      have hposZ : (0:ℤ) < d.1 := by exact_mod_cast hd1
      omega
    exact_mod_cast this
  have hQ := reduced_Q_ge hr hΔ hd'
  have hcosh_pos : 0 < Real.cosh Δ := Real.cosh_pos Δ
  have hbase_pos : 0 < (d.1 : ℝ)^2 / (Real.cosh Δ)^2 := by positivity
  have hQpos : 0 < Q r d := lt_of_lt_of_le hbase_pos hQ
  have hQ3le : (Q r d)^3 ≥ (((d.1 : ℝ)^2 / (Real.cosh Δ)^2))^3 :=
    pow_le_pow_left₀ hbase_pos.le hQ 3
  have hQ3pos : 0 < (((d.1 : ℝ)^2 / (Real.cosh Δ)^2))^3 := by positivity
  have hstep1 : wO r d ≤ 1 / (((d.1 : ℝ)^2 / (Real.cosh Δ)^2))^3 := by
    unfold wO
    have hinv : (Q r d)⁻¹ ^ 3 = 1 / (Q r d)^3 := by
      rw [inv_pow]; ring
    rw [hinv]
    exact one_div_le_one_div_of_le hQ3pos hQ3le
  have hstep2 : 1 / (((d.1 : ℝ)^2 / (Real.cosh Δ)^2))^3 =
      (Real.cosh Δ)^6 / (d.1 : ℝ)^6 := by
    field_simp [ne_of_gt hd1, ne_of_gt hcosh_pos]
  rw [hstep2] at hstep1
  have hden : (1 + (d.1 : ℝ))^6 ≤ 64 * (d.1 : ℝ)^6 := by
    have h2 : 1 + (d.1 : ℝ) ≤ 2 * (d.1 : ℝ) := by linarith
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (d.1 : ℝ)) h2 6
    have h' : (2 * (d.1 : ℝ))^6 = 64 * (d.1 : ℝ)^6 := by ring
    rwa [h'] at h
  have hd6pos : 0 < (d.1 : ℝ)^6 := pow_pos hd1 6
  have hdenpos : 0 < (1 + (d.1 : ℝ))^6 := pow_pos (by linarith) 6
  have hstep3 : (Real.cosh Δ)^6 / (d.1 : ℝ)^6 ≤
      64 * (Real.cosh Δ)^6 / (1 + (d.1 : ℝ))^6 := by
    rw [div_le_div_iff₀ hd6pos hdenpos]
    have hc6 : 0 ≤ (Real.cosh Δ)^6 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hden hc6]
  have hstep4 : wO r d ≤ 64 * (Real.cosh Δ)^6 / (1 + (d.1 : ℝ))^6 :=
    le_trans hstep1 hstep3
  -- compare with product
  set m : ℝ := min r 1 with hmdef
  have hmpos : 0 < m := lt_min hr zero_lt_one
  have hmler : m ≤ r := min_le_left _ _
  have hmle1 : m ≤ 1 := min_le_right _ _
  have hmd2 : m * (d.2 : ℝ) < (d.1 : ℝ) := by
    have : m * (d.2 : ℝ) ≤ r * (d.2 : ℝ) := mul_le_mul_of_nonneg_right hmler hd2.le
    linarith
  have hcompd : m * (1 + (d.2 : ℝ)) ≤ 1 + (d.1 : ℝ) := by nlinarith
  have hratio : m / (1 + (d.1 : ℝ)) ≤ 1 / (1 + (d.2 : ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have habs1 : |(d.1 : ℝ)| = (d.1 : ℝ) := abs_of_pos hd1
  have habs2 : |(d.2 : ℝ)| = (d.2 : ℝ) := abs_of_pos hd2
  have hprod : (1 / (1 + |(d.1 : ℝ)|)^3) * (1 / (1 + |(d.2 : ℝ)|)^3) =
      (1 / (1 + (d.1 : ℝ))^3) * (1 / (1 + (d.2 : ℝ))^3) := by rw [habs1, habs2]
  have hm3pos : 0 < m^3 := pow_pos hmpos 3
  have hcomp_prod : m^3 / (1 + (d.1 : ℝ))^6 ≤
      (1 / (1 + (d.1 : ℝ))^3) * (1 / (1 + (d.2 : ℝ))^3) := by
    have hsq : (m / (1 + (d.1 : ℝ)))^3 ≤ (1 / (1 + (d.2 : ℝ)))^3 :=
      pow_le_pow_left₀ (div_nonneg hmpos.le (by linarith)) hratio 3
    have hleft : (m / (1 + (d.1 : ℝ)))^3 = m^3 / (1 + (d.1 : ℝ))^3 := by field_simp
    have hright : (1 / (1 + (d.2 : ℝ)))^3 = 1 / (1 + (d.2 : ℝ))^3 := by field_simp
    rw [hleft, hright] at hsq
    calc m^3 / (1 + (d.1 : ℝ))^6
        = (1 / (1 + (d.1 : ℝ))^3) * (m^3 / (1 + (d.1 : ℝ))^3) := by
            field_simp
      _ ≤ (1 / (1 + (d.1 : ℝ))^3) * (1 / (1 + (d.2 : ℝ))^3) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
  have h1d1_pos : 0 < 1 + (d.1 : ℝ) := by linarith
  have hstep5 : 64 * (Real.cosh Δ)^6 / (1 + (d.1 : ℝ))^6 ≤
      (64 * (Real.cosh Δ)^6 / m^3) * (m^3 / (1 + (d.1 : ℝ))^6) := by
    have hm3ne : m^3 ≠ 0 := ne_of_gt hm3pos
    have hdenne : (1 + (d.1 : ℝ))^6 ≠ 0 := ne_of_gt hdenpos
    have heq : (64 * (Real.cosh Δ)^6 / m^3) * (m^3 / (1 + (d.1 : ℝ))^6) =
        64 * (Real.cosh Δ)^6 / (1 + (d.1 : ℝ))^6 := by
      field_simp [hm3ne, hdenne]
    exact le_of_eq heq.symm
  calc wO r d ≤ 64 * (Real.cosh Δ)^6 / (1 + (d.1 : ℝ))^6 := hstep4
    _ ≤ (64 * (Real.cosh Δ)^6 / m^3) * (m^3 / (1 + (d.1 : ℝ))^6) := hstep5
    _ ≤ (64 * (Real.cosh Δ)^6 / m^3) *
        ((1 / (1 + (d.1 : ℝ))^3) * (1 / (1 + (d.2 : ℝ))^3)) := by
          apply mul_le_mul_of_nonneg_left hcomp_prod (by positivity)
    _ = (64 * (Real.cosh Δ)^6 / (min r 1)^3) *
        ((1 / (1 + |(d.1 : ℝ)|)^3) * (1 / (1 + |(d.2 : ℝ)|)^3)) := by
          rw [hprod]

end TwistedOpen

namespace TwistedOpen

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
    Summable (fun p : Pt => (1 / (1 + |(p.1 : ℝ)|) ^ 3) *
      (1 / (1 + |(p.2 : ℝ)|) ^ 3)) := by
  have hpos : ∀ p : Pt, 0 ≤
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

lemma summable_wO_reduced (r Δ : ℝ) (hr : 0 < r) :
    Summable (fun d : {d : Pt // IsReduced r Δ d} => wO r d.1) := by
  classical
  by_cases hΔ : 0 < Δ
  · have hmaj : Summable (fun p : Pt => (64 * (Real.cosh Δ)^6 / (min r 1)^3) *
        ((1 / (1 + |(p.1 : ℝ)|)^3) * (1 / (1 + |(p.2 : ℝ)|)^3))) :=
      summable_hfun_prod.mul_left _
    have hind : Summable (fun p : Pt => if IsReduced r Δ p then wO r p else 0) := by
      refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hmaj
      · by_cases hp : IsReduced r Δ p
        · simp only [if_pos hp]
          exact isReduced_wO_nonneg hr hp
        · simp [hp]
      · by_cases hp : IsReduced r Δ p
        · simp only [if_pos hp]
          exact reduced_w_bound hr hΔ hp
        · simp only [if_neg hp]
          positivity
    have h := hind.subtype (fun p : Pt => IsReduced r Δ p)
    refine h.congr (fun d => ?_)
    simp [d.2]
  · have hle : Δ ≤ 0 := le_of_not_gt hΔ
    have : IsEmpty {d : Pt // IsReduced r Δ d} :=
      ⟨fun d => isReduced_impossible_of_nonpos hle d.1 d.2⟩
    exact Summable.of_finite

end TwistedOpen

namespace TwistedOpen

/-- The dual-torus kernel summed over the full infinite family of reduced directions. -/
noncomputable def Hinf (r Δ : ℝ) (x : ℝ × ℝ) : ℂ :=
  ∑' d : {d : Pt // IsReduced r Δ d},
    (((wO r d.1 : ℝ) : ℂ)) * F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))

/-- The total reduced-direction weight `W = Σ_O w_O` over the infinite family. -/
noncomputable def Winf (r Δ : ℝ) : ℝ :=
  ∑' d : {d : Pt // IsReduced r Δ d}, wO r d.1

lemma wO_reduced_nonneg {r Δ : ℝ} (hr : 0 < r) (d : {d : Pt // IsReduced r Δ d}) :
    0 ≤ wO r d.1 := isReduced_wO_nonneg hr d.2

lemma Hinf_term_continuous (r Δ : ℝ) (d : {d : Pt // IsReduced r Δ d}) :
    Continuous (fun x : ℝ × ℝ => ((wO r d.1 : ℝ) : ℂ) *
      F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))) := by
  apply Continuous.mul continuous_const
  exact F_continuous.comp (by fun_prop)

lemma Hinf_term_norm_le (r Δ : ℝ) (hr : 0 < r) (d : {d : Pt // IsReduced r Δ d})
    (x : ℝ × ℝ) :
    ‖((wO r d.1 : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))‖ ≤
      ‖riemannZeta (6:ℂ)‖ * wO r d.1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wO_reduced_nonneg hr d)]
  calc wO r d.1 * ‖F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))‖
      ≤ wO r d.1 * ‖riemannZeta (6:ℂ)‖ :=
        mul_le_mul_of_nonneg_left (F_norm_le _) (wO_reduced_nonneg hr d)
    _ = ‖riemannZeta (6:ℂ)‖ * wO r d.1 := by ring

lemma Hinf_continuous (r Δ : ℝ) (hr : 0 < r) : Continuous (Hinf r Δ) := by
  unfold Hinf
  apply continuous_tsum
    (u := fun d : {d : Pt // IsReduced r Δ d} => ‖riemannZeta (6:ℂ)‖ * wO r d.1)
  · intro d
    exact Hinf_term_continuous r Δ d
  · exact (summable_wO_reduced r Δ hr).mul_left ‖riemannZeta (6:ℂ)‖
  · intro d x
    exact Hinf_term_norm_le r Δ hr d x

lemma Hinf_norm_le (r Δ : ℝ) (hr : 0 < r) (x : ℝ × ℝ) :
    ‖Hinf r Δ x‖ ≤ ‖riemannZeta (6:ℂ)‖ * Winf r Δ := by
  have hnorm_summ : Summable (fun d : {d : Pt // IsReduced r Δ d} =>
      ‖((wO r d.1 : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))‖) := by
    refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) (fun d => ?_)
      ((summable_wO_reduced r Δ hr).mul_left ‖riemannZeta (6:ℂ)‖)
    exact Hinf_term_norm_le r Δ hr d x
  unfold Hinf Winf
  calc ‖∑' d : {d : Pt // IsReduced r Δ d},
        ((wO r d.1 : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))‖
      ≤ ∑' d : {d : Pt // IsReduced r Δ d},
          ‖((wO r d.1 : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))‖ :=
        norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' d : {d : Pt // IsReduced r Δ d}, ‖riemannZeta (6:ℂ)‖ * wO r d.1 := by
        apply Summable.tsum_le_tsum (fun d => Hinf_term_norm_le r Δ hr d x) hnorm_summ
        exact (summable_wO_reduced r Δ hr).mul_left ‖riemannZeta (6:ℂ)‖
    _ = ‖riemannZeta (6:ℂ)‖ * ∑' d : {d : Pt // IsReduced r Δ d}, wO r d.1 := by
        rw [tsum_mul_left]

lemma Hinf_zero (r Δ : ℝ) :
    Hinf r Δ (0, 0) = riemannZeta (6:ℂ) * (Winf r Δ : ℂ) := by
  unfold Hinf Winf
  have hterm : ∀ d : {d : Pt // IsReduced r Δ d},
      (((wO r d.1 : ℝ) : ℂ)) * F (((0:ℝ) * (d.1.1 : ℝ) + (0:ℝ) * (d.1.2 : ℝ))) =
        (((wO r d.1 : ℝ) : ℂ)) * riemannZeta (6:ℂ) := by
    intro d
    simp [F_zero]
  simp_rw [hterm]
  rw [tsum_mul_right]
  have hsum : (∑' d : {d : Pt // IsReduced r Δ d}, (((wO r d.1 : ℝ) : ℂ))) =
      ((∑' d : {d : Pt // IsReduced r Δ d}, wO r d.1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
  rw [hsum]
  ring

lemma Hinf_add_int (r Δ : ℝ) (x : ℝ × ℝ) (n : Pt) :
    Hinf r Δ (x.1 + (n.1 : ℝ), x.2 + (n.2 : ℝ)) = Hinf r Δ x := by
  unfold Hinf
  apply tsum_congr
  intro d
  congr 1
  have hlin : ((x.1 + (n.1 : ℝ)) * (d.1.1 : ℝ) + (x.2 + (n.2 : ℝ)) * (d.1.2 : ℝ)) =
      (x.1 * (d.1.1 : ℝ) + x.2 * (d.1.2 : ℝ)) +
        ((n.1 * d.1.1 + n.2 * d.1.2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hlin, F_add_int]

lemma Hinf_integral_zero (r Δ : ℝ) (hr : 0 < r) :
    (∫ x in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1, Hinf r Δ x) = 0 := by
  classical
  let S : Set (ℝ × ℝ) := Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1
  have hvolS : volume S = 1 := by
    simp [S, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc]
  let T : {d : Pt // IsReduced r Δ d} → ℝ × ℝ → ℂ :=
    fun d z => ((wO r d.1 : ℝ) : ℂ) *
      F ((z.1 : ℝ) * (d.1.1 : ℝ) + (z.2 : ℝ) * (d.1.2 : ℝ))
  have hT_eq : Hinf r Δ = fun z => ∑' d : {d : Pt // IsReduced r Δ d}, T d z := rfl
  change ∫ z, Hinf r Δ z ∂(volume.restrict S) = 0
  rw [hT_eq]
  have hmeas : ∀ d : {d : Pt // IsReduced r Δ d}, AEStronglyMeasurable (T d) (volume.restrict S) := by
    intro d
    apply Continuous.aestronglyMeasurable
    exact Hinf_term_continuous r Δ d
  have hlint_le : ∀ d : {d : Pt // IsReduced r Δ d},
      ∫⁻ z, ‖T d z‖ₑ ∂(volume.restrict S) ≤ ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * wO r d.1) := by
    intro d
    calc ∫⁻ z, ‖T d z‖ₑ ∂(volume.restrict S)
        ≤ ∫⁻ z, ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * wO r d.1) ∂(volume.restrict S) := by
          apply lintegral_mono
          intro z
          change ‖T d z‖ₑ ≤ ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * wO r d.1)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (Hinf_term_norm_le r Δ hr d z)
      _ = ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * wO r d.1) := by
          rw [lintegral_const, Measure.restrict_apply_univ, hvolS, mul_one]
  have hsum_le : (∑' d : {d : Pt // IsReduced r Δ d},
      ∫⁻ z, ‖T d z‖ₑ ∂(volume.restrict S)) ≤
      ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * Winf r Δ) := by
    calc (∑' d : {d : Pt // IsReduced r Δ d},
          ∫⁻ z, ‖T d z‖ₑ ∂(volume.restrict S))
        ≤ ∑' d : {d : Pt // IsReduced r Δ d},
            ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * wO r d.1) := ENNReal.tsum_le_tsum hlint_le
      _ = ENNReal.ofReal (∑' d : {d : Pt // IsReduced r Δ d},
            ‖riemannZeta (6:ℂ)‖ * wO r d.1) := by
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun d => mul_nonneg (norm_nonneg _) (wO_reduced_nonneg hr d))
            ((summable_wO_reduced r Δ hr).mul_left ‖riemannZeta (6:ℂ)‖)]
      _ = ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * Winf r Δ) := by
          unfold Winf
          rw [tsum_mul_left]
  have hne : (∑' d : {d : Pt // IsReduced r Δ d},
      ∫⁻ z, ‖T d z‖ₑ ∂(volume.restrict S)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
  rw [integral_tsum (f := T) hmeas hne]
  have hzero : ∀ d : {d : Pt // IsReduced r Δ d},
      (∫ z in S, T d z) = 0 := by
    intro d
    have hdne : d.1 ≠ 0 := isReduced_ne_zero d.2
    dsimp [T]
    rw [integral_const_mul, F_lin_integral_zero d.1 hdne, mul_zero]
  simp [hzero]

end TwistedOpen

namespace TwistedOpen

/-- Lemma `lem:H` of `twisted-open.tex` for the full infinite family of reduced directions. -/
theorem lem_H (r Δ : ℝ) (hr : 0 < r) :
    Continuous (Hinf r Δ) ∧
    (∀ (x : ℝ × ℝ) (n : Pt), Hinf r Δ (x.1 + (n.1 : ℝ), x.2 + (n.2 : ℝ)) = Hinf r Δ x) ∧
    (∫ x in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1, Hinf r Δ x) = 0 ∧
    Hinf r Δ (0, 0) = riemannZeta (6:ℂ) * (Winf r Δ : ℂ) ∧
    (∀ x : ℝ × ℝ, ‖Hinf r Δ x‖ ≤ (riemannZeta (6:ℂ)).re * Winf r Δ) := by
  refine ⟨Hinf_continuous r Δ hr, Hinf_add_int r Δ, Hinf_integral_zero r Δ hr, Hinf_zero r Δ, ?_⟩
  intro x
  have h := Hinf_norm_le r Δ hr x
  rwa [zeta6_norm_eq_re] at h

end TwistedOpen
