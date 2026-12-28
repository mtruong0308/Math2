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

/-
  §3 of `results/tex/twisted-open.tex`: the exact reduction and the extremal defect.

  This file sets up the `√D` ladder environment and proves Lemma 3.1 (`lem:f2`),
  together with the summability of the reduced-direction weights needed later.
-/

set_option maxHeartbeats 800000

open Real Filter Classical
open scoped BigOperators

namespace TwistedOpen3

/-- Primitivity of a lattice vector. -/
def primitive (n : ℤ × ℤ) : Prop := Int.gcd n.1 n.2 = 1

/-- The mirror `σ(n₄,n₀)=(n₄,-n₀)`. -/
def sig (n : ℤ × ℤ) : ℤ × ℤ := (n.1, -n.2)

/-- Integer scaling `n ↦ m n`. -/
def scale (m : ℤ) (n : ℤ × ℤ) : ℤ × ℤ := (m * n.1, m * n.2)

/-- The arithmetic setup of the paper: `D > 1` is a non-square integer and
`u + v√D` is a totally positive unit (`u,v > 0`, `u² - D v² = 1`). -/
structure Setup where
  D : ℤ
  hD : 2 ≤ D
  hnsq : ¬ IsSquare D
  u : ℤ
  v : ℤ
  hu : 0 < u
  hv : 0 < v
  hpell : u ^ 2 - D * v ^ 2 = 1

namespace Setup

variable (S : Setup)

/-! ### Basic real and arithmetic quantities -/

noncomputable def r : ℝ := Real.sqrt (S.D : ℝ)

noncomputable def epsr : ℝ := (S.u : ℝ) + S.r * (S.v : ℝ)

noncomputable def Delta : ℝ := Real.log S.epsr

noncomputable def Qr (n : ℤ × ℤ) : ℝ := (n.1 : ℝ) ^ 2 - S.r ^ 2 * (n.2 : ℝ) ^ 2

noncomputable def chamber (n : ℤ × ℤ) : Prop := S.r * |(n.2 : ℝ)| < (n.1 : ℝ)

def Mact (n : ℤ × ℤ) : ℤ × ℤ :=
  (S.u * n.1 + S.D * S.v * n.2, S.v * n.1 + S.u * n.2)

def Minv (n : ℤ × ℤ) : ℤ × ℤ :=
  (S.u * n.1 - S.D * S.v * n.2, -S.v * n.1 + S.u * n.2)

noncomputable def rap (n : ℤ × ℤ) : ℝ :=
  Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ))

noncomputable def Reduced (d : ℤ × ℤ) : Prop :=
  primitive d ∧ S.chamber d ∧ 0 < S.rap d ∧ S.rap d ≤ S.Delta

noncomputable def w (d : ℤ × ℤ) : ℝ := 1 / (S.Qr d) ^ 3

noncomputable def Mpow (k : ℕ) (n : ℤ × ℤ) : ℤ × ℤ := (S.Mact)^[k] n

noncomputable def MinvPow (k : ℕ) (n : ℤ × ℤ) : ℤ × ℤ := (S.Minv)^[k] n

/-! ### Elementary inequalities -/

lemma D_pos : 0 < S.D := by linarith [S.hD]

lemma D_nonneg : (0 : ℝ) ≤ (S.D : ℝ) := by exact_mod_cast (S.D_pos).le

lemma r_pos : 0 < S.r := Real.sqrt_pos.mpr (by exact_mod_cast S.D_pos)

lemma r_sq : S.r ^ 2 = (S.D : ℝ) := Real.sq_sqrt S.D_nonneg

lemma one_lt_r : 1 < S.r := by
  unfold r
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num
  exact_mod_cast (show (1 : ℤ) < S.D by linarith [S.hD])

lemma u_pos_real : (0 : ℝ) < (S.u : ℝ) := by exact_mod_cast S.hu
lemma v_pos_real : (0 : ℝ) < (S.v : ℝ) := by exact_mod_cast S.hv

lemma u_sq_sub_real :
    (S.u : ℝ) ^ 2 - (S.D : ℝ) * (S.v : ℝ) ^ 2 = 1 := by
  exact_mod_cast S.hpell

lemma epsr_gt_one : 1 < S.epsr := by
  have hu1 : (1 : ℝ) ≤ (S.u : ℝ) := by exact_mod_cast S.hu
  have hv1 : (1 : ℝ) ≤ (S.v : ℝ) := by exact_mod_cast S.hv
  have hr1 : 1 < S.r := S.one_lt_r
  unfold epsr
  nlinarith [mul_lt_mul_of_pos_right hr1 S.v_pos_real]

lemma epsr_pos : 0 < S.epsr := by linarith [S.epsr_gt_one]

lemma Delta_pos : 0 < S.Delta := Real.log_pos S.epsr_gt_one

lemma r_mul_v_lt_u : S.r * (S.v : ℝ) < (S.u : ℝ) := by
  have hsq : (S.r * (S.v : ℝ)) ^ 2 < (S.u : ℝ) ^ 2 := by
    have h : (S.r * (S.v : ℝ)) ^ 2 = (S.D : ℝ) * (S.v : ℝ) ^ 2 := by
      rw [mul_pow, S.r_sq]
    rw [h]
    linarith [S.u_sq_sub_real]
  have hx : 0 ≤ S.r * (S.v : ℝ) := mul_nonneg S.r_pos.le S.v_pos_real.le
  have hy : 0 ≤ (S.u : ℝ) := S.u_pos_real.le
  nlinarith [sq_nonneg (S.r * (S.v : ℝ) - (S.u : ℝ)),
    sq_nonneg (S.r * (S.v : ℝ) + (S.u : ℝ))]

lemma u_minus_rv_pos : 0 < (S.u : ℝ) - S.r * (S.v : ℝ) := by
  linarith [S.r_mul_v_lt_u]

lemma epsr_mul_conj : S.epsr * ((S.u : ℝ) - S.r * (S.v : ℝ)) = 1 := by
  unfold epsr
  have h := S.u_sq_sub_real
  have h2 : (S.r * (S.v : ℝ)) ^ 2 = (S.D : ℝ) * (S.v : ℝ) ^ 2 := by
    rw [mul_pow, S.r_sq]
  nlinarith [h, h2]

lemma conj_eq_inv : (S.u : ℝ) - S.r * (S.v : ℝ) = S.epsr⁻¹ := by
  have h := S.epsr_mul_conj
  exact eq_inv_of_mul_eq_one_right h

lemma r_mul_v_div_u_lt_one : S.r * (S.v : ℝ) / (S.u : ℝ) < 1 := by
  rw [div_lt_one S.u_pos_real]
  exact S.r_mul_v_lt_u

lemma r_mul_v_div_u_pos : 0 < S.r * (S.v : ℝ) / (S.u : ℝ) :=
  div_pos (mul_pos S.r_pos S.v_pos_real) S.u_pos_real

lemma Delta_eq_artanh :
    S.Delta = Real.artanh (S.r * (S.v : ℝ) / (S.u : ℝ)) := by
  have hx_mem : S.r * (S.v : ℝ) / (S.u : ℝ) ∈ Set.Icc (-1) 1 := by
    constructor
    · have := S.r_mul_v_div_u_pos
      linarith
    · exact S.r_mul_v_div_u_lt_one.le
  rw [Real.artanh_eq_half_log hx_mem]
  unfold Delta epsr
  have hu_ne : (S.u : ℝ) ≠ 0 := ne_of_gt S.u_pos_real
  have hden_ne : 1 - S.r * (S.v : ℝ) / (S.u : ℝ) ≠ 0 := by
    have := S.r_mul_v_div_u_lt_one
    linarith
  have hratio :
      (1 + S.r * (S.v : ℝ) / (S.u : ℝ)) /
        (1 - S.r * (S.v : ℝ) / (S.u : ℝ))
        = ((S.u : ℝ) + S.r * (S.v : ℝ)) ^ 2 := by
    rw [div_eq_iff hden_ne]
    field_simp [hu_ne]
    have hconj : ((S.u : ℝ) + S.r * (S.v : ℝ)) *
        ((S.u : ℝ) - S.r * (S.v : ℝ)) = 1 := S.epsr_mul_conj
    have hcalc : ((S.u : ℝ) + S.r * (S.v : ℝ)) ^ 2 *
          ((S.u : ℝ) - S.r * (S.v : ℝ)) = ((S.u : ℝ) + S.r * (S.v : ℝ)) := by
      calc ((S.u : ℝ) + S.r * (S.v : ℝ)) ^ 2 *
            ((S.u : ℝ) - S.r * (S.v : ℝ))
          = ((S.u : ℝ) + S.r * (S.v : ℝ)) *
            (((S.u : ℝ) + S.r * (S.v : ℝ)) *
              ((S.u : ℝ) - S.r * (S.v : ℝ))) := by ring
        _ = ((S.u : ℝ) + S.r * (S.v : ℝ)) := by rw [hconj, mul_one]
    exact hcalc.symm
  rw [hratio]
  have heps_pos : 0 < (S.u : ℝ) + S.r * (S.v : ℝ) := S.epsr_pos
  rw [Real.log_pow]
  ring

/-! ### Matrix action and quadratic form -/

lemma Mact_Minv (n : ℤ × ℤ) : S.Mact (S.Minv n) = n := by
  ext
  · simp only [Mact, Minv]
    calc S.u * (S.u * n.1 - S.D * S.v * n.2) +
          S.D * S.v * (-S.v * n.1 + S.u * n.2)
        = n.1 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.1 := by rw [S.hpell, mul_one]
  · simp only [Mact, Minv]
    calc S.v * (S.u * n.1 - S.D * S.v * n.2) +
          S.u * (-S.v * n.1 + S.u * n.2)
        = n.2 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.2 := by rw [S.hpell, mul_one]

lemma Minv_Mact (n : ℤ × ℤ) : S.Minv (S.Mact n) = n := by
  ext
  · simp only [Mact, Minv]
    calc S.u * (S.u * n.1 + S.D * S.v * n.2) -
          S.D * S.v * (S.v * n.1 + S.u * n.2)
        = n.1 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.1 := by rw [S.hpell, mul_one]
  · simp only [Mact, Minv]
    calc -S.v * (S.u * n.1 + S.D * S.v * n.2) +
          S.u * (S.v * n.1 + S.u * n.2)
        = n.2 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.2 := by rw [S.hpell, mul_one]

lemma Qr_Mact (n : ℤ × ℤ) : S.Qr (S.Mact n) = S.Qr n := by
  unfold Qr Mact
  push_cast
  rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
  calc
    ((S.u : ℝ) * n.1 + (S.D : ℝ) * (S.v : ℝ) * n.2) ^ 2 -
        (S.D : ℝ) * ((S.v : ℝ) * n.1 + (S.u : ℝ) * n.2) ^ 2
      = ((S.u : ℝ) ^ 2 - (S.D : ℝ) * (S.v : ℝ) ^ 2) *
          ((n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2) := by ring
    _ = (n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2 := by
      rw [S.u_sq_sub_real]; ring

lemma Qr_Minv (n : ℤ × ℤ) : S.Qr (S.Minv n) = S.Qr n := by
  unfold Qr Minv
  push_cast
  rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
  calc
    ((S.u : ℝ) * n.1 - (S.D : ℝ) * (S.v : ℝ) * n.2) ^ 2 -
        (S.D : ℝ) * (-(S.v : ℝ) * n.1 + (S.u : ℝ) * n.2) ^ 2
      = ((S.u : ℝ) ^ 2 - (S.D : ℝ) * (S.v : ℝ) ^ 2) *
          ((n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2) := by ring
    _ = (n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2 := by
      rw [S.u_sq_sub_real]; ring

lemma Qr_sig (n : ℤ × ℤ) : S.Qr (sig n) = S.Qr n := by
  unfold Qr sig
  push_cast
  ring

lemma Qr_scale (m : ℤ) (n : ℤ × ℤ) :
    S.Qr (scale m n) = (m : ℝ) ^ 2 * S.Qr n := by
  unfold Qr scale
  push_cast
  ring

lemma chamber_sig_iff (n : ℤ × ℤ) : S.chamber (sig n) ↔ S.chamber n := by
  unfold chamber sig
  push_cast
  rw [abs_neg]

/-! ### Chamber and rapidity -/

lemma chamber_iff (n : ℤ × ℤ) :
    S.chamber n ↔ 0 < (n.1 : ℝ) + S.r * (n.2 : ℝ) ∧
      0 < (n.1 : ℝ) - S.r * (n.2 : ℝ) := by
  unfold chamber
  constructor
  · intro h
    constructor
    · have h1 : -(S.r * (n.2 : ℝ)) ≤ S.r * |(n.2 : ℝ)| := by
        have := neg_abs_le (n.2 : ℝ)
        nlinarith [mul_le_mul_of_nonneg_left this S.r_pos.le]
      linarith
    · have h1 : S.r * (n.2 : ℝ) ≤ S.r * |(n.2 : ℝ)| := by
        apply mul_le_mul_of_nonneg_left _ S.r_pos.le
        exact le_abs_self _
      linarith
  · intro h
    have hpos : 0 < (n.1 : ℝ) := by
      nlinarith [abs_nonneg (n.2 : ℝ), mul_nonneg S.r_pos.le (abs_nonneg (n.2 : ℝ))]
    have hlt : -(n.1 : ℝ) < S.r * (n.2 : ℝ) ∧ S.r * (n.2 : ℝ) < (n.1 : ℝ) := by
      constructor <;> linarith
    have habs : |S.r * (n.2 : ℝ)| < (n.1 : ℝ) := abs_lt.mpr hlt
    rwa [abs_mul, abs_of_pos S.r_pos] at habs

lemma chamber_components_pos {n : ℤ × ℤ} (hn : S.chamber n) :
    0 < (n.1 : ℝ) + S.r * (n.2 : ℝ) ∧ 0 < (n.1 : ℝ) - S.r * (n.2 : ℝ) :=
  (S.chamber_iff n).mp hn

lemma chamber_n4_pos {n : ℤ × ℤ} (hn : S.chamber n) : 0 < (n.1 : ℝ) := by
  have h := S.chamber_components_pos hn
  nlinarith [abs_nonneg (n.2 : ℝ), mul_nonneg S.r_pos.le (abs_nonneg (n.2 : ℝ))]

lemma Qr_pos {n : ℤ × ℤ} (hn : S.chamber n) : 0 < S.Qr n := by
  unfold Qr
  have h := S.chamber_components_pos hn
  have hsq : ((n.1 : ℝ) ^ 2 - S.r ^ 2 * (n.2 : ℝ) ^ 2) =
      ((n.1 : ℝ) + S.r * (n.2 : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by ring
  rw [hsq]
  exact mul_pos h.1 h.2

lemma rap_eq_log {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap n = (1 / 2) * Real.log (((n.1 : ℝ) + S.r * (n.2 : ℝ)) /
      ((n.1 : ℝ) - S.r * (n.2 : ℝ))) := by
  unfold rap
  have hc := S.chamber_components_pos hn
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hmem : S.r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hn4]; linarith [hc.2]
    · rw [div_le_iff₀ hn4]; linarith [hc.1]
  rw [Real.artanh_eq_half_log hmem]
  congr 2
  field_simp [ne_of_gt hn4]

lemma chamber_Mact {n : ℤ × ℤ} (hn : S.chamber n) : S.chamber (S.Mact n) := by
  rw [S.chamber_iff] at hn ⊢
  constructor
  · have h : ((S.Mact n).1 : ℝ) + S.r * ((S.Mact n).2 : ℝ) =
        S.epsr * ((n.1 : ℝ) + S.r * (n.2 : ℝ)) := by
      unfold Mact epsr; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.epsr_pos hn.1
  · have h : ((S.Mact n).1 : ℝ) - S.r * ((S.Mact n).2 : ℝ) =
        ((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by
      unfold Mact; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.u_minus_rv_pos hn.2

lemma chamber_Minv {n : ℤ × ℤ} (hn : S.chamber n) : S.chamber (S.Minv n) := by
  rw [S.chamber_iff] at hn ⊢
  constructor
  · have h : ((S.Minv n).1 : ℝ) + S.r * ((S.Minv n).2 : ℝ) =
        ((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) + S.r * (n.2 : ℝ)) := by
      unfold Minv; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.u_minus_rv_pos hn.1
  · have h : ((S.Minv n).1 : ℝ) - S.r * ((S.Minv n).2 : ℝ) =
        S.epsr * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by
      unfold Minv epsr; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.epsr_pos hn.2

lemma rap_Mact {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.Mact n) = S.rap n + S.Delta := by
  have hc := S.chamber_components_pos hn
  have hch : S.chamber (S.Mact n) := S.chamber_Mact hn
  rw [S.rap_eq_log hch, S.rap_eq_log hn]
  have h1 : ((S.Mact n).1 : ℝ) + S.r * ((S.Mact n).2 : ℝ) =
      S.epsr * ((n.1 : ℝ) + S.r * (n.2 : ℝ)) := by
    unfold Mact epsr; push_cast
    rw [← S.r_sq]; ring
  have h2 : ((S.Mact n).1 : ℝ) - S.r * ((S.Mact n).2 : ℝ) =
      ((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by
    unfold Mact; push_cast
    rw [← S.r_sq]; ring
  have hp1 : 0 < (n.1 : ℝ) + S.r * (n.2 : ℝ) := hc.1
  have hp2 : 0 < (n.1 : ℝ) - S.r * (n.2 : ℝ) := hc.2
  have hratio : (S.epsr * ((n.1 : ℝ) + S.r * (n.2 : ℝ))) /
        (((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ))) =
      S.epsr ^ 2 * (((n.1 : ℝ) + S.r * (n.2 : ℝ)) /
        ((n.1 : ℝ) - S.r * (n.2 : ℝ))) := by
    rw [S.conj_eq_inv]
    field_simp [ne_of_gt S.epsr_pos, ne_of_gt hp1, ne_of_gt hp2]
  rw [h1, h2, hratio]
  have heps_ne : S.epsr ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt S.epsr_pos)
  have hrne : ((n.1 : ℝ) + S.r * (n.2 : ℝ)) /
      ((n.1 : ℝ) - S.r * (n.2 : ℝ)) ≠ 0 := by
    apply div_ne_zero <;> linarith
  rw [Real.log_mul heps_ne hrne, Real.log_pow]
  unfold Delta
  ring

lemma rap_Minv {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.Minv n) = S.rap n - S.Delta := by
  have hch : S.chamber (S.Minv n) := S.chamber_Minv hn
  have h1 := S.rap_Mact hch
  rw [S.Mact_Minv n] at h1
  linarith

lemma rap_sig {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (sig n) = - S.rap n := by
  have hch : S.chamber (sig n) := (S.chamber_sig_iff n).mpr hn
  have hc := S.chamber_components_pos hn
  let m : ℝ := (n.1 : ℝ) - S.r * (n.2 : ℝ)
  let p : ℝ := (n.1 : ℝ) + S.r * (n.2 : ℝ)
  have hm : 0 < m := hc.2
  have hp : 0 < p := hc.1
  have hsig : S.rap (sig n) = (1 / 2) * Real.log (m / p) := by
    rw [S.rap_eq_log hch]
    congr 2
    dsimp [m, p]
    unfold sig
    push_cast
    ring
  have hn_rap : S.rap n = (1 / 2) * Real.log (p / m) := by
    rw [S.rap_eq_log hn]
  rw [hsig, hn_rap]
  have hratio2 : m / p = (p / m)⁻¹ := by
    field_simp [ne_of_gt hm, ne_of_gt hp]
  rw [hratio2, Real.log_inv]
  ring

end Setup

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Lemma 3.1 and reduced-direction properties -/

lemma lem_f2 (d : ℤ × ℤ) (_hprim : primitive d) (hd0 : 1 ≤ d.2)
    (hd4 : S.u * d.2 ≤ S.v * d.1) :
    0 < S.rap d ∧ S.rap d ≤ S.Delta := by
  have hd0R : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have hd4R : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by
    exact_mod_cast hd4
  have hstep : S.r * (S.v : ℝ) * (d.2 : ℝ) < (S.u : ℝ) * (d.2 : ℝ) :=
    mul_lt_mul_of_pos_right S.r_mul_v_lt_u hd0R
  have hch : S.chamber d := by
    unfold chamber
    rw [abs_of_pos hd0R]
    have hv := S.v_pos_real
    nlinarith [hstep, hd4R, hv]
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hch
  have hx0 : 0 < S.r * (d.2 : ℝ) / (d.1 : ℝ) :=
    div_pos (mul_pos S.r_pos hd0R) hd1
  have hx1 : S.r * (d.2 : ℝ) / (d.1 : ℝ) < 1 := by
    rw [div_lt_one hd1]
    have hv := S.v_pos_real
    nlinarith [hstep, hd4R, hv]
  constructor
  · unfold rap
    exact Real.artanh_pos ⟨hx0, hx1⟩
  · rw [S.Delta_eq_artanh]
    unfold rap
    have hy0 : 0 < S.r * (S.v : ℝ) / (S.u : ℝ) := S.r_mul_v_div_u_pos
    have hy1 : S.r * (S.v : ℝ) / (S.u : ℝ) < 1 := S.r_mul_v_div_u_lt_one
    rw [Real.artanh_le_artanh_iff ⟨by linarith, hx1⟩ ⟨by linarith, hy1⟩]
    rw [div_le_div_iff₀ hd1 S.u_pos_real]
    nlinarith [hd4R, S.r_pos]

lemma reduced_primitive {d : ℤ × ℤ} (hd : S.Reduced d) : primitive d := hd.1

lemma reduced_chamber {d : ℤ × ℤ} (hd : S.Reduced d) : S.chamber d := hd.2.1

lemma reduced_rap_pos {d : ℤ × ℤ} (hd : S.Reduced d) : 0 < S.rap d := hd.2.2.1

lemma reduced_rap_le {d : ℤ × ℤ} (hd : S.Reduced d) : S.rap d ≤ S.Delta := hd.2.2.2

lemma reduced_n0_pos {d : ℤ × ℤ} (hd : S.Reduced d) : 0 < (d.2 : ℝ) := by
  have hch := S.reduced_chamber hd
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hch
  have hc := S.chamber_components_pos hch
  have hmem : S.r * (d.2 : ℝ) / (d.1 : ℝ) ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hd1]; linarith [hc.2]
    · rw [div_le_iff₀ hd1]; linarith [hc.1]
  have hrpos := S.reduced_rap_pos hd
  unfold rap at hrpos
  have : 0 < S.r * (d.2 : ℝ) / (d.1 : ℝ) := by
    by_contra hle
    push_neg at hle
    exact (not_lt_of_ge (Real.artanh_nonpos hle)) hrpos
  have : 0 < (d.2 : ℝ) := by
    have := div_pos_iff.mp this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · nlinarith [S.r_pos]
    · nlinarith [S.r_pos]
  exact this

lemma reduced_n0_ge_one {d : ℤ × ℤ} (hd : S.Reduced d) : 1 ≤ d.2 := by
  have h := S.reduced_n0_pos hd
  have hZ : (0 : ℤ) < d.2 := by exact_mod_cast h
  omega

lemma reduced_u_mul_le_v_mul {d : ℤ × ℤ} (hd : S.Reduced d) :
    S.u * d.2 ≤ S.v * d.1 := by
  have hch := S.reduced_chamber hd
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hch
  have hd2 := S.reduced_n0_pos hd
  have hc := S.chamber_components_pos hch
  have hxmem : S.r * (d.2 : ℝ) / (d.1 : ℝ) ∈ Set.Ioo (-1) 1 := by
    constructor
    · rw [lt_div_iff₀ hd1]; linarith [hc.2]
    · rw [div_lt_iff₀ hd1]; linarith [hc.1]
  have hymem : S.r * (S.v : ℝ) / (S.u : ℝ) ∈ Set.Ioo (-1) 1 :=
    ⟨by linarith [S.r_mul_v_div_u_pos], S.r_mul_v_div_u_lt_one⟩
  have hrap := S.reduced_rap_le hd
  rw [S.Delta_eq_artanh] at hrap
  unfold rap at hrap
  have hle := (Real.artanh_le_artanh_iff hxmem hymem).mp hrap
  rw [div_le_div_iff₀ hd1 S.u_pos_real] at hle
  have hR : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by nlinarith [hle, S.r_pos, hd1, S.u_pos_real]
  exact_mod_cast hR

lemma reduced_n0_le_n4 {d : ℤ × ℤ} (hd : S.Reduced d) :
    (d.2 : ℝ) ≤ (d.1 : ℝ) := by
  have hd2 : 0 ≤ (d.2 : ℝ) := (S.reduced_n0_pos hd).le
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos (S.reduced_chamber hd)
  have hD2 : (2 : ℝ) ≤ (S.D : ℝ) := by exact_mod_cast S.hD
  have hsq : (S.v : ℝ) ^ 2 < (S.u : ℝ) ^ 2 := by
    nlinarith [S.u_sq_sub_real, hD2, S.v_pos_real]
  have hvu : (S.v : ℝ) < (S.u : ℝ) := by
    have := sq_nonneg ((S.v : ℝ) - (S.u : ℝ))
    have := sq_nonneg ((S.v : ℝ) + (S.u : ℝ))
    nlinarith [S.v_pos_real, S.u_pos_real]
  have hle := S.reduced_u_mul_le_v_mul hd
  have hR : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by exact_mod_cast hle
  nlinarith [S.v_pos_real, S.u_pos_real, hvu, hR, hd2, hd1]

lemma reduced_Qr_ge {d : ℤ × ℤ} (hd : S.Reduced d) :
    (d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2 ≤ S.Qr d := by
  have hd2 : 0 ≤ (d.2 : ℝ) := (S.reduced_n0_pos hd).le
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos (S.reduced_chamber hd)
  have hle := S.reduced_u_mul_le_v_mul hd
  have hR : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by exact_mod_cast hle
  have hsq : ((S.u : ℝ) * (d.2 : ℝ)) ^ 2 ≤ ((S.v : ℝ) * (d.1 : ℝ)) ^ 2 := by
    exact pow_le_pow_left₀ (mul_nonneg S.u_pos_real.le hd2) hR 2
  have hu2 : 0 < (S.u : ℝ) ^ 2 := pow_pos S.u_pos_real 2
  have hsq2 : (S.u : ℝ) ^ 2 * (d.2 : ℝ) ^ 2 ≤ (S.v : ℝ) ^ 2 * (d.1 : ℝ) ^ 2 := by
    simpa [mul_pow] using hsq
  have hDmul : (S.D : ℝ) * ((S.u : ℝ) ^ 2 * (d.2 : ℝ) ^ 2) ≤
      (S.D : ℝ) * ((S.v : ℝ) ^ 2 * (d.1 : ℝ) ^ 2) := by
    exact mul_le_mul_of_nonneg_left hsq2 (by exact_mod_cast (S.D_pos).le)
  have hQ : (d.1 : ℝ) ^ 2 ≤ (S.u : ℝ) ^ 2 * S.Qr d := by
    unfold Qr
    rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
    nlinarith [hDmul, S.u_sq_sub_real]
  rw [div_le_iff₀ hu2]
  linarith

lemma hfun_pos (n : ℤ) : 0 < 1 / (1 + |(n : ℝ)|) ^ 3 := by
  positivity

lemma reduced_w_bound {d : ℤ × ℤ} (hd : S.Reduced d) :
    S.w d ≤ 64 * (S.u : ℝ) ^ 6 *
      (1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3) := by
  have hQ := S.reduced_Qr_ge hd
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos (S.reduced_chamber hd)
  have hd2 : 0 ≤ (d.2 : ℝ) := (S.reduced_n0_pos hd).le
  have hd1_ge : 1 ≤ (d.1 : ℝ) := by
    have hd1Z : (1 : ℤ) ≤ d.1 := by
      have hposZ : (0 : ℤ) < d.1 := by exact_mod_cast hd1
      omega
    exact_mod_cast hd1Z
  have hu_pos := S.u_pos_real
  have hu2 : 0 < (S.u : ℝ) ^ 2 := pow_pos hu_pos 2
  have hQ3 : ((d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2) ^ 3 ≤ (S.Qr d) ^ 3 :=
    pow_le_pow_left₀ (div_nonneg (sq_nonneg _) hu2.le) hQ 3
  have hQ3pos : 0 < ((d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2) ^ 3 := by positivity
  have hstep1 : S.w d ≤ (S.u : ℝ) ^ 6 / (d.1 : ℝ) ^ 6 := by
    have h := one_div_le_one_div_of_le hQ3pos hQ3
    unfold w
    calc 1 / (S.Qr d) ^ 3
        ≤ 1 / ((d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2) ^ 3 := h
      _ = (S.u : ℝ) ^ 6 / (d.1 : ℝ) ^ 6 := by
          field_simp [ne_of_gt hu_pos, ne_of_gt hd1] <;> ring
  have habs1 : |(d.1 : ℝ)| = (d.1 : ℝ) := abs_of_pos hd1
  have habs2 : |(d.2 : ℝ)| = (d.2 : ℝ) := abs_of_nonneg hd2
  have htarget : 64 * (S.u : ℝ) ^ 6 *
      (1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3) =
      64 * (S.u : ℝ) ^ 6 * (1 / (1 + (d.1 : ℝ)) ^ 3) *
        (1 / (1 + (d.2 : ℝ)) ^ 3) := by rw [habs1, habs2]
  rw [htarget]
  have hden_le : (d.2 : ℝ) ≤ (d.1 : ℝ) := S.reduced_n0_le_n4 hd
  have hpos1 : 0 < 1 + (d.1 : ℝ) := by linarith
  have hpos2 : 0 < 1 + (d.2 : ℝ) := by linarith
  have hcmp : (1 / (1 + (d.1 : ℝ)) ^ 6) ≤
      (1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.2 : ℝ)) ^ 3) := by
    have h1 : (1 + (d.2 : ℝ)) ^ 3 ≤ (1 + (d.1 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : 1 / (1 + (d.1 : ℝ)) ^ 3 ≤ 1 / (1 + (d.2 : ℝ)) ^ 3 :=
      one_div_le_one_div_of_le (pow_pos hpos2 3) h1
    have h3 : 0 ≤ 1 / (1 + (d.1 : ℝ)) ^ 3 := by positivity
    calc (1 / (1 + (d.1 : ℝ)) ^ 6)
        = (1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.1 : ℝ)) ^ 3) := by
          field_simp [ne_of_gt hpos1] <;> ring
      _ ≤ (1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.2 : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left h2 h3
  have hden2 : (1 + (d.1 : ℝ)) ^ 6 ≤ 64 * (d.1 : ℝ) ^ 6 := by
    have h2 : 1 + (d.1 : ℝ) ≤ 2 * (d.1 : ℝ) := by linarith
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (d.1 : ℝ)) h2 6
    have h' : (2 * (d.1 : ℝ)) ^ 6 = 64 * (d.1 : ℝ) ^ 6 := by ring
    rwa [h'] at h
  have hInv : 1 / (d.1 : ℝ) ^ 6 ≤ 64 * (1 / (1 + (d.1 : ℝ)) ^ 6) := by
    have hd6 : 0 < (d.1 : ℝ) ^ 6 := pow_pos hd1 6
    have hq6 : 0 < (1 + (d.1 : ℝ)) ^ 6 := pow_pos hpos1 6
    rw [show (64 : ℝ) * (1 / (1 + (d.1 : ℝ)) ^ 6) =
      64 / (1 + (d.1 : ℝ)) ^ 6 by ring]
    rw [div_le_div_iff₀ hd6 hq6]
    simpa using hden2
  calc S.w d ≤ (S.u : ℝ) ^ 6 / (d.1 : ℝ) ^ 6 := hstep1
    _ = (S.u : ℝ) ^ 6 * (1 / (d.1 : ℝ) ^ 6) := by ring
    _ ≤ (S.u : ℝ) ^ 6 * (64 * (1 / (1 + (d.1 : ℝ)) ^ 6)) :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = 64 * (S.u : ℝ) ^ 6 * (1 / (1 + (d.1 : ℝ)) ^ 6) := by ring
    _ ≤ 64 * (S.u : ℝ) ^ 6 *
        ((1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.2 : ℝ)) ^ 3)) :=
        mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = 64 * (S.u : ℝ) ^ 6 * (1 / (1 + (d.1 : ℝ)) ^ 3) *
        (1 / (1 + (d.2 : ℝ)) ^ 3) := by ring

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
    Summable (fun p : ℤ × ℤ => (1 / (1 + |(p.1 : ℝ)|) ^ 3) *
      (1 / (1 + |(p.2 : ℝ)|) ^ 3)) := by
  have hpos : ∀ p : ℤ × ℤ, 0 ≤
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

lemma summable_reduced_indicator :
    Summable (fun d : ℤ × ℤ => if S.Reduced d then S.w d else 0) := by
  classical
  have hmaj : Summable (fun p : ℤ × ℤ => 64 * (S.u : ℝ) ^ 6 *
      ((1 / (1 + |(p.1 : ℝ)|) ^ 3) * (1 / (1 + |(p.2 : ℝ)|) ^ 3))) :=
    Summable.mul_left _ summable_hfun_prod
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hmaj
  · by_cases hd : S.Reduced d
    · simp only [if_pos hd]
      have hQpos := S.Qr_pos (S.reduced_chamber hd)
      unfold w
      positivity
    · simp [hd]
  · by_cases hd : S.Reduced d
    · simp only [if_pos hd]
      have hb := S.reduced_w_bound hd
      calc S.w d ≤ 64 * (S.u : ℝ) ^ 6 *
            (1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3) := hb
        _ = 64 * (S.u : ℝ) ^ 6 *
            ((1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3)) := by ring
    · simp only [if_neg hd]
      have := hfun_pos d.1
      have := hfun_pos d.2
      positivity

/-- The total reduced-direction weight `W = ∑_O w_O`. -/
noncomputable def W : ℝ := ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d

lemma summable_w : Summable (fun d : {d : ℤ × ℤ // S.Reduced d} => S.w d) := by
  have h := (S.summable_reduced_indicator).subtype (fun d => S.Reduced d)
  refine h.congr (fun d => ?_)
  simp [d.2]

lemma w_nonneg (d : {d : ℤ × ℤ // S.Reduced d}) : 0 ≤ S.w d := by
  have hQpos := S.Qr_pos (S.reduced_chamber d.2)
  unfold w
  positivity

lemma primitive_uv : primitive (S.u, S.v) := by
  have hg1 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.u := Int.gcd_dvd_left _ _
  have hg2 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.v := Int.gcd_dvd_right _ _
  have h1 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.u ^ 2 := dvd_pow hg1 (by norm_num)
  have h2 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.D * S.v ^ 2 :=
    dvd_mul_of_dvd_right (dvd_pow hg2 (by norm_num)) _
  have h3 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ (1 : ℤ) := by
    rw [← S.hpell]
    exact dvd_sub h1 h2
  have h4 : Int.gcd S.u S.v ∣ 1 := Int.ofNat_dvd.mp h3
  exact Nat.dvd_one.mp h4

lemma Reduced_uv : S.Reduced (S.u, S.v) := by
  have hprim := S.primitive_uv
  have hch : S.chamber (S.u, S.v) := by
    unfold chamber
    push_cast
    rw [abs_of_pos S.v_pos_real]
    exact S.r_mul_v_lt_u
  have hrap : S.rap (S.u, S.v) = S.Delta := by
    rw [S.rap_eq_log hch, S.Delta_eq_artanh]
    let x : ℝ := S.r * (S.v : ℝ) / (S.u : ℝ)
    have hxmem : x ∈ Set.Icc (-1) 1 :=
      ⟨by linarith [S.r_mul_v_div_u_pos], S.r_mul_v_div_u_lt_one.le⟩
    rw [Real.artanh_eq_half_log hxmem]
    congr 1
    dsimp [x]
    have hu_ne : (S.u : ℝ) ≠ 0 := ne_of_gt S.u_pos_real
    have hden_ne : 1 - S.r * (S.v : ℝ) / (S.u : ℝ) ≠ 0 := by
      have := S.r_mul_v_div_u_lt_one; linarith
    have hratio : (1 + S.r * (S.v : ℝ) / (S.u : ℝ)) /
        (1 - S.r * (S.v : ℝ) / (S.u : ℝ)) =
        ((S.u : ℝ) + S.r * (S.v : ℝ)) / ((S.u : ℝ) - S.r * (S.v : ℝ)) := by
      field_simp [hu_ne, hden_ne]
    rw [hratio]
  refine ⟨hprim, hch, ?_, ?_⟩
  · rw [hrap]; exact S.Delta_pos
  · rw [hrap]

lemma w_uv : S.w (S.u, S.v) = 1 := by
  have hQ : S.Qr (S.u, S.v) = 1 := by
    unfold Qr
    push_cast
    rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
    exact S.u_sq_sub_real
  unfold w
  rw [hQ]
  norm_num

lemma W_pos : 0 < S.W := by
  classical
  let d0 : {d : ℤ × ℤ // S.Reduced d} := ⟨(S.u, S.v), S.Reduced_uv⟩
  have hle : S.w d0 ≤ S.W := by
    refine S.summable_w.le_tsum d0 ?_
    intro j hj
    exact S.w_nonneg j
  have hw1 : S.w d0 = 1 := S.w_uv
  linarith [hle, hw1]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Iterates of `M` and `M⁻¹` -/

lemma Mpow_zero (n : ℤ × ℤ) : S.Mpow 0 n = n := by simp [Mpow]

lemma MinvPow_zero (n : ℤ × ℤ) : S.MinvPow 0 n = n := by simp [MinvPow]

lemma Mpow_succ (k : ℕ) (n : ℤ × ℤ) :
    S.Mpow (k + 1) n = S.Mact (S.Mpow k n) := by
  simp [Mpow, Function.iterate_succ_apply']

lemma MinvPow_succ (k : ℕ) (n : ℤ × ℤ) :
    S.MinvPow (k + 1) n = S.Minv (S.MinvPow k n) := by
  simp [MinvPow, Function.iterate_succ_apply']

lemma chamber_Mpow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.chamber (S.Mpow k n) := by
  induction k with
  | zero => simpa [Mpow] using hn
  | succ k ih => rw [S.Mpow_succ]; exact S.chamber_Mact ih

lemma chamber_MinvPow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.chamber (S.MinvPow k n) := by
  induction k with
  | zero => simpa [MinvPow] using hn
  | succ k ih => rw [S.MinvPow_succ]; exact S.chamber_Minv ih

lemma Qr_Mpow (k : ℕ) (n : ℤ × ℤ) : S.Qr (S.Mpow k n) = S.Qr n := by
  induction k with
  | zero => simp [Mpow]
  | succ k ih => rw [S.Mpow_succ, S.Qr_Mact, ih]

lemma Qr_MinvPow (k : ℕ) (n : ℤ × ℤ) : S.Qr (S.MinvPow k n) = S.Qr n := by
  induction k with
  | zero => simp [MinvPow]
  | succ k ih => rw [S.MinvPow_succ, S.Qr_Minv, ih]

lemma rap_Mpow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.Mpow k n) = S.rap n + (k : ℝ) * S.Delta := by
  induction k with
  | zero => simp [Mpow]
  | succ k ih =>
      rw [S.Mpow_succ, S.rap_Mact (S.chamber_Mpow k hn), ih]
      push_cast
      ring

lemma rap_MinvPow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.MinvPow k n) = S.rap n - (k : ℝ) * S.Delta := by
  induction k with
  | zero => simp [MinvPow]
  | succ k ih =>
      rw [S.MinvPow_succ, S.rap_Minv (S.chamber_MinvPow k hn), ih]
      push_cast
      ring

lemma Mpow_succ' (k : ℕ) (n : ℤ × ℤ) :
    S.Mpow (k + 1) n = S.Mpow k (S.Mact n) := by
  simp [Mpow, Function.iterate_succ_apply]

lemma MinvPow_succ' (k : ℕ) (n : ℤ × ℤ) :
    S.MinvPow (k + 1) n = S.MinvPow k (S.Minv n) := by
  simp [MinvPow, Function.iterate_succ_apply]

lemma Mpow_MinvPow (k : ℕ) (n : ℤ × ℤ) :
    S.Mpow k (S.MinvPow k n) = n := by
  induction k generalizing n with
  | zero => simp [Mpow, MinvPow]
  | succ k ih =>
      rw [S.Mpow_succ, S.MinvPow_succ']
      rw [ih (S.Minv n), S.Mact_Minv]

lemma MinvPow_Mpow (k : ℕ) (n : ℤ × ℤ) :
    S.MinvPow k (S.Mpow k n) = n := by
  induction k generalizing n with
  | zero => simp [Mpow, MinvPow]
  | succ k ih =>
      rw [S.MinvPow_succ, S.Mpow_succ']
      rw [ih (S.Mact n), S.Minv_Mact]

lemma gcd_Mact (n : ℤ × ℤ) :
    Int.gcd (S.Mact n).1 (S.Mact n).2 = Int.gcd n.1 n.2 := by
  set g := Int.gcd (S.Mact n).1 (S.Mact n).2
  set h := Int.gcd n.1 n.2
  apply Nat.dvd_antisymm
  · have hg1 : (g : ℤ) ∣ (S.Mact n).1 := Int.gcd_dvd_left _ _
    have hg2 : (g : ℤ) ∣ (S.Mact n).2 := Int.gcd_dvd_right _ _
    have hn1 : (g : ℤ) ∣ n.1 := by
      rw [← S.Minv_Mact n]
      simp only [Minv]
      exact dvd_sub (dvd_mul_of_dvd_right hg1 S.u)
        (dvd_mul_of_dvd_right hg2 (S.D * S.v))
    have hn2 : (g : ℤ) ∣ n.2 := by
      rw [← S.Minv_Mact n]
      simp only [Minv]
      exact dvd_add (dvd_mul_of_dvd_right hg1 (-S.v))
        (dvd_mul_of_dvd_right hg2 S.u)
    exact Int.dvd_gcd hn1 hn2
  · have hh1 : (h : ℤ) ∣ n.1 := Int.gcd_dvd_left _ _
    have hh2 : (h : ℤ) ∣ n.2 := Int.gcd_dvd_right _ _
    have hm1 : (h : ℤ) ∣ (S.Mact n).1 := by
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hh1 S.u)
        (dvd_mul_of_dvd_right hh2 (S.D * S.v))
    have hm2 : (h : ℤ) ∣ (S.Mact n).2 := by
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hh1 S.v)
        (dvd_mul_of_dvd_right hh2 S.u)
    exact Int.dvd_gcd hm1 hm2

lemma gcd_Minv (n : ℤ × ℤ) :
    Int.gcd (S.Minv n).1 (S.Minv n).2 = Int.gcd n.1 n.2 := by
  set g := Int.gcd (S.Minv n).1 (S.Minv n).2
  set h := Int.gcd n.1 n.2
  apply Nat.dvd_antisymm
  · have hg1 : (g : ℤ) ∣ (S.Minv n).1 := Int.gcd_dvd_left _ _
    have hg2 : (g : ℤ) ∣ (S.Minv n).2 := Int.gcd_dvd_right _ _
    have hn1 : (g : ℤ) ∣ n.1 := by
      rw [← S.Mact_Minv n]
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hg1 S.u)
        (dvd_mul_of_dvd_right hg2 (S.D * S.v))
    have hn2 : (g : ℤ) ∣ n.2 := by
      rw [← S.Mact_Minv n]
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hg1 S.v)
        (dvd_mul_of_dvd_right hg2 S.u)
    exact Int.dvd_gcd hn1 hn2
  · have hh1 : (h : ℤ) ∣ n.1 := Int.gcd_dvd_left _ _
    have hh2 : (h : ℤ) ∣ n.2 := Int.gcd_dvd_right _ _
    have hm1 : (h : ℤ) ∣ (S.Minv n).1 := by
      simp only [Minv]
      exact dvd_sub (dvd_mul_of_dvd_right hh1 S.u)
        (dvd_mul_of_dvd_right hh2 (S.D * S.v))
    have hm2 : (h : ℤ) ∣ (S.Minv n).2 := by
      simp only [Minv]
      exact dvd_add (dvd_mul_of_dvd_right hh1 (-S.v))
        (dvd_mul_of_dvd_right hh2 S.u)
    exact Int.dvd_gcd hm1 hm2

lemma primitive_Mact {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.Mact n) := by
  unfold primitive at hn ⊢
  rw [S.gcd_Mact]
  exact hn

lemma primitive_Minv {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.Minv n) := by
  unfold primitive at hn ⊢
  rw [S.gcd_Minv]
  exact hn

lemma primitive_Mpow (k : ℕ) {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.Mpow k n) := by
  induction k with
  | zero => simpa [Mpow] using hn
  | succ k ih => rw [S.Mpow_succ]; exact S.primitive_Mact ih

lemma primitive_MinvPow (k : ℕ) {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.MinvPow k n) := by
  induction k with
  | zero => simpa [MinvPow] using hn
  | succ k ih => rw [S.MinvPow_succ]; exact S.primitive_Minv ih

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Ladder decomposition -/

noncomputable def ladderPoint (t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d}) : ℤ × ℤ :=
  scale t.1.1 (S.Mpow t.2.1 t.2.2.1)

lemma sig_sig (n : ℤ × ℤ) : sig (sig n) = n := by
  ext <;> simp [sig]

lemma sig_scale (m : ℤ) (n : ℤ × ℤ) : sig (scale m n) = scale m (sig n) := by
  ext <;> simp [sig, scale]

lemma exists_primitive_scale {n : ℤ × ℤ} (hn1 : n.1 ≠ 0) :
    ∃ (m : ℤ) (d : ℤ × ℤ), 0 < m ∧ primitive d ∧ n = scale m d := by
  let g : ℕ := Int.gcd n.1 n.2
  have hgpos : 0 < g := by
    show 0 < Int.gcd n.1 n.2
    rw [Int.gcd_pos_iff]
    exact Or.inl hn1
  have hg1 : (g : ℤ) ∣ n.1 := Int.gcd_dvd_left _ _
  have hg2 : (g : ℤ) ∣ n.2 := Int.gcd_dvd_right _ _
  have hmul1 : (g : ℤ) * (n.1 / (g : ℤ)) = n.1 := by
    rw [mul_comm]; exact Int.ediv_mul_cancel hg1
  have hmul2 : (g : ℤ) * (n.2 / (g : ℤ)) = n.2 := by
    rw [mul_comm]; exact Int.ediv_mul_cancel hg2
  refine ⟨(g : ℤ), (n.1 / (g : ℤ), n.2 / (g : ℤ)), ?_, ?_, ?_⟩
  · exact_mod_cast hgpos
  · unfold primitive
    have hg_eq : Int.gcd n.1 n.2 =
        (g : ℤ).natAbs * Int.gcd (n.1 / (g : ℤ)) (n.2 / (g : ℤ)) := by
      conv_lhs => rw [← hmul1, ← hmul2]
      exact Int.gcd_mul_left (g : ℤ) _ _
    have hgnat : (g : ℤ).natAbs = g := by simp
    have hnat : g = g * Int.gcd (n.1 / (g : ℤ)) (n.2 / (g : ℤ)) := by
      rw [← hgnat] at hg_eq
      exact hg_eq
    have hone : g * Int.gcd (n.1 / (g : ℤ)) (n.2 / (g : ℤ)) = g * 1 := by
      rw [mul_one]; exact hnat.symm
    exact Nat.mul_left_cancel hgpos hone
  · ext
    · simp only [scale]
      rw [mul_comm]
      exact (Int.ediv_mul_cancel hg1).symm
    · simp only [scale]
      rw [mul_comm]
      exact (Int.ediv_mul_cancel hg2).symm

lemma gcd_scale_primitive {m : ℤ} {x : ℤ × ℤ} (hx : primitive x) :
    Int.gcd (scale m x).1 (scale m x).2 = m.natAbs := by
  unfold scale
  rw [Int.gcd_mul_left]
  unfold primitive at hx
  rw [hx, mul_one]

lemma exists_ladderRep_pos {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : 0 < n.2) :
    ∃ t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d},
      S.ladderPoint t = n := by
  have hn1R : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hn1Z : n.1 ≠ 0 := by
    intro h
    rw [h] at hn1R
    norm_num at hn1R
  obtain ⟨m, d, hm, hprim, hnd⟩ := exists_primitive_scale hn1Z
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn0R : (0 : ℝ) < (n.2 : ℝ) := by exact_mod_cast hn0
  have hn2R : (n.2 : ℝ) = (m : ℝ) * (d.2 : ℝ) := by
    have h2 := congrArg Prod.snd hnd
    simp only [scale] at h2
    exact_mod_cast h2
  have hn1R' : (n.1 : ℝ) = (m : ℝ) * (d.1 : ℝ) := by
    have h1 := congrArg Prod.fst hnd
    simp only [scale] at h1
    exact_mod_cast h1
  have hd0R : 0 < (d.2 : ℝ) := by
    rw [hn2R] at hn0R
    exact pos_of_mul_pos_right hn0R hmR.le
  have hdch : S.chamber d := by
    unfold chamber
    have hnch := hn
    unfold chamber at hnch
    rw [hn1R', hn2R, abs_mul, abs_of_pos hmR] at hnch
    have hnch' : (m : ℝ) * (S.r * |(d.2 : ℝ)|) < (m : ℝ) * (d.1 : ℝ) := by
      nlinarith [hnch]
    exact (mul_lt_mul_iff_of_pos_left hmR).mp hnch'
  have hdrap : 0 < S.rap d := by
    unfold rap
    have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hdch
    have hc := S.chamber_components_pos hdch
    have hx0 : 0 < S.r * (d.2 : ℝ) / (d.1 : ℝ) :=
      div_pos (mul_pos S.r_pos hd0R) hd1
    have hx1 : S.r * (d.2 : ℝ) / (d.1 : ℝ) < 1 := by
      rw [div_lt_one hd1]; linarith [hc.1]
    exact Real.artanh_pos ⟨hx0, hx1⟩
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ioc S.Delta_pos (S.rap d) 0
  have hk' : 0 < S.rap d - (k : ℝ) * S.Delta ∧
      S.rap d - (k : ℝ) * S.Delta ≤ S.Delta := by
    simpa [zsmul_eq_mul] using hk
  have hk0 : 0 ≤ k := by
    by_contra hneg
    have hkneg : k < 0 := lt_of_not_ge hneg
    have hk_le : k ≤ -1 := by omega
    have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
    nlinarith [hk'.2, hdrap, S.Delta_pos, hkR]
  let K : ℕ := k.toNat
  have hKint : (K : ℤ) = k := Int.toNat_of_nonneg hk0
  have hKreal : (K : ℝ) = (k : ℝ) := by exact_mod_cast hKint
  have hred_d2 : S.Reduced (S.MinvPow K d) := by
    refine ⟨S.primitive_MinvPow K hprim, S.chamber_MinvPow K hdch, ?_, ?_⟩
    · rw [S.rap_MinvPow K hdch, hKreal]; exact hk'.1
    · rw [S.rap_MinvPow K hdch, hKreal]; exact hk'.2
  refine ⟨(⟨m, hm⟩, K, ⟨S.MinvPow K d, hred_d2⟩), ?_⟩
  unfold ladderPoint
  rw [S.Mpow_MinvPow K d]
  exact hnd.symm

lemma ladderRep_pos_unique {n : ℤ × ℤ} {t u :
    {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d}}
    (ht : S.ladderPoint t = n) (hu : S.ladderPoint u = n) : t = u := by
  rcases t with ⟨⟨m, hm⟩, k, ⟨d, hd⟩⟩
  rcases u with ⟨⟨m', hm'⟩, k', ⟨d', hd'⟩⟩
  simp only [ladderPoint] at ht hu
  have hpt : scale m (S.Mpow k d) = scale m' (S.Mpow k' d') := ht.trans hu.symm
  have hgcd1 : Int.gcd n.1 n.2 = m.natAbs := by
    rw [← ht]
    exact gcd_scale_primitive (S.primitive_Mpow k hd.1)
  have hgcd2 : Int.gcd n.1 n.2 = m'.natAbs := by
    rw [← hu]
    exact gcd_scale_primitive (S.primitive_Mpow k' hd'.1)
  have hm_eq : m = m' := by
    have hnat : m.natAbs = m'.natAbs := hgcd1.symm.trans hgcd2
    have h1 : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm.le
    have h2 : (m'.natAbs : ℤ) = m' := Int.natAbs_of_nonneg hm'.le
    rw [← h1, ← h2, hnat]
  subst hm_eq
  have hMpow : S.Mpow k d = S.Mpow k' d' := by
    have hpt' : scale m (S.Mpow k d) = scale m (S.Mpow k' d') := hpt
    simp only [scale] at hpt'
    exact Prod.ext (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.fst hpt'))
      (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.snd hpt'))
  have hrap_eq := congrArg S.rap hMpow
  rw [S.rap_Mpow k hd.2.1, S.rap_Mpow k' hd'.2.1] at hrap_eq
  have hk_eq : k = k' := by
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · exfalso
      have hk1 : (k : ℝ) + 1 ≤ (k' : ℝ) := by
        have : k + 1 ≤ k' := Nat.succ_le_of_lt hlt
        exact_mod_cast this
      have hmul : (k : ℝ) * S.Delta + S.Delta ≤ (k' : ℝ) * S.Delta := by
        have := mul_le_mul_of_nonneg_right hk1 S.Delta_pos.le
        nlinarith [this]
      have hd1le := hd.2.2.2
      have hd2pos := hd'.2.2.1
      have hkey : S.rap d' + S.Delta ≤ S.rap d := by linarith [hrap_eq, hmul]
      linarith [hkey, hd1le, hd2pos]
    · exact heq
    · exfalso
      have hk1 : (k' : ℝ) + 1 ≤ (k : ℝ) := by
        have : k' + 1 ≤ k := Nat.succ_le_of_lt hgt
        exact_mod_cast this
      have hmul : (k' : ℝ) * S.Delta + S.Delta ≤ (k : ℝ) * S.Delta := by
        have := mul_le_mul_of_nonneg_right hk1 S.Delta_pos.le
        nlinarith [this]
      have hd1pos := hd.2.2.1
      have hd2pos := hd'.2.2.1
      have hd2le := hd'.2.2.2
      have hkey : S.rap d ≤ S.rap d' - S.Delta := by linarith [hrap_eq, hmul]
      linarith [hkey, hd1pos, hd2pos, hd2le]
  subst hk_eq
  have hd_eq : d = d' := by
    have hpow : S.Mpow k d = S.Mpow k d' := by
      simpa using hMpow
    calc d = S.MinvPow k (S.Mpow k d) := (S.MinvPow_Mpow k d).symm
      _ = S.MinvPow k (S.Mpow k d') := by rw [hpow]
      _ = d' := S.MinvPow_Mpow k d'
  subst hd_eq
  rfl

theorem ladder_decomp_pos {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : 0 < n.2) :
    ∃! t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d},
      S.ladderPoint t = n := by
  obtain ⟨t, ht⟩ := S.exists_ladderRep_pos hn hn0
  refine ⟨t, ht, ?_⟩
  intro u hu
  exact S.ladderRep_pos_unique hu ht

theorem ladder_decomp_neg {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : n.2 < 0) :
    ∃! t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d},
      scale t.1.1 (sig (S.Mpow t.2.1 t.2.2.1)) = n := by
  have hch : S.chamber (sig n) := (S.chamber_sig_iff n).mpr hn
  have hpos : 0 < (sig n).2 := by
    simp only [sig]
    push_cast
    linarith
  obtain ⟨t, ht, huniq⟩ := S.ladder_decomp_pos hch hpos
  simp only [ladderPoint] at ht
  refine ⟨t, ?_, ?_⟩
  · calc scale t.1.1 (sig (S.Mpow t.2.1 t.2.2.1))
        = sig (scale t.1.1 (S.Mpow t.2.1 t.2.2.1)) := (sig_scale _ _).symm
      _ = sig (sig n) := by rw [ht]
      _ = n := sig_sig n
  · intro y hy
    apply huniq
    have hy' : scale y.1.1 (S.Mpow y.2.1 y.2.2.1) = sig n := by
      calc scale y.1.1 (S.Mpow y.2.1 y.2.2.1)
          = sig (scale y.1.1 (sig (S.Mpow y.2.1 y.2.2.1))) := by
              rw [sig_scale, sig_sig]
        _ = sig n := by rw [hy]
    simpa [ladderPoint] using hy'

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Rapidities and signs -/

lemma primitive_sig (n : ℤ × ℤ) : primitive (sig n) ↔ primitive n := by
  unfold primitive sig
  rw [Int.gcd_neg]

lemma chamber_Mpow_iff (k : ℕ) (n : ℤ × ℤ) :
    S.chamber (S.Mpow k n) ↔ S.chamber n := by
  constructor
  · intro h
    have := S.MinvPow_Mpow k n
    have hch := S.chamber_MinvPow k h
    rwa [this] at hch
  · exact S.chamber_Mpow k

lemma rap_pos_iff_n0_pos {n : ℤ × ℤ} (hn : S.chamber n) :
    0 < S.rap n ↔ 0 < (n.2 : ℝ) := by
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hc := S.chamber_components_pos hn
  have hmem : S.r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hn4]; linarith [hc.2]
    · rw [div_le_iff₀ hn4]; linarith [hc.1]
  constructor
  · intro hr
    have hx : 0 < S.r * (n.2 : ℝ) / (n.1 : ℝ) := by
      by_contra hle
      push_neg at hle
      exact (not_lt_of_ge (Real.artanh_nonpos hle)) hr
    have hd := div_pos_iff.mp hx
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith [S.r_pos]
  · intro h2
    unfold rap
    have hx0 : 0 < S.r * (n.2 : ℝ) / (n.1 : ℝ) :=
      div_pos (mul_pos S.r_pos h2) hn4
    have hx1 : S.r * (n.2 : ℝ) / (n.1 : ℝ) < 1 := by
      rw [div_lt_one hn4]; linarith [hc.1]
    exact Real.artanh_pos ⟨hx0, hx1⟩

lemma rap_neg_of_n0_neg {n : ℤ × ℤ} (hn : S.chamber n) (h0 : (n.2 : ℝ) < 0) :
    S.rap n < 0 := by
  have hch : S.chamber (sig n) := (S.chamber_sig_iff n).mpr hn
  have hpos : 0 < ((sig n).2 : ℝ) := by
    simp only [sig]; push_cast; linarith
  have hrap : 0 < S.rap (sig n) := (S.rap_pos_iff_n0_pos hch).mpr hpos
  rw [S.rap_sig hn] at hrap
  linarith

lemma Mpow_second_pos (k : ℕ) {d : ℤ × ℤ} (hd : S.Reduced d) :
    0 < (S.Mpow k d).2 := by
  have hch := S.chamber_Mpow k (S.reduced_chamber hd)
  have hr : 0 < S.rap (S.Mpow k d) := by
    rw [S.rap_Mpow k (S.reduced_chamber hd)]
    have := S.reduced_rap_pos hd
    have := S.Delta_pos
    positivity
  have hR := (S.rap_pos_iff_n0_pos hch).mp hr
  have hZ : (0 : ℤ) < (S.Mpow k d).2 := by exact_mod_cast hR
  omega

lemma chamber_scale {m : ℤ} {n : ℤ × ℤ} (hm : 0 < m) :
    S.chamber (scale m n) ↔ S.chamber n := by
  unfold chamber scale
  push_cast
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos hmR]
  constructor
  · intro h
    have h' : (m : ℝ) * (S.r * |(n.2 : ℝ)|) < (m : ℝ) * (n.1 : ℝ) := by
      nlinarith [h]
    exact (mul_lt_mul_iff_of_pos_left hmR).mp h'
  · intro h
    have h' := mul_lt_mul_of_pos_left h hmR
    nlinarith [h']

lemma scale_inj {m : ℤ} (hm : 0 < m) {x y : ℤ × ℤ}
    (h : scale m x = scale m y) : x = y := by
  unfold scale at h
  exact Prod.ext (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.fst h))
    (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.snd h))

/-! ### The p-series `ζ(6)` -/

noncomputable def Z6 : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ)

lemma pow6_term_nonneg (m : ℕ) : 0 ≤ (m : ℝ) ^ (-6 : ℤ) := by
  rw [zpow_neg]
  positivity

lemma summable_pow6 : Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  refine h.congr (fun n => ?_)
  simp [zpow_neg]

lemma Z6_pos : 0 < Z6 := by
  have h := summable_pow6.le_tsum 1 (fun j hj => pow6_term_nonneg j)
  norm_num at h
  have h2 : (1 : ℝ) ≤ Z6 := by simpa [Z6] using h
  linarith

lemma Z6_nonneg : 0 ≤ Z6 := Z6_pos.le

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### The shell sets `E_k` and their weights -/

/-- The shell `E_k` of Corollary 3.3. -/
def Ek (k : ℕ) : Set (ℤ × ℤ) :=
  {n | ∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
      n = scale m (S.Mpow k d)} ∪
  {n | ∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
      n = scale m (sig (S.Mpow k d))}

lemma mem_Ek_iff (k : ℕ) (n : ℤ × ℤ) :
    n ∈ S.Ek k ↔
      (∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
        n = scale m (S.Mpow k d)) ∨
      (∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
        n = scale m (sig (S.Mpow k d))) := Iff.rfl

lemma w_sig (n : ℤ × ℤ) : S.w (sig n) = S.w n := by
  unfold w
  rw [S.Qr_sig]

lemma w_Mpow (k : ℕ) (n : ℤ × ℤ) : S.w (S.Mpow k n) = S.w n := by
  unfold w
  rw [S.Qr_Mpow]

lemma w_scale {m : ℤ} (hm : 0 < m) (x : ℤ × ℤ) (hQ : S.Qr x ≠ 0) :
    S.w (scale m x) = (m : ℝ) ^ (-6 : ℤ) * S.w x := by
  have hmR : (m : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hm)
  unfold w
  rw [S.Qr_scale]
  simp only [zpow_neg, zpow_natCast]
  field_simp [hmR, hQ] <;> ring

/-- Index type for the shell `E_k`: `(m-1, d, sign)` with `m ≥ 1`. -/
abbrev ShellIdx (k : ℕ) := ℕ × ({d : ℤ × ℤ // S.Reduced d} × Bool)

noncomputable def shellMap (k : ℕ) (p : S.ShellIdx k) : ℤ × ℤ :=
  let m : ℤ := (p.1 : ℤ) + 1
  let x : ℤ × ℤ := S.Mpow k p.2.1.1
  if p.2.2 then scale m x else scale m (sig x)

lemma shellMap_mem (k : ℕ) (p : S.ShellIdx k) : S.shellMap k p ∈ S.Ek k := by
  unfold shellMap
  have hm : 0 < ((p.1 : ℤ) + 1) := by omega
  by_cases hb : p.2.2
  · simp only [hb, if_true]
    rw [S.mem_Ek_iff]
    exact Or.inl ⟨(p.1 : ℤ) + 1, hm, p.2.1.1, p.2.1.2, rfl⟩
  · simp only [hb, if_false, Bool.false_eq_true]
    rw [S.mem_Ek_iff]
    exact Or.inr ⟨(p.1 : ℤ) + 1, hm, p.2.1.1, p.2.1.2, rfl⟩

lemma w_shellMap (k : ℕ) (p : S.ShellIdx k) :
    S.w (S.shellMap k p) =
      (((p.1 : ℤ) + 1 : ℤ) : ℝ) ^ (-6 : ℤ) * S.w p.2.1.1 := by
  have hm : 0 < ((p.1 : ℤ) + 1) := by omega
  have hd : S.Reduced p.2.1.1 := p.2.1.2
  have hQ : S.Qr p.2.1.1 ≠ 0 := ne_of_gt (S.Qr_pos (S.reduced_chamber hd))
  unfold shellMap
  by_cases hb : p.2.2
  · simp only [hb, if_true]
    have hQx : S.Qr (S.Mpow k p.2.1.1) ≠ 0 := by
      rw [S.Qr_Mpow]; exact hQ
    rw [S.w_scale hm (S.Mpow k p.2.1.1) hQx, S.w_Mpow]
  · simp only [hb, if_false, Bool.false_eq_true]
    have hQx : S.Qr (sig (S.Mpow k p.2.1.1)) ≠ 0 := by
      rw [S.Qr_sig, S.Qr_Mpow]; exact hQ
    rw [S.w_scale hm (sig (S.Mpow k p.2.1.1)) hQx, S.w_sig, S.w_Mpow]

lemma shellMap_inj (k : ℕ) : Function.Injective (S.shellMap k) := by
  intro p q hpq
  have hm1 : 0 < ((p.1 : ℤ) + 1) := by omega
  have hm2 : 0 < ((q.1 : ℤ) + 1) := by omega
  have hprim1 : primitive (S.Mpow k p.2.1.1) := S.primitive_Mpow k p.2.1.2.1
  have hprim2 : primitive (S.Mpow k q.2.1.1) := S.primitive_Mpow k q.2.1.2.1
  have hg1 : Int.gcd (S.shellMap k p).1 (S.shellMap k p).2 =
      (((p.1 : ℤ) + 1).natAbs) := by
    unfold shellMap
    by_cases hb : p.2.2
    · simp only [hb, if_true]
      exact gcd_scale_primitive hprim1
    · simp only [hb, if_false, Bool.false_eq_true]
      exact gcd_scale_primitive ((primitive_sig _).mpr hprim1)
  have hg2 : Int.gcd (S.shellMap k q).1 (S.shellMap k q).2 =
      (((q.1 : ℤ) + 1).natAbs) := by
    unfold shellMap
    by_cases hb : q.2.2
    · simp only [hb, if_true]
      exact gcd_scale_primitive hprim2
    · simp only [hb, if_false, Bool.false_eq_true]
      exact gcd_scale_primitive ((primitive_sig _).mpr hprim2)
  have hgcd : (((p.1 : ℤ) + 1).natAbs) = (((q.1 : ℤ) + 1).natAbs) := by
    rw [← hg1, hpq, hg2]
  have hm_eq : ((p.1 : ℤ) + 1) = ((q.1 : ℤ) + 1) := by
    have h1 : ((((p.1 : ℤ) + 1).natAbs : ℤ)) = ((p.1 : ℤ) + 1) :=
      Int.natAbs_of_nonneg hm1.le
    have h2 : ((((q.1 : ℤ) + 1).natAbs : ℤ)) = ((q.1 : ℤ) + 1) :=
      Int.natAbs_of_nonneg hm2.le
    rw [← h1, ← h2, hgcd]
  have hn_eq : p.1 = q.1 := by omega
  rcases p with ⟨n, ⟨d, hd⟩, b⟩
  rcases q with ⟨n', ⟨d', hd'⟩, b'⟩
  simp only at hn_eq hpq
  subst hn_eq
  have hmpos : 0 < ((n : ℤ) + 1) := by omega
  simp only [shellMap] at hpq
  cases b <;> cases b' <;>
    simp only [Bool.false_eq_true, if_true, if_false] at hpq
  all_goals
    first
    | (have hpow : S.Mpow k d = S.Mpow k d' := scale_inj hmpos hpq
       have hdd : d = d' := by
         have := congrArg (S.MinvPow k) hpow
         simpa [S.MinvPow_Mpow] using this
       subst hdd; rfl)
    | (have hpow : sig (S.Mpow k d) = sig (S.Mpow k d') := scale_inj hmpos hpq
       have hpow' : S.Mpow k d = S.Mpow k d' := by
         have := congrArg sig hpow
         simpa [sig_sig] using this
       have hdd : d = d' := by
         have := congrArg (S.MinvPow k) hpow'
         simpa [S.MinvPow_Mpow] using this
       subst hdd; rfl)
    | (exfalso
       have h2 := congrArg Prod.snd (scale_inj hmpos hpq)
       simp only [sig] at h2
       have hpos1 := S.Mpow_second_pos k hd
       have hpos2 := S.Mpow_second_pos k hd'
       omega)

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma chamber_of_Ek {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) : S.chamber n := by
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, rfl⟩ | ⟨m, hm, d, hd, rfl⟩
  · exact (S.chamber_scale hm).mpr (S.chamber_Mpow k (S.reduced_chamber hd))
  · exact (S.chamber_scale hm).mpr
      ((S.chamber_sig_iff _).mpr (S.chamber_Mpow k (S.reduced_chamber hd)))

lemma n0_ne_zero_of_Ek {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) : n.2 ≠ 0 := by
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, rfl⟩ | ⟨m, hm, d, hd, rfl⟩
  · simp only [scale]
    have hpos := S.Mpow_second_pos k hd
    exact ne_of_gt (mul_pos hm hpos)
  · simp only [scale, sig]
    have hpos := S.Mpow_second_pos k hd
    have hneg : -((S.Mpow k d).2) < 0 := by omega
    exact ne_of_lt (mul_neg_of_pos_of_neg hm hneg)

lemma shellMap_surj (k : ℕ) :
    ∀ n : {n : ℤ × ℤ // n ∈ S.Ek k}, ∃ p : S.ShellIdx k, S.shellMap k p = n.1 := by
  intro n
  have hn := n.2
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, hnd⟩ | ⟨m, hm, d, hd, hnd⟩
  · have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
    have hpos : 1 ≤ m.toNat := by omega
    have hcast : (((m.toNat - 1 : ℕ) : ℤ) + 1) = m := by
      have hsub : (m.toNat - 1) + 1 = m.toNat := Nat.sub_add_cancel hpos
      have := congrArg (fun k : ℕ => (k : ℤ)) hsub
      push_cast at this
      rw [this, hm_nat]
    refine ⟨(m.toNat - 1, (⟨d, hd⟩, true)), ?_⟩
    unfold shellMap
    simp only [if_true]
    rw [hcast]
    exact hnd.symm
  · have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
    have hpos : 1 ≤ m.toNat := by omega
    have hcast : (((m.toNat - 1 : ℕ) : ℤ) + 1) = m := by
      have hsub : (m.toNat - 1) + 1 = m.toNat := Nat.sub_add_cancel hpos
      have := congrArg (fun k : ℕ => (k : ℤ)) hsub
      push_cast at this
      rw [this, hm_nat]
    refine ⟨(m.toNat - 1, (⟨d, hd⟩, false)), ?_⟩
    unfold shellMap
    simp only [Bool.false_eq_true, if_false]
    rw [hcast]
    exact hnd.symm

noncomputable def shellEquiv (k : ℕ) :
    S.ShellIdx k ≃ {n : ℤ × ℤ // n ∈ S.Ek k} := by
  refine Equiv.ofBijective
    (fun p : S.ShellIdx k => ⟨S.shellMap k p, S.shellMap_mem k p⟩) ?_
  constructor
  · intro p q hpq
    apply S.shellMap_inj k
    exact congrArg Subtype.val hpq
  · intro n
    obtain ⟨p, hp⟩ := S.shellMap_surj k n
    exact ⟨p, Subtype.ext hp⟩

lemma mem_Ek_iff_exists_shellMap (k : ℕ) (n : ℤ × ℤ) :
    n ∈ S.Ek k ↔ ∃ p : S.ShellIdx k, S.shellMap k p = n := by
  constructor
  · intro hn
    obtain ⟨p, hp⟩ := S.shellMap_surj k ⟨n, hn⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, rfl⟩
    exact S.shellMap_mem k p

theorem mem_Ek_unique {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : n.2 ≠ 0) :
    ∃! k : ℕ, n ∈ S.Ek k := by
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · -- n₀ < 0
    obtain ⟨t, ht, huniq⟩ := S.ladder_decomp_neg hn hneg
    rcases t with ⟨⟨m, hm⟩, k, ⟨d, hd⟩⟩
    simp only at ht huniq
    refine ⟨k, ?_, ?_⟩
    · change n ∈ S.Ek k
      rw [S.mem_Ek_iff]
      exact Or.inr ⟨m, hm, d, hd, ht.symm⟩
    · intro k' hk'
      rw [S.mem_Ek_iff] at hk'
      rcases hk' with ⟨m', hm', d', hd', h'⟩ | ⟨m', hm', d', hd', h'⟩
      · exfalso
        have hpos' := S.Mpow_second_pos k' hd'
        have h2 := congrArg Prod.snd h'
        simp only [scale] at h2
        have : (0 : ℤ) < m' * (S.Mpow k' d').2 := mul_pos hm' hpos'
        rw [← h2] at this
        omega
      · have ht' : scale m' (sig (S.Mpow k' d')) = n := h'.symm
        have heq := huniq (⟨m', hm'⟩, k', ⟨d', hd'⟩) ht'
        simpa using congrArg (fun t => t.2.1) heq
  · -- 0 < n₀
    obtain ⟨t, ht, huniq⟩ := S.ladder_decomp_pos hn hpos
    rcases t with ⟨⟨m, hm⟩, k, ⟨d, hd⟩⟩
    simp only [ladderPoint] at ht huniq
    refine ⟨k, ?_, ?_⟩
    · change n ∈ S.Ek k
      rw [S.mem_Ek_iff]
      exact Or.inl ⟨m, hm, d, hd, ht.symm⟩
    · intro k' hk'
      rw [S.mem_Ek_iff] at hk'
      rcases hk' with ⟨m', hm', d', hd', h'⟩ | ⟨m', hm', d', hd', h'⟩
      · have ht' : S.ladderPoint (⟨m', hm'⟩, k', ⟨d', hd'⟩) = n := by
          unfold ladderPoint
          simpa using h'.symm
        have heq := huniq (⟨m', hm'⟩, k', ⟨d', hd'⟩) ht'
        simpa using congrArg (fun t => t.2.1) heq
      · exfalso
        have hpos' := S.Mpow_second_pos k' hd'
        have h2 := congrArg Prod.snd h'
        simp only [scale, sig] at h2
        have : m' * (-(S.Mpow k' d').2) < 0 :=
          mul_neg_of_pos_of_neg hm' (by omega)
        rw [← h2] at this
        omega

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma summable_mterm : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-6 : ℤ)) := by
  have h : Summable ((fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) ∘ (fun n : ℕ => n + 1)) :=
    Summable.comp_injective (f := fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) summable_pow6 (by
      intro a b hab; exact Nat.succ.inj hab)
  refine h.congr (fun n => ?_)
  simp [Function.comp]

lemma tsum_mterm_eq_Z6 : (∑' n : ℕ, ((n : ℝ) + 1) ^ (-6 : ℤ)) = Z6 := by
  have h := Summable.tsum_eq_zero_add summable_pow6
  have h0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) = 0 := by norm_num
  rw [h0, zero_add] at h
  calc (∑' n : ℕ, ((n : ℝ) + 1) ^ (-6 : ℤ))
      = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) ^ (-6 : ℤ) := by
        congr 1; funext n; push_cast; ring
    _ = Z6 := h.symm

lemma w_shellMap' (k : ℕ) (p : S.ShellIdx k) :
    S.w (S.shellMap k p) = ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1 := by
  have hcast : (((p.1 : ℤ) + 1 : ℤ) : ℝ) = (p.1 : ℝ) + 1 := by push_cast; ring
  rw [S.w_shellMap k p, hcast]

lemma summable_prod_bool_of_nonneg {α : Type*} {f : α → ℝ}
    (hf : Summable f) (hnn : ∀ a, 0 ≤ f a) :
    Summable (fun p : α × Bool => f p.1) := by
  rw [summable_prod_of_nonneg (fun p => hnn p.1)]
  constructor
  · intro a
    exact Summable.of_finite
  · have h2 : ∀ a : α, (∑' b : Bool, f a) = 2 * f a := by
      intro a
      rw [tsum_bool]
      ring
    simp_rw [h2]
    exact Summable.mul_left 2 hf

lemma summable_shell_weight_index (k : ℕ) :
    Summable (fun p : S.ShellIdx k => S.w (S.shellMap k p)) := by
  have hf : (fun p : S.ShellIdx k => S.w (S.shellMap k p)) =
      (fun p : S.ShellIdx k => ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1) := by
    funext p
    exact S.w_shellMap' k p
  rw [hf]
  let R := {d : ℤ × ℤ // S.Reduced d}
  let fprod : ℕ × R → ℝ := fun a => ((a.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w a.2.1
  have hnn : ∀ a : ℕ × R, 0 ≤ fprod a := by
    intro a
    apply mul_nonneg
    · rw [zpow_neg]; positivity
    · exact S.w_nonneg a.2
  have hprod : Summable fprod := by
    rw [summable_prod_of_nonneg hnn]
    simp only [fprod]
    constructor
    · intro n
      exact Summable.mul_left (((n : ℝ) + 1) ^ (-6 : ℤ)) S.summable_w
    · have hts : ∀ n : ℕ,
          (∑' d : R, (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.w d.1) =
          (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.W := by
        intro n
        rw [tsum_mul_left]
        rfl
      simp_rw [hts]
      exact Summable.mul_right S.W summable_mterm
  have hleft : Summable (fun q : (ℕ × R) × Bool => fprod q.1) :=
    summable_prod_bool_of_nonneg hprod hnn
  let e : S.ShellIdx k ≃ (ℕ × R) × Bool := (Equiv.prodAssoc ℕ R Bool).symm
  have he := (Equiv.summable_iff (f := fun q : (ℕ × R) × Bool => fprod q.1) e).mpr hleft
  refine he.congr (fun p => ?_)
  simp [e, fprod, Equiv.prodAssoc]

lemma summable_shell_w (k : ℕ) :
    Summable (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => S.w n.1) := by
  have h := S.summable_shell_weight_index k
  have h' : Summable (fun p : S.ShellIdx k => S.w ((S.shellEquiv k p).1)) := by
    refine h.congr (fun p => ?_)
    rfl
  exact (Equiv.summable_iff (f := fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => S.w n.1)
    (S.shellEquiv k)).mp h'

/-- The constant shell mass `C_0 = 2 ζ(6) W`. -/
noncomputable def shellMass (k : ℕ) : ℝ :=
  ∑' n : {n : ℤ × ℤ // n ∈ S.Ek k}, S.w n.1

lemma shellMass_eq (k : ℕ) : S.shellMass k = 2 * Z6 * S.W := by
  unfold shellMass
  rw [← (S.shellEquiv k).tsum_eq (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => S.w n.1)]
  have hstep : (fun p : S.ShellIdx k => S.w ((S.shellEquiv k p).1)) =
      (fun p : S.ShellIdx k => S.w (S.shellMap k p)) := by
    funext p; rfl
  rw [hstep]
  simp_rw [S.w_shellMap']
  let R := {d : ℤ × ℤ // S.Reduced d}
  let f : S.ShellIdx k → ℝ := fun p => ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1
  have hsumm : Summable f := by
    refine (S.summable_shell_weight_index k).congr (fun p => ?_)
    exact S.w_shellMap' k p
  change (∑' p : S.ShellIdx k, f p) = 2 * Z6 * S.W
  rw [Summable.tsum_prod hsumm]
  have hinner : ∀ n : ℕ,
      (∑' q : R × Bool, f (n, q)) = 2 * (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.W := by
    intro n
    have hq : Summable (fun q : R × Bool => f (n, q)) := hsumm.prod_factor n
    rw [Summable.tsum_prod hq]
    have hb : ∀ d : R, (∑' b : Bool, f (n, (d, b))) =
        2 * ((((n : ℝ) + 1) ^ (-6 : ℤ)) * S.w d.1) := by
      intro d
      rw [tsum_bool]
      simp only [f]
      ring
    simp_rw [hb]
    rw [tsum_mul_left, tsum_mul_left]
    simp only [W]
    ring
  rw [tsum_congr hinner]
  have hconst : (fun n : ℕ => 2 * (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.W) =
      (fun n : ℕ => (2 * S.W) * (((n : ℝ) + 1) ^ (-6 : ℤ))) := by
    funext n; ring
  rw [hconst, tsum_mul_left, tsum_mterm_eq_Z6]
  ring

lemma C0_eq : 2 * Z6 * S.W = 2 * S.W * Z6 := by ring

end Setup
end TwistedOpen3

namespace TwistedOpen3

/-- Bounded twists on `ℤ²`. -/
def IsBoundedTwist (ε : ℤ × ℤ → ℝ) : Prop :=
  BddAbove (Set.range fun n => |ε n|)

/-- The sup norm `‖ε‖_∞` of a twist. -/
noncomputable def normInf (ε : ℤ × ℤ → ℝ) : ℝ := sSup (Set.range fun n => |ε n|)

lemma abs_le_normInf {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (n : ℤ × ℤ) :
    |ε n| ≤ normInf ε := le_csSup hε ⟨n, rfl⟩

lemma normInf_nonneg {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) : 0 ≤ normInf ε :=
  le_trans (abs_nonneg (ε 0)) (abs_le_normInf hε 0)

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma Qr_zpow_eq_inv_cube (n : ℤ × ℤ) :
    S.Qr n ^ (-3 : ℤ) = 1 / (S.Qr n) ^ 3 := by
  simp [zpow_neg]

lemma tanh_pos_of_pos {T : ℝ} (hT : 0 < T) : 0 < Real.tanh T := by
  have hmem0 : Real.tanh 0 ∈ Set.Ioo (-1) 1 := by
    rw [Real.tanh_zero]
    norm_num
  have hmemT : Real.tanh T ∈ Set.Ioo (-1) 1 := by
    have := Real.abs_tanh_lt_one T
    exact abs_lt.mp this
  have hlt : Real.artanh (Real.tanh 0) < Real.artanh (Real.tanh T) := by
    rw [Real.artanh_tanh, Real.artanh_tanh]
    exact hT
  have := (Real.artanh_lt_artanh_iff hmem0 hmemT).mp hlt
  simpa [Real.tanh_zero] using this

lemma abs_rap_lt_tanh {n : ℤ × ℤ} (hn : S.chamber n) {T : ℝ}
    (h : |S.rap n| < T) :
    |S.r * (n.2 : ℝ) / (n.1 : ℝ)| < Real.tanh T := by
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hc := S.chamber_components_pos hn
  have hxmem : S.r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Ioo (-1) 1 := by
    constructor
    · rw [lt_div_iff₀ hn4]; linarith [hc.2]
    · rw [div_lt_iff₀ hn4]; linarith [hc.1]
  have htmem : Real.tanh T ∈ Set.Ioo (-1) 1 := abs_lt.mp (Real.abs_tanh_lt_one T)
  have hnegmem : -Real.tanh T ∈ Set.Ioo (-1) 1 := by
    constructor
    · linarith [htmem.2]
    · linarith [htmem.1]
  have hup : S.r * (n.2 : ℝ) / (n.1 : ℝ) < Real.tanh T := by
    have h1 : Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ)) < T := (abs_lt.mp h).2
    have h2 : Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ)) < Real.artanh (Real.tanh T) := by
      rwa [Real.artanh_tanh]
    exact (Real.artanh_lt_artanh_iff hxmem htmem).mp h2
  have hlow : -Real.tanh T < S.r * (n.2 : ℝ) / (n.1 : ℝ) := by
    have h1 : -T < Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ)) := (abs_lt.mp h).1
    have hneg : Real.artanh (-Real.tanh T) = -T := by
      rw [show -Real.tanh T = Real.tanh (-T) from (Real.tanh_neg T).symm]
      exact Real.artanh_tanh (-T)
    rw [← hneg] at h1
    exact (Real.artanh_lt_artanh_iff hnegmem hxmem).mp h1
  exact abs_lt.mpr ⟨hlow, hup⟩

lemma Qr_lower_of_rap_lt {n : ℤ × ℤ} (hn : S.chamber n) {T : ℝ}
    (hT : 0 < T) (h : |S.rap n| < T) :
    (1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2 ≤ S.Qr n := by
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hx := S.abs_rap_lt_tanh hn h
  have hxlt : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| < 1 :=
    lt_trans hx (abs_lt.mp (Real.abs_tanh_lt_one T)).2
  have hsq' : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| ^ 2 ≤ (Real.tanh T) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hx) 2
  have hsqabs : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| ^ 2 =
      (S.r * (n.2 : ℝ)) ^ 2 / (n.1 : ℝ) ^ 2 := by
    rw [sq_abs, div_pow]
  have hQeq : S.Qr n = (n.1 : ℝ) ^ 2 * (1 - (S.r * (n.2 : ℝ) / (n.1 : ℝ)) ^ 2) := by
    unfold Qr
    field_simp [ne_of_gt hn4]
  rw [hQeq]
  have h1 : (S.r * (n.2 : ℝ) / (n.1 : ℝ)) ^ 2 ≤ (Real.tanh T) ^ 2 := by
    have := hsq'; rw [sq_abs] at this; exact this
  nlinarith [sq_nonneg (n.1 : ℝ), h1]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma Qr_inv_cube_bound {n : ℤ × ℤ} (hn : S.chamber n) {T : ℝ}
    (hT : 0 < T) (h : |S.rap n| < T) :
    S.Qr n ^ (-3 : ℤ) ≤
      (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
        ((1 / (1 + |(n.1 : ℝ)|) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3)) := by
  have hn1 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hx := S.abs_rap_lt_tanh hn h
  have htanh1 : |Real.tanh T| < 1 := Real.abs_tanh_lt_one T
  have hxlt : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| < 1 :=
    lt_trans hx (abs_lt.mp htanh1).2
  have habsx : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| =
      S.r * |(n.2 : ℝ)| / (n.1 : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos S.r_pos, abs_of_pos hn1]
  rw [habsx] at hxlt
  have hn2_le : |(n.2 : ℝ)| ≤ (n.1 : ℝ) := by
    have hr1 := S.one_lt_r
    have hmul : S.r * |(n.2 : ℝ)| < (n.1 : ℝ) := by
      have := (div_lt_iff₀ hn1).mp hxlt
      linarith
    nlinarith [S.r_pos, abs_nonneg (n.2 : ℝ)]
  have hn1_ge1 : 1 ≤ (n.1 : ℝ) := by
    have hZ : (1 : ℤ) ≤ n.1 := by
      have : (0 : ℤ) < n.1 := by exact_mod_cast hn1
      omega
    exact_mod_cast hZ
  have hcpos : 0 < 1 - (Real.tanh T) ^ 2 := by
    rw [abs_lt] at htanh1
    nlinarith
  have hQ := S.Qr_lower_of_rap_lt hn hT h
  have hQpos : 0 < S.Qr n := S.Qr_pos hn
  have hQ3 : ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 ≤ (S.Qr n) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hQ 3
  have hbasepos : 0 < ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 := by positivity
  have hstep1 : S.Qr n ^ (-3 : ℤ) ≤
      1 / ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 := by
    rw [S.Qr_zpow_eq_inv_cube]
    exact one_div_le_one_div_of_le hbasepos hQ3
  have hstep2 : 1 / ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 ≤
      (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
        ((1 / (1 + |(n.1 : ℝ)|) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3)) := by
    have habs1 : |(n.1 : ℝ)| = (n.1 : ℝ) := abs_of_pos hn1
    rw [habs1]
    have hfun2 : 1 / (1 + (n.1 : ℝ)) ^ 3 ≤ 1 / (1 + |(n.2 : ℝ)|) ^ 3 := by
      have hbase2 : 0 < 1 + |(n.2 : ℝ)| := by positivity
      have hle : (1 + |(n.2 : ℝ)|) ^ 3 ≤ (1 + (n.1 : ℝ)) ^ 3 := by
        exact pow_le_pow_left₀ (by linarith) (by linarith) 3
      exact one_div_le_one_div_of_le (pow_pos hbase2 3) hle
    have hprod : (1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + (n.1 : ℝ)) ^ 3) ≤
        (1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3) := by
      apply mul_le_mul_of_nonneg_left hfun2
      positivity
    have hden : (1 + (n.1 : ℝ)) ^ 6 ≤ 64 * (n.1 : ℝ) ^ 6 := by
      have h2 : 1 + (n.1 : ℝ) ≤ 2 * (n.1 : ℝ) := by linarith
      have h6 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (n.1 : ℝ)) h2 6
      have h2pow : (2 * (n.1 : ℝ)) ^ 6 = 64 * (n.1 : ℝ) ^ 6 := by ring
      rwa [h2pow] at h6
    have hinv : 1 / (n.1 : ℝ) ^ 6 ≤ 64 * (1 / (1 + (n.1 : ℝ)) ^ 6) := by
      have hd6 : 0 < (n.1 : ℝ) ^ 6 := pow_pos hn1 6
      have hq6 : 0 < (1 + (n.1 : ℝ)) ^ 6 := by positivity
      rw [show (64 : ℝ) * (1 / (1 + (n.1 : ℝ)) ^ 6) = 64 / (1 + (n.1 : ℝ)) ^ 6 by ring]
      rw [div_le_div_iff₀ hd6 hq6]
      simpa using hden
    have hsq : (1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + (n.1 : ℝ)) ^ 3) =
        1 / (1 + (n.1 : ℝ)) ^ 6 := by
      field_simp [ne_of_gt (by positivity : (0:ℝ) < 1 + (n.1 : ℝ))]
    calc 1 / ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3
        = (1 / (1 - (Real.tanh T) ^ 2) ^ 3) * (1 / (n.1 : ℝ) ^ 6) := by
          field_simp [ne_of_gt hcpos, ne_of_gt hn1]
      _ ≤ (1 / (1 - (Real.tanh T) ^ 2) ^ 3) *
            (64 * (1 / (1 + (n.1 : ℝ)) ^ 6)) := by
          apply mul_le_mul_of_nonneg_left hinv
          positivity
      _ = (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
            (1 / (1 + (n.1 : ℝ)) ^ 6) := by ring
      _ ≤ (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
            ((1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← hsq]
          exact hprod
  exact le_trans hstep1 hstep2

lemma summable_phi_base {T : ℝ} (hT : 0 < T) :
    Summable (fun n : ℤ × ℤ =>
      if S.chamber n ∧ |S.rap n| < T then S.Qr n ^ (-3 : ℤ) else 0) := by
  let C : ℝ := 64 / (1 - (Real.tanh T) ^ 2) ^ 3
  have hcpos : 0 < 1 - (Real.tanh T) ^ 2 := by
    have := Real.abs_tanh_lt_one T
    rw [abs_lt] at this
    nlinarith
  have hC : 0 ≤ C := by positivity
  have hmaj : Summable (fun n : ℤ × ℤ =>
      C * ((1 / (1 + |(n.1 : ℝ)|) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3))) :=
    Summable.mul_left C summable_hfun_prod
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmaj
  · by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos hn]
      have hQpos : 0 < S.Qr n := S.Qr_pos hn.1
      rw [S.Qr_zpow_eq_inv_cube]
      positivity
    · simp [hn]
  · by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos hn]
      exact S.Qr_inv_cube_bound hn.1 hT hn.2
    · simp only [if_neg hn]
      have h1 := hfun_pos n.1
      have h2 := hfun_pos n.2
      positivity

lemma summable_phi {T : ℝ} (hT : 0 < T) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    Summable (fun n : ℤ × ℤ =>
      if S.chamber n ∧ |S.rap n| < T then ε n * S.Qr n ^ (-3 : ℤ) else 0) := by
  have hbase := S.summable_phi_base hT
  refine Summable.of_norm_bounded (g := fun n : ℤ × ℤ =>
    normInf ε * (if S.chamber n ∧ |S.rap n| < T then S.Qr n ^ (-3 : ℤ) else 0)) ?_ ?_
  · exact Summable.mul_left (normInf ε) hbase
  · intro n
    by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos hn]
      rw [Real.norm_eq_abs, abs_mul]
      have hQpos := S.Qr_pos hn.1
      have hQp : 0 < S.Qr n ^ (-3 : ℤ) := by
        rw [S.Qr_zpow_eq_inv_cube]; positivity
      have hεle := abs_le_normInf hε n
      rw [abs_of_pos hQp]
      exact mul_le_mul_of_nonneg_right hεle hQp.le
    · simp [hn]

lemma summable_axis {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => normInf ε * (m : ℝ) ^ (-6 : ℤ)) ?_ ?_
  · exact Summable.mul_left (normInf ε) summable_pow6
  · intro m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have hle := abs_le_normInf hε ((m : ℤ), 0)
    calc (m : ℝ) ^ (-6 : ℤ) * |ε ((m : ℤ), 0)|
        ≤ (m : ℝ) ^ (-6 : ℤ) * normInf ε :=
          mul_le_mul_of_nonneg_left hle (pow6_term_nonneg m)
      _ = normInf ε * (m : ℝ) ^ (-6 : ℤ) := by ring

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### The ladder sums `g_O`, `c_O`, `G_ε`, `Σ_ε` and `Φ` -/

noncomputable def aEta : ℝ := 2 * Z6 * S.W / S.Delta

lemma aEta_pos : 0 < S.aEta := by
  unfold aEta
  have hW := S.W_pos
  have hZ := Z6_pos
  have hD := S.Delta_pos
  positivity

noncomputable def g (ε : ℤ × ℤ → ℝ) (d : ℤ × ℤ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
    (ε (scale (m : ℤ) (S.Mpow k d)) +
      ε (scale (m : ℤ) (sig (S.Mpow k d))))

lemma summable_g_term {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (k : ℕ) :
    Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ =>
    (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ)) ?_ ?_
  · exact Summable.mul_left (2 * normInf ε) summable_pow6
  · intro m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have h1 := abs_le_normInf hε (scale (m : ℤ) (S.Mpow k d))
    have h2 := abs_le_normInf hε (scale (m : ℤ) (sig (S.Mpow k d)))
    have habs : |ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d)))| ≤ 2 * normInf ε := by
      calc |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))|
          ≤ |ε (scale (m : ℤ) (S.Mpow k d))| +
            |ε (scale (m : ℤ) (sig (S.Mpow k d)))| := abs_add_le _ _
        _ ≤ normInf ε + normInf ε := add_le_add h1 h2
        _ = 2 * normInf ε := by ring
    calc (m : ℝ) ^ (-6 : ℤ) *
          |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))|
        ≤ (m : ℝ) ^ (-6 : ℤ) * (2 * normInf ε) :=
          mul_le_mul_of_nonneg_left habs (pow6_term_nonneg m)
      _ = (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ) := by ring

lemma g_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (k : ℕ) :
    |S.g ε d k| ≤ 2 * Z6 * normInf ε := by
  unfold g
  have hsumm := S.summable_g_term hε d k
  have habs : Summable (fun m : ℕ => |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|) := hsumm.abs
  have hnorm : |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  have hterm : ∀ m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|
      ≤ (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ) := by
    intro m
    rw [abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have h1 := abs_le_normInf hε (scale (m : ℤ) (S.Mpow k d))
    have h2 := abs_le_normInf hε (scale (m : ℤ) (sig (S.Mpow k d)))
    have habs2 : |ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d)))| ≤ 2 * normInf ε := by
      calc |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))|
          ≤ |ε (scale (m : ℤ) (S.Mpow k d))| +
            |ε (scale (m : ℤ) (sig (S.Mpow k d)))| := abs_add_le _ _
        _ ≤ normInf ε + normInf ε := add_le_add h1 h2
        _ = 2 * normInf ε := by ring
    calc (m : ℝ) ^ (-6 : ℤ) *
          |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))| 
        ≤ (m : ℝ) ^ (-6 : ℤ) * (2 * normInf ε) :=
          mul_le_mul_of_nonneg_left habs2 (pow6_term_nonneg m)
      _ = (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ) := by ring
  have hsum_le : (∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|)
      ≤ (∑' m : ℕ, (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ)) :=
    Summable.tsum_le_tsum hterm habs (Summable.mul_left (2 * normInf ε) summable_pow6)
  have hval : (∑' m : ℕ, (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ)) =
      (2 * normInf ε) * Z6 := by
    rw [tsum_mul_left]
    rfl
  calc |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
        (ε (scale (m : ℤ) (S.Mpow k d)) +
          ε (scale (m : ℤ) (sig (S.Mpow k d))))|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
        (ε (scale (m : ℤ) (S.Mpow k d)) +
          ε (scale (m : ℤ) (sig (S.Mpow k d))))| := hnorm
    _ ≤ (2 * normInf ε) * Z6 := by rw [← hval]; exact hsum_le
    _ = 2 * Z6 * normInf ε := by ring

noncomputable def c (ε : ℤ × ℤ → ℝ) (d : ℤ × ℤ) (K : ℕ) : ℝ :=
  ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, S.g ε d k

lemma c_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (K : ℕ) :
    |S.c ε d K| ≤ 2 * Z6 * normInf ε := by
  let B := 2 * Z6 * normInf ε
  have hB_nonneg : 0 ≤ B := by
    have := normInf_nonneg hε
    have hZ := Z6_pos
    positivity
  have hgB : ∀ k : ℕ, |S.g ε d k| ≤ B := fun k => S.g_bound hε d k
  have hsum_abs : |∑ k ∈ Finset.range K, S.g ε d k| ≤ (K : ℝ) * B := by
    calc |∑ k ∈ Finset.range K, S.g ε d k|
        ≤ ∑ k ∈ Finset.range K, |S.g ε d k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, B := Finset.sum_le_sum (fun k _ => hgB k)
      _ = (K : ℝ) * B := by simp
  by_cases hK : K = 0
  · subst hK
    unfold c
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, abs_zero]
    exact hB_nonneg
  · have hKpos : (0 : ℝ) < (K : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hK
    unfold c
    rw [abs_mul, abs_inv, abs_of_nonneg hKpos.le]
    calc ((K : ℝ)⁻¹) * |∑ k ∈ Finset.range K, S.g ε d k|
        ≤ ((K : ℝ)⁻¹) * ((K : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = B := by field_simp [ne_of_gt hKpos]

/-- The shell sum `G_ε(k) = Σ_O w_O g_O(k)`. -/
noncomputable def G (ε : ℤ × ℤ → ℝ) (k : ℕ) : ℝ :=
  ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.g ε d.1 k

lemma summable_G_term {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    Summable (fun d : {d : ℤ × ℤ // S.Reduced d} => S.w d.1 * S.g ε d.1 k) := by
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by
    have := normInf_nonneg hε; have := Z6_pos; positivity
  refine Summable.of_norm_bounded (g := fun d : {d : ℤ × ℤ // S.Reduced d} => B * S.w d.1) ?_ ?_
  · exact Summable.mul_left B S.summable_w
  · intro d
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hg := S.g_bound hε d.1 k
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.g ε d.1 k| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hg hw
      _ = B * S.w d.1 := by ring

lemma G_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    |S.G ε k| ≤ S.aEta * S.Delta * normInf ε := by
  unfold G
  have hsumm := S.summable_G_term hε k
  have habs := hsumm.abs
  have hnorm : |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.g ε d.1 k|
      ≤ ∑' d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.g ε d.1 k| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by have := normInf_nonneg hε; have := Z6_pos; positivity
  have hterm : ∀ d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.g ε d.1 k| ≤ B * S.w d.1 := by
    intro d
    rw [abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hg := S.g_bound hε d.1 k
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.g ε d.1 k| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hg hw
      _ = B * S.w d.1 := by ring
  have hsum_le := Summable.tsum_le_tsum hterm habs (Summable.mul_left B S.summable_w)
  have hval : (∑' d : {d : ℤ × ℤ // S.Reduced d}, B * S.w d.1) = B * S.W := by
    rw [tsum_mul_left]; rfl
  calc |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.g ε d.1 k|
      ≤ ∑' d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.g ε d.1 k| := hnorm
    _ ≤ B * S.W := by rw [← hval]; exact hsum_le
    _ = S.aEta * S.Delta * normInf ε := by
        unfold aEta
        unfold B
        field_simp [ne_of_gt S.Delta_pos]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The normalised ladder sum `Σ_ε(K) = Δ⁻¹ Σ_O w_O c_O(K)`. -/
noncomputable def SigmaEps (ε : ℤ × ℤ → ℝ) (K : ℕ) : ℝ :=
  S.Delta⁻¹ * ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K

lemma summable_sigma_term {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (K : ℕ) :
    Summable (fun d : {d : ℤ × ℤ // S.Reduced d} => S.w d.1 * S.c ε d.1 K) := by
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by have := normInf_nonneg hε; have := Z6_pos; positivity
  refine Summable.of_norm_bounded (g := fun d : {d : ℤ × ℤ // S.Reduced d} => B * S.w d.1) ?_ ?_
  · exact Summable.mul_left B S.summable_w
  · intro d
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hc := S.c_bound hε d.1 K
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.c ε d.1 K| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hc hw
      _ = B * S.w d.1 := by ring

lemma SigmaEps_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (K : ℕ) :
    |S.SigmaEps ε K| ≤ S.aEta * normInf ε := by
  unfold SigmaEps
  have hsumm := S.summable_sigma_term hε K
  have habs := hsumm.abs
  have hnorm : |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K|
      ≤ ∑' d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.c ε d.1 K| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by have := normInf_nonneg hε; have := Z6_pos; positivity
  have hterm : ∀ d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.c ε d.1 K| ≤ B * S.w d.1 := by
    intro d
    rw [abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hc := S.c_bound hε d.1 K
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.c ε d.1 K| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hc hw
      _ = B * S.w d.1 := by ring
  have hsum_le := Summable.tsum_le_tsum hterm habs (Summable.mul_left B S.summable_w)
  have hval : (∑' d : {d : ℤ × ℤ // S.Reduced d}, B * S.w d.1) = B * S.W := by
    rw [tsum_mul_left]; rfl
  have hDelta_inv : 0 ≤ S.Delta⁻¹ := inv_nonneg.mpr S.Delta_pos.le
  calc |S.Delta⁻¹ * ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K|
      = S.Delta⁻¹ * |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K| := by
        rw [abs_mul, abs_of_nonneg hDelta_inv]
    _ ≤ S.Delta⁻¹ * (B * S.W) := mul_le_mul_of_nonneg_left
        (le_trans hnorm (by rw [← hval]; exact hsum_le)) hDelta_inv
    _ = S.aEta * normInf ε := by
        unfold aEta B
        field_simp [ne_of_gt S.Delta_pos]

/-- The twisted staircase sum `Φ_C(T;ε)`. -/
noncomputable def Phi (T : ℝ) (ε : ℤ × ℤ → ℝ) : ℝ :=
  ∑' n : ℤ × ℤ,
    if S.chamber n ∧ |S.rap n| < T then ε n * S.Qr n ^ (-3 : ℤ) else 0

/-- The axis contribution `A_ε = Σ_{n₄≥1} ε(n₄,0) n₄⁻⁶`. -/
noncomputable def axis (ε : ℤ × ℤ → ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)

lemma axis_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    |axis ε| ≤ Z6 * normInf ε := by
  unfold axis
  have hsumm := summable_axis hε
  have habs := hsumm.abs
  have hnorm : |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  have hterm : ∀ m : ℕ, |(m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)|
      ≤ normInf ε * (m : ℝ) ^ (-6 : ℤ) := by
    intro m
    rw [abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have hle := abs_le_normInf hε ((m : ℤ), 0)
    calc (m : ℝ) ^ (-6 : ℤ) * |ε ((m : ℤ), 0)|
        ≤ (m : ℝ) ^ (-6 : ℤ) * normInf ε :=
          mul_le_mul_of_nonneg_left hle (pow6_term_nonneg m)
      _ = normInf ε * (m : ℝ) ^ (-6 : ℤ) := by ring
  have hsum_le := Summable.tsum_le_tsum hterm habs (Summable.mul_left (normInf ε) summable_pow6)
  have hval : (∑' m : ℕ, normInf ε * (m : ℝ) ^ (-6 : ℤ)) = normInf ε * Z6 := by
    rw [tsum_mul_left]; rfl
  calc |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)| := hnorm
    _ ≤ normInf ε * Z6 := by rw [← hval]; exact hsum_le
    _ = Z6 * normInf ε := by ring

end Setup
end TwistedOpen3

namespace TwistedOpen3

lemma summable_mul_prod_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))]
  constructor
  · intro a
    exact Summable.mul_left (f a) hg
  · have hts : ∀ a : α, (∑' b : β, f a * g b) = f a * (∑' b : β, g b) :=
      fun a => tsum_mul_left
    simp_rw [hts]
    exact Summable.mul_right (∑' b : β, g b) hf

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma g_eq_shift {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (k : ℕ) :
    S.g ε d k = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-6 : ℤ) *
      (ε (scale ((n : ℤ) + 1) (S.Mpow k d)) +
        ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d)))) := by
  unfold g
  have h := Summable.tsum_eq_zero_add (S.summable_g_term hε d k)
  have hw0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) = 0 := by norm_num
  rw [hw0, zero_mul, zero_add] at h
  rw [h]
  congr 1
  funext n
  have hcast1 : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by omega
  have hcast2 : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2]

lemma shell_sum_eq_G {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    (∑' n : {n : ℤ × ℤ // n ∈ S.Ek k}, ε n.1 * S.w n.1) = S.G ε k := by
  let R := {d : ℤ × ℤ // S.Reduced d}
  let F : S.ShellIdx k → ℝ := fun p =>
    ε (S.shellMap k p) * (((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1)
  have hw : Summable (fun p : S.ShellIdx k =>
      ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1) := by
    refine (S.summable_shell_weight_index k).congr (fun p => ?_)
    exact S.w_shellMap' k p
  have hF : Summable F := by
    refine Summable.of_norm_bounded (g := fun p : S.ShellIdx k =>
      normInf ε * (((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1)) ?_ ?_
    · exact Summable.mul_left (normInf ε) hw
    · intro p
      rw [Real.norm_eq_abs]
      dsimp [F]
      rw [abs_mul]
      have hnonneg : 0 ≤ (((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1.1 := by
        apply mul_nonneg
        · rw [zpow_neg]; positivity
        · exact S.w_nonneg p.2.1
      rw [abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_right (abs_le_normInf hε _) hnonneg
  -- rewrite LHS through the shell equivalence
  rw [← (S.shellEquiv k).tsum_eq (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} =>
    ε n.1 * S.w n.1)]
  have hstep : (fun p : S.ShellIdx k =>
      ε ((S.shellEquiv k p).1) * S.w ((S.shellEquiv k p).1)) = F := by
    funext p
    have hval : ((S.shellEquiv k p).1) = S.shellMap k p := rfl
    dsimp [F]
    rw [hval, S.w_shellMap' k p]
  rw [hstep]
  rw [Summable.tsum_prod hF]
  have hinner : ∀ n : ℕ, (∑' q : R × Bool, F (n, q)) =
      ∑' d : R, (((n : ℝ) + 1) ^ (-6 : ℤ) * S.w d.1) *
        (ε (scale ((n : ℤ) + 1) (S.Mpow k d.1)) +
          ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d.1)))) := by
    intro n
    have hq := hF.prod_factor n
    rw [Summable.tsum_prod hq]
    apply tsum_congr
    intro d
    rw [tsum_bool]
    dsimp [F, shellMap]
    push_cast
    ring
  rw [tsum_congr hinner]
  -- define H and prove summability
  let H : ℕ → R → ℝ := fun n d =>
    (((n : ℝ) + 1) ^ (-6 : ℤ) * S.w d.1) *
      (ε (scale ((n : ℤ) + 1) (S.Mpow k d.1)) +
        ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d.1))))
  have hH : Summable (Function.uncurry H) := by
    have hprod : Summable (fun p : ℕ × R =>
        (((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) := by
      refine summable_mul_prod_nonneg summable_mterm S.summable_w ?_ ?_
      · intro n; rw [zpow_neg]; positivity
      · intro d; exact S.w_nonneg d
    have hnonneg_prod : ∀ p : ℕ × R,
        0 ≤ ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) := by
      intro p
      apply mul_nonneg
      · rw [zpow_neg]; positivity
      · exact S.w_nonneg p.2
    refine Summable.of_norm_bounded (g := fun p : ℕ × R =>
      (2 * normInf ε) * ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1)) ?_ ?_
    · exact Summable.mul_left (2 * normInf ε) hprod
    · intro p
      rw [Real.norm_eq_abs]
      dsimp [Function.uncurry, H]
      rw [abs_mul, abs_of_nonneg (hnonneg_prod p)]
      have h1 := abs_le_normInf hε (scale (((p.1 : ℤ) + 1)) (S.Mpow k p.2.1))
      have h2 := abs_le_normInf hε (scale (((p.1 : ℤ) + 1)) (sig (S.Mpow k p.2.1)))
      have habs : |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1)) +
          ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))| ≤ 2 * normInf ε := by
        calc |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1)) +
              ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))|
            ≤ |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1))| +
              |ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))| := abs_add_le _ _
          _ ≤ normInf ε + normInf ε := add_le_add h1 h2
          _ = 2 * normInf ε := by ring
      calc ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) *
            |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1)) +
              ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))| 
          ≤ ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) * (2 * normInf ε) :=
            mul_le_mul_of_nonneg_left habs (hnonneg_prod p)
        _ = (2 * normInf ε) * ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) := by ring
  rw [← Summable.tsum_comm hH]
  have hgd : ∀ d : R, (∑' n : ℕ, H n d) = S.w d.1 * S.g ε d.1 k := by
    intro d
    rw [S.g_eq_shift hε d.1 k]
    have hfun : (fun n : ℕ => H n d) = fun n : ℕ =>
        S.w d.1 * (((n : ℝ) + 1) ^ (-6 : ℤ) *
          (ε (scale ((n : ℤ) + 1) (S.Mpow k d.1)) +
            ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d.1))))) := by
      funext n; dsimp [H]; ring
    rw [hfun, tsum_mul_left]
  simp_rw [hgd]
  rfl

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma w_eq_zpow (n : ℤ × ℤ) : S.w n = S.Qr n ^ (-3 : ℤ) := by
  unfold w
  simp [zpow_neg]

lemma w_nonneg_of_chamber {n : ℤ × ℤ} (hn : S.chamber n) : 0 ≤ S.w n := by
  unfold w
  have h := S.Qr_pos hn
  positivity

lemma rap_scale {m : ℤ} (hm : 0 < m) (n : ℤ × ℤ) :
    S.rap (scale m n) = S.rap n := by
  unfold rap scale
  push_cast
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have hratio : S.r * ((m : ℝ) * (n.2 : ℝ)) / ((m : ℝ) * (n.1 : ℝ)) =
      S.r * (n.2 : ℝ) / (n.1 : ℝ) := by
    by_cases h1 : (n.1 : ℝ) = 0
    · simp [h1]
    · field_simp [hmR, h1]
  rw [hratio]

lemma abs_rap_Ek {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) :
    ∃ d : ℤ × ℤ, S.Reduced d ∧ |S.rap n| = S.rap d + (k : ℝ) * S.Delta := by
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, hnd⟩ | ⟨m, hm, d, hd, hnd⟩
  · refine ⟨d, hd, ?_⟩
    rw [hnd, S.rap_scale hm (S.Mpow k d), S.rap_Mpow k (S.reduced_chamber hd)]
    have hpos : 0 < S.rap d + (k : ℝ) * S.Delta := by
      have h1 := S.reduced_rap_pos hd
      have h2 := S.Delta_pos
      positivity
    rw [abs_of_pos hpos]
  · refine ⟨d, hd, ?_⟩
    rw [hnd, S.rap_scale hm (sig (S.Mpow k d))]
    have hch := S.chamber_Mpow k (S.reduced_chamber hd)
    rw [S.rap_sig hch, S.rap_Mpow k (S.reduced_chamber hd)]
    have hpos : 0 < S.rap d + (k : ℝ) * S.Delta := by
      have h1 := S.reduced_rap_pos hd
      have h2 := S.Delta_pos
      positivity
    rw [abs_neg, abs_of_pos hpos]

lemma abs_rap_Ek_bounds {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) :
    (k : ℝ) * S.Delta < |S.rap n| ∧ |S.rap n| ≤ ((k : ℝ) + 1) * S.Delta := by
  obtain ⟨d, hd, heq⟩ := S.abs_rap_Ek hn
  rw [heq]
  have h1 := S.reduced_rap_pos hd
  have h2 := S.reduced_rap_le hd
  have hΔ := S.Delta_pos
  constructor <;> nlinarith

lemma summable_shell_eps_w {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    Summable (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => ε n.1 * S.w n.1) := by
  refine Summable.of_norm_bounded (g := fun n : {n : ℤ × ℤ // n ∈ S.Ek k} =>
    normInf ε * S.w n.1) ?_ ?_
  · exact Summable.mul_left (normInf ε) (S.summable_shell_w k)
  · intro n
    rw [Real.norm_eq_abs, abs_mul]
    have hwn : 0 ≤ S.w n.1 := S.w_nonneg_of_chamber (S.chamber_of_Ek n.2)
    rw [abs_of_nonneg hwn]
    exact mul_le_mul_of_nonneg_right (abs_le_normInf hε n.1) hwn

lemma summable_cut_w {T : ℝ} (hT : 0 < T) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    Summable (fun n : ℤ × ℤ =>
      if S.chamber n ∧ |S.rap n| < T then ε n * S.w n else 0) := by
  have h := S.summable_phi hT hε
  refine h.congr (fun n => ?_)
  by_cases hn : S.chamber n ∧ |S.rap n| < T
  · simp only [if_pos hn]
    rw [S.w_eq_zpow]
  · simp [hn]

end Setup
end TwistedOpen3

namespace TwistedOpen3

/-- The equivalence `ℕ ≃ {m : ℕ // 0 < m}`, `n ↦ n+1`. -/
def natSuccEquiv : ℕ ≃ {m : ℕ // 0 < m} where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun m := m.1 - 1
  left_inv n := by simp
  right_inv m := by
    apply Subtype.ext
    have h1 : 1 ≤ m.1 := m.2
    exact Nat.sub_add_cancel h1

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The axis contribution written as a sum over `ℤ²`. -/
noncomputable def axisTerm (ε : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  if S.chamber n ∧ n.2 = 0 then ε n * S.Qr n ^ (-3 : ℤ) else 0

noncomputable def axisEquiv :
    {m : ℕ // 0 < m} ≃ {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} where
  toFun m := ⟨((m.1 : ℤ), 0), by
    constructor
    · unfold chamber
      simp only [Int.cast_zero, abs_zero, mul_zero]
      exact_mod_cast m.2
    · rfl⟩
  invFun n := ⟨n.1.1.toNat, by
    have hpos : (0 : ℝ) < (n.1.1 : ℝ) := S.chamber_n4_pos n.2.1
    have hZ : (0 : ℤ) < n.1.1 := by exact_mod_cast hpos
    omega⟩
  left_inv m := by
    apply Subtype.ext
    have hm : (0 : ℤ) < (m.1 : ℤ) := by exact_mod_cast m.2
    simp only
    have h := Int.toNat_of_nonneg (a := (m.1 : ℤ)) hm.le
    omega
  right_inv n := by
    apply Subtype.ext
    have hpos : (0 : ℤ) < n.1.1 := by
      have := S.chamber_n4_pos n.2.1
      exact_mod_cast this
    ext
    · simp only
      exact Int.toNat_of_nonneg hpos.le
    · simp only
      exact n.2.2.symm

lemma axisTerm_eq_indicator (ε : ℤ × ℤ → ℝ) :
    S.axisTerm ε = ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0}.indicator
      (fun n => ε n * S.Qr n ^ (-3 : ℤ))) := by
  funext n
  unfold axisTerm
  by_cases hn : S.chamber n ∧ n.2 = 0
  · have hmem : n ∈ ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0} : Set (ℤ × ℤ)) := hn
    simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
  · have hnot : n ∉ ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0} : Set (ℤ × ℤ)) := hn
    simp only [Set.indicator_apply, if_neg hn, if_neg hnot]

lemma axisEquiv_term (ε : ℤ × ℤ → ℝ) (m : {m : ℕ // 0 < m}) :
    ε ((S.axisEquiv m).1) * S.Qr ((S.axisEquiv m).1) ^ (-3 : ℤ) =
      (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0)) := by
  have hval : (S.axisEquiv m).1 = ((m.1 : ℤ), 0) := rfl
  rw [hval]
  have hQ : S.Qr (((m.1 : ℤ)), 0) = (m.1 : ℝ) ^ 2 := by
    unfold Qr
    push_cast
    ring
  have hQz : S.Qr (((m.1 : ℤ)), 0) = (m.1 : ℝ) ^ (2 : ℤ) := by
    rw [hQ]
    exact (zpow_natCast (m.1 : ℝ) 2).symm
  rw [hQz, ← zpow_mul]
  norm_num
  ring

lemma axis_eq_tsum_axisTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    (∑' n : ℤ × ℤ, S.axisTerm ε n) = axis ε := by
  have hind : S.axisTerm ε = ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0}.indicator
      (fun n => ε n * S.Qr n ^ (-3 : ℤ))) := S.axisTerm_eq_indicator ε
  rw [hind, ← tsum_subtype ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0} : Set (ℤ × ℤ))
    (fun n => ε n * S.Qr n ^ (-3 : ℤ))]
  change (∑' x : {x : ℤ × ℤ // S.chamber x ∧ x.2 = 0},
    ε x.1 * S.Qr x.1 ^ (-3 : ℤ)) = axis ε
  rw [← (S.axisEquiv).tsum_eq
    (fun x : {x : ℤ × ℤ // S.chamber x ∧ x.2 = 0} => ε x.1 * S.Qr x.1 ^ (-3 : ℤ))]
  rw [tsum_congr (fun m : {m : ℕ // 0 < m} => S.axisEquiv_term ε m)]
  rw [← (natSuccEquiv).tsum_eq (fun m : {m : ℕ // 0 < m} =>
    (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0)))]
  have h := Summable.tsum_eq_zero_add (summable_axis hε)
  have h0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) * ε (((0 : ℕ) : ℤ), 0) = 0 := by
    norm_num
  rw [h0, zero_add] at h
  have hcongr : (fun n : ℕ => (((natSuccEquiv n).1 : ℝ) ^ (-6 : ℤ)) *
      ε (((natSuccEquiv n).1 : ℤ), 0)) =
      fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
        ε ((((n + 1 : ℕ)) : ℤ), 0) := by
    funext n; rfl
  rw [hcongr]
  exact h.symm

lemma summable_axisTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    Summable (S.axisTerm ε) := by
  have hg := summable_axis hε
  have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      ε ((((n + 1 : ℕ)) : ℤ), 0)) :=
    Summable.comp_injective (f := fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) * ε (((m : ℤ)), 0))
      hg (by intro a b hab; exact Nat.succ.inj hab)
  have hpos : Summable (fun m : {m : ℕ // 0 < m} =>
      (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0))) := by
    have hcomp : Summable ((fun m : {m : ℕ // 0 < m} =>
        (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0))) ∘ natSuccEquiv) := by
      refine hshift.congr (fun n => ?_)
      simp [Function.comp, natSuccEquiv]
    exact (Equiv.summable_iff (f := fun m : {m : ℕ // 0 < m} =>
      (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0))) (natSuccEquiv)).mp hcomp
  have hsub : Summable (fun n : {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} =>
      ε n.1 * S.Qr n.1 ^ (-3 : ℤ)) := by
    have hcomp : Summable ((fun n : {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} =>
        ε n.1 * S.Qr n.1 ^ (-3 : ℤ)) ∘ S.axisEquiv) := by
      refine hpos.congr (fun m => ?_)
      exact (S.axisEquiv_term ε m).symm
    exact (Equiv.summable_iff (f := fun n : {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} =>
      ε n.1 * S.Qr n.1 ^ (-3 : ℤ)) (S.axisEquiv)).mp hcomp
  have hind := (summable_subtype_iff_indicator (f := fun n : ℤ × ℤ => ε n * S.Qr n ^ (-3 : ℤ))
    (s := {n : ℤ × ℤ | S.chamber n ∧ n.2 = 0})).mp hsub
  exact hind.congr (fun n => by
    rw [← S.axisTerm_eq_indicator ε])

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

noncomputable def shellTerm (ε : ℤ × ℤ → ℝ) (k : ℕ) (n : ℤ × ℤ) : ℝ :=
  if n ∈ S.Ek k then ε n * S.w n else 0

lemma summable_shellTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    Summable (S.shellTerm ε k) := by
  have hsub := S.summable_shell_eps_w hε k
  have hind := (summable_subtype_iff_indicator
    (f := fun n : ℤ × ℤ => ε n * S.w n) (s := {n : ℤ × ℤ | n ∈ S.Ek k})).mp ?_
  · refine hind.congr (fun n => ?_)
    unfold shellTerm
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  · exact hsub

lemma tsum_shellTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    (∑' n : ℤ × ℤ, S.shellTerm ε k n) = S.G ε k := by
  have hind : S.shellTerm ε k = ({n : ℤ × ℤ | n ∈ S.Ek k}.indicator
      (fun n => ε n * S.w n)) := by
    funext n
    unfold shellTerm
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  rw [hind, ← tsum_subtype ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ))
    (fun n => ε n * S.w n)]
  exact S.shell_sum_eq_G hε k

/-- `N = ⌊T/Δ⌋` (as a natural number). -/
noncomputable def Nshell (T : ℝ) : ℕ := (Int.floor (T / S.Delta)).toNat

lemma Nshell_spec {T : ℝ} (hT : 0 < T) :
    (S.Nshell T : ℝ) * S.Delta ≤ T ∧
      T < ((S.Nshell T : ℝ) + 1) * S.Delta := by
  let q := T / S.Delta
  have hq : 0 ≤ q := by
    unfold q
    exact div_nonneg hT.le S.Delta_pos.le
  have hfl : 0 ≤ Int.floor q := Int.floor_nonneg.mpr hq
  have hcast : ((S.Nshell T : ℕ) : ℤ) = Int.floor q := by
    unfold Nshell
    exact Int.toNat_of_nonneg hfl
  have hcastR : (S.Nshell T : ℝ) = (Int.floor q : ℝ) := by
    rw [← hcast]
    push_cast
    ring
  have hqmul : q * S.Delta = T := by
    unfold q
    field_simp [ne_of_gt S.Delta_pos]
  constructor
  · have h := mul_le_mul_of_nonneg_right (Int.floor_le q) S.Delta_pos.le
    rw [hqmul, ← hcastR] at h
    exact h
  · have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one q) S.Delta_pos
    rw [hqmul, ← hcastR] at h
    exact h

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

noncomputable def cutTerm (ε : ℤ × ℤ → ℝ) (T : ℝ) (n : ℤ × ℤ) : ℝ :=
  if S.chamber n ∧ |S.rap n| < T then ε n * S.w n else 0

lemma Phi_eq_tsum_cut (T : ℝ) (ε : ℤ × ℤ → ℝ) :
    S.Phi T ε = ∑' n : ℤ × ℤ, S.cutTerm ε T n := by
  unfold Phi cutTerm
  apply tsum_congr
  intro n
  by_cases hn : S.chamber n ∧ |S.rap n| < T
  · simp only [if_pos hn]
    rw [S.w_eq_zpow]
  · simp [hn]

lemma summable_shellW (k : ℕ) :
    Summable (fun n : ℤ × ℤ => if n ∈ S.Ek k then S.w n else 0) := by
  have hsub := (summable_subtype_iff_indicator
    (f := fun n : ℤ × ℤ => S.w n) (s := {n : ℤ × ℤ | n ∈ S.Ek k})).mp ?_
  · refine hsub.congr (fun n => ?_)
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  · have h := S.summable_shell_w k
    exact h

lemma tsum_shellW (k : ℕ) :
    (∑' n : ℤ × ℤ, (if n ∈ S.Ek k then S.w n else 0)) = S.shellMass k := by
  have hind : (fun n : ℤ × ℤ => if n ∈ S.Ek k then S.w n else 0) =
      ({n : ℤ × ℤ | n ∈ S.Ek k}.indicator (fun n => S.w n)) := by
    funext n
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  rw [hind, ← tsum_subtype ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ))
    (fun n => S.w n)]
  rfl

lemma shell_diff_pointwise_lt {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ}
    (hT : 0 < T) {N : ℕ} (hlo : (N : ℝ) * S.Delta < T)
    (hhi : T < ((N : ℝ) + 1) * S.Delta) (n : ℤ × ℤ) :
    |S.cutTerm ε T n - S.axisTerm ε n -
        ∑ k ∈ Finset.range N, S.shellTerm ε k n|
      ≤ normInf ε * (if n ∈ S.Ek N then S.w n else 0) := by
  by_cases hnch : S.chamber n
  · by_cases hn0 : n.2 = 0
    · have hrap0 : S.rap n = 0 := by
        unfold rap
        rw [hn0]
        simp
      have hcut : S.cutTerm ε T n = ε n * S.w n := by
        unfold cutTerm
        rw [if_pos ⟨hnch, by rw [hrap0, abs_zero]; exact hT⟩]
      have haxis : S.axisTerm ε n = ε n * S.w n := by
        unfold axisTerm
        rw [if_pos ⟨hnch, hn0⟩, S.w_eq_zpow]
      have hshell0 : ∀ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
        intro k hk
        unfold shellTerm
        have hnot : n ∉ S.Ek k := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
        rw [if_neg hnot]
      have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
        Finset.sum_eq_zero hshell0
      have hind0 : n ∉ S.Ek N := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
      rw [hcut, haxis, hsum0, if_neg hind0]
      simp
    · obtain ⟨k0, hk0, huniq⟩ := S.mem_Ek_unique hnch hn0
      have hshellk : ∀ k : ℕ, S.shellTerm ε k n =
          if k = k0 then ε n * S.w n else 0 := by
        intro k
        unfold shellTerm
        by_cases h : k = k0
        · subst h
          rw [if_pos hk0, if_pos rfl]
        · have hnot : n ∉ S.Ek k := fun hmem => h (huniq k hmem)
          rw [if_neg hnot, if_neg h]
      have hsum : ∑ k ∈ Finset.range N, S.shellTerm ε k n =
          if k0 < N then ε n * S.w n else 0 := by
        by_cases hkN : k0 < N
        · rw [if_pos hkN]
          have hmem := Finset.mem_range.mpr hkN
          rw [Finset.sum_eq_single k0]
          · simp [hshellk k0]
          · intro k hk hne
            rw [hshellk k, if_neg hne]
          · intro hnot
            exact absurd hmem hnot
        · rw [if_neg hkN]
          refine Finset.sum_eq_zero (fun k hk => ?_)
          have hkne : k ≠ k0 := by
            intro h; subst h; exact hkN (Finset.mem_range.mp hk)
          rw [hshellk k, if_neg hkne]
      have haxis0 : S.axisTerm ε n = 0 := by
        unfold axisTerm
        rw [if_neg]
        intro h
        exact hn0 h.2
      have hcutdef : S.cutTerm ε T n = if |S.rap n| < T then ε n * S.w n else 0 := by
        unfold cutTerm
        by_cases h : |S.rap n| < T <;> simp [hnch, h]
      by_cases hlt : k0 < N
      · have hcut1 : S.cutTerm ε T n = ε n * S.w n := by
          rw [hcutdef, if_pos]
          have hb := S.abs_rap_Ek_bounds hk0
          have hk1 : (k0 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have hΔ := S.Delta_pos
          have hle : |S.rap n| ≤ (N : ℝ) * S.Delta := by
            calc |S.rap n| ≤ ((k0 : ℝ) + 1) * S.Delta := hb.2
              _ ≤ (N : ℝ) * S.Delta := mul_le_mul_of_nonneg_right hk1 hΔ.le
          linarith
        have hsum1 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = ε n * S.w n := by
          rw [hsum, if_pos hlt]
        rw [hcut1, haxis0, hsum1]
        have hindN : n ∉ S.Ek N := by
          intro hmem
          have := huniq N hmem
          omega
        rw [if_neg hindN]
        ring_nf
        simp
      · by_cases hgt : N < k0
        · have hcut0 : S.cutTerm ε T n = 0 := by
            rw [hcutdef, if_neg]
            have hb := S.abs_rap_Ek_bounds hk0
            have hk1 : (N : ℝ) + 1 ≤ (k0 : ℝ) := by
              have : N + 1 ≤ k0 := Nat.succ_le_of_lt hgt
              exact_mod_cast this
            have hΔ := S.Delta_pos
            have hmul : ((N : ℝ) + 1) * S.Delta ≤ (k0 : ℝ) * S.Delta :=
              mul_le_mul_of_nonneg_right hk1 hΔ.le
            linarith [hb.1, hhi, hmul]
          have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
            rw [hsum, if_neg (by omega)]
          have hindN : n ∉ S.Ek N := by
            intro hmem
            have := huniq N hmem
            omega
          rw [hcut0, haxis0, hsum0, if_neg hindN]
          simp
        · have hk0N : k0 = N := by omega
          rw [hk0N] at hk0 hsum
          have hsumN : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
            rw [hsum, if_neg (lt_irrefl N)]
          rw [if_pos hk0, hsumN, haxis0, hcutdef]
          by_cases hcut : |S.rap n| < T
          · rw [if_pos hcut]
            have hwnn := S.w_nonneg_of_chamber hnch
            simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hwnn]
            exact mul_le_mul_of_nonneg_right (abs_le_normInf hε n) hwnn
          · rw [if_neg hcut]
            simp
            exact mul_nonneg (normInf_nonneg hε) (S.w_nonneg_of_chamber hnch)
  · have hcut0 : S.cutTerm ε T n = 0 := by
      unfold cutTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have haxis0 : S.axisTerm ε n = 0 := by
      unfold axisTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have hshell0 : ∀ k, S.shellTerm ε k n = 0 := by
      intro k
      unfold shellTerm
      have hnot : n ∉ S.Ek k := fun hmem => hnch (S.chamber_of_Ek hmem)
      rw [if_neg hnot]
    have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
      Finset.sum_eq_zero (fun k hk => hshell0 k)
    have hind0 : n ∉ S.Ek N := fun hmem => hnch (S.chamber_of_Ek hmem)
    rw [hcut0, haxis0, hsum0, if_neg hind0]
    simp

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma shell_diff_pointwise_eq {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ}
    {N : ℕ} (hNpos : 1 ≤ N) (hT : T = (N : ℝ) * S.Delta) (n : ℤ × ℤ) :
    |S.cutTerm ε T n - S.axisTerm ε n -
        ∑ k ∈ Finset.range N, S.shellTerm ε k n|
      ≤ normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
  by_cases hnch : S.chamber n
  · by_cases hn0 : n.2 = 0
    · have hrap0 : S.rap n = 0 := by
        unfold rap
        rw [hn0]
        simp
      have hTpos : 0 < T := by
        rw [hT]
        have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : N ≠ 0))
        exact mul_pos hN S.Delta_pos
      have hcut : S.cutTerm ε T n = ε n * S.w n := by
        unfold cutTerm
        rw [if_pos ⟨hnch, by rw [hrap0, abs_zero]; exact hTpos⟩]
      have haxis : S.axisTerm ε n = ε n * S.w n := by
        unfold axisTerm
        rw [if_pos ⟨hnch, hn0⟩, S.w_eq_zpow]
      have hshell0 : ∀ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
        intro k hk
        unfold shellTerm
        have hnot : n ∉ S.Ek k := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
        rw [if_neg hnot]
      have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
        Finset.sum_eq_zero hshell0
      have hind0 : n ∉ S.Ek (N - 1) := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
      rw [hcut, haxis, hsum0, if_neg hind0]
      simp
    · obtain ⟨k0, hk0, huniq⟩ := S.mem_Ek_unique hnch hn0
      have hshellk : ∀ k : ℕ, S.shellTerm ε k n =
          if k = k0 then ε n * S.w n else 0 := by
        intro k
        unfold shellTerm
        by_cases h : k = k0
        · subst h
          rw [if_pos hk0, if_pos rfl]
        · have hnot : n ∉ S.Ek k := fun hmem => h (huniq k hmem)
          rw [if_neg hnot, if_neg h]
      have hsum : ∑ k ∈ Finset.range N, S.shellTerm ε k n =
          if k0 < N then ε n * S.w n else 0 := by
        by_cases hkN : k0 < N
        · rw [if_pos hkN]
          have hmem := Finset.mem_range.mpr hkN
          rw [Finset.sum_eq_single k0]
          · simp [hshellk k0]
          · intro k hk hne
            rw [hshellk k, if_neg hne]
          · intro hnot
            exact absurd hmem hnot
        · rw [if_neg hkN]
          refine Finset.sum_eq_zero (fun k hk => ?_)
          have hkne : k ≠ k0 := by
            intro h; subst h; exact hkN (Finset.mem_range.mp hk)
          rw [hshellk k, if_neg hkne]
      have haxis0 : S.axisTerm ε n = 0 := by
        unfold axisTerm
        rw [if_neg]
        intro h
        exact hn0 h.2
      have hcutdef : S.cutTerm ε T n = if |S.rap n| < T then ε n * S.w n else 0 := by
        unfold cutTerm
        by_cases h : |S.rap n| < T <;> simp [hnch, h]
      by_cases hlt : k0 < N - 1
      · have hk0N : k0 < N := by omega
        have hcut1 : S.cutTerm ε T n = ε n * S.w n := by
          rw [hcutdef, if_pos]
          have hb := S.abs_rap_Ek_bounds hk0
          have hk1 : (k0 : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by
            have : k0 + 1 ≤ N - 1 := Nat.succ_le_of_lt hlt
            exact_mod_cast this
          have hΔ := S.Delta_pos
          have hle : |S.rap n| ≤ ((N - 1 : ℕ) : ℝ) * S.Delta := by
            calc |S.rap n| ≤ ((k0 : ℝ) + 1) * S.Delta := hb.2
              _ ≤ ((N - 1 : ℕ) : ℝ) * S.Delta := mul_le_mul_of_nonneg_right hk1 hΔ.le
          have hltT : ((N - 1 : ℕ) : ℝ) * S.Delta < T := by
            have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
              have : (N - 1) + 1 = N := Nat.sub_add_cancel hNpos
              exact_mod_cast this
            rw [hT]
            nlinarith
          linarith
        have hsum1 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = ε n * S.w n := by
          rw [hsum, if_pos hk0N]
        have hindN : n ∉ S.Ek (N - 1) := by
          intro hmem
          have := huniq (N - 1) hmem
          omega
        rw [hcut1, haxis0, hsum1, if_neg hindN]
        ring_nf
        simp
      · by_cases heq : k0 = N - 1
        · have hk0N : k0 < N := by omega
          have hsum1 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = ε n * S.w n := by
            rw [hsum, if_pos hk0N]
          have hind : n ∈ S.Ek (N - 1) := by rwa [← heq]
          rw [if_pos hind]
          have hwnn := S.w_nonneg_of_chamber hnch
          rw [hsum1, haxis0]
          by_cases hcut : |S.rap n| < T
          · have hdiff : S.cutTerm ε T n - 0 - ε n * S.w n = 0 := by
              rw [hcutdef, if_pos hcut]; ring
            rw [hdiff, abs_zero]
            exact mul_nonneg (normInf_nonneg hε) hwnn
          · have hdiff : S.cutTerm ε T n - 0 - ε n * S.w n = -(ε n * S.w n) := by
              rw [hcutdef, if_neg hcut]; ring
            rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hwnn]
            exact mul_le_mul_of_nonneg_right (abs_le_normInf hε n) hwnn
        · have hk0N : ¬ k0 < N := by omega
          have hcut0 : S.cutTerm ε T n = 0 := by
            rw [hcutdef, if_neg]
            have hb := S.abs_rap_Ek_bounds hk0
            have hk1 : (N : ℝ) ≤ (k0 : ℝ) := by
              have : N ≤ k0 := by omega
              exact_mod_cast this
            have hΔ := S.Delta_pos
            have hge : T ≤ (k0 : ℝ) * S.Delta := by
              rw [hT]
              exact mul_le_mul_of_nonneg_right hk1 hΔ.le
            linarith [hb.1, hge]
          have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
            rw [hsum, if_neg hk0N]
          have hindN : n ∉ S.Ek (N - 1) := by
            intro hmem
            have := huniq (N - 1) hmem
            omega
          rw [hcut0, haxis0, hsum0, if_neg hindN]
          simp
  · have hcut0 : S.cutTerm ε T n = 0 := by
      unfold cutTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have haxis0 : S.axisTerm ε n = 0 := by
      unfold axisTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have hshell0 : ∀ k, S.shellTerm ε k n = 0 := by
      intro k
      unfold shellTerm
      have hnot : n ∉ S.Ek k := fun hmem => hnch (S.chamber_of_Ek hmem)
      rw [if_neg hnot]
    have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
      Finset.sum_eq_zero (fun k hk => hshell0 k)
    have hind0 : n ∉ S.Ek (N - 1) := fun hmem => hnch (S.chamber_of_Ek hmem)
    rw [hcut0, haxis0, hsum0, if_neg hind0]
    simp

end Setup
end TwistedOpen3


set_option maxHeartbeats 1000000

open Filter
open scoped Topology BigOperators

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The shell weight bound: for `T = N Δ`, the difference between `Φ_C(T;ε)`, the axis
`A_ε` and the first `N` shell sums is bounded by `‖ε‖_∞ 2 ζ(6) W`. -/
theorem shell_bound_mul {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {N : ℕ} (hN : 1 ≤ N) :
    |S.Phi ((N : ℝ) * S.Delta) ε - axis ε -
        ∑ k ∈ Finset.range N, S.G ε k|
      ≤ normInf ε * (2 * Z6 * S.W) := by
  classical
  set T : ℝ := (N : ℝ) * S.Delta with hTdef
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hTpos : 0 < T := mul_pos hNreal S.Delta_pos
  let F : ℤ × ℤ → ℝ := fun n =>
    S.cutTerm ε T n - S.axisTerm ε n - ∑ k ∈ Finset.range N, S.shellTerm ε k n
  have hFsum : Summable F := by
    have hc : Summable (fun n => S.cutTerm ε T n) := by
      have := S.summable_cut_w hTpos hε
      exact this.congr (fun n => by rfl)
    have ha : Summable (fun n => S.axisTerm ε n) := S.summable_axisTerm hε
    have hs : Summable (fun n => ∑ k ∈ Finset.range N, S.shellTerm ε k n) := by
      refine summable_sum (fun k hk => ?_)
      exact S.summable_shellTerm hε k
    exact (hc.sub ha).sub hs
  have hpoint : ∀ n : ℤ × ℤ,
      |F n| ≤ normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
    intro n
    have h := S.shell_diff_pointwise_eq hε (N := N) hN (T := T) hTdef n
    exact h
  have hbound : Summable (fun n : ℤ × ℤ =>
      normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0)) :=
    (S.summable_shellW (N - 1)).mul_left (normInf ε)
  have hnorm := norm_tsum_le_tsum_norm (hFsum.norm)
  have hle : (∑' n : ℤ × ℤ, ‖F n‖) ≤
      ∑' n : ℤ × ℤ, normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
    refine Summable.tsum_le_tsum (fun n => ?_) (hFsum.norm) hbound
    rw [Real.norm_eq_abs]
    exact hpoint n
  have hbound_eq : (∑' n : ℤ × ℤ,
      normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0))
      = normInf ε * (2 * Z6 * S.W) := by
    rw [tsum_mul_left]
    congr 1
    -- `∑' n, if n ∈ E_{N-1} then w n else 0 = shellMass (N-1)`
    rw [← S.shellMass_eq (N - 1)]
    unfold shellMass
    have hind : (fun x : ℤ × ℤ => if x ∈ S.Ek (N - 1) then S.w x else 0)
        = ({n : ℤ × ℤ | n ∈ S.Ek (N - 1)}.indicator (fun n => S.w n)) := by
      funext x
      by_cases hx : x ∈ S.Ek (N - 1)
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]
    rw [hind, ← tsum_subtype]
    rfl
  have htsum_eq : (∑' n : ℤ × ℤ, F n) =
      S.Phi T ε - axis ε - ∑ k ∈ Finset.range N, S.G ε k := by
    have hc : Summable (fun n => S.cutTerm ε T n) := by
      have := S.summable_cut_w hTpos hε
      exact this.congr (fun n => by rfl)
    have ha : Summable (fun n => S.axisTerm ε n) := S.summable_axisTerm hε
    have hs : Summable (fun n => ∑ k ∈ Finset.range N, S.shellTerm ε k n) := by
      refine summable_sum (fun k hk => ?_)
      exact S.summable_shellTerm hε k
    dsimp only [F]
    rw [Summable.tsum_sub (hc.sub ha) hs, Summable.tsum_sub hc ha]
    rw [← S.Phi_eq_tsum_cut T ε, S.axis_eq_tsum_axisTerm hε]
    congr 1
    rw [Summable.tsum_finsetSum (fun k hk => S.summable_shellTerm hε k)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    exact S.tsum_shellTerm hε k
  rw [← htsum_eq]
  calc |∑' n : ℤ × ℤ, F n| = ‖∑' n : ℤ × ℤ, F n‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∑' n : ℤ × ℤ, ‖F n‖ := norm_tsum_le_tsum_norm hFsum.norm
    _ ≤ ∑' n : ℤ × ℤ, normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) := hle
    _ = normInf ε * (2 * Z6 * S.W) := hbound_eq

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ## Radial twists `ε = f ∘ Q_r` -/

/-- The radial twist `ε = f ∘ Q_r` attached to a function `f : ℝ → ℝ`. -/
noncomputable def radial (f : ℝ → ℝ) : ℤ × ℤ → ℝ := fun n => f (S.Qr n)

 lemma radial_apply (f : ℝ → ℝ) (n : ℤ × ℤ) : S.radial f n = f (S.Qr n) := rfl

lemma radial_isBoundedTwist {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M) :
    IsBoundedTwist (S.radial f) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hf (S.Qr n)

lemma normInf_radial_le {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M) :
    normInf (S.radial f) ≤ M := by
  unfold normInf
  refine csSup_le ?_ ?_
  · exact ⟨|S.radial f 0|, ⟨0, rfl⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact hf (S.Qr n)

/-- `Q_r(M^k n) = Q_r(n)`. -/
lemma Qr_Mpow' (k : ℕ) (n : ℤ × ℤ) : S.Qr (S.Mpow k n) = S.Qr n := S.Qr_Mpow k n

/-- A radial twist is constant along the `M`-orbits (the ladders). -/
lemma radial_comp_Mpow (f : ℝ → ℝ) (k : ℕ) (n : ℤ × ℤ) :
    S.radial f (S.Mpow k n) = S.radial f n := by
  simp only [radial, S.Qr_Mpow]

/-- A radial twist is invariant under the mirror `σ`. -/
lemma radial_comp_sig (f : ℝ → ℝ) (n : ℤ × ℤ) :
    S.radial f (sig n) = S.radial f n := by
  simp only [radial, S.Qr_sig]

/-- On the ray through `n`, a radial twist takes the value `f(m² Q_r(n))`. -/
lemma radial_scale (f : ℝ → ℝ) (m : ℤ) (n : ℤ × ℤ) :
    S.radial f (scale m n) = f ((m : ℝ) ^ 2 * S.Qr n) := by
  simp only [radial, S.Qr_scale]

/-- On the ladder through `d` and its mirror, `ε(m M^k d) = f(m² Q_r(d))`. -/
lemma radial_ladder_right (f : ℝ → ℝ) (m : ℤ) (k : ℕ) (d : ℤ × ℤ) :
    S.radial f (scale m (S.Mpow k d)) = f ((m : ℝ) ^ 2 * S.Qr d) := by
  rw [S.radial_scale, S.Qr_Mpow]

lemma radial_ladder_mirror (f : ℝ → ℝ) (m : ℤ) (k : ℕ) (d : ℤ × ℤ) :
    S.radial f (scale m (sig (S.Mpow k d))) = f ((m : ℝ) ^ 2 * S.Qr d) := by
  rw [S.radial_scale, S.Qr_sig, S.Qr_Mpow]

/-- The summand of `g_O(k)` for a radial twist is independent of `k`. -/
lemma radial_gTerm_eq (f : ℝ → ℝ) (d : ℤ × ℤ) (k m : ℕ) :
    (m : ℝ) ^ (-6 : ℤ) *
      (S.radial f (scale (m : ℤ) (S.Mpow k d)) +
        S.radial f (scale (m : ℤ) (sig (S.Mpow k d))))
    = (m : ℝ) ^ (-6 : ℤ) *
      (f (((m : ℤ) : ℝ) ^ 2 * S.Qr d) + f (((m : ℤ) : ℝ) ^ 2 * S.Qr d)) := by
  rw [S.radial_ladder_right, S.radial_ladder_mirror]

/-- `g_O(k)` for a radial twist, in closed form: `2 ∑_m m^{-6} f(m² Q_r(d))`. -/
theorem g_radial_eq (f : ℝ → ℝ) (d : ℤ × ℤ) (k : ℕ) :
    S.g (S.radial f) d k =
      2 * ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * f (((m : ℤ) : ℝ) ^ 2 * S.Qr d) := by
  unfold g
  rw [tsum_congr (fun m : ℕ => S.radial_gTerm_eq f d k m)]
  rw [show (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) *
        (f (((m : ℤ) : ℝ) ^ 2 * S.Qr d) + f (((m : ℤ) : ℝ) ^ 2 * S.Qr d)))
      = fun m : ℕ => 2 * ((m : ℝ) ^ (-6 : ℤ) * f (((m : ℤ) : ℝ) ^ 2 * S.Qr d)) by
    funext m; ring]
  rw [tsum_mul_left]

/-- In particular `g_O(k)` is independent of `k`: the ladder is constant. -/
theorem g_radial_eq_zero (f : ℝ → ℝ) (d : ℤ × ℤ) (k : ℕ) :
    S.g (S.radial f) d k = S.g (S.radial f) d 0 := by
  rw [S.g_radial_eq f d k, S.g_radial_eq f d 0]

/-- The ladder Cesàro mean `c_O(K)` of a radial twist is constant for `K ≥ 1`. -/
theorem c_radial_eq {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M)
    (d : ℤ × ℤ) {K : ℕ} (hK : 1 ≤ K) :
    S.c (S.radial f) d K = S.g (S.radial f) d 0 := by
  have hK0 : K ≠ 0 := by omega
  unfold c
  rw [Finset.sum_congr rfl (fun k hk => S.g_radial_eq_zero f d k)]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hK0)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [ne_of_gt hKpos]

/-- Hence all ladder means `c_O(K)` of a radial twist exist (and equal `g_O(0)`). -/
theorem c_radial_tendsto {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M)
    (d : ℤ × ℤ) :
    Tendsto (fun K : ℕ => S.c (S.radial f) d K) atTop (𝓝 (S.g (S.radial f) d 0)) :=
  tendsto_nhds_of_eventually_eq
    ((eventually_ge_atTop 1).mono (fun K hK => S.c_radial_eq hf d hK))

/-- The one-sided ladder mean of `ε = f ∘ Q_r` along `d` exists and equals `ε(d)`. -/
theorem ladderMean_radial (f : ℝ → ℝ) (d : ℤ × ℤ) :
    Tendsto (fun K : ℕ =>
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.radial f (S.Mpow k d))
      atTop (𝓝 (S.radial f d)) := by
  refine tendsto_nhds_of_eventually_eq ((eventually_ge_atTop 1).mono (fun K hK => ?_))
  have hsum : ∑ k ∈ Finset.range K, S.radial f (S.Mpow k d) =
      (K : ℝ) * S.radial f d := by
    rw [Finset.sum_congr rfl (fun k hk => S.radial_comp_Mpow f k d)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (by omega : K ≠ 0))
  field_simp [ne_of_gt hKpos]

/-- The shell sum `G_ε(k)` of a radial twist is independent of `k`. -/
theorem G_radial_eq (f : ℝ → ℝ) (k : ℕ) :
    S.G (S.radial f) k = S.G (S.radial f) 0 := by
  unfold G
  refine tsum_congr (fun d => ?_)
  rw [S.g_radial_eq_zero f d.1 k]

/-- The weight of a reduced direction is `Q_r(d)^{-3}`. -/
lemma w_eq_inv_cube (d : ℤ × ℤ) : S.w d = (S.Qr d)⁻¹ ^ 3 := by
  rw [S.w_eq_zpow]
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, inv_pow]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)


/-- Two truncations whose cutoffs differ by at most one period differ by at most the mass of
two shells. -/
theorem Phi_diff_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ} (hT : S.Delta ≤ T) :
    |S.Phi T ε - S.Phi ((S.Nshell T : ℝ) * S.Delta) ε|
      ≤ 2 * (2 * Z6 * S.W) * normInf ε := by
  classical
  have hTpos : 0 < T := lt_of_lt_of_le S.Delta_pos hT
  set N : ℕ := S.Nshell T with hNdef
  have hspec := S.Nshell_spec hTpos
  have hT0le : (N : ℝ) * S.Delta ≤ T := hspec.1
  have hTlt : T < ((N : ℝ) + 1) * S.Delta := hspec.2
  have hN1 : 1 ≤ N := by
    by_contra h
    have hN0 : N = 0 := by omega
    rw [hN0] at hTlt
    simp only [Nat.cast_zero, zero_add, one_mul] at hTlt
    linarith
  let T0 : ℝ := (N : ℝ) * S.Delta
  have hT0pos : 0 < T0 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : N ≠ 0))
    exact mul_pos this S.Delta_pos
  have hcT : Summable (S.cutTerm ε T) := by
    have := S.summable_cut_w hTpos hε
    exact this.congr (fun n => by rfl)
  have hc0 : Summable (S.cutTerm ε T0) := by
    have := S.summable_cut_w hT0pos hε
    exact this.congr (fun n => by rfl)
  have htsum_diff : S.Phi T ε - S.Phi T0 ε =
      ∑' n : ℤ × ℤ, (S.cutTerm ε T n - S.cutTerm ε T0 n) := by
    rw [S.Phi_eq_tsum_cut T ε, S.Phi_eq_tsum_cut T0 ε]
    exact (Summable.tsum_sub hcT hc0).symm
  let B : ℤ × ℤ → ℝ := fun n =>
    normInf ε * ((if n ∈ S.Ek (N - 1) then S.w n else 0) +
      (if n ∈ S.Ek N then S.w n else 0))
  have hBsum : Summable B := by
    have h1 := (S.summable_shellW (N - 1)).mul_left (normInf ε)
    have h2 := (S.summable_shellW N).mul_left (normInf ε)
    have := h1.add h2
    refine this.congr (fun n => ?_)
    dsimp [B]
    ring
  have hpoint : ∀ n : ℤ × ℤ, |S.cutTerm ε T n - S.cutTerm ε T0 n| ≤ B n := by
    intro n
    by_cases hch : S.chamber n
    · by_cases hn0 : n.2 = 0
      · have hrap0 : S.rap n = 0 := by unfold rap; rw [hn0]; simp
        have h1 : |S.rap n| < T0 := by rw [hrap0, abs_zero]; exact hT0pos
        have h2 : |S.rap n| < T := by rw [hrap0, abs_zero]; exact hTpos
        have e1 : S.cutTerm ε T n = ε n * S.w n := by
          unfold cutTerm; rw [if_pos ⟨hch, h2⟩]
        have e0 : S.cutTerm ε T0 n = ε n * S.w n := by
          unfold cutTerm; rw [if_pos ⟨hch, h1⟩]
        rw [e1, e0, sub_self, abs_zero]
        have hw := S.w_nonneg_of_chamber hch
        have hm := normInf_nonneg hε
        have h1' : 0 ≤ (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
          split_ifs with h
          · exact hw
          · exact le_rfl
        have h2' : 0 ≤ (if n ∈ S.Ek N then S.w n else 0) := by
          split_ifs with h
          · exact hw
          · exact le_rfl
        positivity
      · obtain ⟨k0, hk0, huniq⟩ := S.mem_Ek_unique hch hn0
        have hb := S.abs_rap_Ek_bounds hk0
        have hwnn : 0 ≤ S.w n := S.w_nonneg_of_chamber hch
        have hεle := abs_le_normInf hε n
        have hmem_iff : ∀ k : ℕ, n ∈ S.Ek k ↔ k = k0 := by
          intro k
          constructor
          · intro hk; exact huniq k hk
          · intro hk; rw [hk]; exact hk0
        by_cases hk : k0 = N - 1 ∨ k0 = N
        · have hval : |S.cutTerm ε T n - S.cutTerm ε T0 n| ≤ |ε n| * S.w n := by
            unfold cutTerm
            by_cases h1 : |S.rap n| < T
            · by_cases h0 : |S.rap n| < T0
              · rw [if_pos ⟨hch, h1⟩, if_pos ⟨hch, h0⟩, sub_self, abs_zero]
                exact mul_nonneg (abs_nonneg _) hwnn
              · rw [if_pos ⟨hch, h1⟩, if_neg (fun hh => h0 hh.2)]
                rw [sub_zero, abs_mul, abs_of_nonneg hwnn]
            · by_cases h0 : |S.rap n| < T0
              · exfalso; exact h1 (lt_of_lt_of_le h0 hT0le)
              · rw [if_neg (fun hh => h1 hh.2), if_neg (fun hh => h0 hh.2), sub_self, abs_zero]
                exact mul_nonneg (abs_nonneg _) hwnn
          have hBeq : B n = normInf ε * S.w n := by
            dsimp [B]
            have h1 : (n ∈ S.Ek (N - 1)) ↔ (N - 1 = k0) := hmem_iff (N - 1)
            have h2 : (n ∈ S.Ek N) ↔ (N = k0) := hmem_iff N
            rcases hk with h | h
            · have h2' : ¬ (n ∈ S.Ek N) := fun hmem => by
                have := h2.mp hmem; omega
              rw [if_pos (h1.mpr h.symm), if_neg h2', add_zero]
            · have h1' : ¬ (n ∈ S.Ek (N - 1)) := fun hmem => by
                have := h1.mp hmem; omega
              rw [if_neg h1', if_pos (h2.mpr h.symm), zero_add]
          rw [hBeq]
          exact le_trans hval (mul_le_mul_of_nonneg_right hεle hwnn)
        · have hzero : S.cutTerm ε T n - S.cutTerm ε T0 n = 0 := by
            have hboth : (|S.rap n| < T ↔ |S.rap n| < T0) := by
              constructor
              · intro hlt
                by_contra hge
                have hge' : T0 ≤ |S.rap n| := le_of_not_gt hge
                have hk_le : k0 ≤ N := by
                  have hlt' : (k0 : ℝ) * S.Delta < T := lt_trans hb.1 hlt
                  have hlt'' : (k0 : ℝ) * S.Delta < ((N : ℝ) + 1) * S.Delta :=
                    lt_of_lt_of_le hlt' (le_of_lt hTlt)
                  have hk' : k0 < N + 1 := by
                    have := lt_of_mul_lt_mul_right hlt'' S.Delta_pos.le
                    exact_mod_cast this
                  omega
                have hk_ge : N - 1 ≤ k0 := by
                  have hNle : (N : ℝ) * S.Delta ≤ ((k0 : ℝ) + 1) * S.Delta := by
                    calc (N : ℝ) * S.Delta = T0 := rfl
                      _ ≤ |S.rap n| := hge'
                      _ ≤ ((k0 : ℝ) + 1) * S.Delta := hb.2
                  have hNle' : (N : ℝ) ≤ (k0 : ℝ) + 1 :=
                    le_of_mul_le_mul_right hNle S.Delta_pos
                  have hNle'' : N ≤ k0 + 1 := by exact_mod_cast hNle'
                  omega
                omega
              · intro hlt
                exact lt_of_lt_of_le hlt (by simp [T0]; exact hT0le)
            unfold cutTerm
            by_cases h : |S.rap n| < T
            · have h0 := hboth.mp h
              rw [if_pos ⟨hch, h⟩, if_pos ⟨hch, h0⟩, sub_self]
            · have h0 : ¬ |S.rap n| < T0 := fun h' => h (hboth.mpr h')
              rw [if_neg (fun hh => h hh.2), if_neg (fun hh => h0 hh.2), sub_self]
          rw [hzero, abs_zero]
          have hm := normInf_nonneg hε
          have h1' : 0 ≤ (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
            split_ifs with h
            · exact S.w_nonneg_of_chamber (S.chamber_of_Ek h)
            · exact le_rfl
          have h2' : 0 ≤ (if n ∈ S.Ek N then S.w n else 0) := by
            split_ifs with h
            · exact S.w_nonneg_of_chamber (S.chamber_of_Ek h)
            · exact le_rfl
          positivity
    · have e1 : S.cutTerm ε T n = 0 := by
        unfold cutTerm; rw [if_neg]; intro h; exact hch h.1
      have e0 : S.cutTerm ε T0 n = 0 := by
        unfold cutTerm; rw [if_neg]; intro h; exact hch h.1
      rw [e1, e0, sub_self, abs_zero]
      have hm := normInf_nonneg hε
      have h1' : 0 ≤ (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
        split_ifs with h
        · exact S.w_nonneg_of_chamber (S.chamber_of_Ek h)
        · exact le_rfl
      have h2' : 0 ≤ (if n ∈ S.Ek N then S.w n else 0) := by
        split_ifs with h
        · exact S.w_nonneg_of_chamber (S.chamber_of_Ek h)
        · exact le_rfl
      positivity
  have hbound_val : (∑' n : ℤ × ℤ, B n) = 2 * (2 * Z6 * S.W) * normInf ε := by
    dsimp [B]
    rw [tsum_mul_left]
    have hsplit : (fun n : ℤ × ℤ => (if n ∈ S.Ek (N - 1) then S.w n else 0) +
        (if n ∈ S.Ek N then S.w n else 0))
        = fun n => (if n ∈ S.Ek (N - 1) then S.w n else 0) +
            (if n ∈ S.Ek N then S.w n else 0) := rfl
    rw [Summable.tsum_add (S.summable_shellW (N - 1)) (S.summable_shellW N)]
    have h1 : (∑' n : ℤ × ℤ, if n ∈ S.Ek (N - 1) then S.w n else 0)
        = 2 * Z6 * S.W := by
      rw [← S.shellMass_eq (N - 1)]
      unfold shellMass
      have hind : (fun x : ℤ × ℤ => if x ∈ S.Ek (N - 1) then S.w x else 0)
          = ({n : ℤ × ℤ | n ∈ S.Ek (N - 1)}.indicator (fun n => S.w n)) := by
        funext x
        by_cases hx : x ∈ S.Ek (N - 1)
        · simp [Set.indicator, hx]
        · simp [Set.indicator, hx]
      rw [hind, ← tsum_subtype]
      rfl
    have h2 : (∑' n : ℤ × ℤ, if n ∈ S.Ek N then S.w n else 0)
        = 2 * Z6 * S.W := by
      rw [← S.shellMass_eq N]
      unfold shellMass
      have hind : (fun x : ℤ × ℤ => if x ∈ S.Ek N then S.w x else 0)
          = ({n : ℤ × ℤ | n ∈ S.Ek N}.indicator (fun n => S.w n)) := by
        funext x
        by_cases hx : x ∈ S.Ek N
        · simp [Set.indicator, hx]
        · simp [Set.indicator, hx]
      rw [hind, ← tsum_subtype]
      rfl
    rw [h1, h2]
    ring
  calc |S.Phi T ε - S.Phi T0 ε|
      = |∑' n : ℤ × ℤ, (S.cutTerm ε T n - S.cutTerm ε T0 n)| := by rw [htsum_diff]
    _ = ‖∑' n : ℤ × ℤ, (S.cutTerm ε T n - S.cutTerm ε T0 n)‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∑' n : ℤ × ℤ, ‖S.cutTerm ε T n - S.cutTerm ε T0 n‖ :=
        norm_tsum_le_tsum_norm ((hcT.sub hc0).norm)
    _ ≤ ∑' n : ℤ × ℤ, B n := by
        refine Summable.tsum_le_tsum (fun n => ?_) ((hcT.sub hc0).norm) hBsum
        rw [Real.norm_eq_abs]
        exact hpoint n
    _ = 2 * (2 * Z6 * S.W) * normInf ε := hbound_val

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The radial error bound at every `T ≥ Δ`. -/
theorem radial_Phi_error {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M)
    {T : ℝ} (hT : S.Delta ≤ T) :
    |S.Phi T (S.radial f) - axis (S.radial f) -
        (S.Nshell T : ℝ) * S.G (S.radial f) 0|
      ≤ 3 * (2 * Z6 * S.W) * M := by
  classical
  have hM : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hf 0)
  have hε := S.radial_isBoundedTwist hf
  have hMle : normInf (S.radial f) ≤ M := S.normInf_radial_le hf
  have hTpos : 0 < T := lt_of_lt_of_le S.Delta_pos hT
  set N : ℕ := S.Nshell T with hNdef
  have hspec := S.Nshell_spec hTpos
  have hT0le : (N : ℝ) * S.Delta ≤ T := hspec.1
  have hTlt : T < ((N : ℝ) + 1) * S.Delta := hspec.2
  have hN1 : 1 ≤ N := by
    by_contra h
    have hN0 : N = 0 := by omega
    rw [hN0] at hTlt
    simp only [Nat.cast_zero, zero_add, one_mul] at hTlt
    linarith
  have hC0nn : 0 ≤ 2 * Z6 * S.W := by
    have := Z6_pos
    have := S.W_pos
    positivity
  have hnormnn : 0 ≤ normInf (S.radial f) := normInf_nonneg hε
  -- step 1: compare Φ(T) with Φ(NΔ)
  have h1 := S.Phi_diff_bound hε hT
  -- step 2: shell bound at NΔ
  have h2 := S.shell_bound_mul (ε := S.radial f) hε hN1
  -- step 3: radial G is constant
  have h3 : (∑ k ∈ Finset.range N, S.G (S.radial f) k)
      = (N : ℝ) * S.G (S.radial f) 0 := by
    rw [Finset.sum_congr rfl (fun k hk => S.G_radial_eq f k)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsplit : S.Phi T (S.radial f) - axis (S.radial f) -
        (N : ℝ) * S.G (S.radial f) 0
      = (S.Phi T (S.radial f) - S.Phi ((N : ℝ) * S.Delta) (S.radial f))
        + (S.Phi ((N : ℝ) * S.Delta) (S.radial f) - axis (S.radial f) -
            ∑ k ∈ Finset.range N, S.G (S.radial f) k)
        + ((∑ k ∈ Finset.range N, S.G (S.radial f) k) -
            (N : ℝ) * S.G (S.radial f) 0) := by ring
  have h2' : |S.Phi ((N : ℝ) * S.Delta) (S.radial f) - axis (S.radial f) -
            (N : ℝ) * S.G (S.radial f) 0|
        ≤ normInf (S.radial f) * (2 * Z6 * S.W) := by
    rw [← h3]; exact h2
  rw [hsplit, h3, sub_self, add_zero]
  calc |(S.Phi T (S.radial f) - S.Phi ((N : ℝ) * S.Delta) (S.radial f)) +
          (S.Phi ((N : ℝ) * S.Delta) (S.radial f) - axis (S.radial f) -
            (N : ℝ) * S.G (S.radial f) 0)|
      ≤ |S.Phi T (S.radial f) - S.Phi ((N : ℝ) * S.Delta) (S.radial f)|
        + |S.Phi ((N : ℝ) * S.Delta) (S.radial f) - axis (S.radial f) -
            (N : ℝ) * S.G (S.radial f) 0| := abs_add_le _ _
    _ ≤ 2 * (2 * Z6 * S.W) * normInf (S.radial f)
          + normInf (S.radial f) * (2 * Z6 * S.W) := add_le_add h1 h2'
    _ ≤ 2 * (2 * Z6 * S.W) * M + M * (2 * Z6 * S.W) := by
        gcongr
    _ ≤ 3 * (2 * Z6 * S.W) * M := by
        nlinarith [hC0nn, hM]

/-- **The radial twist has an amplitude**: for a bounded `f`,
`Φ_C(T; f ∘ Q_r)/T → G_ε(0)/Δ` where `G_ε(0)` is the constant shell sum. -/
theorem radial_amplitude_tendsto {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M) :
    Tendsto (fun T : ℝ => S.Phi T (S.radial f) / T) atTop
      (𝓝 (S.G (S.radial f) 0 / S.Delta)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hf 0)
  have hε := S.radial_isBoundedTwist hf
  have hMle : normInf (S.radial f) ≤ M := S.normInf_radial_le hf
  set G0 : ℝ := S.G (S.radial f) 0 with hG0def
  set K : ℝ := Z6 * M + 3 * (2 * Z6 * S.W) * M + |G0| with hKdef
  have hKnn : 0 ≤ K := by
    have hZ := Z6_pos
    have hW := S.W_pos
    positivity
  have hbound : ∀ T : ℝ, S.Delta ≤ T →
      |S.Phi T (S.radial f) / T - G0 / S.Delta| ≤ K / T := by
    intro T hT
    have hTpos : 0 < T := lt_of_lt_of_le S.Delta_pos hT
    have hΔpos := S.Delta_pos
    have herr := S.radial_Phi_error hf hT
    set N : ℕ := S.Nshell T with hNdef
    have hspec := S.Nshell_spec hTpos
    have hT0le : (N : ℝ) * S.Delta ≤ T := hspec.1
    have hTlt : T < ((N : ℝ) + 1) * S.Delta := hspec.2
    have haxis := axis_bound (ε := S.radial f) hε
    have haxisM : |axis (S.radial f)| ≤ Z6 * M :=
      le_trans haxis (mul_le_mul_of_nonneg_left hMle (le_of_lt Z6_pos))
    -- rewrite the difference
    have hdiff : S.Phi T (S.radial f) / T - G0 / S.Delta
        = (S.Phi T (S.radial f) - axis (S.radial f) - (N : ℝ) * G0) / T
          + axis (S.radial f) / T
          + ((N : ℝ) / T - 1 / S.Delta) * G0 := by
      field_simp [ne_of_gt hTpos, ne_of_gt hΔpos]
      ring
    rw [hdiff]
    have hNdiff : |(N : ℝ) / T - 1 / S.Delta| ≤ 1 / T := by
      have hNeq : (N : ℝ) / T - 1 / S.Delta = ((N : ℝ) * S.Delta - T) / (T * S.Delta) := by
        field_simp [ne_of_gt hTpos, ne_of_gt hΔpos]
      rw [hNeq, abs_div, abs_of_pos (mul_pos hTpos hΔpos)]
      rw [div_le_div_iff₀ (mul_pos hTpos hΔpos) hTpos]
      have hnum : |(N : ℝ) * S.Delta - T| ≤ S.Delta := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      nlinarith [hTpos, hΔpos]
    have hNbound : |(N : ℝ)| ≤ T / S.Delta := by
      rw [abs_of_nonneg (Nat.cast_nonneg N)]
      rw [le_div_iff₀ hΔpos]
      exact hT0le
    calc |(S.Phi T (S.radial f) - axis (S.radial f) - (N : ℝ) * G0) / T
            + axis (S.radial f) / T
            + ((N : ℝ) / T - 1 / S.Delta) * G0|
        ≤ |(S.Phi T (S.radial f) - axis (S.radial f) - (N : ℝ) * G0) / T|
            + |axis (S.radial f) / T|
            + |((N : ℝ) / T - 1 / S.Delta) * G0| := by
          calc _ ≤ |(S.Phi T (S.radial f) - axis (S.radial f) - (N : ℝ) * G0) / T
                  + axis (S.radial f) / T| + |((N : ℝ) / T - 1 / S.Delta) * G0| :=
                abs_add_le _ _
            _ ≤ |(S.Phi T (S.radial f) - axis (S.radial f) - (N : ℝ) * G0) / T|
                  + |axis (S.radial f) / T| + |((N : ℝ) / T - 1 / S.Delta) * G0| := by
                linarith [abs_add_le ((S.Phi T (S.radial f) - axis (S.radial f) - (N : ℝ) * G0) / T)
                  (axis (S.radial f) / T)]
      _ ≤ (3 * (2 * Z6 * S.W) * M) / T + (Z6 * M) / T + (1 / T) * |G0| := by
          have e1 : |(S.Phi T (S.radial f) - axis (S.radial f) - (N : ℝ) * G0) / T|
              = |S.Phi T (S.radial f) - axis (S.radial f) - (N : ℝ) * G0| / T := by
            rw [abs_div, abs_of_pos hTpos]
          have e2 : |axis (S.radial f) / T| = |axis (S.radial f)| / T := by
            rw [abs_div, abs_of_pos hTpos]
          have e3 : |((N : ℝ) / T - 1 / S.Delta) * G0|
              = |(N : ℝ) / T - 1 / S.Delta| * |G0| := abs_mul _ _
          rw [e1, e2, e3]
          have habs1 : |S.Phi T (S.radial f) - axis (S.radial f) - (N : ℝ) * G0|
              ≤ 3 * (2 * Z6 * S.W) * M := by
            simpa [G0, hNdef] using herr
          have h1 : |S.Phi T (S.radial f) - axis (S.radial f) - (N : ℝ) * G0| / T
              ≤ (3 * (2 * Z6 * S.W) * M) / T :=
            div_le_div_of_nonneg_right habs1 hTpos.le
          have h2 : |axis (S.radial f)| / T ≤ (Z6 * M) / T :=
            div_le_div_of_nonneg_right (by simpa [mul_comm] using haxisM) hTpos.le
          have h3 : |(N : ℝ) / T - 1 / S.Delta| * |G0| ≤ (1 / T) * |G0| :=
            mul_le_mul_of_nonneg_right hNdiff (abs_nonneg G0)
          linarith
      _ = K / T := by
          field_simp [ne_of_gt hTpos]
          ring
  have hlim : Tendsto (fun T : ℝ => K / T) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).div_atTop
      (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hzero : Tendsto (fun T : ℝ => |S.Phi T (S.radial f) / T - G0 / S.Delta|)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop S.Delta] with T hT
      exact abs_nonneg _
    · filter_upwards [eventually_ge_atTop S.Delta] with T hT
      exact hbound T hT
  have hzero' : Tendsto (fun T : ℝ => S.Phi T (S.radial f) / T - G0 / S.Delta)
      atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero (fun T : ℝ => S.Phi T (S.radial f) / T - G0 / S.Delta)).mpr hzero
  have h := hzero'.add_const (G0 / S.Delta)
  simpa using h

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The integer form `Q_r(d) = d₄² - D d₀²`. -/
def QrInt (n : ℤ × ℤ) : ℤ := n.1 ^ 2 - S.D * n.2 ^ 2

lemma Qr_eq_int (n : ℤ × ℤ) : S.Qr n = (S.QrInt n : ℝ) := by
  unfold Qr QrInt
  rw [S.r_sq]
  push_cast
  ring

lemma QrInt_pos_of_reduced {d : ℤ × ℤ} (hd : S.Reduced d) : 0 < S.QrInt d := by
  have h := S.Qr_pos (S.reduced_chamber hd)
  rw [S.Qr_eq_int] at h
  exact_mod_cast h

lemma abs_le_nat_of_abs_le_real {z : ℤ} {B : ℕ} (h : |(z : ℝ)| ≤ (B : ℝ)) :
    |z| ≤ (B : ℤ) := by
  exact_mod_cast h

/-- The reduced directions of a fixed norm form a finite set. -/
lemma finite_reduced_norm (N : ℕ) :
    ({d : ℤ × ℤ | S.Reduced d ∧ S.QrInt d = (N : ℤ)} : Set (ℤ × ℤ)).Finite := by
  let B : ℕ := Nat.ceil ((S.u : ℝ) * ((N : ℝ) + 1))
  refine (Set.finite_Icc (-(B : ℤ)) (B : ℤ) |>.prod (Set.finite_Icc (-(B : ℤ)) (B : ℤ))).subset ?_
  rintro ⟨d4, d0⟩ ⟨hd, hN⟩
  simp only [Set.mem_prod, Set.mem_Icc]
  have hch := S.reduced_chamber hd
  have hd0pos : 0 < d0 := by
    have h := (S.rap_pos_iff_n0_pos hch).mp (S.reduced_rap_pos hd)
    exact_mod_cast h
  have hd0real : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0pos
  have hd4real : (0 : ℝ) < (d4 : ℝ) := S.chamber_n4_pos hch
  have hd4pos : 0 < d4 := by exact_mod_cast hd4real
  have hle : (d0 : ℝ) ≤ (d4 : ℝ) := S.reduced_n0_le_n4 hd
  -- `d4² ≤ u² N`
  have hQ := S.reduced_Qr_ge hd
  have hQeq : S.Qr (d4, d0) = (N : ℝ) := by
    rw [S.Qr_eq_int, hN]
    norm_num
  have hu : 0 < (S.u : ℝ) := S.u_pos_real
  have hu2 : 0 < (S.u : ℝ) ^ 2 := pow_pos hu 2
  have hd4sq : (d4 : ℝ) ^ 2 ≤ (S.u : ℝ) ^ 2 * (N : ℝ) := by
    have h := hQ
    rw [hQeq] at h
    have h2 := mul_le_mul_of_nonneg_left h hu2.le
    have h3 : (S.u : ℝ) ^ 2 * ((d4 : ℝ) ^ 2 / (S.u : ℝ) ^ 2) = (d4 : ℝ) ^ 2 := by
      field_simp [ne_of_gt hu2]
    rw [h3] at h2
    exact h2
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hBN : (S.u : ℝ) * ((N : ℝ) + 1) ≤ (B : ℝ) := Nat.le_ceil _
  -- `d4 ≤ u(N+1)`
  have hd4_le : (d4 : ℝ) ≤ (S.u : ℝ) * ((N : ℝ) + 1) := by
    have hsq : (d4 : ℝ) ^ 2 ≤ ((S.u : ℝ) * ((N : ℝ) + 1)) ^ 2 := by
      have h1 : (S.u : ℝ) ^ 2 * (N : ℝ) ≤ (S.u : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        nlinarith [hNnn]
      calc (d4 : ℝ) ^ 2 ≤ (S.u : ℝ) ^ 2 * (N : ℝ) := hd4sq
        _ ≤ (S.u : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 := h1
        _ = ((S.u : ℝ) * ((N : ℝ) + 1)) ^ 2 := by ring
    have hb : 0 ≤ (S.u : ℝ) * ((N : ℝ) + 1) := by positivity
    have h := sq_le_sq.mp hsq
    rwa [abs_of_pos hd4real, abs_of_nonneg hb] at h
  have hd4B : (d4 : ℝ) ≤ (B : ℝ) := le_trans hd4_le hBN
  have hd0B : (d0 : ℝ) ≤ (B : ℝ) := le_trans hle hd4B
  have hd4abs : |(d4 : ℝ)| ≤ (B : ℝ) := by
    rw [abs_of_pos hd4real]; exact hd4B
  have hd0abs : |(d0 : ℝ)| ≤ (B : ℝ) := by
    rw [abs_of_pos hd0real]; exact hd0B
  have hd4int : |d4| ≤ (B : ℤ) := abs_le_nat_of_abs_le_real hd4abs
  have hd0int : |d0| ≤ (B : ℤ) := abs_le_nat_of_abs_le_real hd0abs
  have h4 := abs_le.mp hd4int
  have h0 := abs_le.mp hd0int
  exact ⟨⟨by simpa using h4.1, by simpa using h4.2⟩,
    ⟨by simpa using h0.1, by simpa using h0.2⟩⟩

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The type of primitive reduced directions. -/
abbrev RedDir := {d : ℤ × ℤ // S.Reduced d}

/-- The positive natural numbers, as an index for the ray parameter `m ≥ 1`. -/
abbrev PosNat := {m : ℕ // 0 < m}

/-- The integer invariant `m_O = Q_r(d_O) ∈ ℕ` of a reduced direction. -/
def Nnat (d : ℤ × ℤ) : ℕ := (S.QrInt d).toNat

lemma Nnat_pos_of_reduced {d : ℤ × ℤ} (hd : S.Reduced d) : 0 < S.Nnat d := by
  unfold Nnat
  exact Nat.pos_of_ne_zero (by
    intro h
    have hpos := S.QrInt_pos_of_reduced hd
    omega)

lemma Qr_eq_Nnat {d : ℤ × ℤ} (hd : S.Reduced d) : S.Qr d = (S.Nnat d : ℝ) := by
  rw [S.Qr_eq_int, Nnat]
  have hpos := S.QrInt_pos_of_reduced hd
  have hcast : (((S.QrInt d).toNat : ℕ) : ℝ) = (S.QrInt d : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hpos.le)
  rw [hcast]

/-- The counting function `a(N) = #{O : m_O = N}`. -/
noncomputable def a (N : ℕ) : ℕ :=
  Nat.card {d : ℤ × ℤ // S.Reduced d ∧ S.QrInt d = (N : ℤ)}

/-- `A(k) = ∑_{m² | k} a(k/m²)`. -/
noncomputable def A (k : ℕ) : ℕ :=
  ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 1 ≤ m ∧ m * m ∣ k),
    S.a (k / (m * m))

/-- The summand of the double series over `R × ℕ_{>0}`. -/
noncomputable def Fp (f : ℝ → ℝ) (p : RedDir S × PosNat) : ℝ :=
  S.w p.1.1 * ((p.2.1 : ℝ) ^ (-6 : ℤ) * f ((p.2.1 : ℝ) ^ 2 * S.Qr p.1.1))

lemma summable_Fp {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M) :
    Summable (S.Fp f) := by
  classical
  have hM : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hf 0)
  have hw := S.summable_w
  have hp6 : Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) := summable_pow6
  have hmp : Summable (fun m : PosNat => (m.1 : ℝ) ^ (-6 : ℤ)) := by
    have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ (-6 : ℤ)) := by
      have h := hp6.comp_injective (f := fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) Nat.succ_injective
      refine h.congr (fun n => ?_)
      simp [Function.comp, Nat.cast_add, Nat.cast_one]
    have hcomp : Summable ((fun m : PosNat => (m.1 : ℝ) ^ (-6 : ℤ)) ∘ natSuccEquiv) := by
      refine hshift.congr (fun n => ?_)
      simp [Function.comp, natSuccEquiv, Nat.cast_add, Nat.cast_one]
    exact (Equiv.summable_iff (f := fun m : PosNat => (m.1 : ℝ) ^ (-6 : ℤ)) natSuccEquiv).mp hcomp
  have hprod : Summable (fun p : RedDir S × PosNat =>
      M * (S.w p.1.1 * (p.2.1 : ℝ) ^ (-6 : ℤ))) := by
    have h1 : Summable (fun d : RedDir S => S.w d.1) := S.summable_w
    have h2 : Summable (fun m : PosNat => (m.1 : ℝ) ^ (-6 : ℤ)) := hmp
    have h3 : Summable (fun p : RedDir S × PosNat =>
        S.w p.1.1 * (p.2.1 : ℝ) ^ (-6 : ℤ)) := by
      refine Summable.mul_of_nonneg (f := fun d : RedDir S => S.w d.1)
        (g := fun m : PosNat => (m.1 : ℝ) ^ (-6 : ℤ)) h1 h2 (fun d => S.w_nonneg d) (fun m => ?_)
      exact pow6_term_nonneg m.1
    exact h3.mul_left M
  refine Summable.of_norm_bounded hprod (fun p => ?_)
  have hwnn : 0 ≤ S.w p.1.1 := S.w_nonneg p.1
  have hmn : 0 ≤ (p.2.1 : ℝ) ^ (-6 : ℤ) := pow6_term_nonneg p.2.1
  have hfval : |f ((p.2.1 : ℝ) ^ 2 * S.Qr p.1.1)| ≤ M := hf _
  rw [Real.norm_eq_abs, Fp, abs_mul, abs_mul, abs_of_nonneg hwnn, abs_of_nonneg hmn]
  calc S.w p.1.1 * ((p.2.1 : ℝ) ^ (-6 : ℤ) * |f ((p.2.1 : ℝ) ^ 2 * S.Qr p.1.1)|)
      ≤ S.w p.1.1 * ((p.2.1 : ℝ) ^ (-6 : ℤ) * M) := by
        gcongr
    _ = M * (S.w p.1.1 * (p.2.1 : ℝ) ^ (-6 : ℤ)) := by ring

/-- The double-series form of the constant shell sum for a radial twist. -/
theorem G_radial_eq_double {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M) :
    S.G (S.radial f) 0 = 2 * ∑' p : RedDir S × PosNat, S.Fp f p := by
  classical
  have hFsum := S.summable_Fp hf
  have hw := S.summable_w
  -- rewrite each `g_O(0)` and swap the two sums
  have hstep : S.G (S.radial f) 0 =
      ∑' d : RedDir S, S.w d.1 *
        (2 * ∑' m : PosNat, (m.1 : ℝ) ^ (-6 : ℤ) * f ((m.1 : ℝ) ^ 2 * S.Qr d.1)) := by
    unfold G
    refine tsum_congr (fun d => ?_)
    rw [S.g_radial_eq f d.1 0]
    congr 1
    -- remove the `m = 0` term and reindex by `PosNat`
    have h0 : (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) * f (((m : ℤ) : ℝ) ^ 2 * S.Qr d.1)) 0 = 0 := by
      simp
    have hsumm : Summable (fun m : ℕ =>
        (m : ℝ) ^ (-6 : ℤ) * f (((m : ℤ) : ℝ) ^ 2 * S.Qr d.1)) := by
      refine Summable.of_norm_bounded (g := fun m : ℕ => M * (m : ℝ) ^ (-6 : ℤ))
        (summable_pow6.mul_left M) (fun m => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
      calc (m : ℝ) ^ (-6 : ℤ) * |f (((m : ℤ) : ℝ) ^ 2 * S.Qr d.1)|
          ≤ (m : ℝ) ^ (-6 : ℤ) * M :=
            mul_le_mul_of_nonneg_left (hf _) (pow6_term_nonneg m)
        _ = M * (m : ℝ) ^ (-6 : ℤ) := by ring
    have hshift : (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
          f (((m : ℤ) : ℝ) ^ 2 * S.Qr d.1)) =
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) ^ (-6 : ℤ) *
          f (((((n + 1 : ℕ)) : ℤ) : ℝ) ^ 2 * S.Qr d.1) := by
      have h := hsumm.tsum_eq_zero_add
      simpa using h
    rw [hshift]
    have he' : (∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) ^ (-6 : ℤ) *
          f (((((n + 1 : ℕ)) : ℤ) : ℝ) ^ 2 * S.Qr d.1)) =
        ∑' m : PosNat, (m.1 : ℝ) ^ (-6 : ℤ) * f (((m.1 : ℤ) : ℝ) ^ 2 * S.Qr d.1) := by
      have he := (natSuccEquiv).tsum_eq (fun m : PosNat =>
        (m.1 : ℝ) ^ (-6 : ℤ) * f (((m.1 : ℤ) : ℝ) ^ 2 * S.Qr d.1))
      simpa [natSuccEquiv] using he
    rw [he']
    congr 1
  rw [hstep]
  -- pull out the factor 2 and swap sums
  have hpull : (fun d : RedDir S => S.w d.1 *
        (2 * ∑' m : PosNat, (m.1 : ℝ) ^ (-6 : ℤ) * f ((m.1 : ℝ) ^ 2 * S.Qr d.1)))
      = fun d : RedDir S => 2 * (S.w d.1 *
        ∑' m : PosNat, (m.1 : ℝ) ^ (-6 : ℤ) * f ((m.1 : ℝ) ^ 2 * S.Qr d.1)) := by
    funext d; ring
  rw [hpull, tsum_mul_left]
  congr 1
  -- rewrite as an iterated sum and swap the two tsums
  have hiter : (∑' d : RedDir S, S.w d.1 *
        ∑' m : PosNat, (m.1 : ℝ) ^ (-6 : ℤ) * f ((m.1 : ℝ) ^ 2 * S.Qr d.1))
      = ∑' d : RedDir S, ∑' m : PosNat, S.Fp f (d, m) := by
    refine tsum_congr (fun d => ?_)
    rw [← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    unfold Fp
    ring
  rw [hiter, ← hFsum.tsum_prod]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The index map `(d,m) ↦ m² m_O` on reduced directions and ray parameters. -/
def PhiP (p : RedDir S × PosNat) : ℕ := p.2.1 * p.2.1 * S.Nnat p.1.1

/-- The finite set of square divisors `m² | k` with `m ≥ 1`. -/
def Dk (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter (fun m => 1 ≤ m ∧ m * m ∣ k)

lemma mem_Dk {k m : ℕ} (hk : 0 < k) : m ∈ Dk k ↔ 1 ≤ m ∧ m * m ∣ k := by
  unfold Dk
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨hm, hdiv⟩
    refine ⟨?_, hm, hdiv⟩
    have hmul : m ≤ m * m := by nlinarith
    exact lt_of_le_of_lt (le_trans hmul (Nat.le_of_dvd hk hdiv)) (Nat.lt_succ_self k)

lemma card_d_fiber (t : ℕ) :
    Nat.card {d : RedDir S // S.Nnat d.1 = t} = S.a t := by
  classical
  -- equivalence with the subtype defining `a t`
  let e : {d : RedDir S // S.Nnat d.1 = t} ≃
      {d : ℤ × ℤ // S.Reduced d ∧ S.QrInt d = (t : ℤ)} :=
    { toFun := fun p =>
        have hpos := S.QrInt_pos_of_reduced p.1.2
        ⟨p.1.1, p.1.2, by
          have hcast : (((S.QrInt p.1.1).toNat : ℕ) : ℤ) = S.QrInt p.1.1 :=
            Int.toNat_of_nonneg hpos.le
          have h := p.2
          unfold Nnat at h
          rw [← hcast, h]⟩
      invFun := fun d =>
        ⟨⟨d.1, d.2.1⟩, by
          unfold Nnat
          rw [d.2.2]
          simp⟩
      left_inv := fun p => by
        apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun d => by
        apply Subtype.ext; rfl }
  rw [Nat.card_congr e]
  rfl

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma finite_d_fiber (t : ℕ) : Finite {d : RedDir S // S.Nnat d.1 = t} := by
  classical
  let e : {d : RedDir S // S.Nnat d.1 = t} ≃
      {d : ℤ × ℤ // S.Reduced d ∧ S.QrInt d = (t : ℤ)} :=
    { toFun := fun p =>
        have hpos := S.QrInt_pos_of_reduced p.1.2
        ⟨p.1.1, p.1.2, by
          have hcast : (((S.QrInt p.1.1).toNat : ℕ) : ℤ) = S.QrInt p.1.1 :=
            Int.toNat_of_nonneg hpos.le
          have h := p.2
          unfold Nnat at h
          rw [← hcast, h]⟩
      invFun := fun d =>
        ⟨⟨d.1, d.2.1⟩, by
          unfold Nnat
          rw [d.2.2]
          simp⟩
      left_inv := fun p => by
        apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun d => by
        apply Subtype.ext; rfl }
  haveI : Finite {d : ℤ × ℤ // S.Reduced d ∧ S.QrInt d = (t : ℤ)} :=
    (S.finite_reduced_norm t).to_subtype
  exact Finite.of_injective e.toFun e.injective

/-- The fiber of `(d,m) ↦ m² N_d` over `k ≥ 1`, decomposed by `m`. -/
def fiberEquiv {k : ℕ} (hk : 0 < k) :
    {p : RedDir S × PosNat // S.PhiP p = k} ≃
      Σ m : {m : ℕ // m ∈ Dk k},
        {d : RedDir S // S.Nnat d.1 = k / (m.1 * m.1)} where
  toFun p := by
    rcases p with ⟨⟨d, m⟩, hp⟩
    have hm : m.1 * m.1 * S.Nnat d.1 = k := hp
    have hdiv : m.1 * m.1 ∣ k := ⟨S.Nnat d.1, hm.symm⟩
    have hmem : m.1 ∈ Dk k := (mem_Dk hk).mpr ⟨m.2, hdiv⟩
    have hN : S.Nnat d.1 = k / (m.1 * m.1) := by
      have hmulpos : 0 < m.1 * m.1 := mul_pos m.2 m.2
      rw [← hm, Nat.mul_div_cancel_left _ hmulpos]
    exact ⟨⟨m.1, hmem⟩, ⟨d, hN⟩⟩
  invFun q := by
    rcases q with ⟨⟨m, hm⟩, ⟨d, hd⟩⟩
    have hspec := (mem_Dk hk).mp hm
    exact ⟨(d, ⟨m, hspec.1⟩), by
      unfold PhiP
      rw [hd]
      exact Nat.mul_div_cancel' hspec.2⟩
  left_inv p := by
    rcases p with ⟨⟨d, m⟩, hp⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext; rfl
  right_inv q := by
    rcases q with ⟨⟨m, hm⟩, ⟨d, hd⟩⟩
    rfl

lemma A_zero : S.A 0 = 0 := by
  unfold A
  simp [Dk]

/-- The cardinality of the fiber of `(d,m) ↦ m² N_d` over `k` is `A(k)`. -/
theorem card_fiber_eq_A (k : ℕ) :
    Nat.card {p : RedDir S × PosNat // S.PhiP p = k} = S.A k := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    have hempty : IsEmpty {p : RedDir S × PosNat // S.PhiP p = 0} := by
      refine ⟨fun p => ?_⟩
      have hp : S.PhiP p.1 = 0 := p.2
      unfold PhiP at hp
      have hm : 0 < p.1.2.1 := p.1.2.2
      have hN : 0 < S.Nnat p.1.1.1 := S.Nnat_pos_of_reduced p.1.1.2
      have hpos : 0 < p.1.2.1 * p.1.2.1 * S.Nnat p.1.1.1 :=
        mul_pos (mul_pos hm hm) hN
      omega
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), S.A_zero]
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    rw [Nat.card_congr (S.fiberEquiv hk)]
    haveI : ∀ m : {m : ℕ // m ∈ Dk k},
        Finite {d : RedDir S // S.Nnat d.1 = k / (m.1 * m.1)} :=
      fun m => S.finite_d_fiber _
    rw [Nat.card_sigma]
    have hterm : ∀ m : {m : ℕ // m ∈ Dk k},
        Nat.card {d : RedDir S // S.Nnat d.1 = k / (m.1 * m.1)} =
          S.a (k / (m.1 * m.1)) := fun m => S.card_d_fiber _
    simp_rw [hterm]
    rw [Finset.sum_coe_sort (Dk k) (fun m => S.a (k / (m * m)))]
    rfl

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma finite_PhiP_fiber (k : ℕ) :
    Finite {p : RedDir S × PosNat // S.PhiP p = k} := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    have hempty : IsEmpty {p : RedDir S × PosNat // S.PhiP p = 0} := by
      refine ⟨fun p => ?_⟩
      have hp : S.PhiP p.1 = 0 := p.2
      unfold PhiP at hp
      have hm : 0 < p.1.2.1 := p.1.2.2
      have hN : 0 < S.Nnat p.1.1.1 := S.Nnat_pos_of_reduced p.1.1.2
      have hpos : 0 < p.1.2.1 * p.1.2.1 * S.Nnat p.1.1.1 :=
        mul_pos (mul_pos hm hm) hN
      omega
    exact Finite.of_equiv Empty (Equiv.equivEmpty _).symm
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    haveI : ∀ m : {m : ℕ // m ∈ Dk k},
        Finite {d : RedDir S // S.Nnat d.1 = k / (m.1 * m.1)} :=
      fun m => S.finite_d_fiber _
    haveI : Fintype {m : ℕ // m ∈ Dk k} := Fintype.ofFinite _
    haveI : ∀ m : {m : ℕ // m ∈ Dk k},
        Fintype {d : RedDir S // S.Nnat d.1 = k / (m.1 * m.1)} :=
      fun m => Fintype.ofFinite _
    haveI : Fintype (Σ m : {m : ℕ // m ∈ Dk k},
        {d : RedDir S // S.Nnat d.1 = k / (m.1 * m.1)}) := inferInstance
    exact Finite.of_equiv _ (S.fiberEquiv hk).symm

/-- On the fiber over `k`, `Fp` is the constant `k^{-3} f(k)`. -/
lemma Fp_eq_on_fiber {f : ℝ → ℝ} {k : ℕ} {p : RedDir S × PosNat}
    (hp : S.PhiP p = k) :
    S.Fp f p = (k : ℝ) ^ (-3 : ℤ) * f (k : ℝ) := by
  set d : RedDir S := p.1 with hd_def
  set m : PosNat := p.2 with hm_def
  have hd : S.Reduced d.1 := d.2
  have hm : 0 < m.1 := m.2
  have hN : 0 < S.Nnat d.1 := S.Nnat_pos_of_reduced hd
  have hmul : m.1 * m.1 * S.Nnat d.1 = k := by
    have h := hp
    unfold PhiP at h
    simpa [hd_def, hm_def] using h
  have hkpos : 0 < k := by rw [← hmul]; exact mul_pos (mul_pos hm hm) hN
  have hQ : S.Qr d.1 = (S.Nnat d.1 : ℝ) := S.Qr_eq_Nnat hd
  have hcast : (m.1 : ℝ) ^ 2 * (S.Nnat d.1 : ℝ) = (k : ℝ) := by
    rw [← hmul]
    push_cast
    ring
  unfold Fp
  rw [hQ, hcast]
  have hw : S.w d.1 = ((S.Nnat d.1 : ℝ)) ^ (-3 : ℤ) := by
    rw [S.w_eq_zpow, hQ]
  rw [hw]
  have hmR : (m.1 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have hNR : (S.Nnat d.1 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hkpos)
  have hk_eq : (k : ℝ) = (m.1 : ℝ) ^ 2 * (S.Nnat d.1 : ℝ) := hcast.symm
  have hcoef : ((S.Nnat d.1 : ℝ)) ^ (-3 : ℤ) * (m.1 : ℝ) ^ (-6 : ℤ) =
      (k : ℝ) ^ (-3 : ℤ) := by
    rw [hk_eq]
    have h1 : ((m.1 : ℝ) ^ 2 * (S.Nnat d.1 : ℝ)) ^ (-3 : ℤ) =
        ((m.1 : ℝ) ^ (-6 : ℤ)) * ((S.Nnat d.1 : ℝ) ^ (-3 : ℤ)) := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      rw [mul_pow, show ((m.1 : ℝ) ^ 2) ^ 3 = (m.1 : ℝ) ^ 6 by ring, mul_inv]
      norm_num
    rw [h1]
    ring
  calc ((S.Nnat d.1 : ℝ)) ^ (-3 : ℤ) * ((m.1 : ℝ) ^ (-6 : ℤ) * f (k : ℝ))
      = (((S.Nnat d.1 : ℝ)) ^ (-3 : ℤ) * (m.1 : ℝ) ^ (-6 : ℤ)) * f (k : ℝ) := by ring
    _ = (k : ℝ) ^ (-3 : ℤ) * f (k : ℝ) := by rw [hcoef]

/-- The radial amplitude kernel identity: the constant shell sum is `2 Σ_k A(k) k^{-3} f(k)`. -/
theorem G_radial_eq_A {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M) :
    S.G (S.radial f) 0 =
      2 * ∑' k : ℕ, (S.A k : ℝ) * ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ)) := by
  classical
  have hFsum := S.summable_Fp hf
  rw [S.G_radial_eq_double hf]
  congr 1
  -- fiberwise rearrangement
  have hfib := hFsum.hasSum.tsum_fiberwise (fun p : RedDir S × PosNat => S.PhiP p)
  have hfib_eq : (∑' p : RedDir S × PosNat, S.Fp f p) =
      ∑' k : ℕ, ∑' p : {p : RedDir S × PosNat // S.PhiP p = k}, S.Fp f p.1 :=
    hfib.tsum_eq.symm
  rw [hfib_eq]
  refine tsum_congr (fun k => ?_)
  haveI : Finite {p : RedDir S × PosNat // S.PhiP p = k} := S.finite_PhiP_fiber k
  haveI : Fintype {p : RedDir S × PosNat // S.PhiP p = k} := Fintype.ofFinite _
  rw [tsum_fintype]
  have hconst : ∀ p : {p : RedDir S × PosNat // S.PhiP p = k},
      S.Fp f p.1 = (k : ℝ) ^ (-3 : ℤ) * f (k : ℝ) :=
    fun p => S.Fp_eq_on_fiber (f := f) (k := k) (p := p.1) p.2
  calc (∑ p : {p : RedDir S × PosNat // S.PhiP p = k}, S.Fp f p.1)
      = ∑ _p : {p : RedDir S × PosNat // S.PhiP p = k},
          ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ)) := Finset.sum_congr rfl (fun p _ => hconst p)
    _ = (Fintype.card {p : RedDir S × PosNat // S.PhiP p = k} : ℝ) *
          ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (S.A k : ℝ) * ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ)) := by
        rw [← Nat.card_eq_fintype_card, S.card_fiber_eq_A k]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma tsum_fiber_Fp (f : ℝ → ℝ) (k : ℕ) :
    (∑' p : {p : RedDir S × PosNat // S.PhiP p = k}, S.Fp f p.1) =
      (S.A k : ℝ) * ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ)) := by
  classical
  haveI : Finite {p : RedDir S × PosNat // S.PhiP p = k} := S.finite_PhiP_fiber k
  haveI : Fintype {p : RedDir S × PosNat // S.PhiP p = k} := Fintype.ofFinite _
  rw [tsum_fintype]
  have hconst : ∀ p : {p : RedDir S × PosNat // S.PhiP p = k},
      S.Fp f p.1 = (k : ℝ) ^ (-3 : ℤ) * f (k : ℝ) :=
    fun p => S.Fp_eq_on_fiber (f := f) (k := k) (p := p.1) p.2
  calc (∑ p : {p : RedDir S × PosNat // S.PhiP p = k}, S.Fp f p.1)
      = ∑ _p : {p : RedDir S × PosNat // S.PhiP p = k},
          ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ)) := Finset.sum_congr rfl (fun p _ => hconst p)
    _ = (Fintype.card {p : RedDir S × PosNat // S.PhiP p = k} : ℝ) *
          ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (S.A k : ℝ) * ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ)) := by
        rw [← Nat.card_eq_fintype_card, S.card_fiber_eq_A k]

/-- Absolute convergence of the radial kernel for bounded `f`. -/
theorem summable_A_mul {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M) :
    Summable (fun k : ℕ => (S.A k : ℝ) * ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ))) := by
  classical
  have hFsum := S.summable_Fp hf
  have hfib := hFsum.hasSum.tsum_fiberwise (fun p : RedDir S × PosNat => S.PhiP p)
  have hsumm_fib : Summable (fun k : ℕ =>
      ∑' p : {p : RedDir S × PosNat // S.PhiP p = k}, S.Fp f p.1) := hfib.summable
  exact hsumm_fib.congr (fun k => S.tsum_fiber_Fp f k)

/-- **Theorem `thm:radial` (amplitude formula)**: for a bounded `f`,
`a_η(f ∘ Q_r) = (2/Δ) Σ_{k≥1} A(k) k^{-3} f(k)`, and the series converges absolutely. -/
theorem radial_hasAmplitude {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M) :
    Tendsto (fun T : ℝ => S.Phi T (S.radial f) / T) atTop
      (𝓝 ((2 / S.Delta) *
        ∑' k : ℕ, (S.A k : ℝ) * ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ)))) := by
  have h := S.radial_amplitude_tendsto hf
  rw [S.G_radial_eq_A hf] at h
  convert h using 1
  ring

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma primitive_iff (d : ℤ × ℤ) :
    TwistedOpen3.primitive d ↔ TwistedOpen.Primitive d := by
  unfold TwistedOpen3.primitive TwistedOpen.Primitive
  rw [Int.gcd_eq_natAbs]

lemma w_eq_official (d : ℤ × ℤ) : TwistedOpen.wO S.r d = S.w d := by
  rw [TwistedOpen.wO, S.w_eq_inv_cube]
  rfl

lemma Phi_eq_official (T : ℝ) (ε : ℤ × ℤ → ℝ) :
    TwistedOpen.Phi S.r T ε = S.Phi T ε := by
  unfold TwistedOpen.Phi Phi
  refine tsum_congr (fun n => ?_)
  by_cases h : S.chamber n ∧ |S.rap n| < T
  · have h' : TwistedOpen.Chamber S.r n ∧ |TwistedOpen.vartheta S.r n| < T := h
    simp only [if_pos h, if_pos h']
    change ε n * (S.Qr n)⁻¹ ^ 3 = ε n * S.Qr n ^ (-3 : ℤ)
    rw [← S.w_eq_inv_cube n, ← S.w_eq_zpow n]
  · have h' : ¬ (TwistedOpen.Chamber S.r n ∧ |TwistedOpen.vartheta S.r n| < T) := h
    simp only [if_neg h, if_neg h']

lemma hasAmplitude_iff_official (ε : ℤ × ℤ → ℝ) (L : ℝ) :
    TwistedOpen.HasAmplitude S.r ε L ↔
      Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L) := by
  unfold TwistedOpen.HasAmplitude
  simp only [S.Phi_eq_official]

lemma isReduced_iff (d : ℤ × ℤ) :
    S.Reduced d ↔ TwistedOpen.IsReduced S.r S.Delta d := by
  constructor
  · intro hd
    have hch : S.chamber d := hd.2.1
    have hrap0 : 0 < S.rap d := hd.2.2.1
    have hrapΔ : S.rap d ≤ S.Delta := hd.2.2.2
    have hn0 : 0 < d.2 := by
      have h := (S.rap_pos_iff_n0_pos hch).mp hrap0
      exact_mod_cast h
    have hn0real : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast hn0
    have hd4 : S.r * (d.2 : ℝ) < (d.1 : ℝ) := by
      have h := hch
      unfold chamber at h
      rwa [abs_of_pos hn0real] at h
    refine ⟨by exact_mod_cast hn0, hd4, (primitive_iff d).mp hd.1, ?_, ?_⟩
    · simpa [TwistedOpen.vartheta, rap] using hrap0
    · simpa [TwistedOpen.vartheta, rap] using hrapΔ
  · intro hd
    rcases hd with ⟨h1, h2, hprim, hrap0, hrapΔ⟩
    have hn0 : 0 < d.2 := by omega
    have hn0real : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast hn0
    have hch : S.chamber d := by
      unfold chamber
      rw [abs_of_pos hn0real]
      exact h2
    refine ⟨(primitive_iff d).mpr hprim, hch, ?_, ?_⟩
    · have h := (S.rap_pos_iff_n0_pos hch).mpr (by exact_mod_cast hn0)
      simpa [TwistedOpen.vartheta, rap] using h
    · simpa [TwistedOpen.vartheta, rap] using hrapΔ

end Setup
end TwistedOpen3

namespace TwistedOpen

/-- The counting function `a(N) = #{O : m_O = N}` of `thm:radial`, in the official
definitions of `twisted_open_defs.lean`. -/
noncomputable def radialCount (D u v : ℤ) (N : ℕ) : ℕ :=
  Nat.card {d : Pt //
    IsReduced (Real.sqrt (D : ℝ))
      (Real.log ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ))) d ∧
      d.1 ^ 2 - D * d.2 ^ 2 = (N : ℤ)}

/-- The kernel `A(k) = ∑_{m² | k} a(k/m²)` of `thm:radial`. -/
noncomputable def radialKernel (D u v : ℤ) (k : ℕ) : ℕ :=
  ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 1 ≤ m ∧ m * m ∣ k),
    radialCount D u v (k / (m * m))

/-- **Theorem `thm:radial`** (official vocabulary): for every bounded `f : ℝ → ℝ`,
the radial twist `ε = f ∘ Q_r` is bounded, constant on ladders, has all ladder
means, and has amplitude
`(2/Δ) Σ_{k≥1} A(k) k^{-3} f(k)`, the series converging absolutely. -/
theorem thm_radial_official (D u v : ℤ) (hD : 2 ≤ D) (hnsq : ¬ IsSquare D)
    (hu : 0 < u) (hv : 0 < v) (hpell : u ^ 2 - D * v ^ 2 = 1)
    {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t : ℝ, |f t| ≤ M) :
    HasAmplitude (Real.sqrt (D : ℝ))
        (fun n => f (Q (Real.sqrt (D : ℝ)) n))
        ((2 / Real.log ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ))) *
          ∑' k : ℕ, (radialKernel D u v k : ℝ) *
            ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ))) ∧
      Summable (fun k : ℕ => (radialKernel D u v k : ℝ) *
        ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ))) := by
  let S : TwistedOpen3.Setup :=
    { D := D, hD := hD, hnsq := hnsq, u := u, v := v, hu := hu, hv := hv, hpell := hpell }
  have hDelta : S.Delta = Real.log ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) := by
    unfold TwistedOpen3.Setup.Delta TwistedOpen3.Setup.epsr TwistedOpen3.Setup.r
    congr 1
    ring
  have hphi := S.radial_hasAmplitude hf
  have hsum := S.summable_A_mul hf
  have hcount : ∀ N : ℕ, S.a N = radialCount D u v N := by
    intro N
    unfold TwistedOpen3.Setup.a radialCount
    refine Nat.card_congr (Equiv.subtypeEquivRight
      (p := fun d : ℤ × ℤ => S.Reduced d ∧ S.QrInt d = (N : ℤ))
      (q := fun d : ℤ × ℤ =>
        TwistedOpen.IsReduced (Real.sqrt (D : ℝ))
          (Real.log ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ))) d ∧
          d.1 ^ 2 - D * d.2 ^ 2 = (N : ℤ)) (fun d => ?_))
    rw [S.isReduced_iff d, ← hDelta]
    rfl
  have hkernel : ∀ k : ℕ, S.A k = radialKernel D u v k := by
    intro k
    unfold TwistedOpen3.Setup.A radialKernel
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [hcount]
  have hAmpl : Tendsto (fun T : ℝ =>
        S.Phi T (S.radial f) / T) atTop
      (𝓝 ((2 / Real.log ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ))) *
        ∑' k : ℕ, (radialKernel D u v k : ℝ) *
          ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ)))) := by
    rw [← hDelta]
    simpa [TwistedOpen.Q, TwistedOpen3.Setup.Qr, TwistedOpen3.Setup.radial, hkernel] using hphi
  have hsum' : Summable (fun k : ℕ => (radialKernel D u v k : ℝ) *
      ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ))) := by
    have h := hsum
    simp only [hkernel] at h
    exact h
  refine ⟨?_, hsum'⟩
  have hA := (TwistedOpen3.Setup.hasAmplitude_iff_official S (S.radial f)
    ((2 / Real.log ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ))) *
      ∑' k : ℕ, (radialKernel D u v k : ℝ) *
        ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ)))).mpr hAmpl
  have hr_eq : S.r = Real.sqrt (D : ℝ) := rfl
  have hrad_eq : S.radial f = fun n => f (TwistedOpen.Q S.r n) := by
    funext n
    simp [TwistedOpen3.Setup.radial, TwistedOpen3.Setup.Qr, TwistedOpen.Q]
  have hA' : TwistedOpen.HasAmplitude S.r (fun n => f (TwistedOpen.Q S.r n))
      ((2 / Real.log ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ))) *
        ∑' k : ℕ, (radialKernel D u v k : ℝ) *
          ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ))) := by
    rwa [← hrad_eq]
  rw [← hr_eq]
  exact hA'

end TwistedOpen



set_option maxHeartbeats 800000

open scoped BigOperators

namespace Sqrt2

abbrev R := ℤ√(2)

local instance instNonsquareTwo : Zsqrtd.Nonsquare 2 :=
  ⟨fun n hn => by
    have h1 : n ≤ 1 ∨ 2 ≤ n := by omega
    rcases h1 with h | h
    · interval_cases n <;> simp at hn
    · nlinarith⟩

/-- Norm on `ℤ[√2]`. -/
def nrm (x : R) : ℤ := Zsqrtd.norm x

lemma nrm_def (x : R) : nrm x = x.re ^ 2 - 2 * x.im ^ 2 := by
  unfold nrm
  rw [Zsqrtd.norm_def]
  ring

lemma nrm_mul (x y : R) : nrm (x * y) = nrm x * nrm y := Zsqrtd.norm_mul x y

lemma nrm_ne_zero {x : R} (hx : x ≠ 0) : nrm x ≠ 0 := by
  intro h
  unfold nrm at h
  have hmul := Zsqrtd.norm_eq_mul_conj x
  rw [h] at hmul
  have hz : x * star x = 0 := by simpa using hmul.symm
  rcases Zsqrtd.eq_zero_or_eq_zero_of_mul_eq_zero hz with h1 | h1
  · exact hx h1
  · apply hx
    have := congrArg star h1
    simpa [Zsqrtd.star_mk] using this

/-- Rounding lemma: every real number is within `1/2` of an integer. -/
lemma exists_int_abs_sub_le_half (x : ℝ) : ∃ m : ℤ, |x - (m : ℝ)| ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋, ?_⟩
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

lemma abs_int_sub_mul_le_half {A D m : ℤ} (hD : (D : ℝ) ≠ 0)
    (hm : |(A : ℝ) / (D : ℝ) - (m : ℝ)| ≤ 1 / 2) :
    |(A : ℝ) - (D : ℝ) * (m : ℝ)| ≤ |(D : ℝ)| / 2 := by
  have heq : (A : ℝ) - (D : ℝ) * (m : ℝ) = (D : ℝ) * ((A : ℝ) / (D : ℝ) - (m : ℝ)) := by
    field_simp [hD]
  rw [heq, abs_mul]
  nlinarith [abs_nonneg (D : ℝ), hm]

/-- Approximation property: for `a, b ∈ ℤ[√2]` with `b ≠ 0` there is `q ∈ ℤ[√2]`
with `|N(a - b q)| < |N b|`. -/
lemma exists_approx (a b : R) (hb : b ≠ 0) :
    ∃ q : R, |nrm (a - b * q)| < |nrm b| := by
  set u : ℤ := b.re
  set v : ℤ := b.im
  set A0 : ℤ := a.re * u - 2 * a.im * v
  set B0 : ℤ := a.im * u - a.re * v
  set D : ℤ := u ^ 2 - 2 * v ^ 2
  have hDne : D ≠ 0 := by
    have h := nrm_ne_zero hb
    have hD : nrm b = D := by
      rw [nrm_def]
    rw [hD] at h
    exact h
  have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast hDne
  obtain ⟨m, hm⟩ := exists_int_abs_sub_le_half ((A0 : ℝ) / (D : ℝ))
  obtain ⟨n, hn⟩ := exists_int_abs_sub_le_half ((B0 : ℝ) / (D : ℝ))
  have hA_le : |(A0 : ℝ) - (D : ℝ) * (m : ℝ)| ≤ |(D : ℝ)| / 2 :=
    abs_int_sub_mul_le_half hDreal hm
  have hB_le : |(B0 : ℝ) - (D : ℝ) * (n : ℝ)| ≤ |(D : ℝ)| / 2 :=
    abs_int_sub_mul_le_half hDreal hn
  refine ⟨⟨m, n⟩, ?_⟩
  have hid : (D : ℝ) * (nrm (a - b * ⟨m, n⟩) : ℝ) =
      ((A0 : ℝ) - (D : ℝ) * (m : ℝ)) ^ 2 - 2 * ((B0 : ℝ) - (D : ℝ) * (n : ℝ)) ^ 2 := by
    unfold nrm
    rw [Zsqrtd.norm_def]
    simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul]
    simp only [A0, B0, D, u, v]
    push_cast
    ring
  set X : ℝ := (A0 : ℝ) - (D : ℝ) * (m : ℝ) with hXdef
  set Y : ℝ := (B0 : ℝ) - (D : ℝ) * (n : ℝ) with hYdef
  have hXle : |X| ≤ |(D : ℝ)| / 2 := by simpa [hXdef] using hA_le
  have hYle : |Y| ≤ |(D : ℝ)| / 2 := by simpa [hYdef] using hB_le
  have hX2 : X ^ 2 ≤ (D : ℝ) ^ 2 / 4 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg X) hXle 2
    rw [div_pow, sq_abs] at hsq
    norm_num at hsq
    linarith
  have hY2 : 2 * Y ^ 2 ≤ (D : ℝ) ^ 2 / 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg Y) hYle 2
    rw [div_pow, sq_abs] at hsq
    norm_num at hsq
    linarith
  have hbound : |X ^ 2 - 2 * Y ^ 2| ≤ (D : ℝ) ^ 2 / 2 := by
    have htriangle : |X ^ 2 - 2 * Y ^ 2| ≤ max (X ^ 2) (2 * Y ^ 2) := by
      rw [abs_le]
      constructor
      · have h1 : 2 * Y ^ 2 ≤ max (X ^ 2) (2 * Y ^ 2) := le_max_right _ _
        nlinarith [sq_nonneg X]
      · have h1 : X ^ 2 ≤ max (X ^ 2) (2 * Y ^ 2) := le_max_left _ _
        nlinarith [sq_nonneg Y]
    exact le_trans htriangle (max_le (by nlinarith [sq_nonneg (D : ℝ)]) (by nlinarith [sq_nonneg (D : ℝ)]))
  have h1 : |(D : ℝ)| * |(nrm (a - b * ⟨m, n⟩) : ℝ)| ≤ (D : ℝ) ^ 2 / 2 := by
    rw [← abs_mul, hid]
    simpa [hXdef, hYdef] using hbound
  have hDn : (nrm b : ℝ) = (D : ℝ) := by
    rw [nrm_def]
  have h2 : |(nrm (a - b * ⟨m, n⟩) : ℝ)| < |(D : ℝ)| := by
    by_contra hge
    push Not at hge
    have hDpos : 0 < |(D : ℝ)| := abs_pos.mpr hDreal
    have : |(D : ℝ)| ^ 2 ≤ |(D : ℝ)| * |(nrm (a - b * ⟨m, n⟩) : ℝ)| := by
      nlinarith
    nlinarith [h1, this, hDpos, sq_abs (D : ℝ)]
  have h2' : |(nrm (a - b * ⟨m, n⟩) : ℝ)| < |(nrm b : ℝ)| := by
    rwa [hDn]
  exact_mod_cast h2'

end Sqrt2

namespace Sqrt2

/-- Chosen approximate quotient. -/
noncomputable def quot (a b : R) : R :=
  if hb : b = 0 then 0 else Classical.choose (exists_approx a b hb)

/-- Remainder of the Euclidean division. -/
noncomputable def rem (a b : R) : R := a - b * quot a b

lemma quot_zero (a : R) : quot a 0 = 0 := by
  simp [quot]

lemma quot_spec (a b : R) (hb : b ≠ 0) : |nrm (a - b * quot a b)| < |nrm b| := by
  have h := Classical.choose_spec (exists_approx a b hb)
  simpa [quot, hb] using h

lemma rem_natAbs_lt (a b : R) (hb : b ≠ 0) :
    Int.natAbs (nrm (rem a b)) < Int.natAbs (nrm b) := by
  have h := quot_spec a b hb
  have h2 : (nrm (rem a b)) ^ 2 < (nrm b) ^ 2 := by
    rw [sq_lt_sq]
    exact h
  exact Int.natAbs_lt_iff_sq_lt.mpr h2

lemma natAbs_nrm_mul_ge (a b : R) (hb : b ≠ 0) :
    Int.natAbs (nrm a) ≤ Int.natAbs (nrm (a * b)) := by
  rw [nrm_mul, Int.natAbs_mul]
  have hb0 : Int.natAbs (nrm b) ≠ 0 := by
    simp [nrm_ne_zero hb]
  have hb1 : 1 ≤ Int.natAbs (nrm b) := Nat.one_le_iff_ne_zero.mpr hb0
  calc Int.natAbs (nrm a) = Int.natAbs (nrm a) * 1 := (mul_one _).symm
    _ ≤ Int.natAbs (nrm a) * Int.natAbs (nrm b) :=
        Nat.mul_le_mul_left _ hb1

noncomputable instance instEuclideanDomain : EuclideanDomain R :=
  { (inferInstance : CommRing R), (inferInstance : Nontrivial R) with
    quotient := quot
    quotient_zero := quot_zero
    remainder := rem
    quotient_mul_add_remainder_eq := fun a b => by
      simp [rem]
    r := fun x y => Int.natAbs (nrm x) < Int.natAbs (nrm y)
    r_wellFounded := (measure (fun x : R => Int.natAbs (nrm x))).wf
    remainder_lt := fun a {b} hb => rem_natAbs_lt a b hb
    mul_left_not_lt := fun a {b} hb => not_lt_of_ge (natAbs_nrm_mul_ge a b hb) }

end Sqrt2

namespace Sqrt2

/-- Additive equivalence of `ℤ[√2]` with `ℤ × ℤ`. -/
def toProdAdd : R ≃+ (ℤ × ℤ) where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  map_add' := by
    intro x y
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Prod.mk_add_mk]
  left_inv := fun x => Zsqrtd.ext rfl rfl
  right_inv := fun p => rfl

/-- The `ℤ`-linear equivalence underlying `toProdAdd`. -/
noncomputable def toProdLin : R ≃ₗ[ℤ] (ℤ × ℤ) := toProdAdd.toIntLinearEquiv

/-- The `ℤ`-linear equivalence `ℤ[√2] ≃ ℤ²` given by coordinates. -/
noncomputable def toFin2Lin : R ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := fun i => if i = 0 then x.re else x.im
  invFun f := ⟨f 0, f 1⟩
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp
  map_smul' := by
    intro m x
    funext i
    fin_cases i <;> simp
  left_inv := fun x => by
    apply Zsqrtd.ext <;> simp
  right_inv := fun f => by
    funext i
    fin_cases i <;> simp

/-- The standard `ℤ`-basis `(1, √2)` of `ℤ[√2]`. -/
noncomputable def basis : Module.Basis (Fin 2) ℤ R :=
  (Pi.basisFun ℤ (Fin 2)).map toFin2Lin.symm

noncomputable instance instFree : Module.Free ℤ R := Module.Free.of_basis basis

noncomputable instance instFinite : Module.Finite ℤ R := Module.Finite.of_basis basis

lemma leftMulMatrix_apply_coords (x : R) :
    Algebra.leftMulMatrix basis x = !![x.re, 2 * x.im; x.im, x.re] := by
  rw [Algebra.leftMulMatrix_apply]
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [basis, Pi.basisFun_apply, toFin2Lin, Algebra.lmul, Zsqrtd.ext_iff]
  all_goals ring

lemma algebra_norm_eq_nrm (x : R) : Algebra.norm ℤ x = nrm x := by
  rw [Algebra.norm_eq_matrix_det basis x, leftMulMatrix_apply_coords x]
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.head_cons]
  rw [nrm_def]
  ring

end Sqrt2



set_option maxHeartbeats 1200000
open Filter
open scoped BigOperators Topology

namespace RadialArith

/-- The arithmetic setup at `D = 2` (`u = 3, v = 2`, fundamental unit `3 + 2√2`). -/
noncomputable def S2 : TwistedOpen3.Setup where
  D := 2
  hD := by norm_num
  hnsq := by
    intro h
    rcases h with ⟨r, hr⟩
    have hcases : r ≤ -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ 2 ≤ r := by omega
    rcases hcases with h | h | h | h | h <;> nlinarith
  u := 3
  v := 2
  hu := by norm_num
  hv := by norm_num
  hpell := by norm_num

end RadialArith

namespace RadialArith

open TwistedOpen3 Sqrt2

/-- The element `x + y√2` of `ℤ[√2]` attached to the lattice point `(x,y)`. -/
def elem (d : ℤ × ℤ) : Sqrt2.R := ⟨d.1, d.2⟩

@[simp] lemma elem_re (d : ℤ × ℤ) : (elem d).re = d.1 := rfl
@[simp] lemma elem_im (d : ℤ × ℤ) : (elem d).im = d.2 := rfl

lemma nrm_elem (d : ℤ × ℤ) : Sqrt2.nrm (elem d) = S2.QrInt d := by
  rw [Sqrt2.nrm_def]
  rfl

lemma Qr_eq_nrm_elem (d : ℤ × ℤ) : S2.Qr d = (Sqrt2.nrm (elem d) : ℝ) := by
  rw [S2.Qr_eq_int, nrm_elem]

lemma sqrt2_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  have hsq : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [hnonneg]

/-- Explicit integer description of the reduced directions at `D = 2`. -/
lemma reduced_iff_int (d : ℤ × ℤ) :
    S2.Reduced d ↔ 0 < d.2 ∧ Int.gcd d.1 d.2 = 1 ∧ 3 * d.2 ≤ 2 * d.1 := by
  constructor
  · intro hd
    refine ⟨?_, hd.1, ?_⟩
    · have h := S2.reduced_n0_pos hd
      exact_mod_cast h
    · have h := S2.reduced_u_mul_le_v_mul hd
      simpa [S2] using h
  · rintro ⟨h0, hgcd, hineq⟩
    have h0real : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast h0
    have hr : S2.r = Real.sqrt 2 := by simp [TwistedOpen3.Setup.r, S2]
    have hch : S2.chamber d := by
      unfold TwistedOpen3.Setup.chamber
      rw [abs_of_pos h0real, hr]
      have h1 : (3 : ℝ) * (d.2 : ℝ) ≤ 2 * (d.1 : ℝ) := by exact_mod_cast hineq
      have h2 : Real.sqrt 2 * (d.2 : ℝ) < 3 / 2 * (d.2 : ℝ) :=
        mul_lt_mul_of_pos_right sqrt2_lt_three_halves h0real
      nlinarith
    have hineq' : S2.u * d.2 ≤ S2.v * d.1 := by simpa [S2] using hineq
    have hf2 := S2.lem_f2 d hgcd (by omega) hineq'
    exact ⟨hgcd, hch, hf2.1, hf2.2⟩

end RadialArith

namespace RadialArith

/-- The roots of `2` modulo `N`. -/
abbrev Roots (N : ℕ) := {r : ZMod N // r ^ 2 = (2 : ZMod N)}

lemma root_count_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    Nat.card (Roots (m * n)) = Nat.card (Roots m) * Nat.card (Roots n) := by
  let e := ZMod.chineseRemainder hcop
  have htwo : ((2 : ZMod m), (2 : ZMod n)) = (2 : ZMod m × ZMod n) := by
    ext <;> rfl
  have h2e : e (2 : ZMod (m * n)) = (2, 2) := by
    have h1 : e (2 : ZMod (m * n)) = (2 : ZMod m × ZMod n) := map_ofNat e 2
    exact h1.trans htwo.symm
  have hpow : ∀ r : ZMod (m * n),
      (r ^ 2 = (2 : ZMod (m * n)) ↔ (e r) ^ 2 = (2 : ZMod m × ZMod n)) := by
    intro r
    constructor
    · intro hr
      rw [← map_pow, hr, h2e]
      exact htwo
    · intro h
      apply e.injective
      rw [map_pow, h, h2e]
      exact htwo.symm
  have hcomp : {x : ZMod m × ZMod n // x ^ 2 = (2 : ZMod m × ZMod n)} ≃
      (Roots m × Roots n) := by
    refine (Equiv.subtypeEquiv (Equiv.refl _) (fun x => ?_)).trans
      (Equiv.subtypeProdEquivProd (p := fun x : ZMod m => x ^ 2 = 2)
        (q := fun y : ZMod n => y ^ 2 = 2))
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · have := congrArg Prod.fst hx
        simpa [sq] using this
      · have := congrArg Prod.snd hx
        simpa [sq] using this
    · rintro ⟨h1, h2⟩
      ext
      · simpa [sq] using h1
      · simpa [sq] using h2
  calc Nat.card (Roots (m * n))
      = Nat.card {x : ZMod m × ZMod n // x ^ 2 = (2 : ZMod m × ZMod n)} :=
        Nat.card_congr (Equiv.subtypeEquiv e.toEquiv hpow)
    _ = Nat.card (Roots m × Roots n) := Nat.card_congr hcomp
    _ = Nat.card (Roots m) * Nat.card (Roots n) := Nat.card_prod _ _

end RadialArith

namespace RadialArith

open TwistedOpen3 Sqrt2

lemma coprime_y_QrInt {x y : ℤ} (h : Int.gcd x y = 1) :
    Int.gcd y (x ^ 2 - 2 * y ^ 2) = 1 := by
  have hbez : x * x.gcdA y + y * x.gcdB y = 1 := by
    have := Int.gcd_eq_gcd_ab x y
    rw [h] at this
    exact_mod_cast this.symm
  have hsquare : Int.gcd (x ^ 2) y = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    refine ⟨x.gcdA y * x.gcdA y, 2 * (x.gcdA y) * (x.gcdB y) * x + (x.gcdB y) * (x.gcdB y) * y, ?_⟩
    nlinarith [hbez]
  have hg : Int.gcd y (x ^ 2) = 1 := by rw [Int.gcd_comm]; exact hsquare
  calc Int.gcd y (x ^ 2 - 2 * y ^ 2)
      = Int.gcd y (x ^ 2 + y * (-2 * y)) := by congr 1; ring
    _ = Int.gcd y (x ^ 2) := Int.gcd_add_mul_left_right y (x ^ 2) (-2 * y)
    _ = 1 := hg

/-- `y` is a unit modulo `N` when `y` is coprime to `N`. -/
lemma zmod_isUnit_of_coprime {N : ℕ} {y : ℤ} (h : Nat.Coprime y.natAbs N) :
    IsUnit (y : ZMod N) := by
  have hbase : IsUnit (((y.natAbs : ℕ) : ℤ) : ZMod N) := by
    have := (ZMod.isUnit_iff_coprime y.natAbs N).mpr h
    simpa using this
  by_cases hy : 0 ≤ y
  · have hynat : (y.natAbs : ℤ) = y := Int.ofNat_natAbs_of_nonneg hy
    rw [← hynat]
    simpa using hbase
  · have hyneg : y ≤ 0 := le_of_lt (lt_of_not_ge hy)
    have hynat : (y.natAbs : ℤ) = -y := Int.ofNat_natAbs_of_nonpos hyneg
    have hyeq : (y : ZMod N) = -(((y.natAbs : ℕ) : ℤ) : ZMod N) := by
      rw [hynat]
      push_cast
      ring
    rw [hyeq]
    exact hbase.neg

/-- The root modulo `N` attached to a primitive solution `x² − 2y² = N`. -/
noncomputable def rootOfElem (N : ℕ) (x y : ℤ) : ZMod N :=
  (x : ZMod N) * ((y : ZMod N)⁻¹)

lemma rootOfElem_sq {N : ℕ} {x y : ℤ} (hN : x ^ 2 - 2 * y ^ 2 = (N : ℤ))
    (hu : IsUnit (y : ZMod N)) :
    (rootOfElem N x y) ^ 2 = (2 : ZMod N) := by
  unfold rootOfElem
  have hcast : (x : ZMod N) ^ 2 - 2 * (y : ZMod N) ^ 2 = 0 := by
    have h : ((x ^ 2 - 2 * y ^ 2 : ℤ) : ZMod N) = ((N : ℤ) : ZMod N) := by rw [hN]
    push_cast at h
    rw [ZMod.natCast_self] at h
    simpa using h
  have hx2 : (x : ZMod N) ^ 2 = 2 * (y : ZMod N) ^ 2 := by
    rw [← sub_eq_zero] at hcast ⊢
    simpa [mul_comm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hcast
  have hy : (y : ZMod N) * (y : ZMod N)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
  have hy2 : (y : ZMod N) ^ 2 * ((y : ZMod N)⁻¹) ^ 2 = 1 := by
    calc (y : ZMod N) ^ 2 * ((y : ZMod N)⁻¹) ^ 2
        = ((y : ZMod N) * (y : ZMod N)⁻¹) ^ 2 := by ring
      _ = 1 := by rw [hy, one_pow]
  rw [mul_pow, hx2]
  calc 2 * (y : ZMod N) ^ 2 * ((y : ZMod N)⁻¹) ^ 2
      = 2 * ((y : ZMod N) ^ 2 * ((y : ZMod N)⁻¹) ^ 2) := by ring
    _ = 2 := by rw [hy2, mul_one]

end RadialArith

namespace RadialArith

open TwistedOpen3 Sqrt2

/-- The fundamental totally positive unit `ε = 3 + 2√2`. -/
def eps : Sqrt2.R := ⟨3, 2⟩

/-- The fundamental unit of norm `-1`, `η = 1 + √2`. -/
def eta : Sqrt2.R := ⟨1, 1⟩

lemma nrm_eps : Sqrt2.nrm eps = 1 := by
  rw [Sqrt2.nrm_def]; norm_num [eps]

lemma nrm_eta : Sqrt2.nrm eta = -1 := by
  rw [Sqrt2.nrm_def]; norm_num [eta]

lemma isUnit_eps : IsUnit eps := by
  refine Zsqrtd.norm_eq_one_iff.mp ?_
  rw [show Zsqrtd.norm eps = 1 from nrm_eps]
  norm_num

lemma isUnit_eta : IsUnit eta := by
  refine Zsqrtd.norm_eq_one_iff.mp ?_
  rw [show Zsqrtd.norm eta = -1 from nrm_eta]
  norm_num

lemma eps_mul_elem (d : ℤ × ℤ) : eps * elem d = elem (S2.Mact d) := by
  apply Zsqrtd.ext
  · simp [eps, elem, S2, TwistedOpen3.Setup.Mact, Zsqrtd.re_mul]
  · simp [eps, elem, S2, TwistedOpen3.Setup.Mact, Zsqrtd.im_mul]
    ring

lemma eps_pow_mul_elem (k : ℕ) (d : ℤ × ℤ) :
    eps ^ k * elem d = elem (S2.Mpow k d) := by
  induction k with
  | zero => simp [TwistedOpen3.Setup.Mpow]
  | succ k ih =>
      rw [pow_succ', S2.Mpow_succ, mul_assoc, ih, eps_mul_elem]

/-- The inverse unit `ε⁻¹ = 3 − 2√2`. -/
def epsInv : Sqrt2.R := ⟨3, -2⟩

lemma eps_mul_epsInv : eps * epsInv = 1 := by
  apply Zsqrtd.ext <;> simp [eps, epsInv, Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma epsInv_mul_eps : epsInv * eps = 1 := by
  rw [mul_comm]; exact eps_mul_epsInv

lemma isUnit_epsInv : IsUnit epsInv :=
  ⟨⟨epsInv, eps, epsInv_mul_eps, eps_mul_epsInv⟩, rfl⟩

lemma epsInv_mul_elem (d : ℤ × ℤ) : epsInv * elem d = elem (S2.Minv d) := by
  apply Zsqrtd.ext
  · simp [epsInv, elem, S2, TwistedOpen3.Setup.Minv, Zsqrtd.re_mul]
    ring
  · simp [epsInv, elem, S2, TwistedOpen3.Setup.Minv, Zsqrtd.im_mul]
    ring

lemma epsInv_pow_mul_elem (k : ℕ) (d : ℤ × ℤ) :
    epsInv ^ k * elem d = elem (S2.MinvPow k d) := by
  induction k with
  | zero => simp [TwistedOpen3.Setup.MinvPow]
  | succ k ih =>
      rw [pow_succ', S2.MinvPow_succ, mul_assoc, ih, epsInv_mul_elem]

lemma nrm_eq_one_of_isUnit {u : Sqrt2.R} (hu : IsUnit u) : |Sqrt2.nrm u| = 1 := by
  rcases hu with ⟨v, hv⟩
  have hmul : Sqrt2.nrm u * Sqrt2.nrm ((v⁻¹ : Sqrt2.Rˣ) : Sqrt2.R) = 1 := by
    rw [← Sqrt2.nrm_mul]
    have hvinv : u * ((v⁻¹ : Sqrt2.Rˣ) : Sqrt2.R) = 1 := by
      rw [← hv]
      simp
    rw [hvinv]
    simp [Sqrt2.nrm_def]
  have huZ : IsUnit (Sqrt2.nrm u) :=
    ⟨⟨Sqrt2.nrm u, Sqrt2.nrm ((v⁻¹ : Sqrt2.Rˣ) : Sqrt2.R), hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  rcases Int.isUnit_iff.mp huZ with h | h <;> rw [h] <;> norm_num

/-- The unique reduced direction of norm `1` at `D = 2` is `(3,2)`. -/
lemma reduced_eq_three_two {d : ℤ × ℤ} (hd : S2.Reduced d) (hQ : S2.QrInt d = 1) :
    d = (3, 2) := by
  rcases d with ⟨x, y⟩
  rw [reduced_iff_int] at hd
  rcases hd with ⟨h0, hgcd, hineq⟩
  have hQ' : x ^ 2 - 2 * y ^ 2 = 1 := by
    simpa [S2, TwistedOpen3.Setup.QrInt] using hQ
  have hy_le : y ≤ 2 := by
    have h1 : 9 * y ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have h2 : 4 * x ^ 2 = 4 + 8 * y ^ 2 := by nlinarith
    have h3 : y ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have hy_cases : y = 1 ∨ y = 2 := by omega
  rcases hy_cases with hy | hy
  · subst hy
    have hsq : x ^ 2 = 3 := by nlinarith
    have hcases : x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 2 ≤ x := by omega
    rcases hcases with h | h | h | h | h <;> nlinarith
  · subst hy
    have hsq : x ^ 2 = 9 := by nlinarith
    have hge : 3 ≤ x := by nlinarith
    have hle : x ≤ 3 := by nlinarith [sq_nonneg (x - 3)]
    have hx : x = 3 := by omega
    ext <;> simp [hx]

lemma rap_le_Delta_iff {n : ℤ × ℤ} (hn : S2.chamber n) :
    S2.rap n ≤ S2.Delta ↔ S2.u * n.2 ≤ S2.v * n.1 := by
  have hn1 : 0 < (n.1 : ℝ) := S2.chamber_n4_pos hn
  have hmem : S2.r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo]
    have hplus := (S2.chamber_components_pos hn).1
    have hminus := (S2.chamber_components_pos hn).2
    constructor
    · rw [lt_div_iff₀ hn1]; nlinarith
    · rw [div_lt_iff₀ hn1]; nlinarith
  have hmem0 : S2.r * (S2.v : ℝ) / (S2.u : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, S2.r_mul_v_div_u_lt_one⟩
    have := S2.r_mul_v_div_u_pos
    linarith
  rw [TwistedOpen3.Setup.rap, S2.Delta_eq_artanh,
    Real.artanh_le_artanh_iff hmem hmem0]
  have hu : 0 < (S2.u : ℝ) := S2.u_pos_real
  have hv : 0 < (S2.v : ℝ) := S2.v_pos_real
  have hr : 0 < S2.r := S2.r_pos
  constructor
  · intro h
    have h1 : S2.r * (n.2 : ℝ) * (S2.u : ℝ) ≤ S2.r * (S2.v : ℝ) * (n.1 : ℝ) := by
      have := (div_le_div_iff₀ hn1 hu).mp h
      nlinarith
    have h2 : (S2.u : ℝ) * (n.2 : ℝ) ≤ (S2.v : ℝ) * (n.1 : ℝ) := by nlinarith
    exact_mod_cast h2
  · intro h
    have h2 : (S2.u : ℝ) * (n.2 : ℝ) ≤ (S2.v : ℝ) * (n.1 : ℝ) := by exact_mod_cast h
    rw [div_le_div_iff₀ hn1 hu]
    nlinarith

/-- A totally positive unit whose rapidity is smaller than `Δ` is `1`. -/
lemma totallyPositive_unit_eq_one {x y : ℤ}
    (hch : S2.chamber (x, y)) (hprim : Int.gcd x y = 1)
    (hunit : |S2.QrInt (x, y)| = 1)
    (hrap : |S2.rap (x, y)| < S2.Delta) :
    (x, y) = (1, 0) := by
  have hch_pos : 0 < (x : ℝ) := S2.chamber_n4_pos hch
  have hQpos : 0 < S2.QrInt (x, y) := by
    have := S2.Qr_pos hch
    rw [S2.Qr_eq_int] at this
    exact_mod_cast this
  have hQ : S2.QrInt (x, y) = 1 := by
    rw [abs_of_pos hQpos] at hunit
    exact hunit
  have hDelta_pos := S2.Delta_pos
  have hrap_bounds := abs_lt.mp hrap
  by_cases hy0 : y = 0
  · have hx2 : x ^ 2 = 1 := by
      have h := hQ
      simp [TwistedOpen3.Setup.QrInt, S2, hy0] at h
      rcases h with h | h <;> rw [h] <;> norm_num
    have hxpos : 0 < x := by exact_mod_cast hch_pos
    have hx : x = 1 := by
      have h1 : 0 < x + 1 := by linarith
      have hmul : (x - 1) * (x + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · linarith
    ext <;> simp [hx, hy0]
  · exfalso
    -- produce a chamber point with positive second coordinate and small rapidity
    let n' : ℤ × ℤ := if 0 < y then (x, y) else (x, -y)
    have hn'ch : S2.chamber n' := by
      by_cases hy : 0 < y
      · have : n' = (x, y) := by simp [n', hy]
        rwa [this]
      · have hyneg : y < 0 := lt_of_le_of_ne (le_of_not_gt hy) hy0
        have : n' = (x, -y) := by simp [n', hy]
        rw [this]
        simpa [TwistedOpen3.sig] using (S2.chamber_sig_iff (x, y)).mpr hch
    have hn'0 : 0 < n'.2 := by
      by_cases hy : 0 < y
      · have : n' = (x, y) := by simp [n', hy]
        rw [this]; exact hy
      · have hyneg : y < 0 := lt_of_le_of_ne (le_of_not_gt hy) hy0
        have : n' = (x, -y) := by simp [n', hy]
        rw [this]; omega
    have hn'prim : Int.gcd n'.1 n'.2 = 1 := by
      by_cases hy : 0 < y
      · have : n' = (x, y) := by simp [n', hy]
        rw [this]; exact hprim
      · have : n' = (x, -y) := by simp [n', hy]
        rw [this, Int.gcd_eq_natAbs]
        have hp := hprim
        rw [Int.gcd_eq_natAbs] at hp
        simpa using hp
    have hn'Q : S2.QrInt n' = 1 := by
      by_cases hy : 0 < y
      · have : n' = (x, y) := by simp [n', hy]
        rw [this]; exact hQ
      · have : n' = (x, -y) := by simp [n', hy]
        rw [this]
        have h := hQ
        simp [TwistedOpen3.Setup.QrInt, S2] at h ⊢
        nlinarith
    have hn'rap_pos : 0 < S2.rap n' := by
      have := (S2.rap_pos_iff_n0_pos hn'ch).mpr (by exact_mod_cast hn'0)
      simpa [TwistedOpen3.Setup.rap, TwistedOpen.vartheta] using this
    have hn'rap_le : S2.rap n' ≤ S2.Delta := by
      by_cases hy : 0 < y
      · have : n' = (x, y) := by simp [n', hy]
        rw [this]; linarith [hrap_bounds.2]
      · have : n' = (x, -y) := by simp [n', hy]
        have hsig : S2.rap (x, -y) = -S2.rap (x, y) := by
          have h := S2.rap_sig hch
          simpa [TwistedOpen3.sig] using h
        rw [this, hsig]; linarith [hrap_bounds.1]
    have hn'red : S2.Reduced n' := by
      rw [reduced_iff_int]
      refine ⟨hn'0, hn'prim, ?_⟩
      have h := (rap_le_Delta_iff hn'ch).mp hn'rap_le
      simpa [S2] using h
    have hn'eq : n' = (3, 2) := reduced_eq_three_two hn'red hn'Q
    have hrap_Delta : S2.rap n' = S2.Delta := by
      rw [hn'eq]
      have h := S2.Delta_eq_artanh
      simpa [TwistedOpen3.Setup.rap, S2] using h.symm
    have hrap_lt : |S2.rap n'| < S2.Delta := by
      by_cases hy : 0 < y
      · have : n' = (x, y) := by simp [n', hy]
        rwa [this]
      · have : n' = (x, -y) := by simp [n', hy]
        have hsig : S2.rap (x, -y) = -S2.rap (x, y) := by
          have h := S2.rap_sig hch
          simpa [TwistedOpen3.sig] using h
        rw [this, hsig, abs_neg]
        exact hrap
    rw [hrap_Delta, abs_of_pos hDelta_pos] at hrap_lt
    exact lt_irrefl _ hrap_lt

end RadialArith



set_option maxHeartbeats 1200000
open Filter
open scoped BigOperators Topology

namespace RadialArith

open TwistedOpen3 Sqrt2

lemma gcd_coords_dvd_mul_left (u z : Sqrt2.R) :
    (Int.gcd z.re z.im : ℤ) ∣ (u * z).re ∧
      (Int.gcd z.re z.im : ℤ) ∣ (u * z).im := by
  have hre : (u * z).re = u.re * z.re + 2 * u.im * z.im := by
    rw [Zsqrtd.re_mul]
  have him : (u * z).im = u.re * z.im + u.im * z.re := by
    rw [Zsqrtd.im_mul]
  constructor
  · rw [hre]
    have h1 : (Int.gcd z.re z.im : ℤ) ∣ u.re * z.re :=
      dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _
    have h2 : (Int.gcd z.re z.im : ℤ) ∣ 2 * u.im * z.im :=
      dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _
    exact Int.dvd_add h1 h2
  · rw [him]
    have h1 : (Int.gcd z.re z.im : ℤ) ∣ u.re * z.im :=
      dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _
    have h2 : (Int.gcd z.re z.im : ℤ) ∣ u.im * z.re :=
      dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) u.im
    exact Int.dvd_add h1 h2

/-- Multiplication by a unit preserves primitivity of the coordinates. -/
lemma primitive_mul_unit {u z : Sqrt2.R} (hu : IsUnit u)
    (hz : Int.gcd z.re z.im = 1) : Int.gcd (u * z).re (u * z).im = 1 := by
  rcases hu with ⟨v, hv⟩
  let w : Sqrt2.R := ((v⁻¹ : Sqrt2.Rˣ) : Sqrt2.R)
  have hwu : w * u = 1 := by
    rw [← hv]
    simp [w]
  have hz_eq : z = w * (u * z) := by
    rw [← mul_assoc, hwu, one_mul]
  -- let g = gcd of coordinates of u*z ; it divides coordinates of z
  have hdvd : (Int.gcd (u * z).re (u * z).im : ℤ) ∣ z.re ∧
      (Int.gcd (u * z).re (u * z).im : ℤ) ∣ z.im := by
    have h := gcd_coords_dvd_mul_left w (u * z)
    have hzre : z.re = (w * (u * z)).re := congrArg Zsqrtd.re hz_eq
    have hzim : z.im = (w * (u * z)).im := congrArg Zsqrtd.im hz_eq
    constructor
    · rw [hzre]; exact h.1
    · rw [hzim]; exact h.2
  have hdvd1 : (Int.gcd (u * z).re (u * z).im : ℤ) ∣ 1 := by
    have hbez := Int.gcd_eq_gcd_ab z.re z.im
    have h : (Int.gcd (u * z).re (u * z).im : ℤ) ∣ (Int.gcd z.re z.im : ℤ) := by
      rw [hbez]
      exact Int.dvd_add (dvd_mul_of_dvd_left hdvd.1 _) (dvd_mul_of_dvd_left hdvd.2 _)
    simpa [hz] using h
  have : Int.gcd (u * z).re (u * z).im ∣ 1 := by
    exact_mod_cast hdvd1
  exact Nat.dvd_one.mp this

/-- A lattice point whose norm is positive and whose first coordinate is positive lies in
the chamber. -/
lemma chamber_of_nrm_pos {x y : ℤ} (hx : 0 < (x : ℝ))
    (hQ : 0 < (x ^ 2 - 2 * y ^ 2 : ℤ)) : S2.chamber (x, y) := by
  have hreal : (0 : ℝ) < (x : ℝ) ^ 2 - 2 * (y : ℝ) ^ 2 := by
    have h : ((x ^ 2 - 2 * y ^ 2 : ℤ) : ℝ) = (x : ℝ) ^ 2 - 2 * (y : ℝ) ^ 2 := by
      push_cast; ring
    rw [← h]
    exact_mod_cast hQ
  unfold TwistedOpen3.Setup.chamber
  have hsq : (Real.sqrt 2 * |(y : ℝ)|) ^ 2 < (x : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    nlinarith
  have hnn : 0 ≤ Real.sqrt 2 * |(y : ℝ)| := by positivity
  have hlt := sq_lt_sq.mp hsq
  rwa [abs_of_nonneg hnn, abs_of_pos hx] at hlt

lemma epsInv_pow_mul_eps_pow (K : ℕ) : epsInv ^ K * eps ^ K = 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [pow_succ, pow_succ]
      calc epsInv ^ K * epsInv * (eps ^ K * eps)
          = (epsInv ^ K * eps ^ K) * (epsInv * eps) := by ring
        _ = 1 := by rw [ih, epsInv_mul_eps, one_mul]

lemma eps_pow_mul_epsInv_pow (K : ℕ) : eps ^ K * epsInv ^ K = 1 := by
  rw [mul_comm]; exact epsInv_pow_mul_eps_pow K

/-- If `eps^K * a = eps^k * b`, then `a` and `b` are associated. -/
lemma associated_of_eps_pow_eq {a b : Sqrt2.R} {K k : ℕ}
    (h : eps ^ K * a = eps ^ k * b) : Associated b a := by
  have hu : IsUnit (epsInv ^ K * eps ^ k) :=
    (isUnit_epsInv.pow K).mul (isUnit_eps.pow k)
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  have h' : (epsInv ^ K * eps ^ k) * b = a := by
    have h1 := congrArg (fun z => epsInv ^ K * z) h
    rw [← mul_assoc, epsInv_pow_mul_eps_pow, one_mul] at h1
    rw [h1]; ring
  rw [← h']
  ring

end RadialArith

namespace RadialArith

open TwistedOpen3 Sqrt2

lemma QrInt_Mpow (k : ℕ) (n : ℤ × ℤ) :
    S2.QrInt (S2.Mpow k n) = S2.QrInt n := by
  have h1 : S2.Qr (S2.Mpow k n) = S2.Qr n := S2.Qr_Mpow k n
  have h2 := S2.Qr_eq_int (S2.Mpow k n)
  have h3 := S2.Qr_eq_int n
  exact_mod_cast (h2.symm.trans (h1.trans h3))

lemma associated_of_unit_mul {u z : Sqrt2.R} (hu : IsUnit u) :
    Associated z (u * z) := by
  rcases hu with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [hv]
  ring

lemma nrm_mul_eq_abs_of_isUnit {u z : Sqrt2.R} (hu : IsUnit u) :
    |Sqrt2.nrm (u * z)| = |Sqrt2.nrm z| := by
  rw [Sqrt2.nrm_mul, abs_mul, nrm_eq_one_of_isUnit hu, one_mul]

/-- Every primitive element of nonzero norm is associated to a unique reduced direction. -/
theorem exists_reduced_associate {x y : ℤ} (hprim : Int.gcd x y = 1)
    (hQne : S2.QrInt (x, y) ≠ 0) :
    ∃ d : ℤ × ℤ, S2.Reduced d ∧ S2.QrInt d = |S2.QrInt (x, y)| ∧
      Associated (elem d) (elem (x, y)) := by
  classical
  set z : Sqrt2.R := elem (x, y) with hz_def
  have hz_prim : Int.gcd z.re z.im = 1 := hprim
  have hz_nrm : Sqrt2.nrm z = S2.QrInt (x, y) := nrm_elem (x, y)
  have hznz : Sqrt2.nrm z ≠ 0 := by rw [hz_nrm]; exact hQne
  -- Step 1: multiply by a unit to make the norm positive
  have hunit_step1 : ∃ (z1 : Sqrt2.R) (u0 : Sqrt2.R),
      IsUnit u0 ∧ z1 = u0 * z ∧ 0 < Sqrt2.nrm z1 := by
    by_cases hpos : 0 < Sqrt2.nrm z
    · refine ⟨z, 1, isUnit_one, by ring, hpos⟩
    · have hneg : Sqrt2.nrm z < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (fun h => hznz h)
      refine ⟨eta * z, eta, isUnit_eta, rfl, ?_⟩
      rw [Sqrt2.nrm_mul, nrm_eta]
      linarith
  obtain ⟨z1, u0, hu0, hz1_eq, hnrm1_pos⟩ := hunit_step1
  have hz1_prim : Int.gcd z1.re z1.im = 1 := by
    rw [hz1_eq]
    exact primitive_mul_unit hu0 hz_prim
  have hz1_nrm_abs : |Sqrt2.nrm z1| = |Sqrt2.nrm z| := by
    rw [hz1_eq, nrm_mul_eq_abs_of_isUnit hu0]
  -- Step 2: make the first coordinate positive
  have hz1_re_ne : z1.re ≠ 0 := by
    intro h
    have hle : Sqrt2.nrm z1 ≤ 0 := by
      rw [Sqrt2.nrm_def, h]
      nlinarith [sq_nonneg z1.im]
    linarith
  have hstep2 : ∃ (n2 : ℤ × ℤ) (u1 : Sqrt2.R),
      IsUnit u1 ∧ elem n2 = u1 * z1 ∧ 0 < (n2.1 : ℝ) ∧
      Int.gcd n2.1 n2.2 = 1 ∧ 0 < S2.QrInt n2 := by
    by_cases hre : 0 < z1.re
    · refine ⟨(z1.re, z1.im), 1, isUnit_one, ?_, ?_, ?_, ?_⟩
      · ext <;> simp [elem]
      · simp [hre]
      · simpa [elem] using hz1_prim
      · have h := S2.Qr_eq_int (z1.re, z1.im)
        have hnrm : S2.QrInt (z1.re, z1.im) = Sqrt2.nrm z1 := by
          rw [← nrm_elem (z1.re, z1.im)]
          congr 1
        rw [hnrm]
        exact hnrm1_pos
    · have hneg : z1.re < 0 := lt_of_le_of_ne (le_of_not_gt hre) hz1_re_ne
      refine ⟨(-z1.re, -z1.im), -1, isUnit_one.neg, ?_, ?_, ?_, ?_⟩
      · ext <;> simp [elem]
      · simp; linarith
      · have h : Int.gcd (-z1.re) (-z1.im) = Int.gcd z1.re z1.im := by
          rw [Int.gcd_eq_natAbs, Int.gcd_eq_natAbs]
          simp
        simpa [h] using hz1_prim
      · have h := S2.Qr_eq_int (-z1.re, -z1.im)
        have hnrm : S2.QrInt (-z1.re, -z1.im) = Sqrt2.nrm z1 := by
          rw [← nrm_elem (-z1.re, -z1.im)]
          have : elem (-z1.re, -z1.im) = -z1 := by ext <;> simp [elem]
          rw [this]
          simp only [Sqrt2.nrm_def, Zsqrtd.re_neg, Zsqrtd.im_neg]
          ring
        rw [hnrm]
        exact hnrm1_pos
  obtain ⟨n2, u1, hu1, hn2_eq, hn2_xpos, hn2_prim, hn2_Qpos⟩ := hstep2
  have hn2_ch : S2.chamber n2 := by
    rcases n2 with ⟨a, b⟩
    exact chamber_of_nrm_pos hn2_xpos (by simpa [TwistedOpen3.Setup.QrInt, S2] using hn2_Qpos)
  -- Step 3: multiply by a power of `ε` to make the rapidity positive
  obtain ⟨K, hK⟩ := exists_nat_gt (max 0 ((-(S2.rap n2)) / S2.Delta))
  have hKgt : (-(S2.rap n2)) / S2.Delta < (K : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hK
  have hrapK : 0 < S2.rap n2 + (K : ℝ) * S2.Delta := by
    have h1 := (div_lt_iff₀ S2.Delta_pos).mp hKgt
    nlinarith
  let n3 : ℤ × ℤ := S2.Mpow K n2
  have hn3_ch : S2.chamber n3 := S2.chamber_Mpow K hn2_ch
  have hn3_prim : TwistedOpen3.primitive n3 := S2.primitive_Mpow K hn2_prim
  have hn3_rap : S2.rap n3 = S2.rap n2 + (K : ℝ) * S2.Delta :=
    S2.rap_Mpow K hn2_ch
  have hn3_n0 : 0 < n3.2 := by
    have h := (S2.rap_pos_iff_n0_pos hn3_ch).mp (by rw [hn3_rap]; exact hrapK)
    exact_mod_cast h
  obtain ⟨⟨⟨m, hmpos⟩, k, ⟨d, hdred⟩⟩, ht⟩ := S2.exists_ladderRep_pos hn3_ch hn3_n0
  have hm1 : m = 1 := by
    have hg : Int.gcd n3.1 n3.2 = m.natAbs := by
      rw [← ht]
      exact TwistedOpen3.Setup.gcd_scale_primitive (S2.primitive_Mpow k hdred.1)
    have hnat : m.natAbs = 1 := by
      rw [← hg]
      exact hn3_prim
    have h1 : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hmpos.le
    have h2 : (m.natAbs : ℤ) = 1 := by exact_mod_cast hnat
    linarith
  have hn3eq' : n3 = S2.Mpow k d := by
    rw [← ht]
    simp [TwistedOpen3.Setup.ladderPoint, hm1, scale]
  -- Step 5: norm and associated class
  have h_n2_abs : |S2.QrInt n2| = |S2.QrInt (x, y)| := by
    have h1 : Sqrt2.nrm (elem n2) = S2.QrInt n2 := nrm_elem n2
    rw [← h1, hn2_eq, nrm_mul_eq_abs_of_isUnit hu1, hz1_nrm_abs, hz_nrm]
  have hQd : S2.QrInt d = |S2.QrInt (x, y)| := by
    have h1 : S2.QrInt d = S2.QrInt n3 := by
      rw [hn3eq', QrInt_Mpow]
    have h2 : S2.QrInt n3 = S2.QrInt n2 := QrInt_Mpow K n2
    have h3 : S2.QrInt n2 = |S2.QrInt (x, y)| := by
      rw [← h_n2_abs, abs_of_pos hn2_Qpos]
    rw [h1, h2, h3]
  refine ⟨d, hdred, hQd, ?_⟩
  -- associated: elem d ~ elem n2 ~ elem (x,y)
  have h_assoc_d_n2 : Associated (elem d) (elem n2) := by
    have heq : eps ^ K * elem n2 = eps ^ k * elem d := by
      have h1 : eps ^ K * elem n2 = elem (S2.Mpow K n2) := eps_pow_mul_elem K n2
      have h2 : eps ^ k * elem d = elem (S2.Mpow k d) := eps_pow_mul_elem k d
      rw [h1, h2]
      have hnn : S2.Mpow K n2 = S2.Mpow k d := by simpa [n3] using hn3eq'
      exact congrArg elem hnn
    exact associated_of_eps_pow_eq heq
  have h_assoc_z_z1 : Associated z z1 := by
    rw [hz1_eq]
    exact associated_of_unit_mul hu0
  have h_assoc_n2_z1 : Associated (elem n2) z1 := by
    rw [hn2_eq]
    exact (associated_of_unit_mul hu1).symm
  exact h_assoc_d_n2.trans (h_assoc_n2_z1.trans (h_assoc_z_z1.symm))

end RadialArith



set_option maxHeartbeats 1200000
open Filter
open scoped BigOperators Topology

namespace RadialArith

open TwistedOpen3 Sqrt2

/-- The root of `2` mod `N` attached to an element `z = x + y√2` with `y` a unit mod `N`. -/
noncomputable def rootOfR (N : ℕ) (z : Sqrt2.R) : ZMod N :=
  (z.re : ZMod N) * ((z.im : ZMod N)⁻¹)

lemma rootOfR_eq_rootOfElem (N : ℕ) (x y : ℤ) :
    rootOfR N (elem (x, y)) = rootOfElem N x y := by
  rfl

lemma rootOfR_sq {N : ℕ} {z : Sqrt2.R}
    (hN : z.re ^ 2 - 2 * z.im ^ 2 = (N : ℤ)) (hu : IsUnit (z.im : ZMod N)) :
    (rootOfR N z) ^ 2 = (2 : ZMod N) := by
  unfold rootOfR
  exact rootOfElem_sq hN hu

/-- If `z` is primitive and `N` divides its norm, then `z.im` is a unit modulo `N`. -/
lemma isUnit_im_of_primitive {N : ℕ} {z : Sqrt2.R}
    (hprim : Int.gcd z.re z.im = 1) (hdiv : (N : ℤ) ∣ Sqrt2.nrm z) :
    IsUnit (z.im : ZMod N) := by
  have hgy : Int.gcd z.im (z.re ^ 2 - 2 * z.im ^ 2) = 1 := coprime_y_QrInt hprim
  have hnrm : Sqrt2.nrm z = z.re ^ 2 - 2 * z.im ^ 2 := Sqrt2.nrm_def z
  have hbez := Int.gcd_eq_gcd_ab z.im (z.re ^ 2 - 2 * z.im ^ 2)
  rw [hgy] at hbez
  have hbez' : z.im * z.im.gcdA (z.re ^ 2 - 2 * z.im ^ 2) +
      (z.re ^ 2 - 2 * z.im ^ 2) * z.im.gcdB (z.re ^ 2 - 2 * z.im ^ 2) = 1 := by
    exact_mod_cast hbez.symm
  have hnat : Nat.Coprime z.im.natAbs N := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let g : ℕ := Nat.gcd z.im.natAbs N
    have hgdvd_im : (g : ℤ) ∣ z.im := by
      rw [← Int.natAbs_dvd_natAbs]
      exact Nat.gcd_dvd_left _ _
    have hgdvd_N : (g : ℤ) ∣ (N : ℤ) := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa using Nat.gcd_dvd_right z.im.natAbs N
    have hgdvd_nrm : (g : ℤ) ∣ z.re ^ 2 - 2 * z.im ^ 2 := by
      rw [← hnrm]
      exact dvd_trans hgdvd_N hdiv
    have hg1 : (g : ℤ) ∣ 1 := by
      have h := Int.dvd_add (dvd_mul_of_dvd_left hgdvd_im
        (z.im.gcdA (z.re ^ 2 - 2 * z.im ^ 2)))
        (dvd_mul_of_dvd_left hgdvd_nrm (z.im.gcdB (z.re ^ 2 - 2 * z.im ^ 2)))
      rwa [hbez'] at h
    have : g ∣ 1 := by exact_mod_cast hg1
    exact Nat.dvd_one.mp this
  exact zmod_isUnit_of_coprime hnat

/-- Multiplying by any ring element preserves the root attached to `z`, provided the
relevant imaginary parts are units modulo `N`. -/
lemma rootOfR_mul_eq {N : ℕ} {u z : Sqrt2.R}
    (hzdiv : (N : ℤ) ∣ Sqrt2.nrm z)
    (hzu : IsUnit (z.im : ZMod N)) (huzu : IsUnit ((u * z).im : ZMod N)) :
    rootOfR N (u * z) = rootOfR N z := by
  have hre : (u * z).re = u.re * z.re + 2 * u.im * z.im := by
    rw [Zsqrtd.re_mul]
  have him : (u * z).im = u.re * z.im + u.im * z.re := by
    rw [Zsqrtd.im_mul]
  -- cross identity in `ℤ`
  have hcross_int : (u * z).re * z.im - z.re * (u * z).im =
      -u.im * (z.re ^ 2 - 2 * z.im ^ 2) := by
    rw [hre, him]
    ring
  have hz0 : (((z.re ^ 2 - 2 * z.im ^ 2 : ℤ)) : ZMod N) = 0 := by
    rw [← Sqrt2.nrm_def z]
    rcases hzdiv with ⟨c, hc⟩
    rw [hc]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hcross : ((u * z).re : ZMod N) * (z.im : ZMod N) =
      (z.re : ZMod N) * ((u * z).im : ZMod N) := by
    have h0 : (((u * z).re * z.im - z.re * (u * z).im : ℤ) : ZMod N) = 0 := by
      rw [hcross_int]
      have h1 : (((-u.im * (z.re ^ 2 - 2 * z.im ^ 2) : ℤ)) : ZMod N) =
          (-(u.im : ZMod N)) * (((z.re ^ 2 - 2 * z.im ^ 2 : ℤ)) : ZMod N) := by
        push_cast
        ring
      rw [h1, hz0, mul_zero]
    have h1 : ((u * z).re : ZMod N) * (z.im : ZMod N) -
        (z.re : ZMod N) * ((u * z).im : ZMod N) = 0 := by
      have h2 : (((u * z).re * z.im - z.re * (u * z).im : ℤ) : ZMod N) =
          ((u * z).re : ZMod N) * (z.im : ZMod N) -
            (z.re : ZMod N) * ((u * z).im : ZMod N) := by
        push_cast
        ring
      rwa [← h2]
    exact sub_eq_zero.mp h1
  unfold rootOfR
  set R := ((u * z).re : ZMod N)
  set Y := ((u * z).im : ZMod N)
  set x := (z.re : ZMod N)
  set y := (z.im : ZMod N)
  have hy : y * y⁻¹ = 1 := ZMod.mul_inv_of_unit y hzu
  have hY : Y * Y⁻¹ = 1 := ZMod.mul_inv_of_unit Y huzu
  have h1 : R * Y⁻¹ = (R * y) * (y⁻¹ * Y⁻¹) := by
    calc R * Y⁻¹ = R * 1 * Y⁻¹ := by rw [mul_one]
      _ = R * (y * y⁻¹) * Y⁻¹ := by rw [hy]
      _ = (R * y) * (y⁻¹ * Y⁻¹) := by ring
  rw [h1, hcross]
  calc (x * Y) * (y⁻¹ * Y⁻¹) = x * y⁻¹ * (Y * Y⁻¹) := by ring
    _ = x * y⁻¹ := by rw [hY, mul_one]

/-- The root attached to an element is invariant under association. -/
lemma rootOfR_associated_eq {N : ℕ} {z w : Sqrt2.R}
    (hzprim : Int.gcd z.re z.im = 1) (hwprim : Int.gcd w.re w.im = 1)
    (hzdvd : (N : ℤ) ∣ Sqrt2.nrm z) (hwdvd : (N : ℤ) ∣ Sqrt2.nrm w)
    (hassoc : Associated z w) : rootOfR N z = rootOfR N w := by
  rcases hassoc with ⟨v, hv⟩
  have hw : w = (v : Sqrt2.R) * z := by
    rw [← hv]; ring
  have hwdvd' : (N : ℤ) ∣ Sqrt2.nrm ((v : Sqrt2.R) * z) := by
    rw [← hw]; exact hwdvd
  have hwprim' : Int.gcd ((v : Sqrt2.R) * z).re ((v : Sqrt2.R) * z).im = 1 :=
    primitive_mul_unit v.isUnit hzprim
  have h := rootOfR_mul_eq hzdvd (isUnit_im_of_primitive hzprim hzdvd)
    (isUnit_im_of_primitive hwprim' hwdvd')
  rw [hw]
  exact h.symm

end RadialArith



set_option maxHeartbeats 1200000
open Filter
open scoped BigOperators Topology

namespace RadialArith

open TwistedOpen3 Sqrt2

/-- Product of two lattice points, viewed in `ℤ[√2]`. -/
def mulPt (a b : ℤ × ℤ) : ℤ × ℤ :=
  (((elem a) * (elem b)).re, ((elem a) * (elem b)).im)

lemma mulPt_fst (a b : ℤ × ℤ) :
    (mulPt a b).1 = a.1 * b.1 + 2 * a.2 * b.2 := by
  simp [mulPt, elem, Zsqrtd.re_mul]

lemma mulPt_snd (a b : ℤ × ℤ) :
    (mulPt a b).2 = a.1 * b.2 + a.2 * b.1 := by
  simp [mulPt, elem, Zsqrtd.im_mul]

/-- Rapidity is additive under multiplication inside `ℤ[√2]`. -/
lemma rap_mul_elem {a b : ℤ × ℤ} (ha : S2.chamber a) (hb : S2.chamber b)
    (hab : S2.chamber (mulPt a b)) :
    S2.rap (mulPt a b) = S2.rap a + S2.rap b := by
  rw [S2.rap_eq_log ha, S2.rap_eq_log hb, S2.rap_eq_log hab]
  have hca := S2.chamber_components_pos ha
  have hcb := S2.chamber_components_pos hb
  have hcab := S2.chamber_components_pos hab
  -- component identities
  have hP : ((mulPt a b).1 : ℝ) + S2.r * ((mulPt a b).2 : ℝ) =
      ((a.1 : ℝ) + S2.r * (a.2 : ℝ)) * ((b.1 : ℝ) + S2.r * (b.2 : ℝ)) := by
    rw [mulPt_fst, mulPt_snd]
    have hr2 : S2.r ^ 2 = (2 : ℝ) := by simpa [S2] using S2.r_sq
    push_cast
    linear_combination (-((a.2 : ℝ) * (b.2 : ℝ))) * hr2
  have hM : ((mulPt a b).1 : ℝ) - S2.r * ((mulPt a b).2 : ℝ) =
      ((a.1 : ℝ) - S2.r * (a.2 : ℝ)) * ((b.1 : ℝ) - S2.r * (b.2 : ℝ)) := by
    rw [mulPt_fst, mulPt_snd]
    have hr2 : S2.r ^ 2 = (2 : ℝ) := by simpa [S2] using S2.r_sq
    push_cast
    linear_combination (-((a.2 : ℝ) * (b.2 : ℝ))) * hr2
  have hPpos : 0 < ((mulPt a b).1 : ℝ) + S2.r * ((mulPt a b).2 : ℝ) := hcab.1
  have hMpos : 0 < ((mulPt a b).1 : ℝ) - S2.r * ((mulPt a b).2 : ℝ) := hcab.2
  have hPa : 0 < (a.1 : ℝ) + S2.r * (a.2 : ℝ) := hca.1
  have hMa : 0 < (a.1 : ℝ) - S2.r * (a.2 : ℝ) := hca.2
  have hPb : 0 < (b.1 : ℝ) + S2.r * (b.2 : ℝ) := hcb.1
  have hMb : 0 < (b.1 : ℝ) - S2.r * (b.2 : ℝ) := hcb.2
  rw [hP, hM]
  have hratio : (((a.1 : ℝ) + S2.r * (a.2 : ℝ)) * ((b.1 : ℝ) + S2.r * (b.2 : ℝ))) /
        (((a.1 : ℝ) - S2.r * (a.2 : ℝ)) * ((b.1 : ℝ) - S2.r * (b.2 : ℝ))) =
      (((a.1 : ℝ) + S2.r * (a.2 : ℝ)) / ((a.1 : ℝ) - S2.r * (a.2 : ℝ))) *
      (((b.1 : ℝ) + S2.r * (b.2 : ℝ)) / ((b.1 : ℝ) - S2.r * (b.2 : ℝ))) := by
    field_simp [ne_of_gt hMa, ne_of_gt hMb]
  rw [hratio, Real.log_mul (ne_of_gt (div_pos hPa hMa)) (ne_of_gt (div_pos hPb hMb))]
  ring

end RadialArith

namespace RadialArith

open TwistedOpen3 Sqrt2

lemma primitive_of_nrm_eq_one {z : Sqrt2.R} (h : Sqrt2.nrm z = 1) :
    Int.gcd z.re z.im = 1 := by
  let g : ℕ := Int.gcd z.re z.im
  have hre : (g : ℤ) ∣ z.re := Int.gcd_dvd_left _ _
  have him : (g : ℤ) ∣ z.im := Int.gcd_dvd_right _ _
  have h1 : (g : ℤ) ∣ 1 := by
    rw [← h, Sqrt2.nrm_def]
    have hsq : (g : ℤ) ∣ z.re * z.re := dvd_mul_of_dvd_left hre z.re
    have him2 : (g : ℤ) ∣ z.im * z.im := dvd_mul_of_dvd_left him z.im
    have hsub : (g : ℤ) ∣ z.re * z.re - 2 * (z.im * z.im) :=
      Int.dvd_sub hsq (dvd_mul_of_dvd_right him2 2)
    simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hsub
  have : g ∣ 1 := by exact_mod_cast h1
  exact Nat.dvd_one.mp this

/-- The type of reduced directions of norm `N` at `D = 2`. -/
abbrev RedN (N : ℕ) := {d : ℤ × ℤ // S2.Reduced d ∧ S2.QrInt d = (N : ℤ)}

/-- The root of `2` mod `N` attached to a reduced direction of norm `N`. -/
noncomputable def dirRoot (N : ℕ) (d : RedN N) : Roots N :=
  ⟨rootOfR N (elem d.1), by
    have hz : Sqrt2.nrm (elem d.1) = (N : ℤ) := by
      rw [nrm_elem, d.2.2]
    have hprim : Int.gcd (elem d.1).re (elem d.1).im = 1 := d.2.1.1
    have hdvd : (N : ℤ) ∣ Sqrt2.nrm (elem d.1) := by rw [hz]
    have hsq := rootOfR_sq (N := N) (z := elem d.1) (by
      have := hz
      rw [Sqrt2.nrm_def] at this
      exact this) (isUnit_im_of_primitive hprim hdvd)
    exact hsq⟩

/-- The root map is injective on reduced directions of fixed norm. -/
theorem dirRoot_injective (N : ℕ) : Function.Injective (dirRoot N) := by
  classical
  intro d d' hroot
  have hdred : S2.Reduced d.1 := d.2.1
  have hd'red : S2.Reduced d'.1 := d'.2.1
  have hQd : S2.QrInt d.1 = (N : ℤ) := d.2.2
  have hQd' : S2.QrInt d'.1 = (N : ℤ) := d'.2.2
  have hxq : d.1.1 ^ 2 - 2 * d.1.2 ^ 2 = (N : ℤ) := by
    simpa [S2, TwistedOpen3.Setup.QrInt] using hQd
  have hxq' : d'.1.1 ^ 2 - 2 * d'.1.2 ^ 2 = (N : ℤ) := by
    simpa [S2, TwistedOpen3.Setup.QrInt] using hQd'
  have hNpos : (0 : ℤ) < N := by
    have h := S2.QrInt_pos_of_reduced hdred
    rw [hQd] at h
    exact h
  have hNne : (N : ℤ) ≠ 0 := ne_of_gt hNpos
  have hNrealpos : (0 : ℝ) < N := by exact_mod_cast hNpos
  -- units in `ZMod N`
  have hdvd : (N : ℤ) ∣ Sqrt2.nrm (elem d.1) := by rw [nrm_elem, hQd]
  have hd'vd : (N : ℤ) ∣ Sqrt2.nrm (elem d'.1) := by rw [nrm_elem, hQd']
  have hprimd : Int.gcd d.1.1 d.1.2 = 1 := hdred.1
  have hprimd' : Int.gcd d'.1.1 d'.1.2 = 1 := hd'red.1
  have hyunit : IsUnit (d.1.2 : ZMod N) :=
    isUnit_im_of_primitive (z := elem d.1) (by simpa [elem] using hprimd) hdvd
  have hy'unit : IsUnit (d'.1.2 : ZMod N) :=
    isUnit_im_of_primitive (z := elem d'.1) (by simpa [elem] using hprimd') hd'vd
  -- root equality gives a congruence
  have hroot' : rootOfR N (elem d.1) = rootOfR N (elem d'.1) :=
    congrArg Subtype.val hroot
  have hroot'' : (d.1.1 : ZMod N) * ((d.1.2 : ZMod N)⁻¹) =
      (d'.1.1 : ZMod N) * ((d'.1.2 : ZMod N)⁻¹) := by
    simpa [rootOfR, elem] using hroot'
  have hcross : (d.1.1 : ZMod N) * (d'.1.2 : ZMod N) =
      (d'.1.1 : ZMod N) * (d.1.2 : ZMod N) := by
    unfold rootOfR at hroot'
    have hy : (d.1.2 : ZMod N) * (d.1.2 : ZMod N)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hyunit
    have hy' : (d'.1.2 : ZMod N) * (d'.1.2 : ZMod N)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hy'unit
    have h1 : ((d.1.1 : ZMod N) * (d.1.2 : ZMod N)⁻¹) *
          ((d.1.2 : ZMod N) * (d'.1.2 : ZMod N)) =
        (d.1.1 : ZMod N) * (d'.1.2 : ZMod N) := by
      calc ((d.1.1 : ZMod N) * (d.1.2 : ZMod N)⁻¹) *
            ((d.1.2 : ZMod N) * (d'.1.2 : ZMod N))
          = (d.1.1 : ZMod N) * (((d.1.2 : ZMod N)⁻¹ * (d.1.2 : ZMod N)) *
              (d'.1.2 : ZMod N)) := by ring
        _ = (d.1.1 : ZMod N) * (d'.1.2 : ZMod N) := by
              rw [ZMod.inv_mul_of_unit _ hyunit]; ring
    have h2 : ((d'.1.1 : ZMod N) * (d'.1.2 : ZMod N)⁻¹) *
          ((d.1.2 : ZMod N) * (d'.1.2 : ZMod N)) =
        (d'.1.1 : ZMod N) * (d.1.2 : ZMod N) := by
      calc ((d'.1.1 : ZMod N) * (d'.1.2 : ZMod N)⁻¹) *
            ((d.1.2 : ZMod N) * (d'.1.2 : ZMod N))
          = (d'.1.1 : ZMod N) * ((d.1.2 : ZMod N) *
              ((d'.1.2 : ZMod N)⁻¹ * (d'.1.2 : ZMod N))) := by ring
        _ = (d'.1.1 : ZMod N) * (d.1.2 : ZMod N) := by
              rw [ZMod.inv_mul_of_unit _ hy'unit]; ring
    calc (d.1.1 : ZMod N) * (d'.1.2 : ZMod N)
        = ((d.1.1 : ZMod N) * (d.1.2 : ZMod N)⁻¹) *
            ((d.1.2 : ZMod N) * (d'.1.2 : ZMod N)) := h1.symm
      _ = ((d'.1.1 : ZMod N) * (d'.1.2 : ZMod N)⁻¹) *
            ((d.1.2 : ZMod N) * (d'.1.2 : ZMod N)) := by rw [hroot'']
      _ = (d'.1.1 : ZMod N) * (d.1.2 : ZMod N) := h2
  -- integral divisibility from the congruence
  have hzero : (((d.1.1 * d'.1.2 - d'.1.1 * d.1.2 : ℤ)) : ZMod N) = 0 := by
    have hcast : (((d.1.1 * d'.1.2 - d'.1.1 * d.1.2 : ℤ)) : ZMod N) =
        (d.1.1 : ZMod N) * (d'.1.2 : ZMod N) -
          (d'.1.1 : ZMod N) * (d.1.2 : ZMod N) := by
      push_cast
      ring
    rw [hcast, hcross, sub_self]
  have hdvd_cross : (N : ℤ) ∣ (d.1.1 * d'.1.2 - d'.1.1 * d.1.2) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hzero
  rcases hdvd_cross with ⟨k, hk⟩
  -- the element `u = a' - k√2` with `a' = (x x' - 2 y y') / N`
  set Aint : ℤ := d.1.1 * d'.1.1 - 2 * d.1.2 * d'.1.2 with hAdef
  have hident : Aint ^ 2 - 2 * (d.1.1 * d'.1.2 - d'.1.1 * d.1.2) ^ 2 = (N : ℤ) ^ 2 := by
    have hcalc : Aint ^ 2 - 2 * (d.1.1 * d'.1.2 - d'.1.1 * d.1.2) ^ 2 =
        (d.1.1 ^ 2 - 2 * d.1.2 ^ 2) * (d'.1.1 ^ 2 - 2 * d'.1.2 ^ 2) := by
      rw [hAdef]; ring
    rw [hcalc, hxq, hxq']
    ring
  have hA_dvd_sq : (N : ℤ) ^ 2 ∣ Aint ^ 2 := by
    have h1 : Aint ^ 2 - 2 * ((N : ℤ) * k) ^ 2 = (N : ℤ) ^ 2 := by
      simpa [hk] using hident
    refine ⟨1 + 2 * k ^ 2, ?_⟩
    linear_combination h1
  have hN_dvd_A : (N : ℤ) ∣ Aint :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (a := (N : ℤ)) (b := Aint)
      (by norm_num : (2 : ℕ) ≠ 0)).mp hA_dvd_sq
  rcases hN_dvd_A with ⟨a', ha'⟩
  let u : Sqrt2.R := ⟨a', -k⟩
  have hmulx : (N : ℤ) * (a' * d'.1.1 - 2 * k * d'.1.2) = (N : ℤ) * d.1.1 := by
    calc (N : ℤ) * (a' * d'.1.1 - 2 * k * d'.1.2)
        = (N * a') * d'.1.1 - 2 * ((N : ℤ) * k) * d'.1.2 := by ring
      _ = Aint * d'.1.1 - 2 * (d.1.1 * d'.1.2 - d'.1.1 * d.1.2) * d'.1.2 := by
            rw [← ha', ← hk]
      _ = d.1.1 * (d'.1.1 ^ 2 - 2 * d'.1.2 ^ 2) := by ring
      _ = (N : ℤ) * d.1.1 := by rw [hxq']; ring
  have hmuly : (N : ℤ) * (a' * d'.1.2 - k * d'.1.1) = (N : ℤ) * d.1.2 := by
    calc (N : ℤ) * (a' * d'.1.2 - k * d'.1.1)
        = (N * a') * d'.1.2 - ((N : ℤ) * k) * d'.1.1 := by ring
      _ = Aint * d'.1.2 - (d.1.1 * d'.1.2 - d'.1.1 * d.1.2) * d'.1.1 := by
            rw [← ha', ← hk]
      _ = d.1.2 * (d'.1.1 ^ 2 - 2 * d'.1.2 ^ 2) := by ring
      _ = (N : ℤ) * d.1.2 := by rw [hxq']; ring
  have hx_eq : d.1.1 = a' * d'.1.1 - 2 * k * d'.1.2 := by
    apply mul_left_cancel₀ hNne
    exact hmulx.symm
  have hy_eq : d.1.2 = a' * d'.1.2 - k * d'.1.1 := by
    apply mul_left_cancel₀ hNne
    exact hmuly.symm
  have hu_eq : elem d.1 = u * elem d'.1 := by
    apply Zsqrtd.ext
    · simp only [elem, u, Zsqrtd.re_mul]
      linarith [hx_eq]
    · simp only [elem, u, Zsqrtd.im_mul]
      linarith [hy_eq]
  -- `u` is a unit
  have hu_norm : Sqrt2.nrm u = 1 := by
    have h1 : Aint ^ 2 - 2 * ((N : ℤ) * k) ^ 2 = (N : ℤ) ^ 2 := by
      simpa [hk] using hident
    rw [ha'] at h1
    have h2 : (N : ℤ) ^ 2 * (a' ^ 2 - 2 * k ^ 2) = (N : ℤ) ^ 2 := by
      nlinarith [h1]
    have hN2ne : (N : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hNne
    have h4 : (N : ℤ) ^ 2 * (a' ^ 2 - 2 * k ^ 2) = (N : ℤ) ^ 2 * 1 := by
      simpa using h2
    have h3 : a' ^ 2 - 2 * k ^ 2 = 1 := mul_left_cancel₀ hN2ne h4
    rw [Sqrt2.nrm_def]
    simp only [u]
    nlinarith [h3]
  have hu_unit : IsUnit u := by
    refine Zsqrtd.norm_eq_one_iff.mp ?_
    have hnorm : Zsqrtd.norm u = 1 := hu_norm
    rw [hnorm]
    norm_num
  -- `u` lies in the chamber
  have hdch := S2.reduced_chamber hdred
  have hdch' := S2.reduced_chamber hd'red
  have hyd : 0 < d.1.2 := by
    have := S2.reduced_n0_pos hdred; exact_mod_cast this
  have hyd' : 0 < d'.1.2 := by
    have := S2.reduced_n0_pos hd'red; exact_mod_cast this
  have hydR : (0 : ℝ) < d.1.2 := by exact_mod_cast hyd
  have hyd'R : (0 : ℝ) < d'.1.2 := by exact_mod_cast hyd'
  have hxdR : 0 < (d.1.1 : ℝ) := S2.chamber_n4_pos hdch
  have hxd'R : 0 < (d'.1.1 : ℝ) := S2.chamber_n4_pos hdch'
  have h1d : S2.r * (d.1.2 : ℝ) < (d.1.1 : ℝ) := by
    have := hdch; unfold TwistedOpen3.Setup.chamber at this
    rwa [abs_of_pos hydR] at this
  have h1d' : S2.r * (d'.1.2 : ℝ) < (d'.1.1 : ℝ) := by
    have := hdch'; unfold TwistedOpen3.Setup.chamber at this
    rwa [abs_of_pos hyd'R] at this
  have hr2 : S2.r ^ 2 = (2 : ℝ) := by simpa [S2] using S2.r_sq
  have hApos : (0 : ℝ) < Aint := by
    have hmul1 := mul_lt_mul_of_pos_right h1d (mul_pos S2.r_pos hyd'R)
    have hmul2 := mul_lt_mul_of_pos_left h1d' hxdR
    have hchain := lt_trans hmul1 hmul2
    have : (Aint : ℝ) = (d.1.1 : ℝ) * (d'.1.1 : ℝ) -
        2 * (d.1.2 : ℝ) * (d'.1.2 : ℝ) := by
      simp [Aint]
    rw [this]
    have hchain2 : S2.r * (d.1.2 : ℝ) * (S2.r * (d'.1.2 : ℝ)) =
        S2.r ^ 2 * (d.1.2 : ℝ) * (d'.1.2 : ℝ) := by ring
    rw [hchain2, hr2] at hchain
    linarith
  have ha'pos : 0 < a' := by
    have h : (0 : ℝ) < (a' : ℝ) := by
      have hAeq : (Aint : ℝ) = (N : ℝ) * (a' : ℝ) := by
        rw [ha']; push_cast; ring
      rw [hAeq] at hApos
      have hApos' : 0 < (a' : ℝ) * (N : ℝ) := by rwa [mul_comm]
      exact pos_of_mul_pos_left hApos' hNrealpos.le
    exact_mod_cast h
  have hu_qpos : 0 < S2.QrInt (u.re, u.im) := by
    rw [← nrm_elem (u.re, u.im)]
    have : elem (u.re, u.im) = u := by apply Zsqrtd.ext <;> rfl
    rw [this, hu_norm]; norm_num
  have hu_ch : S2.chamber (u.re, u.im) :=
    chamber_of_nrm_pos (by simpa [u] using (by exact_mod_cast ha'pos : (0:ℝ) < a')) hu_qpos
  -- rapidity additivity gives `|rap u| < Δ`
  have hmulPt : mulPt (u.re, u.im) d'.1 = d.1 := by
    have h := congrArg (fun z : Sqrt2.R => (z.re, z.im)) hu_eq
    simpa [mulPt, elem, u] using h.symm
  have hrap_add : S2.rap d.1 = S2.rap (u.re, u.im) + S2.rap d'.1 := by
    have h := rap_mul_elem hu_ch hdch' (by rw [hmulPt]; exact hdch)
    rwa [hmulPt] at h
  have hrapu_abs : |S2.rap (u.re, u.im)| < S2.Delta := by
    have hr1 := S2.reduced_rap_pos hdred
    have hr1le := S2.reduced_rap_le hdred
    have hr2' := S2.reduced_rap_pos hd'red
    have hr2le := S2.reduced_rap_le hd'red
    have hsub : S2.rap (u.re, u.im) = S2.rap d.1 - S2.rap d'.1 := by linarith
    rw [hsub, abs_lt]
    constructor <;> linarith [S2.Delta_pos]
  have hprim_u : Int.gcd (u.re, u.im).1 (u.re, u.im).2 = 1 := by
    have h := primitive_of_nrm_eq_one (z := u) hu_norm
    simpa [u] using h
  have hu_absQ : |S2.QrInt (u.re, u.im)| = 1 := by
    have h : S2.QrInt (u.re, u.im) = Sqrt2.nrm u := by
      have he : elem (u.re, u.im) = u := by apply Zsqrtd.ext <;> rfl
      rw [← nrm_elem (u.re, u.im), he]
    rw [h, hu_norm]; norm_num
  have hu_coords : (u.re, u.im) = (1, 0) :=
    totallyPositive_unit_eq_one hu_ch hprim_u hu_absQ hrapu_abs
  have hu_one : u = 1 := by
    apply Zsqrtd.ext
    · simpa using congrArg Prod.fst hu_coords
    · simpa using congrArg Prod.snd hu_coords
  have hd_eq : elem d.1 = elem d'.1 := by
    rw [hu_eq, hu_one, one_mul]
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Zsqrtd.re hd_eq
  · exact congrArg Zsqrtd.im hd_eq

end RadialArith



set_option maxHeartbeats 1200000
open Filter
open scoped BigOperators Topology

namespace RadialArith

open TwistedOpen3 Sqrt2

/-- Surjectivity of the root map on reduced directions, via the principal ideal
`ker(ℤ[√2] → ZMod N, √2 ↦ -s)`. -/
theorem dirRoot_surjective (N : ℕ) (hN : 1 ≤ N) : Function.Surjective (dirRoot N) := by
  classical
  intro s
  have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
  have hNne : (N : ℤ) ≠ 0 := ne_of_gt hNpos
  -- work with the root `s' = -s`
  let s' : ZMod N := -s.1
  have hs' : s' * s' = ((2 : ℤ) : ZMod N) := by
    dsimp [s']
    rw [neg_mul_neg]
    simpa [pow_two] using s.2
  let phiMap : Sqrt2.R →+* ZMod N := Zsqrtd.lift ⟨s', hs'⟩
  have hphiMap_apply : ∀ z : Sqrt2.R, phiMap z = (z.re : ZMod N) + (z.im : ZMod N) * s' := by
    intro z
    simp [phiMap, Zsqrtd.lift_apply_apply]
  -- surjectivity of phiMap
  have hsurj : Function.Surjective phiMap := by
    intro y
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective y
    refine ⟨⟨k, 0⟩, ?_⟩
    rw [hphiMap_apply]
    simpa using hk
  -- the kernel is principal
  let I : Ideal Sqrt2.R := RingHom.ker phiMap
  haveI : I.IsPrincipal := IsPrincipalIdealRing.principal I
  let α : Sqrt2.R := Submodule.IsPrincipal.generator I
  have hspan : Ideal.span {α} = I := Ideal.span_singleton_generator I
  -- its quotient has cardinality `N`
  have hcard : Nat.card (Sqrt2.R ⧸ I) = N := by
    have e := RingHom.quotientKerEquivOfSurjective hsurj
    have h1 : Nat.card (Sqrt2.R ⧸ I) = Nat.card (ZMod N) :=
      Nat.card_congr e.toEquiv
    rw [h1, Nat.card_zmod]
  have hα_natAbs : (Sqrt2.nrm α).natAbs = N := by
    have h1 : Ideal.absNorm (Ideal.span {α}) = Nat.card (Sqrt2.R ⧸ I) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hspan]
    rw [Ideal.absNorm_span_singleton, Sqrt2.algebra_norm_eq_nrm] at h1
    exact h1.trans hcard
  have hα_nrm_ne : Sqrt2.nrm α ≠ 0 := by
    intro h
    rw [h] at hα_natAbs
    simp at hα_natAbs
    omega
  have hα_ne : α ≠ 0 := by
    intro h
    apply hα_nrm_ne
    rw [h]; simp [Sqrt2.nrm_def]
  -- `α` is primitive: it divides `r - √2`, whose second coordinate is `-1`
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective s'
  let β : Sqrt2.R := ⟨r, -1⟩
  have hβmem : β ∈ I := by
    rw [RingHom.mem_ker, hphiMap_apply]
    simp only [β]
    rw [hr]
    ring
  have hβdiv : α ∣ β := by
    rw [← Ideal.mem_span_singleton, hspan]
    exact hβmem
  have hαprim : Int.gcd α.re α.im = 1 := by
    let g : ℕ := Int.gcd α.re α.im
    have hgre : (g : ℤ) ∣ α.re := Int.gcd_dvd_left _ _
    have him : (g : ℤ) ∣ α.im := Int.gcd_dvd_right _ _
    rcases hβdiv with ⟨γ, hγ⟩
    have hgβre : (g : ℤ) ∣ β.re := by
      rw [hγ]
      simp only [Zsqrtd.re_mul]
      have h1 : (g : ℤ) ∣ α.re * γ.re := dvd_mul_of_dvd_left hgre γ.re
      have h2 : (g : ℤ) ∣ α.im * γ.im := dvd_mul_of_dvd_left him γ.im
      have h3 : (g : ℤ) ∣ 2 * (α.im * γ.im) := dvd_mul_of_dvd_right h2 2
      exact Int.dvd_add h1 (by simpa [mul_assoc, mul_left_comm, mul_comm] using h3)
    have hgβim : (g : ℤ) ∣ β.im := by
      rw [hγ]
      simp only [Zsqrtd.im_mul]
      have h1 : (g : ℤ) ∣ α.re * γ.im := dvd_mul_of_dvd_left hgre γ.im
      have h2 : (g : ℤ) ∣ α.im * γ.re := dvd_mul_of_dvd_left him γ.re
      exact Int.dvd_add h1 h2
    have hβre : β.re = r := rfl
    have hβim : β.im = -1 := rfl
    rw [hβre] at hgβre
    rw [hβim] at hgβim
    have hg1Z : (g : ℤ) ∣ 1 := by
      have := hgβim
      simpa using this
    have hg1 : g ∣ 1 := by exact_mod_cast hg1Z
    exact Nat.dvd_one.mp hg1
  -- `α` is associated to a reduced direction of norm `N`
  have hQα : S2.QrInt (α.re, α.im) = Sqrt2.nrm α := by
    have h := nrm_elem (α.re, α.im)
    have he : elem (α.re, α.im) = α := by apply Zsqrtd.ext <;> rfl
    rw [← h, he]
  have hQα_ne : S2.QrInt (α.re, α.im) ≠ 0 := by
    rw [hQα]; exact hα_nrm_ne
  obtain ⟨d, hdred, hQd_abs, hassoc⟩ :=
    exists_reduced_associate (x := α.re) (y := α.im) hαprim hQα_ne
  have hQd_absN : |S2.QrInt (α.re, α.im)| = (N : ℤ) := by
    rw [Int.abs_eq_natAbs, hQα, hα_natAbs]
  have hQd : S2.QrInt d = (N : ℤ) := by
    rw [hQd_abs, hQd_absN]
  -- root equality: `rootOfR α = -s' = s`
  have hαker : phiMap α = 0 := by
    have : α ∈ I := Submodule.IsPrincipal.generator_mem I
    simpa [I] using this
  have hαrel : (α.re : ZMod N) + (α.im : ZMod N) * s' = 0 := by
    have := hαker
    rw [hphiMap_apply] at this
    exact this
  have hαdvd : (N : ℤ) ∣ Sqrt2.nrm α := by
    have h := hα_natAbs
    rw [Int.natAbs_eq_iff] at h
    rcases h with h | h <;> rw [h] <;> simp
  have hαim_unit : IsUnit (α.im : ZMod N) :=
    isUnit_im_of_primitive hαprim hαdvd
  have hrootα : rootOfR N α = s.1 := by
    unfold rootOfR
    have hrel := hαrel
    dsimp [s'] at hrel
    have hinv' : (α.im : ZMod N)⁻¹ * (α.im : ZMod N) = 1 :=
      ZMod.inv_mul_of_unit _ hαim_unit
    have h1 : (α.im : ZMod N) * s.1 = (α.re : ZMod N) := by
      linear_combination -hrel
    have hs_eq : s.1 = (α.re : ZMod N) * (α.im : ZMod N)⁻¹ := by
      calc s.1 = 1 * s.1 := (one_mul _).symm
        _ = ((α.im : ZMod N)⁻¹ * (α.im : ZMod N)) * s.1 := by rw [hinv']
        _ = (α.im : ZMod N)⁻¹ * ((α.im : ZMod N) * s.1) := by ring
        _ = (α.im : ZMod N)⁻¹ * (α.re : ZMod N) := by rw [h1]
        _ = (α.re : ZMod N) * (α.im : ZMod N)⁻¹ := by ring
    exact hs_eq.symm
  -- transfer along the association
  have hdvd_α : (N : ℤ) ∣ Sqrt2.nrm α := hαdvd
  have hdvd_d : (N : ℤ) ∣ Sqrt2.nrm (elem d) := by
    rw [nrm_elem, hQd]
  have hprimd : Int.gcd (elem d).re (elem d).im = 1 := by
    simpa [elem, TwistedOpen3.primitive] using hdred.1
  have hroot_eq : rootOfR N (elem d) = rootOfR N α :=
    rootOfR_associated_eq hprimd hαprim hdvd_d hdvd_α hassoc
  refine ⟨⟨d, hdred, hQd⟩, ?_⟩
  apply Subtype.ext
  change rootOfR N (elem d) = s.1
  rw [hroot_eq, hrootα]

end RadialArith



set_option maxHeartbeats 1200000
open Filter
open scoped BigOperators Topology

namespace RadialArith

open TwistedOpen3 Sqrt2

/-- The counting function `a(N)` at `D = 2` equals the number of square roots of `2` mod `N`. -/
theorem a_eq_root_count (N : ℕ) (hN : 1 ≤ N) :
    S2.a N = Nat.card (Roots N) := by
  have hbij : Function.Bijective (dirRoot N) :=
    ⟨dirRoot_injective N, dirRoot_surjective N hN⟩
  exact Nat.card_congr (Equiv.ofBijective (dirRoot N) hbij)

/-- **Multiplicativity of `a` at `D = 2`**: `a(mn) = a(m) a(n)` for coprime positive `m,n`. -/
theorem a_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    S2.a (m * n) = S2.a m * S2.a n := by
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [a_eq_root_count (m * n) hmn, a_eq_root_count m hm, a_eq_root_count n hn]
  exact root_count_mul hcop

/-- `a(1) = 1`. -/
theorem a_one : S2.a 1 = 1 := by
  rw [a_eq_root_count 1 (by norm_num)]
  -- `ZMod 1` is a subsingleton, so there is exactly one root
  haveI : Subsingleton (ZMod 1) := inferInstance
  haveI : Unique (Roots 1) := by
    refine ⟨⟨0, by subsingleton⟩, ?_⟩
    intro x
    apply Subtype.ext
    exact Subsingleton.elim _ _
  rw [Nat.card_eq_fintype_card, Fintype.card_unique]

/-- `a(0) = 0`. -/
theorem a_zero : S2.a 0 = 0 := by
  unfold TwistedOpen3.Setup.a
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun d => ?_⟩
  have hpos := S2.QrInt_pos_of_reduced d.2.1
  have h := d.2.2
  rw [h] at hpos
  norm_num at hpos

end RadialArith



set_option maxHeartbeats 1500000
open Filter
open scoped BigOperators Topology

namespace RadialArith

open TwistedOpen3 Sqrt2

lemma even_factorization_of_square {n : ℕ} (h : IsSquare n) (p : ℕ) :
    Even (n.factorization p) := by
  rcases h with ⟨r, hr⟩
  rw [hr]
  by_cases hr0 : r = 0
  · subst hr0
    simp
  · rw [show r * r = r ^ 2 by ring, Nat.factorization_pow]
    refine ⟨r.factorization p, ?_⟩
    simp [Finsupp.smul_apply, two_mul]

lemma square_of_even_factorization {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p, Even (n.factorization p)) : IsSquare n := by
  let r : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  refine ⟨r, ?_⟩
  have hprod := Nat.prod_primeFactors_pow_factorization hn
  have hsquare : r * r = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    dsimp [r]
    rw [← sq, ← Finset.prod_pow]
    calc (∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2)
        = ∏ p ∈ n.primeFactors, p ^ (2 * (n.factorization p / 2)) := by
            refine Finset.prod_congr rfl (fun p hp => ?_)
            rw [← pow_mul, mul_comm]
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
            refine Finset.prod_congr rfl (fun p hp => ?_)
            rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp (h p))]
  rw [hsquare, ← hprod]

lemma isSquare_of_coprime_mul {m n : ℕ} (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (hcop : Nat.Coprime m n) (h : IsSquare (m * n)) :
    IsSquare m ∧ IsSquare n := by
  have aux : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → Nat.Coprime a b →
      IsSquare (a * b) → ∀ p, Even (a.factorization p) := by
    intro a b ha0 hb0 hc hs p
    have hmn0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
    have heven := even_factorization_of_square hs p
    have hfac : a.factorization p + b.factorization p = (a * b).factorization p := by
      rw [Nat.factorization_mul ha0 hb0]; rfl
    by_cases hpr : Nat.Prime p
    · by_cases hpa : p ∣ a
      · by_cases hpb : p ∣ b
        · exfalso
          have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
          rw [Nat.Coprime.gcd_eq_one hc] at hg
          have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) hg
          have h2 := Nat.Prime.two_le hpr
          omega
        · have hpb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
          rw [hpb0, add_zero] at hfac
          rwa [hfac]
      · have hpa0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
        rw [hpa0]
        exact Even.zero
    · rw [Nat.factorization_eq_zero_of_not_prime a hpr]
      exact Even.zero
  refine ⟨square_of_even_factorization hm0 (aux hm0 hn0 hcop h),
    square_of_even_factorization hn0 (aux hn0 hm0 hcop.symm (by rwa [mul_comm]))⟩

end RadialArith

namespace RadialArith

open TwistedOpen3 Sqrt2 ArithmeticFunction

/-- `a` as an arithmetic function (with value `0` at `0`). -/
noncomputable def aAF : ArithmeticFunction ℝ :=
  ⟨fun n => (S2.a n : ℝ), by simp [a_zero]⟩

/-- Indicator of perfect squares as an arithmetic function (with value `0` at `0`). -/
noncomputable def sqAF : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else if IsSquare n then 1 else 0, by simp⟩

lemma aAF_multiplicative : aAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [aAF, a_one]
  · intro m n hm hn hcop
    simp only [aAF, ArithmeticFunction.coe_mk]
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [a_mul_of_coprime hm1 hn1 hcop]
    push_cast
    ring

lemma sqAF_multiplicative : sqAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [sqAF]
  · intro m n hm hn hcop
    simp only [sqAF, ArithmeticFunction.coe_mk, hm, hn, if_false, Nat.mul_eq_zero,
      not_or, not_false_eq_true]
    by_cases hmS : IsSquare m
    · by_cases hnS : IsSquare n
      · have hmn : IsSquare (m * n) := hmS.mul hnS
        simp [hmS, hnS, hmn]
      · have hmn : ¬ IsSquare (m * n) :=
          fun h => hnS (isSquare_of_coprime_mul hm hn hcop h).2
        simp [hmS, hnS, hmn]
    · have hmn : ¬ IsSquare (m * n) :=
        fun h => hmS (isSquare_of_coprime_mul hm hn hcop h).1
      simp [hmS, hmn]

/-- The arithmetic function `A` of the radial kernel: Dirichlet convolution of `a` with the
square indicator. -/
noncomputable def AAF : ArithmeticFunction ℝ := aAF * sqAF

lemma AAF_multiplicative : AAF.IsMultiplicative :=
  aAF_multiplicative.mul sqAF_multiplicative

lemma AAF_apply (k : ℕ) (hk : k ≠ 0) :
    AAF k = ∑ x ∈ k.divisorsAntidiagonal,
      (S2.a x.1 : ℝ) * (if IsSquare x.2 then (1 : ℝ) else 0) := by
  rw [AAF, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hx2 : x.2 ≠ 0 := by
    intro h
    have := (Nat.mem_divisorsAntidiagonal.mp hx).1
    rw [h, mul_zero] at this
    exact hk this.symm
  simp [aAF, sqAF, hx2]

lemma AAF_eq_A (k : ℕ) (hk : 1 ≤ k) : AAF k = (S2.A k : ℝ) := by
  classical
  have hkne : k ≠ 0 := by omega
  rw [AAF_apply k hkne]
  set t : Finset (ℕ × ℕ) :=
    (Nat.divisorsAntidiagonal k).filter (fun x => IsSquare x.2) with htdef
  have hsum_t : (∑ x ∈ Nat.divisorsAntidiagonal k,
        (S2.a x.1 : ℝ) * (if IsSquare x.2 then (1 : ℝ) else 0))
      = ∑ x ∈ t, (S2.a x.1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    by_cases h : IsSquare x.2 <;> simp [h]
  rw [hsum_t]
  let D : Finset ℕ := (Finset.range (k + 1)).filter (fun m => 1 ≤ m ∧ m * m ∣ k)
  have hD : S2.A k = ∑ m ∈ D, S2.a (k / (m * m)) := rfl
  rw [hD]
  push_cast
  symm
  -- bijection `D ≃ t`
  have hi : ∀ m ∈ D, (k / (m * m), m * m) ∈ t := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hmm_dvd : m * m ∣ k := hm'.2.2
    rw [htdef, Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
    refine ⟨⟨?_, hkne⟩, ⟨m, rfl⟩⟩
    exact Nat.div_mul_cancel hmm_dvd
  refine Finset.sum_bij'
    (fun m hm => (k / (m * m), m * m))
    (fun x hx => Classical.choose (Finset.mem_filter.mp hx).2) ?_ ?_ ?_ ?_ ?_
  · exact hi
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxanti := Nat.mem_divisorsAntidiagonal.mp hx'.1
    set m := Classical.choose hx'.2
    have hm_spec : x.2 = m * m := Classical.choose_spec hx'.2
    have hx2pos : 0 < x.2 := by
      by_contra hle
      have hzero : x.2 = 0 := by omega
      rw [hzero, mul_zero] at hxanti
      omega
    have hmpos : 1 ≤ m := by
      by_contra h
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_spec
      simp at hm_spec
      omega
    have hmm_dvd : m * m ∣ k := by
      refine ⟨x.1, ?_⟩
      rw [← hxanti.1, hm_spec]
      ring
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_range]
      have hx1 : 1 ≤ x.1 := by
        by_contra h
        have h0 : x.1 = 0 := by omega
        rw [h0, zero_mul] at hxanti
        omega
      have hx2_le : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left x.2 hx1
      have hm_le_k : m ≤ k := by
        calc m ≤ m * m := Nat.le_mul_of_pos_right m hmpos
          _ = x.2 := hm_spec.symm
          _ ≤ x.1 * x.2 := hx2_le
          _ = k := hxanti.1
      exact Nat.lt_succ_of_le hm_le_k
    · exact ⟨hmpos, hmm_dvd⟩
  · intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hmm_dvd : m * m ∣ k := hm'.2.2
    have hmem_t : (k / (m * m), m * m) ∈ t := hi m hm
    have hspec := Classical.choose_spec (Finset.mem_filter.mp hmem_t).2
    apply Nat.mul_self_inj.mp
    simpa using hspec.symm
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxanti := Nat.mem_divisorsAntidiagonal.mp hx'.1
    set m := Classical.choose hx'.2
    have hm_spec : x.2 = m * m := Classical.choose_spec hx'.2
    have hx2ne : x.2 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hxanti
      exact hkne hxanti.1.symm
    ext
    · show k / (m * m) = x.1
      rw [← hm_spec]
      have hkx : x.1 * x.2 = k := hxanti.1
      rw [← hkx, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hx2ne)]
    · exact hm_spec.symm
  · intro m hm
    rfl

end RadialArith

open Filter
open scoped BigOperators Topology

namespace TwistedOpen

/-! ## T4: multiplicativity at `D = 2` and the Euler product -/

/-- At `D = 2`, the committed counting function `radialCount 2 3 2` agrees with the
set-up `RadialArith.S2.a` used in the prior arithmetic development. -/
lemma S2_a_eq_radialCount (N : ℕ) :
    RadialArith.S2.a N = radialCount 2 3 2 N := by
  classical
  have hDelta : RadialArith.S2.Delta =
      Real.log ((3 : ℝ) + (2 : ℝ) * Real.sqrt (2 : ℝ)) := by
    unfold TwistedOpen3.Setup.Delta TwistedOpen3.Setup.epsr TwistedOpen3.Setup.r
    congr 1
    simp [RadialArith.S2]
    ring
  unfold TwistedOpen3.Setup.a radialCount
  refine Nat.card_congr (Equiv.subtypeEquivRight
    (p := fun d : ℤ × ℤ => RadialArith.S2.Reduced d ∧
      RadialArith.S2.QrInt d = (N : ℤ))
    (q := fun d : ℤ × ℤ =>
      TwistedOpen.IsReduced (Real.sqrt (2 : ℝ))
        (Real.log ((3 : ℝ) + (2 : ℝ) * Real.sqrt (2 : ℝ))) d ∧
        d.1 ^ 2 - 2 * d.2 ^ 2 = (N : ℤ)) (fun d => ?_))
  rw [RadialArith.S2.isReduced_iff d, ← hDelta]
  rfl

/-- Multiplicativity of the counting function `a(N) = #{O : m_O = N}` at `D = 2`. -/
theorem radialCount_two_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    radialCount 2 3 2 (m * n) = radialCount 2 3 2 m * radialCount 2 3 2 n := by
  rw [← S2_a_eq_radialCount, ← S2_a_eq_radialCount, ← S2_a_eq_radialCount]
  exact RadialArith.a_mul_of_coprime hm hn hcop

/-- The value `a(1) = 1` at `D = 2`. -/
lemma radialCount_two_one : radialCount 2 3 2 1 = 1 := by
  rw [← S2_a_eq_radialCount]
  exact RadialArith.a_one

/-- The value `a(0) = 0` at `D = 2`. -/
lemma radialCount_two_zero : radialCount 2 3 2 0 = 0 := by
  rw [← S2_a_eq_radialCount]
  exact RadialArith.a_zero

/-- The kernel `A(k)` of `thm:radial` at `D = 2`, identified with the arithmetic
function `RadialArith.AAF`. -/
lemma radialKernel_two_eq_AAF (k : ℕ) :
    (radialKernel 2 3 2 k : ℝ) = RadialArith.AAF k := by
  by_cases hk : k = 0
  · subst k
    simp [radialKernel, RadialArith.AAF, ArithmeticFunction.map_zero]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    rw [RadialArith.AAF_eq_A k hk1]
    congr 1
    unfold radialKernel TwistedOpen3.Setup.A
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [S2_a_eq_radialCount]

/-- The kernel `A` at `D = 2` is multiplicative. -/
theorem radialKernel_two_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) :
    radialKernel 2 3 2 (m * n) =
      radialKernel 2 3 2 m * radialKernel 2 3 2 n := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, radialKernel_two_eq_AAF, radialKernel_two_eq_AAF,
    radialKernel_two_eq_AAF]
  have h := RadialArith.AAF_multiplicative
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero] at h
  exact h.2 hm hn hcop

lemma radialKernel_two_zero : radialKernel 2 3 2 0 = 0 := by
  unfold radialKernel
  simp

lemma radialKernel_two_one : radialKernel 2 3 2 1 = 1 := by
  have h1 : (radialKernel 2 3 2 1 : ℝ) = 1 := by
    rw [radialKernel_two_eq_AAF]
    exact RadialArith.AAF_multiplicative.1
  exact_mod_cast h1

/-- `A(k)` at `D = 2` (without the `k^{-3}` power). -/
lemma radialKernel_two_eq_S2_A (k : ℕ) :
    radialKernel 2 3 2 k = RadialArith.S2.A k := by
  unfold radialKernel TwistedOpen3.Setup.A
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [S2_a_eq_radialCount]

/-- The Dirichlet kernel `A(k) k^{-3}` is summable at `D = 2`. -/
lemma summable_radialKernel_two_inv_cube :
    Summable (fun k : ℕ => (radialKernel 2 3 2 k : ℝ) * (k : ℝ) ^ (-3 : ℤ)) := by
  have h1 : Summable (fun k : ℕ =>
      (RadialArith.S2.A k : ℝ) * ((k : ℝ) ^ (-3 : ℤ) * (1 : ℝ))) :=
    RadialArith.S2.summable_A_mul (f := fun _ : ℝ => (1 : ℝ)) (M := 1)
      (by intro t; norm_num)
  refine h1.congr (fun k => ?_)
  rw [← radialKernel_two_eq_S2_A k]
  ring

/-- Absolute convergence for the `D = 2` radial kernel against any bounded `f`. -/
lemma summable_abs_radialKernel_two_mul {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t : ℝ, |f t| ≤ M) :
    Summable (fun k : ℕ => |(radialKernel 2 3 2 k : ℝ) *
      ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ))|) := by
  have hsum_absf := RadialArith.S2.summable_A_mul (f := fun t : ℝ => |f t|) (M := M)
    (by intro t; simpa [abs_of_nonneg (abs_nonneg (f t))] using hf t)
  have hsum' : Summable (fun k : ℕ =>
      (radialKernel 2 3 2 k : ℝ) * (((k : ℝ) ^ (-3 : ℤ)) * |f (k : ℝ)|)) := by
    refine hsum_absf.congr (fun k => ?_)
    rw [← radialKernel_two_eq_S2_A k]
  refine hsum'.congr (fun k => ?_)
  have hA : 0 ≤ (radialKernel 2 3 2 k : ℝ) := Nat.cast_nonneg _
  have hpow : 0 ≤ (k : ℝ) ^ (-3 : ℤ) := zpow_nonneg (Nat.cast_nonneg k) _
  rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hpow]

/-- The function `k ↦ A(k) k^{-3} f(k)` at `D = 2`. -/
noncomputable def radialSeriesTerm (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (radialKernel 2 3 2 k : ℝ) * ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ))

/-- Multiplicativity of the series summand `A(k) k^{-3} f(k)` when `f` is
multiplicative on coprime natural numbers. -/
lemma radialSeriesTerm_mul_of_coprime {f : ℝ → ℝ}
    (hf_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      f ((m * n : ℕ) : ℝ) = f (m : ℝ) * f (n : ℝ))
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    radialSeriesTerm f (m * n) = radialSeriesTerm f m * radialSeriesTerm f n := by
  have hA := radialKernel_two_mul_of_coprime hm hn hcop
  have hfm := hf_mul hcop
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hneg3 : ∀ x : ℝ, x ^ (-3 : ℤ) = (x ^ 3)⁻¹ := by
    intro x
    have h : (-3 : ℤ) = -((3 : ℕ) : ℤ) := by norm_num
    rw [h, zpow_neg, zpow_natCast]
  have hpow : (((m * n : ℕ) : ℝ) ^ (-3 : ℤ)) =
      (m : ℝ) ^ (-3 : ℤ) * (n : ℝ) ^ (-3 : ℤ) := by
    rw [Nat.cast_mul, hneg3 ((m : ℝ) * (n : ℝ)), hneg3 (m : ℝ), hneg3 (n : ℝ)]
    rw [mul_pow, mul_inv]
  unfold radialSeriesTerm
  rw [hA, hfm, hpow]
  push_cast
  ring

lemma radialSeriesTerm_zero (f : ℝ → ℝ) : radialSeriesTerm f 0 = 0 := by
  unfold radialSeriesTerm
  rw [radialKernel_two_zero]
  simp

lemma radialSeriesTerm_one (f : ℝ → ℝ) (hf_one : f 1 = 1) :
    radialSeriesTerm f 1 = 1 := by
  unfold radialSeriesTerm
  simp [radialKernel_two_one, hf_one]

/-- **Euler product (convergent-product form) for the `D = 2` radial kernel**,
under absolute convergence. -/
theorem eulerProduct_radialKernel_two_hasProd {f : ℝ → ℝ}
    (hf_one : f 1 = 1)
    (hf_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      f ((m * n : ℕ) : ℝ) = f (m : ℝ) * f (n : ℝ))
    (hsum : Summable (fun k : ℕ => |radialSeriesTerm f k|)) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, radialSeriesTerm f (p ^ e))
      (∑' k : ℕ, radialSeriesTerm f k) := by
  let g : ArithmeticFunction ℝ := ⟨radialSeriesTerm f, radialSeriesTerm_zero f⟩
  have hg : g.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨?_, ?_⟩
    · exact radialSeriesTerm_one f hf_one
    · intro m n hm hn hcop
      exact radialSeriesTerm_mul_of_coprime hf_mul hm hn hcop
  have hsum' : Summable (fun k : ℕ => ‖g k‖) := by
    simpa [g, Real.norm_eq_abs] using hsum
  have h := hg.eulerProduct_hasProd hsum'
  simpa [g] using h

/-- **Euler product for the `D = 2` radial kernel**, under absolute convergence. -/
theorem eulerProduct_radialKernel_two {f : ℝ → ℝ}
    (hf_one : f 1 = 1)
    (hf_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      f ((m * n : ℕ) : ℝ) = f (m : ℝ) * f (n : ℝ))
    (hsum : Summable (fun k : ℕ => |radialSeriesTerm f k|)) :
    ∏' p : Nat.Primes, ∑' e : ℕ, radialSeriesTerm f (p ^ e) =
      ∑' k : ℕ, radialSeriesTerm f k :=
  (eulerProduct_radialKernel_two_hasProd hf_one hf_mul hsum).tprod_eq

/-- The explicit `A(p^e) (p^e)^{-3} f(p^e)` form of the Euler product. -/
theorem eulerProduct_radialKernel_two_explicit {f : ℝ → ℝ}
    (hf_one : f 1 = 1)
    (hf_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      f ((m * n : ℕ) : ℝ) = f (m : ℝ) * f (n : ℝ))
    (hsum : Summable (fun k : ℕ =>
      |(radialKernel 2 3 2 k : ℝ) * ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ))|)) :
    (∏' p : Nat.Primes, ∑' e : ℕ,
        (radialKernel 2 3 2 (p ^ e) : ℝ) *
          ((((p ^ e : ℕ) : ℝ) ^ (-3 : ℤ)) * f (((p ^ e : ℕ) : ℝ)))) =
      ∑' k : ℕ, (radialKernel 2 3 2 k : ℝ) *
        (((k : ℝ) ^ (-3 : ℤ)) * f (k : ℝ)) := by
  simpa [radialSeriesTerm] using
    eulerProduct_radialKernel_two hf_one hf_mul hsum

/-- **Euler product with bounded multiplicative `f`**. -/
theorem eulerProduct_radialKernel_two_of_bounded {f : ℝ → ℝ} {M : ℝ}
    (hf_bound : ∀ t : ℝ, |f t| ≤ M)
    (hf_one : f 1 = 1)
    (hf_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      f ((m * n : ℕ) : ℝ) = f (m : ℝ) * f (n : ℝ)) :
    ∏' p : Nat.Primes, ∑' e : ℕ, radialSeriesTerm f (p ^ e) =
      ∑' k : ℕ, radialSeriesTerm f k :=
  eulerProduct_radialKernel_two hf_one hf_mul
    (summable_abs_radialKernel_two_mul hf_bound)

/-- **Theorem 5.2 at `D = 2`: amplitude as Euler product.**  For every bounded
multiplicative `f` (multiplicative on coprime natural numbers), the radial amplitude is
`(2/log ε) ∑_k A(k) k^{-3} f(k) = (2/log ε) ∏_p ∑_e A(p^e) p^{-3e} f(p^e)`,
and the series converges absolutely. -/
theorem radial_amplitude_eulerProduct_D2
    {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t : ℝ, |f t| ≤ M)
    (hf_one : f 1 = 1)
    (hf_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      f ((m * n : ℕ) : ℝ) = f (m : ℝ) * f (n : ℝ)) :
    HasAmplitude (Real.sqrt (2 : ℝ))
        (fun n => f (Q (Real.sqrt (2 : ℝ)) n))
        ((2 / Real.log ((3 : ℝ) + (2 : ℝ) * Real.sqrt (2 : ℝ))) *
          ∏' p : Nat.Primes, ∑' e : ℕ,
            (radialKernel 2 3 2 (p ^ e) : ℝ) *
              ((((p ^ e : ℕ) : ℝ) ^ (-3 : ℤ)) * f (((p ^ e : ℕ) : ℝ)))) ∧
      Summable (fun k : ℕ =>
        |(radialKernel 2 3 2 k : ℝ) *
          (((k : ℝ) ^ (-3 : ℤ)) * f (k : ℝ))|) := by
  have hthm := thm_radial_official (D := 2) (u := 3) (v := 2)
    (by norm_num) (by simpa [RadialArith.S2] using RadialArith.S2.hnsq)
    (by norm_num) (by norm_num) (by norm_num) hf
  obtain ⟨hamp, _hsum⟩ := hthm
  have hsumabs := summable_abs_radialKernel_two_mul hf
  have heuler := eulerProduct_radialKernel_two_explicit hf_one hf_mul hsumabs
  constructor
  · rw [heuler]
    simpa [radialSeriesTerm] using hamp
  · exact hsumabs

end TwistedOpen


/-! ## Axiom audits -/

#print axioms TwistedOpen.radialCount_two_mul_of_coprime
#print axioms TwistedOpen.radialKernel_two_mul_of_coprime
#print axioms TwistedOpen.eulerProduct_radialKernel_two_hasProd
#print axioms TwistedOpen.eulerProduct_radialKernel_two
#print axioms TwistedOpen.eulerProduct_radialKernel_two_explicit
#print axioms TwistedOpen.eulerProduct_radialKernel_two_of_bounded
#print axioms TwistedOpen.radial_amplitude_eulerProduct_D2
