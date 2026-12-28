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

/-
# T4 of `results/tex/twisted.tex`: the `√2` arithmetic

This file formalises the exact arithmetic content of the twisted-amplitude note at
`r = √2`, i.e. of Theorem `thm:false` and its proof, together with the two
"equal weight" reduced directions used earlier in the note.

Paper notation (see `results/tex/twisted.tex`, Theorem `thm:false` and the paragraph
preceding it):

* `n_k = (P_k, Q_k)` is defined by `P_k + Q_k √2 = (3 + 2√2)^{k+1}`, `k ≥ 0`;
* `N_2(x,y) = x² − 2y²` is the norm form of `ℚ(√2)`; the two reduced directions
  `(3,1)` and `(5,3)` both have `N_2 = 7` and hence the same weight, which is what
  makes the converse of the ladder-mean theorem fail;
* the twist of Theorem `thm:false` is `ε(n) = b_k` on `n = (±P_k, ±Q_k)` with
  `b_k = (−1)^{⌊log₂(k+1)⌋}`, and `ε(n) = 1` otherwise. The proof uses the fact
  that "the block means of `b` have `liminf −1/3` and `limsup +1/3`".

What is proved here, all of it in Lean 4 + Mathlib, with no gaps:

1. `P k ^ 2 - 2 * Q k ^ 2 = 1` for every `k : ℕ` (`pell`), obtained from the
   multiplicativity of `Zsqrtd.norm` on `ℤ[√2]` rather than from an induction on the
   recursion — `norm (3 + 2√2) = 1`;
2. the defining real identity `(P k : ℝ) + (Q k : ℝ) * √2 = (3 + 2√2)^{k+1}`
   (`real_form`), from the ring homomorphism `ℤ[√2] → ℝ`, `a + b√2 ↦ a + b√2`, and
   the companion recursion `P_{k+1} = 3P_k + 4Q_k`, `Q_{k+1} = 2P_k + 3Q_k`
   (`P_succ`, `Q_succ`);
3. `N_2(3,1) = N_2(5,3) = 7` (`N2_three_one`, `N2_five_three`) together with
   `N_2(P_k,Q_k) = 1` and the resulting equality of the two weights
   (`weight_three_one_eq_weight_five_three`);
4. the block law for `b_k = (−1)^{⌊log₂(k+1)⌋}`: the exact block decomposition, the
   closed form `∑_{k<K} b_k` on the block boundaries `K = 2^J − 1`
   (`sum_range_pow_two_sub_one`), the running means of `b` have `liminf = −1/3` and
   `limsup = +1/3` (`running_mean_liminf`, `running_mean_limsup`), which is exactly
   the input the proof of Theorem `thm:false` uses.
-/

noncomputable section

namespace TwistedSqrt2

/-! ## 1. The Pell points `n_k = (P_k, Q_k)` -/

/-- `3 + 2√2` as an element of `ℤ[√2]`. -/
def u : ℤ√(2) := ⟨3, 2⟩

@[simp] theorem re_u : u.re = 3 := rfl

@[simp] theorem im_u : u.im = 2 := rfl

/-- `N(3 + 2√2) = 9 − 2·4 = 1`: the fundamental unit of conductor one, positive norm. -/
theorem norm_u : Zsqrtd.norm u = 1 := by
  rw [Zsqrtd.norm_def]
  norm_num [u]

/-- Multiplicativity of the norm, in power form. -/
theorem norm_pow (z : ℤ√(2)) (n : ℕ) : Zsqrtd.norm (z ^ n) = Zsqrtd.norm z ^ n :=
  map_pow Zsqrtd.normMonoidHom z n

theorem norm_u_pow (k : ℕ) : Zsqrtd.norm (u ^ (k + 1)) = 1 := by
  rw [norm_pow, norm_u, one_pow]

/-- `P_k`, the rational part of `(3 + 2√2)^{k+1}`; `n_k = (P_k, Q_k)`. -/
def P (k : ℕ) : ℤ := (u ^ (k + 1)).re

/-- `Q_k`, the `√2`-coefficient of `(3 + 2√2)^{k+1}`; `n_k = (P_k, Q_k)`. -/
def Q (k : ℕ) : ℤ := (u ^ (k + 1)).im

@[simp] theorem P_zero : P 0 = 3 := rfl

@[simp] theorem Q_zero : Q 0 = 2 := rfl

theorem P_one : P 1 = 17 := by decide

theorem Q_one : Q 1 = 12 := by decide

/-- Multiplication by `3 + 2√2` on `ℤ[√2]`: `(a + b√2)(3 + 2√2) = (3a + 4b) + (2a + 3b)√2`. -/
theorem u_mul (a b : ℤ) : u * ⟨a, b⟩ = ⟨3 * a + 4 * b, 2 * a + 3 * b⟩ := by
  ext
  · simp [u, Zsqrtd.re_mul]
  · simp [u, Zsqrtd.im_mul]
    ring

/-- The recursion `P_{k+1} = 3P_k + 4Q_k` of the note's `n_k = (P_k, Q_k)`. -/
theorem P_succ (k : ℕ) : P (k + 1) = 3 * P k + 4 * Q k := by
  have h : u ^ (k + 1 + 1) = u * u ^ (k + 1) := by rw [pow_succ']
  simp only [P, Q, h, Zsqrtd.re_mul, re_u, im_u]
  ring

/-- The recursion `Q_{k+1} = 2P_k + 3Q_k` of the note's `n_k = (P_k, Q_k)`. -/
theorem Q_succ (k : ℕ) : Q (k + 1) = 2 * P k + 3 * Q k := by
  have h : u ^ (k + 1 + 1) = u * u ^ (k + 1) := by rw [pow_succ']
  simp only [P, Q, h, Zsqrtd.im_mul, re_u, im_u]
  ring

/-- The Pell points are positive: `P_k > 0` and `Q_k > 0` for every `k ≥ 0`. -/
theorem P_pos_and_Q_pos (k : ℕ) : 0 < P k ∧ 0 < Q k := by
  induction k with
  | zero => simp
  | succ k ih => rw [P_succ, Q_succ]; constructor <;> omega

/-- **The Pell equation**: `P_k² − 2Q_k² = 1` for every `k ≥ 0`. -/
theorem pell (k : ℕ) : P k ^ 2 - 2 * Q k ^ 2 = 1 := by
  have h : (u ^ (k + 1)).re * (u ^ (k + 1)).re - 2 * (u ^ (k + 1)).im * (u ^ (k + 1)).im
      = 1 := by
    rw [← Zsqrtd.norm_def]
    exact norm_u_pow k
  show (u ^ (k + 1)).re ^ 2 - 2 * (u ^ (k + 1)).im ^ 2 = 1
  rw [sq, sq]
  linarith [h]

/-! ## 2. `P_k + Q_k √2 = (3 + 2√2)^{k+1}` over `ℝ` -/

/-- The ring homomorphism `ℤ[√2] → ℝ`, `a + b√2 ↦ a + b√2`. -/
def toReal (z : ℤ√(2)) : ℝ := (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2

theorem sqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
  rw [← sq, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

@[simp] theorem toReal_zero : toReal 0 = 0 := by simp [toReal]

@[simp] theorem toReal_one : toReal 1 = 1 := by simp [toReal]

theorem toReal_add (x y : ℤ√(2)) : toReal (x + y) = toReal x + toReal y := by
  simp only [toReal, Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]
  ring

theorem toReal_mul (x y : ℤ√(2)) : toReal (x * y) = toReal x * toReal y := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := by rw [sq, sqrt2_sq]
  simp only [toReal, Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul]
  push_cast
  ring_nf
  rw [h2]

def toRealHom : ℤ√(2) →+* ℝ where
  toFun := toReal
  map_one' := toReal_one
  map_mul' := toReal_mul
  map_zero' := toReal_zero
  map_add' := toReal_add

theorem toReal_pow (k : ℕ) : toReal (u ^ (k + 1)) = toReal u ^ (k + 1) :=
  toRealHom.map_pow u (k + 1)

theorem toReal_u : toReal u = 3 + 2 * Real.sqrt 2 := by
  norm_num [toReal, u]

/-- **The defining real identity of the Pell points**:
`P_k + Q_k √2 = (3 + 2√2)^{k+1}` for every `k ≥ 0`. -/
theorem real_form (k : ℕ) :
    (P k : ℝ) + (Q k : ℝ) * Real.sqrt 2 = (3 + 2 * Real.sqrt 2) ^ (k + 1) := by
  have h : toReal (u ^ (k + 1)) = (3 + 2 * Real.sqrt 2) ^ (k + 1) := by
    rw [toReal_pow, toReal_u]
  simpa only [toReal, P, Q, Int.cast_add, Int.cast_mul] using h

/-- The recursion at the level of the real identity, as the note writes it:
`(P_{k+1} + Q_{k+1}√2) = (P_k + Q_k√2)(3 + 2√2)`. -/
theorem real_rec (k : ℕ) :
    (P (k + 1) : ℝ) + (Q (k + 1) : ℝ) * Real.sqrt 2
      = ((P k : ℝ) + (Q k : ℝ) * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) := by
  rw [real_form, real_form, pow_succ']
  ring

/-! ## 3. `N_2(3,1) = N_2(5,3) = 7` -/

/-- The norm form `N_2(x,y) = x² − 2y²` of `ℚ(√2)`. -/
def N2 (x y : ℤ) : ℤ := x ^ 2 - 2 * y ^ 2

theorem N2_three_one : N2 3 1 = 7 := by norm_num [N2]

theorem N2_five_three : N2 5 3 = 7 := by norm_num [N2]

/-- The two reduced directions `(3,1)` and `(5,3)` have the same invariant, hence the
same weight `N^{-3}` in the jump formula `J_O = 2ζ(6)N_O^{-3}`. -/
theorem weight_three_one_eq_weight_five_three :
    ((N2 3 1 : ℤ) : ℝ) ^ (-3 : ℤ) = ((N2 5 3 : ℤ) : ℝ) ^ (-3 : ℤ) := by
  rw [N2_three_one, N2_five_three]

/-- Every Pell point `n_k = (P_k, Q_k)` has invariant `1`, as required by
`N_k = 1` in the note's `Q_r(n_k) = 1`. -/
theorem N2_pell (k : ℕ) : N2 (P k) (Q k) = 1 := pell k


/-! ## 4. The block law for `b_k = (-1)^{⌊log₂(k+1)⌋}`

Theorem `thm:false` twists by `b_k = (-1)^{⌊log₂(k+1)⌋}` on the Pell ladder and its proof
uses that "the block means of `b` have `liminf −1/3` and `limsup +1/3`". Here `⌊log₂ n⌋`
is `Nat.log2 n` (`nat_log2_eq_floor_logb` below identifies it with the floor of the real
base-2 logarithm), so `b k = (-1) ^ (Nat.log2 (k+1))`.

The doubling blocks are `{k : 2^j ≤ k+1 < 2^{j+1}}`, of length `2^j`, and `b` is constant
on them (`b_block`, `sum_block`). Summing the blocks gives the exact closed form
`3 * ∑_{k < 2^J - 1} b k = 1 - (-2)^J` (`sum_range_block`, `sum_geom_block`), which is the
note's `(1 - (-2)^J)/3`, and for every `K ≥ 1` the partial sum `∑_{k<K} b k` has the exact
block form `three_mul_sum_range`. The running means `mean K = (1/K) ∑_{k<K} b k` therefore
satisfy `-1/3 ≤ mean K ≤ 1/3 + 2/(3·(2^{⌊log₂(K+1)⌋} − 1))` (`mean_bound`), and the block
boundaries `K = 2^J − 1` realise `-1/3` for even `J` and `1/3 + 2/(3(2^J−1))` for odd `J`
(`mean_pow_two_sub_one_even`, `mean_pow_two_sub_one_odd`). Hence
`liminf mean = -1/3` and `limsup mean = +1/3` (`running_mean_liminf`, `running_mean_limsup`).
-/

open Filter

/-- `Nat.log2 n` is the floor of the real base-2 logarithm: the paper's `⌊log₂ n⌋`. -/
theorem nat_log2_eq_floor_logb (n : ℕ) :
    (Nat.log2 n : ℝ) = ⌊Real.logb 2 (n : ℝ)⌋ := by
  have h : ⌊Real.logb 2 (n : ℝ)⌋ = (Nat.log2 n : ℤ) := by
    rw [show Real.logb 2 (n : ℝ) = Real.logb ((2 : ℕ) : ℝ) (n : ℝ) by norm_num]
    rw [Real.floor_logb_natCast (Nat.cast_nonneg n), Int.log_natCast, Nat.log2_eq_log_two]
  rw [h]
  push_cast
  ring

/-- The twist profile `b_k = (-1)^{⌊log₂(k+1)⌋}` of Theorem `thm:false`. -/
def b (k : ℕ) : ℤ := (-1 : ℤ) ^ (Nat.log2 (k + 1))

theorem b_block {j k : ℕ} (h1 : 2 ^ j ≤ k + 1) (h2 : k + 1 < 2 ^ (j + 1)) :
    b k = (-1 : ℤ) ^ j := by
  have h : Nat.log2 (k + 1) = j := (Nat.log2_eq_iff (by omega)).2 ⟨h1, h2⟩
  simp [b, h]

theorem sum_block (j : ℕ) :
    ∑ t ∈ Finset.range (2 ^ j), b (2 ^ j - 1 + t) = (-1 : ℤ) ^ j * 2 ^ j := by
  have hpt : ∀ t ∈ Finset.range (2 ^ j), b (2 ^ j - 1 + t) = (-1 : ℤ) ^ j := by
    intro t ht
    rw [Finset.mem_range] at ht
    apply b_block
    · have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    · have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ']; ring
      omega
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem sum_geom_block (J : ℕ) :
    3 * ∑ j ∈ Finset.range J, (-1 : ℤ) ^ j * 2 ^ j = 1 - (-2 : ℤ) ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have h : (-1 : ℤ) ^ J * 2 ^ J = (-2 : ℤ) ^ J := by rw [← mul_pow]; norm_num
    rw [h]
    ring

theorem sum_range_block (J : ℕ) :
    ∑ k ∈ Finset.range (2 ^ J - 1), b k = ∑ j ∈ Finset.range J, (-1 : ℤ) ^ j * 2 ^ j := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsplit : 2 ^ (J + 1) - 1 = (2 ^ J - 1) + 2 ^ J := by
      have h : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ']; ring
      have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      omega
    rw [hsplit, Finset.sum_range_add, ih, Finset.sum_range_succ, sum_block]

theorem sum_range_add_block (J t : ℕ) (ht : t ≤ 2 ^ J) :
    ∑ k ∈ Finset.range (2 ^ J - 1 + t), b k
      = (∑ k ∈ Finset.range (2 ^ J - 1), b k) + (-1 : ℤ) ^ J * t := by
  rw [Finset.sum_range_add]
  congr 1
  have hpt : ∀ s ∈ Finset.range t, b (2 ^ J - 1 + s) = (-1 : ℤ) ^ J := by
    intro s hs
    rw [Finset.mem_range] at hs
    apply b_block
    · have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      omega
    · have h2 : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ']; ring
      omega
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

def Jof (K : ℕ) : ℕ := Nat.log2 (K + 1)
def tof (K : ℕ) : ℕ := K - (2 ^ Jof K - 1)

theorem tof_spec (K : ℕ) (hK : 1 ≤ K) :
    K = 2 ^ Jof K - 1 + tof K ∧ tof K ≤ 2 ^ Jof K - 1 := by
  have hK0 : K + 1 ≠ 0 := by omega
  obtain ⟨h1, h2⟩ := (Nat.log2_eq_iff hK0).1 (rfl : Jof K = Nat.log2 (K + 1))
  have h2' : 2 ^ (Jof K + 1) = 2 ^ Jof K + 2 ^ Jof K := by rw [pow_succ']; ring
  have h1' : 1 ≤ 2 ^ Jof K := Nat.one_le_two_pow
  simp only [tof, Jof] at h1 h2 h2' ⊢
  refine ⟨?_, ?_⟩ <;> omega

theorem three_mul_sum_range (K : ℕ) (hK : 1 ≤ K) :
    3 * ∑ k ∈ Finset.range K, b k
      = 1 - (-2 : ℤ) ^ (Jof K) + 3 * (-1 : ℤ) ^ (Jof K) * (tof K : ℤ) := by
  obtain ⟨hKeq, htle⟩ := tof_spec K hK
  have h := sum_range_add_block (Jof K) (tof K) (by omega)
  rw [← hKeq] at h
  rw [h, mul_add, sum_range_block, sum_geom_block]
  ring

/-- `b` is `±1`-valued, so the twist `ε` of Theorem `thm:false` is bounded. -/
theorem b_eq_pm_one (k : ℕ) : b k = 1 ∨ b k = -1 := by
  rw [b]
  exact neg_one_pow_eq_or ℤ (Nat.log2 (k + 1))

/-- The note's closed form on the block boundaries: `∑_{k < 2^J − 1} b_k = (1 − (−2)^J)/3`. -/
theorem sum_range_pow_two_sub_one (J : ℕ) :
    3 * (∑ k ∈ Finset.range (2 ^ J - 1), b k) = 1 - (-2 : ℤ) ^ J := by
  rw [sum_range_block, sum_geom_block]

/-- The deviation `∑_{k<K} (b_k − 1)` on the block boundary `K = 2^J − 1`. -/
theorem sum_sub_one_pow_two_sub_one (J : ℕ) :
    3 * (∑ k ∈ Finset.range (2 ^ J - 1), (b k - 1))
      = 1 - (-2 : ℤ) ^ J - 3 * ((2 ^ J - 1 : ℕ) : ℤ) := by
  have h : (∑ k ∈ Finset.range (2 ^ J - 1), (b k - 1))
      = (∑ k ∈ Finset.range (2 ^ J - 1), b k) - (2 ^ J - 1 : ℕ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    simp
  rw [h, mul_sub, sum_range_pow_two_sub_one]

/-- At the first crossed block boundary `K = 3`, `∑_{k<3} (b_k − 1) = −4` and
`2 ∑_{k<3} (b_k − 1) = −8`: the two numbers the note reports. -/
theorem sum_sub_one_three : (∑ k ∈ Finset.range 3, (b k - 1)) = -4 := by decide

theorem two_mul_sum_sub_one_three : 2 * (∑ k ∈ Finset.range 3, (b k - 1)) = -8 := by decide

/-- The running mean of the twist profile `b`. -/
def mean (K : ℕ) : ℝ := ((∑ k ∈ Finset.range K, b k : ℤ) : ℝ) / K

theorem rat_even {U T : ℝ} (hU : 1 ≤ U) (hT0 : 0 ≤ T) (hTU : T ≤ U) :
    (-1/3 : ℝ) ≤ (3*T - U)/(3*(U+T)) ∧ (3*T - U)/(3*(U+T)) ≤ 1/3 + 2/(3*U) := by
  have hU0 : 0 < U := by linarith
  have hpos : 0 < 3*(U+T) := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]
    have h : (1/3 + 2/(3*U)) * (3*(U+T)) = (U + T) + 2*(U+T)/U := by
      field_simp
    rw [h]
    have : 0 ≤ 2*(U+T)/U := by positivity
    linarith

theorem rat_odd {U T : ℝ} (hU : 1 ≤ U) (hT0 : 0 ≤ T) (hTU : T ≤ U) :
    (-1/3 : ℝ) ≤ (U + 2 - 3*T)/(3*(U+T)) ∧ (U + 2 - 3*T)/(3*(U+T)) ≤ 1/3 + 2/(3*U) := by
  have hU0 : 0 < U := by linarith
  have hpos : 0 < 3*(U+T) := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]
    have h : (1/3 + 2/(3*U)) * (3*(U+T)) = (U + T + 2) + 2*T/U := by
      field_simp
      ring
    rw [h]
    have : 0 ≤ 2*T/U := by positivity
    linarith

theorem mean_bound (K : ℕ) (hK : 1 ≤ K) :
    (-1/3 : ℝ) ≤ mean K ∧ mean K ≤ 1/3 + 2 / (3 * ((2 ^ Jof K - 1 : ℕ) : ℝ)) := by
  obtain ⟨hKeq, htle⟩ := tof_spec K hK
  have h3S := three_mul_sum_range K hK
  set u : ℕ := 2 ^ Jof K - 1 with hu_def
  set t : ℕ := tof K with ht_def
  have hu1 : 1 ≤ u := by
    have h : 1 ≤ 2 ^ Jof K := Nat.one_le_two_pow
    omega
  have hKut : K = u + t := hKeq
  have htu : t ≤ u := htle
  have hmean : mean K = ((3 * (∑ k ∈ Finset.range K, b k) : ℤ) : ℝ) / (3 * (K : ℝ)) := by
    simp only [mean]
    push_cast
    rw [mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]
  have hU : (1:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu1
  have hT0 : (0:ℝ) ≤ (t:ℝ) := by positivity
  have hTU : (t:ℝ) ≤ (u:ℝ) := by exact_mod_cast htu
  have hden : (K:ℝ) = (u:ℝ) + (t:ℝ) := by rw [hKut]; push_cast; ring
  rw [hmean, h3S, hden]
  push_cast
  rcases Nat.even_or_odd (Jof K) with hJ | hJ
  · have h1 : (-1 : ℝ) ^ Jof K = 1 := hJ.neg_one_pow
    have h2 : (-2 : ℝ) ^ Jof K = 2 ^ Jof K := hJ.neg_pow 2
    have hpow : ((2 : ℝ) ^ Jof K) = (u : ℝ) + 1 := by
      have hnat : 2 ^ Jof K = u + 1 := by omega
      calc ((2 : ℝ) ^ Jof K) = ((2 ^ Jof K : ℕ) : ℝ) := by push_cast; norm_num
        _ = (u : ℝ) + 1 := by rw [hnat]; push_cast; norm_num
    rw [h1, h2, hpow]
    have hgoal : (1 - ((u:ℝ) + 1) + 3 * 1 * (t:ℝ)) / (3 * ((u:ℝ) + (t:ℝ)))
        = (3*(t:ℝ) - (u:ℝ))/(3*((u:ℝ)+(t:ℝ))) := by ring
    rw [hgoal]
    exact rat_even hU hT0 hTU
  · have h1 : (-1 : ℝ) ^ Jof K = -1 := hJ.neg_one_pow
    have h2 : (-2 : ℝ) ^ Jof K = -(2 ^ Jof K) := by
      have h := hJ.neg_pow (2:ℝ)
      rwa [show (-2 : ℝ) = -((2:ℝ)) by norm_num] at h
    have hpow : ((2 : ℝ) ^ Jof K) = (u : ℝ) + 1 := by
      have hnat : 2 ^ Jof K = u + 1 := by omega
      calc ((2 : ℝ) ^ Jof K) = ((2 ^ Jof K : ℕ) : ℝ) := by push_cast; norm_num
        _ = (u : ℝ) + 1 := by rw [hnat]; push_cast; norm_num
    rw [h1, h2, hpow]
    have hgoal : (1 - -((u:ℝ) + 1) + 3 * (-1) * (t:ℝ)) / (3 * ((u:ℝ) + (t:ℝ)))
        = ((u:ℝ) + 2 - 3*(t:ℝ))/(3*((u:ℝ)+(t:ℝ))) := by ring
    rw [hgoal]
    exact rat_odd hU hT0 hTU

/-! ### exact values at the block boundaries -/

theorem Jof_pow_two_sub_one (J : ℕ) : Jof (2 ^ J - 1) = J := by
  have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have h : 2 ^ J - 1 + 1 = 2 ^ J := Nat.sub_add_cancel h1
  simp only [Jof, h, Nat.log2_two_pow]

theorem tof_pow_two_sub_one (J : ℕ) : tof (2 ^ J - 1) = 0 := by
  rw [tof, Jof_pow_two_sub_one]
  simp

theorem mean_pow_two_sub_one (J : ℕ) (hJ : 1 ≤ J) :
    mean (2 ^ J - 1) = (1 - (-2 : ℝ) ^ J) / (3 * ((2 ^ J - 1 : ℕ) : ℝ)) := by
  have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ J := by
    have h3 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hJ
    simp only [pow_one] at h3
    exact h3
  have hK : 1 ≤ 2 ^ J - 1 := by omega
  have h3S := three_mul_sum_range (2 ^ J - 1) hK
  rw [Jof_pow_two_sub_one, tof_pow_two_sub_one] at h3S
  have hS : (∑ k ∈ Finset.range (2 ^ J - 1), (b k : ℝ)) = (1 - (-2 : ℝ) ^ J) / 3 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) h3S
    push_cast at h
    linarith
  simp only [mean]
  push_cast
  rw [hS]
  field_simp

theorem mean_pow_two_sub_one_even (m : ℕ) (hm : 1 ≤ m) : mean (2 ^ (2 * m) - 1) = -1/3 := by
  have hJ : 1 ≤ 2 * m := by omega
  rw [mean_pow_two_sub_one (2 * m) hJ]
  have h1 : (-2 : ℝ) ^ (2 * m) = 2 ^ (2 * m) := by
    exact Even.neg_pow (show Even (2 * m) from ⟨m, by ring⟩) (2 : ℝ)
  rw [h1]
  have hcast : (2 : ℝ) ^ (2 * m) = ((2 ^ (2 * m) : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  have hle : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
  have hsub : ((2 ^ (2 * m) - 1 : ℕ) : ℝ) = ((2 ^ (2 * m) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hle]; norm_num
  have hpos : (0:ℝ) < ((2 ^ (2 * m) - 1 : ℕ) : ℝ) := by
    have h2 : 2 ≤ 2 ^ (2 * m) := by
      have h3 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hJ
      simpa using h3
    have h4 : 0 < 2 ^ (2 * m) - 1 := by omega
    exact_mod_cast h4
  rw [hsub] at hpos ⊢
  field_simp
  ring

theorem mean_pow_two_sub_one_odd (m : ℕ) :
    mean (2 ^ (2 * m + 1) - 1) = 1/3 + 2 / (3 * ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ)) := by
  have hJ : 1 ≤ 2 * m + 1 := by omega
  rw [mean_pow_two_sub_one (2 * m + 1) hJ]
  have h1 : (-2 : ℝ) ^ (2 * m + 1) = -(2 ^ (2 * m + 1)) := by
    have h := Odd.neg_pow (show Odd (2 * m + 1) from ⟨m, by ring⟩) (2 : ℝ)
    simpa using h
  rw [h1]
  have hcast : (2 : ℝ) ^ (2 * m + 1) = ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  set u : ℕ := 2 ^ (2 * m + 1) - 1 with hu
  have hu1 : 1 ≤ u := by
    have h2 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
    omega
  have hx : ((2 ^ (2 * m + 1) : ℕ) : ℝ) = (u : ℝ) + 1 := by
    have : 2 ^ (2 * m + 1) = u + 1 := by omega
    rw [this]; push_cast; ring
  rw [hx]
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
  field_simp
  ring

/-! ### bounds at infinity -/

theorem one_le_pow_Jof_sub_one (K : ℕ) (hK : 1 ≤ K) : 1 ≤ 2 ^ Jof K - 1 := by
  have hK0 : K + 1 ≠ 0 := by omega
  have h1 : 1 ≤ Jof K := by
    rw [show Jof K = Nat.log2 (K + 1) from rfl]
    exact (Nat.le_log2 hK0).2 (by omega)
  have h2 : 2 ≤ 2 ^ Jof K := by
    have h3 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h1
    simpa using h3
  omega

theorem le_two_mul_pow_Jof_sub_one (K : ℕ) (hK : 1 ≤ K) : K ≤ 2 * (2 ^ Jof K - 1) := by
  have hK0 : K + 1 ≠ 0 := by omega
  obtain ⟨h1, h2⟩ := (Nat.log2_eq_iff hK0).1 (rfl : Jof K = Nat.log2 (K + 1))
  have h2' : 2 ^ (Jof K + 1) = 2 * 2 ^ Jof K := pow_succ' 2 (Jof K)
  have hu1 : 1 ≤ 2 ^ Jof K := Nat.one_le_two_pow
  simp only [Jof] at h2 h2' ⊢
  omega

theorem mean_upper_eventually {y : ℝ} (hy : 1/3 < y) : ∀ᶠ K in atTop, mean K < y := by
  have hδ : 0 < y - 1/3 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / (3 * (y - 1/3)))
  rw [Filter.eventually_atTop]
  refine ⟨max n 1, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have hKn : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hb := (mean_bound K hK1).2
  have hu1 : 1 ≤ 2 ^ Jof K - 1 := one_le_pow_Jof_sub_one K hK1
  have hu_pos : (0 : ℝ) < ((2 ^ Jof K - 1 : ℕ) : ℝ) := by exact_mod_cast hu1
  have hKle : (K : ℝ) ≤ 2 * ((2 ^ Jof K - 1 : ℕ) : ℝ) := by
    exact_mod_cast le_two_mul_pow_Jof_sub_one K hK1
  have hstep : 2 / (3 * ((2 ^ Jof K - 1 : ℕ) : ℝ)) ≤ 4 / (3 * (K : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlast : 4 / (3 * (K : ℝ)) < y - 1/3 := by
    have h2 : 4 / (3 * (y - 1/3)) < (K : ℝ) := lt_of_lt_of_le hn hKn
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 3 * (y - 1/3))] at h2
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 3 * (K : ℝ))]
    nlinarith
  linarith

theorem mean_lower_eventually {y : ℝ} (hy : y < -1/3) : ∀ᶠ K in atTop, y < mean K :=
  Filter.eventually_atTop.2 ⟨1, fun K hK => lt_of_lt_of_le hy (mean_bound K hK).1⟩

theorem frequently_gt_mean {y : ℝ} (hy : y < 1/3) : ∃ᶠ K in atTop, y < mean K := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨2 ^ (2 * N + 1) - 1, ?_, ?_⟩
  · have h := Nat.lt_two_pow_self (n := 2 * N + 1)
    omega
  · rw [mean_pow_two_sub_one_odd N]
    have hu1 : 1 ≤ 2 ^ (2 * N + 1) - 1 := by
      have h := Nat.lt_two_pow_self (n := 2 * N + 1)
      have h1 : 1 ≤ 2 ^ (2 * N + 1) := Nat.one_le_two_pow
      omega
    have hupos : (0 : ℝ) < ((2 ^ (2 * N + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hu1
    have : 0 < 2 / (3 * ((2 ^ (2 * N + 1) - 1 : ℕ) : ℝ)) := by positivity
    linarith

theorem frequently_lt_mean {y : ℝ} (hy : -1/3 < y) : ∃ᶠ K in atTop, mean K < y := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨2 ^ (2 * (N + 1)) - 1, ?_, ?_⟩
  · have h := Nat.lt_two_pow_self (n := 2 * (N + 1))
    omega
  · rw [mean_pow_two_sub_one_even (N + 1) (by omega)]
    linarith

/-! ### the block law: `liminf = -1/3`, `limsup = +1/3` -/

theorem running_mean_limsup : limsup mean atTop = 1/3 := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop mean :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.eventually_atTop.2 ⟨1, fun K hK => (mean_bound K hK).1⟩)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop mean :=
    isBoundedUnder_of_eventually_le
      ((mean_upper_eventually (by norm_num : (1/3 : ℝ) < 1)).mono fun K h => le_of_lt h)
  refine le_antisymm ?_ ?_
  · rw [Filter.limsup_le_iff hcob hbdd]
    exact fun y hy => mean_upper_eventually hy
  · rw [Filter.le_limsup_iff hcob hbdd]
    exact fun y hy => frequently_gt_mean hy

theorem running_mean_liminf : liminf mean atTop = -1/3 := by
  have hev := (mean_upper_eventually (by norm_num : (1/3 : ℝ) < 1)).mono fun K h => le_of_lt h
  have hcob : IsCoboundedUnder (· ≥ ·) atTop mean :=
    isCoboundedUnder_ge_of_eventually_le Filter.atTop hev
  have hbdd : IsBoundedUnder (· ≥ ·) atTop mean :=
    isBoundedUnder_of_eventually_ge
      (Filter.eventually_atTop.2 ⟨1, fun K hK => (mean_bound K hK).1⟩)
  refine le_antisymm ?_ ?_
  · rw [Filter.liminf_le_iff hcob hbdd]
    exact fun y hy => frequently_lt_mean hy
  · rw [Filter.le_liminf_iff hcob hbdd]
    exact fun y hy => mean_lower_eventually hy


/-! ## Axiom audit -/


end TwistedSqrt2


set_option maxHeartbeats 1600000

open Real Filter Classical
open scoped BigOperators Topology

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ## 1. Bridge to the shared definitions of `twisted_open_defs.lean` -/

lemma Q_eq (n : ℤ × ℤ) : TwistedOpen.Q S.r n = S.Qr n := rfl

lemma chamber_iff' (n : ℤ × ℤ) : TwistedOpen.Chamber S.r n ↔ S.chamber n := Iff.rfl

lemma vartheta_eq (n : ℤ × ℤ) : TwistedOpen.vartheta S.r n = S.rap n := rfl

lemma inv_cube_eq (x : ℝ) : x⁻¹ ^ 3 = x ^ (-3 : ℤ) := by
  rw [zpow_neg, inv_pow]
  rfl

lemma Phi_eq (T : ℝ) (ε : ℤ × ℤ → ℝ) :
    TwistedOpen.Phi S.r T ε = S.Phi T ε := by
  unfold TwistedOpen.Phi TwistedOpen3.Setup.Phi
  apply tsum_congr
  intro n
  by_cases h : S.chamber n ∧ |S.rap n| < T
  · have h' : TwistedOpen.Chamber S.r n ∧ |TwistedOpen.vartheta S.r n| < T := h
    rw [if_pos h, if_pos h']
    rw [show TwistedOpen.Q S.r n = S.Qr n from rfl, inv_cube_eq]
  · have h' : ¬ (TwistedOpen.Chamber S.r n ∧ |TwistedOpen.vartheta S.r n| < T) := h
    rw [if_neg h, if_neg h']

lemma hasAmplitude_iff (ε : ℤ × ℤ → ℝ) (L : ℝ) :
    TwistedOpen.HasAmplitude S.r ε L ↔
      Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L) := by
  unfold TwistedOpen.HasAmplitude
  rw [show (fun T : ℝ => TwistedOpen.Phi S.r T ε / T) =
      (fun T : ℝ => S.Phi T ε / T) from funext fun T => by rw [Phi_eq]]

lemma mem_S_iff (ε : ℤ × ℤ → ℝ) :
    ε ∈ TwistedOpen.S S.r ↔ ∃ L : ℝ, Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L) := by
  unfold TwistedOpen.S
  simp only [Set.mem_setOf_eq]
  exact exists_congr fun L => hasAmplitude_iff S ε L

lemma wO_eq (d : ℤ × ℤ) : TwistedOpen.wO S.r d = S.w d := by
  unfold TwistedOpen.wO w
  rw [show TwistedOpen.Q S.r d = S.Qr d from rfl, inv_cube_eq, one_div, zpow_neg]
  simp

lemma gO_eq {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (k : ℕ) :
    TwistedOpen.gO (TwistedOpen.Mact S.D S.u S.v) TwistedOpen.sigma ε d k = S.g ε d k := by
  let f : ℕ → ℝ := fun m => (m : ℝ) ^ (-6 : ℤ) *
    (ε (scale (m : ℤ) (S.Mpow k d)) + ε (scale (m : ℤ) (sig (S.Mpow k d))))
  have hf : Summable f := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ)) ?_ ?_
    · exact Summable.mul_left _ summable_pow6
    · intro m
      simp only [f]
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
      calc (m : ℝ) ^ (-6 : ℤ) * |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))|
          ≤ (m : ℝ) ^ (-6 : ℤ) * (2 * normInf ε) :=
            mul_le_mul_of_nonneg_left habs (pow6_term_nonneg m)
        _ = (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ) := by ring
  have hf0 : f 0 = 0 := by
    simp only [f]
    norm_num
  have hshift : (∑' m : ℕ, f (m + 1)) = ∑' m : ℕ, f m := by
    have h := hf.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, hf0, zero_add] at h
    exact h
  have hL : TwistedOpen.gO (TwistedOpen.Mact S.D S.u S.v) TwistedOpen.sigma ε d k
      = ∑' m : ℕ, f (m + 1) := by
    unfold TwistedOpen.gO
    apply tsum_congr
    intro m
    have hM : (TwistedOpen.Mact S.D S.u S.v)^[k] d = S.Mpow k d := rfl
    have hr : ∀ x : ℤ × ℤ, TwistedOpen.rayPoint (m + 1) x = scale ((m + 1 : ℕ) : ℤ) x :=
      fun x => rfl
    rw [hM, hr, hr]
    rfl
  rw [hL]
  unfold g
  change (∑' m : ℕ, f (m + 1)) = ∑' m : ℕ, f m
  exact hshift

lemma cO_eq {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (K : ℕ) :
    TwistedOpen.cO (TwistedOpen.Mact S.D S.u S.v) TwistedOpen.sigma ε d K = S.c ε d K := by
  unfold TwistedOpen.cO c
  simp only [gO_eq S hε]


/-! ## 2. The summed shell bound and the criterion -/

lemma aEta_mul_Delta : S.aEta * S.Delta = 2 * Z6 * S.W := by
  unfold aEta
  field_simp [ne_of_gt S.Delta_pos]

lemma G_bound' {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    |S.G ε k| ≤ normInf ε * (2 * Z6 * S.W) := by
  have h := S.G_bound hε k
  have h2 := S.aEta_mul_Delta
  rw [h2] at h
  simpa [mul_comm] using h

lemma summable_shellTerm_sum {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (N : ℕ) :
    Summable (fun n : ℤ × ℤ => ∑ k ∈ Finset.range N, S.shellTerm ε k n) := by
  exact summable_sum (s := Finset.range N) (f := fun k n => S.shellTerm ε k n)
    (fun k _ => S.summable_shellTerm hε k)

lemma tsum_shellTerm_sum {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (N : ℕ) :
    (∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n)
      = ∑ k ∈ Finset.range N, S.G ε k := by
  rw [Summable.tsum_finsetSum (fun k _ => S.summable_shellTerm hε k)]
  exact Finset.sum_congr rfl (fun k _ => S.tsum_shellTerm hε k)

lemma summable_cutTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    Summable (S.cutTerm ε T) := S.summable_cut_w hT hε

lemma abs_Phi_sub_axis_sub_sum_le_lt {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ}
    (hT : 0 < T) {N : ℕ} (hlo : (N : ℝ) * S.Delta < T)
    (hhi : T < ((N : ℝ) + 1) * S.Delta) :
    |S.Phi T ε - axis ε - ∑ k ∈ Finset.range N, S.G ε k|
      ≤ normInf ε * (2 * Z6 * S.W) := by
  have hcut : Summable (S.cutTerm ε T) := S.summable_cutTerm hε hT
  have haxis : Summable (S.axisTerm ε) := S.summable_axisTerm hε
  have hsh : Summable (fun n : ℤ × ℤ => ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    S.summable_shellTerm_sum hε N
  have hdiff : Summable (fun n : ℤ × ℤ =>
      S.cutTerm ε T n - S.axisTerm ε n - ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    (hcut.sub haxis).sub hsh
  have hkey : S.Phi T ε - axis ε - ∑ k ∈ Finset.range N, S.G ε k
      = ∑' n : ℤ × ℤ,
          (S.cutTerm ε T n - S.axisTerm ε n - ∑ k ∈ Finset.range N, S.shellTerm ε k n) := by
    rw [S.Phi_eq_tsum_cut T ε, ← S.axis_eq_tsum_axisTerm hε]
    rw [← S.tsum_shellTerm_sum hε N]
    rw [← hcut.tsum_sub haxis, ← (hcut.sub haxis).tsum_sub hsh]
  rw [hkey]
  have hboundSumm : Summable (fun n : ℤ × ℤ =>
      normInf ε * (if n ∈ S.Ek N then S.w n else 0)) :=
    (S.summable_shellW N).mul_left _
  have hstep : (∑' n : ℤ × ℤ, ‖S.cutTerm ε T n - S.axisTerm ε n -
        ∑ k ∈ Finset.range N, S.shellTerm ε k n‖)
      ≤ ∑' n : ℤ × ℤ, normInf ε * (if n ∈ S.Ek N then S.w n else 0) := by
    refine Summable.tsum_le_tsum (f := fun n : ℤ × ℤ => ‖S.cutTerm ε T n - S.axisTerm ε n -
        ∑ k ∈ Finset.range N, S.shellTerm ε k n‖) (fun n => ?_)
      (by simpa [Real.norm_eq_abs] using hdiff.abs) hboundSumm
    rw [Real.norm_eq_abs]
    exact S.shell_diff_pointwise_lt hε hT hlo hhi n
  have hnorm := norm_tsum_le_tsum_norm (f := fun n : ℤ × ℤ =>
    S.cutTerm ε T n - S.axisTerm ε n - ∑ k ∈ Finset.range N, S.shellTerm ε k n)
    (by simpa [Real.norm_eq_abs] using hdiff.abs)
  rw [← Real.norm_eq_abs]
  calc ‖∑' n : ℤ × ℤ, (S.cutTerm ε T n - S.axisTerm ε n -
          ∑ k ∈ Finset.range N, S.shellTerm ε k n)‖
      ≤ ∑' n : ℤ × ℤ, ‖S.cutTerm ε T n - S.axisTerm ε n -
          ∑ k ∈ Finset.range N, S.shellTerm ε k n‖ := hnorm
    _ ≤ ∑' n : ℤ × ℤ, normInf ε * (if n ∈ S.Ek N then S.w n else 0) := hstep
    _ = normInf ε * (2 * Z6 * S.W) := by
        rw [tsum_mul_left, S.tsum_shellW N, S.shellMass_eq N]

lemma abs_Phi_sub_axis_sub_sum_le_eq {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {N : ℕ}
    (hN : 1 ≤ N) :
    |S.Phi ((N : ℝ) * S.Delta) ε - axis ε - ∑ k ∈ Finset.range N, S.G ε k|
      ≤ normInf ε * (2 * Z6 * S.W) := by
  have hT : 0 < (N : ℝ) * S.Delta := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : N ≠ 0))
    exact mul_pos hNpos S.Delta_pos
  have hcut : Summable (S.cutTerm ε ((N : ℝ) * S.Delta)) := S.summable_cutTerm hε hT
  have haxis : Summable (S.axisTerm ε) := S.summable_axisTerm hε
  have hsh : Summable (fun n : ℤ × ℤ => ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    S.summable_shellTerm_sum hε N
  have hdiff : Summable (fun n : ℤ × ℤ =>
      S.cutTerm ε ((N : ℝ) * S.Delta) n - S.axisTerm ε n -
        ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    (hcut.sub haxis).sub hsh
  have hkey : S.Phi ((N : ℝ) * S.Delta) ε - axis ε - ∑ k ∈ Finset.range N, S.G ε k
      = ∑' n : ℤ × ℤ,
          (S.cutTerm ε ((N : ℝ) * S.Delta) n - S.axisTerm ε n -
            ∑ k ∈ Finset.range N, S.shellTerm ε k n) := by
    rw [S.Phi_eq_tsum_cut ((N : ℝ) * S.Delta) ε, ← S.axis_eq_tsum_axisTerm hε]
    rw [← S.tsum_shellTerm_sum hε N]
    rw [← hcut.tsum_sub haxis, ← (hcut.sub haxis).tsum_sub hsh]
  rw [hkey]
  have hboundSumm : Summable (fun n : ℤ × ℤ =>
      normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0)) :=
    (S.summable_shellW (N - 1)).mul_left _
  have hstep : (∑' n : ℤ × ℤ, ‖S.cutTerm ε ((N : ℝ) * S.Delta) n - S.axisTerm ε n -
        ∑ k ∈ Finset.range N, S.shellTerm ε k n‖)
      ≤ ∑' n : ℤ × ℤ, normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
    refine Summable.tsum_le_tsum (f := fun n : ℤ × ℤ => ‖S.cutTerm ε ((N : ℝ) * S.Delta) n - S.axisTerm ε n -
        ∑ k ∈ Finset.range N, S.shellTerm ε k n‖) (fun n => ?_)
      (by simpa [Real.norm_eq_abs] using hdiff.abs) hboundSumm
    rw [Real.norm_eq_abs]
    exact S.shell_diff_pointwise_eq hε hN rfl n
  have hnorm := norm_tsum_le_tsum_norm (f := fun n : ℤ × ℤ =>
    S.cutTerm ε ((N : ℝ) * S.Delta) n - S.axisTerm ε n -
      ∑ k ∈ Finset.range N, S.shellTerm ε k n)
    (by simpa [Real.norm_eq_abs] using hdiff.abs)
  rw [← Real.norm_eq_abs]
  calc ‖∑' n : ℤ × ℤ, (S.cutTerm ε ((N : ℝ) * S.Delta) n - S.axisTerm ε n -
          ∑ k ∈ Finset.range N, S.shellTerm ε k n)‖
      ≤ ∑' n : ℤ × ℤ, ‖S.cutTerm ε ((N : ℝ) * S.Delta) n - S.axisTerm ε n -
          ∑ k ∈ Finset.range N, S.shellTerm ε k n‖ := hnorm
    _ ≤ ∑' n : ℤ × ℤ, normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) := hstep
    _ = normInf ε * (2 * Z6 * S.W) := by
        rw [tsum_mul_left, S.tsum_shellW (N - 1), S.shellMass_eq (N - 1)]

lemma abs_Phi_sub_axis_sub_sum_le {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ}
    (hT : 0 < T) :
    |S.Phi T ε - axis ε - ∑ k ∈ Finset.range (S.Nshell T), S.G ε k|
      ≤ normInf ε * (2 * Z6 * S.W) := by
  obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
  rcases lt_or_eq_of_le hlo with hlt | heq
  · exact S.abs_Phi_sub_axis_sub_sum_le_lt hε hT hlt hhi
  · have hN : 1 ≤ S.Nshell T := by
      by_contra h
      have h0 : S.Nshell T = 0 := by omega
      rw [h0] at heq
      simp at heq
      linarith
    have hgoal : |S.Phi T ε - axis ε - ∑ k ∈ Finset.range (S.Nshell T), S.G ε k|
        = |S.Phi ((S.Nshell T : ℝ) * S.Delta) ε - axis ε -
            ∑ k ∈ Finset.range (S.Nshell T), S.G ε k| := by
      rw [heq]
    rw [hgoal]
    exact S.abs_Phi_sub_axis_sub_sum_le_eq hε hN

noncomputable def CG (ε : ℤ × ℤ → ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.G ε k

lemma CG_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (K : ℕ) :
    |S.CG ε K| ≤ normInf ε * (2 * Z6 * S.W) := by
  unfold CG
  let B : ℝ := normInf ε * (2 * Z6 * S.W)
  have hB : 0 ≤ B := by
    have h1 := normInf_nonneg hε
    have h2 := Z6_nonneg
    have h3 := S.W_pos.le
    have : 0 ≤ 2 * Z6 * S.W := by positivity
    exact mul_nonneg h1 this
  have hsum : |∑ k ∈ Finset.range K, S.G ε k| ≤ (K : ℝ) * B := by
    calc |∑ k ∈ Finset.range K, S.G ε k|
        ≤ ∑ k ∈ Finset.range K, |S.G ε k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, B :=
          Finset.sum_le_sum (fun k _ => S.G_bound' hε k)
      _ = (K : ℝ) * B := by simp
  by_cases hK : K = 0
  · subst hK
    simp only [Nat.cast_zero, inv_zero, zero_mul, abs_zero]
    exact hB
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    rw [abs_mul, abs_inv, abs_of_nonneg hKpos.le]
    calc (K : ℝ)⁻¹ * |∑ k ∈ Finset.range K, S.G ε k|
        ≤ (K : ℝ)⁻¹ * ((K : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKpos.le)
      _ = B := by field_simp [ne_of_gt hKpos]

lemma Nshell_mul_Delta (K : ℕ) (hK : 1 ≤ K) : S.Nshell ((K : ℝ) * S.Delta) = K := by
  unfold Nshell
  have hq : ((K : ℝ) * S.Delta) / S.Delta = (K : ℝ) := by
    field_simp [ne_of_gt S.Delta_pos]
  rw [hq]
  have hfl : Int.floor (K : ℝ) = (K : ℤ) := Int.floor_natCast K
  rw [hfl]
  simp

lemma tendsto_Phi_div_sub_DeltaInv_CG_Nshell {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    Tendsto (fun T : ℝ => S.Phi T ε / T - S.Delta⁻¹ * S.CG ε (S.Nshell T)) atTop (𝓝 0) := by
  let B : ℝ := normInf ε * (2 * Z6 * S.W)
  have hB : 0 ≤ B := by
    have h1 := normInf_nonneg hε
    have h2 := Z6_nonneg
    have h3 := S.W_pos.le
    have : 0 ≤ 2 * Z6 * S.W := by positivity
    exact mul_nonneg h1 this
  let A : ℝ := axis ε
  have hC : 0 ≤ 2 * B + |A| := by positivity
  have hbound : ∀ᶠ T : ℝ in atTop,
      ‖S.Phi T ε / T - S.Delta⁻¹ * S.CG ε (S.Nshell T)‖ ≤ (2 * B + |A|) / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs]
    set N : ℕ := S.Nshell T with hNdef
    set SN : ℝ := ∑ k ∈ Finset.range N, S.G ε k with hSNdef
    obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
    have hSNbound : |SN| ≤ (N : ℝ) * B := by
      calc |SN| = |∑ k ∈ Finset.range N, S.G ε k| := by rw [hSNdef]
        _ ≤ ∑ k ∈ Finset.range N, |S.G ε k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, B :=
            Finset.sum_le_sum (fun k _ => S.G_bound' hε k)
        _ = (N : ℝ) * B := by simp
    have hΔ := S.Delta_pos
    have hterm : |SN / T - S.Delta⁻¹ * S.CG ε N| ≤ B / T := by
      by_cases hN0 : N = 0
      · have hSN0 : SN = 0 := by simp [SN, hN0]
        have hCG0 : S.CG ε 0 = 0 := by simp [CG]
        rw [hN0, hSN0, hCG0]
        have h0 : |(0 : ℝ) / T - S.Delta⁻¹ * 0| = 0 := by simp
        rw [h0]
        exact div_nonneg hB hT.le
      · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
        have hCG : S.CG ε N = (N : ℝ)⁻¹ * SN := rfl
        rw [hCG]
        have heq : S.Delta⁻¹ * ((N : ℝ)⁻¹ * SN) = SN / ((N : ℝ) * S.Delta) := by
          field_simp [ne_of_gt hΔ, ne_of_gt hNpos]
        rw [heq]
        have hdiff : SN / T - SN / ((N : ℝ) * S.Delta)
            = SN * (((N : ℝ) * S.Delta - T) / (T * ((N : ℝ) * S.Delta))) := by
          field_simp [ne_of_gt hT, ne_of_gt hΔ, ne_of_gt hNpos]
        rw [hdiff, abs_mul, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < T * ((N : ℝ) * S.Delta))]
        have h1 : |((N : ℝ) * S.Delta - T)| ≤ S.Delta := by
          rw [abs_le]
          constructor <;> linarith
        calc |SN| * (|((N : ℝ) * S.Delta - T)| / (T * ((N : ℝ) * S.Delta)))
            ≤ ((N : ℝ) * B) * (S.Delta / (T * ((N : ℝ) * S.Delta))) := by
              refine mul_le_mul hSNbound ?_ ?_ ?_
              · exact div_le_div_of_nonneg_right h1 (by positivity)
              · positivity
              · exact mul_nonneg (by positivity) hB
          _ = B / T := by
              field_simp [ne_of_gt hT, ne_of_gt hΔ, ne_of_gt hNpos]
    have hdecomp : S.Phi T ε / T - S.Delta⁻¹ * S.CG ε (S.Nshell T)
        = (S.Phi T ε - A - SN) / T + A / T + (SN / T - S.Delta⁻¹ * S.CG ε N) := by
      rw [hNdef, hSNdef]
      field_simp [ne_of_gt hT]
      ring
    rw [hdecomp]
    have hfirst : |(S.Phi T ε - A - SN) / T| ≤ B / T := by
      rw [abs_div, abs_of_pos hT]
      exact div_le_div_of_nonneg_right (S.abs_Phi_sub_axis_sub_sum_le hε hT) hT.le
    have hsecond : |A / T| = |A| / T := by
      rw [abs_div, abs_of_pos hT]
    calc |(S.Phi T ε - A - SN) / T + A / T + (SN / T - S.Delta⁻¹ * S.CG ε N)|
        ≤ |(S.Phi T ε - A - SN) / T + A / T| + |SN / T - S.Delta⁻¹ * S.CG ε N| :=
          abs_add_le _ _
      _ ≤ |(S.Phi T ε - A - SN) / T| + |A / T| + |SN / T - S.Delta⁻¹ * S.CG ε N| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ B / T + |A| / T + B / T := by
          rw [hsecond]
          gcongr
      _ = (2 * B + |A|) / T := by
          field_simp [ne_of_gt hT]
          ring
  have htend : Tendsto (fun T : ℝ => (2 * B + |A|) / T) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 * B + |A|)
    simpa [div_eq_mul_inv, mul_comm] using h
  have hzero : Tendsto (fun T : ℝ =>
      ‖S.Phi T ε / T - S.Delta⁻¹ * S.CG ε (S.Nshell T)‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) hbound htend
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hzero

lemma Nshell_tendsto_atTop : Tendsto (fun T : ℝ => S.Nshell T) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨(M : ℝ) * S.Delta + 1, fun T hT => ?_⟩
  have hΔ := S.Delta_pos
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hTpos : 0 < T := by nlinarith
  have hq : (M : ℝ) ≤ T / S.Delta := by
    rw [le_div_iff₀ hΔ]
    nlinarith
  have hfloor : (M : ℤ) ≤ Int.floor (T / S.Delta) := Int.le_floor.mpr hq
  have hnonneg : 0 ≤ Int.floor (T / S.Delta) := le_trans (by exact_mod_cast hM0) hfloor
  have hN : (S.Nshell T : ℤ) = Int.floor (T / S.Delta) := by
    unfold Nshell
    exact Int.toNat_of_nonneg hnonneg
  rw [← hN] at hfloor
  exact_mod_cast hfloor

theorem tendsto_Phi_iff_CG {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {L : ℝ} :
    Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L)
      ↔ Tendsto (fun K : ℕ => S.CG ε K) atTop (𝓝 (L * S.Delta)) := by
  constructor
  · intro hL
    have hTK : Tendsto (fun K : ℕ => (K : ℝ) * S.Delta) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const S.Delta_pos
    have hcomp : Tendsto (fun K : ℕ =>
        S.Phi ((K : ℝ) * S.Delta) ε / ((K : ℝ) * S.Delta)) atTop (𝓝 L) := hL.comp hTK
    have h1 : Tendsto (fun K : ℕ =>
        S.Phi ((K : ℝ) * S.Delta) ε / ((K : ℝ) * S.Delta) -
          S.Delta⁻¹ * S.CG ε (S.Nshell ((K : ℝ) * S.Delta))) atTop (𝓝 0) :=
      (S.tendsto_Phi_div_sub_DeltaInv_CG_Nshell hε).comp hTK
    have h2 : ∀ᶠ K : ℕ in atTop, S.Nshell ((K : ℝ) * S.Delta) = K :=
      eventually_atTop.mpr ⟨1, fun K hK => S.Nshell_mul_Delta K hK⟩
    have hsub0 : Tendsto (fun K : ℕ =>
        S.Phi ((K : ℝ) * S.Delta) ε / ((K : ℝ) * S.Delta) -
          (S.Phi ((K : ℝ) * S.Delta) ε / ((K : ℝ) * S.Delta) -
            S.Delta⁻¹ * S.CG ε (S.Nshell ((K : ℝ) * S.Delta)))) atTop (𝓝 L) := by
      simpa using hcomp.sub h1
    have hsub : Tendsto (fun K : ℕ => S.Delta⁻¹ * S.CG ε K) atTop (𝓝 L) := by
      refine Tendsto.congr' ?_ hsub0
      filter_upwards [h2] with K hK
      rw [hK]
      ring
    have hmul := hsub.const_mul S.Delta
    have hval : S.Delta * L = L * S.Delta := by ring
    rw [hval] at hmul
    refine hmul.congr (fun K => ?_)
    rw [← mul_assoc]
    have hΔne : S.Delta ≠ 0 := ne_of_gt S.Delta_pos
    field_simp
  · intro hCG
    have hcomp : Tendsto (fun T : ℝ => S.Delta⁻¹ * S.CG ε (S.Nshell T)) atTop
        (𝓝 (S.Delta⁻¹ * (L * S.Delta))) :=
      (hCG.comp S.Nshell_tendsto_atTop).const_mul S.Delta⁻¹
    have hL : S.Delta⁻¹ * (L * S.Delta) = L := by
      field_simp [ne_of_gt S.Delta_pos]
    rw [hL] at hcomp
    have h := (S.tendsto_Phi_div_sub_DeltaInv_CG_Nshell hε).add hcomp
    simpa [sub_add_cancel] using h

lemma SigmaEps_eq_CG {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (K : ℕ) :
    S.SigmaEps ε K = S.Delta⁻¹ * S.CG ε K := by
  unfold SigmaEps CG
  congr 1
  have hterm : ∀ d : {d : ℤ × ℤ // S.Reduced d},
      S.w d.1 * S.c ε d.1 K
        = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k := by
    intro d
    calc S.w d.1 * S.c ε d.1 K
        = S.w d.1 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.g ε d.1 k) := rfl
      _ = (K : ℝ)⁻¹ * (S.w d.1 * ∑ k ∈ Finset.range K, S.g ε d.1 k) := by ring
      _ = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k := by rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [tsum_mul_left]
  congr 1
  rw [Summable.tsum_finsetSum (fun k _ => S.summable_G_term hε k)]
  exact Finset.sum_congr rfl (fun k _ => by unfold G; rfl)

theorem tendsto_Phi_iff_SigmaEps {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {L : ℝ} :
    Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L)
      ↔ Tendsto (fun K : ℕ => S.SigmaEps ε K) atTop (𝓝 L) := by
  rw [S.tendsto_Phi_iff_CG hε]
  have heq : (fun K : ℕ => S.SigmaEps ε K)
      = fun K : ℕ => S.Delta⁻¹ * S.CG ε K := funext fun K => S.SigmaEps_eq_CG hε K
  rw [heq]
  constructor
  · intro h
    have h' := h.const_mul S.Delta⁻¹
    have hval : S.Delta⁻¹ * (L * S.Delta) = L := by
      field_simp [ne_of_gt S.Delta_pos]
    rw [hval] at h'
    exact h'
  · intro h
    have h' := h.const_mul S.Delta
    have hval : S.Delta * L = L * S.Delta := by ring
    rw [hval] at h'
    refine h'.congr (fun K => ?_)
    rw [← mul_assoc]
    have hΔne : S.Delta ≠ 0 := ne_of_gt S.Delta_pos
    field_simp


/-! ## 3. Linearity, positivity and norm bounds -/

lemma isBoundedTwist_const (c : ℝ) : IsBoundedTwist (fun _ : ℤ × ℤ => c) := by
  refine ⟨|c|, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_rfl

lemma isBoundedTwist_add {ε η : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (hη : IsBoundedTwist η) :
    IsBoundedTwist (fun n => ε n + η n) := by
  obtain ⟨Cε, hCε⟩ := hε
  obtain ⟨Cη, hCη⟩ := hη
  refine ⟨Cε + Cη, ?_⟩
  rintro _ ⟨n, rfl⟩
  calc |ε n + η n| ≤ |ε n| + |η n| := abs_add_le _ _
    _ ≤ Cε + Cη := add_le_add (hCε ⟨n, rfl⟩) (hCη ⟨n, rfl⟩)

lemma isBoundedTwist_sub {ε η : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (hη : IsBoundedTwist η) :
    IsBoundedTwist (fun n => ε n - η n) := by
  obtain ⟨Cε, hCε⟩ := hε
  obtain ⟨Cη, hCη⟩ := hη
  refine ⟨Cε + Cη, ?_⟩
  rintro _ ⟨n, rfl⟩
  calc |ε n - η n| ≤ |ε n| + |η n| := abs_sub _ _
    _ ≤ Cε + Cη := add_le_add (hCε ⟨n, rfl⟩) (hCη ⟨n, rfl⟩)

lemma isBoundedTwist_smul (c : ℝ) {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    IsBoundedTwist (fun n => c * ε n) := by
  obtain ⟨C, hC⟩ := hε
  refine ⟨|c| * C, ?_⟩
  rintro _ ⟨n, rfl⟩
  change |c * ε n| ≤ |c| * C
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) (abs_nonneg c)

lemma normInf_le_of_abs_le {ε : ℤ × ℤ → ℝ} {C : ℝ} (h : ∀ n, |ε n| ≤ C) :
    normInf ε ≤ C := by
  unfold normInf
  exact csSup_le ⟨|ε 0|, ⟨0, rfl⟩⟩ (by rintro _ ⟨n, rfl⟩; exact h n)

lemma normInf_const (c : ℝ) : normInf (fun _ : ℤ × ℤ => c) = |c| := by
  unfold normInf
  have : Set.range (fun _ : ℤ × ℤ => |c|) = {|c|} := by
    ext x
    simp
  rw [this, csSup_singleton]

lemma Phi_zero (T : ℝ) : S.Phi T (fun _ : ℤ × ℤ => (0 : ℝ)) = 0 := by
  rw [S.Phi_eq_tsum_cut T]
  have hzero : ∀ n : ℤ × ℤ, S.cutTerm (fun _ : ℤ × ℤ => (0 : ℝ)) T n = 0 := by
    intro n
    unfold cutTerm
    by_cases h : S.chamber n ∧ |S.rap n| < T <;> simp [h]
  rw [tsum_congr hzero]
  simp

lemma Phi_add {ε η : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (hη : IsBoundedTwist η) (T : ℝ) :
    S.Phi T (fun n => ε n + η n) = S.Phi T ε + S.Phi T η := by
  by_cases hT : 0 < T
  · rw [S.Phi_eq_tsum_cut T, S.Phi_eq_tsum_cut T, S.Phi_eq_tsum_cut T]
    have h1 : Summable (S.cutTerm ε T) := S.summable_cutTerm hε hT
    have h2 : Summable (S.cutTerm η T) := S.summable_cutTerm hη hT
    rw [← h1.tsum_add h2]
    apply tsum_congr
    intro n
    unfold cutTerm
    by_cases h : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos h]
      ring
    · simp [h]
  · have hzero : ∀ ε : ℤ × ℤ → ℝ, S.Phi T ε = 0 := by
      intro ε
      rw [S.Phi_eq_tsum_cut T]
      have h0 : ∀ n : ℤ × ℤ, S.cutTerm ε T n = 0 := by
        intro n
        unfold cutTerm
        rw [if_neg]
        intro h
        have : 0 ≤ |S.rap n| := abs_nonneg _
        linarith [h.2]
      rw [tsum_congr h0]
      simp
    rw [hzero, hzero, hzero, add_zero]

lemma Phi_smul (c : ℝ) {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (T : ℝ) :
    S.Phi T (fun n => c * ε n) = c * S.Phi T ε := by
  by_cases hT : 0 < T
  · rw [S.Phi_eq_tsum_cut T, S.Phi_eq_tsum_cut T, ← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold cutTerm
    by_cases h : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos h]
      ring
    · simp [h]
  · have hzero : ∀ ε : ℤ × ℤ → ℝ, S.Phi T ε = 0 := by
      intro ε
      rw [S.Phi_eq_tsum_cut T]
      have h0 : ∀ n : ℤ × ℤ, S.cutTerm ε T n = 0 := by
        intro n
        unfold cutTerm
        rw [if_neg]
        intro h
        have : 0 ≤ |S.rap n| := abs_nonneg _
        linarith [h.2]
      rw [tsum_congr h0]
      simp
    rw [hzero, hzero, mul_zero]

lemma hasAmplitude_zero :
    TwistedOpen.HasAmplitude S.r (fun _ : ℤ × ℤ => (0 : ℝ)) 0 := by
  rw [S.hasAmplitude_iff]
  have : (fun T : ℝ => S.Phi T (fun _ : ℤ × ℤ => (0 : ℝ)) / T) = fun _ => 0 := by
    funext T; rw [S.Phi_zero]; simp
  rw [this]
  exact tendsto_const_nhds

lemma hasAmplitude_add {ε η : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (hη : IsBoundedTwist η)
    {L M : ℝ} (hL : TwistedOpen.HasAmplitude S.r ε L)
    (hM : TwistedOpen.HasAmplitude S.r η M) :
    TwistedOpen.HasAmplitude S.r (fun n => ε n + η n) (L + M) := by
  rw [S.hasAmplitude_iff] at hL hM ⊢
  have h' : (fun T : ℝ => S.Phi T (fun n => ε n + η n) / T)
      = fun T : ℝ => S.Phi T ε / T + S.Phi T η / T := by
    funext T
    rw [S.Phi_add hε hη T, add_div]
  rw [h']
  exact hL.add hM

lemma hasAmplitude_smul (c : ℝ) {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {L : ℝ}
    (hL : TwistedOpen.HasAmplitude S.r ε L) :
    TwistedOpen.HasAmplitude S.r (fun n => c * ε n) (c * L) := by
  rw [S.hasAmplitude_iff] at hL ⊢
  have h' : (fun T : ℝ => S.Phi T (fun n => c * ε n) / T)
      = fun T : ℝ => c * (S.Phi T ε / T) := by
    funext T
    rw [S.Phi_smul c hε T]
    ring
  rw [h']
  exact hL.const_mul c

lemma hasAmplitude_neg {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {L : ℝ}
    (hL : TwistedOpen.HasAmplitude S.r ε L) :
    TwistedOpen.HasAmplitude S.r (fun n => -ε n) (-L) := by
  have h := S.hasAmplitude_smul (-1) hε hL
  simpa using h

lemma g_one (d : ℤ × ℤ) (k : ℕ) :
    S.g (fun _ : ℤ × ℤ => (1 : ℝ)) d k = 2 * Z6 := by
  unfold g
  have h : (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) *
      ((fun _ : ℤ × ℤ => (1 : ℝ)) (scale (m : ℤ) (S.Mpow k d)) +
        (fun _ : ℤ × ℤ => (1 : ℝ)) (scale (m : ℤ) (sig (S.Mpow k d)))))
      = fun m : ℕ => 2 * (m : ℝ) ^ (-6 : ℤ) := by
    funext m
    rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_comm]
  rw [h, tsum_mul_left]
  rfl

lemma G_one (k : ℕ) : S.G (fun _ : ℤ × ℤ => (1 : ℝ)) k = 2 * Z6 * S.W := by
  unfold G
  simp_rw [S.g_one]
  rw [show (fun d : {d : ℤ × ℤ // S.Reduced d} => S.w d.1 * (2 * Z6)) =
      fun d => (2 * Z6) * S.w d.1 by funext d; ring]
  rw [tsum_mul_left]
  rfl

lemma CG_one (K : ℕ) (hK : 1 ≤ K) :
    S.CG (fun _ : ℤ × ℤ => (1 : ℝ)) K = 2 * Z6 * S.W := by
  unfold CG
  simp_rw [S.G_one]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by omega : K ≠ 0)
  field_simp [ne_of_gt hKpos]

lemma phi_one_tendsto :
    Tendsto (fun T : ℝ => S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T) atTop (𝓝 S.aEta) := by
  rw [S.tendsto_Phi_iff_CG (isBoundedTwist_const 1)]
  have hval : S.aEta * S.Delta = 2 * Z6 * S.W := S.aEta_mul_Delta
  rw [hval]
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with K hK
  exact (S.CG_one K hK).symm

lemma abs_Phi_le_mul_Phi_one {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    |S.Phi T ε| ≤ normInf ε * S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) := by
  rw [S.Phi_eq_tsum_cut T ε, S.Phi_eq_tsum_cut T (fun _ : ℤ × ℤ => (1 : ℝ))]
  have hbase : Summable (S.cutTerm (fun _ : ℤ × ℤ => (1 : ℝ)) T) :=
    S.summable_cutTerm (isBoundedTwist_const 1) hT
  have hcut : Summable (S.cutTerm ε T) := S.summable_cutTerm hε hT
  have hle : ∀ n : ℤ × ℤ, ‖S.cutTerm ε T n‖ ≤
      normInf ε * S.cutTerm (fun _ : ℤ × ℤ => (1 : ℝ)) T n := by
    intro n
    unfold cutTerm
    by_cases h : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos h, Real.norm_eq_abs, abs_mul, one_mul]
      rw [abs_of_nonneg (S.w_nonneg_of_chamber h.1)]
      exact mul_le_mul_of_nonneg_right (abs_le_normInf hε n) (S.w_nonneg_of_chamber h.1)
    · simp [h]
  have hsum := Summable.tsum_le_tsum (f := fun n : ℤ × ℤ => ‖S.cutTerm ε T n‖) hle
    (by simpa [Real.norm_eq_abs] using hcut.abs) (hbase.mul_left (normInf ε))
  rw [← Real.norm_eq_abs]
  calc ‖∑' n : ℤ × ℤ, S.cutTerm ε T n‖
      ≤ ∑' n : ℤ × ℤ, ‖S.cutTerm ε T n‖ :=
        norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hcut.abs)
    _ ≤ ∑' n : ℤ × ℤ, normInf ε * S.cutTerm (fun _ : ℤ × ℤ => (1 : ℝ)) T n := hsum
    _ = normInf ε * ∑' n : ℤ × ℤ, S.cutTerm (fun _ : ℤ × ℤ => (1 : ℝ)) T n := by
        rw [tsum_mul_left]

lemma abs_amplitude_le {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {L : ℝ}
    (hL : TwistedOpen.HasAmplitude S.r ε L) :
    |L| ≤ normInf ε * S.aEta := by
  rw [S.hasAmplitude_iff] at hL
  have h1 := S.phi_one_tendsto.const_mul (normInf ε)
  have h2 : Tendsto (fun T : ℝ => ‖S.Phi T ε / T‖) atTop (𝓝 ‖L‖) := hL.norm
  have hev : ∀ᶠ T : ℝ in atTop,
      ‖S.Phi T ε / T‖ ≤ normInf ε * (S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
    have h := S.abs_Phi_le_mul_Phi_one hε hT
    have h' := div_le_div_of_nonneg_right h hT.le
    calc |S.Phi T ε| / T ≤ (normInf ε * S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ))) / T := h'
      _ = normInf ε * (S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T) := by ring
  have hle : ‖L‖ ≤ normInf ε * S.aEta := le_of_tendsto_of_tendsto h2 h1 hev
  rwa [Real.norm_eq_abs] at hle

lemma amplitude_nonneg {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (hnonneg : ∀ n, 0 ≤ ε n)
    {L : ℝ} (hL : TwistedOpen.HasAmplitude S.r ε L) : 0 ≤ L := by
  rw [S.hasAmplitude_iff] at hL
  have hev : ∀ᶠ T : ℝ in atTop, (0 : ℝ) ≤ S.Phi T ε / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    apply div_nonneg _ hT.le
    rw [S.Phi_eq_tsum_cut T]
    apply tsum_nonneg
    intro n
    unfold cutTerm
    by_cases h : S.chamber n ∧ |S.rap n| < T
    · rw [if_pos h]
      exact mul_nonneg (hnonneg n) (S.w_nonneg_of_chamber h.1)
    · rw [if_neg h]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hL hev


/-! ## 4. `c_0`-perturbation stability -/

/-- `c_0(ℤ²)`: functions vanishing at infinity. -/
def IsC0 (η : ℤ × ℤ → ℝ) : Prop :=
  ∀ δ > 0, ∃ F : Finset (ℤ × ℤ), ∀ n, n ∉ F → |η n| ≤ δ

lemma phi_finite_support_tendsto_zero (F : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℝ) :
    Tendsto (fun T : ℝ => S.Phi T (fun n => if n ∈ F then c n else 0) / T) atTop (𝓝 0) := by
  have hcongr : ∀ T : ℝ, S.Phi T (fun n => if n ∈ F then c n else 0)
      = ∑ n0 ∈ F, (if S.chamber n0 ∧ |S.rap n0| < T then c n0 * S.w n0 else 0) := by
    intro T
    rw [S.Phi_eq_tsum_cut T]
    rw [tsum_eq_sum]
    · apply Finset.sum_congr rfl
      intro n hn
      unfold cutTerm
      by_cases h : S.chamber n ∧ |S.rap n| < T
      · simp [h, hn]
      · simp [h]
    · intro n hn
      unfold cutTerm
      by_cases hcond : S.chamber n ∧ |S.rap n| < T
      · simp [hcond, hn]
      · simp [hcond]
  simp_rw [hcongr]
  have hterm : ∀ n0 ∈ F, Tendsto (fun T : ℝ =>
      (if S.chamber n0 ∧ |S.rap n0| < T then c n0 * S.w n0 else 0) / T) atTop (𝓝 0) := by
    intro n0 hn0
    have hev : ∀ᶠ T : ℝ in atTop,
        (if S.chamber n0 then c n0 * S.w n0 else 0) / T
          = (if S.chamber n0 ∧ |S.rap n0| < T then c n0 * S.w n0 else 0) / T := by
      filter_upwards [eventually_gt_atTop |S.rap n0|] with T hT
      by_cases hch : S.chamber n0
      · rw [if_pos hch, if_pos ⟨hch, hT⟩]
      · rw [if_neg hch, if_neg (fun h => hch h.1)]
    have h0 : Tendsto (fun T : ℝ => (if S.chamber n0 then c n0 * S.w n0 else 0) / T)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact Tendsto.congr' hev h0
  have hsum := tendsto_finsetSum F (fun n0 hn0 => hterm n0 hn0)
  have hsum0 : Tendsto (fun T : ℝ => ∑ n0 ∈ F,
      ((if S.chamber n0 ∧ |S.rap n0| < T then c n0 * S.w n0 else 0) / T)) atTop (𝓝 0) := by
    simpa using hsum
  refine Tendsto.congr (fun T => ?_) hsum0
  exact (Finset.sum_div F (fun n0 => if S.chamber n0 ∧ |S.rap n0| < T then c n0 * S.w n0 else 0) T).symm

lemma Phi_one_nonneg (T : ℝ) (hT : 0 < T) :
    0 ≤ S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) := by
  rw [S.Phi_eq_tsum_cut T]
  apply tsum_nonneg
  intro n
  unfold cutTerm
  by_cases h : S.chamber n ∧ |S.rap n| < T
  · rw [if_pos h]
    simp [S.w_nonneg_of_chamber h.1]
  · rw [if_neg h]

lemma hasAmplitude_of_isC0 {η : ℤ × ℤ → ℝ} (hη : IsBoundedTwist η) (hc0 : IsC0 η) :
    TwistedOpen.HasAmplitude S.r η 0 := by
  rw [S.hasAmplitude_iff]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have haEta := S.aEta_pos
  let d : ℝ := ε / (4 * (S.aEta + 1))
  have hd : 0 < d := by
    apply div_pos hε
    positivity
  obtain ⟨F, hF⟩ := hc0 d hd
  let ηF : ℤ × ℤ → ℝ := fun n => if n ∈ F then η n else 0
  let ηR : ℤ × ℤ → ℝ := fun n => η n - ηF n
  obtain ⟨C, hC⟩ := hη
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC ⟨0, rfl⟩)
  have hηF_bdd : IsBoundedTwist ηF := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ∈ F
    · simp only [ηF, if_pos hn]
      exact hC ⟨n, rfl⟩
    · simp only [ηF, if_neg hn, abs_zero]
      exact hC0
  have hηR_le : ∀ n, |ηR n| ≤ d := by
    intro n
    simp only [ηR, ηF]
    by_cases hn : n ∈ F
    · simp only [if_pos hn, sub_self, abs_zero]
      exact hd.le
    · simp only [if_neg hn, sub_zero]
      exact hF n hn
  have hηR_bdd : IsBoundedTwist ηR := ⟨d, by rintro _ ⟨n, rfl⟩; exact hηR_le n⟩
  have hnormR : normInf ηR ≤ d := normInf_le_of_abs_le hηR_le
  have hlin : ∀ T : ℝ, S.Phi T η = S.Phi T ηF + S.Phi T ηR := by
    intro T
    rw [← S.Phi_add hηF_bdd hηR_bdd T]
    congr 1
    funext n
    simp only [ηR, ηF]
    split_ifs <;> ring
  have hFS : Tendsto (fun T : ℝ => S.Phi T ηF / T) atTop (𝓝 0) :=
    S.phi_finite_support_tendsto_zero F (fun n => η n)
  have hEvF : ∀ᶠ T : ℝ in atTop, |S.Phi T ηF / T| < ε / 2 := by
    have h := hFS.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < ε / 2 by simpa using half_pos hε))
    simpa [Real.norm_eq_abs] using h
  have hEv1 : ∀ᶠ T : ℝ in atTop,
      |S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T - S.aEta| < 1 := by
    have h := (S.phi_one_tendsto.sub tendsto_const_nhds).abs.eventually
      (gt_mem_nhds (show |S.aEta - S.aEta| < 1 by simp))
    simpa [Real.norm_eq_abs] using h
  have hEvT : ∀ᶠ T : ℝ in atTop, 0 < T := eventually_gt_atTop 0
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp (hEvF.and (hEv1.and hEvT))
  refine ⟨T0, fun T hT => ?_⟩
  obtain ⟨hF', h1', hTpos⟩ := hT0 T hT
  rw [Real.dist_eq, sub_zero]
  have hdecomp : S.Phi T η / T = S.Phi T ηF / T + S.Phi T ηR / T := by
    rw [hlin T, add_div]
  rw [hdecomp]
  have hR : |S.Phi T ηR / T| ≤ d * (S.aEta + 1) := by
    rw [abs_div, abs_of_pos hTpos]
    have hb := S.abs_Phi_le_mul_Phi_one hηR_bdd hTpos
    have hPhi1_nonneg : 0 ≤ S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) := S.Phi_one_nonneg T hTpos
    have h1le : S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T < S.aEta + 1 := by
      have := (abs_lt.mp h1').2
      linarith
    have hPhi1_bound : S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) ≤ (S.aEta + 1) * T := by
      have := (div_lt_iff₀ hTpos).mp h1le
      linarith
    calc |S.Phi T ηR| / T
        ≤ (normInf ηR * S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ))) / T :=
          div_le_div_of_nonneg_right hb hTpos.le
      _ ≤ (d * S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ))) / T := by
          apply div_le_div_of_nonneg_right _ hTpos.le
          exact mul_le_mul_of_nonneg_right hnormR hPhi1_nonneg
      _ ≤ (d * ((S.aEta + 1) * T)) / T := by
          apply div_le_div_of_nonneg_right _ hTpos.le
          exact mul_le_mul_of_nonneg_left hPhi1_bound hd.le
      _ = d * (S.aEta + 1) := by
          field_simp [ne_of_gt hTpos]
  calc |S.Phi T ηF / T + S.Phi T ηR / T|
      ≤ |S.Phi T ηF / T| + |S.Phi T ηR / T| := abs_add_le _ _
    _ < ε / 2 + d * (S.aEta + 1) := by linarith
    _ = ε / 2 + ε / 4 := by
        congr 1
        unfold d
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < S.aEta + 1)]
    _ < ε := by linarith

lemma hasAmplitude_add_of_isC0 {ε η : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (hη : IsBoundedTwist η)
    (hc0 : IsC0 η) {L : ℝ} (hL : TwistedOpen.HasAmplitude S.r ε L) :
    TwistedOpen.HasAmplitude S.r (fun n => ε n + η n) L := by
  have h0 : TwistedOpen.HasAmplitude S.r η 0 := S.hasAmplitude_of_isC0 hη hc0
  have hadd := S.hasAmplitude_add hε hη hL h0
  simpa using hadd


/-! ## 5. Ladder-constant twists and the failure of linearity and multiplicativity -/

/-- Running mean of a bounded profile. -/
noncomputable def runMean (p : ℕ → ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, p k

/-- The index `k` of the unique shell containing a non-axis chamber point. -/
noncomputable def ladderK (n : ℤ × ℤ) (h : S.chamber n ∧ n.2 ≠ 0) : ℕ :=
  Classical.choose (show ∃ k : ℕ, n ∈ S.Ek k from (S.mem_Ek_unique h.1 h.2).exists)

lemma ladderK_mem (n : ℤ × ℤ) (h : S.chamber n ∧ n.2 ≠ 0) :
    n ∈ S.Ek (S.ladderK n h) :=
  Classical.choose_spec (show ∃ k : ℕ, n ∈ S.Ek k from (S.mem_Ek_unique h.1 h.2).exists)

lemma ladderK_eq {n : ℤ × ℤ} {k : ℕ} (h : S.chamber n ∧ n.2 ≠ 0) (hk : n ∈ S.Ek k) :
    S.ladderK n h = k :=
  (S.mem_Ek_unique h.1 h.2).unique (S.ladderK_mem n h) hk

/-- The twist which is constant on every shell `E_k` with value `p k`. -/
noncomputable def ladderTwist (p : ℕ → ℝ) (n : ℤ × ℤ) : ℝ :=
  if h : S.chamber n ∧ n.2 ≠ 0 then p (S.ladderK n h) else 0

lemma ladderTwist_of_mem_Ek {p : ℕ → ℝ} {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) :
    S.ladderTwist p n = p k := by
  have hch := S.chamber_of_Ek hn
  have hn0 := S.n0_ne_zero_of_Ek hn
  simp only [ladderTwist, dif_pos (show S.chamber n ∧ n.2 ≠ 0 from ⟨hch, hn0⟩)]
  rw [S.ladderK_eq ⟨hch, hn0⟩ hn]

lemma isBoundedTwist_ladderTwist {p : ℕ → ℝ} (hp : ∃ C : ℝ, ∀ k, |p k| ≤ C) :
    IsBoundedTwist (S.ladderTwist p) := by
  obtain ⟨C, hC⟩ := hp
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp only [ladderTwist]
  by_cases h : S.chamber n ∧ n.2 ≠ 0
  · rw [dif_pos h]
    exact hC _
  · rw [dif_neg h]
    simpa using hC0

lemma g_ladderTwist {p : ℕ → ℝ} {d : ℤ × ℤ} (hd : S.Reduced d) (k : ℕ) :
    S.g (S.ladderTwist p) d k = 2 * Z6 * p k := by
  unfold g
  have hterm : ∀ m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
      (S.ladderTwist p (scale (m : ℤ) (S.Mpow k d)) +
       S.ladderTwist p (scale (m : ℤ) (sig (S.Mpow k d)))) = (2 * p k) * (m : ℝ) ^ (-6 : ℤ) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      norm_num
    · have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have h1 : S.ladderTwist p (scale (m : ℤ) (S.Mpow k d)) = p k := by
        apply S.ladderTwist_of_mem_Ek
        exact (S.mem_Ek_iff k _).2 (Or.inl ⟨(m : ℤ), hmpos, d, hd, rfl⟩)
      have h2 : S.ladderTwist p (scale (m : ℤ) (sig (S.Mpow k d))) = p k := by
        apply S.ladderTwist_of_mem_Ek
        exact (S.mem_Ek_iff k _).2 (Or.inr ⟨(m : ℤ), hmpos, d, hd, rfl⟩)
      rw [h1, h2]
      ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  change 2 * p k * Z6 = 2 * Z6 * p k
  ring

lemma G_ladderTwist {p : ℕ → ℝ} (k : ℕ) :
    S.G (S.ladderTwist p) k = 2 * Z6 * S.W * p k := by
  unfold G
  have hstep : ∀ d : {d : ℤ × ℤ // S.Reduced d},
      S.w d.1 * S.g (S.ladderTwist p) d.1 k = (2 * Z6 * p k) * S.w d.1 := by
    intro d
    rw [S.g_ladderTwist d.2 k]
    ring
  simp_rw [hstep]
  rw [tsum_mul_left]
  simp only [W]
  ring

lemma CG_ladderTwist {p : ℕ → ℝ} (K : ℕ) :
    S.CG (S.ladderTwist p) K = (2 * Z6 * S.W) * runMean p K := by
  unfold CG runMean
  simp_rw [S.G_ladderTwist]
  rw [show (∑ k ∈ Finset.range K, 2 * Z6 * S.W * p k)
      = (2 * Z6 * S.W) * ∑ k ∈ Finset.range K, p k from by
        rw [Finset.mul_sum]]
  ring

theorem ladderTwist_tendsto_iff {p : ℕ → ℝ} (hp : ∃ C : ℝ, ∀ k, |p k| ≤ C) {L : ℝ} :
    Tendsto (fun T : ℝ => S.Phi T (S.ladderTwist p) / T) atTop (𝓝 L)
      ↔ Tendsto (runMean p) atTop (𝓝 (L / S.aEta)) := by
  have hb : IsBoundedTwist (S.ladderTwist p) := S.isBoundedTwist_ladderTwist hp
  have hcrit := S.tendsto_Phi_iff_CG hb (L := L)
  have hCG : ∀ K : ℕ, S.CG (S.ladderTwist p) K = (2 * Z6 * S.W) * runMean p K :=
    fun K => S.CG_ladderTwist K
  simp_rw [hCG] at hcrit
  rw [hcrit]
  have hZ : Z6 ≠ 0 := ne_of_gt Z6_pos
  have hW : S.W ≠ 0 := ne_of_gt S.W_pos
  have hc : (2 * Z6 * S.W) ≠ 0 := by
    have h1 := Z6_pos
    have h2 := S.W_pos
    positivity
  constructor
  · intro h
    have h' := h.const_mul (2 * Z6 * S.W)⁻¹
    have hval : (2 * Z6 * S.W)⁻¹ * (L * S.Delta) = L / S.aEta := by
      unfold aEta
      field_simp [ne_of_gt S.Delta_pos, hZ, hW]
    rw [hval] at h'
    refine h'.congr (fun K => ?_)
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · intro h
    have h' := h.const_mul (2 * Z6 * S.W)
    have hval : (2 * Z6 * S.W) * (L / S.aEta) = L * S.Delta := by
      unfold aEta
      field_simp [ne_of_gt S.Delta_pos, hZ, hW]
    rw [hval] at h'
    exact h'

/-! ### The doubling-block profile `b` and its running means -/

/-- `b_k = (-1)^{⌊log₂(k+1)⌋}` as a real profile. -/
noncomputable def bb (k : ℕ) : ℝ := (TwistedSqrt2.b k : ℝ)

/-- `a_k = (-1)^k`. -/
noncomputable def aa (k : ℕ) : ℝ := (-1 : ℝ) ^ k

/-- `d_k = (-1)^k b_k`. -/
noncomputable def dd (k : ℕ) : ℝ := aa k * bb k

/-- `p_k = 1 + (-1)^k`. -/
noncomputable def pp (k : ℕ) : ℝ := 1 + aa k

/-- `q_k = 1 + d_k`. -/
noncomputable def qq (k : ℕ) : ℝ := 1 + dd k

lemma bb_abs_le_one (k : ℕ) : |bb k| ≤ 1 := by
  unfold bb
  rcases TwistedSqrt2.b_eq_pm_one k with h | h <;> simp [h]

lemma aa_abs_le_one (k : ℕ) : |aa k| ≤ 1 := by
  unfold aa
  rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]

lemma dd_abs_le_one (k : ℕ) : |dd k| ≤ 1 := by
  unfold dd
  rw [abs_mul]
  simpa using mul_le_mul (aa_abs_le_one k) (bb_abs_le_one k) (abs_nonneg _) (by norm_num)

lemma pp_abs_le (k : ℕ) : |pp k| ≤ 2 := by
  unfold pp
  calc |1 + aa k| ≤ |1| + |aa k| := abs_add_le _ _
    _ ≤ 1 + 1 := by simpa using add_le_add_left (aa_abs_le_one k) 1
    _ = 2 := by norm_num

lemma qq_abs_le (k : ℕ) : |qq k| ≤ 2 := by
  unfold qq
  calc |1 + dd k| ≤ |1| + |dd k| := abs_add_le _ _
    _ ≤ 1 + 1 := by simpa using add_le_add_left (dd_abs_le_one k) 1
    _ = 2 := by norm_num

lemma runMean_bb_eq_mean (K : ℕ) : runMean bb K = TwistedSqrt2.mean K := by
  unfold runMean TwistedSqrt2.mean bb
  push_cast
  by_cases hK : K = 0
  · subst hK
    simp
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    field_simp [ne_of_gt hKpos]

lemma bb_block {J k : ℕ} (h1 : 2 ^ J ≤ k + 1) (h2 : k + 1 < 2 ^ (J + 1)) :
    bb k = (-1 : ℝ) ^ J := by
  unfold bb
  rw [TwistedSqrt2.b_block h1 h2]
  push_cast
  ring

lemma two_pow_even_of_pos {J : ℕ} (hJ : 1 ≤ J) : Even (2 ^ J) := by
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  exact ⟨2 ^ j, by rw [pow_succ]; ring⟩

lemma dd_on_block {J t : ℕ} (hJ : 1 ≤ J) (ht : t < 2 ^ J) :
    dd (2 ^ J - 1 + t) = - ((-1 : ℝ) ^ J * (-1 : ℝ) ^ t) := by
  have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hlo : 2 ^ J ≤ 2 ^ J - 1 + t + 1 := by omega
  have hhi : 2 ^ J - 1 + t + 1 < 2 ^ (J + 1) := by
    have h : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ]; ring
    omega
  unfold dd aa
  rw [bb_block hlo hhi, pow_add]
  have hodd : Odd (2 ^ J - 1) := by
    obtain ⟨u, hu⟩ := two_pow_even_of_pos hJ
    exact ⟨u - 1, by omega⟩
  rw [hodd.neg_one_pow]
  ring

lemma dd_blockSum_zero {J : ℕ} (hJ : 1 ≤ J) :
    ∑ t ∈ Finset.range (2 ^ J), dd (2 ^ J - 1 + t) = 0 := by
  have h1 : ∀ t ∈ Finset.range (2 ^ J),
      dd (2 ^ J - 1 + t) = - ((-1 : ℝ) ^ J * (-1 : ℝ) ^ t) := by
    intro t ht
    exact dd_on_block hJ (Finset.mem_range.mp ht)
  rw [Finset.sum_congr rfl h1]
  have h2 : (∑ t ∈ Finset.range (2 ^ J), - ((-1 : ℝ) ^ J * (-1 : ℝ) ^ t))
      = - ((-1 : ℝ) ^ J) * ∑ t ∈ Finset.range (2 ^ J), (-1 : ℝ) ^ t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    ring
  rw [h2]
  have heven : Even (2 ^ J) := two_pow_even_of_pos hJ
  rw [neg_one_geom_sum, if_pos heven, mul_zero]

lemma dd_prefix_succ (J : ℕ) :
    ∑ k ∈ Finset.range (2 ^ (J + 1) - 1), dd k
      = (∑ k ∈ Finset.range (2 ^ J - 1), dd k)
        + ∑ t ∈ Finset.range (2 ^ J), dd (2 ^ J - 1 + t) := by
  have hsplit : 2 ^ (J + 1) - 1 = (2 ^ J - 1) + 2 ^ J := by
    have h : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ]; ring
    have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    omega
  rw [hsplit, Finset.sum_range_add]

lemma dd_prefix_eq_one {J : ℕ} (hJ : 1 ≤ J) :
    ∑ k ∈ Finset.range (2 ^ J - 1), dd k = 1 := by
  induction J with
  | zero => omega
  | succ J ih =>
    rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
    · subst hJ0
      have hlog : Nat.log2 1 = 0 :=
        (Nat.log2_eq_iff (by norm_num : 1 ≠ 0)).2 ⟨by norm_num, by norm_num⟩
      simp [dd, aa, bb, TwistedSqrt2.b, hlog]
    · rw [dd_prefix_succ J, ih hJpos, dd_blockSum_zero hJpos, add_zero]

lemma dd_sum_bound (K : ℕ) : |∑ k ∈ Finset.range K, dd k| ≤ 2 := by
  by_cases hK : K = 0
  · subst hK
    simp
  · have hK1 : 1 ≤ K := by omega
    have hK0 : K + 1 ≠ 0 := by omega
    set J := Nat.log2 (K + 1) with hJdef
    obtain ⟨h1, h2⟩ := (Nat.log2_eq_iff hK0).1 hJdef
    rw [← hJdef] at h1 h2
    have hJpos : 1 ≤ J := by
      by_contra h
      have hJ0 : J = 0 := by omega
      rw [hJ0] at h2
      simp at h2
      omega
    set t := K - (2 ^ J - 1) with htdef
    have hKeq : K = (2 ^ J - 1) + t := by
      have h1' : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      omega
    have ht : t < 2 ^ J := by
      have h : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ]; ring
      omega
    rw [hKeq, Finset.sum_range_add, dd_prefix_eq_one hJpos]
    have hpart : |∑ i ∈ Finset.range t, dd (2 ^ J - 1 + i)| ≤ 1 := by
      have hcongr : ∀ i ∈ Finset.range t,
          dd (2 ^ J - 1 + i) = - ((-1 : ℝ) ^ J * (-1 : ℝ) ^ i) := by
        intro i hi
        exact dd_on_block hJpos (lt_trans (Finset.mem_range.mp hi) ht)
      rw [Finset.sum_congr rfl hcongr]
      have h2' : (∑ i ∈ Finset.range t, - ((-1 : ℝ) ^ J * (-1 : ℝ) ^ i))
          = - ((-1 : ℝ) ^ J) * ∑ i ∈ Finset.range t, (-1 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [h2', abs_mul, abs_neg]
      have hJabs : |(-1 : ℝ) ^ J| = 1 := by
        rcases neg_one_pow_eq_or ℝ J with h | h <;> simp [h]
      rw [hJabs, one_mul]
      have := norm_sum_neg_one_pow_le t
      simpa [Real.norm_eq_abs] using this
    calc |1 + ∑ i ∈ Finset.range t, dd (2 ^ J - 1 + i)|
        ≤ |1| + |∑ i ∈ Finset.range t, dd (2 ^ J - 1 + i)| := abs_add_le _ _
      _ = 1 + |∑ i ∈ Finset.range t, dd (2 ^ J - 1 + i)| := by rw [abs_one]
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num

lemma tendsto_two_pow_mul_sub_one_atTop (a b : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun m : ℕ => 2 ^ (a * m + b) - 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨M + 1, fun m hm => ?_⟩
  have hpow : m + 1 ≤ 2 ^ m := by
    simpa using Nat.lt_two_pow_self (n := m)
  have h1 : m ≤ a * m := by
    have := Nat.mul_le_mul_right m ha
    simpa using this
  have h2 : 2 ^ m ≤ 2 ^ (a * m + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : M + 1 ≤ 2 ^ (a * m + b) := le_trans (by omega) (le_trans hpow h2)
  omega

lemma runMean_bb_not_tendsto :
    ¬ ∃ M : ℝ, Tendsto (runMean bb) atTop (𝓝 M) := by
  rintro ⟨M, hM⟩
  have hEvenSeq : Tendsto (fun m : ℕ => 2 ^ (2 * m) - 1) atTop atTop :=
    tendsto_two_pow_mul_sub_one_atTop 2 0 (by norm_num)
  have hOddSeq : Tendsto (fun m : ℕ => 2 ^ (2 * m + 1) - 1) atTop atTop :=
    tendsto_two_pow_mul_sub_one_atTop 2 1 (by norm_num)
  have hEvenLim : Tendsto (fun m : ℕ => TwistedSqrt2.mean (2 ^ (2 * m) - 1)) atTop (𝓝 (-1/3)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (TwistedSqrt2.mean_pow_two_sub_one_even m hm).symm
  have hOddLim : Tendsto (fun m : ℕ => TwistedSqrt2.mean (2 ^ (2 * m + 1) - 1)) atTop (𝓝 (1/3)) := by
    have hK : Tendsto (fun m : ℕ => ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hOddSeq
    have hinv : Tendsto (fun m : ℕ => (((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hK
    have hmul : Tendsto (fun m : ℕ =>
        (2/3 : ℝ) * ((((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ))⁻¹)) atTop (𝓝 0) := by
      simpa using hinv.const_mul (2/3)
    have h := (tendsto_const_nhds (x := (1/3 : ℝ))).add hmul
    have h' : Tendsto (fun m : ℕ => (1/3 : ℝ) + (2/3 : ℝ) *
        ((((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ))⁻¹)) atTop (𝓝 (1/3)) := by
      simpa using h
    refine h'.congr (fun m => ?_)
    rw [TwistedSqrt2.mean_pow_two_sub_one_odd m]
    have hKne : ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ) ≠ 0 := by
      have h2 : 2 ≤ 2 ^ (2 * m + 1) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ 2 * m + 1 by omega)
        simpa using this
      have hpos : 0 < 2 ^ (2 * m + 1) - 1 := by omega
      exact_mod_cast (ne_of_gt hpos)
    field_simp [hKne]
  have h1 := hM.comp hEvenSeq
  have h1' : Tendsto (fun m : ℕ => TwistedSqrt2.mean (2 ^ (2 * m) - 1)) atTop (𝓝 M) := by
    refine Tendsto.congr (fun m => ?_) h1
    exact runMean_bb_eq_mean _
  have h2 := hM.comp hOddSeq
  have h2' : Tendsto (fun m : ℕ => TwistedSqrt2.mean (2 ^ (2 * m + 1) - 1)) atTop (𝓝 M) := by
    refine Tendsto.congr (fun m => ?_) h2
    exact runMean_bb_eq_mean _
  have hM1 : M = -1/3 := tendsto_nhds_unique h1' hEvenLim
  have hM2 : M = 1/3 := tendsto_nhds_unique h2' hOddLim
  linarith


lemma runMean_aa_tendsto : Tendsto (runMean aa) atTop (𝓝 0) := by
  have hbound : ∀ᶠ K : ℕ in atTop, ‖runMean aa K‖ ≤ ((K : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    unfold runMean aa
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hKpos]
    have hsum : |∑ k ∈ Finset.range K, (-1 : ℝ) ^ k| ≤ 1 := by
      have := norm_sum_neg_one_pow_le K
      simpa [Real.norm_eq_abs] using this
    calc (K : ℝ)⁻¹ * |∑ k ∈ Finset.range K, (-1 : ℝ) ^ k|
        ≤ (K : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKpos.le)
      _ = (K : ℝ)⁻¹ := by ring
  have hinv : Tendsto (fun K : ℕ => ((K : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := squeeze_zero' (Eventually.of_forall fun K => norm_nonneg _) hbound hinv
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h

lemma runMean_dd_tendsto : Tendsto (runMean dd) atTop (𝓝 0) := by
  have hbound : ∀ᶠ K : ℕ in atTop, ‖runMean dd K‖ ≤ 2 * ((K : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    unfold runMean
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hKpos]
    have hsum := dd_sum_bound K
    calc (K : ℝ)⁻¹ * |∑ k ∈ Finset.range K, dd k|
        ≤ (K : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKpos.le)
      _ = 2 * (K : ℝ)⁻¹ := by ring
  have hinv : Tendsto (fun K : ℕ => 2 * ((K : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
  have h := squeeze_zero' (Eventually.of_forall fun K => norm_nonneg _) hbound hinv
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h

lemma runMean_pp_tendsto : Tendsto (runMean pp) atTop (𝓝 1) := by
  have heq : (fun K : ℕ => 1 + runMean aa K) =ᶠ[atTop] runMean pp := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    unfold runMean pp aa
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [ne_of_gt hKpos]
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add runMean_aa_tendsto
  have h' : Tendsto (fun K : ℕ => 1 + runMean aa K) atTop (𝓝 1) := by simpa using h
  exact Tendsto.congr' heq h'

lemma runMean_qq_tendsto : Tendsto (runMean qq) atTop (𝓝 1) := by
  have heq : (fun K : ℕ => 1 + runMean dd K) =ᶠ[atTop] runMean qq := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    unfold runMean qq dd
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [ne_of_gt hKpos]
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add runMean_dd_tendsto
  have h' : Tendsto (fun K : ℕ => 1 + runMean dd K) atTop (𝓝 1) := by simpa using h
  exact Tendsto.congr' heq h'

lemma pp_mul_qq_abs_le (k : ℕ) : |pp k * qq k| ≤ 4 := by
  rw [abs_mul]
  calc |pp k| * |qq k| ≤ 2 * 2 := by
        exact mul_le_mul (pp_abs_le k) (qq_abs_le k) (abs_nonneg _) (by norm_num)
    _ = 4 := by norm_num

lemma pp_mul_qq_eq (k : ℕ) : pp k * qq k = 1 + aa k + dd k + bb k := by
  unfold pp qq dd
  have haa2 : aa k * aa k = 1 := by
    unfold aa
    rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]
  calc (1 + aa k) * (1 + aa k * bb k)
      = 1 + aa k + aa k * bb k + (aa k * aa k) * bb k := by ring
    _ = 1 + aa k + aa k * bb k + bb k := by rw [haa2]; ring

lemma runMean_pp_mul_qq (K : ℕ) (hK : 1 ≤ K) :
    runMean (fun k => pp k * qq k) K
      = 1 + runMean aa K + runMean dd K + runMean bb K := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  unfold runMean
  simp_rw [pp_mul_qq_eq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [ne_of_gt hKpos]

lemma runMean_pp_mul_qq_not_tendsto :
    ¬ ∃ M : ℝ, Tendsto (runMean (fun k => pp k * qq k)) atTop (𝓝 M) := by
  rintro ⟨M, hM⟩
  have heq : ∀ᶠ K : ℕ in atTop,
      runMean (fun k => pp k * qq k) K - 1 - runMean aa K - runMean dd K = runMean bb K := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    rw [runMean_pp_mul_qq K hK]
    ring
  have hA : Tendsto (fun K : ℕ => runMean (fun k => pp k * qq k) K - 1) atTop
      (𝓝 (M - 1)) := by
    simpa using hM.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hB : Tendsto (fun K : ℕ =>
      runMean (fun k => pp k * qq k) K - 1 - runMean aa K) atTop (𝓝 (M - 1 - 0)) :=
    hA.sub runMean_aa_tendsto
  have hC : Tendsto (fun K : ℕ =>
      runMean (fun k => pp k * qq k) K - 1 - runMean aa K - runMean dd K) atTop
      (𝓝 ((M - 1 - 0) - 0)) := hB.sub runMean_dd_tendsto
  have h1 : Tendsto (fun K : ℕ =>
      runMean (fun k => pp k * qq k) K - 1 - runMean aa K - runMean dd K) atTop
      (𝓝 (M - 1)) := by simpa using hC
  have h2 : Tendsto (runMean bb) atTop (𝓝 (M - 1)) := Tendsto.congr' heq h1
  exact runMean_bb_not_tendsto ⟨M - 1, h2⟩

lemma bb_bounded : ∃ C : ℝ, ∀ k, |bb k| ≤ C := ⟨1, bb_abs_le_one⟩
lemma pp_bounded : ∃ C : ℝ, ∀ k, |pp k| ≤ C := ⟨2, pp_abs_le⟩
lemma qq_bounded : ∃ C : ℝ, ∀ k, |qq k| ≤ C := ⟨2, qq_abs_le⟩
lemma pp_mul_qq_bounded : ∃ C : ℝ, ∀ k, |pp k * qq k| ≤ C := ⟨4, pp_mul_qq_abs_le⟩

lemma exists_bounded_not_mem_S :
    ∃ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε ∧ ε ∉ TwistedOpen.S S.r := by
  refine ⟨S.ladderTwist bb, S.isBoundedTwist_ladderTwist bb_bounded, ?_⟩
  intro hmem
  rw [S.mem_S_iff] at hmem
  obtain ⟨L, hL⟩ := hmem
  have hiff := (S.ladderTwist_tendsto_iff bb_bounded (L := L)).mp hL
  exact runMean_bb_not_tendsto ⟨L / S.aEta, hiff⟩

lemma ladderTwist_mul {p q : ℕ → ℝ} (n : ℤ × ℤ) :
    S.ladderTwist p n * S.ladderTwist q n = S.ladderTwist (fun k => p k * q k) n := by
  unfold ladderTwist
  by_cases h : S.chamber n ∧ n.2 ≠ 0
  · simp [h]
  · simp [h]

theorem not_algebra_twists :
    ∃ ε η : ℤ × ℤ → ℝ, IsBoundedTwist ε ∧ IsBoundedTwist η ∧
      ε ∈ TwistedOpen.S S.r ∧ η ∈ TwistedOpen.S S.r ∧
      (fun n => ε n * η n) ∉ TwistedOpen.S S.r := by
  refine ⟨S.ladderTwist pp, S.ladderTwist qq,
    S.isBoundedTwist_ladderTwist pp_bounded, S.isBoundedTwist_ladderTwist qq_bounded, ?_, ?_, ?_⟩
  · rw [S.mem_S_iff]
    refine ⟨S.aEta, ?_⟩
    exact (S.ladderTwist_tendsto_iff pp_bounded (L := S.aEta)).mpr (by
      rw [div_self (ne_of_gt S.aEta_pos)]
      exact runMean_pp_tendsto)
  · rw [S.mem_S_iff]
    refine ⟨S.aEta, ?_⟩
    exact (S.ladderTwist_tendsto_iff qq_bounded (L := S.aEta)).mpr (by
      rw [div_self (ne_of_gt S.aEta_pos)]
      exact runMean_qq_tendsto)
  · intro hmem
    rw [S.mem_S_iff] at hmem
    obtain ⟨N, hN⟩ := hmem
    have hprod : (fun n => S.ladderTwist pp n * S.ladderTwist qq n)
        = S.ladderTwist (fun k => pp k * qq k) := by
      funext n
      exact S.ladderTwist_mul n
    rw [hprod] at hN
    have hiff := (S.ladderTwist_tendsto_iff pp_mul_qq_bounded (L := N)).mp hN
    exact runMean_pp_mul_qq_not_tendsto ⟨N / S.aEta, hiff⟩


/-! ## 6. `S ∩ ℓ^∞` as a closed linear subspace of `ℓ^∞(ℤ²)`, meagreness -/

/-- The concrete model of `ℓ^∞(ℤ²)`: bounded continuous (hence arbitrary bounded)
functions `ℤ² → ℝ` in the sup norm. -/
abbrev BCF := BoundedContinuousFunction (ℤ × ℤ) ℝ

/-- The bounded function `g` as an element of `ℓ^∞(ℤ²)`. -/
noncomputable def bcfOf (g : ℤ × ℤ → ℝ) {C : ℝ} (hg : ∀ n, |g n| ≤ C) : BCF :=
  BoundedContinuousFunction.ofNormedAddCommGroup g continuous_of_discreteTopology C
    (fun n => by rw [Real.norm_eq_abs]; exact hg n)

@[simp] lemma bcfOf_coe (g : ℤ × ℤ → ℝ) {C : ℝ} (hg : ∀ n, |g n| ≤ C) :
    (⇑(bcfOf g hg) : ℤ × ℤ → ℝ) = g := rfl

lemma isBoundedTwist_coe (f : BCF) : IsBoundedTwist (⇑f) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h := f.norm_coe_le_norm n
  rwa [Real.norm_eq_abs] at h

lemma normInf_coe_le (f : BCF) : normInf (⇑f) ≤ ‖f‖ :=
  normInf_le_of_abs_le (fun n => by
    have h := f.norm_coe_le_norm n
    rwa [Real.norm_eq_abs] at h)

lemma G_sub {ε η : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (hη : IsBoundedTwist η) (k : ℕ) :
    S.G (fun n => ε n - η n) k = S.G ε k - S.G η k := by
  unfold G
  rw [← (S.summable_G_term hε k).tsum_sub (S.summable_G_term hη k)]
  apply tsum_congr
  intro d
  rw [← mul_sub]
  congr 1
  unfold g
  rw [← (S.summable_g_term hε d.1 k).tsum_sub (S.summable_g_term hη d.1 k)]
  apply tsum_congr
  intro m
  ring

lemma CG_sub {ε η : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (hη : IsBoundedTwist η) (K : ℕ) :
    S.CG (fun n => ε n - η n) K = S.CG ε K - S.CG η K := by
  unfold CG
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [S.G_sub hε hη k]

lemma BCF_CG_sub_le (f g : BCF) (K : ℕ) :
    |S.CG (⇑f) K - S.CG (⇑g) K| ≤ (2 * Z6 * S.W) * ‖f - g‖ := by
  have hb : IsBoundedTwist (fun n => f n - g n) :=
    isBoundedTwist_sub (isBoundedTwist_coe f) (isBoundedTwist_coe g)
  have heq : S.CG (⇑f) K - S.CG (⇑g) K = S.CG (fun n => f n - g n) K := by
    rw [S.CG_sub (isBoundedTwist_coe f) (isBoundedTwist_coe g) K]
  rw [heq]
  have h1 := S.CG_bound hb K
  have hnorm : normInf (fun n => f n - g n) ≤ ‖f - g‖ := by
    apply normInf_le_of_abs_le
    intro n
    have h2 := (f - g).norm_coe_le_norm n
    rw [Real.norm_eq_abs] at h2
    simpa using h2
  calc |S.CG (fun n => f n - g n) K|
      ≤ normInf (fun n => f n - g n) * (2 * Z6 * S.W) := h1
    _ ≤ ‖f - g‖ * (2 * Z6 * S.W) := by
        exact mul_le_mul_of_nonneg_right hnorm (by
          have h1 := Z6_pos; have h2 := S.W_pos; positivity)
    _ = (2 * Z6 * S.W) * ‖f - g‖ := by ring

/-- `S ∩ ℓ^∞(ℤ²)` inside `ℓ^∞(ℤ²)`. -/
def bddS : Set BCF := {f | (⇑f) ∈ TwistedOpen.S S.r}

lemma bddS_zero : (0 : BCF) ∈ bddS S := by
  unfold bddS
  simp only [Set.mem_setOf_eq]
  have hcoe : (⇑(0 : BCF) : ℤ × ℤ → ℝ) = fun _ => 0 := by
    funext n; simp
  rw [hcoe, S.mem_S_iff]
  refine ⟨0, ?_⟩
  have h := S.hasAmplitude_zero
  rw [S.hasAmplitude_iff] at h
  exact h

lemma bddS_add {f g : BCF} (hf : f ∈ bddS S) (hg : g ∈ bddS S) : f + g ∈ bddS S := by
  unfold bddS at *
  simp only [Set.mem_setOf_eq] at hf hg ⊢
  rw [S.mem_S_iff] at hf hg ⊢
  obtain ⟨L, hL⟩ := hf
  obtain ⟨M, hM⟩ := hg
  refine ⟨L + M, ?_⟩
  have hcoe : (⇑(f + g) : ℤ × ℤ → ℝ) = fun n => f n + g n := by
    funext n; simp
  rw [hcoe]
  have hadd := S.hasAmplitude_add (isBoundedTwist_coe f) (isBoundedTwist_coe g)
    ((S.hasAmplitude_iff _ _).mpr hL) ((S.hasAmplitude_iff _ _).mpr hM)
  rw [S.hasAmplitude_iff] at hadd
  exact hadd

lemma bddS_smul (c : ℝ) {f : BCF} (hf : f ∈ bddS S) : c • f ∈ bddS S := by
  unfold bddS at *
  simp only [Set.mem_setOf_eq] at hf ⊢
  rw [S.mem_S_iff] at hf ⊢
  obtain ⟨L, hL⟩ := hf
  refine ⟨c * L, ?_⟩
  have hcoe : (⇑(c • f) : ℤ × ℤ → ℝ) = fun n => c * f n := by
    funext n; simp
  rw [hcoe]
  have hsm := S.hasAmplitude_smul c (isBoundedTwist_coe f) ((S.hasAmplitude_iff _ _).mpr hL)
  rw [S.hasAmplitude_iff] at hsm
  exact hsm

/-- `S ∩ ℓ^∞(ℤ²)` as a real submodule of `ℓ^∞(ℤ²)`. -/
noncomputable def bddSSubmodule : Submodule ℝ BCF where
  carrier := bddS S
  zero_mem' := S.bddS_zero
  add_mem' := fun hf hg => S.bddS_add hf hg
  smul_mem' := fun c f hf => S.bddS_smul c hf

lemma bddS_isClosed : IsClosed (bddS S) := by
  rw [← isOpen_compl_iff]
  rw [Metric.isOpen_iff]
  intro f hf
  have hfS : ¬ ((⇑f) ∈ TwistedOpen.S S.r) := hf
  have hnconv : ¬ ∃ M : ℝ, Tendsto (fun K : ℕ => S.CG (⇑f) K) atTop (𝓝 M) := by
    rintro ⟨M, hM⟩
    apply hfS
    rw [S.mem_S_iff]
    refine ⟨M / S.Delta, ?_⟩
    have hcrit := (S.tendsto_Phi_iff_CG (isBoundedTwist_coe f) (L := M / S.Delta)).mpr ?_
    · exact hcrit
    · have hval : (M / S.Delta) * S.Delta = M := by
        field_simp [ne_of_gt S.Delta_pos]
      rw [hval]
      exact hM
  have hnc : ¬ CauchySeq (fun K : ℕ => S.CG (⇑f) K) := by
    intro hc
    obtain ⟨M, hM⟩ := cauchySeq_tendsto_of_complete hc
    exact hnconv ⟨M, hM⟩
  rw [Metric.cauchySeq_iff] at hnc
  push_neg at hnc
  obtain ⟨ε, hεpos, hfreq⟩ := hnc
  let C : ℝ := 2 * Z6 * S.W
  have hCpos : 0 < C := by
    have h1 := Z6_pos
    have h2 := S.W_pos
    positivity
  refine ⟨ε / (4 * (C + 1)), by positivity, fun g hg => ?_⟩
  have hgdist : ‖f - g‖ < ε / (4 * (C + 1)) := by
    rw [Metric.mem_ball, dist_eq_norm] at hg
    simpa [norm_sub_rev] using hg
  have hgS : ¬ ((⇑g) ∈ TwistedOpen.S S.r) := by
    intro hgmem
    rw [S.mem_S_iff] at hgmem
    obtain ⟨M, hM⟩ := hgmem
    have hMg : Tendsto (fun K : ℕ => S.CG (⇑g) K) atTop (𝓝 (M * S.Delta)) :=
      (S.tendsto_Phi_iff_CG (isBoundedTwist_coe g) (L := M)).mp hM
    have hcau : CauchySeq (fun K : ℕ => S.CG (⇑g) K) := hMg.cauchySeq
    rw [Metric.cauchySeq_iff] at hcau
    obtain ⟨N0, hN0⟩ := hcau (ε / 2) (half_pos hεpos)
    obtain ⟨m, hm, n, hn, hmn⟩ := hfreq N0
    have hmn' : ε ≤ |S.CG (⇑f) m - S.CG (⇑f) n| := by
      simpa [Real.dist_eq] using hmn
    have hgmn : |S.CG (⇑g) m - S.CG (⇑g) n| < ε / 2 := by
      have := hN0 m hm n hn
      simpa [Real.dist_eq] using this
    have hfm : |S.CG (⇑f) m - S.CG (⇑g) m| ≤ C * ‖f - g‖ := by
      have := S.BCF_CG_sub_le f g m
      simpa [C, mul_comm] using this
    have hfn : |S.CG (⇑f) n - S.CG (⇑g) n| ≤ C * ‖f - g‖ := by
      have := S.BCF_CG_sub_le f g n
      simpa [C, mul_comm] using this
    have hCδ : C * ‖f - g‖ < ε / 4 := by
      have hlt : ‖f - g‖ < ε / (4 * (C + 1)) := hgdist
      have h1 : C * ‖f - g‖ < C * (ε / (4 * (C + 1))) :=
        mul_lt_mul_of_pos_left hlt hCpos
      have h2 : C * (ε / (4 * (C + 1))) < ε / 4 := by
        have hpos : (0 : ℝ) < 4 * (C + 1) := by positivity
        rw [show C * (ε / (4 * (C + 1))) = (C * ε) / (4 * (C + 1)) by ring,
          div_lt_iff₀ hpos]
        nlinarith [mul_pos hεpos hCpos]
      linarith
    have hbound : |S.CG (⇑f) m - S.CG (⇑f) n|
        ≤ |S.CG (⇑f) m - S.CG (⇑g) m| + |S.CG (⇑f) n - S.CG (⇑g) n|
          + |S.CG (⇑g) m - S.CG (⇑g) n| := by
      have h1 : S.CG (⇑f) m - S.CG (⇑f) n
          = (S.CG (⇑f) m - S.CG (⇑g) m) + (S.CG (⇑g) m - S.CG (⇑g) n)
            - (S.CG (⇑f) n - S.CG (⇑g) n) := by ring
      rw [h1]
      calc |(S.CG (⇑f) m - S.CG (⇑g) m) + (S.CG (⇑g) m - S.CG (⇑g) n)
              - (S.CG (⇑f) n - S.CG (⇑g) n)|
          ≤ |(S.CG (⇑f) m - S.CG (⇑g) m) + (S.CG (⇑g) m - S.CG (⇑g) n)|
            + |S.CG (⇑f) n - S.CG (⇑g) n| := abs_sub _ _
        _ ≤ |S.CG (⇑f) m - S.CG (⇑g) m| + |S.CG (⇑g) m - S.CG (⇑g) n|
            + |S.CG (⇑f) n - S.CG (⇑g) n| := by
            have := abs_add_le (S.CG (⇑f) m - S.CG (⇑g) m) (S.CG (⇑g) m - S.CG (⇑g) n)
            linarith [abs_nonneg (S.CG (⇑f) n - S.CG (⇑g) n)]
        _ = |S.CG (⇑f) m - S.CG (⇑g) m| + |S.CG (⇑f) n - S.CG (⇑g) n|
            + |S.CG (⇑g) m - S.CG (⇑g) n| := by ring
    linarith
  exact hgS

lemma bddS_proper : ∃ f : BCF, f ∉ bddS S := by
  obtain ⟨ε, hεbdd, hεnot⟩ := S.exists_bounded_not_mem_S
  obtain ⟨C, hC⟩ := hεbdd
  have hC' : ∀ n, |ε n| ≤ C := fun n => hC ⟨n, rfl⟩
  refine ⟨bcfOf ε hC', ?_⟩
  unfold bddS
  simp only [Set.mem_setOf_eq, bcfOf_coe]
  exact hεnot

lemma bddS_interior_empty : interior (bddS S) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx_mem : x ∈ bddS S := interior_subset hx
  obtain ⟨ε, hεpos, hball⟩ := (Metric.isOpen_iff.mp isOpen_interior) x hx
  obtain ⟨y, hy⟩ := S.bddS_proper
  have hne : y - x ≠ 0 := by
    intro h
    apply hy
    have : y = x := sub_eq_zero.mp h
    rwa [this]
  have hnormpos : 0 < ‖y - x‖ := norm_pos_iff.mpr hne
  let t : ℝ := ε / (2 * ‖y - x‖)
  have htpos : 0 < t := by
    apply div_pos hεpos
    positivity
  have htnorm : ‖t • (y - x)‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    calc t * ‖y - x‖ = ε / 2 := by
          unfold t
          field_simp [ne_of_gt hnormpos]
      _ < ε := by linarith
  have hz_ball : x + t • (y - x) ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : x + t • (y - x) - x = t • (y - x) := by abel
    rw [h1]
    exact htnorm
  have hz_mem : x + t • (y - x) ∈ bddS S := interior_subset (hball hz_ball)
  have hsub : x + t • (y - x) - x ∈ bddSSubmodule S :=
    (bddSSubmodule S).sub_mem hz_mem hx_mem
  have hsmul : t⁻¹ • (x + t • (y - x) - x) ∈ bddSSubmodule S :=
    (bddSSubmodule S).smul_mem t⁻¹ hsub
  have hfinal : x + t⁻¹ • (x + t • (y - x) - x) ∈ bddS S :=
    (bddSSubmodule S).add_mem hx_mem hsmul
  have hy_eq : y = x + t⁻¹ • (x + t • (y - x) - x) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt htpos), one_smul]
    abel
  exact hy (by rw [hy_eq]; exact hfinal)

lemma bddS_isMeagre : IsMeagre (bddS S) := by
  have hnd : IsNowhereDense (bddS S) :=
    (S.bddS_isClosed).isNowhereDense_iff.mpr S.bddS_interior_empty
  exact hnd.isMeagre


lemma isBoundedTwist_of_isC0 {η : ℤ × ℤ → ℝ} (hc0 : IsC0 η) : IsBoundedTwist η := by
  obtain ⟨F, hF⟩ := hc0 1 zero_lt_one
  refine ⟨max 1 (∑ n ∈ F, |η n|), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ∈ F
  · have hle : |η n| ≤ ∑ m ∈ F, |η m| :=
      Finset.single_le_sum (fun m _ => abs_nonneg (η m)) hn
    exact le_trans hle (le_max_right _ _)
  · exact le_trans (hF n hn) (le_max_left _ _)

lemma hasAmplitude_unique {ε : ℤ × ℤ → ℝ} {L M : ℝ}
    (hL : TwistedOpen.HasAmplitude S.r ε L) (hM : TwistedOpen.HasAmplitude S.r ε M) : L = M := by
  rw [S.hasAmplitude_iff] at hL hM
  exact tendsto_nhds_unique hL hM

/-- **Theorem 5.1 (`thm:S`)** of `twisted-open.tex`, for the arithmetic setup
`r = √D`, `D > 1` non-square, `u² − D v² = 1`, `u, v > 0`. -/
theorem thm_S :
    -- (1) `S ∩ ℓ^∞(ℤ²)` is a closed linear subspace of `ℓ^∞(ℤ²)`
    (0 : BCF) ∈ bddS S ∧
    IsClosed (bddS S) ∧
    (∀ f ∈ bddS S, ∀ g ∈ bddS S, f + g ∈ bddS S) ∧
    (∀ c : ℝ, ∀ f ∈ bddS S, c • f ∈ bddS S) ∧
    -- (2) stable under `c_0`-perturbation (with the same amplitude)
    (∀ ε η : ℤ × ℤ → ℝ, IsBoundedTwist ε → IsC0 η →
      ∀ L : ℝ, TwistedOpen.HasAmplitude S.r ε L →
        TwistedOpen.HasAmplitude S.r (fun n => ε n + η n) L) ∧
    -- (3) `a_η / a_η` is a positive norm-one functional
    TwistedOpen.HasAmplitude S.r (fun _ : ℤ × ℤ => (1 : ℝ)) S.aEta ∧
    0 < S.aEta ∧
    (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε → ∀ L : ℝ,
      TwistedOpen.HasAmplitude S.r ε L → (∀ n, 0 ≤ ε n) → 0 ≤ L) ∧
    (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε → ∀ L : ℝ,
      TwistedOpen.HasAmplitude S.r ε L → |L| ≤ S.aEta * normInf ε) ∧
    -- (4) `S ≠ ℓ^∞`, so `S` is meager and its complement comeager
    (∃ f : BCF, f ∉ bddS S) ∧
    (∃ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε ∧ ε ∉ TwistedOpen.S S.r) ∧
    IsMeagre (bddS S) ∧
    -- (5) `S` is not an algebra
    (∃ ε η : ℤ × ℤ → ℝ, IsBoundedTwist ε ∧ IsBoundedTwist η ∧
      ε ∈ TwistedOpen.S S.r ∧ η ∈ TwistedOpen.S S.r ∧
      (fun n => ε n * η n) ∉ TwistedOpen.S S.r) := by
  refine ⟨S.bddS_zero, S.bddS_isClosed, fun f hf g hg => S.bddS_add hf hg,
    fun c f hf => S.bddS_smul c hf, ?_, ?_, S.aEta_pos, ?_, ?_,
    S.bddS_proper, S.exists_bounded_not_mem_S, S.bddS_isMeagre, S.not_algebra_twists⟩
  · intro ε η hε hc0 L hL
    exact S.hasAmplitude_add_of_isC0 hε (isBoundedTwist_of_isC0 hc0) hc0 hL
  · exact (S.hasAmplitude_iff _ _).mpr S.phi_one_tendsto
  · intro ε hε L hL hnn
    exact S.amplitude_nonneg hε hnn hL
  · intro ε hε L hL
    simpa [mul_comm] using S.abs_amplitude_le hε hL

end Setup
end TwistedOpen3

set_option pp.fullNames true
#print axioms TwistedOpen3.Setup.thm_S
#print axioms TwistedOpen3.Setup.tendsto_Phi_iff_CG
#print axioms TwistedOpen3.Setup.abs_Phi_sub_axis_sub_sum_le
#print axioms TwistedOpen3.Setup.hasAmplitude_add_of_isC0
#print axioms TwistedOpen3.Setup.hasAmplitude_unique
#print axioms TwistedOpen3.Setup.bddS_isClosed
#print axioms TwistedOpen3.Setup.bddS_isMeagre
#print axioms TwistedOpen3.Setup.exists_bounded_not_mem_S
#print axioms TwistedOpen3.Setup.not_algebra_twists

namespace TwistedOpen53

noncomputable def seqNormInf (x : ℕ → ℝ) : ℝ := sSup (Set.range fun n => |x n|)

def IsBoundedSeq (x : ℕ → ℝ) : Prop := BddAbove (Set.range fun n => |x n|)

lemma abs_le_seqNormInf {x : ℕ → ℝ} (hx : IsBoundedSeq x) (n : ℕ) : |x n| ≤ seqNormInf x :=
  le_csSup hx ⟨n, rfl⟩

lemma seqNormInf_nonneg {x : ℕ → ℝ} (hx : IsBoundedSeq x) : 0 ≤ seqNormInf x :=
  le_trans (abs_nonneg (x 0)) (abs_le_seqNormInf hx 0)

noncomputable def ultraLimAux (U : Ultrafilter ℕ) (x : ℕ → ℝ) (C : ℝ)
    (hx : ∀ n, |x n| ≤ C) : ℝ :=
  let K := Set.Icc (-C) C
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let y : ℕ → K := fun n => ⟨x n, abs_le.mp (hx n)⟩
  (((Ultrafilter.map y U).lim : K) : ℝ)

noncomputable def ultraLim (U : Ultrafilter ℕ) (x : ℕ → ℝ) (hx : IsBoundedSeq x) : ℝ :=
  ultraLimAux U x (seqNormInf x) (abs_le_seqNormInf hx)

lemma ultraLimAux_tendsto (U : Ultrafilter ℕ) (x : ℕ → ℝ) (C : ℝ)
    (hx : ∀ n, |x n| ≤ C) :
    Tendsto x U (𝓝 (ultraLimAux U x C hx)) := by
  let K := Set.Icc (-C) C
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let y : ℕ → K := fun n => ⟨x n, abs_le.mp (hx n)⟩
  have hylim : Tendsto y U (𝓝 ((Ultrafilter.map y U).lim)) := by
    have h := Ultrafilter.le_nhds_lim (Ultrafilter.map y U)
    rw [Ultrafilter.coe_map] at h
    exact h
  have hval : Tendsto (fun n => ((y n : K) : ℝ)) U
      (𝓝 (((Ultrafilter.map y U).lim : K) : ℝ)) :=
    (continuous_subtype_val.tendsto _).comp hylim
  simpa [ultraLimAux, y, K] using hval

lemma ultraLim_tendsto (U : Ultrafilter ℕ) (x : ℕ → ℝ) (hx : IsBoundedSeq x) :
    Tendsto x U (𝓝 (ultraLim U x hx)) :=
  ultraLimAux_tendsto U x (seqNormInf x) (abs_le_seqNormInf hx)

lemma ultraLim_add (U : Ultrafilter ℕ) {x y : ℕ → ℝ}
    (hx : IsBoundedSeq x) (hy : IsBoundedSeq y)
    (hxy : IsBoundedSeq (fun n => x n + y n)) :
    ultraLim U (fun n => x n + y n) hxy = ultraLim U x hx + ultraLim U y hy := by
  have h1 := ultraLim_tendsto U x hx
  have h2 := ultraLim_tendsto U y hy
  have h3 := ultraLim_tendsto U (fun n => x n + y n) hxy
  exact tendsto_nhds_unique h3 (h1.add h2)

lemma ultraLim_smul (U : Ultrafilter ℕ) (c : ℝ) {x : ℕ → ℝ}
    (hx : IsBoundedSeq x) (hcx : IsBoundedSeq (fun n => c * x n)) :
    ultraLim U (fun n => c * x n) hcx = c * ultraLim U x hx := by
  have h1 := ultraLim_tendsto U x hx
  have h2 := ultraLim_tendsto U (fun n => c * x n) hcx
  exact tendsto_nhds_unique h2 (h1.const_mul c)

lemma ultraLim_nonneg (U : Ultrafilter ℕ) {x : ℕ → ℝ}
    (hx : IsBoundedSeq x) (hnn : ∀ n, 0 ≤ x n) : 0 ≤ ultraLim U x hx := by
  have h1 := ultraLim_tendsto U x hx
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h1 (Eventually.of_forall hnn)

lemma ultraLim_le_const (U : Ultrafilter ℕ) {x : ℕ → ℝ}
    (hx : IsBoundedSeq x) {M : ℝ} (hM : ∀ n, x n ≤ M) : ultraLim U x hx ≤ M := by
  have h1 := ultraLim_tendsto U x hx
  exact le_of_tendsto_of_tendsto h1 tendsto_const_nhds (Eventually.of_forall hM)

lemma const_le_ultraLim (U : Ultrafilter ℕ) {x : ℕ → ℝ}
    (hx : IsBoundedSeq x) {M : ℝ} (hM : ∀ n, M ≤ x n) : M ≤ ultraLim U x hx := by
  have h1 := ultraLim_tendsto U x hx
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h1 (Eventually.of_forall hM)

lemma isBoundedSeq_of_abs_le {x : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |x n| ≤ C) :
    IsBoundedSeq x :=
  ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩

lemma isBoundedSeq_of_eventually_abs_le {x : ℕ → ℝ} {C : ℝ}
    (hC : ∀ᶠ n in atTop, |x n| ≤ C) : IsBoundedSeq x := by
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  refine ⟨max C (∑ n ∈ Finset.range N, |x n|), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · refine le_trans ?_ (le_max_right _ _)
    exact Finset.single_le_sum (fun m _ => abs_nonneg (x m)) (Finset.mem_range.mpr hn)
  · have hn' : N ≤ n := le_of_not_gt hn
    exact le_max_of_le_left (hN n hn')

lemma isBoundedSeq_of_tendsto {x : ℕ → ℝ} {L : ℝ}
    (h : Tendsto x atTop (𝓝 L)) : IsBoundedSeq x := by
  have hev : ∀ᶠ n in atTop, |x n| ≤ |L| + 1 := by
    have hball := Metric.tendsto_atTop.mp h 1 one_pos
    obtain ⟨N, hN⟩ := hball
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd : |x n - L| < 1 := by
      simpa [Real.dist_eq] using hN n hn
    have := abs_sub_abs_le_abs_sub (x n) L
    linarith
  exact isBoundedSeq_of_eventually_abs_le hev

lemma ultraLim_of_tendsto (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) {x : ℕ → ℝ} {L : ℝ}
    (hxlim : Tendsto x atTop (𝓝 L)) (hx : IsBoundedSeq x) :
    ultraLim U x hx = L := by
  have hUat : (U : Filter ℕ) ≤ atTop := by
    rwa [← Nat.cofinite_eq_atTop]
  have hmap : Filter.map x (U : Filter ℕ) ≤ 𝓝 L :=
    (Filter.map_mono hUat).trans hxlim
  exact tendsto_nhds_unique (ultraLim_tendsto U x hx) hmap

lemma ultraLim_const (U : Ultrafilter ℕ) (c : ℝ) :
    ultraLim U (fun _ : ℕ => c) (isBoundedSeq_of_abs_le (C := |c|) (fun _ => by simp)) = c := by
  exact tendsto_nhds_unique (ultraLim_tendsto U (fun _ : ℕ => c) _) tendsto_const_nhds

lemma ultraLim_abs_le (U : Ultrafilter ℕ) {x : ℕ → ℝ}
    (hx : IsBoundedSeq x) {C : ℝ} (hC : ∀ n, |x n| ≤ C) :
    |ultraLim U x hx| ≤ C := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact const_le_ultraLim U hx (fun n => (abs_le.mp (hC n)).1)
  · exact ultraLim_le_const U hx (fun n => (abs_le.mp (hC n)).2)

lemma IsBoundedSeq.add {x y : ℕ → ℝ} (hx : IsBoundedSeq x) (hy : IsBoundedSeq y) :
    IsBoundedSeq (fun n => x n + y n) := by
  refine ⟨seqNormInf x + seqNormInf y, ?_⟩
  rintro _ ⟨n, rfl⟩
  calc |x n + y n| ≤ |x n| + |y n| := abs_add_le _ _
    _ ≤ seqNormInf x + seqNormInf y := add_le_add (abs_le_seqNormInf hx n) (abs_le_seqNormInf hy n)

lemma IsBoundedSeq.neg {x : ℕ → ℝ} (hx : IsBoundedSeq x) :
    IsBoundedSeq (fun n => -x n) := by
  refine ⟨seqNormInf x, ?_⟩
  rintro _ ⟨n, rfl⟩
  simpa using abs_le_seqNormInf hx n

lemma IsBoundedSeq.sub {x y : ℕ → ℝ} (hx : IsBoundedSeq x) (hy : IsBoundedSeq y) :
    IsBoundedSeq (fun n => x n - y n) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

lemma IsBoundedSeq.smul (c : ℝ) {x : ℕ → ℝ} (hx : IsBoundedSeq x) :
    IsBoundedSeq (fun n => c * x n) := by
  refine ⟨|c| * seqNormInf x, ?_⟩
  rintro _ ⟨n, rfl⟩
  change |c * x n| ≤ |c| * seqNormInf x
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le_seqNormInf hx n) (abs_nonneg c)

lemma ultraLim_sub (U : Ultrafilter ℕ) {x y : ℕ → ℝ}
    (hx : IsBoundedSeq x) (hy : IsBoundedSeq y) :
    ultraLim U (fun n => x n - y n) (hx.sub hy) = ultraLim U x hx - ultraLim U y hy := by
  have h1 := ultraLim_tendsto U x hx
  have h2 := ultraLim_tendsto U y hy
  have h3 := ultraLim_tendsto U (fun n => x n - y n) (hx.sub hy)
  exact tendsto_nhds_unique h3 (h1.sub h2)

lemma ultraLim_congr_eventually (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) {x y : ℕ → ℝ}
    (hx : IsBoundedSeq x) (hy : IsBoundedSeq y)
    (h : ∀ᶠ n in atTop, x n = y n) :
    ultraLim U x hx = ultraLim U y hy := by
  have hsubEq : (fun n => x n - y n) =ᶠ[atTop] (fun _ : ℕ => (0 : ℝ)) := by
    filter_upwards [h] with n hn
    simp [hn]
  have hlim0 : Tendsto (fun n => x n - y n) atTop (𝓝 0) :=
    Filter.Tendsto.congr' hsubEq.symm tendsto_const_nhds
  have hUat : (U : Filter ℕ) ≤ atTop := by
    rwa [← Nat.cofinite_eq_atTop]
  have hm := (Filter.map_mono hUat).trans hlim0
  have hzero : ultraLim U (fun n => x n - y n) (hx.sub hy) = 0 :=
    tendsto_nhds_unique (ultraLim_tendsto U _ _) hm
  have hsub := ultraLim_sub (U := U) (x := x) (y := y) hx hy
  rw [hsub] at hzero
  linarith

section Theta

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

noncomputable def Theta (S : Setup) (ε : ℤ × ℤ → ℝ) (T : ℝ) : ℝ :=
  S.Phi T ε / S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ))

lemma phi_one_pos_eventually (S : Setup) :
    ∀ᶠ T in atTop, 0 < S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) := by
  have h := S.phi_one_tendsto
  have hev := Metric.tendsto_atTop.mp h (S.aEta / 2) (half_pos S.aEta_pos)
  obtain ⟨N, hN⟩ := hev
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℝ)] with T hTN hT
  have hclose : |S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T - S.aEta| < S.aEta / 2 := by
    simpa [Real.dist_eq] using hN T hTN
  have hlt : S.aEta / 2 < S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T := by
    have := (abs_lt.mp hclose).1
    linarith
  have hratio_pos : 0 < S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T :=
    lt_trans (half_pos S.aEta_pos) hlt
  have hmul : S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) =
      T * (S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T) := by
    field_simp [ne_of_gt hT]
  rw [hmul]
  exact mul_pos hT hratio_pos

lemma theta_one_eventually (S : Setup) :
    ∀ᶠ T in atTop, Theta S (fun _ : ℤ × ℤ => (1 : ℝ)) T = 1 := by
  filter_upwards [phi_one_pos_eventually S] with T hT
  unfold Theta
  exact div_self (ne_of_gt hT)

lemma theta_add_eventually (S : Setup) {ε η : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) (hη : IsBoundedTwist η) :
    ∀ᶠ T in atTop,
      Theta S (fun n => ε n + η n) T = Theta S ε T + Theta S η T := by
  filter_upwards [phi_one_pos_eventually S] with T hT
  unfold Theta
  rw [S.Phi_add hε hη T, add_div]

lemma theta_smul_eventually (S : Setup) (c : ℝ) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    ∀ᶠ T in atTop, Theta S (fun n => c * ε n) T = c * Theta S ε T := by
  filter_upwards [phi_one_pos_eventually S] with T hT
  unfold Theta
  rw [S.Phi_smul c hε T, mul_div_assoc]

lemma theta_nonneg_eventually (S : Setup) {ε : ℤ × ℤ → ℝ}
    (hnn : ∀ n, 0 ≤ ε n) :
    ∀ᶠ T in atTop, 0 ≤ Theta S ε T := by
  filter_upwards [phi_one_pos_eventually S] with T hT
  unfold Theta
  apply div_nonneg _ (le_of_lt hT)
  rw [S.Phi_eq_tsum_cut T]
  apply tsum_nonneg
  intro n
  unfold TwistedOpen3.Setup.cutTerm
  by_cases h : S.chamber n ∧ |S.rap n| < T
  · rw [if_pos h]
    exact mul_nonneg (hnn n) (S.w_nonneg_of_chamber h.1)
  · rw [if_neg h]

lemma theta_abs_le_eventually (S : Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {C : ℝ} (hbound : ∀ n, |ε n| ≤ C) :
    ∀ᶠ T in atTop, |Theta S ε T| ≤ C := by
  have hnorm : normInf ε ≤ C := TwistedOpen3.Setup.normInf_le_of_abs_le hbound
  filter_upwards [phi_one_pos_eventually S, eventually_gt_atTop (0 : ℝ)] with T hTpos hTgt
  unfold Theta
  rw [abs_div, abs_of_pos hTpos]
  have h1 : |S.Phi T ε| ≤ normInf ε * S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) :=
    S.abs_Phi_le_mul_Phi_one hε hTgt
  calc |S.Phi T ε| / S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ))
      ≤ (normInf ε * S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ))) /
          S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hTpos)
    _ = normInf ε := by field_simp [ne_of_gt hTpos]
    _ ≤ C := hnorm

lemma theta_abs_le_normInf_eventually (S : Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    ∀ᶠ T in atTop, |Theta S ε T| ≤ normInf ε :=
  theta_abs_le_eventually S hε (fun n => abs_le_normInf hε n)

lemma theta_tendsto_of_hasAmplitude (S : Setup) {ε : ℤ × ℤ → ℝ} {L : ℝ}
    (hL : TwistedOpen.HasAmplitude S.r ε L) :
    Tendsto (Theta S ε) atTop (𝓝 (L / S.aEta)) := by
  have hε' : Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L) :=
    (S.hasAmplitude_iff ε L).mp hL
  have h1 : Tendsto (fun T : ℝ => S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T)
      atTop (𝓝 S.aEta) := S.phi_one_tendsto
  have hdiv : Tendsto (fun T : ℝ =>
      (S.Phi T ε / T) / (S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T))
      atTop (𝓝 (L / S.aEta)) :=
    hε'.div h1 (ne_of_gt S.aEta_pos)
  have heq : (fun T : ℝ => Theta S ε T) =ᶠ[atTop]
      (fun T : ℝ => (S.Phi T ε / T) /
        (S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T)) := by
    filter_upwards [phi_one_pos_eventually S, eventually_gt_atTop (0 : ℝ)] with T hTpos hTgt
    unfold Theta
    field_simp [ne_of_gt hTpos, ne_of_gt hTgt]
  exact Filter.Tendsto.congr' heq.symm hdiv

end Theta

section GenLim

def IsGenLim (ω : (ℕ → ℝ) → ℝ) : Prop :=
  (∀ x y : ℕ → ℝ, IsBoundedSeq x → IsBoundedSeq y →
    ω (fun n => x n + y n) = ω x + ω y) ∧
  (∀ (c : ℝ) (x : ℕ → ℝ), IsBoundedSeq x →
    ω (fun n => c * x n) = c * ω x) ∧
  (∀ x : ℕ → ℝ, IsBoundedSeq x → (∀ n, 0 ≤ x n) → 0 ≤ ω x) ∧
  (∀ c : ℝ, ω (fun _ : ℕ => c) = c) ∧
  (∀ x : ℕ → ℝ, IsBoundedSeq x → ∀ L : ℝ,
    Tendsto x atTop (𝓝 L) → ω x = L)

noncomputable def ultraGenLim (U : Ultrafilter ℕ) (x : ℕ → ℝ) : ℝ := by
  classical
  exact if hx : IsBoundedSeq x then ultraLim U x hx else 0

lemma ultraGenLim_eq (U : Ultrafilter ℕ) {x : ℕ → ℝ} (hx : IsBoundedSeq x) :
    ultraGenLim U x = ultraLim U x hx := by
  unfold ultraGenLim
  simp only [dif_pos hx]

lemma ultraGenLim_isGenLim (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    IsGenLim (ultraGenLim U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    have hxy := hx.add hy
    rw [ultraGenLim_eq U hx, ultraGenLim_eq U hy, ultraGenLim_eq U hxy]
    exact ultraLim_add U hx hy hxy
  · intro c x hx
    have hcx := hx.smul c
    rw [ultraGenLim_eq U hx, ultraGenLim_eq U hcx]
    exact ultraLim_smul U c hx hcx
  · intro x hx hnn
    rw [ultraGenLim_eq U hx]
    exact ultraLim_nonneg U hx hnn
  · intro c
    rw [ultraGenLim_eq U (isBoundedSeq_of_abs_le (C := |c|) (fun _ => by simp))]
    exact ultraLim_const U c
  · intro x hx L hL
    rw [ultraGenLim_eq U hx]
    exact ultraLim_of_tendsto U hU hL hx

lemma IsGenLim.congr_eventually {ω : (ℕ → ℝ) → ℝ} (hω : IsGenLim ω)
    {x y : ℕ → ℝ} (hx : IsBoundedSeq x) (hy : IsBoundedSeq y)
    (h : x =ᶠ[atTop] y) : ω x = ω y := by
  have hsubEq : (fun n => x n - y n) =ᶠ[atTop] (fun _ : ℕ => (0 : ℝ)) := by
    filter_upwards [h] with n hn
    simp [hn]
  have hlim0 : Tendsto (fun n => x n - y n) atTop (𝓝 0) :=
    Filter.Tendsto.congr' hsubEq.symm tendsto_const_nhds
  have hsub := hx.sub hy
  have hzero : ω (fun n => x n - y n) = 0 := hω.2.2.2.2 _ hsub 0 hlim0
  have hadd : ω (fun n => (x n - y n) + y n) = ω (fun n => x n - y n) + ω y :=
    hω.1 _ _ hsub hy
  have heq : (fun n => (x n - y n) + y n) = x := by funext n; ring
  rw [heq, hzero, zero_add] at hadd
  exact hadd

lemma IsGenLim.nonneg_of_eventually_nonneg {ω : (ℕ → ℝ) → ℝ} (hω : IsGenLim ω)
    {x : ℕ → ℝ} (hx : IsBoundedSeq x)
    (h : ∀ᶠ n in atTop, 0 ≤ x n) : 0 ≤ ω x := by
  let y : ℕ → ℝ := fun n => max 0 (x n)
  have hy : IsBoundedSeq y := by
    refine ⟨max 0 (seqNormInf x), ?_⟩
    rintro _ ⟨n, rfl⟩
    change |y n| ≤ max 0 (seqNormInf x)
    rw [abs_of_nonneg (le_max_left 0 (x n))]
    exact max_le (le_max_left 0 (seqNormInf x))
      (le_trans (le_abs_self (x n)) (le_trans (abs_le_seqNormInf hx n) (le_max_right 0 (seqNormInf x))))
  have heq : x =ᶠ[atTop] y := by
    filter_upwards [h] with n hn
    simp [y, max_eq_right hn]
  have hnn : ∀ n, 0 ≤ y n := fun n => le_max_left 0 (x n)
  have hy0 := hω.2.2.1 y hy hnn
  have hxy := hω.congr_eventually hx hy heq
  rwa [hxy]

lemma IsGenLim.le_const_of_eventually_le {ω : (ℕ → ℝ) → ℝ} (hω : IsGenLim ω)
    {x : ℕ → ℝ} (hx : IsBoundedSeq x) {C : ℝ}
    (h : ∀ᶠ n in atTop, x n ≤ C) : ω x ≤ C := by
  have hc : IsBoundedSeq (fun _ : ℕ => C) :=
    isBoundedSeq_of_abs_le (C := |C|) (fun _ => by simp)
  have hsub : IsBoundedSeq (fun n => C - x n) := hc.sub hx
  have hev : ∀ᶠ n in atTop, 0 ≤ C - x n := by
    filter_upwards [h] with n hn; linarith
  have hnn := hω.nonneg_of_eventually_nonneg hsub hev
  have hlin : ω (fun n => C - x n) = C - ω x := by
    have hneg : ω (fun n => (-x n)) = - ω x := by
      have hs := hω.2.1 (-1) x hx
      have h' : (fun n => (-1 : ℝ) * x n) = (fun n => -x n) := by funext n; ring
      rw [← h', hs]; ring
    have hadd := hω.1 (fun _ => C) (fun n => -x n) hc hx.neg
    have h' : (fun n => C + (-x n)) = (fun n => C - x n) := by funext n; ring
    rw [← h', hadd, hω.2.2.2.1 C, hneg]
    ring
  rw [hlin] at hnn; linarith

lemma IsGenLim.const_le_of_eventually_le {ω : (ℕ → ℝ) → ℝ} (hω : IsGenLim ω)
    {x : ℕ → ℝ} (hx : IsBoundedSeq x) {C : ℝ}
    (h : ∀ᶠ n in atTop, C ≤ x n) : C ≤ ω x := by
  have hle := hω.le_const_of_eventually_le hx.neg
    (C := -C) (by filter_upwards [h] with n hn; linarith)
  have hneg : ω (fun n => -x n) = - ω x := by
    have hs := hω.2.1 (-1) x hx
    have h' : (fun n => (-1 : ℝ) * x n) = (fun n => -x n) := by funext n; ring
    rw [← h', hs]; ring
  rw [hneg] at hle; linarith

lemma IsGenLim.abs_le_of_eventually_abs_le {ω : (ℕ → ℝ) → ℝ} (hω : IsGenLim ω)
    {x : ℕ → ℝ} (hx : IsBoundedSeq x) {C : ℝ}
    (h : ∀ᶠ n in atTop, |x n| ≤ C) : |ω x| ≤ C := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact hω.const_le_of_eventually_le hx
      (by filter_upwards [h] with n hn; exact (abs_le.mp hn).1)
  · exact hω.le_const_of_eventually_le hx
      (by filter_upwards [h] with n hn; exact (abs_le.mp hn).2)

end GenLim

section Extension

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

lemma theta_comp_bounded (S : Setup) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    IsBoundedSeq (fun n => Theta S ε (T n)) := by
  have hev : ∀ᶠ T in atTop, |Theta S ε T| ≤ normInf ε :=
    theta_abs_le_normInf_eventually S hε
  exact isBoundedSeq_of_eventually_abs_le (hT.eventually hev)

noncomputable def genLimFun (S : Setup) (ω : (ℕ → ℝ) → ℝ) (T : ℕ → ℝ) :
    (ℤ × ℤ → ℝ) → ℝ :=
  fun ε => ω (fun n => Theta S ε (T n))

def IsPosNormOneExtension (S : Setup) (L : (ℤ × ℤ → ℝ) → ℝ) : Prop :=
  (∀ ε η : ℤ × ℤ → ℝ, IsBoundedTwist ε → IsBoundedTwist η →
    L (fun n => ε n + η n) = L ε + L η) ∧
  (∀ (c : ℝ) (ε : ℤ × ℤ → ℝ), IsBoundedTwist ε →
    L (fun n => c * ε n) = c * L ε) ∧
  (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε → (∀ n, 0 ≤ ε n) → 0 ≤ L ε) ∧
  L (fun _ : ℤ × ℤ => (1 : ℝ)) = 1 ∧
  (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε → |L ε| ≤ normInf ε) ∧
  (∀ ε : ℤ × ℤ → ℝ, ∀ Lval : ℝ, IsBoundedTwist ε →
    TwistedOpen.HasAmplitude S.r ε Lval → L ε = Lval / S.aEta)

lemma genLimFun_isExtension (S : Setup) (ω : (ℕ → ℝ) → ℝ) (hω : IsGenLim ω)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    IsPosNormOneExtension S (genLimFun S ω T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε η hε hη
    have hbε := theta_comp_bounded S hT hε
    have hbη := theta_comp_bounded S hT hη
    have hεη : IsBoundedTwist (fun n => ε n + η n) :=
      TwistedOpen3.Setup.isBoundedTwist_add hε hη
    have hbεη := theta_comp_bounded S hT hεη
    have hev : (fun n => Theta S (fun k => ε k + η k) (T n)) =ᶠ[atTop]
        (fun n => Theta S ε (T n) + Theta S η (T n)) :=
      hT.eventually (theta_add_eventually S hε hη)
    calc genLimFun S ω T (fun k => ε k + η k)
        = ω (fun n => Theta S ε (T n) + Theta S η (T n)) :=
          hω.congr_eventually hbεη (hbε.add hbη) hev
      _ = genLimFun S ω T ε + genLimFun S ω T η := hω.1 _ _ hbε hbη
  · intro c ε hε
    have hbε := theta_comp_bounded S hT hε
    have hcε : IsBoundedTwist (fun n => c * ε n) :=
      TwistedOpen3.Setup.isBoundedTwist_smul c hε
    have hbcε := theta_comp_bounded S hT hcε
    have hev : (fun n => Theta S (fun k => c * ε k) (T n)) =ᶠ[atTop]
        (fun n => c * Theta S ε (T n)) :=
      hT.eventually (theta_smul_eventually S c hε)
    calc genLimFun S ω T (fun k => c * ε k)
        = ω (fun n => c * Theta S ε (T n)) :=
          hω.congr_eventually hbcε (hbε.smul c) hev
      _ = c * genLimFun S ω T ε := hω.2.1 c _ hbε
  · intro ε hε hnn
    have hb := theta_comp_bounded S hT hε
    have hev := hT.eventually (theta_nonneg_eventually S (ε := ε) hnn)
    exact hω.nonneg_of_eventually_nonneg hb hev
  · have hb1 := theta_comp_bounded S hT (TwistedOpen3.Setup.isBoundedTwist_const 1)
    have hconst : IsBoundedSeq (fun _ : ℕ => (1 : ℝ)) :=
      isBoundedSeq_of_abs_le (C := 1) (fun _ => by norm_num)
    have hev := hT.eventually (theta_one_eventually S)
    calc genLimFun S ω T (fun _ : ℤ × ℤ => (1 : ℝ))
        = ω (fun _ : ℕ => (1 : ℝ)) := hω.congr_eventually hb1 hconst hev
      _ = 1 := hω.2.2.2.1 1
  · intro ε hε
    have hb := theta_comp_bounded S hT hε
    have hev := hT.eventually (theta_abs_le_normInf_eventually S hε)
    exact hω.abs_le_of_eventually_abs_le hb hev
  · intro ε Lval hε hAmp
    have hb := theta_comp_bounded S hT hε
    have hconv := theta_tendsto_of_hasAmplitude S hAmp
    have hcomp : Tendsto (fun n => Theta S ε (T n)) atTop (𝓝 (Lval / S.aEta)) :=
      hconv.comp hT
    exact hω.2.2.2.2 _ hb _ hcomp

end Extension

section GenLimOps

lemma IsBoundedSeq.comp {x : ℕ → ℝ} (hx : IsBoundedSeq x) (σ : ℕ → ℕ) :
    IsBoundedSeq (fun n => x (σ n)) := by
  refine ⟨seqNormInf x, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact abs_le_seqNormInf hx (σ n)

lemma IsGenLim.comp {ω : (ℕ → ℝ) → ℝ} (hω : IsGenLim ω) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) :
    IsGenLim (fun x => ω (fun n => x (σ n))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    have hcomp : IsBoundedSeq (fun n => x (σ n) + y (σ n)) := (hx.comp σ).add (hy.comp σ)
    have hcongr : (fun n => x (σ n) + y (σ n)) = (fun n => x (σ n) + y (σ n)) := rfl
    have := hω.1 (fun n => x (σ n)) (fun n => y (σ n)) (hx.comp σ) (hy.comp σ)
    exact this
  · intro c x hx
    exact hω.2.1 c (fun n => x (σ n)) (hx.comp σ)
  · intro x hx hnn
    exact hω.2.2.1 (fun n => x (σ n)) (hx.comp σ) (fun n => hnn (σ n))
  · intro c
    exact hω.2.2.2.1 c
  · intro x hx L hL
    exact hω.2.2.2.2 (fun n => x (σ n)) (hx.comp σ) L (hL.comp hσ)

lemma IsGenLim.convex {ω₁ ω₂ : (ℕ → ℝ) → ℝ} (hω₁ : IsGenLim ω₁) (hω₂ : IsGenLim ω₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsGenLim (fun x => t * ω₁ x + (1 - t) * ω₂ x) := by
  have h1mt : 0 ≤ 1 - t := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    have h1 := hω₁.1 x y hx hy
    have h2 := hω₂.1 x y hx hy
    simp only [h1, h2]
    ring
  · intro c x hx
    have h1 := hω₁.2.1 c x hx
    have h2 := hω₂.2.1 c x hx
    simp only [h1, h2]
    ring
  · intro x hx hnn
    have h1 := hω₁.2.2.1 x hx hnn
    have h2 := hω₂.2.2.1 x hx hnn
    positivity
  · intro c
    have h1 := hω₁.2.2.2.1 c
    have h2 := hω₂.2.2.2.1 c
    simp only [h1, h2]
    ring
  · intro x hx L hL
    have h1 := hω₁.2.2.2.2 x hx L hL
    have h2 := hω₂.2.2.2.2 x hx L hL
    simp only [h1, h2]
    ring

lemma exists_genLim : ∃ ω : (ℕ → ℝ) → ℝ, IsGenLim ω := by
  refine ⟨ultraGenLim (hyperfilter ℕ), ?_⟩
  exact ultraGenLim_isGenLim (hyperfilter ℕ) (hyperfilter_le_cofinite)

end GenLimOps

section Interval

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

lemma theta_tendsto_iff_hasAmplitude (S : Setup) {ε : ℤ × ℤ → ℝ}
    (_hε : IsBoundedTwist ε) {L : ℝ} :
    Tendsto (Theta S ε) atTop (𝓝 L) ↔
      TwistedOpen.HasAmplitude S.r ε (L * S.aEta) := by
  constructor
  · intro h
    rw [S.hasAmplitude_iff]
    have hPhi1 := S.phi_one_tendsto
    have hmul : Tendsto (fun T : ℝ => Theta S ε T *
        (S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T)) atTop (𝓝 (L * S.aEta)) :=
      h.mul hPhi1
    have heq : (fun T : ℝ => S.Phi T ε / T) =ᶠ[atTop]
        (fun T : ℝ => Theta S ε T *
          (S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) / T)) := by
      filter_upwards [phi_one_pos_eventually S, eventually_gt_atTop (0 : ℝ)] with T hTpos hTgt
      unfold Theta
      field_simp [ne_of_gt hTpos, ne_of_gt hTgt]
    exact Filter.Tendsto.congr' heq.symm hmul
  · intro hAmp
    have h := theta_tendsto_of_hasAmplitude S hAmp
    have hval : (L * S.aEta) / S.aEta = L := by
      field_simp [ne_of_gt S.aEta_pos]
    rwa [hval] at h

lemma theta_boundedUnder_le (S : Setup) {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    atTop.IsBoundedUnder (· ≤ ·) (Theta S ε) := by
  have hev := theta_abs_le_normInf_eventually S hε
  exact Filter.isBoundedUnder_of_eventually_le
    (by filter_upwards [hev] with T hT; exact (abs_le.mp hT).2)

lemma theta_boundedUnder_ge (S : Setup) {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    atTop.IsBoundedUnder (· ≥ ·) (Theta S ε) := by
  have hev := theta_abs_le_normInf_eventually S hε
  exact Filter.isBoundedUnder_of_eventually_ge (a := -normInf ε)
    (by filter_upwards [hev] with T hT; exact (abs_le.mp hT).1)

def AdmissibleValues (S : Setup) (ε : ℤ × ℤ → ℝ) : Set ℝ :=
  {v | ∃ (ω : (ℕ → ℝ) → ℝ), IsGenLim ω ∧ ∃ T : ℕ → ℝ,
    Tendsto T atTop atTop ∧ genLimFun S ω T ε = v}

lemma admissible_subset_Icc (S : Setup) {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    AdmissibleValues S ε ⊆
      Set.Icc (liminf (Theta S ε) atTop) (limsup (Theta S ε) atTop) := by
  intro v hv
  rcases hv with ⟨ω, hω, T, hT, rfl⟩
  have hb := theta_comp_bounded S hT hε
  have hbdd_le := theta_boundedUnder_le S hε
  have hbdd_ge := theta_boundedUnder_ge S hε
  constructor
  · exact Filter.liminf_le_of_le hbdd_ge (fun b hb' =>
      hω.const_le_of_eventually_le hb (hT.eventually hb'))
  · exact Filter.le_limsup_of_le hbdd_le (fun b hb' =>
      hω.le_const_of_eventually_le hb (hT.eventually hb'))

lemma admissible_eq_Icc (S : Setup) {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    AdmissibleValues S ε =
      Set.Icc (liminf (Theta S ε) atTop) (limsup (Theta S ε) atTop) := by
  apply Set.Subset.antisymm (admissible_subset_Icc S hε)
  intro c hc
  have hbdd_le := theta_boundedUnder_le S hε
  have hbdd_ge := theta_boundedUnder_ge S hε
  by_cases hconv : Tendsto (Theta S ε) atTop (𝓝 c)
  · -- c = liminf = limsup; take T_n = n and any GenLim
    obtain ⟨ω, hω⟩ := exists_genLim
    refine ⟨ω, hω, fun n : ℕ => (n : ℝ), ?_, ?_⟩
    · exact tendsto_natCast_atTop_atTop
    · have hcomp : Tendsto (fun n : ℕ => Theta S ε ((n : ℝ))) atTop (𝓝 c) :=
        hconv.comp tendsto_natCast_atTop_atTop
      have hb := theta_comp_bounded S tendsto_natCast_atTop_atTop hε
      exact hω.2.2.2.2 _ hb c hcomp
  · -- choose sequences approaching limsup and liminf
    have hinf_lt_sup : liminf (Theta S ε) atTop < limsup (Theta S ε) atTop := by
      have hle := Filter.liminf_le_limsup (u := Theta S ε) hbdd_le hbdd_ge
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hc_eq : c = liminf (Theta S ε) atTop := by
        apply le_antisymm
        · rw [heq]; exact hc.2
        · exact hc.1
      have htend := tendsto_of_liminf_eq_limsup (u := Theta S ε) (f := atTop)
        (a := liminf (Theta S ε) atTop) rfl heq.symm hbdd_le hbdd_ge
      rw [← hc_eq] at htend
      exact hconv htend
    obtain ⟨Tsup, hTsup_lim, hTsup_top⟩ :=
      exists_seq_tendsto_limsup (f := atTop) (u := Theta S ε)
        hbdd_ge.isCoboundedUnder_le hbdd_le
    obtain ⟨Tinf, hTinf_lim, hTinf_top⟩ :=
      exists_seq_tendsto_liminf (f := atTop) (u := Theta S ε)
        hbdd_le.isCoboundedUnder_ge hbdd_ge
    -- interleave the two sequences
    let T : ℕ → ℝ := fun n => if n % 2 = 0 then Tsup (n / 2) else Tinf (n / 2)
    have hT_top : Tendsto T atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N1, hN1⟩ := (tendsto_atTop_atTop.mp hTsup_top) M
      obtain ⟨N2, hN2⟩ := (tendsto_atTop_atTop.mp hTinf_top) M
      refine ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
      by_cases hpar : n % 2 = 0
      · have hdiv : max N1 N2 ≤ n / 2 := by omega
        have := hN1 (n / 2) (le_trans (le_max_left _ _) hdiv)
        simpa [T, hpar] using this
      · have hpar1 : n % 2 = 1 := by omega
        have hdiv : max N1 N2 ≤ n / 2 := by omega
        have := hN2 (n / 2) (le_trans (le_max_right _ _) hdiv)
        have hTn : T n = Tinf (n / 2) := by simp [T, hpar]
        rw [hTn]
        exact this
    -- ultrafilter selector on parity
    let U := hyperfilter ℕ
    have hU : (U : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
    let ω : (ℕ → ℝ) → ℝ := fun x => ultraGenLim U x
    have hω : IsGenLim ω := ultraGenLim_isGenLim U hU
    let evenMap : ℕ → ℕ := fun k => 2 * k
    let oddMap : ℕ → ℕ := fun k => 2 * k + 1
    have heven_top : Tendsto evenMap atTop atTop := by
      rw [tendsto_atTop_atTop]; intro M; exact ⟨M, fun k hk => by dsimp [evenMap]; omega⟩
    have hodd_top : Tendsto oddMap atTop atTop := by
      rw [tendsto_atTop_atTop]; intro M; exact ⟨M, fun k hk => by dsimp [oddMap]; omega⟩
    let ωsup : (ℕ → ℝ) → ℝ := fun x => ω (fun k => x (evenMap k))
    let ωinf : (ℕ → ℝ) → ℝ := fun x => ω (fun k => x (oddMap k))
    have hωsup : IsGenLim ωsup := hω.comp heven_top
    have hωinf : IsGenLim ωinf := hω.comp hodd_top
    -- their values at Θ_ε are limsup and liminf
    have hbT := theta_comp_bounded S hT_top hε
    have hbSup : IsBoundedSeq (fun k => Theta S ε (Tsup k)) :=
      theta_comp_bounded S hTsup_top hε
    have hbInf : IsBoundedSeq (fun k => Theta S ε (Tinf k)) :=
      theta_comp_bounded S hTinf_top hε
    have hval_sup : genLimFun S ωsup T ε = limsup (Theta S ε) atTop := by
      unfold genLimFun ωsup
      have hcongr : (fun n => Theta S ε (T (evenMap n))) =
          (fun k => Theta S ε (Tsup k)) := by
        funext k; simp [T, evenMap]
      rw [hcongr]
      have hultra : ω (fun k => Theta S ε (Tsup k)) =
          ultraLim U (fun k => Theta S ε (Tsup k)) hbSup := by
        unfold ω; exact ultraGenLim_eq U hbSup
      rw [hultra]
      exact ultraLim_of_tendsto U hU hTsup_lim hbSup
    have hval_inf : genLimFun S ωinf T ε = liminf (Theta S ε) atTop := by
      unfold genLimFun ωinf
      have hcongr : (fun n => Theta S ε (T (oddMap n))) =
          (fun k => Theta S ε (Tinf k)) := by
        funext k
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp [T, oddMap, hdiv]
      rw [hcongr]
      have hultra : ω (fun k => Theta S ε (Tinf k)) =
          ultraLim U (fun k => Theta S ε (Tinf k)) hbInf := by
        unfold ω; exact ultraGenLim_eq U hbInf
      rw [hultra]
      exact ultraLim_of_tendsto U hU hTinf_lim hbInf
    -- convex combination realizing c
    set lo := liminf (Theta S ε) atTop
    set hi := limsup (Theta S ε) atTop
    have hden : 0 < hi - lo := sub_pos.mpr hinf_lt_sup
    let t : ℝ := (c - lo) / (hi - lo)
    have ht0 : 0 ≤ t := by
      dsimp [t]
      apply div_nonneg _ hden.le
      have := hc.1; linarith
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one hden]
      have := hc.2; linarith
    let ωc : (ℕ → ℝ) → ℝ := fun x => t * ωsup x + (1 - t) * ωinf x
    have hωc : IsGenLim ωc := hωsup.convex hωinf ht0 ht1
    refine ⟨ωc, hωc, T, hT_top, ?_⟩
    -- compute genLimFun S ωc T ε = t*hi + (1-t)*lo = c
    have h1 : genLimFun S ωc T ε = t * genLimFun S ωsup T ε +
        (1 - t) * genLimFun S ωinf T ε := by
      unfold genLimFun ωc; ring
    have hcalc : t * hi + (1 - t) * lo = c := by
      have hne : hi - lo ≠ 0 := ne_of_gt hden
      dsimp [t]
      field_simp [hne]
      ring
    rw [h1, hval_sup, hval_inf]
    exact hcalc

end Interval

section Uniqueness

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

lemma theta_liminf_eq_limsup_iff_mem_S (S : Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    liminf (Theta S ε) atTop = limsup (Theta S ε) atTop ↔
      ε ∈ TwistedOpen.S S.r := by
  have hbdd_le := theta_boundedUnder_le S hε
  have hbdd_ge := theta_boundedUnder_ge S hε
  constructor
  · intro heq
    have htend : Tendsto (Theta S ε) atTop (𝓝 (liminf (Theta S ε) atTop)) :=
      tendsto_of_liminf_eq_limsup (u := Theta S ε) (f := atTop)
        (a := liminf (Theta S ε) atTop) rfl heq.symm hbdd_le hbdd_ge
    have hAmp := (theta_tendsto_iff_hasAmplitude S hε).mp htend
    exact ⟨liminf (Theta S ε) atTop * S.aEta, hAmp⟩
  · intro hmem
    rcases hmem with ⟨L, hL⟩
    have htend := theta_tendsto_of_hasAmplitude S hL
    rw [htend.liminf_eq, htend.limsup_eq]

lemma exists_two_extensions_differ_at (S : Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) (hnot : ε ∉ TwistedOpen.S S.r) :
    ∃ L₁ L₂ : (ℤ × ℤ → ℝ) → ℝ,
      IsPosNormOneExtension S L₁ ∧ IsPosNormOneExtension S L₂ ∧ L₁ ε ≠ L₂ ε := by
  have hbdd_le := theta_boundedUnder_le S hε
  have hbdd_ge := theta_boundedUnder_ge S hε
  have hne : liminf (Theta S ε) atTop ≠ limsup (Theta S ε) atTop := by
    intro heq
    exact hnot ((theta_liminf_eq_limsup_iff_mem_S S hε).mp heq)
  have hle := Filter.liminf_le_limsup (u := Theta S ε) hbdd_le hbdd_ge
  have hlt : liminf (Theta S ε) atTop < limsup (Theta S ε) atTop := lt_of_le_of_ne hle hne
  have hIcc := admissible_eq_Icc S hε
  have hlo_mem : liminf (Theta S ε) atTop ∈ AdmissibleValues S ε := by
    rw [hIcc]; exact ⟨le_rfl, hle⟩
  have hhi_mem : limsup (Theta S ε) atTop ∈ AdmissibleValues S ε := by
    rw [hIcc]; exact ⟨hle, le_rfl⟩
  rcases hlo_mem with ⟨ω₁, hω₁, T₁, hT₁, hv₁⟩
  rcases hhi_mem with ⟨ω₂, hω₂, T₂, hT₂, hv₂⟩
  refine ⟨genLimFun S ω₁ T₁, genLimFun S ω₂ T₂, ?_, ?_, ?_⟩
  · exact genLimFun_isExtension S ω₁ hω₁ hT₁
  · exact genLimFun_isExtension S ω₂ hω₂ hT₂
  · intro hEq
    rw [hv₁, hv₂] at hEq
    exact hlt.ne hEq

theorem extensions_not_unique (S : Setup) :
    ∃ L₁ L₂ : (ℤ × ℤ → ℝ) → ℝ,
      IsPosNormOneExtension S L₁ ∧ IsPosNormOneExtension S L₂ ∧ L₁ ≠ L₂ := by
  obtain ⟨ε, hε, hnot⟩ := S.exists_bounded_not_mem_S
  obtain ⟨L₁, L₂, h1, h2, hne⟩ := exists_two_extensions_differ_at S hε hnot
  exact ⟨L₁, L₂, h1, h2, fun h => hne (congrFun h ε)⟩

theorem extension_unique_at_iff_mem_S (S : Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    (∀ L₁ L₂ : (ℤ × ℤ → ℝ) → ℝ,
      IsPosNormOneExtension S L₁ → IsPosNormOneExtension S L₂ → L₁ ε = L₂ ε) ↔
      ε ∈ TwistedOpen.S S.r := by
  constructor
  · intro huniq
    by_contra hnot
    obtain ⟨L₁, L₂, h1, h2, hne⟩ := exists_two_extensions_differ_at S hε hnot
    exact hne (huniq L₁ L₂ h1 h2)
  · intro hmem L₁ L₂ h1 h2
    rcases hmem with ⟨Lval, hLval⟩
    rw [h1.2.2.2.2.2 ε Lval hε hLval, h2.2.2.2.2.2 ε Lval hε hLval]

end Uniqueness

section Main

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

/-- Positivity and norm-one of `L = genLimFun S ω T`, together with extension of `ρ`. -/
theorem genLimFun_isExtension' (S : Setup) (ω : (ℕ → ℝ) → ℝ) (hω : IsGenLim ω)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    IsPosNormOneExtension S (genLimFun S ω T) :=
  genLimFun_isExtension S ω hω hT

/-- **Theorem 5.3 (`thm:extension`)** of `twisted-open.tex`, in the arithmetic setup of
`Setup` (where `a_η = S.aEta = 2 ζ(6) W / Δ > 0`). -/
theorem thm_extension (S : Setup) :
    -- `a_η = S.aEta` exists and is positive
    0 < S.aEta ∧
    TwistedOpen.HasAmplitude S.r (fun _ : ℤ × ℤ => (1 : ℝ)) S.aEta ∧
    -- (1) every generalised limit is a positive norm-one extension of `ρ`
    (∀ (ω : (ℕ → ℝ) → ℝ), IsGenLim ω → ∀ T : ℕ → ℝ, Tendsto T atTop atTop →
      IsPosNormOneExtension S (genLimFun S ω T)) ∧
    -- (2) the extensions are not unique
    (∃ L₁ L₂ : (ℤ × ℤ → ℝ) → ℝ,
      IsPosNormOneExtension S L₁ ∧ IsPosNormOneExtension S L₂ ∧ L₁ ≠ L₂) ∧
    -- (3) at a fixed `ε`, admissible values fill `[liminf Θ_ε, limsup Θ_ε]`
    (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε →
      AdmissibleValues S ε =
        Set.Icc (liminf (Theta S ε) atTop) (limsup (Theta S ε) atTop)) ∧
    -- (4) the extension is unique at `ε` iff `ε ∈ S`
    (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε →
      ((∀ L₁ L₂ : (ℤ × ℤ → ℝ) → ℝ,
          IsPosNormOneExtension S L₁ → IsPosNormOneExtension S L₂ → L₁ ε = L₂ ε) ↔
        ε ∈ TwistedOpen.S S.r)) := by
  refine ⟨S.aEta_pos, (S.hasAmplitude_iff _ _).mpr S.phi_one_tendsto, ?_, ?_, ?_, ?_⟩
  · intro ω hω T hT
    exact genLimFun_isExtension S ω hω hT
  · exact extensions_not_unique S
  · intro ε hε
    exact admissible_eq_Icc S hε
  · intro ε hε
    exact extension_unique_at_iff_mem_S S hε

end Main

section Bridge

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

lemma Theta_eq_official (S : Setup) (ε : ℤ × ℤ → ℝ) (T : ℝ) :
    Theta S ε T =
      TwistedOpen.Phi S.r T ε / TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) := by
  unfold Theta
  rw [← S.Phi_eq T ε, ← S.Phi_eq T (fun _ : ℤ × ℤ => (1 : ℝ))]

/-- The functional `ρ(ε) = a_η(ε)/a_η(1)` on `S`. -/
noncomputable def rho (S : Setup) (L : ℝ) : ℝ := L / S.aEta

lemma IsPosNormOneExtension.extends_rho {S : Setup} {L : (ℤ × ℤ → ℝ) → ℝ}
    (hL : IsPosNormOneExtension S L) {ε : ℤ × ℤ → ℝ} {Lval : ℝ}
    (hε : IsBoundedTwist ε) (hAmp : TwistedOpen.HasAmplitude S.r ε Lval) :
    L ε = rho S Lval :=
  hL.2.2.2.2.2 ε Lval hε hAmp

/-- The admissible values in the vocabulary of `TwistedOpen.Phi`. -/
theorem admissible_eq_Icc_official (S : Setup) {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    AdmissibleValues S ε =
      Set.Icc
        (liminf (fun T : ℝ => TwistedOpen.Phi S.r T ε /
          TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ))) atTop)
        (limsup (fun T : ℝ => TwistedOpen.Phi S.r T ε /
          TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ))) atTop) := by
  have hfun : (fun T : ℝ => TwistedOpen.Phi S.r T ε /
      TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ))) = Theta S ε := by
    funext T
    exact (Theta_eq_official S ε T).symm
  rw [hfun]
  exact admissible_eq_Icc S hε

end Bridge

set_option pp.fullNames true
#print axioms TwistedOpen53.thm_extension
#print axioms TwistedOpen53.admissible_eq_Icc
#print axioms TwistedOpen53.admissible_eq_Icc_official
#print axioms TwistedOpen53.extensions_not_unique
#print axioms TwistedOpen53.extension_unique_at_iff_mem_S
#print axioms TwistedOpen53.genLimFun_isExtension

end TwistedOpen53
