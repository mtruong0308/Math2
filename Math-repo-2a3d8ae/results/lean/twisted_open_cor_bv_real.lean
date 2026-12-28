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

open scoped BigOperators Topology
open Filter

namespace TwistedOpen
namespace T2
open TwistedOpen3 TwistedOpen3.Setup

variable (S : TwistedOpen3.Setup)

/-- The paper's shell `E_k`, written with the shared definitions `IsReduced`, `Mact`,
`sigma`, `rayPoint`. -/
noncomputable def Epaper (k : ℕ) : Set Pt :=
  {n | ∃ d : Pt, IsReduced S.r S.Delta d ∧ ∃ m : ℕ, 1 ≤ m ∧
    (n = rayPoint m ((Mact S.D S.u S.v)^[k] d) ∨
     n = rayPoint m (sigma ((Mact S.D S.u S.v)^[k] d)))}

/-- The shell sum `G_ε(k) = Σ_{n∈E_k} ε(n) Q_r(n)^{-3}`. -/
noncomputable def Gpaper (ε : Twist) (k : ℕ) : ℝ :=
  ∑' n : {n : Pt // n ∈ Epaper S k}, ε n.1 * (Q S.r n.1)⁻¹ ^ 3

/-- `ζ(6) = Σ_{m≥1} m^{-6}` as a series over `ℕ`. -/
noncomputable def zeta6 : ℝ :=
  ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ))

/-- The total shell mass `C_0 = 2 ζ(6) W`. -/
noncomputable def C0 : ℝ := 2 * zeta6 * S.W

lemma zeta6_eq_Z6 : zeta6 = TwistedOpen3.Setup.Z6 := by
  unfold zeta6
  rw [← TwistedOpen3.Setup.tsum_mterm_eq_Z6]
  apply tsum_congr
  intro n
  push_cast
  ring

lemma C0_eq : C0 S = 2 * TwistedOpen3.Setup.Z6 * S.W := by
  unfold C0
  rw [zeta6_eq_Z6]

lemma C0_pos : 0 < C0 S := by
  unfold C0
  have hz : 0 < zeta6 := by
    rw [zeta6_eq_Z6]; exact TwistedOpen3.Setup.Z6_pos
  have hW : 0 < S.W := S.W_pos
  positivity

/-- `primitive` in the round-1 file agrees with the shared `Primitive`. -/
lemma primitive_iff (d : Pt) : TwistedOpen3.primitive d ↔ Primitive d := by
  unfold TwistedOpen3.primitive Primitive
  rw [Int.gcd_eq_natAbs]

/-- The reduced condition of the round-1 file agrees with `IsReduced`. -/
lemma reduced_iff_isReduced (d : Pt) :
    S.Reduced d ↔ IsReduced S.r S.Delta d := by
  constructor
  · intro hd
    refine ⟨S.reduced_n0_ge_one hd, ?_, ?_, ?_, ?_⟩
    · have hch := S.reduced_chamber hd
      unfold TwistedOpen3.Setup.chamber at hch
      rw [abs_of_pos (S.reduced_n0_pos hd)] at hch
      exact hch
    · exact (primitive_iff d).mp (S.reduced_primitive hd)
    · exact S.reduced_rap_pos hd
    · exact S.reduced_rap_le hd
  · rintro ⟨hd0, hrlt, hprim, hpos, hle⟩
    have hd0pos : (0 : ℝ) < (d.2 : ℝ) := by
      have : (0 : ℤ) < d.2 := by omega
      exact_mod_cast this
    have hch : S.chamber d := by
      unfold TwistedOpen3.Setup.chamber
      rw [abs_of_pos hd0pos]
      exact hrlt
    have hrap_pos : 0 < S.rap d := (S.rap_pos_iff_n0_pos hch).mpr hd0pos
    exact ⟨(primitive_iff d).mpr hprim, hch, hrap_pos, hle⟩

/-- `IsReducedUV` (the form used in Theorem 3.2) agrees with `S.Reduced`. -/
lemma reduced_iff_isReducedUV (d : Pt) :
    S.Reduced d ↔ IsReducedUV S.u S.v d := by
  constructor
  · intro hd
    refine ⟨S.reduced_n0_ge_one hd, ?_, ?_⟩
    · exact_mod_cast S.reduced_u_mul_le_v_mul hd
    · exact (primitive_iff d).mp (S.reduced_primitive hd)
  · rintro ⟨hd0, hle, hprim⟩
    have hd0pos : (0 : ℝ) < (d.2 : ℝ) := by
      have : (0 : ℤ) < d.2 := by omega
      exact_mod_cast this
    have hleR : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := hle
    have hleZ : S.u * d.2 ≤ S.v * d.1 := by exact_mod_cast hle
    have hstep : S.r * (S.v : ℝ) * (d.2 : ℝ) < (S.u : ℝ) * (d.2 : ℝ) :=
      mul_lt_mul_of_pos_right S.r_mul_v_lt_u hd0pos
    have hv := S.v_pos_real
    have hr := S.r_pos
    have hd1pos : 0 < (d.1 : ℝ) := by
      have hpos : 0 < S.r * (S.v : ℝ) * (d.2 : ℝ) := by positivity
      have hpos2 : 0 < (S.v : ℝ) * (d.1 : ℝ) := lt_of_lt_of_le hpos (by linarith [hstep, hleR])
      exact (mul_pos_iff_of_pos_left hv).mp hpos2
    have hch : S.chamber d := by
      unfold TwistedOpen3.Setup.chamber
      rw [abs_of_pos hd0pos]
      nlinarith [hstep, hleR, hv]
    have hrap := S.lem_f2 d ((primitive_iff d).mpr hprim) hd0 hleZ
    exact ⟨(primitive_iff d).mpr hprim, hch, hrap.1, hrap.2⟩

lemma isReduced_iff_isReducedUV (d : Pt) :
    IsReduced S.r S.Delta d ↔ IsReducedUV S.u S.v d :=
  (reduced_iff_isReduced S d).symm.trans (reduced_iff_isReducedUV S d)

lemma rayPoint_eq_scale (m : ℕ) (x : Pt) :
    rayPoint m x = TwistedOpen3.scale (m : ℤ) x := rfl

lemma Mpow_eq (k : ℕ) (d : Pt) :
    (Mact S.D S.u S.v)^[k] d = S.Mpow k d := rfl

lemma Epaper_eq_Ek (k : ℕ) : Epaper S k = S.Ek k := by
  ext n
  unfold Epaper
  rw [S.mem_Ek_iff]
  constructor
  · rintro ⟨d, hd, m, hm, hnd | hnd⟩
    · refine Or.inl ⟨(m : ℤ), ?_, d, (reduced_iff_isReduced S d).mpr hd, ?_⟩
      · exact_mod_cast (by omega : 0 < m)
      · have hnd' : n = rayPoint m (S.Mpow k d) := by
          simpa [Mpow_eq S k d] using hnd
        simpa [rayPoint_eq_scale] using hnd'
    · refine Or.inr ⟨(m : ℤ), ?_, d, (reduced_iff_isReduced S d).mpr hd, ?_⟩
      · exact_mod_cast (by omega : 0 < m)
      · have hnd' : n = rayPoint m (TwistedOpen3.sig (S.Mpow k d)) := by
          simpa [Mpow_eq S k d, TwistedOpen.sigma, TwistedOpen3.sig] using hnd
        simpa [rayPoint_eq_scale] using hnd'
  · rintro (⟨m, hm, d, hd, hnd⟩ | ⟨m, hm, d, hd, hnd⟩)
    · have hm0 : 0 < m := hm
      refine ⟨d, (reduced_iff_isReduced S d).mp hd, m.toNat, ?_, ?_⟩
      · omega
      · left
        have hcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0.le
        have hnd' : n = TwistedOpen3.scale m (S.Mpow k d) := hnd
        rw [rayPoint_eq_scale, hcast, Mpow_eq]
        exact hnd'
    · have hm0 : 0 < m := hm
      refine ⟨d, (reduced_iff_isReduced S d).mp hd, m.toNat, ?_, ?_⟩
      · omega
      · right
        have hcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0.le
        have hnd' : n = TwistedOpen3.scale m (TwistedOpen3.sig (S.Mpow k d)) := hnd
        rw [rayPoint_eq_scale, hcast, Mpow_eq]
        simpa [TwistedOpen.sigma, TwistedOpen3.sig] using hnd

/-- The weight `w_O` written as `(Q_r)^{-3}`. -/
lemma w_eq_inv_cube (n : Pt) : S.w n = (Q S.r n)⁻¹ ^ 3 := by
  unfold TwistedOpen3.Setup.w TwistedOpen.Q TwistedOpen3.Setup.Qr
  by_cases hQ : (n.1 : ℝ) ^ 2 - S.r ^ 2 * (n.2 : ℝ) ^ 2 = 0
  · simp [hQ]
  · field_simp [hQ]

lemma wO_eq_w (d : Pt) : wO S.r d = S.w d :=
  (w_eq_inv_cube S d).symm

/-- `gO` from the shared definitions equals the round-1 `g`. -/
lemma gO_eq_g {ε : Twist} (hε : IsBoundedTwist ε) (d : Pt) (k : ℕ) :
    TwistedOpen.gO (TwistedOpen.Mact S.D S.u S.v) TwistedOpen.sigma ε d k =
      S.g ε d k := by
  rw [S.g_eq_shift hε d k]
  unfold TwistedOpen.gO
  apply tsum_congr
  intro n
  have hM : (TwistedOpen.Mact S.D S.u S.v)^[k] d = S.Mpow k d := rfl
  rw [hM]
  have hcoef : (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) = ((n : ℝ) + 1) ^ (-6 : ℤ) := by
    push_cast; ring
  rw [hcoef]
  have hray : rayPoint (n + 1) (S.Mpow k d) = TwistedOpen3.scale ((n : ℤ) + 1) (S.Mpow k d) := by
    unfold rayPoint TwistedOpen3.scale
    have hcast : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
    simp only [hcast]
  have hray2 : rayPoint (n + 1) (sigma (S.Mpow k d)) =
      TwistedOpen3.scale ((n : ℤ) + 1) (TwistedOpen3.sig (S.Mpow k d)) := by
    unfold rayPoint TwistedOpen3.scale sigma TwistedOpen3.sig
    have hcast : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
    simp only [hcast]
  rw [hray, hray2]

/-- The paper's shell sum `G_ε(k)` equals the round-1 weighted ladder sum `S.G`. -/
lemma Gpaper_eq_G {ε : Twist} (hε : IsBoundedTwist ε) (k : ℕ) :
    Gpaper S ε k = S.G ε k := by
  unfold Gpaper
  rw [Epaper_eq_Ek S k, ← S.shell_sum_eq_G hε k]
  apply tsum_congr
  intro n
  rw [w_eq_inv_cube S n.1]

/-- `G_ε(k)` is the sum over the ladder directions: `Σ_O w_O g_O(k)`. -/
theorem Gpaper_eq_weighted {ε : Twist} (hε : IsBoundedTwist ε) (k : ℕ) :
    Gpaper S ε k =
      ∑' d : {d : Pt // IsReduced S.r S.Delta d},
        wO S.r d.1 *
          TwistedOpen.gO (TwistedOpen.Mact S.D S.u S.v) TwistedOpen.sigma ε d.1 k := by
  rw [Gpaper_eq_G S hε k]
  unfold TwistedOpen3.Setup.G
  let e : {d : Pt // S.Reduced d} ≃ {d : Pt // IsReduced S.r S.Delta d} :=
    Equiv.subtypeEquivRight (fun d => reduced_iff_isReduced S d)
  rw [← e.tsum_eq (fun d : {d : Pt // IsReduced S.r S.Delta d} =>
        wO S.r d.1 *
          TwistedOpen.gO (TwistedOpen.Mact S.D S.u S.v) TwistedOpen.sigma ε d.1 k)]
  apply tsum_congr
  intro d
  have hval : (e d).1 = d.1 := rfl
  rw [hval, wO_eq_w S d.1, gO_eq_g S hε d.1 k]

/-- The paper's `Φ_C(T;ε)` equals the round-1 `S.Phi`. -/
lemma Phi_eq (T : ℝ) (ε : Twist) :
    S.Phi T ε = TwistedOpen.Phi S.r T ε := by
  unfold TwistedOpen3.Setup.Phi TwistedOpen.Phi
  apply tsum_congr
  intro n
  by_cases hn : S.chamber n ∧ |S.rap n| < T
  · have hn' : Chamber S.r n ∧ |vartheta S.r n| < T := hn
    simp only [if_pos hn, if_pos hn']
    have hw : S.Qr n ^ (-3 : ℤ) = (Q S.r n)⁻¹ ^ 3 := by
      rw [← w_eq_zpow S n, w_eq_inv_cube S n]
    rw [hw]
  · have hn' : ¬ (Chamber S.r n ∧ |vartheta S.r n| < T) := hn
    simp only [if_neg hn, if_neg hn']

/-- The axis sum `A_ε = Σ_{n₄≥1} ε(n₄,0)n₄^{-6}`. -/
noncomputable def Aeps (ε : Twist) : ℝ :=
  ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) * ε ((((n + 1 : ℕ)) : ℤ), 0)

lemma axis_eq_Aeps {ε : Twist} (hε : IsBoundedTwist ε) :
    TwistedOpen3.Setup.axis ε = Aeps ε := by
  unfold TwistedOpen3.Setup.axis Aeps
  have h := Summable.tsum_eq_zero_add (TwistedOpen3.Setup.summable_axis hε)
  have hw0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) = 0 := by norm_num
  rw [hw0, zero_mul, zero_add] at h
  rw [h]

/-- Every shell has total weight `C_0 = 2 ζ(6) W`. -/
theorem shell_mass (k : ℕ) :
    (∑' n : {n : Pt // n ∈ Epaper S k}, (Q S.r n.1)⁻¹ ^ 3) = C0 S := by
  rw [Epaper_eq_Ek S k, C0_eq S, ← S.shellMass_eq k]
  unfold TwistedOpen3.Setup.shellMass
  apply tsum_congr
  intro n
  exact (w_eq_inv_cube S n.1).symm

/-- The shells partition all chamber points with `n₀ ≠ 0`. -/
theorem shell_partition {n : Pt} (hn : Chamber S.r n) (hn0 : n.2 ≠ 0) :
    ∃! k : ℕ, n ∈ Epaper S k := by
  have h := TwistedOpen3.Setup.mem_Ek_unique S hn hn0
  have hE : Epaper S = fun k => S.Ek k := by
    funext k; exact Epaper_eq_Ek S k
  rw [hE]
  exact h

theorem shell_disjoint {k k' : ℕ} (hkk' : k ≠ k') :
    Disjoint (Epaper S k) (Epaper S k') := by
  rw [Set.disjoint_left]
  intro n hk hk'
  rw [Epaper_eq_Ek S k] at hk
  rw [Epaper_eq_Ek S k'] at hk'
  have hch := S.chamber_of_Ek hk
  have hn0 := S.n0_ne_zero_of_Ek hk
  obtain ⟨k0, hk0, huniq⟩ := TwistedOpen3.Setup.mem_Ek_unique S hch hn0
  exact hkk' ((huniq k hk).trans (huniq k' hk').symm)

lemma chamber_of_Epaper {k : ℕ} {n : Pt} (hn : n ∈ Epaper S k) : Chamber S.r n := by
  rw [Epaper_eq_Ek S k] at hn
  exact S.chamber_of_Ek hn

lemma n0_ne_zero_of_Epaper {k : ℕ} {n : Pt} (hn : n ∈ Epaper S k) : n.2 ≠ 0 := by
  rw [Epaper_eq_Ek S k] at hn
  exact S.n0_ne_zero_of_Ek hn


/-- A finite sum of summable real functions is summable. -/
lemma summable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ → ℝ)
    (hf : ∀ k ∈ s, Summable (f k)) : Summable (fun n => ∑ k ∈ s, f k n) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (summable_zero : Summable (fun _ : ℤ × ℤ => (0 : ℝ)))
  | insert a s ha ih =>
      have h1 : Summable (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Summable (fun n => ∑ k ∈ s, f k n) :=
        ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      simpa [Finset.sum_insert ha] using h1.add h2

/-- The truncation error bound of Corollary `cor:shell`. -/
theorem truncation_bound {ε : Twist} (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    |TwistedOpen.Phi S.r T ε - Aeps ε -
        ∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k| ≤ C0 S * normInf ε := by
  classical
  let N := S.Nshell T
  let err : ℤ × ℤ → ℝ := fun n =>
    S.cutTerm ε T n - S.axisTerm ε n - ∑ k ∈ Finset.range N, S.shellTerm ε k n
  have hspec := S.Nshell_spec hT
  -- summability of the pieces
  have hcut : Summable (S.cutTerm ε T) := by
    unfold TwistedOpen3.Setup.cutTerm
    exact S.summable_cut_w hT hε
  have haxis : Summable (S.axisTerm ε) := S.summable_axisTerm hε
  have hshells : Summable (fun n => ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    summable_finset_sum_real (Finset.range N) (fun k n => S.shellTerm ε k n)
      (fun k hk => S.summable_shellTerm hε k)
  have herr_sum : Summable err := (hcut.sub haxis).sub hshells
  -- tsum of the finite shell sum
  have htsum_shells :
      (∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n) =
        ∑ k ∈ Finset.range N, Gpaper S ε k := by
    rw [Summable.tsum_finsetSum (f := fun k n => S.shellTerm ε k n)
      (s := Finset.range N) (fun k hk => S.summable_shellTerm hε k)]
    rw [Finset.sum_congr rfl (fun k hk => S.tsum_shellTerm hε k)]
    apply Finset.sum_congr rfl
    intro k hk
    exact (Gpaper_eq_G S hε k).symm
  -- identify the tsum of the error with the truncation expression
  have hsum_err_eq :
      (∑' n : ℤ × ℤ, err n) =
        TwistedOpen.Phi S.r T ε - Aeps ε -
          ∑ k ∈ Finset.range N, Gpaper S ε k := by
    unfold err
    rw [Summable.tsum_sub (hcut.sub haxis) hshells, Summable.tsum_sub hcut haxis]
    rw [← S.Phi_eq_tsum_cut T ε, ← Phi_eq S T ε]
    rw [S.axis_eq_tsum_axisTerm hε, axis_eq_Aeps hε, htsum_shells]
  -- pointwise bound, splitting at the boundary T = N Δ
  have hpoint : ∀ n : ℤ × ℤ, |err n| ≤
      normInf ε * (if T = (N : ℝ) * S.Delta then
        (if n ∈ S.Ek (N - 1) then S.w n else 0)
      else (if n ∈ S.Ek N then S.w n else 0)) := by
    intro n
    by_cases heq : T = (N : ℝ) * S.Delta
    · have hNpos : 1 ≤ N := by
        by_contra h
        have hN0 : N = 0 := by omega
        rw [hN0] at heq
        norm_num at heq
        linarith
      have h := S.shell_diff_pointwise_eq hε hNpos heq n
      simpa [err, heq] using h
    · have hlt : (N : ℝ) * S.Delta < T := lt_of_le_of_ne hspec.1 (Ne.symm heq)
      have h := S.shell_diff_pointwise_lt hε hT hlt hspec.2 n
      simpa [err, heq] using h
  -- select the active shell index
  let k0 : ℕ := if T = (N : ℝ) * S.Delta then N - 1 else N
  let bound : ℤ × ℤ → ℝ := fun n =>
    normInf ε * (if n ∈ S.Ek k0 then S.w n else 0)
  have hpoint' : ∀ n, |err n| ≤ bound n := by
    intro n
    have h := hpoint n
    by_cases heq : T = (N : ℝ) * S.Delta
    · simpa [bound, k0, heq] using h
    · simpa [bound, k0, heq] using h
  have hbound_sum : Summable bound :=
    Summable.mul_left (normInf ε) (S.summable_shellW k0)
  have habs_sum : Summable (fun n => |err n|) := herr_sum.abs
  have hle_sum : (∑' n : ℤ × ℤ, |err n|) ≤ ∑' n : ℤ × ℤ, bound n :=
    Summable.tsum_le_tsum (fun n => hpoint' n) habs_sum hbound_sum
  have hbound_val : (∑' n : ℤ × ℤ, bound n) = C0 S * normInf ε := by
    unfold bound
    rw [tsum_mul_left, S.tsum_shellW k0, S.shellMass_eq k0, C0_eq S]
    ring
  have hnorm : |∑' n : ℤ × ℤ, err n| ≤ ∑' n : ℤ × ℤ, |err n| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs_sum
  calc
    |TwistedOpen.Phi S.r T ε - Aeps ε -
        ∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k|
        = |∑' n : ℤ × ℤ, err n| := by rw [← hsum_err_eq]
    _ ≤ ∑' n : ℤ × ℤ, |err n| := hnorm
    _ ≤ ∑' n : ℤ × ℤ, bound n := hle_sum
    _ = C0 S * normInf ε := hbound_val


/-- `Nshell T = ⌊T/Δ⌋` grows without bound. -/
lemma tendsto_Nshell_atTop :
    Tendsto (fun T : ℝ => S.Nshell T) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  have hg : Tendsto (fun T : ℝ => T / (2 * S.Delta)) atTop atTop :=
    tendsto_id.atTop_div_const (by linarith [S.Delta_pos])
  refine tendsto_atTop_mono' atTop ?_ hg
  filter_upwards [eventually_ge_atTop (2 * S.Delta), eventually_gt_atTop (0 : ℝ)]
    with T hT2 hTpos
  have hs := S.Nshell_spec hTpos
  have h1 : T / S.Delta < (S.Nshell T : ℝ) + 1 := by
    rw [div_lt_iff₀ S.Delta_pos]
    linarith [hs.2]
  have h2 : T / (2 * S.Delta) ≤ T / S.Delta - 1 := by
    have hD := S.Delta_pos
    have hT2' : 2 * S.Delta ≤ T := hT2
    rw [div_sub_one]
    · rw [div_le_div_iff₀ (by positivity) hD]
      nlinarith
    · exact S.Delta_pos.ne'
  linarith

/-- `Nshell T / T → 1/Δ`. -/
lemma tendsto_Nshell_div :
    Tendsto (fun T : ℝ => (S.Nshell T : ℝ) / T) atTop (𝓝 S.Delta⁻¹) := by
  have hΔ := S.Delta_pos
  have hg : Tendsto (fun T : ℝ => S.Delta⁻¹ - T⁻¹) atTop (𝓝 S.Delta⁻¹) := by
    simpa using (tendsto_const_nhds.sub tendsto_inv_atTop_zero :
      Tendsto (fun T : ℝ => S.Delta⁻¹ - T⁻¹) atTop (𝓝 (S.Delta⁻¹ - 0)))
  have hh : Tendsto (fun T : ℝ => S.Delta⁻¹) atTop (𝓝 S.Delta⁻¹) :=
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hs := S.Nshell_spec hT
    have hdiv : T / S.Delta < (S.Nshell T : ℝ) + 1 := by
      rw [div_lt_iff₀ hΔ]
      linarith [hs.2]
    have hN : T / S.Delta - 1 ≤ (S.Nshell T : ℝ) := by linarith
    have hTm : T * (S.Delta⁻¹ - T⁻¹) = T / S.Delta - 1 := by
      field_simp [ne_of_gt hT, ne_of_gt hΔ]
    rw [le_div_iff₀ hT]
    rw [← hTm] at hN
    nlinarith [hN]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hs := S.Nshell_spec hT
    have hN : (S.Nshell T : ℝ) ≤ T / S.Delta := by
      rw [le_div_iff₀ hΔ]
      linarith [hs.1]
    rw [div_le_iff₀ hT]
    simpa [div_eq_mul_inv, mul_comm] using hN

lemma Nshell_mul_delta (K : ℕ) : S.Nshell ((K : ℝ) * S.Delta) = K := by
  unfold TwistedOpen3.Setup.Nshell
  have hdiv : ((K : ℝ) * S.Delta) / S.Delta = (K : ℝ) := by
    field_simp [ne_of_gt S.Delta_pos]
  rw [hdiv, Int.floor_natCast]
  simp


/-- The Cesàro means of the shell sums `G_ε(k)`. -/
noncomputable def Gcesaro (ε : Twist) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, Gpaper S ε k

/-- The difference between the staircase `Φ(T)/T` and `N/T` times the Cesàro mean of the
shell sums tends to `0`. -/
lemma truncation_error_tendsto_zero {ε : Twist} (hε : IsBoundedTwist ε) :
    Tendsto (fun T : ℝ => TwistedOpen.Phi S.r T ε / T -
        (S.Nshell T : ℝ) / T * Gcesaro S ε (S.Nshell T)) atTop (𝓝 0) := by
  let B : ℝ := |Aeps ε| + C0 S * normInf ε
  have hB : 0 ≤ B := by
    have h1 := C0_pos S
    have h2 := normInf_nonneg hε
    have h3 := abs_nonneg (Aeps ε)
    positivity
  have hbound : ∀ᶠ T : ℝ in atTop,
      |TwistedOpen.Phi S.r T ε / T -
        (S.Nshell T : ℝ) / T * Gcesaro S ε (S.Nshell T)| ≤ B / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_Nshell_atTop S).eventually (eventually_ge_atTop (1 : ℕ))] with T hT hN
    have hNpos : 0 < S.Nshell T := by omega
    have htr := truncation_bound S hε hT
    have hTne : T ≠ 0 := ne_of_gt hT
    have hNne : (S.Nshell T : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNpos)
    have hprod : (S.Nshell T : ℝ) / T * Gcesaro S ε (S.Nshell T) =
        (∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k) / T := by
      unfold Gcesaro
      field_simp [hTne, hNne]
    rw [hprod]
    have hsplit : TwistedOpen.Phi S.r T ε / T -
        (∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k) / T =
        (TwistedOpen.Phi S.r T ε - Aeps ε -
          ∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k) / T + Aeps ε / T := by
      field_simp [hTne]
      ring
    rw [hsplit]
    have htri : |(TwistedOpen.Phi S.r T ε - Aeps ε -
          ∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k) / T + Aeps ε / T|
        ≤ (|TwistedOpen.Phi S.r T ε - Aeps ε -
          ∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k| + |Aeps ε|) / T := by
      have h1 : (TwistedOpen.Phi S.r T ε - Aeps ε -
            ∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k) / T + Aeps ε / T =
          ((TwistedOpen.Phi S.r T ε - Aeps ε -
            ∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k) + Aeps ε) / T := by
        ring
      rw [h1, abs_div, abs_of_pos hT]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) hT.le
    calc |(TwistedOpen.Phi S.r T ε - Aeps ε -
            ∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k) / T + Aeps ε / T|
        ≤ (|TwistedOpen.Phi S.r T ε - Aeps ε -
            ∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k| + |Aeps ε|) / T := htri
      _ ≤ (C0 S * normInf ε + |Aeps ε|) / T := by
          gcongr
      _ = B / T := by unfold B; ring
  have hB0 : Tendsto (fun T : ℝ => B / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hneg : Tendsto (fun T : ℝ => -(B / T)) atTop (𝓝 0) := by
    simpa using hB0.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hB0
    (by filter_upwards [hbound] with T hT; exact (abs_le.mp hT).1)
    (by filter_upwards [hbound] with T hT; exact (abs_le.mp hT).2)

/-- Convergence of the Cesàro means of `G_ε` gives the amplitude. -/
lemma hasAmplitude_of_tendsto_G {ε : Twist} (hε : IsBoundedTwist ε) {L' : ℝ}
    (hC : Tendsto (fun K : ℕ => Gcesaro S ε K) atTop (𝓝 L')) :
    HasAmplitude S.r ε (L' / S.Delta) := by
  have herr := truncation_error_tendsto_zero S hε
  have hcomp : Tendsto (fun T : ℝ => Gcesaro S ε (S.Nshell T)) atTop (𝓝 L') :=
    hC.comp (tendsto_Nshell_atTop S)
  have hterm : Tendsto (fun T : ℝ => (S.Nshell T : ℝ) / T * Gcesaro S ε (S.Nshell T))
      atTop (𝓝 (S.Delta⁻¹ * L')) :=
    (tendsto_Nshell_div S).mul hcomp
  have hsum : Tendsto (fun T : ℝ => (TwistedOpen.Phi S.r T ε / T -
        (S.Nshell T : ℝ) / T * Gcesaro S ε (S.Nshell T)) +
        ((S.Nshell T : ℝ) / T * Gcesaro S ε (S.Nshell T))) atTop
      (𝓝 (0 + S.Delta⁻¹ * L')) := herr.add hterm
  have hphi : Tendsto (fun T : ℝ => TwistedOpen.Phi S.r T ε / T) atTop
      (𝓝 (S.Delta⁻¹ * L')) := by
    have hsum' : Tendsto (fun T : ℝ => (TwistedOpen.Phi S.r T ε / T -
          (S.Nshell T : ℝ) / T * Gcesaro S ε (S.Nshell T)) +
          ((S.Nshell T : ℝ) / T * Gcesaro S ε (S.Nshell T))) atTop
        (𝓝 (S.Delta⁻¹ * L')) := by
      simpa using hsum
    exact hsum'.congr' (Eventually.of_forall fun T => by ring)
  unfold HasAmplitude
  have hphi' : Tendsto (fun T : ℝ => TwistedOpen.Phi S.r T ε / T) atTop
      (𝓝 (L' / S.Delta)) := by
    convert hphi using 2
    field_simp [S.Delta_pos.ne']
  exact hphi'

/-- Convergence of the staircase gives convergence of the Cesàro means of `G_ε`. -/
lemma tendsto_G_of_hasAmplitude {ε : Twist} (hε : IsBoundedTwist ε) {L : ℝ}
    (hL : HasAmplitude S.r ε L) :
    Tendsto (fun K : ℕ => Gcesaro S ε K) atTop (𝓝 (S.Delta * L)) := by
  let B : ℝ := |Aeps ε| + C0 S * normInf ε
  have hB : 0 ≤ B := by
    have h1 := C0_pos S
    have h2 := normInf_nonneg hε
    have h3 := abs_nonneg (Aeps ε)
    positivity
  let TK : ℕ → ℝ := fun K => (K : ℝ) * S.Delta
  have hTK : Tendsto TK atTop atTop :=
    (Filter.Tendsto.atTop_mul_const S.Delta_pos tendsto_natCast_atTop_atTop)
  have hPhiK : Tendsto (fun K : ℕ => TwistedOpen.Phi S.r (TK K) ε / TK K) atTop
      (𝓝 L) := by
    exact hL.comp hTK
  -- bound the difference between `Φ(TK)/TK` and `Δ⁻¹ Gcesaro K`
  have hdiff_bound : ∀ᶠ K : ℕ in atTop,
      |TwistedOpen.Phi S.r (TK K) ε / TK K -
        S.Delta⁻¹ * Gcesaro S ε K| ≤ B / TK K := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
    have hKpos : 0 < K := by omega
    have hTpos : 0 < TK K := by
      unfold TK
      have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
      exact mul_pos hKreal S.Delta_pos
    have hN := Nshell_mul_delta S K
    have htr := truncation_bound S hε hTpos
    rw [hN] at htr
    have hTne : TK K ≠ 0 := ne_of_gt hTpos
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hKpos)
    have hTK_eq : TK K = (K : ℝ) * S.Delta := rfl
    have hprod : S.Delta⁻¹ * Gcesaro S ε K =
        (∑ k ∈ Finset.range K, Gpaper S ε k) / TK K := by
      unfold Gcesaro TK
      field_simp [hKne, S.Delta_pos.ne']
    rw [hprod]
    have hsplit : TwistedOpen.Phi S.r (TK K) ε / TK K -
        (∑ k ∈ Finset.range K, Gpaper S ε k) / TK K =
        (TwistedOpen.Phi S.r (TK K) ε - Aeps ε -
          ∑ k ∈ Finset.range K, Gpaper S ε k) / TK K + Aeps ε / TK K := by
      field_simp [hTne]
      ring
    rw [hsplit]
    have htri : |(TwistedOpen.Phi S.r (TK K) ε - Aeps ε -
          ∑ k ∈ Finset.range K, Gpaper S ε k) / TK K + Aeps ε / TK K|
        ≤ (|TwistedOpen.Phi S.r (TK K) ε - Aeps ε -
          ∑ k ∈ Finset.range K, Gpaper S ε k| + |Aeps ε|) / TK K := by
      have h1 : (TwistedOpen.Phi S.r (TK K) ε - Aeps ε -
            ∑ k ∈ Finset.range K, Gpaper S ε k) / TK K + Aeps ε / TK K =
          ((TwistedOpen.Phi S.r (TK K) ε - Aeps ε -
            ∑ k ∈ Finset.range K, Gpaper S ε k) + Aeps ε) / TK K := by
        ring
      rw [h1, abs_div, abs_of_pos hTpos]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) hTpos.le
    calc |(TwistedOpen.Phi S.r (TK K) ε - Aeps ε -
            ∑ k ∈ Finset.range K, Gpaper S ε k) / TK K + Aeps ε / TK K|
        ≤ (|TwistedOpen.Phi S.r (TK K) ε - Aeps ε -
            ∑ k ∈ Finset.range K, Gpaper S ε k| + |Aeps ε|) / TK K := htri
      _ ≤ (C0 S * normInf ε + |Aeps ε|) / TK K := by gcongr
      _ = B / TK K := by unfold B; ring
  have hB0 : Tendsto (fun K : ℕ => B / TK K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hTK
  have hneg : Tendsto (fun K : ℕ => -(B / TK K)) atTop (𝓝 0) := by
    simpa using hB0.neg
  have hdiff0 : Tendsto (fun K : ℕ => TwistedOpen.Phi S.r (TK K) ε / TK K -
        S.Delta⁻¹ * Gcesaro S ε K) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hB0
      (by filter_upwards [hdiff_bound] with K hK; exact (abs_le.mp hK).1)
      (by filter_upwards [hdiff_bound] with K hK; exact (abs_le.mp hK).2)
  have hInv : Tendsto (fun K : ℕ => S.Delta⁻¹ * Gcesaro S ε K) atTop (𝓝 L) := by
    have h1 : Tendsto (fun K : ℕ => TwistedOpen.Phi S.r (TK K) ε / TK K -
        (TwistedOpen.Phi S.r (TK K) ε / TK K - S.Delta⁻¹ * Gcesaro S ε K))
        atTop (𝓝 (L - 0)) := hPhiK.sub hdiff0
    have h2 : Tendsto (fun K : ℕ => TwistedOpen.Phi S.r (TK K) ε / TK K -
        (TwistedOpen.Phi S.r (TK K) ε / TK K - S.Delta⁻¹ * Gcesaro S ε K))
        atTop (𝓝 L) := by
      simpa using h1
    exact h2.congr' (Eventually.of_forall fun K => by ring)
  have hmul := hInv.const_mul S.Delta
  have hres : Tendsto (fun K : ℕ => S.Delta * (S.Delta⁻¹ * Gcesaro S ε K)) atTop
      (𝓝 (S.Delta * L)) := hmul
  refine hres.congr' (Eventually.of_forall fun K => ?_)
  field_simp [S.Delta_pos.ne']


lemma isBoundedTwist_iff (ε : Twist) : IsBoundedTwist ε ↔ BoundedTwist ε := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h
    refine ⟨max a 0, le_max_right _ _, fun n => ?_⟩
    have h1 : |ε n| ≤ a := ha ⟨n, rfl⟩
    exact le_trans h1 (le_max_left _ _)
  · rintro ⟨C, hC0, hC⟩
    exact ⟨C, fun b hb => by
      rw [Set.mem_range] at hb
      obtain ⟨n, rfl⟩ := hb
      exact hC n⟩

lemma W_eq_weighted :
    S.W = ∑' d : {d : Pt // IsReduced S.r S.Delta d}, wO S.r d.1 := by
  unfold TwistedOpen3.Setup.W
  let e : {d : Pt // S.Reduced d} ≃ {d : Pt // IsReduced S.r S.Delta d} :=
    Equiv.subtypeEquivRight (fun d => reduced_iff_isReduced S d)
  rw [← e.tsum_eq (fun d : {d : Pt // IsReduced S.r S.Delta d} => wO S.r d.1)]
  apply tsum_congr
  intro d
  have hval : (e d).1 = d.1 := rfl
  rw [hval, wO_eq_w S d.1]

lemma C0_eq_W :
    C0 S = 2 * zeta6 *
      (∑' d : {d : Pt // IsReduced S.r S.Delta d}, wO S.r d.1) := by
  rw [C0_eq S, W_eq_weighted S, zeta6_eq_Z6]

/-- `HasAmplitude` is equivalent to convergence of the Cesàro means of the shell sums,
with the factor `Δ`. -/
theorem hasAmplitude_iff_tendsto_G {ε : Twist} (hε : IsBoundedTwist ε) {L : ℝ} :
    HasAmplitude S.r ε L ↔
      Tendsto (fun K : ℕ => Gcesaro S ε K) atTop (𝓝 (S.Delta * L)) := by
  constructor
  · exact tendsto_G_of_hasAmplitude S hε
  · intro h
    have h' := hasAmplitude_of_tendsto_G S hε h
    have hcoef : S.Delta * L / S.Delta = L := by
      field_simp [S.Delta_pos.ne']
    rwa [hcoef] at h'

/-- Criterion for membership in `S` and the formula for the amplitude. -/
theorem mem_S_iff_gcesaro {ε : Twist} (hε : BoundedTwist ε) :
    ε ∈ TwistedOpen.S S.r ↔ ∃ L' : ℝ, Tendsto (fun K : ℕ => Gcesaro S ε K) atTop (𝓝 L') := by
  have hε' : IsBoundedTwist ε := (isBoundedTwist_iff ε).mpr hε
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨S.Delta * L, (hasAmplitude_iff_tendsto_G S hε' (L := L)).mp hL⟩
  · rintro ⟨L', hL'⟩
    have hcoef : S.Delta * (L' / S.Delta) = L' := by
      field_simp [S.Delta_pos.ne']
    refine ⟨L' / S.Delta, ?_⟩
    exact (hasAmplitude_iff_tendsto_G S hε' (L := L' / S.Delta)).mpr (by rwa [hcoef])

/-- If the Cesàro means of `G_ε` converge to `L'`, the amplitude is `Δ⁻¹ L'`. -/
theorem amplitude_eq_of_tendsto_G {ε : Twist} (hε : BoundedTwist ε) {L' : ℝ}
    (h : Tendsto (fun K : ℕ => Gcesaro S ε K) atTop (𝓝 L')) :
    HasAmplitude S.r ε (L' / S.Delta) := by
  exact hasAmplitude_of_tendsto_G S ((isBoundedTwist_iff ε).mpr hε) h

/-- Sharpness of the shell reduction: every bounded real sequence with `|x_k| ≤ M C_0`
is `G_ε(k)` for a twist `ε` with values in `[-M, M]`. -/
theorem sharpness (x : ℕ → ℝ) {M : ℝ}
    (hx : ∀ k : ℕ, |x k| ≤ M * C0 S) :
    ∃ ε : Twist, (∀ n : Pt, |ε n| ≤ M) ∧ IsBoundedTwist ε ∧
      ∀ k : ℕ, Gpaper S ε k = x k := by
  classical
  have hM : 0 ≤ M := by
    have h0 := hx 0
    have hC := C0_pos S
    nlinarith [abs_nonneg (x 0)]
  let ε : Twist := fun n =>
    if h : ∃ k : ℕ, n ∈ Epaper S k then x (Classical.choose h) / C0 S else 0
  have hεM : ∀ n : Pt, |ε n| ≤ M := by
    intro n
    by_cases h : ∃ k : ℕ, n ∈ Epaper S k
    · simp only [ε, dif_pos h]
      rw [abs_div, abs_of_pos (C0_pos S)]
      have hxC : |x (Classical.choose h)| ≤ M * C0 S := hx _
      exact (div_le_iff₀ (C0_pos S)).mpr (by nlinarith)
    · simp only [ε, dif_neg h, abs_zero]
      exact hM
  have hεbound : IsBoundedTwist ε := (isBoundedTwist_iff ε).mpr ⟨M, hM, hεM⟩
  refine ⟨ε, hεM, hεbound, fun k => ?_⟩
  have hconst : ∀ n : {n : Pt // n ∈ Epaper S k}, ε n.1 = x k / C0 S := by
    intro n
    have hn : n.1 ∈ Epaper S k := n.2
    have hex : ∃ k' : ℕ, n.1 ∈ Epaper S k' := ⟨k, hn⟩
    simp only [ε, dif_pos hex]
    have hs : Classical.choose hex = k := by
      obtain ⟨k0, hk0, huniq⟩ := shell_partition S (chamber_of_Epaper S hn) (n0_ne_zero_of_Epaper S hn)
      exact (huniq (Classical.choose hex) (Classical.choose_spec hex)).trans (huniq k hn).symm
    rw [hs]
  unfold Gpaper
  have hstep : (∑' n : {n : Pt // n ∈ Epaper S k},
        ε n.1 * (Q S.r n.1)⁻¹ ^ 3) =
      ∑' n : {n : Pt // n ∈ Epaper S k},
        (x k / C0 S) * (Q S.r n.1)⁻¹ ^ 3 := by
    apply tsum_congr
    intro n
    rw [hconst n]
  rw [hstep, tsum_mul_left, shell_mass S k]
  field_simp [C0_pos S |>.ne']



/-- The shell `E_k` written with the `IsReducedUV` form of the reduced condition
(`gcd(d₄,d₀)=1`, `d₀≥1`, `u d₀ ≤ v d₄`). -/
noncomputable def EpaperUV (k : ℕ) : Set Pt :=
  {n | ∃ d : Pt, IsReducedUV S.u S.v d ∧ ∃ m : ℕ, 1 ≤ m ∧
    (n = rayPoint m ((Mact S.D S.u S.v)^[k] d) ∨
     n = rayPoint m (sigma ((Mact S.D S.u S.v)^[k] d)))}

lemma EpaperUV_eq_Epaper (k : ℕ) : EpaperUV S k = Epaper S k := by
  ext n
  unfold EpaperUV Epaper
  constructor
  · rintro ⟨d, hd, m, hm, h⟩
    exact ⟨d, (isReduced_iff_isReducedUV S d).mpr hd, m, hm, h⟩
  · rintro ⟨d, hd, m, hm, h⟩
    exact ⟨d, (isReduced_iff_isReducedUV S d).mp hd, m, hm, h⟩

/-- Truncation bound stated for the shared `BoundedTwist` predicate. -/
theorem truncation_bound_bounded {ε : Twist} (hε : BoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    |TwistedOpen.Phi S.r T ε - Aeps ε -
        ∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k| ≤ C0 S * normInf ε :=
  truncation_bound S ((isBoundedTwist_iff ε).mpr hε) hT

/-- **Corollary `cor:shell`** (shell form): the shells are pairwise disjoint, partition the
chamber points with `n₀ ≠ 0`, each has total weight `C₀ = 2 ζ(6) W`, the shell sum equals the
weighted ladder sum, the truncation error is at most `C₀ ‖ε‖∞`, and membership in `S` is
equivalent to convergence of the Cesàro means of `G_ε`, with amplitude `Δ⁻¹` times the limit. -/
theorem cor_shell :
    (∀ k k' : ℕ, k ≠ k' → Disjoint (Epaper S k) (Epaper S k')) ∧
    (∀ n : Pt, (∃ k : ℕ, n ∈ Epaper S k) ↔ Chamber S.r n ∧ n.2 ≠ 0) ∧
    (∀ k : ℕ, (∑' n : {n : Pt // n ∈ Epaper S k}, (Q S.r n.1)⁻¹ ^ 3) = C0 S ∧
      C0 S = 2 * zeta6 * S.W) ∧
    (∀ (ε : Twist) (k : ℕ), IsBoundedTwist ε →
      Gpaper S ε k = ∑' d : {d : Pt // IsReduced S.r S.Delta d},
        wO S.r d.1 *
          TwistedOpen.gO (TwistedOpen.Mact S.D S.u S.v) TwistedOpen.sigma ε d.1 k) ∧
    (∀ {ε : Twist}, BoundedTwist ε → ∀ {T : ℝ}, 0 < T →
      |TwistedOpen.Phi S.r T ε - Aeps ε -
          ∑ k ∈ Finset.range (S.Nshell T), Gpaper S ε k| ≤ C0 S * normInf ε) ∧
    (∀ {ε : Twist}, BoundedTwist ε →
      (ε ∈ TwistedOpen.S S.r ↔
        ∃ L' : ℝ, Tendsto (fun K : ℕ => Gcesaro S ε K) atTop (𝓝 L')) ∧
      (∀ L', Tendsto (fun K : ℕ => Gcesaro S ε K) atTop (𝓝 L') →
        HasAmplitude S.r ε (L' / S.Delta))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k k' hkk'
    exact shell_disjoint S hkk'
  · intro n
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨chamber_of_Epaper S hk, n0_ne_zero_of_Epaper S hk⟩
    · rintro ⟨hn, hn0⟩
      obtain ⟨k, hk, _⟩ := shell_partition S hn hn0
      exact ⟨k, hk⟩
  · intro k
    exact ⟨shell_mass S k, by rw [C0_eq S, zeta6_eq_Z6]⟩
  · intro ε k hε
    exact Gpaper_eq_weighted S hε k
  · intro ε hε T hT
    exact truncation_bound_bounded S hε hT
  · intro ε hε
    exact ⟨mem_S_iff_gcesaro S hε, fun L' hL' => amplitude_eq_of_tendsto_G S hε hL'⟩

/-- **Remark `rem:shellmass`** (sharpness): every bounded sequence `x` with
`|x_k| ≤ M C₀` is `G_ε(k)` for some twist `ε` with values in `[-M, M]`. -/
theorem rem_shellmass (x : ℕ → ℝ) {M : ℝ} (hx : ∀ k : ℕ, |x k| ≤ M * C0 S) :
    ∃ ε : Twist, (∀ n : Pt, |ε n| ≤ M) ∧ IsBoundedTwist ε ∧
      ∀ k : ℕ, Gpaper S ε k = x k :=
  sharpness S x hx


/-- The shell sum written with `w = Q^{-3}`. -/
lemma Gpaper_eq_shell_w (ε : Twist) (k : ℕ) :
    Gpaper S ε k = ∑' n : {n : Pt // n ∈ Epaper S k}, ε n.1 * S.w n.1 := by
  unfold Gpaper
  apply tsum_congr
  intro n
  rw [← w_eq_inv_cube S n.1]

lemma shellEquiv_val (k : ℕ) (p : S.ShellIdx k) :
    (S.shellEquiv k p).1 = S.shellMap k p := rfl

/-- The `{±1}`-alphabet of Remark `rem:shellmass`, indexed by `O`, `m ≥ 1` and the two
mirror points. -/
noncomputable def alphabetK (k : ℕ) : Set ℝ :=
  {x | ∃ η : S.ShellIdx k → ℝ, (∀ p, η p = 1 ∨ η p = -1) ∧
    x = ∑' p : S.ShellIdx k,
      η p * (((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1)}

/-- For `{±1}`-valued twists the possible values of `G_ε(k)` fill the compact symmetric
alphabet of Remark `rem:shellmass`. -/
theorem alphabet_eq (k : ℕ) :
    {x : ℝ | ∃ ε : Twist, (∀ n : Pt, ε n = 1 ∨ ε n = -1) ∧ Gpaper S ε k = x} =
      alphabetK S k := by
  classical
  ext x
  constructor
  · rintro ⟨ε, hεpm, rfl⟩
    let η : S.ShellIdx k → ℝ := fun p => ε (S.shellMap k p)
    refine ⟨η, fun p => hεpm (S.shellMap k p), ?_⟩
    have h1 : Gpaper S ε k =
        ∑' n : {n : Pt // n ∈ Epaper S k}, ε n.1 * S.w n.1 := Gpaper_eq_shell_w S ε k
    have h2 : (∑' n : {n : Pt // n ∈ Epaper S k}, ε n.1 * S.w n.1) =
        ∑' p : S.ShellIdx k,
          ε (S.shellMap k p) * S.w (S.shellMap k p) := by
      rw [Epaper_eq_Ek S k]
      let f : {n : Pt // n ∈ S.Ek k} → ℝ := fun n => ε n.1 * S.w n.1
      rw [← (S.shellEquiv k).tsum_eq f]
      apply tsum_congr
      intro p
      simp only [f, shellEquiv_val S k p]
    rw [h1, h2]
    apply tsum_congr
    intro p
    rw [S.w_shellMap' k p]
  · rintro ⟨η, hηpm, rfl⟩
    let ε : Twist := fun n =>
      if h : ∃ p : S.ShellIdx k, S.shellMap k p = n then
        η (Classical.choose h)
      else 1
    have hεpm : ∀ n : Pt, ε n = 1 ∨ ε n = -1 := by
      intro n
      unfold ε
      by_cases h : ∃ p : S.ShellIdx k, S.shellMap k p = n
      · rw [dif_pos h]
        exact hηpm (Classical.choose h)
      · rw [dif_neg h]; left; rfl
    refine ⟨ε, hεpm, ?_⟩
    have hval : ∀ n : {n : Pt // n ∈ Epaper S k}, ∀ p : S.ShellIdx k,
        S.shellMap k p = n.1 → ε n.1 = η p := by
      intro n p hp
      have h : ∃ q : S.ShellIdx k, S.shellMap k q = n.1 := ⟨p, hp⟩
      unfold ε
      rw [dif_pos h]
      have hpq : Classical.choose h = p := by
        apply S.shellMap_inj k
        exact (Classical.choose_spec h).trans hp.symm
      rw [hpq]
    have h1 := Gpaper_eq_shell_w S ε k
    have h2 : (∑' n : {n : Pt // n ∈ Epaper S k}, ε n.1 * S.w n.1) =
        ∑' p : S.ShellIdx k,
          ε (S.shellMap k p) * S.w (S.shellMap k p) := by
      rw [Epaper_eq_Ek S k]
      let f : {n : Pt // n ∈ S.Ek k} → ℝ := fun n => ε n.1 * S.w n.1
      rw [← (S.shellEquiv k).tsum_eq f]
      apply tsum_congr
      intro p
      simp only [f, shellEquiv_val S k p]
    rw [h1, h2]
    apply tsum_congr
    intro p
    have hmem : S.shellMap k p ∈ Epaper S k := by
      rw [Epaper_eq_Ek S k]
      exact S.shellMap_mem k p
    have hp := hval ⟨S.shellMap k p, hmem⟩ p rfl
    rw [hp, S.w_shellMap' k p]

end T2
end TwistedOpen
open scoped BigOperators
open Filter

namespace TwistedOpen
namespace T7

open TwistedOpen3

/-- Polynomial growth bound with a real exponent, used in Theorem 8.1 and Corollary 8.2. -/
def PolyGrowth (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℝ, ∀ v : ℝ, |f v| ≤ C * (1 + |v|) ^ p

/-- Natural-exponent form of `PolyGrowth` (equivalent, used for internal reductions). -/
def PolyGrowthNat (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ v : ℝ, |f v| ≤ C * (1 + |v|) ^ p

lemma PolyGrowth.toNat {f : ℝ → ℝ} (hf : PolyGrowth f) : PolyGrowthNat f := by
  rcases hf with ⟨C, hC, p, hp⟩
  refine ⟨C, hC, ⌈max p 0⌉₊, fun v => ?_⟩
  have hbase : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
  have hle : p ≤ ((⌈max p 0⌉₊ : ℕ) : ℝ) :=
    le_trans (le_max_left p 0) (Nat.le_ceil (max p 0))
  calc |f v| ≤ C * (1 + |v|) ^ p := hp v
    _ ≤ C * (1 + |v|) ^ ((⌈max p 0⌉₊ : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hle) hC
    _ = C * (1 + |v|) ^ (⌈max p 0⌉₊) := by rw [Real.rpow_natCast]

lemma PolyGrowthNat.toPolyGrowth {f : ℝ → ℝ} (hf : PolyGrowthNat f) : PolyGrowth f := by
  rcases hf with ⟨C, hC, p, hp⟩
  refine ⟨C, hC, (p : ℝ), fun v => ?_⟩
  simpa [Real.rpow_natCast] using hp v

/-- The even part `f_e(v) = (f(v)+f(-v))/2`. -/
noncomputable def fe (f : ℝ → ℝ) (v : ℝ) : ℝ := (f v + f (-v)) / 2

/-- The number `K_d(T) = max(0, ceil((T - ϑ_d)/Δ))` of counted ladder steps. -/
noncomputable def Kd (S : TwistedOpen3.Setup) (T v : ℝ) : ℕ :=
  if 0 < (T - v) / S.Delta then Nat.ceil ((T - v) / S.Delta) else 0

lemma lt_Kd_iff (S : TwistedOpen3.Setup) {T v : ℝ} (k : ℕ) :
    k < Kd S T v ↔ v + (k : ℝ) * S.Delta < T := by
  unfold Kd
  have hΔ := S.Delta_pos
  by_cases hpos : 0 < (T - v) / S.Delta
  · rw [if_pos hpos, Nat.lt_ceil, lt_div_iff₀ hΔ]
    constructor <;> intro h <;> linarith
  · rw [if_neg hpos]
    have hle' : T - v ≤ 0 := by
      by_contra h
      push_neg at h
      exact hpos (div_pos h hΔ)
    constructor
    · intro h; omega
    · intro h
      have hk : 0 ≤ (k : ℝ) * S.Delta := by positivity
      linarith

/-! ### The positive chamber indexed by the ladder -/

abbrev LadIdx (S : TwistedOpen3.Setup) :=
  {m : ℕ // 0 < m} × ℕ × {d : Pt // S.Reduced d}

abbrev AxS (S : TwistedOpen3.Setup) := {n : Pt // S.chamber n ∧ n.2 = 0}
abbrev PosS (S : TwistedOpen3.Setup) := {n : Pt // S.chamber n ∧ 0 < n.2}
abbrev NegS (S : TwistedOpen3.Setup) := {n : Pt // S.chamber n ∧ n.2 < 0}

noncomputable def posPoint (S : TwistedOpen3.Setup) (t : LadIdx S) : Pt :=
  TwistedOpen3.scale (t.1.1 : ℤ) (S.Mpow t.2.1 t.2.2.1)

noncomputable def toLadder (S : TwistedOpen3.Setup) (t : LadIdx S) :
    {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d} :=
  (⟨(t.1.1 : ℤ), by exact_mod_cast t.1.2⟩, t.2.1, t.2.2)

lemma posPoint_eq_ladderPoint (S : TwistedOpen3.Setup) (t : LadIdx S) :
    posPoint S t = S.ladderPoint (toLadder S t) := rfl

lemma posPoint_chamber (S : TwistedOpen3.Setup) (t : LadIdx S) :
    S.chamber (posPoint S t) := by
  unfold posPoint
  refine (S.chamber_scale ?_).mpr (S.chamber_Mpow t.2.1 (S.reduced_chamber t.2.2.2))
  exact_mod_cast t.1.2

lemma posPoint_second_pos (S : TwistedOpen3.Setup) (t : LadIdx S) :
    0 < (posPoint S t).2 := by
  unfold posPoint TwistedOpen3.scale
  exact mul_pos (by exact_mod_cast t.1.2) (S.Mpow_second_pos t.2.1 t.2.2.2)

noncomputable def posLadderEquiv (S : TwistedOpen3.Setup) :
    LadIdx S ≃ PosS S := by
  refine Equiv.ofBijective
    (fun t : LadIdx S => ⟨posPoint S t, posPoint_chamber S t, posPoint_second_pos S t⟩) ?_
  constructor
  · intro t u h
    have hpt : posPoint S t = posPoint S u := congrArg Subtype.val h
    have hlad : S.ladderPoint (toLadder S t) = S.ladderPoint (toLadder S u) := by
      simpa [posPoint_eq_ladderPoint] using hpt
    have huniq := S.ladderRep_pos_unique (n := S.ladderPoint (toLadder S u)) hlad rfl
    rcases t with ⟨⟨m, hm⟩, k, d⟩
    rcases u with ⟨⟨m', hm'⟩, k', d'⟩
    simp only [toLadder, Prod.mk.injEq, Subtype.mk.injEq] at huniq
    rcases huniq with ⟨hm_eq, hk_eq, hd_eq⟩
    have hm_nat : m = m' := by exact_mod_cast hm_eq
    subst hm_nat
    subst hk_eq
    subst hd_eq
    rfl
  · intro x
    rcases x with ⟨n, hch, hpos⟩
    obtain ⟨t0, ht0, _⟩ := S.ladder_decomp_pos hch hpos
    rcases t0 with ⟨⟨m, hm⟩, k, ⟨d, hd⟩⟩
    have hmn : 0 < m.toNat := by
      have : (0 : ℤ) < (m.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hm.le]; exact hm
      exact_mod_cast this
    refine ⟨(⟨m.toNat, hmn⟩, k, ⟨d, hd⟩), ?_⟩
    apply Subtype.ext
    change posPoint S (⟨m.toNat, hmn⟩, k, ⟨d, hd⟩) = n
    unfold posPoint
    have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
    rw [hcast]
    simpa [TwistedOpen3.Setup.ladderPoint] using ht0

noncomputable def sigNegEquiv (S : TwistedOpen3.Setup) : NegS S ≃ PosS S where
  toFun x := ⟨TwistedOpen3.sig x.1, (S.chamber_sig_iff x.1).mpr x.2.1, by
    simp only [TwistedOpen3.sig]
    linarith [x.2.2]⟩
  invFun x := ⟨TwistedOpen3.sig x.1, (S.chamber_sig_iff x.1).mpr x.2.1, by
    simp only [TwistedOpen3.sig]
    linarith [x.2.2]⟩
  left_inv x := by
    apply Subtype.ext
    simp [TwistedOpen3.Setup.sig_sig]
  right_inv x := by
    apply Subtype.ext
    simp [TwistedOpen3.Setup.sig_sig]

noncomputable def sumToChamber (S : TwistedOpen3.Setup) :
    (AxS S ⊕ PosS S) ⊕ NegS S → {n : Pt // S.chamber n}
  | Sum.inl (Sum.inl x) => ⟨x.1, x.2.1⟩
  | Sum.inl (Sum.inr x) => ⟨x.1, x.2.1⟩
  | Sum.inr x => ⟨x.1, x.2.1⟩

noncomputable def chamberToSum (S : TwistedOpen3.Setup)
    (x : {n : Pt // S.chamber n}) : (AxS S ⊕ PosS S) ⊕ NegS S := by
  by_cases h0 : x.1.2 = 0
  · exact Sum.inl (Sum.inl ⟨x.1, x.2, h0⟩)
  · by_cases hp : 0 < x.1.2
    · exact Sum.inl (Sum.inr ⟨x.1, x.2, hp⟩)
    · exact Sum.inr ⟨x.1, x.2, by omega⟩

noncomputable def chamberSplitEquiv (S : TwistedOpen3.Setup) :
    (AxS S ⊕ PosS S) ⊕ NegS S ≃ {n : Pt // S.chamber n} where
  toFun := sumToChamber S
  invFun := chamberToSum S
  left_inv := by
    intro y
    rcases y with (y | y) | y
    · rcases y with ⟨x, hch, h0⟩
      simp only [sumToChamber, chamberToSum]
      simp [h0]
    · rcases y with ⟨x, hch, hp⟩
      simp only [sumToChamber, chamberToSum]
      have h0 : x.2 ≠ 0 := by omega
      simp [h0, hp]
    · rcases y with ⟨x, hch, hn⟩
      simp only [sumToChamber, chamberToSum]
      have h0 : x.2 ≠ 0 := by omega
      have hp : ¬ 0 < x.2 := by omega
      simp [h0, hp]
  right_inv := by
    intro x
    simp only [sumToChamber, chamberToSum]
    by_cases h0 : x.1.2 = 0
    · simp [h0]
    · by_cases hp : 0 < x.1.2
      · simp [h0, hp]
      · simp [h0, hp]

lemma tsum_chamber_split (S : TwistedOpen3.Setup) {f : Pt → ℝ}
    (hf : Summable (fun n : Pt => |f n|))
    (hch : ∀ n, f n ≠ 0 → S.chamber n) :
    (∑' n : Pt, f n) =
      (∑' x : AxS S, f x.1) + (∑' x : PosS S, f x.1) + (∑' x : NegS S, f x.1) := by
  classical
  have hs : Function.support f ⊆ {n : Pt | S.chamber n} := by
    intro n hn
    exact hch n (by simpa [Function.mem_support] using hn)
  have h1 : (∑' n : Pt, f n) = ∑' x : {n : Pt // S.chamber n}, f x.1 :=
    (tsum_subtype_eq_of_support_subset hs).symm
  have habs_ch : Summable (fun x : {n : Pt // S.chamber n} => |f x.1|) :=
    hf.subtype _
  have habs_sum : Summable (fun y : (AxS S ⊕ PosS S) ⊕ NegS S =>
      |f (chamberSplitEquiv S y).1|) := by
    exact (Equiv.summable_iff (f := fun x : {n : Pt // S.chamber n} => |f x.1|)
      (chamberSplitEquiv S)).mpr habs_ch
  have hsumm_sum : Summable (fun y : (AxS S ⊕ PosS S) ⊕ NegS S =>
      f (chamberSplitEquiv S y).1) := Summable.of_abs habs_sum
  have hleft : Summable (fun y : AxS S ⊕ PosS S =>
      f (chamberSplitEquiv S (Sum.inl y)).1) :=
    hsumm_sum.comp_injective Sum.inl_injective
  have hright : Summable (fun y : NegS S =>
      f (chamberSplitEquiv S (Sum.inr y)).1) :=
    hsumm_sum.comp_injective Sum.inr_injective
  have h2 : (∑' x : {n : Pt // S.chamber n}, f x.1) =
      ∑' y : (AxS S ⊕ PosS S) ⊕ NegS S, f (chamberSplitEquiv S y).1 :=
    (Equiv.tsum_eq (chamberSplitEquiv S) (fun x : {n : Pt // S.chamber n} => f x.1)).symm
  have hsplit1 : (∑' y : (AxS S ⊕ PosS S) ⊕ NegS S, f (chamberSplitEquiv S y).1) =
      (∑' y : AxS S ⊕ PosS S, f (chamberSplitEquiv S (Sum.inl y)).1) +
      (∑' y : NegS S, f (chamberSplitEquiv S (Sum.inr y)).1) :=
    Summable.tsum_sum hleft hright
  have hleftA : Summable (fun y : AxS S =>
      f (chamberSplitEquiv S (Sum.inl (Sum.inl y))).1) :=
    hleft.comp_injective Sum.inl_injective
  have hleftP : Summable (fun y : PosS S =>
      f (chamberSplitEquiv S (Sum.inl (Sum.inr y))).1) :=
    hleft.comp_injective Sum.inr_injective
  have hsplit2 : (∑' y : AxS S ⊕ PosS S, f (chamberSplitEquiv S (Sum.inl y)).1) =
      (∑' y : AxS S, f (chamberSplitEquiv S (Sum.inl (Sum.inl y))).1) +
      (∑' y : PosS S, f (chamberSplitEquiv S (Sum.inl (Sum.inr y))).1) :=
    Summable.tsum_sum hleftA hleftP
  have hA : (∑' y : AxS S, f (chamberSplitEquiv S (Sum.inl (Sum.inl y))).1) =
      ∑' y : AxS S, f y.1 := by apply tsum_congr; intro y; rfl
  have hP : (∑' y : PosS S, f (chamberSplitEquiv S (Sum.inl (Sum.inr y))).1) =
      ∑' y : PosS S, f y.1 := by apply tsum_congr; intro y; rfl
  have hN : (∑' y : NegS S, f (chamberSplitEquiv S (Sum.inr y)).1) =
      ∑' y : NegS S, f y.1 := by apply tsum_congr; intro y; rfl
  rw [h1, h2, hsplit1, hsplit2, hA, hP, hN]

end T7
end TwistedOpen

namespace TwistedOpen.T7
open TwistedOpen3

noncomputable def graphTerm (S : TwistedOpen3.Setup) (T : ℝ) (f : ℝ → ℝ) (n : Pt) : ℝ := by
  classical
  exact if S.chamber n ∧ |S.rap n| < T then f (S.rap n) * S.Qr n ^ (-3 : ℤ) else 0

lemma summable_graphTerm (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    Summable (fun n : Pt => |graphTerm S T f n|) := by
  classical
  rcases hf.toNat with ⟨C, hC, p, hp⟩
  have hC0 : 0 ≤ C * (1 + T) ^ p := by positivity
  let εT : Pt → ℝ := fun n => if S.chamber n ∧ |S.rap n| < T then f (S.rap n) else 0
  have hbound : TwistedOpen3.IsBoundedTwist εT := by
    refine ⟨C * (1 + T) ^ p, ?_⟩
    rintro y ⟨n, rfl⟩
    change |if S.chamber n ∧ |S.rap n| < T then f (S.rap n) else 0| ≤ C * (1 + T) ^ p
    by_cases hn : S.chamber n ∧ |S.rap n| < T
    · rw [if_pos hn]
      have hle : |S.rap n| ≤ T := le_of_lt hn.2
      have hbase : 1 + |S.rap n| ≤ 1 + T := by linarith
      have hpow : (1 + |S.rap n|) ^ p ≤ (1 + T) ^ p :=
        pow_le_pow_left₀ (by positivity) hbase p
      calc |f (S.rap n)| ≤ C * (1 + |S.rap n|) ^ p := hp _
        _ ≤ C * (1 + T) ^ p := mul_le_mul_of_nonneg_left hpow hC
    · rw [if_neg hn, abs_zero]
      exact hC0
  have hsumm := S.summable_phi hT hbound
  have hcongr : (fun n : Pt =>
      if S.chamber n ∧ |S.rap n| < T then εT n * S.Qr n ^ (-3 : ℤ) else 0) =
      graphTerm S T f := by
    funext n
    unfold graphTerm εT
    by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp [hn]
    · simp [hn]
  rw [hcongr] at hsumm
  exact hsumm.abs

lemma graphTerm_axis (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ)
    (m : ℕ) (hm : 0 < m) :
    graphTerm S T f ((m : ℤ), 0) = f 0 * (m : ℝ) ^ (-6 : ℤ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hch : S.chamber ((m : ℤ), 0) := by
    unfold TwistedOpen3.Setup.chamber
    simp only [Int.cast_zero, abs_zero, mul_zero]
    exact_mod_cast hm
  have hrap : S.rap ((m : ℤ), 0) = 0 := by
    unfold TwistedOpen3.Setup.rap
    simp
  unfold graphTerm
  rw [if_pos ⟨hch, by rw [hrap, abs_zero]; exact hT⟩, hrap]
  have hQ : S.Qr ((m : ℤ), 0) = (m : ℝ) ^ 2 := by
    unfold TwistedOpen3.Setup.Qr
    push_cast
    ring
  rw [hQ]
  have hz : ((m : ℝ) ^ 2) ^ (-3 : ℤ) = (m : ℝ) ^ (-6 : ℤ) := by
    have h3 : (((m : ℝ) ^ 2) ^ (-3 : ℤ)) = (((m : ℝ) ^ 2) ^ 3)⁻¹ := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have h6 : (m : ℝ) ^ (-6 : ℤ) = ((m : ℝ) ^ 6)⁻¹ := by
      rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [h3, h6]
    congr 1
    ring
  rw [hz]

lemma tsum_axis_graphTerm (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    (∑' x : AxS S, graphTerm S T f x.1) = f 0 * TwistedOpen3.Setup.Z6 := by
  classical
  have h1 : (∑' x : AxS S, graphTerm S T f x.1) =
      ∑' m : {m : ℕ // 0 < m}, graphTerm S T f ((S.axisEquiv m).1) :=
    (Equiv.tsum_eq (S.axisEquiv) (fun x : AxS S => graphTerm S T f x.1)).symm
  have h2 : (fun m : {m : ℕ // 0 < m} => graphTerm S T f ((S.axisEquiv m).1)) =
      (fun m : {m : ℕ // 0 < m} => f 0 * (m.1 : ℝ) ^ (-6 : ℤ)) := by
    funext m
    have hval : (S.axisEquiv m).1 = ((m.1 : ℤ), 0) := rfl
    rw [hval]
    exact graphTerm_axis S hT f m.1 m.2
  rw [h1, h2]
  rw [← Equiv.tsum_eq TwistedOpen3.natSuccEquiv
    (fun m : {m : ℕ // 0 < m} => f 0 * (m.1 : ℝ) ^ (-6 : ℤ))]
  have hterm : (fun n : ℕ => f 0 * (((TwistedOpen3.natSuccEquiv n).1 : ℕ) : ℝ) ^ (-6 : ℤ)) =
      (fun n : ℕ => f 0 * ((n : ℝ) + 1) ^ (-6 : ℤ)) := by
    funext n
    simp [TwistedOpen3.natSuccEquiv]
  rw [hterm, tsum_mul_left, TwistedOpen3.Setup.tsum_mterm_eq_Z6]

lemma graphTerm_posPoint (S : TwistedOpen3.Setup) (T : ℝ) (f : ℝ → ℝ) (t : LadIdx S) :
    graphTerm S T f (posPoint S t) =
      ((t.1.1 : ℕ) : ℝ) ^ (-6 : ℤ) *
        (if S.rap t.2.2.1 + (t.2.1 : ℝ) * S.Delta < T
          then f (S.rap t.2.2.1 + (t.2.1 : ℝ) * S.Delta) * S.w t.2.2.1
          else 0) := by
  classical
  set m : ℕ := t.1.1
  set k : ℕ := t.2.1
  set d : Pt := t.2.2.1
  have hd : S.Reduced d := t.2.2.2
  have hm : 0 < m := t.1.2
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hch : S.chamber (posPoint S t) := posPoint_chamber S t
  have hrap : S.rap (posPoint S t) = S.rap d + (k : ℝ) * S.Delta := by
    unfold posPoint
    rw [S.rap_scale hmZ, S.rap_Mpow k (S.reduced_chamber hd)]
  have hposrap : 0 ≤ S.rap d + (k : ℝ) * S.Delta := by
    have h1 := S.reduced_rap_pos hd
    have h2 : 0 ≤ (k : ℝ) * S.Delta :=
      mul_nonneg (Nat.cast_nonneg k) (le_of_lt S.Delta_pos)
    linarith
  have habs : |S.rap (posPoint S t)| = S.rap d + (k : ℝ) * S.Delta := by
    rw [hrap, abs_of_nonneg hposrap]
  have hQ : S.Qr d ≠ 0 := ne_of_gt (S.Qr_pos (S.reduced_chamber hd))
  have hw : S.Qr (posPoint S t) ^ (-3 : ℤ) = ((m : ℝ) ^ (-6 : ℤ)) * S.w d := by
    unfold posPoint
    rw [← S.w_eq_zpow]
    rw [S.w_scale hmZ (S.Mpow k d) (by rw [S.Qr_Mpow]; exact hQ), S.w_Mpow]
    simp only [Int.cast_natCast]
  unfold graphTerm
  by_cases hlt : S.rap d + (k : ℝ) * S.Delta < T
  · have hcond : S.chamber (posPoint S t) ∧ |S.rap (posPoint S t)| < T := by
      refine ⟨hch, ?_⟩
      rw [habs]
      exact hlt
    rw [if_pos hcond, if_pos hlt, hrap, hw]
    push_cast
    ring
  · have hcond : ¬ (S.chamber (posPoint S t) ∧ |S.rap (posPoint S t)| < T) := by
      intro h
      have h2 := h.2
      rw [habs] at h2
      exact hlt h2
    rw [if_neg hcond, if_neg hlt]
    ring

lemma summable_posLadder_abs (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    Summable (fun t : LadIdx S => |graphTerm S T f (posPoint S t)|) := by
  have hfabs := summable_graphTerm S hT hf
  have hsub : Summable (fun x : PosS S => |graphTerm S T f x.1|) :=
    hfabs.subtype (fun x : Pt => S.chamber x ∧ 0 < x.2)
  have he := (Equiv.summable_iff (f := fun x : PosS S => |graphTerm S T f x.1|)
    (posLadderEquiv S)).mpr hsub
  -- he : Summable ((fun x => |graphTerm ...|) ∘ posLadderEquiv)
  exact he

end TwistedOpen.T7

namespace TwistedOpen.T7
open TwistedOpen3

abbrev DIdx (S : TwistedOpen3.Setup) := {d : Pt // S.Reduced d}

noncomputable def Bfun (S : TwistedOpen3.Setup) (T : ℝ) (g : ℝ → ℝ) (q : ℕ × DIdx S) : ℝ := by
  classical
  exact if S.rap q.2.1 + (q.1 : ℝ) * S.Delta < T
    then g (S.rap q.2.1 + (q.1 : ℝ) * S.Delta) * S.w q.2.1 else 0

lemma polyGrowth_neg {f : ℝ → ℝ} (hf : PolyGrowth f) :
    PolyGrowth (fun v => f (-v)) := by
  rcases hf with ⟨C, hC, p, hp⟩
  refine ⟨C, hC, p, fun v => ?_⟩
  simpa using hp (-v)

lemma tsum_mPos_pow6 :
    (∑' m : {m : ℕ // 0 < m}, (m.1 : ℝ) ^ (-6 : ℤ)) = TwistedOpen3.Setup.Z6 := by
  rw [← Equiv.tsum_eq TwistedOpen3.natSuccEquiv
    (fun m : {m : ℕ // 0 < m} => (m.1 : ℝ) ^ (-6 : ℤ))]
  have hterm : (fun n : ℕ => (((TwistedOpen3.natSuccEquiv n).1 : ℕ) : ℝ) ^ (-6 : ℤ)) =
      (fun n : ℕ => ((n : ℝ) + 1) ^ (-6 : ℤ)) := by
    funext n
    simp [TwistedOpen3.natSuccEquiv]
  rw [hterm, TwistedOpen3.Setup.tsum_mterm_eq_Z6]

lemma summable_Bfun_pos (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    Summable (fun q : ℕ × DIdx S => |Bfun S T f q|) := by
  classical
  have hL := summable_posLadder_abs S hT hf
  have hL' : Summable (fun t : LadIdx S =>
      |((t.1.1 : ℕ) : ℝ) ^ (-6 : ℤ) * Bfun S T f t.2|) := by
    refine hL.congr (fun t => ?_)
    rw [graphTerm_posPoint]
    rfl
  let M0 : {m : ℕ // 0 < m} := ⟨1, by norm_num⟩
  have hfac := hL'.prod_factor M0
  refine hfac.congr (fun q => ?_)
  have h1 : (((M0.1 : ℕ) : ℝ) ^ (-6 : ℤ)) = 1 := by
    simp [M0]
  simp [h1]

lemma summable_Bfun_neg (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    Summable (fun q : ℕ × DIdx S => |Bfun S T (fun v => f (-v)) q|) :=
  summable_Bfun_pos S hT (polyGrowth_neg hf)

lemma tsum_pos_graphTerm (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    (∑' x : PosS S, graphTerm S T f x.1) =
      TwistedOpen3.Setup.Z6 * (∑' q : ℕ × DIdx S, Bfun S T f q) := by
  classical
  have hL := summable_posLadder_abs S hT hf
  have hposEq : (∑' x : PosS S, graphTerm S T f x.1) =
      ∑' t : LadIdx S, graphTerm S T f (posPoint S t) :=
    (Equiv.tsum_eq (posLadderEquiv S) (fun x : PosS S => graphTerm S T f x.1)).symm
  have hterm : (fun t : LadIdx S => graphTerm S T f (posPoint S t)) =
      (fun t : LadIdx S => ((t.1.1 : ℕ) : ℝ) ^ (-6 : ℤ) * Bfun S T f t.2) := by
    funext t
    rw [graphTerm_posPoint]
    unfold Bfun
    by_cases h : S.rap t.2.2.1 + (t.2.1 : ℝ) * S.Delta < T <;> simp [h]
  have hL' : Summable (fun t : LadIdx S =>
      |((t.1.1 : ℕ) : ℝ) ^ (-6 : ℤ) * Bfun S T f t.2|) := by
    refine hL.congr (fun t => ?_)
    rw [graphTerm_posPoint]
    rfl
  have hprod : Summable (fun t : LadIdx S =>
      ((t.1.1 : ℕ) : ℝ) ^ (-6 : ℤ) * Bfun S T f t.2) := Summable.of_abs hL'
  have hBabs := summable_Bfun_pos S hT hf
  have hB : Summable (fun q : ℕ × DIdx S => Bfun S T f q) := Summable.of_abs hBabs
  rw [hposEq, hterm]
  rw [Summable.tsum_prod hprod]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right, tsum_mPos_pow6]

lemma graphTerm_sig (S : TwistedOpen3.Setup) (T : ℝ) (f : ℝ → ℝ) (n : Pt) :
    graphTerm S T f (TwistedOpen3.sig n) =
      graphTerm S T (fun v => f (-v)) n := by
  classical
  unfold graphTerm
  by_cases hch : S.chamber n
  · have hch' : S.chamber (TwistedOpen3.sig n) := (S.chamber_sig_iff n).mpr hch
    have hrap := S.rap_sig hch
    have hQ := S.Qr_sig n
    by_cases ht : |S.rap n| < T
    · have ht' : |S.rap (TwistedOpen3.sig n)| < T := by rw [hrap, abs_neg]; exact ht
      have h1 : S.chamber (TwistedOpen3.sig n) ∧ |S.rap (TwistedOpen3.sig n)| < T := ⟨hch', ht'⟩
      have h2 : S.chamber n ∧ |S.rap n| < T := ⟨hch, ht⟩
      rw [if_pos h1, if_pos h2]
      simp [hrap, hQ]
    · have ht' : ¬ |S.rap (TwistedOpen3.sig n)| < T := by rwa [hrap, abs_neg]
      have h1 : ¬ (S.chamber (TwistedOpen3.sig n) ∧ |S.rap (TwistedOpen3.sig n)| < T) := by
        rintro ⟨_, h⟩; exact ht' h
      have h2 : ¬ (S.chamber n ∧ |S.rap n| < T) := by
        rintro ⟨_, h⟩; exact ht h
      rw [if_neg h1, if_neg h2]
  · have hch' : ¬ S.chamber (TwistedOpen3.sig n) := by
      intro h; exact hch ((S.chamber_sig_iff n).mp h)
    have h1 : ¬ (S.chamber (TwistedOpen3.sig n) ∧ |S.rap (TwistedOpen3.sig n)| < T) := by
      rintro ⟨h, _⟩; exact hch' h
    have h2 : ¬ (S.chamber n ∧ |S.rap n| < T) := by
      rintro ⟨h, _⟩; exact hch h
    rw [if_neg h1, if_neg h2]

lemma tsum_neg_graphTerm (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    (∑' x : NegS S, graphTerm S T f x.1) =
      TwistedOpen3.Setup.Z6 * (∑' q : ℕ × DIdx S, Bfun S T (fun v => f (-v)) q) := by
  classical
  have hsig : (∑' x : NegS S, graphTerm S T f x.1) =
      ∑' y : PosS S, graphTerm S T f (TwistedOpen3.sig y.1) :=
    (Equiv.tsum_eq (sigNegEquiv S).symm (fun x : NegS S => graphTerm S T f x.1)).symm
  have hcongr : (fun y : PosS S => graphTerm S T f (TwistedOpen3.sig y.1)) =
      (fun y : PosS S => graphTerm S T (fun v => f (-v)) y.1) := by
    funext y
    exact graphTerm_sig S T f y.1
  rw [hsig, hcongr]
  exact tsum_pos_graphTerm S hT (polyGrowth_neg hf)

noncomputable def Cfun (S : TwistedOpen3.Setup) (T : ℝ) (f : ℝ → ℝ) (q : ℕ × DIdx S) : ℝ := by
  classical
  exact if S.rap q.2.1 + (q.1 : ℝ) * S.Delta < T
    then fe f (S.rap q.2.1 + (q.1 : ℝ) * S.Delta) * S.w q.2.1 else 0

lemma Bfun_add_eq (S : TwistedOpen3.Setup) (T : ℝ) (f : ℝ → ℝ) (q : ℕ × DIdx S) :
    Bfun S T f q + Bfun S T (fun v => f (-v)) q = 2 * Cfun S T f q := by
  classical
  unfold Bfun Cfun fe
  by_cases h : S.rap q.2.1 + (q.1 : ℝ) * S.Delta < T <;> simp [h]
  ring

lemma tsum_pos_add_neg_graphTerm (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    (∑' x : PosS S, graphTerm S T f x.1) + (∑' x : NegS S, graphTerm S T f x.1) =
      2 * TwistedOpen3.Setup.Z6 * (∑' q : ℕ × DIdx S, Cfun S T f q) := by
  classical
  rw [tsum_pos_graphTerm S hT hf, tsum_neg_graphTerm S hT hf]
  have hBp_abs := summable_Bfun_pos S hT hf
  have hBm_abs := summable_Bfun_neg S hT hf
  have hBp : Summable (fun q : ℕ × DIdx S => Bfun S T f q) := Summable.of_abs hBp_abs
  have hBm : Summable (fun q : ℕ × DIdx S => Bfun S T (fun v => f (-v)) q) :=
    Summable.of_abs hBm_abs
  have hsum : (∑' q : ℕ × DIdx S, Bfun S T f q) +
      (∑' q : ℕ × DIdx S, Bfun S T (fun v => f (-v)) q) =
      2 * (∑' q : ℕ × DIdx S, Cfun S T f q) := by
    rw [← Summable.tsum_add hBp hBm]
    have hpt : (fun q : ℕ × DIdx S =>
        Bfun S T f q + Bfun S T (fun v => f (-v)) q) = fun q => 2 * Cfun S T f q := by
      funext q; exact Bfun_add_eq S T f q
    rw [hpt, tsum_mul_left]
  calc
    TwistedOpen3.Setup.Z6 * (∑' q : ℕ × DIdx S, Bfun S T f q) +
        TwistedOpen3.Setup.Z6 * (∑' q : ℕ × DIdx S, Bfun S T (fun v => f (-v)) q)
      = TwistedOpen3.Setup.Z6 * ((∑' q : ℕ × DIdx S, Bfun S T f q) +
          (∑' q : ℕ × DIdx S, Bfun S T (fun v => f (-v)) q)) := by ring
    _ = TwistedOpen3.Setup.Z6 * (2 * (∑' q : ℕ × DIdx S, Cfun S T f q)) := by rw [hsum]
    _ = 2 * TwistedOpen3.Setup.Z6 * (∑' q : ℕ × DIdx S, Cfun S T f q) := by ring

end TwistedOpen.T7

namespace TwistedOpen.T7
open TwistedOpen3

lemma summable_Cfun (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    Summable (fun q : ℕ × DIdx S => Cfun S T f q) := by
  classical
  have hBp : Summable (fun q : ℕ × DIdx S => Bfun S T f q) :=
    Summable.of_abs (summable_Bfun_pos S hT hf)
  have hBm : Summable (fun q : ℕ × DIdx S => Bfun S T (fun v => f (-v)) q) :=
    Summable.of_abs (summable_Bfun_neg S hT hf)
  have hadd := hBp.add hBm
  have hpt : (fun q : ℕ × DIdx S => Cfun S T f q) =
      fun q => (1 / 2 : ℝ) * (Bfun S T f q + Bfun S T (fun v => f (-v)) q) := by
    funext q
    rw [Bfun_add_eq]
    ring
  rw [hpt]
  exact hadd.mul_left (1 / 2 : ℝ)

lemma tsum_Cfun_eq (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    (∑' q : ℕ × DIdx S, Cfun S T f q) =
      ∑' d : DIdx S, S.w d.1 *
        ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
          fe f (S.rap d.1 + (k : ℝ) * S.Delta) := by
  classical
  let e := Equiv.prodComm (DIdx S) ℕ
  have hC : Summable (fun q : ℕ × DIdx S => Cfun S T f q) := summable_Cfun S hT hf
  have hC' : Summable (fun p : DIdx S × ℕ => Cfun S T f (e p)) :=
    (Equiv.summable_iff (f := Cfun S T f) e).mpr hC
  have h1 : (∑' q : ℕ × DIdx S, Cfun S T f q) =
      ∑' p : DIdx S × ℕ, Cfun S T f (e p) :=
    (Equiv.tsum_eq e (Cfun S T f)).symm
  rw [h1, Summable.tsum_prod hC']
  apply tsum_congr
  intro d
  have hinner : (∑' k : ℕ, Cfun S T f (e (d, k))) =
      ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
        fe f (S.rap d.1 + (k : ℝ) * S.Delta) * S.w d.1 := by
    have hsupp : ∀ k ∉ Finset.range (Kd S T (S.rap d.1)),
        Cfun S T f (e (d, k)) = 0 := by
      intro k hk
      have hknot : ¬ k < Kd S T (S.rap d.1) := by
        simpa [Finset.mem_range] using hk
      have hge : ¬ (S.rap d.1 + (k : ℝ) * S.Delta < T) := by
        rwa [← lt_Kd_iff S k]
      unfold Cfun
      simp [e, hge]
    rw [tsum_eq_sum hsupp]
    apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < Kd S T (S.rap d.1) := Finset.mem_range.mp hk
    have hcond : S.rap d.1 + (k : ℝ) * S.Delta < T := (lt_Kd_iff S k).mp hklt
    unfold Cfun
    simp [e, hcond]
  rw [hinner, ← Finset.sum_mul]
  ring

theorem graph_expansion (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n)) =
      f 0 * TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 *
          ∑' d : DIdx S, S.w d.1 *
            ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
              fe f (S.rap d.1 + (k : ℝ) * S.Delta) := by
  classical
  have hfabs := summable_graphTerm S hT hf
  have hsupp : ∀ n : Pt, graphTerm S T f n ≠ 0 → S.chamber n := by
    intro n hn
    by_contra h
    apply hn
    unfold graphTerm
    rw [if_neg]
    rintro ⟨hc, _⟩
    exact h hc
  have hsplit := tsum_chamber_split S hfabs hsupp
  have hvar : (fun n : Pt => f (TwistedOpen.vartheta S.r n)) = fun n => f (S.rap n) := rfl
  rw [hvar, ← TwistedOpen.T2.Phi_eq S T (fun n => f (S.rap n))]
  have hPhi : S.Phi T (fun n => f (S.rap n)) = ∑' n : Pt, graphTerm S T f n := rfl
  rw [hPhi, hsplit, tsum_axis_graphTerm S hT f]
  have h1 : (∑' x : PosS S, graphTerm S T f x.1) + (∑' x : NegS S, graphTerm S T f x.1) =
      2 * TwistedOpen3.Setup.Z6 *
        ∑' d : DIdx S, S.w d.1 *
          ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
            fe f (S.rap d.1 + (k : ℝ) * S.Delta) := by
    rw [tsum_pos_add_neg_graphTerm S hT hf, tsum_Cfun_eq S hT hf]
  calc
    f 0 * TwistedOpen3.Setup.Z6 +
        (∑' x : PosS S, graphTerm S T f x.1) + (∑' x : NegS S, graphTerm S T f x.1)
      = f 0 * TwistedOpen3.Setup.Z6 +
          ((∑' x : PosS S, graphTerm S T f x.1) + (∑' x : NegS S, graphTerm S T f x.1)) := by ring
    _ = f 0 * TwistedOpen3.Setup.Z6 +
          2 * TwistedOpen3.Setup.Z6 *
            ∑' d : DIdx S, S.w d.1 *
              ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
                fe f (S.rap d.1 + (k : ℝ) * S.Delta) := by rw [h1]

end TwistedOpen.T7

namespace TwistedOpen.T7
open TwistedOpen3
open scoped Interval

noncomputable def bvVar (g : ℝ → ℝ) : ℝ :=
  (eVariationOn g (Set.Ici 0)).toReal

lemma bvVar_nonneg (g : ℝ → ℝ) : 0 ≤ bvVar g := ENNReal.toReal_nonneg

lemma bv_abs_le {g : ℝ → ℝ} (hBV : BoundedVariationOn g (Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) : |g x| ≤ |g 0| + bvVar g := by
  have hdist := hBV.dist_le (x := x) (y := 0) (by simpa using hx) (by simp)
  rw [Real.dist_eq] at hdist
  change |g x| ≤ |g 0| + (eVariationOn g (Set.Ici 0)).toReal
  calc |g x| = |(g x - g 0) + g 0| := by ring_nf
    _ ≤ |g x - g 0| + |g 0| := abs_add_le _ _
    _ ≤ (eVariationOn g (Set.Ici 0)).toReal + |g 0| := by linarith
    _ = |g 0| + (eVariationOn g (Set.Ici 0)).toReal := by ring

lemma bv_intervalIntegrable {g : ℝ → ℝ} (hBV : BoundedVariationOn g (Set.Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable g MeasureTheory.volume a b := by
  classical
  obtain ⟨p, q, hp, hq, hf⟩ :=
    hBV.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  have hsub : Set.uIcc a b ⊆ Set.Ici 0 := by
    intro x hx
    rw [Set.mem_Ici]
    rcases (Set.mem_uIcc.mp hx) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact le_trans ha h1
    · exact le_trans hb h1
  have hpI : MonotoneOn p (Set.uIcc a b) := hp.mono hsub
  have hqI : MonotoneOn q (Set.uIcc a b) := hq.mono hsub
  have hpi : IntervalIntegrable p MeasureTheory.volume a b := hpI.intervalIntegrable
  have hqi : IntervalIntegrable q MeasureTheory.volume a b := hqI.intervalIntegrable
  rw [hf]
  exact hpi.sub hqi

lemma bv_integral_sub_const_bound {g : ℝ → ℝ} (hBV : BoundedVariationOn g (Set.Ici 0))
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    |(∫ t in c..d, g t) - (d - c) * g c|
      ≤ (d - c) * (eVariationOn g (Set.Icc c d)).toReal := by
  classical
  have hIcc : BoundedVariationOn g (Set.Icc c d) :=
    hBV.mono (by intro x hx; exact le_trans hc hx.1)
  have hgint : IntervalIntegrable g MeasureTheory.volume c d :=
    bv_intervalIntegrable hBV hc (le_trans hc hcd)
  have hcint : IntervalIntegrable (fun _ : ℝ => g c) MeasureTheory.volume c d :=
    intervalIntegrable_const
  have hint_sub : (∫ t in c..d, (g t - g c)) = (∫ t in c..d, g t) - (d - c) * g c := by
    rw [intervalIntegral.integral_sub hgint hcint, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hbound : |∫ t in c..d, (g t - g c)| ≤
      (eVariationOn g (Set.Icc c d)).toReal * (d - c) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => g t - g c) (a := c) (b := d) (C := (eVariationOn g (Set.Icc c d)).toReal) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at h
      simpa [mul_comm] using h
    · intro x hx
      rw [Real.norm_eq_abs]
      have hx' := hx
      rw [Set.uIoc_of_le hcd] at hx'
      have hxIcc : x ∈ Set.Icc c d := ⟨le_of_lt hx'.1, hx'.2⟩
      have hcIcc : c ∈ Set.Icc c d := ⟨le_rfl, hcd⟩
      have hdist := hIcc.dist_le hxIcc hcIcc
      rw [Real.dist_eq] at hdist
      exact hdist
  calc |(∫ t in c..d, g t) - (d - c) * g c|
      = |∫ t in c..d, (g t - g c)| := by rw [hint_sub]
    _ ≤ (eVariationOn g (Set.Icc c d)).toReal * (d - c) := hbound
    _ = (d - c) * (eVariationOn g (Set.Icc c d)).toReal := by ring

lemma bv_partition_variation_le {g : ℝ → ℝ} (hBV : BoundedVariationOn g (Set.Ici 0))
    {I : ℕ → ℝ} (hI : Monotone I) {n : ℕ} (h0 : 0 ≤ I 0) :
    (∑ k ∈ Finset.range n, (eVariationOn g (Set.Icc (I k) (I (k + 1)))).toReal)
      ≤ bvVar g := by
  classical
  have hsum := eVariationOn.sum' g hI (n := n)
  have hfin : ∀ k ∈ Finset.range n,
      eVariationOn g (Set.Icc (I k) (I (k + 1))) ≠ ⊤ := by
    intro k hk
    refine ne_top_of_le_ne_top hBV ?_
    apply eVariationOn.mono g
    intro x hx
    rw [Set.mem_Ici]
    have hk0 : 0 ≤ I k := le_trans h0 (hI (Nat.zero_le k))
    exact le_trans hk0 hx.1
  rw [← ENNReal.toReal_sum hfin]
  apply ENNReal.toReal_mono hBV
  rw [hsum]
  apply eVariationOn.mono g
  intro x hx
  rw [Set.mem_Ici]
  exact le_trans h0 hx.1

lemma BV_step_sum_bound (S : TwistedOpen3.Setup) {g : ℝ → ℝ}
    (hBV : BoundedVariationOn g (Set.Ici 0))
    {a : ℝ} (ha0 : 0 < a) (haΔ : a ≤ S.Delta) {T : ℝ} (hT : 0 < T) :
    |(∑ k ∈ Finset.range (Kd S T a), g (a + (k : ℝ) * S.Delta))
      - (1 / S.Delta) * (∫ t in a..T, g t)|
      ≤ |g 0| + 2 * bvVar g := by
  classical
  have hΔ := S.Delta_pos
  have hV := bvVar_nonneg g
  by_cases hTa : T ≤ a
  · have hK0 : Kd S T a = 0 := by
      by_contra hne
      have hpos : 0 < Kd S T a := Nat.pos_of_ne_zero hne
      have hlt := (lt_Kd_iff S 0).mp hpos
      simp only [Nat.cast_zero, zero_mul, add_zero] at hlt
      linarith
    rw [hK0]
    simp only [Finset.range_zero, Finset.sum_empty, zero_sub]
    have hI : IntervalIntegrable g MeasureTheory.volume T a :=
      bv_intervalIntegrable hBV hT.le (le_trans hT.le hTa)
    have hnorm : |∫ t in a..T, g t| ≤ (|g 0| + bvVar g) * (a - T) := by
      have hsym : (∫ t in a..T, g t) = -(∫ t in T..a, g t) := intervalIntegral.integral_symm T a
      rw [hsym, abs_neg]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := g) (a := T) (b := a) (C := |g 0| + bvVar g) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hTa)] at h
        exact h
      · intro x hx
        rw [Real.norm_eq_abs]
        apply bv_abs_le hBV
        have hx' := hx
        rw [Set.uIoc_of_le hTa] at hx'
        linarith [hx'.1]
    have hdiv : |(1 / S.Delta) * (∫ t in a..T, g t)| = (1 / S.Delta) * |∫ t in a..T, g t| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / S.Delta)]
    rw [abs_neg, hdiv]
    calc (1 / S.Delta) * |∫ t in a..T, g t|
        ≤ (1 / S.Delta) * ((|g 0| + bvVar g) * (a - T)) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ (1 / S.Delta) * ((|g 0| + bvVar g) * S.Delta) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = |g 0| + bvVar g := by field_simp [ne_of_gt hΔ]
      _ ≤ |g 0| + 2 * bvVar g := by linarith
  · push Not at hTa
    have hpos : 0 < (T - a) / S.Delta := div_pos (by linarith) hΔ
    have hKeq : Kd S T a = Nat.ceil ((T - a) / S.Delta) := by
      unfold Kd; rw [if_pos hpos]
    have hKpos : 0 < Kd S T a := by
      rw [hKeq]
      exact Nat.ceil_pos.mpr hpos
    have hTK : T ≤ a + (Kd S T a : ℝ) * S.Delta := by
      rw [hKeq]
      have hceil := Nat.le_ceil ((T - a) / S.Delta)
      have hmul := mul_le_mul_of_nonneg_right hceil hΔ.le
      rw [div_mul_cancel₀ _ (ne_of_gt hΔ)] at hmul
      linarith
    have hprev : a + ((Kd S T a - 1 : ℕ) : ℝ) * S.Delta < T := by
      have hlt : Kd S T a - 1 < Kd S T a := Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hKpos)
      have := (lt_Kd_iff S (Kd S T a - 1)).mp hlt
      exact this
    let K := Kd S T a
    let c : ℕ → ℝ := fun k => if k < K then a + (k : ℝ) * S.Delta else T
    have hKpos' : 0 < K := hKpos
    have hc0 : c 0 = a := by
      dsimp [c]
      rw [if_pos hKpos']
      norm_num
    have hcK : c K = T := by
      dsimp [c]
      rw [if_neg (lt_irrefl K)]
    have hck : ∀ k < K, c k = a + (k : ℝ) * S.Delta := by
      intro k hk; simp [c, hk]
    have hc_nonneg : ∀ k, 0 ≤ c k := by
      intro k
      unfold c
      by_cases hk : k < K
      · simp only [if_pos hk]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [mul_nonneg hk0 hΔ.le]
      · simp only [if_neg hk]; exact hT.le
    have hmono : Monotone c := by
      intro i j hij
      unfold c
      by_cases hi : i < K
      · by_cases hj : j < K
        · simp only [if_pos hi, if_pos hj]
          have hle : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
          nlinarith [mul_le_mul_of_nonneg_right hle hΔ.le]
        · simp only [if_pos hi, if_neg hj]
          have hi_le : i ≤ K - 1 := by omega
          have hiR : (i : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hi_le
          have hmul := mul_le_mul_of_nonneg_right hiR hΔ.le
          have := hprev
          linarith
      · have hj : ¬ j < K := by omega
        simp only [if_neg hi, if_neg hj]
        exact le_rfl
    have hint_each : ∀ k < K, IntervalIntegrable g MeasureTheory.volume (c k) (c (k + 1)) := by
      intro k hk
      exact bv_intervalIntegrable hBV (hc_nonneg k) (hc_nonneg (k + 1))
    have hpart := intervalIntegral.sum_integral_adjacent_intervals
      (f := g) (a := c) (n := K) hint_each
    have hpart' : (∑ k ∈ Finset.range K, ∫ t in c k..c (k + 1), g t) = ∫ t in a..T, g t := by
      rw [hpart, hc0, hcK]
    have hlen_nonneg : ∀ k ∈ Finset.range K, 0 ≤ c (k + 1) - c k := by
      intro k hk
      exact sub_nonneg.mpr (hmono (Nat.le_succ k))
    have hlen_le : ∀ k ∈ Finset.range K, c (k + 1) - c k ≤ S.Delta := by
      intro k hk
      have hkK : k < K := Finset.mem_range.mp hk
      unfold c
      have hk1 : k + 1 ≤ K := Nat.succ_le_of_lt hkK
      by_cases hlt : k + 1 < K
      · have hklt : k < K := by omega
        simp only [if_pos hklt, if_pos hlt]
        push_cast
        ring_nf
        exact le_rfl
      · have hklt : k < K := by omega
        have hkeq : k + 1 = K := by omega
        simp only [if_pos hklt, if_neg hlt]
        have hTK' : T ≤ a + (k : ℝ) * S.Delta + S.Delta := by
          have hKcast : (K : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hkeq.symm
          have hTK2 := hTK
          rw [hKcast] at hTK2
          linarith
        linarith
    have hsum_len : (∑ k ∈ Finset.range K, (c (k + 1) - c k)) = T - a := by
      have := Finset.sum_range_sub (fun k => c k) K
      calc (∑ k ∈ Finset.range K, (c (k + 1) - c k))
          = c K - c 0 := by simpa [Nat.succ_eq_add_one] using this
        _ = T - a := by rw [hcK, hc0]
    have hsum_var : (∑ k ∈ Finset.range K,
        (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal) ≤ bvVar g := by
      exact bv_partition_variation_le hBV hmono (by rw [hc0]; exact ha0.le)
    have hsum_delta : (∑ k ∈ Finset.range K, (S.Delta - (c (k + 1) - c k)))
          ≤ S.Delta := by
      rw [Finset.sum_sub_distrib]
      -- sum of constants = K * Delta
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_len]
      have hle : T - a ≤ (K : ℝ) * S.Delta := by linarith
      have hge : ((K : ℝ) - 1) * S.Delta < T - a := by
        have := hprev
        have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          have hsub := Nat.sub_add_cancel (Nat.succ_le_of_lt hKpos)
          have h' : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hsub
          linarith
        rw [hcast] at this
        linarith
      nlinarith
    have hterm_bound : ∀ k ∈ Finset.range K,
        |(∫ t in c k..c (k + 1), g t) - S.Delta * g (a + (k : ℝ) * S.Delta)|
          ≤ (c (k + 1) - c k) *
              (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal
            + (S.Delta - (c (k + 1) - c k)) * (|g 0| + bvVar g) := by
      intro k hk
      have hkK : k < K := Finset.mem_range.mp hk
      have hck_eq : c k = a + (k : ℝ) * S.Delta := hck k hkK
      have hlen0 := hlen_nonneg k hk
      have hlen1 := hlen_le k hk
      have hcd : c k ≤ c (k + 1) := by linarith
      have hcnonneg : 0 ≤ c k := hc_nonneg k
      rw [← hck_eq]
      have hbase := bv_integral_sub_const_bound hBV hcnonneg hcd
      have hrewrite : (∫ t in c k..c (k + 1), g t) - S.Delta * g (c k)
          = ((∫ t in c k..c (k + 1), g t) - (c (k + 1) - c k) * g (c k))
            + ((c (k + 1) - c k) - S.Delta) * g (c k) := by ring
      rw [hrewrite]
      calc |((∫ t in c k..c (k + 1), g t) - (c (k + 1) - c k) * g (c k))
            + ((c (k + 1) - c k) - S.Delta) * g (c k)|
          ≤ |((∫ t in c k..c (k + 1), g t) - (c (k + 1) - c k) * g (c k))|
            + |((c (k + 1) - c k) - S.Delta) * g (c k)| := abs_add_le _ _
        _ ≤ (c (k + 1) - c k) * (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal
            + (S.Delta - (c (k + 1) - c k)) * (|g 0| + bvVar g) := by
          refine add_le_add hbase ?_
          have habscoef : |(c (k + 1) - c k) - S.Delta| = S.Delta - (c (k + 1) - c k) := by
            rw [abs_of_nonpos (by linarith)]
            ring
          rw [abs_mul, habscoef]
          apply mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact bv_abs_le hBV hcnonneg
    have hsum_bound : |(∑ k ∈ Finset.range K, (∫ t in c k..c (k + 1), g t))
        - S.Delta * (∑ k ∈ Finset.range K, g (a + (k : ℝ) * S.Delta))|
        ≤ S.Delta * bvVar g + S.Delta * (|g 0| + bvVar g) := by
      have h1 : (∑ k ∈ Finset.range K, (∫ t in c k..c (k + 1), g t))
          - S.Delta * (∑ k ∈ Finset.range K, g (a + (k : ℝ) * S.Delta))
          = ∑ k ∈ Finset.range K,
              ((∫ t in c k..c (k + 1), g t) - S.Delta * g (a + (k : ℝ) * S.Delta)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [h1]
      calc |∑ k ∈ Finset.range K,
              ((∫ t in c k..c (k + 1), g t) - S.Delta * g (a + (k : ℝ) * S.Delta))|
          ≤ ∑ k ∈ Finset.range K,
              |(∫ t in c k..c (k + 1), g t) - S.Delta * g (a + (k : ℝ) * S.Delta)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K,
              ((c (k + 1) - c k) *
                  (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal
                + (S.Delta - (c (k + 1) - c k)) * (|g 0| + bvVar g)) :=
            Finset.sum_le_sum hterm_bound
        _ = (∑ k ∈ Finset.range K,
              (c (k + 1) - c k) * (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal)
            + (∑ k ∈ Finset.range K,
              (S.Delta - (c (k + 1) - c k)) * (|g 0| + bvVar g)) := by
            rw [Finset.sum_add_distrib]
        _ ≤ S.Delta * (∑ k ∈ Finset.range K,
              (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal)
            + (∑ k ∈ Finset.range K,
              (S.Delta - (c (k + 1) - c k))) * (|g 0| + bvVar g) := by
            have hA : (∑ k ∈ Finset.range K,
                (c (k + 1) - c k) * (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal)
                ≤ ∑ k ∈ Finset.range K,
                  S.Delta * (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal := by
              apply Finset.sum_le_sum
              intro k hk
              exact mul_le_mul_of_nonneg_right (hlen_le k hk) ENNReal.toReal_nonneg
            have hA' : (∑ k ∈ Finset.range K,
                (c (k + 1) - c k) * (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal)
                ≤ S.Delta * (∑ k ∈ Finset.range K,
                  (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal) := by
              calc (∑ k ∈ Finset.range K,
                  (c (k + 1) - c k) * (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal)
                  ≤ ∑ k ∈ Finset.range K,
                    S.Delta * (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal := hA
                _ = S.Delta * (∑ k ∈ Finset.range K,
                    (eVariationOn g (Set.Icc (c k) (c (k + 1)))).toReal) := by
                    rw [Finset.mul_sum]
            have hB : (∑ k ∈ Finset.range K,
                (S.Delta - (c (k + 1) - c k)) * (|g 0| + bvVar g))
                = (∑ k ∈ Finset.range K, (S.Delta - (c (k + 1) - c k))) * (|g 0| + bvVar g) := by
              rw [Finset.sum_mul]
            rw [hB]
            exact add_le_add hA' le_rfl
        _ ≤ S.Delta * bvVar g + S.Delta * (|g 0| + bvVar g) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hsum_var hΔ.le)
              (mul_le_mul_of_nonneg_right hsum_delta
                (add_nonneg (abs_nonneg (g 0)) hV))
    have hΔS_bound : |S.Delta * (∑ k ∈ Finset.range K, g (a + (k : ℝ) * S.Delta))
        - (∫ t in a..T, g t)|
        ≤ S.Delta * bvVar g + S.Delta * (|g 0| + bvVar g) := by
      have h := hsum_bound
      rw [hpart'] at h
      simpa [abs_sub_comm] using h
    have hmain : |(∑ k ∈ Finset.range K, g (a + (k : ℝ) * S.Delta))
        - (1 / S.Delta) * (∫ t in a..T, g t)|
        = (1 / S.Delta) * |S.Delta * (∑ k ∈ Finset.range K, g (a + (k : ℝ) * S.Delta))
          - (∫ t in a..T, g t)| := by
      have hne : S.Delta ≠ 0 := ne_of_gt hΔ
      rw [show (∑ k ∈ Finset.range K, g (a + (k : ℝ) * S.Delta))
            - (1 / S.Delta) * (∫ t in a..T, g t)
          = (1 / S.Delta) * (S.Delta * (∑ k ∈ Finset.range K, g (a + (k : ℝ) * S.Delta))
            - (∫ t in a..T, g t)) by field_simp [hne]; ring]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / S.Delta)]
    rw [hmain]
    calc (1 / S.Delta) * |S.Delta * (∑ k ∈ Finset.range K, g (a + (k : ℝ) * S.Delta))
          - (∫ t in a..T, g t)|
        ≤ (1 / S.Delta) *
            (S.Delta * bvVar g + S.Delta * (|g 0| + bvVar g)) :=
          mul_le_mul_of_nonneg_left hΔS_bound (by positivity)
      _ = |g 0| + 2 * bvVar g := by
          field_simp [ne_of_gt hΔ]
          ring

end TwistedOpen.T7

namespace TwistedOpen.T7
open TwistedOpen3

noncomputable def aEta (S : TwistedOpen3.Setup) : ℝ :=
  2 * TwistedOpen3.Setup.Z6 * S.W / S.Delta

lemma bv_intervalIntegral_abs_bound {g : ℝ → ℝ} (hBV : BoundedVariationOn g (Set.Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |∫ t in a..b, g t| ≤ |b - a| * (|g 0| + bvVar g) := by
  classical
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := g) (a := a) (b := b) (C := |g 0| + bvVar g) ?_
  · rw [Real.norm_eq_abs] at h
    linarith
  · intro x hx
    rw [Real.norm_eq_abs]
    apply bv_abs_le hBV
    by_cases hab : a ≤ b
    · rw [Set.uIoc_of_le hab] at hx
      linarith [hx.1]
    · have hba : b ≤ a := le_of_not_ge hab
      rw [Set.uIoc_comm, Set.uIoc_of_le hba] at hx
      linarith [hx.1]

lemma summable_w_mul_of_bound (S : TwistedOpen3.Setup) {x : DIdx S → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hx : ∀ d, |x d| ≤ C) :
    Summable (fun d : DIdx S => S.w d.1 * x d) := by
  classical
  refine Summable.of_norm_bounded (g := fun d : DIdx S => C * S.w d.1)
    (S.summable_w.mul_left C) ?_
  intro d
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.w_nonneg d)]
  calc S.w d.1 * |x d| ≤ S.w d.1 * C :=
        mul_le_mul_of_nonneg_left (hx d) (S.w_nonneg d)
    _ = C * S.w d.1 := by ring

lemma reduced_rap_pos_le (S : TwistedOpen3.Setup) (d : DIdx S) :
    0 < S.rap d.1 ∧ S.rap d.1 ≤ S.Delta :=
  ⟨S.reduced_rap_pos d.2, S.reduced_rap_le d.2⟩

lemma Kd_le_ceil (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T) (a : ℝ) (ha0 : 0 < a) :
    Kd S T a ≤ Nat.ceil (T / S.Delta) := by
  classical
  by_contra h
  have hlt : Nat.ceil (T / S.Delta) < Kd S T a := Nat.lt_of_not_ge h
  have hcond := (lt_Kd_iff S (Nat.ceil (T / S.Delta))).mp hlt
  have hceil := Nat.le_ceil (T / S.Delta)
  have hΔ := S.Delta_pos
  have hmul := mul_le_mul_of_nonneg_right hceil hΔ.le
  rw [div_mul_cancel₀ _ (ne_of_gt hΔ)] at hmul
  linarith

lemma cor_bv_explicit (S : TwistedOpen3.Setup) {f : ℝ → ℝ} (hf : PolyGrowth f)
    (hBV : BoundedVariationOn (fe f) (Set.Ici 0)) {T : ℝ} (hT : 0 < T) :
    |TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
        - aEta S * (∫ t in (0 : ℝ)..T, fe f t)
        - (f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
              (∑' d : DIdx S, S.w d.1 * (∫ t in (0 : ℝ)..(S.rap d.1), fe f t)))| 
      ≤ 2 * TwistedOpen3.Setup.Z6 * S.W * (|fe f 0| + 2 * bvVar (fe f)) := by
  classical
  let g : ℝ → ℝ := fe f
  let V : ℝ := bvVar g
  let E0 : ℝ := |g 0| + 2 * V
  let E1 : ℝ := |g 0| + V
  have hV : 0 ≤ V := bvVar_nonneg g
  have hE0 : 0 ≤ E0 := by positivity
  have hE1 : 0 ≤ E1 := by positivity
  let Sd : DIdx S → ℝ := fun d =>
    ∑ k ∈ Finset.range (Kd S T (S.rap d.1)), g (S.rap d.1 + (k : ℝ) * S.Delta)
  let Id : DIdx S → ℝ := fun d => ∫ t in (S.rap d.1)..T, g t
  let Jd : DIdx S → ℝ := fun d => ∫ t in (0 : ℝ)..(S.rap d.1), g t
  let err : DIdx S → ℝ := fun d => Sd d - (1 / S.Delta) * Id d
  -- Step 1: graph expansion
  have hgraph := graph_expansion S hT hf
  -- Step 2: uniform step sum error
  have hstep : ∀ d : DIdx S, |err d| ≤ E0 := by
    intro d
    have hbd := reduced_rap_pos_le S d
    have h := BV_step_sum_bound S hBV hbd.1 hbd.2 hT
    simpa [err, Sd, Id, E0, V, g, mul_comm] using h
  -- Step 3: summability of the pieces
  have hSd_bound : ∀ d : DIdx S, |Sd d| ≤
      (Nat.ceil (T / S.Delta) : ℝ) * E1 := by
    intro d
    have hbd := reduced_rap_pos_le S d
    have hKd := Kd_le_ceil S hT (S.rap d.1) hbd.1
    have hterm : ∀ k ∈ Finset.range (Kd S T (S.rap d.1)),
        |g (S.rap d.1 + (k : ℝ) * S.Delta)| ≤ E1 := by
      intro k hk
      apply bv_abs_le hBV
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hΔ := S.Delta_pos
      have hmul := mul_nonneg hk0 hΔ.le
      have hrap := hbd.1.le
      linarith
    calc |Sd d| ≤ ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
          |g (S.rap d.1 + (k : ℝ) * S.Delta)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (Kd S T (S.rap d.1)), E1 :=
          Finset.sum_le_sum hterm
      _ = (Kd S T (S.rap d.1) : ℝ) * E1 := by simp
      _ ≤ (Nat.ceil (T / S.Delta) : ℝ) * E1 := by
          apply mul_le_mul_of_nonneg_right _ hE1
          exact_mod_cast hKd
  have hId_bound : ∀ d : DIdx S, |Id d| ≤ (T + S.Delta) * E1 := by
    intro d
    have hbd := reduced_rap_pos_le S d
    have h := bv_intervalIntegral_abs_bound hBV hbd.1.le hT.le
    have habs : |T - S.rap d.1| ≤ T + S.Delta := by
      calc |T - S.rap d.1| = |T + (-(S.rap d.1))| := by ring_nf
        _ ≤ |T| + |-(S.rap d.1)| := abs_add_le _ _
        _ = T + S.rap d.1 := by
            rw [abs_of_pos hT, abs_neg, abs_of_pos hbd.1]
        _ ≤ T + S.Delta := by linarith [hbd.2]
    calc |Id d| ≤ |T - S.rap d.1| * E1 := by simpa [Id, E1, g] using h
      _ ≤ (T + S.Delta) * E1 := mul_le_mul_of_nonneg_right habs hE1
  have hJd_bound : ∀ d : DIdx S, |Jd d| ≤ S.Delta * E1 := by
    intro d
    have hbd := reduced_rap_pos_le S d
    have h := bv_intervalIntegral_abs_bound hBV (le_refl (0 : ℝ)) hbd.1.le
    have habs : |S.rap d.1 - 0| ≤ S.Delta := by
      rw [sub_zero, abs_of_pos hbd.1]
      exact hbd.2
    calc |Jd d| ≤ |S.rap d.1 - 0| * E1 := by simpa [Jd, E1, g] using h
      _ ≤ S.Delta * E1 := mul_le_mul_of_nonneg_right habs hE1
  have hSd_summ : Summable (fun d : DIdx S => S.w d.1 * Sd d) :=
    summable_w_mul_of_bound S (mul_nonneg (Nat.cast_nonneg _) hE1) hSd_bound
  have hId_summ : Summable (fun d : DIdx S => S.w d.1 * Id d) :=
    summable_w_mul_of_bound S (mul_nonneg (by linarith [S.Delta_pos, hT]) hE1) hId_bound
  have hJd_summ : Summable (fun d : DIdx S => S.w d.1 * Jd d) :=
    summable_w_mul_of_bound S (mul_nonneg S.Delta_pos.le hE1) hJd_bound
  have herr_summ : Summable (fun d : DIdx S => S.w d.1 * err d) :=
    summable_w_mul_of_bound S hE0 hstep
  -- Step 4: bound the weighted error sum
  have herr_bound : |∑' d : DIdx S, S.w d.1 * err d| ≤ E0 * S.W := by
    have hsumm_abs := herr_summ.abs
    have hmaj : Summable (fun d : DIdx S => E0 * S.w d.1) :=
      S.summable_w.mul_left E0
    have hnorm_summ : Summable (fun d : DIdx S => ‖S.w d.1 * err d‖) := by
      simpa only [Real.norm_eq_abs] using hsumm_abs
    have hnorm := norm_tsum_le_tsum_norm hnorm_summ
    calc |∑' d : DIdx S, S.w d.1 * err d|
        ≤ ∑' d : DIdx S, |S.w d.1 * err d| := by
          rw [← Real.norm_eq_abs]
          simpa only [Real.norm_eq_abs] using hnorm
      _ ≤ ∑' d : DIdx S, E0 * S.w d.1 := by
          apply Summable.tsum_le_tsum
          · intro d
            rw [abs_mul, abs_of_nonneg (S.w_nonneg d)]
            calc S.w d.1 * |err d| ≤ S.w d.1 * E0 :=
                  mul_le_mul_of_nonneg_left (hstep d) (S.w_nonneg d)
              _ = E0 * S.w d.1 := by ring
          · exact hsumm_abs
          · exact hmaj
      _ = E0 * S.W := by
          rw [tsum_mul_left]
          rfl
  -- Step 5: split Id = integral_0^T - Jd and sum
  have hId_eq : ∀ d : DIdx S, Id d = (∫ t in (0 : ℝ)..T, g t) - Jd d := by
    intro d
    have hbd := reduced_rap_pos_le S d
    have h0T : IntervalIntegrable g MeasureTheory.volume 0 T :=
      bv_intervalIntegrable hBV le_rfl hT.le
    have h0a : IntervalIntegrable g MeasureTheory.volume 0 (S.rap d.1) :=
      bv_intervalIntegrable hBV le_rfl hbd.1.le
    have h := intervalIntegral.integral_interval_sub_left (f := g) h0T h0a
    exact h.symm
  let IT : ℝ := ∫ t in (0 : ℝ)..T, g t
  have hA_summ : Summable (fun d : DIdx S => ((1 / S.Delta) * IT) * S.w d.1) := by
    have := S.summable_w.mul_left (((1 / S.Delta) * IT))
    simpa [mul_comm] using this
  have hB_summ : Summable (fun d : DIdx S => (1 / S.Delta) * (S.w d.1 * Jd d)) :=
    hJd_summ.mul_left (1 / S.Delta)
  have hSsum_decomp : (∑' d : DIdx S, S.w d.1 * Sd d) =
      ((1 / S.Delta) * IT) * S.W - (1 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)
        + (∑' d : DIdx S, S.w d.1 * err d) := by
    have h1sum : (∑' d : DIdx S, S.w d.1 * Sd d) =
        ∑' d : DIdx S, ((((1 / S.Delta) * IT) * S.w d.1)
          - (1 / S.Delta) * (S.w d.1 * Jd d) + S.w d.1 * err d) := by
      apply tsum_congr
      intro d
      have h := hId_eq d
      dsimp [err]
      rw [h]
      ring
    rw [h1sum]
    have hAB : Summable (fun d : DIdx S =>
        (((1 / S.Delta) * IT) * S.w d.1) - (1 / S.Delta) * (S.w d.1 * Jd d)) :=
      hA_summ.sub hB_summ
    have hadd := Summable.tsum_add hAB herr_summ
    rw [hadd]
    have hA_eq : (∑' d : DIdx S, (((1 / S.Delta) * IT) * S.w d.1)) =
        ((1 / S.Delta) * IT) * S.W := by
      rw [tsum_mul_left]
      rfl
    have hB_eq : (∑' d : DIdx S, (1 / S.Delta) * (S.w d.1 * Jd d)) =
        (1 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d) := by
      rw [tsum_mul_left]
    rw [Summable.tsum_sub hA_summ hB_summ, hA_eq, hB_eq]
  -- Step 6: conclude
  have hgraph' : TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n)) =
      f 0 * TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 *
        (∑' d : DIdx S, S.w d.1 * Sd d) := by
    simpa [Sd, g] using hgraph
  have hmain : TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
        - aEta S * (∫ t in (0 : ℝ)..T, fe f t)
        - (f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
              (∑' d : DIdx S, S.w d.1 * (∫ t in (0 : ℝ)..(S.rap d.1), fe f t)))
      = 2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d) := by
    rw [hgraph']
    have hJ : (∑' d : DIdx S, S.w d.1 * Jd d) =
        ∑' d : DIdx S, S.w d.1 * (∫ t in (0 : ℝ)..(S.rap d.1), fe f t) := by
      rfl
    have hIT : IT = ∫ t in (0 : ℝ)..T, fe f t := rfl
    rw [← hJ, ← hIT, hSsum_decomp]
    unfold aEta
    ring
  rw [hmain]
  have hZ6 : 0 ≤ TwistedOpen3.Setup.Z6 := TwistedOpen3.Setup.Z6_pos.le
  have h2Z : 0 ≤ 2 * TwistedOpen3.Setup.Z6 := by positivity
  rw [abs_mul, abs_of_nonneg h2Z]
  calc (2 * TwistedOpen3.Setup.Z6) * |∑' d : DIdx S, S.w d.1 * err d|
      ≤ (2 * TwistedOpen3.Setup.Z6) * (E0 * S.W) :=
        mul_le_mul_of_nonneg_left herr_bound h2Z
    _ = 2 * TwistedOpen3.Setup.Z6 * S.W * (|fe f 0| + 2 * bvVar (fe f)) := by
        simp [E0, g, V]
        ring

end TwistedOpen.T7

namespace TwistedOpen.T7
open TwistedOpen3

/-- Exact telescoping identity of Corollary 8.2: if `f_e(v) = F(v+Δ) - F(v)` for `v ≥ 0`,
then the graph-twist expansion telescopes. -/
theorem cor_bv_exact (S : TwistedOpen3.Setup) {f F : ℝ → ℝ} (hf : PolyGrowth f)
    {T : ℝ} (hT : 0 < T)
    (hF : ∀ v : ℝ, 0 ≤ v → fe f v = F (v + S.Delta) - F v) :
    TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
      = f 0 * TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 *
          ∑' d : DIdx S, S.w d.1 *
            (F (S.rap d.1 + (Kd S T (S.rap d.1) : ℝ) * S.Delta) - F (S.rap d.1)) := by
  classical
  have hsum_eq : (∑' d : DIdx S, S.w d.1 *
        ∑ k ∈ Finset.range (Kd S T (S.rap d.1)), fe f (S.rap d.1 + (k : ℝ) * S.Delta)) =
      ∑' d : DIdx S, S.w d.1 *
        (F (S.rap d.1 + (Kd S T (S.rap d.1) : ℝ) * S.Delta) - F (S.rap d.1)) := by
    apply tsum_congr
    intro d
    congr 1
    let K := Kd S T (S.rap d.1)
    let a := S.rap d.1
    have hbd := reduced_rap_pos_le S d
    have hshift : (∑ k ∈ Finset.range K, fe f (a + (k : ℝ) * S.Delta)) =
        ∑ k ∈ Finset.range K,
          (F (a + ((k + 1 : ℕ) : ℝ) * S.Delta) - F (a + (k : ℝ) * S.Delta)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hv0 : 0 ≤ a + (k : ℝ) * S.Delta := by
        have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have hΔ := S.Delta_pos
        have hmul := mul_nonneg hk0 hΔ.le
        linarith [hbd.1]
      rw [hF _ hv0]
      push_cast
      ring
    rw [hshift]
    have htel := Finset.sum_range_sub (fun k : ℕ => F (a + (k : ℝ) * S.Delta)) K
    simpa [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using htel
  rw [graph_expansion S hT hf, hsum_eq]

end TwistedOpen.T7

namespace TwistedOpen.T7
open TwistedOpen3
open scoped Interval

lemma power_sum_step_bound (S : TwistedOpen3.Setup) (m : ℕ) {a T : ℝ} (hT : 0 < T)
    (ha0 : 0 < a) (haΔ : a ≤ S.Delta) :
    |(∑ k ∈ Finset.range (Kd S T a), (a + (k : ℝ) * S.Delta) ^ m)
      - (1 / S.Delta) * (∫ t in a..T, t ^ m)|
      ≤ 3 * (1 + S.Delta) ^ m * (1 + T) ^ m := by
  classical
  have hΔ := S.Delta_pos
  have hcont : Continuous fun t : ℝ => t ^ m := continuous_pow m
  have hint (x y : ℝ) : IntervalIntegrable (fun t : ℝ => t ^ m) MeasureTheory.volume x y :=
    hcont.intervalIntegrable x y
  have hΔm_nonneg : 0 ≤ S.Delta ^ m := pow_nonneg hΔ.le m
  have h1T_pos : 1 ≤ 1 + T := by linarith
  have h1T_pow_ge1 : 1 ≤ (1 + T) ^ m := one_le_pow₀ h1T_pos
  have hΔ_le : 0 ≤ (1 + S.Delta) ^ m := pow_nonneg (by linarith) m
  by_cases hTa : T ≤ a
  · have hK0 : Kd S T a = 0 := by
      by_contra hne
      have hpos : 0 < Kd S T a := Nat.pos_of_ne_zero hne
      have hlt := (lt_Kd_iff S 0).mp hpos
      simp only [Nat.cast_zero, zero_mul, add_zero] at hlt
      linarith
    rw [hK0]
    simp only [Finset.range_zero, Finset.sum_empty, zero_sub]
    have hbound : |∫ t in a..T, t ^ m| ≤ S.Delta ^ (m + 1) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ => t ^ m) (a := a) (b := T) (C := S.Delta ^ m) ?_
      · rw [Real.norm_eq_abs] at h
        have habs : |T - a| ≤ S.Delta := by
          rw [abs_of_nonpos (by linarith)]
          linarith
        calc |∫ t in a..T, t ^ m| ≤ S.Delta ^ m * |T - a| := h
          _ ≤ S.Delta ^ m * S.Delta := mul_le_mul_of_nonneg_left habs hΔm_nonneg
          _ = S.Delta ^ (m + 1) := by rw [mul_comm, ← pow_succ']
      · intro x hx
        rw [Real.norm_eq_abs]
        have hx' := hx
        have hxa : T ≤ a := hTa
        rw [Set.uIoc_comm, Set.uIoc_of_le hxa] at hx'
        have hx0 : 0 ≤ x := by linarith [hx'.1, hT.le]
        have hxle : x ≤ S.Delta := by linarith [hx'.2, haΔ]
        rw [abs_of_nonneg (pow_nonneg hx0 m)]
        exact pow_le_pow_left₀ hx0 hxle m
    have h1 : |(1 / S.Delta) * (∫ t in a..T, t ^ m)| =
        (1 / S.Delta) * |∫ t in a..T, t ^ m| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / S.Delta)]
    rw [abs_neg, h1]
    calc (1 / S.Delta) * |∫ t in a..T, t ^ m|
        ≤ (1 / S.Delta) * S.Delta ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = S.Delta ^ m := by
          field_simp [ne_of_gt hΔ]
          rw [pow_succ']
      _ ≤ (1 + S.Delta) ^ m := pow_le_pow_left₀ hΔ.le (by linarith) m
      _ ≤ 3 * (1 + S.Delta) ^ m * (1 + T) ^ m := by
          nlinarith [hΔ_le, h1T_pow_ge1]
  · push Not at hTa
    have hpos : 0 < (T - a) / S.Delta := div_pos (by linarith) hΔ
    have hKeq : Kd S T a = Nat.ceil ((T - a) / S.Delta) := by
      unfold Kd; rw [if_pos hpos]
    have hKpos : 0 < Kd S T a := by
      rw [hKeq]; exact Nat.ceil_pos.mpr hpos
    have hTK : T ≤ a + (Kd S T a : ℝ) * S.Delta := by
      rw [hKeq]
      have hceil := Nat.le_ceil ((T - a) / S.Delta)
      have hmul := mul_le_mul_of_nonneg_right hceil hΔ.le
      rw [div_mul_cancel₀ _ (ne_of_gt hΔ)] at hmul
      linarith
    have hKpos' : 0 < Kd S T a := hKpos
    let K := Kd S T a
    let c : ℕ → ℝ := fun k => if k < K then a + (k : ℝ) * S.Delta else T
    have hc0 : c 0 = a := by
      dsimp [c]; rw [if_pos hKpos']; norm_num
    have hcK : c K = T := by
      dsimp [c]; rw [if_neg (lt_irrefl K)]
    have hck : ∀ k < K, c k = a + (k : ℝ) * S.Delta := by
      intro k hk; dsimp [c]; rw [if_pos hk]
    have hc_nonneg : ∀ k, 0 ≤ c k := by
      intro k; dsimp [c]
      by_cases hk : k < K
      · rw [if_pos hk]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [mul_nonneg hk0 hΔ.le, ha0.le]
      · rw [if_neg hk]; exact hT.le
    have hck_lt_T : ∀ k < K, c k < T := by
      intro k hk
      have hlt := (lt_Kd_iff S k).mp hk
      rw [hck k hk]
      exact hlt
    have hmono : Monotone c := by
      intro i j hij
      dsimp [c]
      by_cases hi : i < K
      · by_cases hj : j < K
        · rw [if_pos hi, if_pos hj]
          have hle : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
          nlinarith [mul_le_mul_of_nonneg_right hle hΔ.le]
        · rw [if_pos hi, if_neg hj]
          have hlt := hck_lt_T i hi
          rw [hck i hi] at hlt
          linarith
      · have hj : ¬ j < K := by omega
        rw [if_neg hi, if_neg hj]
    have hpart := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t : ℝ => t ^ m) (a := c) (n := K)
      (fun k hk => hint (c k) (c (k + 1)))
    have hpart' : (∑ k ∈ Finset.range K, ∫ t in c k..c (k + 1), t ^ m) = ∫ t in a..T, t ^ m := by
      rw [hpart, hc0, hcK]
    have hlen_nonneg : ∀ k ∈ Finset.range K, 0 ≤ c (k + 1) - c k := by
      intro k hk; exact sub_nonneg.mpr (hmono (Nat.le_succ k))
    have hlen_le : ∀ k ∈ Finset.range K, c (k + 1) - c k ≤ S.Delta := by
      intro k hk
      have hkK : k < K := Finset.mem_range.mp hk
      dsimp [c]
      by_cases hlt : k + 1 < K
      · have hklt : k < K := by omega
        rw [if_pos hklt, if_pos hlt]
        push_cast
        ring_nf
        exact le_rfl
      · have hklt : k < K := by omega
        have hkeq : k + 1 = K := by omega
        rw [if_pos hklt, if_neg hlt]
        have hTK' : T ≤ a + (k : ℝ) * S.Delta + S.Delta := by
          have hKcast : (K : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hkeq.symm
          have hTK2 := hTK
          rw [hKcast] at hTK2
          linarith
        linarith
    have hsum_len : (∑ k ∈ Finset.range K, (c (k + 1) - c k)) = T - a := by
      have := Finset.sum_range_sub (fun k => c k) K
      calc (∑ k ∈ Finset.range K, (c (k + 1) - c k))
          = c K - c 0 := by simpa [Nat.succ_eq_add_one] using this
        _ = T - a := by rw [hcK, hc0]
    have hsum_delta : (∑ k ∈ Finset.range K, (S.Delta - (c (k + 1) - c k)))
          ≤ S.Delta := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_len]
      have hle : T - a ≤ (K : ℝ) * S.Delta := by linarith [hTK]
      have hge : ((K : ℝ) - 1) * S.Delta < T - a := by
        have hprev : a + ((K - 1 : ℕ) : ℝ) * S.Delta < T := by
          have hlt : K - 1 < K := Nat.sub_one_lt hKpos'.ne'
          have := (lt_Kd_iff S (K - 1)).mp hlt
          exact this
        have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          have hsub := Nat.sub_add_cancel (Nat.succ_le_of_lt hKpos')
          have h' : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hsub
          linarith
        rw [hcast] at hprev
        linarith
      nlinarith
    have hterm_bound : ∀ k ∈ Finset.range K,
        |(∫ t in c k..c (k + 1), t ^ m) - S.Delta * (c k) ^ m|
          ≤ (c (k + 1) - c k) * ((c (k + 1)) ^ m - (c k) ^ m)
            + (S.Delta - (c (k + 1) - c k)) * T ^ m := by
      intro k hk
      have hkK : k < K := Finset.mem_range.mp hk
      have hlen0 := hlen_nonneg k hk
      have hlen1 := hlen_le k hk
      have hcd : c k ≤ c (k + 1) := hmono (Nat.le_succ k)
      have hck0 := hc_nonneg k
      have hckle : c k ≤ T := (hck_lt_T k hkK).le
      have hckpow_le : (c k) ^ m ≤ T ^ m := pow_le_pow_left₀ hck0 hckle m
      have hstep := hlen_le k hk
      have hIntLower : (c (k + 1) - c k) * (c k) ^ m ≤ ∫ t in c k..c (k + 1), t ^ m := by
        have h := intervalIntegral.integral_mono_on hcd (intervalIntegrable_const)
          (hint (c k) (c (k + 1)))
          (fun x hx => by
            exact pow_le_pow_left₀ hck0 hx.1 m)
        rw [intervalIntegral.integral_const] at h
        simpa [smul_eq_mul] using h
      have hIntUpper : (∫ t in c k..c (k + 1), t ^ m) ≤
          (c (k + 1) - c k) * (c (k + 1)) ^ m := by
        have h := intervalIntegral.integral_mono_on hcd
          (hint (c k) (c (k + 1))) intervalIntegrable_const
          (fun x hx => by
            exact pow_le_pow_left₀ (le_trans hck0 hx.1) hx.2 m)
        rw [intervalIntegral.integral_const] at h
        simpa [smul_eq_mul] using h
      have hinner_nonneg : 0 ≤ (∫ t in c k..c (k + 1), t ^ m) - (c (k + 1) - c k) * (c k) ^ m := by
        linarith
      have hinner_le : (∫ t in c k..c (k + 1), t ^ m) - (c (k + 1) - c k) * (c k) ^ m
          ≤ (c (k + 1) - c k) * ((c (k + 1)) ^ m - (c k) ^ m) := by
        nlinarith [hIntUpper]
      have hrewrite : (∫ t in c k..c (k + 1), t ^ m) - S.Delta * (c k) ^ m
          = ((∫ t in c k..c (k + 1), t ^ m) - (c (k + 1) - c k) * (c k) ^ m)
            + ((c (k + 1) - c k) - S.Delta) * (c k) ^ m := by ring
      have hinner_abs : |(∫ t in c k..c (k + 1), t ^ m) - (c (k + 1) - c k) * (c k) ^ m|
          ≤ (c (k + 1) - c k) * ((c (k + 1)) ^ m - (c k) ^ m) := by
        rw [abs_of_nonneg hinner_nonneg]
        exact hinner_le
      have hcoef_abs : |((c (k + 1) - c k) - S.Delta) * (c k) ^ m|
          = (S.Delta - (c (k + 1) - c k)) * (c k) ^ m := by
        have hcoef : ((c (k + 1) - c k) - S.Delta) ≤ 0 := by linarith
        rw [abs_mul, abs_of_nonpos hcoef, abs_of_nonneg (pow_nonneg hck0 m)]
        ring
      rw [hrewrite]
      calc |((∫ t in c k..c (k + 1), t ^ m) - (c (k + 1) - c k) * (c k) ^ m)
            + ((c (k + 1) - c k) - S.Delta) * (c k) ^ m|
          ≤ |((∫ t in c k..c (k + 1), t ^ m) - (c (k + 1) - c k) * (c k) ^ m)|
            + |((c (k + 1) - c k) - S.Delta) * (c k) ^ m| := abs_add_le _ _
        _ ≤ (c (k + 1) - c k) * ((c (k + 1)) ^ m - (c k) ^ m)
            + (S.Delta - (c (k + 1) - c k)) * (c k) ^ m := by
            rw [hcoef_abs]
            exact add_le_add_left hinner_abs _
        _ ≤ (c (k + 1) - c k) * ((c (k + 1)) ^ m - (c k) ^ m)
            + (S.Delta - (c (k + 1) - c k)) * T ^ m := by
            have hnonneg : 0 ≤ S.Delta - (c (k + 1) - c k) := by linarith
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hckpow_le hnonneg)
    have hsum_bound : |(∑ k ∈ Finset.range K, ∫ t in c k..c (k + 1), t ^ m)
        - S.Delta * (∑ k ∈ Finset.range K, (c k) ^ m)|
        ≤ S.Delta * T ^ m + S.Delta * T ^ m := by
      have h1 : (∑ k ∈ Finset.range K, ∫ t in c k..c (k + 1), t ^ m)
          - S.Delta * (∑ k ∈ Finset.range K, (c k) ^ m)
          = ∑ k ∈ Finset.range K,
              ((∫ t in c k..c (k + 1), t ^ m) - S.Delta * (c k) ^ m) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [h1]
      calc |∑ k ∈ Finset.range K,
              ((∫ t in c k..c (k + 1), t ^ m) - S.Delta * (c k) ^ m)|
          ≤ ∑ k ∈ Finset.range K,
              |(∫ t in c k..c (k + 1), t ^ m) - S.Delta * (c k) ^ m| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K,
              ((c (k + 1) - c k) * ((c (k + 1)) ^ m - (c k) ^ m)
                + (S.Delta - (c (k + 1) - c k)) * T ^ m) :=
            Finset.sum_le_sum hterm_bound
        _ = (∑ k ∈ Finset.range K,
              (c (k + 1) - c k) * ((c (k + 1)) ^ m - (c k) ^ m))
            + (∑ k ∈ Finset.range K,
              (S.Delta - (c (k + 1) - c k)) * T ^ m) := by
            rw [Finset.sum_add_distrib]
        _ ≤ S.Delta * ((c K) ^ m - (c 0) ^ m)
            + (∑ k ∈ Finset.range K,
              (S.Delta - (c (k + 1) - c k))) * T ^ m := by
            have hfirst : (∑ k ∈ Finset.range K,
                (c (k + 1) - c k) * ((c (k + 1)) ^ m - (c k) ^ m))
                ≤ S.Delta * ((c K) ^ m - (c 0) ^ m) := by
              calc (∑ k ∈ Finset.range K,
                  (c (k + 1) - c k) * ((c (k + 1)) ^ m - (c k) ^ m))
                  ≤ ∑ k ∈ Finset.range K,
                    S.Delta * ((c (k + 1)) ^ m - (c k) ^ m) := by
                    apply Finset.sum_le_sum
                    intro k hk
                    exact mul_le_mul_of_nonneg_right (hlen_le k hk)
                      (sub_nonneg.mpr (pow_le_pow_left₀ (hc_nonneg k) (hmono (Nat.le_succ k)) m))
                _ = S.Delta * (∑ k ∈ Finset.range K,
                    ((c (k + 1)) ^ m - (c k) ^ m)) := by rw [Finset.mul_sum]
                _ = S.Delta * ((c K) ^ m - (c 0) ^ m) := by
                    congr 1
                    exact Finset.sum_range_sub (fun k => (c k) ^ m) K
            have hsecond : (∑ k ∈ Finset.range K,
                (S.Delta - (c (k + 1) - c k)) * T ^ m)
                = (∑ k ∈ Finset.range K, (S.Delta - (c (k + 1) - c k))) * T ^ m := by
              rw [Finset.sum_mul]
            rw [hsecond]
            exact add_le_add hfirst le_rfl
        _ ≤ S.Delta * T ^ m + S.Delta * T ^ m := by
            have hbase : (c K) ^ m - (c 0) ^ m ≤ T ^ m := by
              rw [hcK, hc0]
              have hsub : (T ^ m - a ^ m) ≤ T ^ m := by
                have := pow_nonneg ha0.le m
                linarith
              exact hsub
            have hfirst_le : S.Delta * ((c K) ^ m - (c 0) ^ m) ≤ S.Delta * T ^ m :=
              mul_le_mul_of_nonneg_left hbase hΔ.le
            have hsecond_le : (∑ k ∈ Finset.range K,
                (S.Delta - (c (k + 1) - c k))) * T ^ m ≤ S.Delta * T ^ m :=
              mul_le_mul_of_nonneg_right hsum_delta (pow_nonneg hT.le m)
            exact add_le_add hfirst_le hsecond_le
    have hΔS := hsum_bound
    rw [hpart'] at hΔS
    have hΔS' : |S.Delta * (∑ k ∈ Finset.range K, (c k) ^ m)
        - (∫ t in a..T, t ^ m)| ≤ S.Delta * T ^ m + S.Delta * T ^ m := by
      simpa [abs_sub_comm] using hΔS
    have hmain : |(∑ k ∈ Finset.range K, (a + (k : ℝ) * S.Delta) ^ m)
        - (1 / S.Delta) * (∫ t in a..T, t ^ m)|
        = (1 / S.Delta) * |S.Delta * (∑ k ∈ Finset.range K, (a + (k : ℝ) * S.Delta) ^ m)
          - (∫ t in a..T, t ^ m)| := by
      have hne : S.Delta ≠ 0 := ne_of_gt hΔ
      rw [show (∑ k ∈ Finset.range K, (a + (k : ℝ) * S.Delta) ^ m)
            - (1 / S.Delta) * (∫ t in a..T, t ^ m)
          = (1 / S.Delta) * (S.Delta * (∑ k ∈ Finset.range K, (a + (k : ℝ) * S.Delta) ^ m)
            - (∫ t in a..T, t ^ m)) by field_simp [hne]; ring]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / S.Delta)]
    have hc_sum : (∑ k ∈ Finset.range K, (c k) ^ m) =
        ∑ k ∈ Finset.range K, (a + (k : ℝ) * S.Delta) ^ m := by
      apply Finset.sum_congr rfl
      intro k hk
      exact congrArg (fun x => x ^ m) (hck k (Finset.mem_range.mp hk))
    rw [hmain, ← hc_sum]
    calc (1 / S.Delta) * |S.Delta * (∑ k ∈ Finset.range K, (c k) ^ m)
          - (∫ t in a..T, t ^ m)|
        ≤ (1 / S.Delta) * (S.Delta * T ^ m + S.Delta * T ^ m) :=
          mul_le_mul_of_nonneg_left hΔS' (by positivity)
      _ = 2 * T ^ m := by field_simp [ne_of_gt hΔ]; ring
      _ ≤ 3 * (1 + S.Delta) ^ m * (1 + T) ^ m := by
          have hTm : 0 ≤ T ^ m := pow_nonneg hT.le m
          have h1Δ : 1 ≤ (1 + S.Delta) ^ m := one_le_pow₀ (by linarith)
          have h3 : 3 ≤ 3 * (1 + S.Delta) ^ m := by nlinarith
          have hTm_le : T ^ m ≤ (1 + T) ^ m :=
            pow_le_pow_left₀ hT.le (by linarith) m
          nlinarith [hTm, h3, pow_nonneg (by linarith : 0 ≤ 1 + T) m]


lemma power_sum_step_bound_rpow (S : TwistedOpen3.Setup) (α : ℝ) (hα : 0 ≤ α) {a T : ℝ} (hT : 0 < T)
    (ha0 : 0 < a) (haΔ : a ≤ S.Delta) :
    |(∑ k ∈ Finset.range (Kd S T a), (a + (k : ℝ) * S.Delta) ^ α)
      - (1 / S.Delta) * (∫ t in a..T, t ^ α)|
      ≤ 3 * (1 + S.Delta) ^ α * (1 + T) ^ α := by
  classical
  have hΔ := S.Delta_pos
  have hcont : Continuous fun t : ℝ => t ^ α := Real.continuous_rpow_const hα
  have hint (x y : ℝ) : IntervalIntegrable (fun t : ℝ => t ^ α) MeasureTheory.volume x y :=
    hcont.intervalIntegrable x y
  have hΔm_nonneg : 0 ≤ S.Delta ^ α := Real.rpow_nonneg hΔ.le α
  have h1T_pos : 1 ≤ 1 + T := by linarith
  have h1T_pow_ge1 : 1 ≤ (1 + T) ^ α := Real.one_le_rpow h1T_pos hα
  have hΔ_le : 0 ≤ (1 + S.Delta) ^ α := Real.rpow_nonneg (by linarith) α
  by_cases hTa : T ≤ a
  · have hK0 : Kd S T a = 0 := by
      by_contra hne
      have hpos : 0 < Kd S T a := Nat.pos_of_ne_zero hne
      have hlt := (lt_Kd_iff S 0).mp hpos
      simp only [Nat.cast_zero, zero_mul, add_zero] at hlt
      linarith
    rw [hK0]
    simp only [Finset.range_zero, Finset.sum_empty, zero_sub]
    have hbound : |∫ t in a..T, t ^ α| ≤ S.Delta ^ (α + 1) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ => t ^ α) (a := a) (b := T) (C := S.Delta ^ α) ?_
      · rw [Real.norm_eq_abs] at h
        have habs : |T - a| ≤ S.Delta := by
          rw [abs_of_nonpos (by linarith)]
          linarith
        calc |∫ t in a..T, t ^ α| ≤ S.Delta ^ α * |T - a| := h
          _ ≤ S.Delta ^ α * S.Delta := mul_le_mul_of_nonneg_left habs hΔm_nonneg
          _ = S.Delta ^ (α + 1) := by rw [← Real.rpow_add_one (ne_of_gt hΔ)]
      · intro x hx
        rw [Real.norm_eq_abs]
        have hx' := hx
        have hxa : T ≤ a := hTa
        rw [Set.uIoc_comm, Set.uIoc_of_le hxa] at hx'
        have hx0 : 0 ≤ x := by linarith [hx'.1, hT.le]
        have hxle : x ≤ S.Delta := by linarith [hx'.2, haΔ]
        rw [abs_of_nonneg (Real.rpow_nonneg hx0 α)]
        exact Real.rpow_le_rpow hx0 hxle hα
    have h1 : |(1 / S.Delta) * (∫ t in a..T, t ^ α)| =
        (1 / S.Delta) * |∫ t in a..T, t ^ α| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / S.Delta)]
    rw [abs_neg, h1]
    calc (1 / S.Delta) * |∫ t in a..T, t ^ α|
        ≤ (1 / S.Delta) * S.Delta ^ (α + 1) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = S.Delta ^ α := by
          field_simp [ne_of_gt hΔ]
          rw [Real.rpow_add_one (ne_of_gt hΔ)]
          ring
      _ ≤ (1 + S.Delta) ^ α := Real.rpow_le_rpow hΔ.le (by linarith) hα
      _ ≤ 3 * (1 + S.Delta) ^ α * (1 + T) ^ α := by
          nlinarith [hΔ_le, h1T_pow_ge1]
  · push Not at hTa
    have hpos : 0 < (T - a) / S.Delta := div_pos (by linarith) hΔ
    have hKeq : Kd S T a = Nat.ceil ((T - a) / S.Delta) := by
      unfold Kd; rw [if_pos hpos]
    have hKpos : 0 < Kd S T a := by
      rw [hKeq]; exact Nat.ceil_pos.mpr hpos
    have hTK : T ≤ a + (Kd S T a : ℝ) * S.Delta := by
      rw [hKeq]
      have hceil := Nat.le_ceil ((T - a) / S.Delta)
      have hmul := mul_le_mul_of_nonneg_right hceil hΔ.le
      rw [div_mul_cancel₀ _ (ne_of_gt hΔ)] at hmul
      linarith
    have hKpos' : 0 < Kd S T a := hKpos
    let K := Kd S T a
    let c : ℕ → ℝ := fun k => if k < K then a + (k : ℝ) * S.Delta else T
    have hc0 : c 0 = a := by
      dsimp [c]; rw [if_pos hKpos']; norm_num
    have hcK : c K = T := by
      dsimp [c]; rw [if_neg (lt_irrefl K)]
    have hck : ∀ k < K, c k = a + (k : ℝ) * S.Delta := by
      intro k hk; dsimp [c]; rw [if_pos hk]
    have hc_nonneg : ∀ k, 0 ≤ c k := by
      intro k; dsimp [c]
      by_cases hk : k < K
      · rw [if_pos hk]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [mul_nonneg hk0 hΔ.le, ha0.le]
      · rw [if_neg hk]; exact hT.le
    have hck_lt_T : ∀ k < K, c k < T := by
      intro k hk
      have hlt := (lt_Kd_iff S k).mp hk
      rw [hck k hk]
      exact hlt
    have hmono : Monotone c := by
      intro i j hij
      dsimp [c]
      by_cases hi : i < K
      · by_cases hj : j < K
        · rw [if_pos hi, if_pos hj]
          have hle : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
          nlinarith [mul_le_mul_of_nonneg_right hle hΔ.le]
        · rw [if_pos hi, if_neg hj]
          have hlt := hck_lt_T i hi
          rw [hck i hi] at hlt
          linarith
      · have hj : ¬ j < K := by omega
        rw [if_neg hi, if_neg hj]
    have hpart := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t : ℝ => t ^ α) (a := c) (n := K)
      (fun k hk => hint (c k) (c (k + 1)))
    have hpart' : (∑ k ∈ Finset.range K, ∫ t in c k..c (k + 1), t ^ α) = ∫ t in a..T, t ^ α := by
      rw [hpart, hc0, hcK]
    have hlen_nonneg : ∀ k ∈ Finset.range K, 0 ≤ c (k + 1) - c k := by
      intro k hk; exact sub_nonneg.mpr (hmono (Nat.le_succ k))
    have hlen_le : ∀ k ∈ Finset.range K, c (k + 1) - c k ≤ S.Delta := by
      intro k hk
      have hkK : k < K := Finset.mem_range.mp hk
      dsimp [c]
      by_cases hlt : k + 1 < K
      · have hklt : k < K := by omega
        rw [if_pos hklt, if_pos hlt]
        push_cast
        ring_nf
        exact le_rfl
      · have hklt : k < K := by omega
        have hkeq : k + 1 = K := by omega
        rw [if_pos hklt, if_neg hlt]
        have hTK' : T ≤ a + (k : ℝ) * S.Delta + S.Delta := by
          have hKcast : (K : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hkeq.symm
          have hTK2 := hTK
          rw [hKcast] at hTK2
          linarith
        linarith
    have hsum_len : (∑ k ∈ Finset.range K, (c (k + 1) - c k)) = T - a := by
      have := Finset.sum_range_sub (fun k => c k) K
      calc (∑ k ∈ Finset.range K, (c (k + 1) - c k))
          = c K - c 0 := by simpa [Nat.succ_eq_add_one] using this
        _ = T - a := by rw [hcK, hc0]
    have hsum_delta : (∑ k ∈ Finset.range K, (S.Delta - (c (k + 1) - c k)))
          ≤ S.Delta := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_len]
      have hle : T - a ≤ (K : ℝ) * S.Delta := by linarith [hTK]
      have hge : ((K : ℝ) - 1) * S.Delta < T - a := by
        have hprev : a + ((K - 1 : ℕ) : ℝ) * S.Delta < T := by
          have hlt : K - 1 < K := Nat.sub_one_lt hKpos'.ne'
          have := (lt_Kd_iff S (K - 1)).mp hlt
          exact this
        have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          have hsub := Nat.sub_add_cancel (Nat.succ_le_of_lt hKpos')
          have h' : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hsub
          linarith
        rw [hcast] at hprev
        linarith
      nlinarith
    have hterm_bound : ∀ k ∈ Finset.range K,
        |(∫ t in c k..c (k + 1), t ^ α) - S.Delta * (c k) ^ α|
          ≤ (c (k + 1) - c k) * ((c (k + 1)) ^ α - (c k) ^ α)
            + (S.Delta - (c (k + 1) - c k)) * T ^ α := by
      intro k hk
      have hkK : k < K := Finset.mem_range.mp hk
      have hlen0 := hlen_nonneg k hk
      have hlen1 := hlen_le k hk
      have hcd : c k ≤ c (k + 1) := hmono (Nat.le_succ k)
      have hck0 := hc_nonneg k
      have hckle : c k ≤ T := (hck_lt_T k hkK).le
      have hckpow_le : (c k) ^ α ≤ T ^ α := Real.rpow_le_rpow hck0 hckle hα
      have hstep := hlen_le k hk
      have hIntLower : (c (k + 1) - c k) * (c k) ^ α ≤ ∫ t in c k..c (k + 1), t ^ α := by
        have h := intervalIntegral.integral_mono_on hcd (intervalIntegrable_const)
          (hint (c k) (c (k + 1)))
          (fun x hx => by
            exact Real.rpow_le_rpow hck0 hx.1 hα)
        rw [intervalIntegral.integral_const] at h
        simpa [smul_eq_mul] using h
      have hIntUpper : (∫ t in c k..c (k + 1), t ^ α) ≤
          (c (k + 1) - c k) * (c (k + 1)) ^ α := by
        have h := intervalIntegral.integral_mono_on hcd
          (hint (c k) (c (k + 1))) intervalIntegrable_const
          (fun x hx => by
            exact Real.rpow_le_rpow (le_trans hck0 hx.1) hx.2 hα)
        rw [intervalIntegral.integral_const] at h
        simpa [smul_eq_mul] using h
      have hinner_nonneg : 0 ≤ (∫ t in c k..c (k + 1), t ^ α) - (c (k + 1) - c k) * (c k) ^ α := by
        linarith
      have hinner_le : (∫ t in c k..c (k + 1), t ^ α) - (c (k + 1) - c k) * (c k) ^ α
          ≤ (c (k + 1) - c k) * ((c (k + 1)) ^ α - (c k) ^ α) := by
        nlinarith [hIntUpper]
      have hrewrite : (∫ t in c k..c (k + 1), t ^ α) - S.Delta * (c k) ^ α
          = ((∫ t in c k..c (k + 1), t ^ α) - (c (k + 1) - c k) * (c k) ^ α)
            + ((c (k + 1) - c k) - S.Delta) * (c k) ^ α := by ring
      have hinner_abs : |(∫ t in c k..c (k + 1), t ^ α) - (c (k + 1) - c k) * (c k) ^ α|
          ≤ (c (k + 1) - c k) * ((c (k + 1)) ^ α - (c k) ^ α) := by
        rw [abs_of_nonneg hinner_nonneg]
        exact hinner_le
      have hcoef_abs : |((c (k + 1) - c k) - S.Delta) * (c k) ^ α|
          = (S.Delta - (c (k + 1) - c k)) * (c k) ^ α := by
        have hcoef : ((c (k + 1) - c k) - S.Delta) ≤ 0 := by linarith
        rw [abs_mul, abs_of_nonpos hcoef, abs_of_nonneg (Real.rpow_nonneg hck0 α)]
        ring
      rw [hrewrite]
      calc |((∫ t in c k..c (k + 1), t ^ α) - (c (k + 1) - c k) * (c k) ^ α)
            + ((c (k + 1) - c k) - S.Delta) * (c k) ^ α|
          ≤ |((∫ t in c k..c (k + 1), t ^ α) - (c (k + 1) - c k) * (c k) ^ α)|
            + |((c (k + 1) - c k) - S.Delta) * (c k) ^ α| := abs_add_le _ _
        _ ≤ (c (k + 1) - c k) * ((c (k + 1)) ^ α - (c k) ^ α)
            + (S.Delta - (c (k + 1) - c k)) * (c k) ^ α := by
            rw [hcoef_abs]
            exact add_le_add_left hinner_abs _
        _ ≤ (c (k + 1) - c k) * ((c (k + 1)) ^ α - (c k) ^ α)
            + (S.Delta - (c (k + 1) - c k)) * T ^ α := by
            have hnonneg : 0 ≤ S.Delta - (c (k + 1) - c k) := by linarith
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hckpow_le hnonneg)
    have hsum_bound : |(∑ k ∈ Finset.range K, ∫ t in c k..c (k + 1), t ^ α)
        - S.Delta * (∑ k ∈ Finset.range K, (c k) ^ α)|
        ≤ S.Delta * T ^ α + S.Delta * T ^ α := by
      have h1 : (∑ k ∈ Finset.range K, ∫ t in c k..c (k + 1), t ^ α)
          - S.Delta * (∑ k ∈ Finset.range K, (c k) ^ α)
          = ∑ k ∈ Finset.range K,
              ((∫ t in c k..c (k + 1), t ^ α) - S.Delta * (c k) ^ α) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [h1]
      calc |∑ k ∈ Finset.range K,
              ((∫ t in c k..c (k + 1), t ^ α) - S.Delta * (c k) ^ α)|
          ≤ ∑ k ∈ Finset.range K,
              |(∫ t in c k..c (k + 1), t ^ α) - S.Delta * (c k) ^ α| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K,
              ((c (k + 1) - c k) * ((c (k + 1)) ^ α - (c k) ^ α)
                + (S.Delta - (c (k + 1) - c k)) * T ^ α) :=
            Finset.sum_le_sum hterm_bound
        _ = (∑ k ∈ Finset.range K,
              (c (k + 1) - c k) * ((c (k + 1)) ^ α - (c k) ^ α))
            + (∑ k ∈ Finset.range K,
              (S.Delta - (c (k + 1) - c k)) * T ^ α) := by
            rw [Finset.sum_add_distrib]
        _ ≤ S.Delta * ((c K) ^ α - (c 0) ^ α)
            + (∑ k ∈ Finset.range K,
              (S.Delta - (c (k + 1) - c k))) * T ^ α := by
            have hfirst : (∑ k ∈ Finset.range K,
                (c (k + 1) - c k) * ((c (k + 1)) ^ α - (c k) ^ α))
                ≤ S.Delta * ((c K) ^ α - (c 0) ^ α) := by
              calc (∑ k ∈ Finset.range K,
                  (c (k + 1) - c k) * ((c (k + 1)) ^ α - (c k) ^ α))
                  ≤ ∑ k ∈ Finset.range K,
                    S.Delta * ((c (k + 1)) ^ α - (c k) ^ α) := by
                    apply Finset.sum_le_sum
                    intro k hk
                    exact mul_le_mul_of_nonneg_right (hlen_le k hk)
                      (sub_nonneg.mpr (Real.rpow_le_rpow (hc_nonneg k) (hmono (Nat.le_succ k)) hα))
                _ = S.Delta * (∑ k ∈ Finset.range K,
                    ((c (k + 1)) ^ α - (c k) ^ α)) := by rw [Finset.mul_sum]
                _ = S.Delta * ((c K) ^ α - (c 0) ^ α) := by
                    congr 1
                    exact Finset.sum_range_sub (fun k => (c k) ^ α) K
            have hsecond : (∑ k ∈ Finset.range K,
                (S.Delta - (c (k + 1) - c k)) * T ^ α)
                = (∑ k ∈ Finset.range K, (S.Delta - (c (k + 1) - c k))) * T ^ α := by
              rw [Finset.sum_mul]
            rw [hsecond]
            exact add_le_add hfirst le_rfl
        _ ≤ S.Delta * T ^ α + S.Delta * T ^ α := by
            have hbase : (c K) ^ α - (c 0) ^ α ≤ T ^ α := by
              rw [hcK, hc0]
              have hsub : (T ^ α - a ^ α) ≤ T ^ α := by
                have := Real.rpow_nonneg ha0.le α
                linarith
              exact hsub
            have hfirst_le : S.Delta * ((c K) ^ α - (c 0) ^ α) ≤ S.Delta * T ^ α :=
              mul_le_mul_of_nonneg_left hbase hΔ.le
            have hsecond_le : (∑ k ∈ Finset.range K,
                (S.Delta - (c (k + 1) - c k))) * T ^ α ≤ S.Delta * T ^ α :=
              mul_le_mul_of_nonneg_right hsum_delta (Real.rpow_nonneg hT.le α)
            exact add_le_add hfirst_le hsecond_le
    have hΔS := hsum_bound
    rw [hpart'] at hΔS
    have hΔS' : |S.Delta * (∑ k ∈ Finset.range K, (c k) ^ α)
        - (∫ t in a..T, t ^ α)| ≤ S.Delta * T ^ α + S.Delta * T ^ α := by
      simpa [abs_sub_comm] using hΔS
    have hmain : |(∑ k ∈ Finset.range K, (a + (k : ℝ) * S.Delta) ^ α)
        - (1 / S.Delta) * (∫ t in a..T, t ^ α)|
        = (1 / S.Delta) * |S.Delta * (∑ k ∈ Finset.range K, (a + (k : ℝ) * S.Delta) ^ α)
          - (∫ t in a..T, t ^ α)| := by
      have hne : S.Delta ≠ 0 := ne_of_gt hΔ
      rw [show (∑ k ∈ Finset.range K, (a + (k : ℝ) * S.Delta) ^ α)
            - (1 / S.Delta) * (∫ t in a..T, t ^ α)
          = (1 / S.Delta) * (S.Delta * (∑ k ∈ Finset.range K, (a + (k : ℝ) * S.Delta) ^ α)
            - (∫ t in a..T, t ^ α)) by field_simp [hne]; ring]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / S.Delta)]
    have hc_sum : (∑ k ∈ Finset.range K, (c k) ^ α) =
        ∑ k ∈ Finset.range K, (a + (k : ℝ) * S.Delta) ^ α := by
      apply Finset.sum_congr rfl
      intro k hk
      exact congrArg (fun x => x ^ α) (hck k (Finset.mem_range.mp hk))
    rw [hmain, ← hc_sum]
    calc (1 / S.Delta) * |S.Delta * (∑ k ∈ Finset.range K, (c k) ^ α)
          - (∫ t in a..T, t ^ α)|
        ≤ (1 / S.Delta) * (S.Delta * T ^ α + S.Delta * T ^ α) :=
          mul_le_mul_of_nonneg_left hΔS' (by positivity)
      _ = 2 * T ^ α := by field_simp [ne_of_gt hΔ]; ring
      _ ≤ 3 * (1 + S.Delta) ^ α * (1 + T) ^ α := by
          have hTm : 0 ≤ T ^ α := Real.rpow_nonneg hT.le α
          have h1Δ : 1 ≤ (1 + S.Delta) ^ α := Real.one_le_rpow (by linarith) hα
          have h3 : 3 ≤ 3 * (1 + S.Delta) ^ α := by nlinarith
          have hTm_le : T ^ α ≤ (1 + T) ^ α :=
            Real.rpow_le_rpow hT.le (by linarith) hα
          nlinarith [hTm, h3, Real.rpow_nonneg (by linarith : 0 ≤ 1 + T) α]

end TwistedOpen.T7

namespace TwistedOpen.T7
open TwistedOpen3
open scoped Interval

lemma fe_pow_even (p : ℕ) (v : ℝ) :
    fe (fun x : ℝ => x ^ (2 * p)) v = v ^ (2 * p) := by
  show (v ^ (2 * p) + (-v) ^ (2 * p)) / 2 = v ^ (2 * p)
  have h : (-v) ^ (2 * p) = v ^ (2 * p) := by
    rw [pow_mul, pow_mul, neg_sq]
  rw [h]
  ring

lemma polyGrowth_pow (m : ℕ) : PolyGrowth (fun v : ℝ => v ^ m) := by
  refine ⟨1, by norm_num, (m : ℝ), fun v => ?_⟩
  rw [one_mul, abs_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow (abs_nonneg v) (by linarith [abs_nonneg v]) (Nat.cast_nonneg m)

lemma polyGrowth_rpow {p : ℝ} (hp : 0 ≤ p) : PolyGrowth (fun v : ℝ => |v| ^ p) := by
  refine ⟨1, by norm_num, p, fun v => ?_⟩
  rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) p)]
  exact Real.rpow_le_rpow (abs_nonneg v) (by linarith [abs_nonneg v]) hp

lemma cor_bv_power (S : TwistedOpen3.Setup) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      |TwistedOpen.Phi S.r T (fun n => (TwistedOpen.vartheta S.r n) ^ (2 * p))
        - aEta S * T ^ (2 * p + 1) / ((2 * p : ℕ) + 1 : ℝ)|
      ≤ C * (1 + T) ^ (2 * p) := by
  classical
  let m : ℕ := 2 * p
  let f : ℝ → ℝ := fun v => v ^ m
  have hf : PolyGrowth f := polyGrowth_pow m
  have hfe : ∀ v, fe f v = f v := fun v => fe_pow_even p v
  refine ⟨TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m
      + 6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m, ?_, ?_⟩
  · have hZ := TwistedOpen3.Setup.Z6_pos
    have hW : 0 ≤ S.W := S.W_pos.le
    have hΔ : 0 ≤ S.Delta := S.Delta_pos.le
    positivity
  · intro T hT
    have hΔ := S.Delta_pos
    have hZ := TwistedOpen3.Setup.Z6_pos
    have hW : 0 ≤ S.W := S.W_pos.le
    let Sd : DIdx S → ℝ := fun d =>
      ∑ k ∈ Finset.range (Kd S T (S.rap d.1)), (S.rap d.1 + (k : ℝ) * S.Delta) ^ m
    let Id : DIdx S → ℝ := fun d => ∫ t in (S.rap d.1)..T, t ^ m
    let Jd : DIdx S → ℝ := fun d => ∫ t in (0 : ℝ)..(S.rap d.1), t ^ m
    let err : DIdx S → ℝ := fun d => Sd d - (1 / S.Delta) * Id d
    let C0 : ℝ := 3 * (1 + S.Delta) ^ m
    have hC0 : 0 ≤ C0 := by
      have : 0 ≤ (1 + S.Delta) ^ m := pow_nonneg (by linarith) m
      positivity
    have hstep : ∀ d : DIdx S, |err d| ≤ C0 * (1 + T) ^ m := by
      intro d
      have hbd := reduced_rap_pos_le S d
      have h := power_sum_step_bound S m hT hbd.1 hbd.2
      simpa [err, Sd, Id, C0, m, f, mul_comm, mul_left_comm, mul_assoc] using h
    -- bounds for summability
    have hSd_bound : ∀ d : DIdx S, |Sd d| ≤
        (Nat.ceil (T / S.Delta) : ℝ) * (1 + T) ^ m := by
      intro d
      have hbd := reduced_rap_pos_le S d
      have hKd := Kd_le_ceil S hT (S.rap d.1) hbd.1
      have hterm : ∀ k ∈ Finset.range (Kd S T (S.rap d.1)),
          |(S.rap d.1 + (k : ℝ) * S.Delta) ^ m| ≤ (1 + T) ^ m := by
        intro k hk
        have hkK : k < Kd S T (S.rap d.1) := Finset.mem_range.mp hk
        have hlt : S.rap d.1 + (k : ℝ) * S.Delta < T := (lt_Kd_iff S k).mp hkK
        have hnonneg : 0 ≤ S.rap d.1 + (k : ℝ) * S.Delta := by
          have h1 := hbd.1.le
          have hk0 : 0 ≤ (k : ℝ) * S.Delta :=
            mul_nonneg (Nat.cast_nonneg k) hΔ.le
          linarith
        rw [abs_of_nonneg (pow_nonneg hnonneg m)]
        exact pow_le_pow_left₀ hnonneg (by linarith) m
      calc |Sd d| ≤ ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
            |(S.rap d.1 + (k : ℝ) * S.Delta) ^ m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (Kd S T (S.rap d.1)), (1 + T) ^ m :=
            Finset.sum_le_sum hterm
        _ = (Kd S T (S.rap d.1) : ℝ) * (1 + T) ^ m := by simp
        _ ≤ (Nat.ceil (T / S.Delta) : ℝ) * (1 + T) ^ m := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) m)
            exact_mod_cast hKd
    have hId_bound : ∀ d : DIdx S, |Id d| ≤
        (T + S.Delta) * (1 + T + S.Delta) ^ m := by
      intro d
      have hbd := reduced_rap_pos_le S d
      have hbound_int : |∫ t in (S.rap d.1)..T, t ^ m| ≤
          |T - S.rap d.1| * (1 + T + S.Delta) ^ m := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t : ℝ => t ^ m) (a := S.rap d.1) (b := T)
          (C := (1 + T + S.Delta) ^ m) ?_
        · rw [Real.norm_eq_abs] at h
          simpa [mul_comm] using h
        · intro x hx
          rw [Real.norm_eq_abs]
          have hx' := hx
          have hx0 : 0 ≤ x := by
            by_cases hle : S.rap d.1 ≤ T
            · rw [Set.uIoc_of_le hle] at hx'
              linarith [hx'.1, hbd.1]
            · have hge : T ≤ S.rap d.1 := le_of_not_ge hle
              rw [Set.uIoc_comm, Set.uIoc_of_le hge] at hx'
              linarith [hx'.1, hT.le]
          rw [abs_of_nonneg (pow_nonneg hx0 m)]
          apply pow_le_pow_left₀ hx0
          have habs : x ≤ max T S.Delta := by
            by_cases hle : S.rap d.1 ≤ T
            · rw [Set.uIoc_of_le hle] at hx'
              exact le_trans hx'.2 (le_max_left _ _)
            · have hge : T ≤ S.rap d.1 := le_of_not_ge hle
              rw [Set.uIoc_comm, Set.uIoc_of_le hge] at hx'
              exact le_trans hx'.2 (by linarith [hbd.2, le_max_right T S.Delta])
          have hmax : max T S.Delta ≤ 1 + T + S.Delta := by
            apply max_le <;> linarith
          linarith
      have habs : |T - S.rap d.1| ≤ T + S.Delta := by
        calc |T - S.rap d.1| = |T + (-(S.rap d.1))| := by ring_nf
          _ ≤ |T| + |-(S.rap d.1)| := abs_add_le _ _
          _ = T + S.rap d.1 := by
              rw [abs_of_pos hT, abs_neg, abs_of_pos hbd.1]
          _ ≤ T + S.Delta := by linarith [hbd.2]
      exact le_trans hbound_int (mul_le_mul_of_nonneg_right habs (pow_nonneg (by linarith) m))
    have hJd_bound : ∀ d : DIdx S, |Jd d| ≤ S.Delta ^ (m + 1) := by
      intro d
      have hbd := reduced_rap_pos_le S d
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ => t ^ m) (a := (0 : ℝ)) (b := S.rap d.1)
        (C := S.Delta ^ m) ?_
      · rw [Real.norm_eq_abs] at h
        have habs : |S.rap d.1 - 0| ≤ S.Delta := by
          rw [sub_zero, abs_of_pos hbd.1]; exact hbd.2
        calc |Jd d| ≤ S.Delta ^ m * |S.rap d.1 - 0| := h
          _ ≤ S.Delta ^ m * S.Delta :=
              mul_le_mul_of_nonneg_left habs (pow_nonneg hΔ.le m)
          _ = S.Delta ^ (m + 1) := by rw [mul_comm, ← pow_succ']
      · intro x hx
        rw [Real.norm_eq_abs]
        have hx' := hx
        rw [Set.uIoc_of_le hbd.1.le] at hx'
        have hx0 : 0 ≤ x := by linarith [hx'.1]
        rw [abs_of_nonneg (pow_nonneg hx0 m)]
        exact pow_le_pow_left₀ hx0 (le_trans hx'.2 hbd.2) m
    have hSd_summ : Summable (fun d : DIdx S => S.w d.1 * Sd d) :=
      summable_w_mul_of_bound S (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) m)) hSd_bound
    have hId_summ : Summable (fun d : DIdx S => S.w d.1 * Id d) :=
      summable_w_mul_of_bound S (mul_nonneg (by linarith [hΔ, hT]) (pow_nonneg (by linarith) m)) hId_bound
    have hJd_summ : Summable (fun d : DIdx S => S.w d.1 * Jd d) :=
      summable_w_mul_of_bound S (pow_nonneg hΔ.le (m + 1)) (fun d => by
        simpa using hJd_bound d)
    have herr_summ : Summable (fun d : DIdx S => S.w d.1 * err d) :=
      summable_w_mul_of_bound S (mul_nonneg hC0 (pow_nonneg (by linarith) m)) hstep
    have herr_bound : |∑' d : DIdx S, S.w d.1 * err d| ≤
        C0 * (1 + T) ^ m * S.W := by
      have hsumm_abs := herr_summ.abs
      have hmaj : Summable (fun d : DIdx S => C0 * (1 + T) ^ m * S.w d.1) :=
        S.summable_w.mul_left (C0 * (1 + T) ^ m)
      have hnorm_summ : Summable (fun d : DIdx S => ‖S.w d.1 * err d‖) := by
        simpa only [Real.norm_eq_abs] using hsumm_abs
      have hnorm := norm_tsum_le_tsum_norm hnorm_summ
      calc |∑' d : DIdx S, S.w d.1 * err d|
          ≤ ∑' d : DIdx S, |S.w d.1 * err d| := by
            rw [← Real.norm_eq_abs]
            simpa only [Real.norm_eq_abs] using hnorm
        _ ≤ ∑' d : DIdx S, C0 * (1 + T) ^ m * S.w d.1 := by
            apply Summable.tsum_le_tsum
            · intro d
              rw [abs_mul, abs_of_nonneg (S.w_nonneg d)]
              calc S.w d.1 * |err d| ≤ S.w d.1 * (C0 * (1 + T) ^ m) :=
                    mul_le_mul_of_nonneg_left (hstep d) (S.w_nonneg d)
                _ = C0 * (1 + T) ^ m * S.w d.1 := by ring
            · exact hsumm_abs
            · exact hmaj
        _ = C0 * (1 + T) ^ m * S.W := by
            rw [tsum_mul_left]; rfl
    have hId_eq : ∀ d : DIdx S, Id d = (∫ t in (0 : ℝ)..T, t ^ m) - Jd d := by
      intro d
      have hbd := reduced_rap_pos_le S d
      have hcont : Continuous fun t : ℝ => t ^ m := continuous_pow m
      have h0T : IntervalIntegrable (fun t : ℝ => t ^ m) MeasureTheory.volume 0 T :=
        hcont.intervalIntegrable 0 T
      have h0a : IntervalIntegrable (fun t : ℝ => t ^ m) MeasureTheory.volume 0 (S.rap d.1) :=
        hcont.intervalIntegrable 0 (S.rap d.1)
      exact (intervalIntegral.integral_interval_sub_left (f := fun t : ℝ => t ^ m) h0T h0a).symm
    let IT : ℝ := ∫ t in (0 : ℝ)..T, t ^ m
    have hA_summ : Summable (fun d : DIdx S => ((1 / S.Delta) * IT) * S.w d.1) := by
      have := S.summable_w.mul_left (((1 / S.Delta) * IT))
      simpa [mul_comm] using this
    have hB_summ : Summable (fun d : DIdx S => (1 / S.Delta) * (S.w d.1 * Jd d)) :=
      hJd_summ.mul_left (1 / S.Delta)
    have hSsum_decomp : (∑' d : DIdx S, S.w d.1 * Sd d) =
        ((1 / S.Delta) * IT) * S.W - (1 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)
          + (∑' d : DIdx S, S.w d.1 * err d) := by
      have h1sum : (∑' d : DIdx S, S.w d.1 * Sd d) =
          ∑' d : DIdx S, ((((1 / S.Delta) * IT) * S.w d.1)
            - (1 / S.Delta) * (S.w d.1 * Jd d) + S.w d.1 * err d) := by
        apply tsum_congr
        intro d
        have h := hId_eq d
        dsimp [err]
        rw [h]
        ring
      rw [h1sum]
      have hAB : Summable (fun d : DIdx S =>
          (((1 / S.Delta) * IT) * S.w d.1) - (1 / S.Delta) * (S.w d.1 * Jd d)) :=
        hA_summ.sub hB_summ
      have hadd := Summable.tsum_add hAB herr_summ
      rw [hadd]
      have hA_eq : (∑' d : DIdx S, (((1 / S.Delta) * IT) * S.w d.1)) =
          ((1 / S.Delta) * IT) * S.W := by rw [tsum_mul_left]; rfl
      have hB_eq : (∑' d : DIdx S, (1 / S.Delta) * (S.w d.1 * Jd d)) =
          (1 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d) := by rw [tsum_mul_left]
      rw [Summable.tsum_sub hA_summ hB_summ, hA_eq, hB_eq]
    -- integral value
    have hIT_val : IT = T ^ (m + 1) / ((m : ℝ) + 1) := by
      have hpow := integral_pow (a := (0 : ℝ)) (b := T) m
      simpa [IT, Nat.cast_add, Nat.cast_one, sub_zero] using hpow
    -- graph expansion
    have hgraph := graph_expansion S hT hf
    have hgraph' : TwistedOpen.Phi S.r T (fun n => (TwistedOpen.vartheta S.r n) ^ (2 * p)) =
        f 0 * TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 *
          (∑' d : DIdx S, S.w d.1 * Sd d) := by
      have hφ : (fun n : Pt => TwistedOpen.vartheta S.r n) = fun n => S.rap n := rfl
      -- rewrite using graph_expansion and hfe
      have hgraph2 := hgraph
      rw [show (fun n : Pt => f (TwistedOpen.vartheta S.r n)) =
          (fun n : Pt => (TwistedOpen.vartheta S.r n) ^ (2 * p)) from rfl] at hgraph2
      rw [hgraph2]
      congr 2
      apply tsum_congr
      intro d
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      simpa [f] using hfe (S.rap d.1 + (k : ℝ) * S.Delta)
    have hmain : TwistedOpen.Phi S.r T (fun n => (TwistedOpen.vartheta S.r n) ^ (2 * p))
          - aEta S * T ^ (2 * p + 1) / ((2 * p : ℕ) + 1 : ℝ)
        = f 0 * TwistedOpen3.Setup.Z6
          - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)
          + 2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d) := by
      rw [hgraph', hSsum_decomp]
      have hIT' : IT = T ^ (2 * p + 1) / ((2 * p : ℕ) + 1 : ℝ) := by
        have hITv := hIT_val
        have hm : m = 2 * p := rfl
        simpa [hm] using hITv
      rw [mul_div_assoc, show T ^ (2 * p + 1) / ((2 * p : ℕ) + 1 : ℝ) = IT from hIT'.symm]
      unfold aEta
      ring
    -- bound
    have hconst_bound : |f 0 * TwistedOpen3.Setup.Z6
          - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)|
        ≤ TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m := by
      have hf0 : |f 0| ≤ 1 := by
        by_cases hm0 : m = 0
        · dsimp [f]
          rw [hm0]
          simp
        · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          dsimp [f]
          rw [zero_pow hmpos.ne', abs_zero]
          norm_num
      have hI0 : |∑' d : DIdx S, S.w d.1 * Jd d| ≤ S.W * S.Delta ^ (m + 1) := by
        have hsumm_abs := hJd_summ.abs
        have hmaj : Summable (fun d : DIdx S => S.Delta ^ (m + 1) * S.w d.1) :=
          S.summable_w.mul_left (S.Delta ^ (m + 1))
        have hnorm_summ : Summable (fun d : DIdx S => ‖S.w d.1 * Jd d‖) := by
          simpa only [Real.norm_eq_abs] using hsumm_abs
        have hnorm := norm_tsum_le_tsum_norm hnorm_summ
        calc |∑' d : DIdx S, S.w d.1 * Jd d|
            ≤ ∑' d : DIdx S, |S.w d.1 * Jd d| := by
              rw [← Real.norm_eq_abs]
              simpa only [Real.norm_eq_abs] using hnorm
          _ ≤ ∑' d : DIdx S, S.Delta ^ (m + 1) * S.w d.1 := by
              apply Summable.tsum_le_tsum
              · intro d
                rw [abs_mul, abs_of_nonneg (S.w_nonneg d)]
                calc S.w d.1 * |Jd d| ≤ S.w d.1 * S.Delta ^ (m + 1) :=
                      mul_le_mul_of_nonneg_left (hJd_bound d) (S.w_nonneg d)
                  _ = S.Delta ^ (m + 1) * S.w d.1 := by ring
              · exact hsumm_abs
              · exact hmaj
          _ = S.W * S.Delta ^ (m + 1) := by
              rw [tsum_mul_left]
              have hWdef : (∑' d : DIdx S, S.w d.1) = S.W := rfl
              rw [hWdef]
              ring
      have hterm1 : |f 0 * TwistedOpen3.Setup.Z6| ≤ TwistedOpen3.Setup.Z6 := by
        rw [abs_mul, abs_of_pos hZ]
        calc |f 0| * TwistedOpen3.Setup.Z6 ≤ 1 * TwistedOpen3.Setup.Z6 :=
              mul_le_mul_of_nonneg_right hf0 hZ.le
          _ = TwistedOpen3.Setup.Z6 := by ring
      have hterm2 : |(2 * TwistedOpen3.Setup.Z6 / S.Delta) *
            (∑' d : DIdx S, S.w d.1 * Jd d)|
          ≤ 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * TwistedOpen3.Setup.Z6 / S.Delta)]
        calc (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
              |∑' d : DIdx S, S.w d.1 * Jd d|
            ≤ (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (S.W * S.Delta ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left hI0 (by positivity)
          _ = 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m := by
              field_simp [ne_of_gt hΔ]
              ring
      calc |f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)|
          ≤ |f 0 * TwistedOpen3.Setup.Z6|
              + |(2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)| :=
            abs_sub _ _
        _ ≤ TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m :=
            add_le_add hterm1 hterm2
    rw [hmain]
    have h1 : |(f 0 * TwistedOpen3.Setup.Z6
          - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d))
          + 2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d)|
        ≤ |f 0 * TwistedOpen3.Setup.Z6
          - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)|
          + |2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d)| := abs_add_le _ _
    have h2 : |2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d)|
        ≤ 2 * TwistedOpen3.Setup.Z6 * (C0 * (1 + T) ^ m * S.W) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * TwistedOpen3.Setup.Z6)]
      exact mul_le_mul_of_nonneg_left herr_bound (by positivity)
    have h3 : 2 * TwistedOpen3.Setup.Z6 * (C0 * (1 + T) ^ m * S.W)
        = (6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m) * (1 + T) ^ m := by
      dsimp [C0]; ring
    calc |f 0 * TwistedOpen3.Setup.Z6
          - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)
          + 2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d)|
        ≤ |f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)|
            + |2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d)| := h1
      _ ≤ (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m)
            + 2 * TwistedOpen3.Setup.Z6 * (C0 * (1 + T) ^ m * S.W) :=
          add_le_add hconst_bound h2
      _ ≤ (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m
            + 6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m) * (1 + T) ^ m := by
          have h1T : 1 ≤ (1 + T) ^ m := one_le_pow₀ (by linarith)
          have hbase_nonneg : 0 ≤ TwistedOpen3.Setup.Z6
              + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m := by
            have hZ0 : 0 ≤ TwistedOpen3.Setup.Z6 := hZ.le
            have hΔpow : 0 ≤ S.Delta ^ m := pow_nonneg hΔ.le m
            positivity
          have hmul : TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m
              ≤ (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m)
                * (1 + T) ^ m := by
            have := mul_le_mul_of_nonneg_left h1T hbase_nonneg
            simpa using this
          calc (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m)
                + 2 * TwistedOpen3.Setup.Z6 * (C0 * (1 + T) ^ m * S.W)
              = (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m)
                + (6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m) * (1 + T) ^ m := by
                  rw [h3]
            _ ≤ (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m)
                  * (1 + T) ^ m
                + (6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m) * (1 + T) ^ m :=
                  add_le_add hmul le_rfl
            _ = (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m
                  + 6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m) * (1 + T) ^ m := by
                  ring


lemma cor_bv_power_rpow (S : TwistedOpen3.Setup) (α : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      |TwistedOpen.Phi S.r T (fun n => |TwistedOpen.vartheta S.r n| ^ α)
        - aEta S * T ^ (α + 1) / (α + 1)|
      ≤ C * (1 + T) ^ α := by
  classical
  let m : ℝ := α
  have hm0 : 0 ≤ m := hα
  let f : ℝ → ℝ := fun v => |v| ^ m
  have hf : PolyGrowth f := by simpa [f, m] using polyGrowth_rpow hα
  have hfe : ∀ v, fe f v = f v := by
    intro v
    simp only [fe, f, abs_neg]
    ring
  refine ⟨TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m
      + 6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m, ?_, ?_⟩
  · have hZ := TwistedOpen3.Setup.Z6_pos
    have hW : 0 ≤ S.W := S.W_pos.le
    have hΔ : 0 ≤ S.Delta := S.Delta_pos.le
    positivity
  · intro T hT
    have hΔ := S.Delta_pos
    have hZ := TwistedOpen3.Setup.Z6_pos
    have hW : 0 ≤ S.W := S.W_pos.le
    let Sd : DIdx S → ℝ := fun d =>
      ∑ k ∈ Finset.range (Kd S T (S.rap d.1)), (S.rap d.1 + (k : ℝ) * S.Delta) ^ m
    let Id : DIdx S → ℝ := fun d => ∫ t in (S.rap d.1)..T, t ^ m
    let Jd : DIdx S → ℝ := fun d => ∫ t in (0 : ℝ)..(S.rap d.1), t ^ m
    let err : DIdx S → ℝ := fun d => Sd d - (1 / S.Delta) * Id d
    let C0 : ℝ := 3 * (1 + S.Delta) ^ m
    have hC0 : 0 ≤ C0 := by
      have : 0 ≤ (1 + S.Delta) ^ m := Real.rpow_nonneg (by linarith) m
      positivity
    have hstep : ∀ d : DIdx S, |err d| ≤ C0 * (1 + T) ^ m := by
      intro d
      have hbd := reduced_rap_pos_le S d
      have h := power_sum_step_bound_rpow S m hm0 hT hbd.1 hbd.2
      simpa [err, Sd, Id, C0, m, f, mul_comm, mul_left_comm, mul_assoc] using h
    -- bounds for summability
    have hSd_bound : ∀ d : DIdx S, |Sd d| ≤
        (Nat.ceil (T / S.Delta) : ℝ) * (1 + T) ^ m := by
      intro d
      have hbd := reduced_rap_pos_le S d
      have hKd := Kd_le_ceil S hT (S.rap d.1) hbd.1
      have hterm : ∀ k ∈ Finset.range (Kd S T (S.rap d.1)),
          |(S.rap d.1 + (k : ℝ) * S.Delta) ^ m| ≤ (1 + T) ^ m := by
        intro k hk
        have hkK : k < Kd S T (S.rap d.1) := Finset.mem_range.mp hk
        have hlt : S.rap d.1 + (k : ℝ) * S.Delta < T := (lt_Kd_iff S k).mp hkK
        have hnonneg : 0 ≤ S.rap d.1 + (k : ℝ) * S.Delta := by
          have h1 := hbd.1.le
          have hk0 : 0 ≤ (k : ℝ) * S.Delta :=
            mul_nonneg (Nat.cast_nonneg k) hΔ.le
          linarith
        rw [abs_of_nonneg (Real.rpow_nonneg hnonneg m)]
        exact Real.rpow_le_rpow hnonneg (by linarith) hm0
      calc |Sd d| ≤ ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
            |(S.rap d.1 + (k : ℝ) * S.Delta) ^ m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (Kd S T (S.rap d.1)), (1 + T) ^ m :=
            Finset.sum_le_sum hterm
        _ = (Kd S T (S.rap d.1) : ℝ) * (1 + T) ^ m := by simp
        _ ≤ (Nat.ceil (T / S.Delta) : ℝ) * (1 + T) ^ m := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) m)
            exact_mod_cast hKd
    have hId_bound : ∀ d : DIdx S, |Id d| ≤
        (T + S.Delta) * (1 + T + S.Delta) ^ m := by
      intro d
      have hbd := reduced_rap_pos_le S d
      have hbound_int : |∫ t in (S.rap d.1)..T, t ^ m| ≤
          |T - S.rap d.1| * (1 + T + S.Delta) ^ m := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t : ℝ => t ^ m) (a := S.rap d.1) (b := T)
          (C := (1 + T + S.Delta) ^ m) ?_
        · rw [Real.norm_eq_abs] at h
          simpa [mul_comm] using h
        · intro x hx
          rw [Real.norm_eq_abs]
          have hx' := hx
          have hx0 : 0 ≤ x := by
            by_cases hle : S.rap d.1 ≤ T
            · rw [Set.uIoc_of_le hle] at hx'
              linarith [hx'.1, hbd.1]
            · have hge : T ≤ S.rap d.1 := le_of_not_ge hle
              rw [Set.uIoc_comm, Set.uIoc_of_le hge] at hx'
              linarith [hx'.1, hT.le]
          rw [abs_of_nonneg (Real.rpow_nonneg hx0 m)]
          refine Real.rpow_le_rpow hx0 ?_ hm0
          have habs : x ≤ max T S.Delta := by
            by_cases hle : S.rap d.1 ≤ T
            · rw [Set.uIoc_of_le hle] at hx'
              exact le_trans hx'.2 (le_max_left _ _)
            · have hge : T ≤ S.rap d.1 := le_of_not_ge hle
              rw [Set.uIoc_comm, Set.uIoc_of_le hge] at hx'
              exact le_trans hx'.2 (by linarith [hbd.2, le_max_right T S.Delta])
          have hmax : max T S.Delta ≤ 1 + T + S.Delta := by
            apply max_le <;> linarith
          linarith
      have habs : |T - S.rap d.1| ≤ T + S.Delta := by
        calc |T - S.rap d.1| = |T + (-(S.rap d.1))| := by ring_nf
          _ ≤ |T| + |-(S.rap d.1)| := abs_add_le _ _
          _ = T + S.rap d.1 := by
              rw [abs_of_pos hT, abs_neg, abs_of_pos hbd.1]
          _ ≤ T + S.Delta := by linarith [hbd.2]
      exact le_trans hbound_int (mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg (by linarith) m))
    have hJd_bound : ∀ d : DIdx S, |Jd d| ≤ S.Delta ^ (m + 1) := by
      intro d
      have hbd := reduced_rap_pos_le S d
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ => t ^ m) (a := (0 : ℝ)) (b := S.rap d.1)
        (C := S.Delta ^ m) ?_
      · rw [Real.norm_eq_abs] at h
        have habs : |S.rap d.1 - 0| ≤ S.Delta := by
          rw [sub_zero, abs_of_pos hbd.1]; exact hbd.2
        calc |Jd d| ≤ S.Delta ^ m * |S.rap d.1 - 0| := h
          _ ≤ S.Delta ^ m * S.Delta :=
              mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg hΔ.le m)
          _ = S.Delta ^ (m + 1) := by rw [Real.rpow_add_one (ne_of_gt hΔ)]
      · intro x hx
        rw [Real.norm_eq_abs]
        have hx' := hx
        rw [Set.uIoc_of_le hbd.1.le] at hx'
        have hx0 : 0 ≤ x := by linarith [hx'.1]
        rw [abs_of_nonneg (Real.rpow_nonneg hx0 m)]
        exact Real.rpow_le_rpow hx0 (le_trans hx'.2 hbd.2) hm0
    have hSd_summ : Summable (fun d : DIdx S => S.w d.1 * Sd d) :=
      summable_w_mul_of_bound S (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) m)) hSd_bound
    have hId_summ : Summable (fun d : DIdx S => S.w d.1 * Id d) :=
      summable_w_mul_of_bound S (mul_nonneg (by linarith [hΔ, hT]) (Real.rpow_nonneg (by linarith) m)) hId_bound
    have hJd_summ : Summable (fun d : DIdx S => S.w d.1 * Jd d) :=
      summable_w_mul_of_bound S (Real.rpow_nonneg hΔ.le (m + 1)) (fun d => by
        simpa using hJd_bound d)
    have herr_summ : Summable (fun d : DIdx S => S.w d.1 * err d) :=
      summable_w_mul_of_bound S (mul_nonneg hC0 (Real.rpow_nonneg (by linarith) m)) hstep
    have herr_bound : |∑' d : DIdx S, S.w d.1 * err d| ≤
        C0 * (1 + T) ^ m * S.W := by
      have hsumm_abs := herr_summ.abs
      have hmaj : Summable (fun d : DIdx S => C0 * (1 + T) ^ m * S.w d.1) :=
        S.summable_w.mul_left (C0 * (1 + T) ^ m)
      have hnorm_summ : Summable (fun d : DIdx S => ‖S.w d.1 * err d‖) := by
        simpa only [Real.norm_eq_abs] using hsumm_abs
      have hnorm := norm_tsum_le_tsum_norm hnorm_summ
      calc |∑' d : DIdx S, S.w d.1 * err d|
          ≤ ∑' d : DIdx S, |S.w d.1 * err d| := by
            rw [← Real.norm_eq_abs]
            simpa only [Real.norm_eq_abs] using hnorm
        _ ≤ ∑' d : DIdx S, C0 * (1 + T) ^ m * S.w d.1 := by
            apply Summable.tsum_le_tsum
            · intro d
              rw [abs_mul, abs_of_nonneg (S.w_nonneg d)]
              calc S.w d.1 * |err d| ≤ S.w d.1 * (C0 * (1 + T) ^ m) :=
                    mul_le_mul_of_nonneg_left (hstep d) (S.w_nonneg d)
                _ = C0 * (1 + T) ^ m * S.w d.1 := by ring
            · exact hsumm_abs
            · exact hmaj
        _ = C0 * (1 + T) ^ m * S.W := by
            rw [tsum_mul_left]; rfl
    have hId_eq : ∀ d : DIdx S, Id d = (∫ t in (0 : ℝ)..T, t ^ m) - Jd d := by
      intro d
      have hbd := reduced_rap_pos_le S d
      have hcont : Continuous fun t : ℝ => t ^ m := Real.continuous_rpow_const hα
      have h0T : IntervalIntegrable (fun t : ℝ => t ^ m) MeasureTheory.volume 0 T :=
        hcont.intervalIntegrable 0 T
      have h0a : IntervalIntegrable (fun t : ℝ => t ^ m) MeasureTheory.volume 0 (S.rap d.1) :=
        hcont.intervalIntegrable 0 (S.rap d.1)
      exact (intervalIntegral.integral_interval_sub_left (f := fun t : ℝ => t ^ m) h0T h0a).symm
    let IT : ℝ := ∫ t in (0 : ℝ)..T, t ^ m
    have hA_summ : Summable (fun d : DIdx S => ((1 / S.Delta) * IT) * S.w d.1) := by
      have := S.summable_w.mul_left (((1 / S.Delta) * IT))
      simpa [mul_comm] using this
    have hB_summ : Summable (fun d : DIdx S => (1 / S.Delta) * (S.w d.1 * Jd d)) :=
      hJd_summ.mul_left (1 / S.Delta)
    have hSsum_decomp : (∑' d : DIdx S, S.w d.1 * Sd d) =
        ((1 / S.Delta) * IT) * S.W - (1 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)
          + (∑' d : DIdx S, S.w d.1 * err d) := by
      have h1sum : (∑' d : DIdx S, S.w d.1 * Sd d) =
          ∑' d : DIdx S, ((((1 / S.Delta) * IT) * S.w d.1)
            - (1 / S.Delta) * (S.w d.1 * Jd d) + S.w d.1 * err d) := by
        apply tsum_congr
        intro d
        have h := hId_eq d
        dsimp [err]
        rw [h]
        ring
      rw [h1sum]
      have hAB : Summable (fun d : DIdx S =>
          (((1 / S.Delta) * IT) * S.w d.1) - (1 / S.Delta) * (S.w d.1 * Jd d)) :=
        hA_summ.sub hB_summ
      have hadd := Summable.tsum_add hAB herr_summ
      rw [hadd]
      have hA_eq : (∑' d : DIdx S, (((1 / S.Delta) * IT) * S.w d.1)) =
          ((1 / S.Delta) * IT) * S.W := by rw [tsum_mul_left]; rfl
      have hB_eq : (∑' d : DIdx S, (1 / S.Delta) * (S.w d.1 * Jd d)) =
          (1 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d) := by rw [tsum_mul_left]
      rw [Summable.tsum_sub hA_summ hB_summ, hA_eq, hB_eq]
    -- integral value
    have hIT_val : IT = T ^ (m + 1) / (m + 1) := by
      have hpow := integral_rpow (a := (0 : ℝ)) (b := T) (r := m) (Or.inl (by linarith [show m = α from rfl]))
      rw [show IT = ∫ x in (0 : ℝ)..T, x ^ m from rfl, hpow]
      rw [Real.zero_rpow (by linarith [show m = α from rfl])]
      ring
    -- graph expansion
    have hgraph := graph_expansion S hT hf
    have hgraph' : TwistedOpen.Phi S.r T (fun n => |TwistedOpen.vartheta S.r n| ^ α) =
        f 0 * TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 *
          (∑' d : DIdx S, S.w d.1 * Sd d) := by
      have hφ : (fun n : Pt => TwistedOpen.vartheta S.r n) = fun n => S.rap n := rfl
      -- rewrite using graph_expansion and hfe
      have hgraph2 := hgraph
      rw [show (fun n : Pt => f (TwistedOpen.vartheta S.r n)) =
          (fun n : Pt => |TwistedOpen.vartheta S.r n| ^ α) from rfl] at hgraph2
      rw [hgraph2]
      congr 2
      apply tsum_congr
      intro d
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hnonneg : 0 ≤ S.rap d.1 + (k : ℝ) * S.Delta := by
        have h1 : 0 < S.rap d.1 := (reduced_rap_pos_le S d).1
        have hk0 : 0 ≤ (k : ℝ) * S.Delta :=
          mul_nonneg (Nat.cast_nonneg k) (le_of_lt hΔ)
        linarith
      simpa [f, abs_of_nonneg hnonneg] using hfe (S.rap d.1 + (k : ℝ) * S.Delta)
    have hmain : TwistedOpen.Phi S.r T (fun n => |TwistedOpen.vartheta S.r n| ^ α)
          - aEta S * T ^ (α + 1) / (α + 1)
        = f 0 * TwistedOpen3.Setup.Z6
          - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)
          + 2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d) := by
      rw [hgraph', hSsum_decomp]
      have hIT' : IT = T ^ (α + 1) / (α + 1) := by
        have hITv := hIT_val
        have hm : m = α := rfl
        simpa [hm] using hITv
      rw [mul_div_assoc, show T ^ (α + 1) / (α + 1) = IT from hIT'.symm]
      unfold aEta
      ring
    -- bound
    have hconst_bound : |f 0 * TwistedOpen3.Setup.Z6
          - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)|
        ≤ TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m := by
      have hf0 : |f 0| ≤ 1 := by
        have h0 : f 0 = (0 : ℝ) ^ m := by simp [f]
        rw [h0, abs_of_nonneg (Real.zero_rpow_nonneg m)]
        exact Real.zero_rpow_le_one m
      have hI0 : |∑' d : DIdx S, S.w d.1 * Jd d| ≤ S.W * S.Delta ^ (m + 1) := by
        have hsumm_abs := hJd_summ.abs
        have hmaj : Summable (fun d : DIdx S => S.Delta ^ (m + 1) * S.w d.1) :=
          S.summable_w.mul_left (S.Delta ^ (m + 1))
        have hnorm_summ : Summable (fun d : DIdx S => ‖S.w d.1 * Jd d‖) := by
          simpa only [Real.norm_eq_abs] using hsumm_abs
        have hnorm := norm_tsum_le_tsum_norm hnorm_summ
        calc |∑' d : DIdx S, S.w d.1 * Jd d|
            ≤ ∑' d : DIdx S, |S.w d.1 * Jd d| := by
              rw [← Real.norm_eq_abs]
              simpa only [Real.norm_eq_abs] using hnorm
          _ ≤ ∑' d : DIdx S, S.Delta ^ (m + 1) * S.w d.1 := by
              apply Summable.tsum_le_tsum
              · intro d
                rw [abs_mul, abs_of_nonneg (S.w_nonneg d)]
                calc S.w d.1 * |Jd d| ≤ S.w d.1 * S.Delta ^ (m + 1) :=
                      mul_le_mul_of_nonneg_left (hJd_bound d) (S.w_nonneg d)
                  _ = S.Delta ^ (m + 1) * S.w d.1 := by ring
              · exact hsumm_abs
              · exact hmaj
          _ = S.W * S.Delta ^ (m + 1) := by
              rw [tsum_mul_left]
              have hWdef : (∑' d : DIdx S, S.w d.1) = S.W := rfl
              rw [hWdef]
              ring
      have hterm1 : |f 0 * TwistedOpen3.Setup.Z6| ≤ TwistedOpen3.Setup.Z6 := by
        rw [abs_mul, abs_of_pos hZ]
        calc |f 0| * TwistedOpen3.Setup.Z6 ≤ 1 * TwistedOpen3.Setup.Z6 :=
              mul_le_mul_of_nonneg_right hf0 hZ.le
          _ = TwistedOpen3.Setup.Z6 := by ring
      have hterm2 : |(2 * TwistedOpen3.Setup.Z6 / S.Delta) *
            (∑' d : DIdx S, S.w d.1 * Jd d)|
          ≤ 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * TwistedOpen3.Setup.Z6 / S.Delta)]
        calc (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
              |∑' d : DIdx S, S.w d.1 * Jd d|
            ≤ (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (S.W * S.Delta ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left hI0 (by positivity)
          _ = 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m := by
              field_simp [ne_of_gt hΔ]
              rw [Real.rpow_add_one (ne_of_gt hΔ)]
              ring
      calc |f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)|
          ≤ |f 0 * TwistedOpen3.Setup.Z6|
              + |(2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)| :=
            abs_sub _ _
        _ ≤ TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m :=
            add_le_add hterm1 hterm2
    rw [hmain]
    have h1 : |(f 0 * TwistedOpen3.Setup.Z6
          - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d))
          + 2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d)|
        ≤ |f 0 * TwistedOpen3.Setup.Z6
          - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)|
          + |2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d)| := abs_add_le _ _
    have h2 : |2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d)|
        ≤ 2 * TwistedOpen3.Setup.Z6 * (C0 * (1 + T) ^ m * S.W) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * TwistedOpen3.Setup.Z6)]
      exact mul_le_mul_of_nonneg_left herr_bound (by positivity)
    have h3 : 2 * TwistedOpen3.Setup.Z6 * (C0 * (1 + T) ^ m * S.W)
        = (6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m) * (1 + T) ^ m := by
      dsimp [C0]; ring
    calc |f 0 * TwistedOpen3.Setup.Z6
          - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)
          + 2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d)|
        ≤ |f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) * (∑' d : DIdx S, S.w d.1 * Jd d)|
            + |2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdx S, S.w d.1 * err d)| := h1
      _ ≤ (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m)
            + 2 * TwistedOpen3.Setup.Z6 * (C0 * (1 + T) ^ m * S.W) :=
          add_le_add hconst_bound h2
      _ ≤ (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m
            + 6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m) * (1 + T) ^ m := by
          have h1T : 1 ≤ (1 + T) ^ m := Real.one_le_rpow (by linarith) hm0
          have hbase_nonneg : 0 ≤ TwistedOpen3.Setup.Z6
              + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m := by
            have hZ0 : 0 ≤ TwistedOpen3.Setup.Z6 := hZ.le
            have hΔpow : 0 ≤ S.Delta ^ m := Real.rpow_nonneg hΔ.le m
            positivity
          have hmul : TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m
              ≤ (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m)
                * (1 + T) ^ m := by
            have := mul_le_mul_of_nonneg_left h1T hbase_nonneg
            simpa using this
          calc (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m)
                + 2 * TwistedOpen3.Setup.Z6 * (C0 * (1 + T) ^ m * S.W)
              = (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m)
                + (6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m) * (1 + T) ^ m := by
                  rw [h3]
            _ ≤ (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m)
                  * (1 + T) ^ m
                + (6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m) * (1 + T) ^ m :=
                  add_le_add hmul le_rfl
            _ = (TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * S.W * S.Delta ^ m
                  + 6 * TwistedOpen3.Setup.Z6 * S.W * (1 + S.Delta) ^ m) * (1 + T) ^ m := by
                  ring

end TwistedOpen.T7

namespace TwistedOpen.T7
open TwistedOpen3

abbrev DIdxIR (S : TwistedOpen3.Setup) := {d : Pt // IsReduced S.r S.Delta d}

noncomputable def DIdxEquivIR (S : TwistedOpen3.Setup) : DIdx S ≃ DIdxIR S :=
  Equiv.subtypeEquivRight (fun d => TwistedOpen.T2.reduced_iff_isReduced S d)

lemma rap_eq_vartheta (S : TwistedOpen3.Setup) (n : Pt) :
    S.rap n = TwistedOpen.vartheta S.r n := rfl

lemma tsum_w_eq_tsum_wO (S : TwistedOpen3.Setup) (F : DIdxIR S → ℝ) :
    (∑' d : DIdx S, S.w d.1 * F (DIdxEquivIR S d)) =
      ∑' d : DIdxIR S, wO S.r d.1 * F d := by
  classical
  rw [← Equiv.tsum_eq (DIdxEquivIR S) (fun d : DIdxIR S => wO S.r d.1 * F d)]
  apply tsum_congr
  intro d
  simp [DIdxEquivIR, TwistedOpen.T2.wO_eq_w]

lemma aEta_eq_tsum_wO (S : TwistedOpen3.Setup) :
    aEta S = 2 * TwistedOpen3.Setup.Z6 * (∑' d : DIdxIR S, wO S.r d.1) / S.Delta := by
  classical
  have h : (∑' d : DIdxIR S, wO S.r d.1) = S.W := by
    have h2 := tsum_w_eq_tsum_wO S (fun _ : DIdxIR S => (1 : ℝ))
    simp only [mul_one] at h2
    rw [← h2]
    rfl
  rw [h]
  rfl

/-- Theorem 8.1 in the paper's `IsReduced`/`wO` vocabulary. -/
theorem graph_expansion_isReduced (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n)) =
      f 0 * TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 *
          ∑' d : DIdxIR S, wO S.r d.1 *
            ∑ k ∈ Finset.range (Kd S T (TwistedOpen.vartheta S.r d.1)),
              fe f (TwistedOpen.vartheta S.r d.1 + (k : ℝ) * S.Delta) := by
  classical
  have h := graph_expansion S hT hf
  have hsum : (∑' d : DIdx S, S.w d.1 *
        ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
          fe f (S.rap d.1 + (k : ℝ) * S.Delta)) =
      ∑' d : DIdxIR S, wO S.r d.1 *
        ∑ k ∈ Finset.range (Kd S T (TwistedOpen.vartheta S.r d.1)),
          fe f (TwistedOpen.vartheta S.r d.1 + (k : ℝ) * S.Delta) := by
    have := tsum_w_eq_tsum_wO S (fun d : DIdxIR S =>
      ∑ k ∈ Finset.range (Kd S T (TwistedOpen.vartheta S.r d.1)),
        fe f (TwistedOpen.vartheta S.r d.1 + (k : ℝ) * S.Delta))
    simpa [DIdxEquivIR, TwistedOpen.T2.reduced_iff_isReduced, rap_eq_vartheta] using this
  rw [h, hsum]

/-- Corollary 8.2, first clause (bounded variation, explicit constant), in the paper's
`IsReduced`/`wO` vocabulary. -/
theorem cor_bv_explicit_isReduced (S : TwistedOpen3.Setup) {f : ℝ → ℝ} (hf : PolyGrowth f)
    (hBV : BoundedVariationOn (fe f) (Set.Ici 0)) {T : ℝ} (hT : 0 < T) :
    |TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
        - aEta S * (∫ t in (0 : ℝ)..T, fe f t)
        - (f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
              (∑' d : DIdxIR S, wO S.r d.1 *
                (∫ t in (0 : ℝ)..(TwistedOpen.vartheta S.r d.1), fe f t)))|
      ≤ 2 * TwistedOpen3.Setup.Z6 * S.W * (|fe f 0| + 2 * bvVar (fe f)) := by
  classical
  have h := cor_bv_explicit S hf hBV hT
  have hsum : (∑' d : DIdx S, S.w d.1 * (∫ t in (0 : ℝ)..(S.rap d.1), fe f t)) =
      ∑' d : DIdxIR S, wO S.r d.1 *
        (∫ t in (0 : ℝ)..(TwistedOpen.vartheta S.r d.1), fe f t) := by
    have := tsum_w_eq_tsum_wO S (fun d : DIdxIR S =>
      ∫ t in (0 : ℝ)..(TwistedOpen.vartheta S.r d.1), fe f t)
    simpa [DIdxEquivIR, TwistedOpen.T2.reduced_iff_isReduced, rap_eq_vartheta] using this
  simpa [hsum] using h

/-- Corollary 8.2, exact telescoping identity, in the paper's vocabulary. -/
theorem cor_bv_exact_isReduced (S : TwistedOpen3.Setup) {f F : ℝ → ℝ} (hf : PolyGrowth f)
    {T : ℝ} (hT : 0 < T)
    (hF : ∀ v : ℝ, 0 ≤ v → fe f v = F (v + S.Delta) - F v) :
    TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
      = f 0 * TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 *
          ∑' d : DIdxIR S, wO S.r d.1 *
            (F (TwistedOpen.vartheta S.r d.1
                + (Kd S T (TwistedOpen.vartheta S.r d.1) : ℝ) * S.Delta)
              - F (TwistedOpen.vartheta S.r d.1)) := by
  classical
  have h := cor_bv_exact S hf hT hF
  have hsum : (∑' d : DIdx S, S.w d.1 *
        (F (S.rap d.1 + (Kd S T (S.rap d.1) : ℝ) * S.Delta) - F (S.rap d.1))) =
      ∑' d : DIdxIR S, wO S.r d.1 *
        (F (TwistedOpen.vartheta S.r d.1
            + (Kd S T (TwistedOpen.vartheta S.r d.1) : ℝ) * S.Delta)
          - F (TwistedOpen.vartheta S.r d.1)) := by
    have := tsum_w_eq_tsum_wO S (fun d : DIdxIR S =>
      F (TwistedOpen.vartheta S.r d.1
          + (Kd S T (TwistedOpen.vartheta S.r d.1) : ℝ) * S.Delta)
        - F (TwistedOpen.vartheta S.r d.1))
    simpa [DIdxEquivIR, TwistedOpen.T2.reduced_iff_isReduced, rap_eq_vartheta] using this
  rw [h, hsum]

/-- Corollary 8.2, power-law clause: `Φ_C(T; ϑ^{2p}) = a_η T^{2p+1}/(2p+1) + O(T^{2p})`. -/
theorem cor_bv_power_isReduced (S : TwistedOpen3.Setup) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      |TwistedOpen.Phi S.r T (fun n => (TwistedOpen.vartheta S.r n) ^ (2 * p))
        - aEta S * T ^ (2 * p + 1) / ((2 * p : ℕ) + 1 : ℝ)|
      ≤ C * (1 + T) ^ (2 * p) :=
  cor_bv_power S p

end TwistedOpen.T7

namespace TwistedOpen.T7
open TwistedOpen3

lemma fe_one : fe (fun _ : ℝ => (1 : ℝ)) = fun _ => 1 := by
  funext v
  unfold fe
  norm_num

lemma bv_const_one : BoundedVariationOn (fun _ : ℝ => (1 : ℝ)) (Set.Ici 0) := by
  unfold BoundedVariationOn
  rw [eVariationOn.constant_on]
  · simp
  · intro a ha b hb
    rcases ha with ⟨x, hx, hax⟩
    rcases hb with ⟨y, hy, hby⟩
    rw [← hax, ← hby]

/-- The algebraic constant `aEta S = 2 ζ(6) W / Δ` is the amplitude `a_η(1)` of the
untwisted staircase. -/
theorem hasAmplitude_one (S : TwistedOpen3.Setup) :
    TwistedOpen.HasAmplitude S.r (fun _ : Pt => (1 : ℝ)) (aEta S) := by
  classical
  have hf : PolyGrowth (fun _ : ℝ => (1 : ℝ)) := by
    refine ⟨1, by norm_num, 0, fun v => ?_⟩
    simp
  have hBV : BoundedVariationOn (fe (fun _ : ℝ => (1 : ℝ))) (Set.Ici 0) := by
    rw [fe_one]; exact bv_const_one
  let C : ℝ := (1 : ℝ) * TwistedOpen3.Setup.Z6
    - (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
      (∑' d : DIdx S, S.w d.1 * (∫ t in (0 : ℝ)..(S.rap d.1), fe (fun _ : ℝ => (1 : ℝ)) t))
  let B : ℝ := 2 * TwistedOpen3.Setup.Z6 * S.W *
    (|fe (fun _ : ℝ => (1 : ℝ)) 0| + 2 * bvVar (fe (fun _ : ℝ => (1 : ℝ))))
  have hpoint : ∀ T : ℝ, 0 < T →
      |TwistedOpen.Phi S.r T (fun _ : Pt => (1 : ℝ)) / T - aEta S|
        ≤ (|C| + B) / T := by
    intro T hT
    have h0 := cor_bv_explicit S hf hBV hT
    have hI : (∫ t in (0 : ℝ)..T, fe (fun _ : ℝ => (1 : ℝ)) t) = T := by
      rw [fe_one]
      simp
    have h' : |TwistedOpen.Phi S.r T (fun _ : Pt => (1 : ℝ)) - aEta S * T - C| ≤ B := by
      simpa [C, B, hI] using h0
    have hsplit : TwistedOpen.Phi S.r T (fun _ : Pt => (1 : ℝ)) / T - aEta S
        = ((TwistedOpen.Phi S.r T (fun _ : Pt => (1 : ℝ)) - aEta S * T - C) + C) / T := by
      field_simp [ne_of_gt hT]
      ring
    rw [hsplit, abs_div, abs_of_pos hT]
    apply div_le_div_of_nonneg_right ?_ hT.le
    calc |(TwistedOpen.Phi S.r T (fun _ : Pt => (1 : ℝ)) - aEta S * T - C) + C|
        ≤ |TwistedOpen.Phi S.r T (fun _ : Pt => (1 : ℝ)) - aEta S * T - C| + |C| :=
          abs_add_le _ _
      _ ≤ B + |C| := add_le_add h' le_rfl
      _ = |C| + B := by ring
  have hg : Tendsto (fun T : ℝ => (|C| + B) / T) atTop (nhds 0) :=
    Filter.Tendsto.div_atTop (f := fun _ : ℝ => |C| + B) (g := fun T : ℝ => T)
      tendsto_const_nhds Filter.tendsto_id
  have habs : Tendsto (fun T : ℝ => |TwistedOpen.Phi S.r T (fun _ : Pt => (1 : ℝ)) / T - aEta S|)
      atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards with T
      exact abs_nonneg _
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact hpoint T hT
    · exact hg
  have hzero : Tendsto (fun T : ℝ => TwistedOpen.Phi S.r T (fun _ : Pt => (1 : ℝ)) / T - aEta S)
      atTop (nhds 0) :=
    (tendsto_zero_iff_norm_tendsto_zero).mpr (by simpa only [Real.norm_eq_abs] using habs)
  have hfinal := hzero.add (tendsto_const_nhds (x := aEta S))
  unfold TwistedOpen.HasAmplitude
  simpa using hfinal

end TwistedOpen.T7

namespace TwistedOpen.T7
open TwistedOpen3

/-- Absolute convergence of the reduced-direction series in Theorem 8.1. -/
lemma graph_expansion_summable (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    Summable (fun d : DIdx S => |S.w d.1 *
      ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
        fe f (S.rap d.1 + (k : ℝ) * S.Delta)|) := by
  classical
  rcases hf.toNat with ⟨C, hC, p, hp⟩
  let M : ℝ := C * (1 + T) ^ p
  have hM : 0 ≤ M := by
    have : 0 ≤ (1 + T) ^ p := pow_nonneg (by linarith) p
    exact mul_nonneg hC this
  have hfe_bound : ∀ v : ℝ, 0 ≤ v → v < T →
      |fe f v| ≤ M := by
    intro v hv0 hvT
    have hneg_abs : |-v| = v := by rw [abs_neg, abs_of_nonneg hv0]
    have hvabs : |v| = v := abs_of_nonneg hv0
    have h1 : |f v| ≤ M := by
      calc |f v| ≤ C * (1 + |v|) ^ p := hp v
        _ = C * (1 + v) ^ p := by rw [hvabs]
        _ ≤ C * (1 + T) ^ p := by
            apply mul_le_mul_of_nonneg_left _ hC
            exact pow_le_pow_left₀ (by linarith) (by linarith) p
    have h2 : |f (-v)| ≤ M := by
      calc |f (-v)| ≤ C * (1 + |-v|) ^ p := hp (-v)
        _ = C * (1 + v) ^ p := by rw [hneg_abs]
        _ ≤ C * (1 + T) ^ p := by
            apply mul_le_mul_of_nonneg_left _ hC
            exact pow_le_pow_left₀ (by linarith) (by linarith) p
    unfold fe
    calc |(f v + f (-v)) / 2|
        = |f v + f (-v)| / 2 := by rw [abs_div]; norm_num
      _ ≤ (|f v| + |f (-v)|) / 2 := by gcongr; exact abs_add_le _ _
      _ ≤ (M + M) / 2 := by gcongr
      _ = M := by ring
  have hSd_bound : ∀ d : DIdx S, |∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
      fe f (S.rap d.1 + (k : ℝ) * S.Delta)| ≤
      (Nat.ceil (T / S.Delta) : ℝ) * M := by
    intro d
    have hbd := reduced_rap_pos_le S d
    have hKd := Kd_le_ceil S hT (S.rap d.1) hbd.1
    have hterm : ∀ k ∈ Finset.range (Kd S T (S.rap d.1)),
        |fe f (S.rap d.1 + (k : ℝ) * S.Delta)| ≤ M := by
      intro k hk
      have hkK : k < Kd S T (S.rap d.1) := Finset.mem_range.mp hk
      have hlt : S.rap d.1 + (k : ℝ) * S.Delta < T := (lt_Kd_iff S k).mp hkK
      apply hfe_bound
      · have hk0 : 0 ≤ (k : ℝ) * S.Delta :=
          mul_nonneg (Nat.cast_nonneg k) S.Delta_pos.le
        linarith [hbd.1]
      · exact hlt
    calc |∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
          fe f (S.rap d.1 + (k : ℝ) * S.Delta)|
        ≤ ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
            |fe f (S.rap d.1 + (k : ℝ) * S.Delta)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (Kd S T (S.rap d.1)), M := Finset.sum_le_sum hterm
      _ = (Kd S T (S.rap d.1) : ℝ) * M := by simp
      _ ≤ (Nat.ceil (T / S.Delta) : ℝ) * M := by
          apply mul_le_mul_of_nonneg_right _ hM
          exact_mod_cast hKd
  have hsumm : Summable (fun d : DIdx S => S.w d.1 *
      |∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
        fe f (S.rap d.1 + (k : ℝ) * S.Delta)|) :=
    summable_w_mul_of_bound S (mul_nonneg (Nat.cast_nonneg _) hM)
      (fun d => by simpa using hSd_bound d)
  refine hsumm.congr (fun d => ?_)
  rw [abs_mul, abs_of_nonneg (S.w_nonneg d), mul_comm]

lemma graph_expansion_summable_isReduced (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    Summable (fun d : DIdxIR S => |wO S.r d.1 *
      ∑ k ∈ Finset.range (Kd S T (TwistedOpen.vartheta S.r d.1)),
        fe f (TwistedOpen.vartheta S.r d.1 + (k : ℝ) * S.Delta)|) := by
  classical
  have h := graph_expansion_summable S hT hf
  let e := DIdxEquivIR S
  have he : Summable (fun d : DIdx S => |wO S.r (e d).1 *
      ∑ k ∈ Finset.range (Kd S T (TwistedOpen.vartheta S.r (e d).1)),
        fe f (TwistedOpen.vartheta S.r (e d).1 + (k : ℝ) * S.Delta)|) := by
    refine h.congr (fun d => ?_)
    simp [e, DIdxEquivIR, TwistedOpen.T2.wO_eq_w, rap_eq_vartheta]
  exact (Equiv.summable_iff (f := fun d : DIdxIR S => |wO S.r d.1 *
      ∑ k ∈ Finset.range (Kd S T (TwistedOpen.vartheta S.r d.1)),
        fe f (TwistedOpen.vartheta S.r d.1 + (k : ℝ) * S.Delta)|) e).mp he

end TwistedOpen.T7

namespace TwistedOpen.T7
open TwistedOpen3
open scoped Interval

/-- The even part `fe f` is an even function. -/
lemma fe_even (f : ℝ → ℝ) (v : ℝ) : fe f (-v) = fe f v := by
  unfold fe
  rw [neg_neg, add_comm]

/-- For an even function, the variation on `(-∞, 0]` equals the variation on `[0, ∞)`. -/
lemma eVariationOn_Iic_eq_Ici_of_even {g : ℝ → ℝ} (hg : ∀ v : ℝ, g (-v) = g v) :
    eVariationOn g (Set.Iic (0 : ℝ)) = eVariationOn g (Set.Ici (0 : ℝ)) := by
  have hcomp : eVariationOn (g ∘ fun x : ℝ => -x) (Set.Iic (0 : ℝ)) =
      eVariationOn g ((fun x : ℝ => -x) '' Set.Iic (0 : ℝ)) :=
    eVariationOn.comp_eq_of_antitoneOn g (fun x : ℝ => -x)
      (by intro x y _ _ hxy; dsimp; linarith)
  have himg : (fun x : ℝ => -x) '' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_Iic] at hy
      simp only [Set.mem_Ici]
      linarith
    · intro hx
      simp only [Set.mem_Ici] at hx
      refine ⟨-x, ?_, by simp⟩
      simp only [Set.mem_Iic]
      linarith
  have hcongr : (g ∘ fun x : ℝ => -x) = g := by
    funext x
    simp only [Function.comp_apply]
    exact hg x
  calc eVariationOn g (Set.Iic (0 : ℝ))
      = eVariationOn (g ∘ fun x : ℝ => -x) (Set.Iic (0 : ℝ)) := by rw [hcongr]
    _ = eVariationOn g (Set.Ici (0 : ℝ)) := by rw [hcomp, himg]

/-- For an even function, the total variation on `ℝ` is twice the variation on `[0, ∞)`. -/
lemma eVariationOn_univ_eq_two_mul_Ici_of_even {g : ℝ → ℝ} (hg : ∀ v : ℝ, g (-v) = g v) :
    eVariationOn g Set.univ = 2 * eVariationOn g (Set.Ici (0 : ℝ)) := by
  have hunion : eVariationOn g Set.univ =
      eVariationOn g (Set.Iic (0 : ℝ)) + eVariationOn g (Set.Ici (0 : ℝ)) := by
    rw [← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact eVariationOn.union g
      (⟨by simp, fun x hx => hx⟩ : IsGreatest (Set.Iic (0 : ℝ)) 0)
      (⟨by simp, fun x hx => hx⟩ : IsLeast (Set.Ici (0 : ℝ)) 0)
  rw [hunion, eVariationOn_Iic_eq_Ici_of_even hg, two_mul]

/-- Bounded variation on all of `ℝ` is equivalent to bounded variation on `[0, ∞)` for an
even function. -/
lemma boundedVariationOn_univ_iff_Ici_of_even {g : ℝ → ℝ} (hg : ∀ v : ℝ, g (-v) = g v) :
    BoundedVariationOn g Set.univ ↔ BoundedVariationOn g (Set.Ici (0 : ℝ)) := by
  unfold BoundedVariationOn
  rw [eVariationOn_univ_eq_two_mul_Ici_of_even hg]
  constructor
  · intro h htop
    apply h
    rw [htop]
    simp
  · intro h
    exact ENNReal.mul_ne_top (by norm_num) h

/-- Bounded variation on `ℝ` versus `[0, ∞)` for the even part `fe f`. -/
lemma boundedVariationOn_fe_univ_iff (f : ℝ → ℝ) :
    BoundedVariationOn (fe f) Set.univ ↔
      BoundedVariationOn (fe f) (Set.Ici (0 : ℝ)) :=
  boundedVariationOn_univ_iff_Ici_of_even (fe_even f)

/-- For an even function, the real variation on `ℝ` is twice `bvVar`. -/
lemma toReal_eVariationOn_univ_eq_two_mul_bvVar_of_even {g : ℝ → ℝ}
    (hg : ∀ v : ℝ, g (-v) = g v) :
    (eVariationOn g Set.univ).toReal = 2 * bvVar g := by
  rw [bvVar, eVariationOn_univ_eq_two_mul_Ici_of_even hg, ENNReal.toReal_mul]
  norm_num

/-- Corollary 8.2, explicit-constant form with `BoundedVariationOn` on all of `ℝ`. -/
theorem cor_bv_explicit_univ (S : TwistedOpen3.Setup) {f : ℝ → ℝ} (hf : PolyGrowth f)
    (hBV : BoundedVariationOn (fe f) Set.univ) {T : ℝ} (hT : 0 < T) :
    |TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
        - aEta S * (∫ t in (0 : ℝ)..T, fe f t)
        - (f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
              (∑' d : DIdx S, S.w d.1 * (∫ t in (0 : ℝ)..(S.rap d.1), fe f t)))|
      ≤ 2 * TwistedOpen3.Setup.Z6 * S.W * (|fe f 0| + 2 * bvVar (fe f)) :=
  cor_bv_explicit S hf ((boundedVariationOn_fe_univ_iff f).mp hBV) hT

/-- Corollary 8.2, exact telescoping form with `BoundedVariationOn` on all of `ℝ`. -/
theorem cor_bv_exact_univ (S : TwistedOpen3.Setup) {f F : ℝ → ℝ} (hf : PolyGrowth f)
    {T : ℝ} (hT : 0 < T)
    (hF : ∀ v : ℝ, 0 ≤ v → fe f v = F (v + S.Delta) - F v) :
    TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
      = f 0 * TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 *
          ∑' d : DIdx S, S.w d.1 *
            (F (S.rap d.1 + (Kd S T (S.rap d.1) : ℝ) * S.Delta) - F (S.rap d.1)) :=
  cor_bv_exact S hf hT hF

/-- Corollary 8.2, explicit constant in the reduced-direction vocabulary, BV on all of `ℝ`. -/
theorem cor_bv_explicit_isReduced_univ (S : TwistedOpen3.Setup) {f : ℝ → ℝ}
    (hf : PolyGrowth f) (hBV : BoundedVariationOn (fe f) Set.univ) {T : ℝ} (hT : 0 < T) :
    |TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
        - aEta S * (∫ t in (0 : ℝ)..T, fe f t)
        - (f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
              (∑' d : DIdxIR S,
                wO S.r d.1 * (∫ t in (0 : ℝ)..(TwistedOpen.vartheta S.r d.1), fe f t)))|
      ≤ 2 * TwistedOpen3.Setup.Z6 * S.W * (|fe f 0| + 2 * bvVar (fe f)) :=
  cor_bv_explicit_isReduced S hf ((boundedVariationOn_fe_univ_iff f).mp hBV) hT

/-- Corollary 8.2, exact identity in the reduced-direction vocabulary, BV on all of `ℝ`. -/
theorem cor_bv_exact_isReduced_univ (S : TwistedOpen3.Setup) {f F : ℝ → ℝ}
    (hf : PolyGrowth f) {T : ℝ} (hT : 0 < T)
    (hF : ∀ v : ℝ, 0 ≤ v → fe f v = F (v + S.Delta) - F v) :
    TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
      = f 0 * TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 *
          ∑' d : DIdxIR S,
            wO S.r d.1 *
              (F (TwistedOpen.vartheta S.r d.1 +
                  (Kd S T (TwistedOpen.vartheta S.r d.1) : ℝ) * S.Delta) -
                F (TwistedOpen.vartheta S.r d.1)) :=
  cor_bv_exact_isReduced S hf hT hF

/-- Corollary 8.2: the moment law for a real exponent `p ≥ 0`,
`Φ_C(T; |ϑ|^{2p}) = a_η T^{2p+1}/(2p+1) + O(T^{2p})`. -/
theorem cor_bv_power_real (S : TwistedOpen3.Setup) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      |TwistedOpen.Phi S.r T (fun n => |TwistedOpen.vartheta S.r n| ^ (2 * p))
        - aEta S * T ^ (2 * p + 1) / (2 * p + 1)|
      ≤ C * (1 + T) ^ (2 * p) := by
  exact cor_bv_power_rpow S (2 * p) (by linarith)

theorem cor_bv_power_isReduced_real (S : TwistedOpen3.Setup) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      |TwistedOpen.Phi S.r T (fun n => |TwistedOpen.vartheta S.r n| ^ (2 * p))
        - aEta S * T ^ (2 * p + 1) / (2 * p + 1)|
      ≤ C * (1 + T) ^ (2 * p) :=
  cor_bv_power_real S p hp

/-- At a natural exponent the absolute-value power agrees with the ordinary even power. -/
lemma abs_rpow_two_mul_natCast (p : ℕ) (v : ℝ) :
    |v| ^ (2 * (p : ℝ)) = v ^ (2 * p) := by
  rw [show (2 * (p : ℝ)) = ((2 * p : ℕ) : ℝ) by push_cast; ring]
  rw [Real.rpow_natCast, ← abs_pow]
  exact abs_of_nonneg (by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg v) p)

/-- Corollary 8.2, explicit-constant form with the total variation on all of `ℝ`
appearing in the constant. -/
theorem cor_bv_explicit_univVar (S : TwistedOpen3.Setup) {f : ℝ → ℝ} (hf : PolyGrowth f)
    (hBV : BoundedVariationOn (fe f) Set.univ) {T : ℝ} (hT : 0 < T) :
    |TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
        - aEta S * (∫ t in (0 : ℝ)..T, fe f t)
        - (f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
              (∑' d : DIdx S, S.w d.1 * (∫ t in (0 : ℝ)..(S.rap d.1), fe f t)))|
      ≤ 2 * TwistedOpen3.Setup.Z6 * S.W * (|fe f 0| + (eVariationOn (fe f) Set.univ).toReal) := by
  have h := cor_bv_explicit_univ S hf hBV hT
  have hvar : (eVariationOn (fe f) Set.univ).toReal = 2 * bvVar (fe f) :=
    toReal_eVariationOn_univ_eq_two_mul_bvVar_of_even (fe_even f)
  simpa [hvar] using h

/-- Corollary 8.2 in the reduced-direction vocabulary with the total variation on `ℝ`. -/
theorem cor_bv_explicit_isReduced_univVar (S : TwistedOpen3.Setup) {f : ℝ → ℝ}
    (hf : PolyGrowth f) (hBV : BoundedVariationOn (fe f) Set.univ) {T : ℝ} (hT : 0 < T) :
    |TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
        - aEta S * (∫ t in (0 : ℝ)..T, fe f t)
        - (f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
              (∑' d : DIdxIR S,
                wO S.r d.1 * (∫ t in (0 : ℝ)..(TwistedOpen.vartheta S.r d.1), fe f t)))|
      ≤ 2 * TwistedOpen3.Setup.Z6 * S.W * (|fe f 0| + (eVariationOn (fe f) Set.univ).toReal) := by
  have h := cor_bv_explicit_isReduced_univ S hf hBV hT
  have hvar : (eVariationOn (fe f) Set.univ).toReal = 2 * bvVar (fe f) :=
    toReal_eVariationOn_univ_eq_two_mul_bvVar_of_even (fe_even f)
  simpa [hvar] using h

end TwistedOpen.T7

#print axioms TwistedOpen.T7.cor_bv_explicit
#print axioms TwistedOpen.T7.cor_bv_explicit_univ
#print axioms TwistedOpen.T7.cor_bv_exact
#print axioms TwistedOpen.T7.cor_bv_exact_univ
#print axioms TwistedOpen.T7.cor_bv_power
#print axioms TwistedOpen.T7.cor_bv_power_rpow
#print axioms TwistedOpen.T7.cor_bv_power_real
#print axioms TwistedOpen.T7.cor_bv_power_isReduced_real
#print axioms TwistedOpen.T7.cor_bv_explicit_univVar
#print axioms TwistedOpen.T7.cor_bv_explicit_isReduced_univVar
#print axioms TwistedOpen.T7.abs_rpow_two_mul_natCast
#print axioms TwistedOpen.T7.cor_bv_explicit_isReduced
#print axioms TwistedOpen.T7.cor_bv_explicit_isReduced_univ
#print axioms TwistedOpen.T7.cor_bv_exact_isReduced
#print axioms TwistedOpen.T7.cor_bv_exact_isReduced_univ
#print axioms TwistedOpen.T7.cor_bv_power_isReduced
#print axioms TwistedOpen.T7.boundedVariationOn_fe_univ_iff
#print axioms TwistedOpen.T7.eVariationOn_univ_eq_two_mul_Ici_of_even
#print axioms TwistedOpen.T7.toReal_eVariationOn_univ_eq_two_mul_bvVar_of_even
#print axioms TwistedOpen.T7.graph_expansion
#print axioms TwistedOpen.T7.graph_expansion_isReduced
