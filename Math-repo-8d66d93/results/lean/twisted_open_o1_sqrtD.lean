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

open scoped BigOperators Topology
open Filter

namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

variable (S : TwistedOpen3.Setup)

abbrev RedIdx (S : TwistedOpen3.Setup) := {d : ℤ × ℤ // S.Reduced d}

/-- The counting integer `K_d(T) = max 0 ⌈(T − ϑ_d)/Δ⌉` at `r = √D`. -/
noncomputable def Kd (T : ℝ) (d : ℤ × ℤ) : ℝ :=
  max 0 ((Int.ceil ((T - S.rap d) / S.Delta) : ℤ) : ℝ)

lemma Kd_eq_toNat (T : ℝ) (d : ℤ × ℤ) :
    Kd S T d = ((Int.ceil ((T - S.rap d) / S.Delta)).toNat : ℝ) := by
  unfold Kd
  by_cases h : 0 ≤ (Int.ceil ((T - S.rap d) / S.Delta) : ℤ)
  · have hcast : ((Int.ceil ((T - S.rap d) / S.Delta)).toNat : ℝ) =
        ((Int.ceil ((T - S.rap d) / S.Delta) : ℤ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg h)
    rw [hcast, max_eq_right (by exact_mod_cast h)]
  · push Not at h
    have hto : (Int.ceil ((T - S.rap d) / S.Delta)).toNat = 0 :=
      Int.toNat_of_nonpos h.le
    have hle : ((Int.ceil ((T - S.rap d) / S.Delta) : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast h.le
    rw [hto]
    simp [max_eq_left hle]

lemma card_filter_range_lt (N : ℕ) (x : ℝ) (hx : x ≤ (N : ℝ) + 1) :
    ((Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) < x)).card =
      (Int.ceil x).toNat := by
  by_cases hx0 : x ≤ 0
  · have hempty : (Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) < x) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro _ hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith [hk, hx0]
    rw [hempty]
    simp [Int.toNat_of_nonpos (Int.ceil_nonpos.mpr hx0)]
  · push Not at hx0
    let c : ℤ := Int.ceil x
    have hcpos : 0 ≤ c := le_of_lt (Int.ceil_pos.mpr hx0)
    have hcN : c ≤ (N : ℤ) + 1 := by
      have hx' : x ≤ (((N : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast
        exact hx
      exact Int.ceil_le.mpr hx'
    have heq : (Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) < x)
        = Finset.range c.toNat := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hk, hlt⟩
        have hkz : (k : ℤ) < c := by
          exact Int.lt_ceil.mpr hlt
        have hcast : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hcpos
        omega
      · intro hk
        constructor
        · have hkz : (k : ℤ) < c := by
            have hcast : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hcpos
            omega
          have hklt : (k : ℝ) < x := by
            exact Int.lt_ceil.mp hkz
          -- k < c.toNat ≤ N+1
          have hkto : k < c.toNat := by
            have hcast : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hcpos
            omega
          have hcNat : c.toNat ≤ N + 1 := by
            have : (c.toNat : ℤ) ≤ (N : ℤ) + 1 := by omega
            exact_mod_cast this
          omega
        · have hkz : (k : ℤ) < c := by
            have hcast : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hcpos
            omega
          exact Int.lt_ceil.mp hkz
    rw [heq, Finset.card_range]

lemma sum_indicator_range_eq_Kd (T : ℝ) (hT : 0 < T) (d : ℤ × ℤ) (hrap : 0 < S.rap d) :
    (∑ k ∈ Finset.range (S.Nshell T + 1),
        if S.rap d + (k : ℝ) * S.Delta < T then (1 : ℝ) else 0) = Kd S T d := by
  let x : ℝ := (T - S.rap d) / S.Delta
  have hΔ : 0 < S.Delta := S.Delta_pos
  have hiff : ∀ k : ℕ, S.rap d + (k : ℝ) * S.Delta < T ↔ (k : ℝ) < x := by
    intro k
    unfold x
    rw [lt_div_iff₀ hΔ]
    constructor <;> intro h <;> nlinarith
  have hsum : (∑ k ∈ Finset.range (S.Nshell T + 1),
        if S.rap d + (k : ℝ) * S.Delta < T then (1 : ℝ) else 0)
      = (((Finset.range (S.Nshell T + 1)).filter (fun k : ℕ => (k : ℝ) < x)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : (k : ℝ) < x
    · have h' : S.rap d + (k : ℝ) * S.Delta < T := (hiff k).mpr h
      simp [h, h']
    · have h' : ¬ S.rap d + (k : ℝ) * S.Delta < T := fun hh => h ((hiff k).mp hh)
      simp [h, h']
  rw [hsum]
  have hspec := S.Nshell_spec hT
  have hxle : x ≤ (S.Nshell T : ℝ) + 1 := by
    unfold x
    rw [div_le_iff₀ hΔ]
    nlinarith [hspec.2, hrap]
  rw [card_filter_range_lt (S.Nshell T) x hxle]
  exact (Kd_eq_toNat S T d).symm

end T8

namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

variable (S : TwistedOpen3.Setup)

lemma axis_one :
    TwistedOpen3.Setup.axis (fun _ : ℤ × ℤ => (1 : ℝ)) = TwistedOpen3.Setup.Z6 := by
  unfold TwistedOpen3.Setup.axis TwistedOpen3.Setup.Z6
  apply tsum_congr
  intro m
  ring

lemma isBoundedTwist_one : TwistedOpen3.IsBoundedTwist (fun _ : ℤ × ℤ => (1 : ℝ)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp

lemma abs_rap_shellMap_eq (k : ℕ) (p : S.ShellIdx k) :
    |S.rap (S.shellMap k p)| = S.rap p.2.1.1 + (k : ℝ) * S.Delta := by
  obtain ⟨m0, d, b⟩ := p
  have hm : 0 < ((m0 : ℤ) + 1) := by omega
  have hch : S.chamber d.1 := S.reduced_chamber d.2
  have hMpos : 0 < S.rap d.1 + (k : ℝ) * S.Delta := by
    have h1 := S.reduced_rap_pos d.2
    have h2 := S.Delta_pos
    positivity
  cases b with
  | true =>
      simp only [TwistedOpen3.Setup.shellMap, if_true, Bool.true_eq_false]
      rw [S.rap_scale hm, S.rap_Mpow k hch, abs_of_pos hMpos]
  | false =>
      simp only [TwistedOpen3.Setup.shellMap, Bool.false_eq_true, if_false]
      rw [S.rap_scale hm, S.rap_sig (S.chamber_Mpow k hch), S.rap_Mpow k hch]
      rw [abs_neg, abs_of_pos hMpos]

lemma summable_shell_weight_index' (k : ℕ) :
    Summable (fun p : S.ShellIdx k => ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1) := by
  refine (S.summable_shell_weight_index k).congr (fun p => ?_)
  exact S.w_shellMap' k p

lemma summable_shellCut (T : ℝ) (k : ℕ) :
    Summable (fun p : S.ShellIdx k =>
      if S.rap p.2.1.1 + (k : ℝ) * S.Delta < T
        then ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1 else 0) := by
  have hbase := summable_shell_weight_index' S k
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hbase
  · have hnonneg : 0 ≤ ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1 := by
      apply mul_nonneg
      · rw [zpow_neg]
        exact inv_nonneg.mpr (pow_nonneg (by positivity : (0:ℝ) ≤ (p.1:ℝ)+1) 6)
      · exact S.w_nonneg p.2.1
    by_cases h : S.rap p.2.1.1 + (k : ℝ) * S.Delta < T
    · simpa [h] using hnonneg
    · simp [h]
  · have hnonneg : 0 ≤ ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1 := by
      apply mul_nonneg
      · rw [zpow_neg]
        exact inv_nonneg.mpr (pow_nonneg (by positivity : (0:ℝ) ≤ (p.1:ℝ)+1) 6)
      · exact S.w_nonneg p.2.1
    by_cases h : S.rap p.2.1.1 + (k : ℝ) * S.Delta < T
    · simp [h]
    · simpa [h] using hnonneg

lemma tsum_shellIdx_cut (T : ℝ) (k : ℕ) :
    (∑' p : S.ShellIdx k,
      if |S.rap (S.shellMap k p)| < T then S.w (S.shellMap k p) else 0)
      = 2 * TwistedOpen3.Setup.Z6 *
        (∑' d : {d : ℤ × ℤ // S.Reduced d},
          if S.rap d.1 + (k : ℝ) * S.Delta < T then S.w d.1 else 0) := by
  classical
  let Dsum : ℝ := ∑' d : RedIdx S,
    if S.rap d.1 + (k : ℝ) * S.Delta < T then S.w d.1 else 0
  -- summability of the d-sum
  have hDsumm : Summable (fun d : RedIdx S =>
      if S.rap d.1 + (k : ℝ) * S.Delta < T then S.w d.1 else 0) := by
    refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) S.summable_w
    · by_cases h : S.rap d.1 + (k : ℝ) * S.Delta < T
      · simpa [h] using S.w_nonneg d
      · simp [h]
    · by_cases h : S.rap d.1 + (k : ℝ) * S.Delta < T
      · simp [h]
      · simpa [h] using S.w_nonneg d
  -- rewrite the integrand using `abs_rap_shellMap_eq` and `w_shellMap'`
  have hcongr : (fun p : S.ShellIdx k =>
      if |S.rap (S.shellMap k p)| < T then S.w (S.shellMap k p) else 0)
      = fun p : S.ShellIdx k =>
        if S.rap p.2.1.1 + (k : ℝ) * S.Delta < T
          then ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1 else 0 := by
    funext p
    rw [abs_rap_shellMap_eq S k p, S.w_shellMap' k p]
  rw [hcongr]
  -- summability in the product form
  have hF : Summable (fun p : S.ShellIdx k =>
      if S.rap p.2.1.1 + (k : ℝ) * S.Delta < T
        then ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1 else 0) :=
    summable_shellCut S T k
  -- identify ShellIdx with ℕ × (R × Bool)
  let e : S.ShellIdx k ≃ ℕ × (RedIdx S × Bool) := Equiv.refl _
  have hFs : Summable (fun p : ℕ × (RedIdx S × Bool) =>
      if S.rap p.2.1.1 + (k : ℝ) * S.Delta < T
        then ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1 else 0) := by
    simpa only [TwistedOpen3.Setup.ShellIdx] using hF
  have hstep1 :
      (∑' p : S.ShellIdx k,
        if S.rap p.2.1.1 + (k : ℝ) * S.Delta < T
          then ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1 else 0)
      = ∑' m : ℕ, ∑' q : RedIdx S × Bool,
          if S.rap q.1.1 + (k : ℝ) * S.Delta < T
            then ((m : ℝ) + 1) ^ (-6 : ℤ) * S.w q.1.1 else 0 := by
    simpa only [TwistedOpen3.Setup.ShellIdx] using (Summable.tsum_prod hFs)
  rw [hstep1]
  have hinner : ∀ m : ℕ,
      (∑' q : RedIdx S × Bool,
          if S.rap q.1.1 + (k : ℝ) * S.Delta < T
            then ((m : ℝ) + 1) ^ (-6 : ℤ) * S.w q.1.1 else 0)
        = 2 * (((m : ℝ) + 1) ^ (-6 : ℤ)) * Dsum := by
    intro m
    have hbase : Summable (fun d : RedIdx S =>
        if S.rap d.1 + (k : ℝ) * S.Delta < T
          then ((m : ℝ) + 1) ^ (-6 : ℤ) * S.w d.1 else 0) := by
      refine (hDsumm.mul_left (((m : ℝ) + 1) ^ (-6 : ℤ))).congr (fun d => ?_)
      by_cases h : S.rap d.1 + (k : ℝ) * S.Delta < T <;> simp [h]
    have hslice : Summable (fun q : RedIdx S × Bool =>
        if S.rap q.1.1 + (k : ℝ) * S.Delta < T
          then ((m : ℝ) + 1) ^ (-6 : ℤ) * S.w q.1.1 else 0) := by
      rw [summable_prod_of_nonneg (fun q => by
        by_cases h : S.rap q.1.1 + (k : ℝ) * S.Delta < T
        · rw [if_pos h]
          exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ)+1) 6)) (S.w_nonneg q.1)
        · rw [if_neg h]; exact le_rfl)]
      constructor
      · intro d
        exact Summable.of_finite
      · have h2 : ∀ d : RedIdx S,
            (∑' b : Bool, (if S.rap d.1 + (k : ℝ) * S.Delta < T
              then ((m : ℝ) + 1) ^ (-6 : ℤ) * S.w d.1 else 0))
            = 2 * (if S.rap d.1 + (k : ℝ) * S.Delta < T
              then ((m : ℝ) + 1) ^ (-6 : ℤ) * S.w d.1 else 0) := by
          intro d; rw [tsum_bool]; ring
        simp_rw [h2]
        exact hbase.mul_left 2
    rw [Summable.tsum_prod hslice]
    have hb : ∀ d : RedIdx S,
        (∑' b : Bool,
          if S.rap d.1 + (k : ℝ) * S.Delta < T
            then ((m : ℝ) + 1) ^ (-6 : ℤ) * S.w d.1 else 0)
        = 2 * (if S.rap d.1 + (k : ℝ) * S.Delta < T
            then ((m : ℝ) + 1) ^ (-6 : ℤ) * S.w d.1 else 0) := by
      intro d
      rw [tsum_bool]
      ring
    simp_rw [hb]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro d
    by_cases h : S.rap d.1 + (k : ℝ) * S.Delta < T <;> simp [h]
    ring
  simp_rw [hinner]
  have hm : (∑' m : ℕ, ((m : ℝ) + 1) ^ (-6 : ℤ)) = TwistedOpen3.Setup.Z6 :=
    TwistedOpen3.Setup.tsum_mterm_eq_Z6
  have hcalc : (∑' m : ℕ, 2 * (((m : ℝ) + 1) ^ (-6 : ℤ)) * Dsum)
      = 2 * TwistedOpen3.Setup.Z6 * Dsum := by
    rw [tsum_mul_right]
    rw [tsum_mul_left]
    rw [hm]
  rw [hcalc]

end T8

namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

variable (S : TwistedOpen3.Setup)

noncomputable def shellCut (T : ℝ) (k : ℕ) (n : ℤ × ℤ) : ℝ := by
  classical
  exact if n ∈ S.Ek k ∧ |S.rap n| < T then S.w n else 0

lemma shellCut_eq_indicator (T : ℝ) (k : ℕ) (n : ℤ × ℤ) :
    shellCut S T k n =
      if |S.rap n| < T then S.shellTerm (fun _ : ℤ × ℤ => (1 : ℝ)) k n else 0 := by
  classical
  unfold shellCut TwistedOpen3.Setup.shellTerm
  by_cases h : n ∈ S.Ek k <;> by_cases hr : |S.rap n| < T <;> simp [h, hr]

lemma shellTerm_one_nonneg (k : ℕ) (n : ℤ × ℤ) :
    0 ≤ S.shellTerm (fun _ : ℤ × ℤ => (1 : ℝ)) k n := by
  unfold TwistedOpen3.Setup.shellTerm
  by_cases h : n ∈ S.Ek k
  · simp only [if_pos h, one_mul]
    exact S.w_nonneg_of_chamber (S.chamber_of_Ek h)
  · simp [h]

lemma summable_shellCut_n (T : ℝ) (k : ℕ) :
    Summable (fun n : ℤ × ℤ => shellCut S T k n) := by
  have h1 : TwistedOpen3.IsBoundedTwist (fun _ : ℤ × ℤ => (1 : ℝ)) :=
    isBoundedTwist_one
  have hbase := TwistedOpen3.Setup.summable_shellTerm S h1 k
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
  · unfold shellCut
    by_cases h : n ∈ S.Ek k ∧ |S.rap n| < T
    · simp only [if_pos h]
      exact S.w_nonneg_of_chamber (S.chamber_of_Ek h.1)
    · simp [h]
  · rw [shellCut_eq_indicator]
    by_cases hr : |S.rap n| < T
    · simp [hr]
    · simpa [hr] using shellTerm_one_nonneg S k n

lemma rap_eq_zero_of_n0_eq_zero {n : ℤ × ℤ} (hn0 : n.2 = 0) : S.rap n = 0 := by
  unfold TwistedOpen3.Setup.rap
  simp [hn0]

lemma cutTerm_one_eq (T : ℝ) (hT : 0 < T) (n : ℤ × ℤ) :
    S.cutTerm (fun _ : ℤ × ℤ => (1 : ℝ)) T n =
      S.axisTerm (fun _ : ℤ × ℤ => (1 : ℝ)) n +
        ∑ k ∈ Finset.range (S.Nshell T + 1), shellCut S T k n := by
  classical
  unfold TwistedOpen3.Setup.cutTerm TwistedOpen3.Setup.axisTerm
  simp only [Pi.one_apply]
  by_cases hch : S.chamber n
  · by_cases hrap : |S.rap n| < T
    · have hL : (if S.chamber n ∧ |S.rap n| < T then (1 : ℝ) * S.w n else 0) = S.w n := by
        simp [hch, hrap]
      by_cases hn0 : n.2 = 0
      · have hax : (if S.chamber n ∧ n.2 = 0 then (1 : ℝ) * S.Qr n ^ (-3 : ℤ) else 0)
            = S.w n := by
          rw [if_pos ⟨hch, hn0⟩, one_mul, TwistedOpen3.Setup.w_eq_zpow]
        have hshell0 : ∀ k : ℕ, shellCut S T k n = 0 := by
          intro k
          unfold shellCut
          have : n ∉ S.Ek k := by
            intro hk
            exact S.n0_ne_zero_of_Ek hk hn0
          simp [this]
        have hsum0 : (∑ k ∈ Finset.range (S.Nshell T + 1), shellCut S T k n) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          exact hshell0 k
        rw [if_pos ⟨hch, hrap⟩, hax, hsum0]
        ring
      · have hax : (if S.chamber n ∧ n.2 = 0 then (1 : ℝ) * S.Qr n ^ (-3 : ℤ) else 0) = 0 := by
          simp [hn0]
        obtain ⟨k0, hk0, huniq⟩ := S.mem_Ek_unique hch hn0
        have hkb := S.abs_rap_Ek_bounds hk0
        have hspec := S.Nshell_spec hT
        have hΔ := S.Delta_pos
        have hkltR : (k0 : ℝ) < (S.Nshell T : ℝ) + 1 := by
          nlinarith [hkb.1, hrap, hspec.2]
        have hklt : k0 < S.Nshell T + 1 := by
          have : (k0 : ℝ) < ((S.Nshell T + 1 : ℕ) : ℝ) := by
            push_cast
            exact hkltR
          exact_mod_cast this
        have hsum : (∑ k ∈ Finset.range (S.Nshell T + 1), shellCut S T k n) = S.w n := by
          rw [Finset.sum_eq_single k0]
          · unfold shellCut
            simp [hk0, hrap]
          · intro k hk hne
            unfold shellCut
            have hnk : n ∉ S.Ek k := by
              intro hmem
              have : k = k0 := huniq k hmem
              exact hne this
            simp [hnk]
          · intro hnot
            exact absurd (Finset.mem_range.mpr hklt) hnot
        rw [if_pos ⟨hch, hrap⟩, hax, hsum]
        simp [TwistedOpen3.Setup.w]
    · have hL : ¬ (S.chamber n ∧ |S.rap n| < T) := fun h => hrap h.2
      have hnot : ∀ k, shellCut S T k n = 0 := by
        intro k
        unfold shellCut
        by_cases hmem : n ∈ S.Ek k
        · have hch' := S.chamber_of_Ek hmem
          have : ¬ |S.rap n| < T := hrap
          simp [hmem, this]
        · simp [hmem]
      have hsum0 : (∑ k ∈ Finset.range (S.Nshell T + 1), shellCut S T k n) = 0 := by
        apply Finset.sum_eq_zero; intro k hk; exact hnot k
      have hax : (if S.chamber n ∧ n.2 = 0 then (1 : ℝ) * S.Qr n ^ (-3 : ℤ) else 0) = 0 := by
        by_cases hn0 : n.2 = 0
        · have hr0 : |S.rap n| < T := by
            rw [rap_eq_zero_of_n0_eq_zero S hn0, abs_zero]
            exact hT
          exfalso; exact hrap hr0
        · simp [hn0]
      rw [if_neg hL, hax, hsum0]
      ring
  · have hL : ¬ (S.chamber n ∧ |S.rap n| < T) := fun h => hch h.1
    have hax : (if S.chamber n ∧ n.2 = 0 then (1 : ℝ) * S.Qr n ^ (-3 : ℤ) else 0) = 0 := by
      simp [hch]
    have hsum0 : (∑ k ∈ Finset.range (S.Nshell T + 1), shellCut S T k n) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      unfold shellCut
      have : n ∉ S.Ek k := fun hmem => hch (S.chamber_of_Ek hmem)
      simp [this]
    rw [if_neg hL, hax, hsum0]
    ring

end T8

namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

variable (S : TwistedOpen3.Setup)

lemma tsum_shellCut_eq (T : ℝ) (k : ℕ) :
    (∑' n : ℤ × ℤ, shellCut S T k n)
      = ∑' p : S.ShellIdx k,
          if |S.rap (S.shellMap k p)| < T then S.w (S.shellMap k p) else 0 := by
  classical
  have hind : shellCut S T k =
      ({n : ℤ × ℤ | n ∈ S.Ek k}.indicator
        (fun n => if |S.rap n| < T then S.w n else 0)) := by
    funext n
    unfold shellCut
    by_cases h : n ∈ S.Ek k <;> by_cases hr : |S.rap n| < T <;>
      simp [h, hr, Set.indicator]
  rw [hind, ← tsum_subtype ({n : ℤ × ℤ | n ∈ S.Ek k})
    (fun n => if |S.rap n| < T then S.w n else 0)]
  change (∑' n : {n : ℤ × ℤ // n ∈ S.Ek k},
      if |S.rap n.1| < T then S.w n.1 else 0) = _
  rw [← (S.shellEquiv k).tsum_eq
    (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} =>
      if |S.rap n.1| < T then S.w n.1 else 0)]
  apply tsum_congr
  intro p
  rw [TwistedOpen.T2.shellEquiv_val S k p]

lemma summable_ind_w (T : ℝ) (k : ℕ) :
    Summable (fun d : RedIdx S =>
      if S.rap d.1 + (k : ℝ) * S.Delta < T then S.w d.1 else 0) := by
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) S.summable_w
  · by_cases h : S.rap d.1 + (k : ℝ) * S.Delta < T
    · simpa [h] using S.w_nonneg d
    · simp [h]
  · by_cases h : S.rap d.1 + (k : ℝ) * S.Delta < T
    · simp [h]
    · simpa [h] using S.w_nonneg d

lemma Phi_one_eq_sum_shells (T : ℝ) (hT : 0 < T) :
    S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) =
      TwistedOpen3.Setup.Z6 +
        ∑ k ∈ Finset.range (S.Nshell T + 1),
          2 * TwistedOpen3.Setup.Z6 *
            (∑' d : RedIdx S,
              if S.rap d.1 + (k : ℝ) * S.Delta < T then S.w d.1 else 0) := by
  classical
  have h1 : TwistedOpen3.IsBoundedTwist (fun _ : ℤ × ℤ => (1 : ℝ)) :=
    isBoundedTwist_one
  have haxis : Summable (fun n : ℤ × ℤ =>
      S.axisTerm (fun _ : ℤ × ℤ => (1 : ℝ)) n) :=
    TwistedOpen3.Setup.summable_axisTerm S h1
  have hshell : Summable (fun n : ℤ × ℤ =>
      ∑ k ∈ Finset.range (S.Nshell T + 1), shellCut S T k n) :=
    TwistedOpen.T2.summable_finset_sum_real (Finset.range (S.Nshell T + 1))
      (fun k n => shellCut S T k n) (fun k hk => summable_shellCut_n S T k)
  calc
    S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ))
        = ∑' n : ℤ × ℤ, S.cutTerm (fun _ : ℤ × ℤ => (1 : ℝ)) T n :=
          S.Phi_eq_tsum_cut T (fun _ : ℤ × ℤ => (1 : ℝ))
    _ = ∑' n : ℤ × ℤ,
          (S.axisTerm (fun _ : ℤ × ℤ => (1 : ℝ)) n +
            ∑ k ∈ Finset.range (S.Nshell T + 1), shellCut S T k n) := by
          apply tsum_congr
          intro n
          exact cutTerm_one_eq S T hT n
    _ = (∑' n : ℤ × ℤ, S.axisTerm (fun _ : ℤ × ℤ => (1 : ℝ)) n) +
          (∑' n : ℤ × ℤ,
            ∑ k ∈ Finset.range (S.Nshell T + 1), shellCut S T k n) :=
          Summable.tsum_add haxis hshell
    _ = TwistedOpen3.Setup.axis (fun _ : ℤ × ℤ => (1 : ℝ)) +
          ∑ k ∈ Finset.range (S.Nshell T + 1),
            ∑' n : ℤ × ℤ, shellCut S T k n := by
          rw [TwistedOpen3.Setup.axis_eq_tsum_axisTerm S h1]
          rw [Summable.tsum_finsetSum (f := fun k n => shellCut S T k n)
            (s := Finset.range (S.Nshell T + 1))
            (fun k hk => summable_shellCut_n S T k)]
    _ = TwistedOpen3.Setup.Z6 +
          ∑ k ∈ Finset.range (S.Nshell T + 1),
            2 * TwistedOpen3.Setup.Z6 *
              (∑' d : RedIdx S,
                if S.rap d.1 + (k : ℝ) * S.Delta < T then S.w d.1 else 0) := by
          rw [axis_one]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          rw [tsum_shellCut_eq S T k]
          exact tsum_shellIdx_cut S T k

theorem exact_staircase (T : ℝ) (hT : 0 < T) :
    TwistedOpen.Phi S.r T (fun _ : TwistedOpen.Pt => (1 : ℝ)) =
      TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 *
        (∑' d : RedIdx S, S.w d.1 * Kd S T d.1) := by
  classical
  have h1 : TwistedOpen3.IsBoundedTwist (fun _ : ℤ × ℤ => (1 : ℝ)) :=
    isBoundedTwist_one
  have hPhi : S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ)) =
      TwistedOpen.Phi S.r T (fun _ : TwistedOpen.Pt => (1 : ℝ)) := by
    simpa using (TwistedOpen.T2.Phi_eq S T (fun _ : ℤ × ℤ => (1 : ℝ)))
  rw [← hPhi, Phi_one_eq_sum_shells S T hT]
  congr 1
  -- exchange the finite sum in k with the tsum over d
  have hexch :
      (∑ k ∈ Finset.range (S.Nshell T + 1),
          2 * TwistedOpen3.Setup.Z6 *
            (∑' d : RedIdx S,
              if S.rap d.1 + (k : ℝ) * S.Delta < T then S.w d.1 else 0))
        = 2 * TwistedOpen3.Setup.Z6 *
          (∑' d : RedIdx S,
            ∑ k ∈ Finset.range (S.Nshell T + 1),
              if S.rap d.1 + (k : ℝ) * S.Delta < T then S.w d.1 else 0) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Summable.tsum_finsetSum (f := fun (k : ℕ) (d : RedIdx S) =>
        if S.rap d.1 + (k : ℝ) * S.Delta < T then S.w d.1 else 0)
      (s := Finset.range (S.Nshell T + 1))
      (fun k hk => summable_ind_w S T k)]
  rw [hexch]
  congr 1
  apply tsum_congr
  intro d
  have hsumw : (∑ k ∈ Finset.range (S.Nshell T + 1),
      if S.rap d.1 + (k : ℝ) * S.Delta < T then S.w d.1 else 0)
      = S.w d.1 * (∑ k ∈ Finset.range (S.Nshell T + 1),
          if S.rap d.1 + (k : ℝ) * S.Delta < T then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : S.rap d.1 + (k : ℝ) * S.Delta < T <;> simp [h]
  rw [hsumw, sum_indicator_range_eq_Kd S T hT d.1 (S.reduced_rap_pos d.2)]

end T8

namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

variable (S : TwistedOpen3.Setup)

/-- Theorem 8.7 at `r = √D`: the exact staircase in the vocabulary of
`twisted_open_defs.lean`. -/
theorem exact_staircase_paper (T : ℝ) (hT : 0 < T) :
    TwistedOpen.Phi S.r T (fun _ : TwistedOpen.Pt => (1 : ℝ)) =
      TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 *
        (∑' d : {d : TwistedOpen.Pt // TwistedOpen.IsReduced S.r S.Delta d},
          TwistedOpen.wO S.r d.1 *
            max 0 (((Int.ceil ((T - TwistedOpen.vartheta S.r d.1) / S.Delta)) : ℤ) : ℝ)) := by
  rw [exact_staircase S T hT]
  congr 1
  let e : RedIdx S ≃ {d : TwistedOpen.Pt // TwistedOpen.IsReduced S.r S.Delta d} :=
    Equiv.subtypeEquivRight (fun d => TwistedOpen.T2.reduced_iff_isReduced S d)
  rw [← e.tsum_eq
    (fun d : {d : TwistedOpen.Pt // TwistedOpen.IsReduced S.r S.Delta d} =>
      TwistedOpen.wO S.r d.1 *
        max 0 (((Int.ceil ((T - TwistedOpen.vartheta S.r d.1) / S.Delta)) : ℤ) : ℝ))]
  simp only [e, Equiv.subtypeEquivRight_apply_coe]
  congr 1
  apply tsum_congr
  intro d
  have hw : S.w d.1 = TwistedOpen.wO S.r d.1 := (TwistedOpen.T2.wO_eq_w S d.1).symm
  have hr : S.rap d.1 = TwistedOpen.vartheta S.r d.1 := rfl
  unfold Kd
  rw [hw, hr]

end T8

namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

variable (S : TwistedOpen3.Setup)

lemma ceil_eq_add_one_sub_fract {x : ℝ} (h : Int.fract x ≠ 0) :
    ((Int.ceil x : ℤ) : ℝ) = x + 1 - Int.fract x := by
  have hpos : 0 < Int.fract x :=
    lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h)
  have hx : x = (Int.floor x : ℝ) + Int.fract x := by
    have := Int.self_sub_floor x
    linarith
  have hfl : (Int.floor x : ℝ) < x := by linarith
  have hlt : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
  have hceil : Int.ceil x = Int.floor x + 1 := by
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [hceil]
  push_cast
  linarith

lemma summable_w_rap :
    Summable (fun d : RedIdx S => S.w d.1 * S.rap d.1) := by
  have hbase : Summable (fun d : RedIdx S => S.Delta * S.w d.1) :=
    S.summable_w.mul_left S.Delta
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hbase
  · exact mul_nonneg (S.w_nonneg d) (le_of_lt (S.reduced_rap_pos d.2))
  · have hw := S.w_nonneg d
    have hr := S.reduced_rap_le d.2
    nlinarith

lemma summable_w_fract (T : ℝ) :
    Summable (fun d : RedIdx S => S.w d.1 * Int.fract ((T - S.rap d.1) / S.Delta)) := by
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) S.summable_w
  · exact mul_nonneg (S.w_nonneg d) (Int.fract_nonneg _)
  · have hw := S.w_nonneg d
    have hf := Int.fract_lt_one ((T - S.rap d.1) / S.Delta)
    nlinarith

/-- `A_1 = Σ_O w_O α_O` at `r = √D`, where `α_O = ϑ_O`. -/
noncomputable def A1 : ℝ :=
  ∑' d : RedIdx S, S.w d.1 * S.rap d.1

/-- `B_r^{per}(T)` at `r = √D` (with `E = 0`, `λ_O = 0`). -/
noncomputable def Bper (T : ℝ) : ℝ :=
  TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 *
    (S.W - A1 S / S.Delta -
      ∑' d : RedIdx S, S.w d.1 * Int.fract ((T - S.rap d.1) / S.Delta))

lemma Phi_eq_periodic_off_boundary (T : ℝ) (hT : 0 < T)
    (hbd : ∀ d : RedIdx S, Int.fract ((T - S.rap d.1) / S.Delta) ≠ 0) :
    TwistedOpen.Phi S.r T (fun _ : TwistedOpen.Pt => (1 : ℝ)) =
      (2 * TwistedOpen3.Setup.Z6 / S.Delta) * S.W * T + Bper S T := by
  classical
  rw [exact_staircase S T hT]
  have hΔ := S.Delta_pos
  let Fd : RedIdx S → ℝ := fun d => Int.fract ((T - S.rap d.1) / S.Delta)
  have hterm : ∀ d : RedIdx S,
      S.w d.1 * Kd S T d.1 =
        ((T / S.Delta) * S.w d.1 +
          (-(1 / S.Delta)) * (S.w d.1 * S.rap d.1) +
          S.w d.1) +
          (-1) * (S.w d.1 * Fd d) := by
    intro d
    have hrap0 := S.reduced_rap_pos d.2
    have hraple := S.reduced_rap_le d.2
    have hxgt : (-1 : ℝ) < (T - S.rap d.1) / S.Delta := by
      rw [lt_div_iff₀ hΔ]
      nlinarith [hT, hraple]
    have hceil_nonneg : 0 ≤ Int.ceil ((T - S.rap d.1) / S.Delta) :=
      Int.ceil_nonneg_of_neg_one_lt hxgt
    have hKd : Kd S T d.1 = ((Int.ceil ((T - S.rap d.1) / S.Delta) : ℤ) : ℝ) := by
      unfold Kd
      exact max_eq_right (by exact_mod_cast hceil_nonneg)
    rw [hKd, ceil_eq_add_one_sub_fract (hbd d)]
    dsimp [Fd]
    ring
  have hf1 : Summable (fun d : RedIdx S => (T / S.Delta) * S.w d.1) :=
    S.summable_w.mul_left _
  have hf2 : Summable (fun d : RedIdx S =>
      (-(1 / S.Delta)) * (S.w d.1 * S.rap d.1)) :=
    (summable_w_rap S).mul_left _
  have hf3 : Summable (fun d : RedIdx S => S.w d.1) := S.summable_w
  have hf4 : Summable (fun d : RedIdx S => (-1) * (S.w d.1 * Fd d)) :=
    (summable_w_fract S T).mul_left _
  have hf12 : Summable (fun d : RedIdx S =>
      (T / S.Delta) * S.w d.1 + (-(1 / S.Delta)) * (S.w d.1 * S.rap d.1)) :=
    hf1.add hf2
  have hf123 : Summable (fun d : RedIdx S =>
      ((T / S.Delta) * S.w d.1 + (-(1 / S.Delta)) * (S.w d.1 * S.rap d.1)) +
        S.w d.1) :=
    hf12.add hf3
  have hsum_eq : (∑' d : RedIdx S, S.w d.1 * Kd S T d.1)
      = (∑' d : RedIdx S, (T / S.Delta) * S.w d.1) +
        (∑' d : RedIdx S, (-(1 / S.Delta)) * (S.w d.1 * S.rap d.1)) +
        (∑' d : RedIdx S, S.w d.1) +
        (∑' d : RedIdx S, (-1) * (S.w d.1 * Fd d)) := by
    rw [tsum_congr hterm]
    rw [Summable.tsum_add hf123 hf4]
    rw [Summable.tsum_add hf12 hf3]
    rw [Summable.tsum_add hf1 hf2]
  have h1 : (∑' d : RedIdx S, (T / S.Delta) * S.w d.1) =
      (T / S.Delta) * S.W := by
    rw [tsum_mul_left]; rfl
  have h2 : (∑' d : RedIdx S, (-(1 / S.Delta)) * (S.w d.1 * S.rap d.1)) =
      (-(1 / S.Delta)) * A1 S := by
    rw [tsum_mul_left]; rfl
  have h3 : (∑' d : RedIdx S, S.w d.1) = S.W := rfl
  have h4 : (∑' d : RedIdx S, (-1) * (S.w d.1 * Fd d)) =
      (-1) * (∑' d : RedIdx S, S.w d.1 * Fd d) := by
    rw [tsum_mul_left]
  rw [hsum_eq, h1, h2, h3, h4]
  unfold Bper
  dsimp [Fd]
  field_simp [ne_of_gt hΔ]
  ring

end T8

namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

variable (S : TwistedOpen3.Setup)

lemma Bper_add_Delta (T : ℝ) : Bper S (T + S.Delta) = Bper S T := by
  classical
  unfold Bper
  congr 1
  congr 1
  congr 1
  have hfrac : ∀ d : RedIdx S,
      Int.fract (((T + S.Delta) - S.rap d.1) / S.Delta) =
        Int.fract ((T - S.rap d.1) / S.Delta) := by
    intro d
    have hΔne : S.Delta ≠ 0 := ne_of_gt S.Delta_pos
    have hrew : ((T + S.Delta) - S.rap d.1) / S.Delta =
        (T - S.rap d.1) / S.Delta + (1 : ℤ) := by
      field_simp [hΔne]
      ring
    rw [hrew]
    simpa using (Int.fract_add_intCast ((T - S.rap d.1) / S.Delta) (1 : ℤ))
  apply tsum_congr
  intro d
  rw [hfrac d]

lemma Gpaper_one_eq_C0 (k : ℕ) :
    TwistedOpen.T2.Gpaper S (fun _ : TwistedOpen.Pt => (1 : ℝ)) k = TwistedOpen.T2.C0 S := by
  rw [TwistedOpen.T2.Gpaper_eq_shell_w S (fun _ : TwistedOpen.Pt => (1 : ℝ)) k]
  simp only [one_mul]
  rw [← TwistedOpen.T2.shell_mass S k]
  apply tsum_congr
  intro n
  rw [TwistedOpen.T2.w_eq_inv_cube S n.1]

lemma Gcesaro_one_tendsto :
    Tendsto (fun K : ℕ => TwistedOpen.T2.Gcesaro S (fun _ : TwistedOpen.Pt => (1 : ℝ)) K)
      atTop (𝓝 (TwistedOpen.T2.C0 S)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  unfold TwistedOpen.T2.Gcesaro
  rw [Finset.sum_congr rfl (fun k hk => Gpaper_one_eq_C0 S k)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  field_simp [hKne]

/-- At `r = √D` the untwisted amplitude is `a_η(1) = 2 ζ(6) W / Δ`. -/
theorem hasAmplitude_one :
    TwistedOpen.HasAmplitude S.r (fun _ : TwistedOpen.Pt => (1 : ℝ))
      ((2 * TwistedOpen3.Setup.Z6 / S.Delta) * S.W) := by
  have h1 : TwistedOpen3.IsBoundedTwist (fun _ : ℤ × ℤ => (1 : ℝ)) :=
    isBoundedTwist_one
  have hC := Gcesaro_one_tendsto S
  have hA := TwistedOpen.T2.hasAmplitude_of_tendsto_G S h1 hC
  -- hA : HasAmplitude S.r 1 (C0 / Δ)
  have hC0 : TwistedOpen.T2.C0 S = 2 * TwistedOpen3.Setup.Z6 * S.W := by
    unfold TwistedOpen.T2.C0
    rw [TwistedOpen.T2.zeta6_eq_Z6]
  rw [hC0] at hA
  convert hA using 1
  field_simp [ne_of_gt S.Delta_pos]

end T8

namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

variable (S : TwistedOpen3.Setup)

lemma Kd_nonneg (T : ℝ) (d : ℤ × ℤ) : 0 ≤ Kd S T d := by
  unfold Kd
  exact le_max_left _ _

lemma Kd_le_of_pos {T : ℝ} (hT : 0 < T) (d : ℤ × ℤ) (hrap : 0 < S.rap d) :
    Kd S T d ≤ max 0 ((Int.ceil (T / S.Delta) : ℤ) : ℝ) := by
  unfold Kd
  apply max_le
  · exact le_max_left _ _
  · have hx : (T - S.rap d) / S.Delta < T / S.Delta := by
      rw [div_lt_div_iff_of_pos_right S.Delta_pos]
      linarith
    have hceil : Int.ceil ((T - S.rap d) / S.Delta) ≤ Int.ceil (T / S.Delta) :=
      Int.ceil_mono hx.le
    have hcast : ((Int.ceil ((T - S.rap d) / S.Delta) : ℤ) : ℝ) ≤
        ((Int.ceil (T / S.Delta) : ℤ) : ℝ) := by exact_mod_cast hceil
    exact le_trans hcast (le_max_right _ _)

lemma summable_w_Kd (T : ℝ) (hT : 0 < T) :
    Summable (fun d : RedIdx S => S.w d.1 * Kd S T d.1) := by
  let C : ℝ := max 0 ((Int.ceil (T / S.Delta) : ℤ) : ℝ)
  have hbase : Summable (fun d : RedIdx S => C * S.w d.1) :=
    S.summable_w.mul_left C
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hbase
  · exact mul_nonneg (S.w_nonneg d) (Kd_nonneg S T d.1)
  · have hK := Kd_le_of_pos S hT d.1 (S.reduced_rap_pos d.2)
    have hw := S.w_nonneg d
    nlinarith

/-- The amplitude at `r = √D` written with `W = Σ_O Q_r(d_O)^{-3}` as in the paper. -/
theorem hasAmplitude_one_paper :
    TwistedOpen.HasAmplitude S.r (fun _ : TwistedOpen.Pt => (1 : ℝ))
      ((2 * TwistedOpen3.Setup.Z6 / S.Delta) *
        (∑' d : {d : TwistedOpen.Pt // TwistedOpen.IsReduced S.r S.Delta d},
          TwistedOpen.wO S.r d.1)) := by
  have h := hasAmplitude_one S
  convert h using 1
  congr 1
  let e : RedIdx S ≃ {d : TwistedOpen.Pt // TwistedOpen.IsReduced S.r S.Delta d} :=
    Equiv.subtypeEquivRight (fun d => TwistedOpen.T2.reduced_iff_isReduced S d)
  rw [← e.tsum_eq (fun d : {d : TwistedOpen.Pt // TwistedOpen.IsReduced S.r S.Delta d} =>
    TwistedOpen.wO S.r d.1)]
  apply tsum_congr
  intro d
  rw [show (e d).1 = d.1 from rfl]
  exact TwistedOpen.T2.wO_eq_w S d.1

/-- The Pell datum `r = √2`, `ε = 3 + 2√2`. -/
def sqrt2Setup : TwistedOpen3.Setup where
  D := 2
  hD := by norm_num
  hnsq := by
    rintro ⟨k, hk⟩
    have hk2 : k * k = 2 := by exact_mod_cast hk.symm
    have hklo : -2 ≤ k := by nlinarith [sq_nonneg (k + 2)]
    have hkhi : k ≤ 2 := by nlinarith [sq_nonneg (k - 2)]
    interval_cases k <;> norm_num at hk2
  u := 3
  v := 2
  hu := by norm_num
  hv := by norm_num
  hpell := by norm_num

/-- Non-vacuous instance: the exact staircase at `r = √2`. -/
theorem exact_staircase_sqrt2 (T : ℝ) (hT : 0 < T) :
    TwistedOpen.Phi sqrt2Setup.r T (fun _ : TwistedOpen.Pt => (1 : ℝ)) =
      TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 *
        (∑' d : RedIdx sqrt2Setup,
          sqrt2Setup.w d.1 * Kd sqrt2Setup T d.1) :=
  exact_staircase sqrt2Setup T hT

/-- Non-vacuous instance: `a_η(1) = 2 ζ(6) W / Δ` at `r = √2`. -/
theorem hasAmplitude_one_sqrt2 :
    TwistedOpen.HasAmplitude sqrt2Setup.r (fun _ : TwistedOpen.Pt => (1 : ℝ))
      ((2 * TwistedOpen3.Setup.Z6 / sqrt2Setup.Delta) * sqrt2Setup.W) :=
  hasAmplitude_one sqrt2Setup

end T8

namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

variable (S : TwistedOpen3.Setup)

/-- The paper's reduced family `PP` at `r = √D`. -/
abbrev RedPaper (S : TwistedOpen3.Setup) :=
  {d : TwistedOpen.Pt // TwistedOpen.IsReduced S.r S.Delta d}

/-- `W = Σ_O w_O` in the paper's vocabulary. -/
noncomputable def Wpaper : ℝ :=
  ∑' d : RedPaper S, TwistedOpen.wO S.r d.1

/-- `A_1 = Σ_O w_O α_O` at `r = √D`, where `α_O = ϑ_O`. -/
noncomputable def A1paper : ℝ :=
  ∑' d : RedPaper S,
    TwistedOpen.wO S.r d.1 * TwistedOpen.vartheta S.r d.1

/-- `B_r^{per}` at `r = √D`, in the paper's vocabulary. -/
noncomputable def BperPaper (T : ℝ) : ℝ :=
  TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 *
    (Wpaper S - A1paper S / S.Delta -
      ∑' d : RedPaper S,
        TwistedOpen.wO S.r d.1 *
          Int.fract ((T - TwistedOpen.vartheta S.r d.1) / S.Delta))

lemma reindex_red :
    ∃ e : RedIdx S ≃ RedPaper S, ∀ d, (e d).1 = d.1 :=
  ⟨Equiv.subtypeEquivRight (fun d => TwistedOpen.T2.reduced_iff_isReduced S d),
   fun d => rfl⟩

lemma Wpaper_eq : Wpaper S = S.W := by
  let e : RedIdx S ≃ RedPaper S :=
    Equiv.subtypeEquivRight (fun d => TwistedOpen.T2.reduced_iff_isReduced S d)
  unfold Wpaper TwistedOpen3.Setup.W
  rw [← e.tsum_eq (fun d : RedPaper S => TwistedOpen.wO S.r d.1)]
  apply tsum_congr
  intro d
  rw [show (e d).1 = d.1 from rfl]
  exact TwistedOpen.T2.wO_eq_w S d.1

lemma A1paper_eq : A1paper S = A1 S := by
  let e : RedIdx S ≃ RedPaper S :=
    Equiv.subtypeEquivRight (fun d => TwistedOpen.T2.reduced_iff_isReduced S d)
  unfold A1paper A1
  rw [← e.tsum_eq (fun d : RedPaper S =>
    TwistedOpen.wO S.r d.1 * TwistedOpen.vartheta S.r d.1)]
  apply tsum_congr
  intro d
  rw [show (e d).1 = d.1 from rfl]
  have hw : S.w d.1 = TwistedOpen.wO S.r d.1 := (TwistedOpen.T2.wO_eq_w S d.1).symm
  have hr : S.rap d.1 = TwistedOpen.vartheta S.r d.1 := rfl
  rw [hw, hr]

lemma BperPaper_eq (T : ℝ) : BperPaper S T = Bper S T := by
  unfold BperPaper Bper
  rw [Wpaper_eq S, ← A1paper_eq S]
  congr 1; congr 1; congr 1
  let e : RedIdx S ≃ RedPaper S :=
    Equiv.subtypeEquivRight (fun d => TwistedOpen.T2.reduced_iff_isReduced S d)
  rw [← e.tsum_eq (fun d : RedPaper S =>
    TwistedOpen.wO S.r d.1 *
      Int.fract ((T - TwistedOpen.vartheta S.r d.1) / S.Delta))]
  apply tsum_congr
  intro d
  rw [show (e d).1 = d.1 from rfl]
  have hw : S.w d.1 = TwistedOpen.wO S.r d.1 := (TwistedOpen.T2.wO_eq_w S d.1).symm
  have hr : S.rap d.1 = TwistedOpen.vartheta S.r d.1 := rfl
  rw [hw, hr]

/-- The exact `O(1)` expansion at `r = √D` in the paper's vocabulary. -/
theorem periodic_expansion_paper (T : ℝ) (hT : 0 < T)
    (hbd : ∀ d : RedPaper S,
      Int.fract ((T - TwistedOpen.vartheta S.r d.1) / S.Delta) ≠ 0) :
    TwistedOpen.Phi S.r T (fun _ : TwistedOpen.Pt => (1 : ℝ)) =
      (2 * TwistedOpen3.Setup.Z6 / S.Delta) * Wpaper S * T + BperPaper S T := by
  have hbd' : ∀ d : RedIdx S, Int.fract ((T - S.rap d.1) / S.Delta) ≠ 0 := by
    intro d
    have hr : S.rap d.1 = TwistedOpen.vartheta S.r d.1 := rfl
    rw [hr]
    exact hbd ⟨d.1, (TwistedOpen.T2.reduced_iff_isReduced S d.1).mp d.2⟩
  have h := Phi_eq_periodic_off_boundary S T hT hbd'
  rw [h, ← BperPaper_eq S T, ← Wpaper_eq S]

lemma BperPaper_add_Delta (T : ℝ) : BperPaper S (T + S.Delta) = BperPaper S T := by
  rw [BperPaper_eq, BperPaper_eq, Bper_add_Delta]

end T8

open scoped BigOperators Topology
open Filter MeasureTheory

namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

lemma intervalIntegral_fract_zero_one :
    ∫ x in (0:ℝ)..1, Int.fract x = (1/2 : ℝ) := by
  have hcongr : ∫ x in (0:ℝ)..1, Int.fract x = ∫ x in (0:ℝ)..1, x := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have hfl : Int.floor x = 0 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hx.1, hx.2]
    have h := Int.self_sub_floor x
    rw [hfl] at h
    push_cast at h
    linarith
  rw [hcongr]
  simp

lemma periodic_fract : Function.Periodic (fun x : ℝ => Int.fract x) 1 := by
  intro x
  simpa using Int.fract_add_intCast x (1 : ℤ)

lemma integral_fract_shift (a Δ : ℝ) (hΔ : 0 < Δ) :
    ∫ x in (0:ℝ)..Δ, Int.fract ((x - a)/Δ) = Δ / 2 := by
  have hΔne : Δ ≠ 0 := ne_of_gt hΔ
  have hrew : (fun x : ℝ => Int.fract ((x - a)/Δ)) =
      (fun x : ℝ => Int.fract (x / Δ - a / Δ)) := by
    funext x; congr 1; field_simp [hΔne]
  rw [hrew, intervalIntegral.integral_comp_div_sub (f := fun x : ℝ => Int.fract x) hΔne (a/Δ)]
  simp only [zero_div, div_self hΔne, smul_eq_mul]
  have hper := periodic_fract.intervalIntegral_add_eq (t := (0:ℝ)/Δ - a/Δ) (s := 0)
  -- hper: ∫ x in t..t+1, fract = ∫ x in 0..0+1, fract
  have hlow : (0:ℝ) / Δ - a / Δ = -(a/Δ) := by ring
  have hlow' : (0:ℝ) - a/Δ = -(a/Δ) := by ring
  have hup : (1:ℝ) - a/Δ = (0:ℝ)/Δ - a/Δ + 1 := by ring
  rw [hlow] at hper
  rw [hlow']
  rw [show (1:ℝ) - a/Δ = -(a/Δ) + 1 by ring]
  rw [hper]
  simp [intervalIntegral_fract_zero_one]
  ring


variable (S : TwistedOpen3.Setup)

noncomputable def Ffract (d : RedIdx S) (x : ℝ) : ℝ :=
  S.w d.1 * Int.fract ((x - S.rap d.1) / S.Delta)

lemma measurable_fract_shift (a Δ : ℝ) :
    Measurable (fun x : ℝ => Int.fract ((x - a) / Δ)) := by
  apply measurable_fract.comp
  fun_prop

lemma integrable_Ffract (d : RedIdx S) :
    Integrable (Ffract S d) (volume.restrict (Set.Ioc (0:ℝ) S.Delta)) := by
  refine Integrable.of_bound ?_ (S.w d.1) ?_
  · exact (measurable_const.mul
      (measurable_fract_shift (S.rap d.1) S.Delta)).aestronglyMeasurable
  · filter_upwards with x
    unfold Ffract
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hf0 := Int.fract_nonneg ((x - S.rap d.1) / S.Delta)
    have hf1 := Int.fract_lt_one ((x - S.rap d.1) / S.Delta)
    rw [abs_of_nonneg hf0]
    nlinarith [S.w_nonneg d]

lemma integral_Ffract (d : RedIdx S) :
    ∫ x, Ffract S d x ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta))
      = S.w d.1 * (S.Delta / 2) := by
  unfold Ffract
  rw [MeasureTheory.integral_const_mul]
  rw [← intervalIntegral.integral_of_le S.Delta_pos.le]
  rw [integral_fract_shift (S.rap d.1) S.Delta S.Delta_pos]

lemma integral_norm_Ffract_le (d : RedIdx S) :
    ∫ x, ‖Ffract S d x‖ ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta))
      ≤ S.w d.1 * S.Delta := by
  have hInt : Integrable (fun _ : ℝ => S.w d.1)
      (volume.restrict (Set.Ioc (0:ℝ) S.Delta)) := integrable_const _
  have hle : (fun x => ‖Ffract S d x‖) ≤ᵐ[volume.restrict (Set.Ioc (0:ℝ) S.Delta)]
      fun _ => S.w d.1 := by
    filter_upwards with x
    unfold Ffract
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hf0 := Int.fract_nonneg ((x - S.rap d.1) / S.Delta)
    have hf1 := Int.fract_lt_one ((x - S.rap d.1) / S.Delta)
    rw [abs_of_nonneg hf0]
    nlinarith [S.w_nonneg d]
  calc ∫ x, ‖Ffract S d x‖ ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta))
      ≤ ∫ _x, S.w d.1 ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta)) :=
        MeasureTheory.integral_mono_ae (integrable_Ffract S d).norm hInt hle
    _ = S.w d.1 * S.Delta := by
        rw [MeasureTheory.integral_const]
        have hvol : (volume.restrict (Set.Ioc (0:ℝ) S.Delta)).real Set.univ = S.Delta := by
          rw [MeasureTheory.Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
          simp [S.Delta_pos.le]
        rw [hvol]
        simp
        ring

lemma summable_integral_norm_Ffract :
    Summable (fun d : RedIdx S =>
      ∫ x, ‖Ffract S d x‖ ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta))) := by
  have hbase : Summable (fun d : RedIdx S => S.w d.1 * S.Delta) := by
    refine (S.summable_w.mul_right S.Delta)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hbase
  · exact MeasureTheory.integral_nonneg (fun x => norm_nonneg _)
  · exact integral_norm_Ffract_le S d

lemma integral_tsum_fract :
    (∑' d : RedIdx S, S.w d.1 * (S.Delta / 2)) =
      ∫ x, (∑' d : RedIdx S, Ffract S d x)
        ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta)) := by
  have h := MeasureTheory.integral_tsum_of_summable_integral_norm
    (F := fun d : RedIdx S => Ffract S d)
    (fun d => integrable_Ffract S d) (summable_integral_norm_Ffract S)
  -- h : ∑' d, ∫ x, Ffract d x ∂ν = ∫ x, ∑' d, Ffract d x ∂ν
  rw [← h]
  apply tsum_congr
  intro d
  exact (integral_Ffract S d).symm

lemma tsum_weight_half :
    (∑' d : RedIdx S, S.w d.1 * (S.Delta / 2)) = (S.Delta / 2) * S.W := by
  rw [tsum_mul_right]
  rw [show (∑' d : RedIdx S, S.w d.1) = S.W from rfl]
  ring

lemma integrable_tsum_fract :
    Integrable (fun x : ℝ => ∑' d : RedIdx S, Ffract S d x)
      (volume.restrict (Set.Ioc (0:ℝ) S.Delta)) := by
  refine Integrable.of_bound ?_ S.W ?_
  · apply MeasureTheory.AEStronglyMeasurable.tsum
    intro d
    exact (integrable_Ffract S d).1
  · filter_upwards with x
    have hnorm : ∀ d : RedIdx S, ‖Ffract S d x‖ ≤ S.w d.1 := by
      intro d
      unfold Ffract
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.w_nonneg d)]
      have hf0 := Int.fract_nonneg ((x - S.rap d.1) / S.Delta)
      have hf1 := Int.fract_lt_one ((x - S.rap d.1) / S.Delta)
      rw [abs_of_nonneg hf0]
      nlinarith [S.w_nonneg d]
    have hsumm : Summable (fun d : RedIdx S => ‖Ffract S d x‖) :=
      Summable.of_nonneg_of_le (fun d => norm_nonneg _) hnorm S.summable_w
    calc ‖∑' d : RedIdx S, Ffract S d x‖
        ≤ ∑' d : RedIdx S, ‖Ffract S d x‖ := norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' d : RedIdx S, S.w d.1 :=
          Summable.tsum_le_tsum hnorm hsumm S.summable_w
      _ = S.W := rfl


lemma integral_G :
    ∫ x, (∑' d : RedIdx S, Ffract S d x)
        ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta)) = (S.Delta / 2) * S.W := by
  rw [← integral_tsum_fract S, tsum_weight_half S]

lemma Bper_eq_const_sub (x : ℝ) :
    Bper S x = (TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 * (S.W - A1 S / S.Delta)) -
      (2 * TwistedOpen3.Setup.Z6) * (∑' d : RedIdx S, Ffract S d x) := by
  unfold Bper Ffract
  ring

lemma integral_Bper :
    ∫ x, Bper S x ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta))
      = (TwistedOpen3.Setup.Z6 +
          2 * TwistedOpen3.Setup.Z6 * (S.W - A1 S / S.Delta)) * S.Delta -
        (2 * TwistedOpen3.Setup.Z6) * ((S.Delta / 2) * S.W) := by
  have hconst : Integrable (fun _ : ℝ => (TwistedOpen3.Setup.Z6 +
      2 * TwistedOpen3.Setup.Z6 * (S.W - A1 S / S.Delta)))
      (volume.restrict (Set.Ioc (0:ℝ) S.Delta)) := integrable_const _
  have hmul : Integrable (fun x : ℝ => (2 * TwistedOpen3.Setup.Z6) *
      (∑' d : RedIdx S, Ffract S d x))
      (volume.restrict (Set.Ioc (0:ℝ) S.Delta)) :=
    (integrable_tsum_fract S).const_mul (2 * TwistedOpen3.Setup.Z6)
  have hcongr : (fun x : ℝ => Bper S x) = fun x =>
      (TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 * (S.W - A1 S / S.Delta)) -
      (2 * TwistedOpen3.Setup.Z6) * (∑' d : RedIdx S, Ffract S d x) := by
    funext x; exact Bper_eq_const_sub S x
  rw [hcongr]
  rw [MeasureTheory.integral_sub hconst hmul]
  rw [MeasureTheory.integral_const_mul, integral_G S]
  rw [MeasureTheory.integral_const]
  have hvol : (volume.restrict (Set.Ioc (0:ℝ) S.Delta)).real Set.univ = S.Delta := by
    rw [MeasureTheory.Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
    simp [S.Delta_pos.le]
  rw [hvol]
  simp
  ring

/-- The mean of `B_r^{per}` over a period at `r = √D` is
`ζ(6) + 2 ζ(6) (W/2 − A_1/Δ)` (the paper's `E = 0`). -/
theorem Bper_mean :
    (1 / S.Delta) * ∫ x in (0:ℝ)..S.Delta, Bper S x =
      TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 * (S.W / 2 - A1 S / S.Delta) := by
  rw [intervalIntegral.integral_of_le S.Delta_pos.le]
  rw [integral_Bper S]
  field_simp [ne_of_gt S.Delta_pos]
  ring


theorem BperPaper_mean :
    (1 / S.Delta) * ∫ x in (0:ℝ)..S.Delta, BperPaper S x =
      TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 * (Wpaper S / 2 - A1paper S / S.Delta) := by
  have heq : (fun x : ℝ => BperPaper S x) = fun x => Bper S x := by
    funext x; exact BperPaper_eq S x
  rw [heq, Bper_mean S, Wpaper_eq S, A1paper_eq S]


end T8

open scoped BigOperators Topology
open Filter

namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

variable (S : TwistedOpen3.Setup)

/-- The boundary set `{T : ∃ O, (T − α_O)/Δ ∈ ℤ}` (at `r = √D`, `α_O = ϑ_O`). -/
def boundarySet : Set ℝ :=
  {T : ℝ | ∃ d : RedPaper S,
    Int.fract ((T - TwistedOpen.vartheta S.r d.1) / S.Delta) = 0}

lemma boundarySet_countable : (boundarySet S).Countable := by
  classical
  have hfib : ∀ d : RedPaper S,
      {T : ℝ | Int.fract ((T - TwistedOpen.vartheta S.r d.1) / S.Delta) = 0} ⊆
        Set.range (fun m : ℤ =>
          TwistedOpen.vartheta S.r d.1 + (m : ℝ) * S.Delta) := by
    intro d T hT
    rw [Set.mem_setOf_eq, Int.fract_eq_zero_iff] at hT
    rcases hT with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hΔne : S.Delta ≠ 0 := ne_of_gt S.Delta_pos
    have hTm : T - TwistedOpen.vartheta S.r d.1 = (m : ℝ) * S.Delta := by
      field_simp [hΔne] at hm
      linarith
    linarith
  have hbound : boundarySet S =
      ⋃ d : RedPaper S,
        {T : ℝ | Int.fract ((T - TwistedOpen.vartheta S.r d.1) / S.Delta) = 0} := by
    ext T; simp [boundarySet]
  rw [hbound]
  apply Set.countable_iUnion
  intro d
  exact (Set.countable_range _).mono (hfib d)


theorem periodic_expansion_off_boundarySet (T : ℝ) (hT : 0 < T) (hbd : T ∉ boundarySet S) :
    TwistedOpen.Phi S.r T (fun _ : TwistedOpen.Pt => (1 : ℝ)) =
      (2 * TwistedOpen3.Setup.Z6 / S.Delta) * Wpaper S * T + BperPaper S T := by
  apply periodic_expansion_paper S T hT
  intro d hd
  exact hbd ⟨d, hd⟩

end T8
namespace T8

open TwistedOpen3 TwistedOpen3.Setup TwistedOpen

variable (S : TwistedOpen3.Setup)

/-- At `r = √D` the product `m_O = u_0 v_0 = (p − r q)(p + r q)` is the quadratic form
`Q_r(d) = p² − D q²`. -/
lemma u0v0_eq_Q (d : ℤ × ℤ) :
    (((d.1 : ℝ) - S.r * (d.2 : ℝ)) * ((d.1 : ℝ) + S.r * (d.2 : ℝ)))
      = TwistedOpen.Q S.r d := by
  unfold TwistedOpen.Q
  ring

/-- Hence `w_O = Q_r(d_O)^{-3} = m_O^{-3}` at `r = √D`. -/
lemma wO_eq_mO_inv_cube (d : ℤ × ℤ) :
    TwistedOpen.wO S.r d =
      ((((d.1 : ℝ) - S.r * (d.2 : ℝ)) * ((d.1 : ℝ) + S.r * (d.2 : ℝ)))⁻¹) ^ 3 := by
  unfold TwistedOpen.wO
  rw [u0v0_eq_Q S d]

/-- At `r = √D` the factor `((r − r')/(2r))³` of the paper equals `1`. -/
lemma coef_sqrtD_eq_one :
    ((S.r - (-S.r)) / (2 * S.r)) ^ 3 = 1 := by
  have hr : S.r ≠ 0 := ne_of_gt S.r_pos
  field_simp [hr]
  ring

end T8
