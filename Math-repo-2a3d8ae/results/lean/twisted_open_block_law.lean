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

open scoped BigOperators Topology
open Filter

lemma tendsto_eventually_abs_lt {α : Type*} {l : Filter α} {f : α → ℝ} {c η : ℝ}
    (h : Tendsto f l (𝓝 c)) (hη : 0 < η) : ∀ᶠ x in l, |f x - c| < η := by
  rcases (tendsto_order.1 h) with ⟨hlo, hhi⟩
  filter_upwards [hlo (c - η) (by linarith), hhi (c + η) (by linarith)] with x h1 h2
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma tendsto_eventually_lt {α : Type*} {l : Filter α} {f : α → ℝ} {c b : ℝ}
    (h : Tendsto f l (𝓝 c)) (hb : c < b) : ∀ᶠ x in l, f x < b :=
  (tendsto_order.1 h).2 b hb

lemma frequently_of_frequently_comp {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    {f : α → β} {p : β → Prop} (hf : Tendsto f l₁ l₂)
    (h : ∃ᶠ x in l₁, p (f x)) : ∃ᶠ y in l₂, p y := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  obtain ⟨x, hx1, hx2⟩ := (h.and_eventually (hf.eventually hcon)).exists
  exact hx2 hx1


namespace TwistedOpen

/-- Partial sums `A a K = Σ_{k < K} a k`. -/
def A (a : ℕ → ℝ) (K : ℕ) : ℝ := ∑ k ∈ Finset.range K, a k

/-- Cesàro means `C a K = K⁻¹ Σ_{k < K} a k` (`C a 0 = 0`). -/
noncomputable def C (a : ℕ → ℝ) (K : ℕ) : ℝ := (K : ℝ)⁻¹ * A a K

/-- The ceiling clock `K(T) = max 0 ⌈(T − θ)/Δ⌉`. -/
noncomputable def Kclock (Δ θ T : ℝ) : ℕ := ⌈(T - θ) / Δ⌉₊

lemma A_succ (a : ℕ → ℝ) (K : ℕ) : A a (K + 1) = A a K + a K := by
  simp [A, Finset.sum_range_succ]

lemma abs_A_le {a : ℕ → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M) (K : ℕ) :
    |A a K| ≤ M * K := by
  calc |A a K| ≤ ∑ k ∈ Finset.range K, |a k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range K, M := Finset.sum_le_sum (fun k _ => ha k)
    _ = M * K := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

lemma abs_C_le {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha : ∀ k, |a k| ≤ M) (K : ℕ) :
    |C a K| ≤ M := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp only [C, Nat.cast_zero, inv_zero, zero_mul, abs_zero]
    exact hM
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    rw [C, abs_mul, abs_inv, abs_of_pos hKpos]
    calc (K : ℝ)⁻¹ * |A a K| ≤ (K : ℝ)⁻¹ * (M * K) := by
          gcongr
          exact abs_A_le ha K
      _ = M := by field_simp

lemma C_step {a : ℕ → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M) {K : ℕ} (hK : 1 ≤ K) :
    |C a (K + 1) - C a K| ≤ 2 * M / (K + 1) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
  have hEq : C a (K + 1) - C a K = (a K - C a K) / ((K : ℝ) + 1) := by
    rw [C, C, A_succ, hcast]
    field_simp
    ring
  rw [hEq, abs_div, abs_of_pos (by positivity : (0:ℝ) < (K:ℝ) + 1)]
  apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ (K:ℝ) + 1)
  calc |a K - C a K| ≤ |a K| + |C a K| := abs_sub _ _
    _ ≤ M + M := add_le_add (ha K) (abs_C_le (le_trans (abs_nonneg _) (ha 0)) ha K)
    _ = 2 * M := by ring

lemma Kclock_lower {Δ θ T : ℝ} :
    (T - θ) / Δ ≤ ((Kclock Δ θ T : ℕ) : ℝ) := by
  unfold Kclock
  exact Nat.le_ceil _

lemma Kclock_upper {Δ θ T : ℝ} (h : 0 ≤ (T - θ) / Δ) :
    ((Kclock Δ θ T : ℕ) : ℝ) ≤ (T - θ) / Δ + 1 := by
  unfold Kclock
  have := Nat.ceil_lt_add_one h
  linarith

lemma Kclock_tendsto_div {Δ θ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (fun T : ℝ => ((Kclock Δ θ T : ℕ) : ℝ) / T) atTop (𝓝 Δ⁻¹) := by
  have hdiv : ∀ c : ℝ, Tendsto (fun T : ℝ => c / T) atTop (𝓝 0) := fun c => by
    simpa using (tendsto_const_nhds (x := c)).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hlo : Tendsto (fun T : ℝ => ((T - θ) / Δ) / T) atTop (𝓝 Δ⁻¹) := by
    have h1 : Tendsto (fun T : ℝ => (1 - θ / T) / Δ) atTop (𝓝 ((1 - 0) / Δ)) := by
      refine Tendsto.div_const ?_ Δ
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hdiv θ)
    have heq : (fun T : ℝ => ((T - θ) / Δ) / T) =ᶠ[atTop] fun T : ℝ => (1 - θ / T) / Δ := by
      filter_upwards [Filter.eventually_ne_atTop (0:ℝ)] with T hT
      field_simp
    have h2 : Tendsto (fun T : ℝ => ((T - θ) / Δ) / T) atTop (𝓝 ((1 - 0) / Δ)) :=
      h1.congr' heq.symm
    simpa using h2
  have hhi : Tendsto (fun T : ℝ => ((T - θ) / Δ + 1) / T) atTop (𝓝 Δ⁻¹) := by
    have h1 : Tendsto (fun T : ℝ => ((T - θ) / Δ) / T + 1 / T) atTop (𝓝 (Δ⁻¹ + 0)) := by
      refine Tendsto.add hlo ?_
      exact hdiv (1:ℝ)
    have heq : (fun T : ℝ => ((T - θ) / Δ + 1) / T) =ᶠ[atTop] fun T : ℝ => ((T - θ) / Δ) / T + 1 / T := by
      filter_upwards [Filter.eventually_ne_atTop (0:ℝ)] with T hT
      field_simp
    have h2 : Tendsto (fun T : ℝ => ((T - θ) / Δ + 1) / T) atTop (𝓝 (Δ⁻¹ + 0)) :=
      h1.congr' heq.symm
    simpa using h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop (max θ 0)] with T hT
    have hT0 : 0 < T := lt_of_le_of_lt (le_max_right _ _) hT
    exact div_le_div_of_nonneg_right (Kclock_lower) (le_of_lt hT0)
  · filter_upwards [eventually_gt_atTop (max θ 0)] with T hT
    have hT0 : 0 < T := lt_of_le_of_lt (le_max_right _ _) hT
    have hθ : θ < T := lt_of_le_of_lt (le_max_left _ _) hT
    have hnonneg : 0 ≤ (T - θ) / Δ := div_nonneg (by linarith) (le_of_lt hΔ)
    exact div_le_div_of_nonneg_right (Kclock_upper hnonneg) (le_of_lt hT0)

/-! ## The clock: composition and right inverse -/

lemma Kclock_tendsto_atTop {Δ θ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (fun T : ℝ => Kclock Δ θ T) atTop atTop := by
  rw [tendsto_atTop]
  intro N
  filter_upwards [eventually_ge_atTop (θ + (N : ℝ) * Δ)] with T hT
  have h : (N : ℝ) ≤ (T - θ) / Δ := by
    rw [le_div_iff₀ hΔ]
    nlinarith [hT]
  have h' : (N : ℝ) ≤ ((Kclock Δ θ T : ℕ) : ℝ) := le_trans h (Kclock_lower (θ := θ) (Δ := Δ) (T := T))
  exact_mod_cast h'

lemma Kclock_right_inv {Δ θ : ℝ} (hΔ : 0 < Δ) (K : ℕ) :
    Kclock Δ θ (θ + (K : ℝ) * Δ) = K := by
  unfold Kclock
  have h : (θ + (K : ℝ) * Δ - θ) / Δ = (K : ℝ) := by
    field_simp
    ring
  rw [h]
  exact Nat.ceil_natCast K

/-- Clock-composition lemma: if `N` tends to infinity and has a right inverse `T` along
`atTop`, then `limsup v (N t) = limsup v K`. -/
lemma limsup_clock_eq {v : ℕ → ℝ} {m M : ℝ} (hlo : ∀ K, m ≤ v K) (hhi : ∀ K, v K ≤ M)
    {N : ℝ → ℕ} {T : ℕ → ℝ} (hN : Tendsto N atTop atTop) (hT : Tendsto T atTop atTop)
    (hNT : ∀ᶠ K in atTop, N (T K) = K) :
    Filter.limsup (fun t : ℝ => v (N t)) atTop = Filter.limsup v atTop := by
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) v :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hhi)
  have hcobN : (map N atTop).IsCoboundedUnder (· ≤ ·) v :=
    isCoboundedUnder_le_of_eventually_le (map N atTop) (Eventually.of_forall hlo)
  apply le_antisymm
  · exact hN.limsup_comp_le_limsup (u := v) hcobN hbdd
  · have hcobT : (map T atTop).IsCoboundedUnder (· ≤ ·) (fun t : ℝ => v (N t)) :=
      isCoboundedUnder_le_of_eventually_le (map T atTop) (Eventually.of_forall fun t => hlo (N t))
    have hbddT : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ => v (N t)) :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun t => hhi (N t))
    have h := hT.limsup_comp_le_limsup (u := fun t : ℝ => v (N t)) hcobT hbddT
    have heq : (fun t : ℝ => v (N t)) ∘ T =ᶠ[atTop] v := by
      filter_upwards [hNT] with K hK
      simp [hK]
    rwa [Filter.limsup_congr heq] at h


/-- **Upper bound in the block law.** -/
lemma stair_limsup_le {a : ℕ → ℝ} {M Δ θ : ℝ} (hM : 0 ≤ M) (ha : ∀ k, |a k| ≤ M)
    (hΔ : 0 < Δ) (_hθ : 0 < θ) :
    Filter.limsup (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop
      ≤ Δ⁻¹ * Filter.limsup (C a) atTop := by
  set L := Filter.limsup (C a) atTop with hL
  have hcobC : atTop.IsCoboundedUnder (· ≤ ·) (C a) :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun K => (abs_le.mp (abs_C_le hM ha K)).1)
  have hbddC : atTop.IsBoundedUnder (· ≤ ·) (C a) :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun K => (abs_le.mp (abs_C_le hM ha K)).2)
  have hKt : Tendsto (fun T : ℝ => Kclock Δ θ T) atTop atTop := Kclock_tendsto_atTop hΔ
  have hratio := Kclock_tendsto_div (θ := θ) hΔ
  have hlarge : ∀ᶠ T : ℝ in atTop, 1 ≤ Kclock Δ θ T := hKt.eventually (eventually_ge_atTop 1)
  have hratio_hi : ∀ᶠ T : ℝ in atTop, ((Kclock Δ θ T : ℕ) : ℝ) / T ≤ Δ⁻¹ + 1 := by
    have h1 : ∀ᶠ T : ℝ in atTop, ((Kclock Δ θ T : ℕ) : ℝ) / T < Δ⁻¹ + 1 :=
      tendsto_eventually_lt hratio (by linarith)
    filter_upwards [h1] with T hT
    linarith
  have hu_bound : ∀ᶠ T : ℝ in atTop,
      |A a (Kclock Δ θ T) / T| ≤ (Δ⁻¹ + 1) * M := by
    filter_upwards [hlarge, hratio_hi, eventually_gt_atTop (0 : ℝ)] with T hT1 hT2 hTpos
    have hKpos : 0 < ((Kclock Δ θ T : ℕ) : ℝ) := by exact_mod_cast hT1
    have hu_eq : A a (Kclock Δ θ T) / T = (((Kclock Δ θ T : ℕ) : ℝ) / T) * C a (Kclock Δ θ T) := by
      rw [C]
      field_simp [ne_of_gt hKpos, ne_of_gt hTpos]
    rw [hu_eq, abs_mul]
    have h1 : |((Kclock Δ θ T : ℕ) : ℝ) / T| ≤ Δ⁻¹ + 1 := by
      rw [abs_of_nonneg (div_nonneg (le_of_lt hKpos) (le_of_lt hTpos))]
      exact hT2
    exact mul_le_mul h1 (abs_C_le hM ha (Kclock Δ θ T)) (abs_nonneg _) (by positivity)
  have hcobu : atTop.IsCoboundedUnder (· ≤ ·) (fun T : ℝ => A a (Kclock Δ θ T) / T) :=
    isCoboundedUnder_le_of_eventually_le atTop (by
      filter_upwards [hu_bound] with T hT
      exact (abs_le.mp hT).1)
  have hbddu : atTop.IsBoundedUnder (· ≤ ·) (fun T : ℝ => A a (Kclock Δ θ T) / T) :=
    isBoundedUnder_of_eventually_le (by
      filter_upwards [hu_bound] with T hT
      exact (abs_le.mp hT).2)
  rw [Filter.limsup_le_iff hcobu hbddu]
  intro y hy
  have hyΔ : L < Δ * y := by
    have := mul_lt_mul_of_pos_left hy hΔ
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hΔ), one_mul] at this
  set δ := (Δ * y - L) / 2 with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]; linarith
  have hcompl : Δ⁻¹ * (L + δ) < y := by
    have hLδ : L + δ = (L + Δ * y) / 2 := by rw [hδdef]; ring
    rw [hLδ]
    have he : Δ⁻¹ * ((L + Δ * y) / 2) = (Δ⁻¹ * L + y) / 2 := by
      field_simp
    rw [he]
    linarith
  have hgap : 0 < y - Δ⁻¹ * (L + δ) := by linarith
  set η := (y - Δ⁻¹ * (L + δ)) / (M + 1) with hηdef
  have hηpos : 0 < η := by
    rw [hηdef]; positivity
  have hCK : ∀ᶠ T : ℝ in atTop, C a (Kclock Δ θ T) < L + δ :=
    hKt.eventually (eventually_lt_of_limsup_lt (by linarith : L < L + δ) hbddC)
  have hratio_ev : ∀ᶠ T : ℝ in atTop,
      |((Kclock Δ θ T : ℕ) : ℝ) / T - Δ⁻¹| < η :=
    tendsto_eventually_abs_lt hratio hηpos
  filter_upwards [hCK, hratio_ev, hlarge, eventually_gt_atTop (0 : ℝ)] with T hCK_T hratio_T hK1 hTpos
  have hKpos : 0 < ((Kclock Δ θ T : ℕ) : ℝ) := by exact_mod_cast hK1
  have hu_eq : A a (Kclock Δ θ T) / T = (((Kclock Δ θ T : ℕ) : ℝ) / T) * C a (Kclock Δ θ T) := by
    rw [C]
    field_simp [ne_of_gt hKpos, ne_of_gt hTpos]
  rw [hu_eq]
  have hsplit : (((Kclock Δ θ T : ℕ) : ℝ) / T) * C a (Kclock Δ θ T)
      = Δ⁻¹ * C a (Kclock Δ θ T) + ((((Kclock Δ θ T : ℕ) : ℝ) / T) - Δ⁻¹) * C a (Kclock Δ θ T) := by
    ring
  rw [hsplit]
  have h1 : Δ⁻¹ * C a (Kclock Δ θ T) ≤ Δ⁻¹ * (L + δ) := by
    exact mul_le_mul_of_nonneg_left (le_of_lt hCK_T) (by positivity)
  have h2 : ((((Kclock Δ θ T : ℕ) : ℝ) / T) - Δ⁻¹) * C a (Kclock Δ θ T) ≤ η * M := by
    have hCabs := abs_C_le hM ha (Kclock Δ θ T)
    have hstep1 : ((((Kclock Δ θ T : ℕ) : ℝ) / T) - Δ⁻¹) * C a (Kclock Δ θ T)
        ≤ |((((Kclock Δ θ T : ℕ) : ℝ) / T) - Δ⁻¹) * C a (Kclock Δ θ T)| := le_abs_self _
    have hstep2 : |((((Kclock Δ θ T : ℕ) : ℝ) / T) - Δ⁻¹) * C a (Kclock Δ θ T)|
        = |((((Kclock Δ θ T : ℕ) : ℝ) / T) - Δ⁻¹)| * |C a (Kclock Δ θ T)| := abs_mul _ _
    have hstep3 : |((((Kclock Δ θ T : ℕ) : ℝ) / T) - Δ⁻¹)| * |C a (Kclock Δ θ T)| ≤ η * M :=
      mul_le_mul (le_of_lt hratio_T) hCabs (abs_nonneg _) (le_of_lt hηpos)
    linarith [hstep1, hstep2, hstep3]
  have hηM : η * M < y - Δ⁻¹ * (L + δ) := by
    have hMeq : η * M = (y - Δ⁻¹ * (L + δ)) * (M / (M + 1)) := by
      rw [hηdef]; field_simp
    rw [hMeq]
    have hfrac : M / (M + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hpos2 : 0 < y - Δ⁻¹ * (L + δ) := hgap
    nlinarith
  linarith


/-- **Lower bound in the block law.** -/
lemma le_limsup_stair {a : ℕ → ℝ} {M Δ θ : ℝ} (hM : 0 ≤ M) (ha : ∀ k, |a k| ≤ M)
    (hΔ : 0 < Δ) (hθ : 0 < θ) :
    Δ⁻¹ * Filter.limsup (C a) atTop
      ≤ Filter.limsup (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop := by
  set L := Filter.limsup (C a) atTop with hL
  have hcobC : atTop.IsCoboundedUnder (· ≤ ·) (C a) :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun K => (abs_le.mp (abs_C_le hM ha K)).1)
  have hbddC : atTop.IsBoundedUnder (· ≤ ·) (C a) :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun K => (abs_le.mp (abs_C_le hM ha K)).2)
  have hKt : Tendsto (fun T : ℝ => Kclock Δ θ T) atTop atTop := Kclock_tendsto_atTop hΔ
  have hratio := Kclock_tendsto_div (θ := θ) hΔ
  have hlarge : ∀ᶠ T : ℝ in atTop, 1 ≤ Kclock Δ θ T := hKt.eventually (eventually_ge_atTop 1)
  have hratio_hi : ∀ᶠ T : ℝ in atTop, ((Kclock Δ θ T : ℕ) : ℝ) / T < Δ⁻¹ + 1 :=
    tendsto_eventually_lt hratio (lt_add_one (Δ⁻¹))
  have hu_bound : ∀ᶠ T : ℝ in atTop,
      |A a (Kclock Δ θ T) / T| ≤ (Δ⁻¹ + 1) * M := by
    filter_upwards [hlarge, hratio_hi, eventually_gt_atTop (0 : ℝ)] with T hT1 hT2 hTpos
    have hKpos : 0 < ((Kclock Δ θ T : ℕ) : ℝ) := by exact_mod_cast hT1
    have hu_eq : A a (Kclock Δ θ T) / T = (((Kclock Δ θ T : ℕ) : ℝ) / T) * C a (Kclock Δ θ T) := by
      rw [C]
      field_simp [ne_of_gt hKpos, ne_of_gt hTpos]
    rw [hu_eq, abs_mul]
    have h1 : |((Kclock Δ θ T : ℕ) : ℝ) / T| ≤ Δ⁻¹ + 1 := by
      rw [abs_of_nonneg (div_nonneg (le_of_lt hKpos) (le_of_lt hTpos))]
      exact le_of_lt hT2
    exact mul_le_mul h1 (abs_C_le hM ha (Kclock Δ θ T)) (abs_nonneg _) (by positivity)
  have hcobu : atTop.IsCoboundedUnder (· ≤ ·) (fun T : ℝ => A a (Kclock Δ θ T) / T) :=
    isCoboundedUnder_le_of_eventually_le atTop (by
      filter_upwards [hu_bound] with T hT
      exact (abs_le.mp hT).1)
  have hbddu : atTop.IsBoundedUnder (· ≤ ·) (fun T : ℝ => A a (Kclock Δ θ T) / T) :=
    isBoundedUnder_of_eventually_le (by
      filter_upwards [hu_bound] with T hT
      exact (abs_le.mp hT).2)
  rw [Filter.le_limsup_iff hcobu hbddu]
  intro y hy
  have hΔyL : Δ * y < L := by
    have := mul_lt_mul_of_pos_left hy hΔ
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hΔ), one_mul] at this
  set z := (Δ * y + L) / 2 with hzdef
  have hzy : Δ * y < z := by rw [hzdef]; linarith
  have hzL : z < L := by rw [hzdef]; linarith
  have hfreqK : ∃ᶠ K in atTop, z < C a K := by
    have hxL : (z + L) / 2 ≤ L := by linarith
    have hiff := (Filter.le_limsup_iff hcobC hbddC).1 hxL
    exact hiff z (by linarith)
  have hzy' : y < Δ⁻¹ * z := by
    have := mul_lt_mul_of_pos_left hzy (inv_pos.mpr hΔ)
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hΔ), one_mul] at this
  set η := (Δ⁻¹ * z - y) / (2 * (|z| + 1)) with hηdef
  have hηpos : 0 < η := by
    rw [hηdef]
    have h1 : 0 < Δ⁻¹ * z - y := by linarith
    positivity
  set Tfun : ℕ → ℝ := fun K => θ + (K : ℝ) * Δ with hTfundef
  have hTt : Tendsto Tfun atTop atTop := by
    rw [tendsto_atTop]
    intro b
    refine eventually_atTop.2 ⟨⌈(b - θ) / Δ⌉₊, ?_⟩
    intro K hK
    have h1 : (b - θ) / Δ ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hK)
    rw [div_le_iff₀ hΔ] at h1
    rw [hTfundef]
    nlinarith
  have hKT : ∀ K : ℕ, Kclock Δ θ (Tfun K) = K := fun K => Kclock_right_inv hΔ K
  have hratioK : Tendsto (fun K : ℕ => (K : ℝ) / Tfun K) atTop (𝓝 Δ⁻¹) := by
    have h := hratio.comp hTt
    change Tendsto (fun K : ℕ => ((Kclock Δ θ (Tfun K) : ℕ) : ℝ) / Tfun K) atTop (𝓝 Δ⁻¹) at h
    have heq : (fun K : ℕ => ((Kclock Δ θ (Tfun K) : ℕ) : ℝ) / Tfun K)
        = fun K : ℕ => (K : ℝ) / Tfun K := by
      funext K
      rw [hKT]
    rwa [heq] at h
  have hratio_ev : ∀ᶠ K : ℕ in atTop, |(K : ℝ) / Tfun K - Δ⁻¹| < η :=
    tendsto_eventually_abs_lt hratioK hηpos
  have hratio_lt : ∀ K : ℕ, 1 ≤ K → (K : ℝ) / Tfun K < Δ⁻¹ := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hden : (0 : ℝ) < Tfun K := by rw [hTfundef]; positivity
    rw [div_lt_iff₀ hden]
    have hmul : Δ⁻¹ * Tfun K = Δ⁻¹ * θ + (K : ℝ) := by
      rw [hTfundef]
      field_simp
    rw [hmul]
    have : 0 < Δ⁻¹ * θ := mul_pos (inv_pos.mpr hΔ) hθ
    linarith
  have hev : ∀ᶠ K : ℕ in atTop, 1 ≤ K ∧ |(K : ℝ) / Tfun K - Δ⁻¹| < η := by
    filter_upwards [eventually_ge_atTop 1, hratio_ev] with K h1 h2
    exact ⟨h1, h2⟩
  have hfreq : ∃ᶠ K in atTop, z < C a K ∧ 1 ≤ K ∧ |(K : ℝ) / Tfun K - Δ⁻¹| < η :=
    hfreqK.and_eventually hev
  -- convert to frequently in T
  have hfreqT : ∃ᶠ K in atTop, y < A a (Kclock Δ θ (Tfun K)) / Tfun K := by
    apply hfreq.mono
    rintro K ⟨hzK, hK1, hrK⟩
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hTpos : (0 : ℝ) < Tfun K := by rw [hTfundef]; positivity
    have hKpos' : (0 : ℝ) < ((Kclock Δ θ (Tfun K) : ℕ) : ℝ) := by
      rw [hKT]; exact hKpos
    have hTeq : A a (Kclock Δ θ (Tfun K)) / Tfun K
        = ((K : ℝ) / Tfun K) * C a K := by
      rw [hKT]
      rw [C]
      field_simp [ne_of_gt hKpos, ne_of_gt hTpos]
    rw [hTeq]
    by_cases hzpos : 0 < z
    · -- z > 0
      have hCKpos : 0 < C a K := lt_trans hzpos hzK
      have hrpos : 0 < (K : ℝ) / Tfun K := div_pos hKpos hTpos
      have hrlo : Δ⁻¹ - η < (K : ℝ) / Tfun K := by
        have h := abs_lt.mp hrK
        linarith [h.1]
      have hηz : η * z < (Δ⁻¹ * z - y) / 2 := by
        have hzlt : z < |z| + 1 := by
          have : z ≤ |z| := le_abs_self z
          linarith
        have hηeq : η * z = (Δ⁻¹ * z - y) / 2 * (z / (|z| + 1)) := by
          rw [hηdef]; field_simp
        rw [hηeq]
        have hpos : 0 < Δ⁻¹ * z - y := by linarith
        have hfrac : z / (|z| + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        nlinarith
      have h1 : (Δ⁻¹ - η) * z < ((K : ℝ) / Tfun K) * C a K := by
        exact mul_lt_mul hrlo (le_of_lt hzK) hzpos (le_of_lt hrpos)
      nlinarith [h1, hηz]
    · -- z ≤ 0
      have hznonpos : z ≤ 0 := le_of_not_gt hzpos
      have hyneg : y < 0 := lt_of_lt_of_le hzy' (by
        have : Δ⁻¹ * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (inv_pos.mpr hΔ)) hznonpos
        linarith)
      by_cases hCKneg : C a K < 0
      · have hrlt := hratio_lt K hK1
        have h1 : Δ⁻¹ * C a K < ((K : ℝ) / Tfun K) * C a K := by
          nlinarith [mul_lt_mul_of_pos_right hrlt (neg_pos.mpr hCKneg)]
        have h2 : Δ⁻¹ * z < Δ⁻¹ * C a K := mul_lt_mul_of_pos_left hzK (inv_pos.mpr hΔ)
        linarith [hzy']
      · have hCKnonneg : 0 ≤ C a K := le_of_not_gt hCKneg
        have hrpos : 0 < (K : ℝ) / Tfun K := div_pos hKpos hTpos
        nlinarith [mul_nonneg (le_of_lt hrpos) hCKnonneg, hyneg]
  have hfreqT' : ∃ᶠ T in atTop, y < A a (Kclock Δ θ T) / T :=
    frequently_of_frequently_comp hTt hfreqT
  exact hfreqT'


/-! ## Liminf, convergence, and the block law -/

/-- `liminf u = - limsup (-u)` for a function eventually bounded by `B`. -/
lemma liminf_eq_neg_limsup {α : Type*} {l : Filter α} [NeBot l] {u : α → ℝ} {B : ℝ}
    (hu : ∀ᶠ x in l, |u x| ≤ B) :
    Filter.liminf u l = - Filter.limsup (fun x => -u x) l := by
  have hle : ∀ᶠ x in l, u x ≤ B := hu.mono fun x hx => (abs_le.mp hx).2
  have hge : ∀ᶠ x in l, -B ≤ u x := hu.mono fun x hx => (abs_le.mp hx).1
  have hbdd : l.IsBoundedUnder (· ≤ ·) u := isBoundedUnder_of_eventually_le hle
  have hcob : l.IsCoboundedUnder (· ≤ ·) u := isCoboundedUnder_le_of_eventually_le l hge
  have hbdd_ge : l.IsCoboundedUnder (· ≥ ·) u := isCoboundedUnder_ge_of_eventually_le l hle
  have hcob_ge : l.IsBoundedUnder (· ≥ ·) u := isBoundedUnder_of_eventually_ge hge
  have hle' : ∀ᶠ x in l, -u x ≤ B := hu.mono fun x hx => by rw [abs_le] at hx; linarith [hx.1]
  have hge' : ∀ᶠ x in l, -B ≤ -u x := hu.mono fun x hx => by rw [abs_le] at hx; linarith [hx.2]
  have hbu : l.IsBoundedUnder (· ≤ ·) (fun x => -u x) := isBoundedUnder_of_eventually_le hle'
  have hcu : l.IsCoboundedUnder (· ≤ ·) (fun x => -u x) :=
    isCoboundedUnder_le_of_eventually_le l hge'
  apply le_antisymm
  · rw [Filter.liminf_le_iff hbdd_ge hcob_ge]
    intro y hy
    have hx : (-y + Filter.limsup (fun x => -u x) l) / 2 ≤ Filter.limsup (fun x => -u x) l := by
      linarith
    have hf := (Filter.le_limsup_iff hcu hbu).1 hx (-y) (by linarith)
    exact hf.mono (fun x hx => by linarith)
  · rw [Filter.le_liminf_iff hbdd_ge hcob_ge]
    intro y hy
    have hlt : Filter.limsup (fun x => -u x) l < -y := by linarith
    have hev := eventually_lt_of_limsup_lt hlt hbu
    exact hev.mono (fun x hx => by linarith)

lemma A_neg (a : ℕ → ℝ) (K : ℕ) : A (fun k => -a k) K = - A a K := by
  simp [A, Finset.sum_neg_distrib]

lemma C_neg (a : ℕ → ℝ) (K : ℕ) : C (fun k => -a k) K = - C a K := by
  simp [C, A_neg]

/-- The `limsup` form of the staircase block law. -/
theorem stair_limsup_eq {a : ℕ → ℝ} {M Δ θ : ℝ} (hM : 0 ≤ M) (ha : ∀ k, |a k| ≤ M)
    (hΔ : 0 < Δ) (hθ : 0 < θ) :
    Filter.limsup (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop
      = Δ⁻¹ * Filter.limsup (C a) atTop :=
  le_antisymm (stair_limsup_le hM ha hΔ hθ) (le_limsup_stair hM ha hΔ hθ)

/-- The `liminf` form of the staircase block law. -/
theorem stair_liminf_eq {a : ℕ → ℝ} {M Δ θ : ℝ} (hM : 0 ≤ M) (ha : ∀ k, |a k| ≤ M)
    (hΔ : 0 < Δ) (hθ : 0 < θ) :
    Filter.liminf (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop
      = Δ⁻¹ * Filter.liminf (C a) atTop := by
  have ha' : ∀ k, |(fun k => -a k) k| ≤ M := fun k => by simpa using ha k
  have hKt : Tendsto (fun T : ℝ => Kclock Δ θ T) atTop atTop := Kclock_tendsto_atTop hΔ
  have hratio := Kclock_tendsto_div (θ := θ) hΔ
  have hlarge : ∀ᶠ T : ℝ in atTop, 1 ≤ Kclock Δ θ T := hKt.eventually (eventually_ge_atTop 1)
  have hratio_hi : ∀ᶠ T : ℝ in atTop, ((Kclock Δ θ T : ℕ) : ℝ) / T < Δ⁻¹ + 1 :=
    tendsto_eventually_lt hratio (lt_add_one (Δ⁻¹))
  have hu_bound : ∀ᶠ T : ℝ in atTop,
      |A a (Kclock Δ θ T) / T| ≤ (Δ⁻¹ + 1) * M := by
    filter_upwards [hlarge, hratio_hi, eventually_gt_atTop (0 : ℝ)] with T hT1 hT2 hTpos
    have hKpos : 0 < ((Kclock Δ θ T : ℕ) : ℝ) := by exact_mod_cast hT1
    have hu_eq : A a (Kclock Δ θ T) / T = (((Kclock Δ θ T : ℕ) : ℝ) / T) * C a (Kclock Δ θ T) := by
      rw [C]; field_simp [ne_of_gt hKpos, ne_of_gt hTpos]
    rw [hu_eq, abs_mul]
    have h1 : |((Kclock Δ θ T : ℕ) : ℝ) / T| ≤ Δ⁻¹ + 1 := by
      rw [abs_of_nonneg (div_nonneg (le_of_lt hKpos) (le_of_lt hTpos))]
      exact le_of_lt hT2
    exact mul_le_mul h1 (abs_C_le hM ha _) (abs_nonneg _) (by positivity)
  have h1 : Filter.liminf (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop
      = - Filter.limsup (fun T : ℝ => -(A a (Kclock Δ θ T) / T)) atTop :=
    liminf_eq_neg_limsup hu_bound
  have hneg : (fun T : ℝ => -(A a (Kclock Δ θ T) / T))
      = fun T : ℝ => A (fun k => -a k) (Kclock Δ θ T) / T := by
    funext T
    rw [A_neg]
    ring
  have hCneg : C (fun k => -a k) = fun K => - C a K := by
    funext K; exact C_neg a K
  have hC_bound : ∀ K : ℕ, |C a K| ≤ M := fun K => abs_C_le hM ha K
  have h2 : Filter.limsup (fun T : ℝ => -(A a (Kclock Δ θ T) / T)) atTop
      = - Δ⁻¹ * Filter.liminf (C a) atTop := by
    rw [hneg]
    rw [stair_limsup_eq (a := fun k => -a k) hM ha' hΔ hθ]
    rw [hCneg]
    have hcyc := liminf_eq_neg_limsup (l := atTop) (u := C a)
      (B := M) (Eventually.of_forall hC_bound)
    have hlimsup_negC : Filter.limsup (fun K => -C a K) atTop
        = - Filter.liminf (C a) atTop := by linarith
    rw [hlimsup_negC]
    ring
  rw [h1, h2]
  ring

/-- **The staircase block law (Theorem 3.2, sequence form).**  A bounded sequence `a` has
staircase `T⁻¹ Σ_{k < K(T)} a k` with `K(T) = ⌈(T − θ)/Δ⌉₊`, `0 < θ ≤ Δ`; its limit exists
with value `L` if and only if the Cesàro block means `K⁻¹ Σ_{k < K} a k` tend to `Δ L`. -/
theorem stair_tendsto_iff {a : ℕ → ℝ} {M Δ θ L : ℝ} (hM : 0 ≤ M) (ha : ∀ k, |a k| ≤ M)
    (hΔ : 0 < Δ) (hθ : 0 < θ) :
    Tendsto (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop (𝓝 L)
      ↔ Tendsto (C a) atTop (𝓝 (L * Δ)) := by
  constructor
  · intro hL
    have hsup := hL.limsup_eq
    have hinf := hL.liminf_eq
    rw [stair_limsup_eq hM ha hΔ hθ] at hsup
    rw [stair_liminf_eq hM ha hΔ hθ] at hinf
    have hC_bdd : atTop.IsBoundedUnder (· ≤ ·) (C a) :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun K => (abs_le.mp (abs_C_le hM ha K)).2)
    have hC_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) (C a) :=
      isBoundedUnder_of_eventually_ge (Eventually.of_forall fun K => (abs_le.mp (abs_C_le hM ha K)).1)
    have hΔinv : Δ ≠ 0 := ne_of_gt hΔ
    have h1 : Filter.limsup (C a) atTop = L * Δ := by
      have : Δ⁻¹ * Filter.limsup (C a) atTop = L := by rw [← hsup]
      field_simp at this ⊢
      linarith
    have h2 : Filter.liminf (C a) atTop = L * Δ := by
      have : Δ⁻¹ * Filter.liminf (C a) atTop = L := by rw [← hinf]
      field_simp at this ⊢
      linarith
    exact tendsto_of_liminf_eq_limsup h2 h1 hC_bdd hC_bdd_ge
  · intro hL
    have hsup := hL.limsup_eq
    have hinf := hL.liminf_eq
    have hKt : Tendsto (fun T : ℝ => Kclock Δ θ T) atTop atTop := Kclock_tendsto_atTop hΔ
    have hratio := Kclock_tendsto_div (θ := θ) hΔ
    have hlarge : ∀ᶠ T : ℝ in atTop, 1 ≤ Kclock Δ θ T := hKt.eventually (eventually_ge_atTop 1)
    have hratio_hi : ∀ᶠ T : ℝ in atTop, ((Kclock Δ θ T : ℕ) : ℝ) / T < Δ⁻¹ + 1 :=
      tendsto_eventually_lt hratio (lt_add_one (Δ⁻¹))
    have hu_bound : ∀ᶠ T : ℝ in atTop,
        |A a (Kclock Δ θ T) / T| ≤ (Δ⁻¹ + 1) * M := by
      filter_upwards [hlarge, hratio_hi, eventually_gt_atTop (0 : ℝ)] with T hT1 hT2 hTpos
      have hKpos : 0 < ((Kclock Δ θ T : ℕ) : ℝ) := by exact_mod_cast hT1
      have hu_eq : A a (Kclock Δ θ T) / T = (((Kclock Δ θ T : ℕ) : ℝ) / T) * C a (Kclock Δ θ T) := by
        rw [C]; field_simp [ne_of_gt hKpos, ne_of_gt hTpos]
      rw [hu_eq, abs_mul]
      have h1 : |((Kclock Δ θ T : ℕ) : ℝ) / T| ≤ Δ⁻¹ + 1 := by
        rw [abs_of_nonneg (div_nonneg (le_of_lt hKpos) (le_of_lt hTpos))]
        exact le_of_lt hT2
      exact mul_le_mul h1 (abs_C_le hM ha _) (abs_nonneg _) (by positivity)
    have hu_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun T : ℝ => A a (Kclock Δ θ T) / T) :=
      isBoundedUnder_of_eventually_le (by filter_upwards [hu_bound] with T hT; exact (abs_le.mp hT).2)
    have hu_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun T : ℝ => A a (Kclock Δ θ T) / T) :=
      isBoundedUnder_of_eventually_ge (by filter_upwards [hu_bound] with T hT; exact (abs_le.mp hT).1)
    have hs : Filter.limsup (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop = L := by
      rw [stair_limsup_eq hM ha hΔ hθ, hsup]
      field_simp
    have hi : Filter.liminf (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop = L := by
      rw [stair_liminf_eq hM ha hΔ hθ, hinf]
      field_simp
    exact tendsto_of_liminf_eq_limsup hi hs hu_bdd hu_bdd_ge


/-! ## The finite-family staircase block law -/

/-- The staircase of a finite family of blocks with weights `w`, sequences `g i`, step `Δ`
and phases `θ i`: `T ↦ Σ_i w_i A(g i, Kclock Δ (θ i) T)`. -/
noncomputable def familyStair {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ι → ℕ → ℝ)
    (Δ : ℝ) (θ : ι → ℝ) (T : ℝ) : ℝ :=
  ∑ i, w i * A (g i) (Kclock Δ (θ i) T)

/-- The weighted Cesàro block means `Σ(K) = Δ⁻¹ Σ_i w_i C(g i, K)`. -/
noncomputable def familySigma {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ι → ℕ → ℝ)
    (Δ : ℝ) (K : ℕ) : ℝ :=
  Δ⁻¹ * ∑ i, w i * C (g i) K

/-- `limsup` is unchanged by a vanishing additive error. -/
lemma limsup_eq_of_sub_tendsto_zero {u v : ℝ → ℝ} {B C : ℝ}
    (h : Tendsto (fun T => u T - v T) atTop (𝓝 0))
    (hu : ∀ᶠ T in atTop, |u T| ≤ B) (hv : ∀ᶠ T in atTop, |v T| ≤ C) :
    Filter.limsup u atTop = Filter.limsup v atTop := by
  have hub : atTop.IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of_eventually_le (hu.mono fun T hT => (abs_le.mp hT).2)
  have huc : atTop.IsCoboundedUnder (· ≤ ·) u :=
    isCoboundedUnder_le_of_eventually_le atTop (hu.mono fun T hT => (abs_le.mp hT).1)
  have hvb : atTop.IsBoundedUnder (· ≤ ·) v :=
    isBoundedUnder_of_eventually_le (hv.mono fun T hT => (abs_le.mp hT).2)
  have hvc : atTop.IsCoboundedUnder (· ≤ ·) v :=
    isCoboundedUnder_le_of_eventually_le atTop (hv.mono fun T hT => (abs_le.mp hT).1)
  apply le_antisymm
  · rw [Filter.limsup_le_iff huc hub]
    intro y hy
    obtain ⟨z, hz1, hz2⟩ := exists_between hy
    have hvz : ∀ᶠ T in atTop, v T < z := eventually_lt_of_limsup_lt hz1 hvb
    have huv : ∀ᶠ T in atTop, |(u T - v T) - 0| < y - z :=
      tendsto_eventually_abs_lt h (by linarith)
    filter_upwards [hvz, huv] with T h1 h2
    have h3 := (abs_lt.mp h2).2
    simp only [sub_zero] at h3
    linarith
  · rw [Filter.limsup_le_iff hvc hvb]
    intro y hy
    obtain ⟨z, hz1, hz2⟩ := exists_between hy
    have huz : ∀ᶠ T in atTop, u T < z := eventually_lt_of_limsup_lt hz1 hub
    have hneg : Tendsto (fun T => v T - u T) atTop (𝓝 0) := by
      have := h.neg
      simpa [neg_sub] using this
    have hvu : ∀ᶠ T in atTop, |(v T - u T) - 0| < y - z :=
      tendsto_eventually_abs_lt hneg (by linarith)
    filter_upwards [huz, hvu] with T h1 h2
    have h3 := (abs_lt.mp h2).2
    simp only [sub_zero] at h3
    linarith

/-- `liminf` is unchanged by a vanishing additive error. -/
lemma liminf_eq_of_sub_tendsto_zero {u v : ℝ → ℝ} {B C : ℝ}
    (h : Tendsto (fun T => u T - v T) atTop (𝓝 0))
    (hu : ∀ᶠ T in atTop, |u T| ≤ B) (hv : ∀ᶠ T in atTop, |v T| ≤ C) :
    Filter.liminf u atTop = Filter.liminf v atTop := by
  have hneg0 : Tendsto (fun T => v T - u T) atTop (𝓝 0) := by
    have := h.neg
    simpa using this
  have hneg : Tendsto (fun T => (-u) T - (-v) T) atTop (𝓝 0) := by
    have heq : (fun T => v T - u T) =ᶠ[atTop] fun T => (-u) T - (-v) T :=
      Eventually.of_forall fun T => by
        show v T - u T = -u T - -v T
        ring
    exact hneg0.congr' heq
  have hu' : ∀ᶠ T in atTop, |(-u) T| ≤ B := by
    filter_upwards [hu] with T hT
    simpa [abs_neg] using hT
  have hv' : ∀ᶠ T in atTop, |(-v) T| ≤ C := by
    filter_upwards [hv] with T hT
    simpa [abs_neg] using hT
  have hsup : Filter.limsup (fun T => -u T) atTop = Filter.limsup (fun T => -v T) atTop :=
    limsup_eq_of_sub_tendsto_zero (u := fun T => -u T) (v := fun T => -v T) hneg hu' hv'
  have h1 := liminf_eq_neg_limsup (l := atTop) hu
  have h2 := liminf_eq_neg_limsup (l := atTop) hv
  rw [h1, h2, hsup]

/-- The clock at `Δ` and the clock at `θ ∈ (0, Δ]` differ by at most one, eventually. -/
lemma Kclock_shift {Δ θ T : ℝ} (hΔ : 0 < Δ) (hθ0 : 0 < θ) (hθΔ : θ ≤ Δ) (hT : Δ ≤ T) :
    Kclock Δ Δ T ≤ Kclock Δ θ T ∧ Kclock Δ θ T ≤ Kclock Δ Δ T + 1 := by
  constructor
  · apply Nat.ceil_le_ceil
    have : T - Δ ≤ T - θ := by linarith
    exact div_le_div_of_nonneg_right this (le_of_lt hΔ)
  · have hnonneg : 0 ≤ (T - θ) / Δ := div_nonneg (by linarith) (le_of_lt hΔ)
    have hup : ((Kclock Δ θ T : ℕ) : ℝ) < (T - θ) / Δ + 1 := by
      unfold Kclock
      exact Nat.ceil_lt_add_one hnonneg
    have hlo := Kclock_lower (Δ := Δ) (θ := Δ) (T := T)
    have h1 : (T - θ) / Δ + 1 ≤ (T - Δ) / Δ + 2 := by
      have hsplit : (T - θ) / Δ = (T - Δ) / Δ + (Δ - θ) / Δ := by
        field_simp
        ring
      have hle : (Δ - θ) / Δ ≤ 1 := by
        rw [div_le_one hΔ]
        linarith
      linarith
    have h3 : ((Kclock Δ θ T : ℕ) : ℝ) < ((Kclock Δ Δ T : ℕ) : ℝ) + 2 := by
      linarith
    have h4 : Kclock Δ θ T < Kclock Δ Δ T + 2 := by exact_mod_cast h3
    omega

/-- Bounds for the family objects. -/
lemma family_bounds {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ι → ℕ → ℝ)
    {G Δ : ℝ} (hG : 0 ≤ G) (hg : ∀ i k, |g i k| ≤ G) (hΔ : 0 < Δ)
    (θ : ι → ℝ) (hθ0 : ∀ i, 0 < θ i) (hθΔ : ∀ i, θ i ≤ Δ) :
    (∀ K : ℕ, |familySigma w g Δ K| ≤ Δ⁻¹ * (∑ i, |w i|) * G) ∧
    (∀ᶠ T : ℝ in atTop,
      |familyStair w g Δ θ T / T| ≤ (∑ i, |w i|) * G * (Δ⁻¹ + 1)) := by
  have hW : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  constructor
  · intro K
    have hC : ∀ i, |C (g i) K| ≤ G := fun i => abs_C_le hG (hg i) K
    have h1 : |∑ i, w i * C (g i) K| ≤ ∑ i, |w i| * G := by
      calc |∑ i, w i * C (g i) K| ≤ ∑ i, |w i * C (g i) K| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |w i| * |C (g i) K| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i, |w i| * G := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC i) (abs_nonneg _)
    rw [familySigma, abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
    calc Δ⁻¹ * |∑ i, w i * C (g i) K| ≤ Δ⁻¹ * (∑ i, |w i| * G) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hΔ))
      _ = Δ⁻¹ * (∑ i, |w i|) * G := by
        rw [← Finset.sum_mul]; ring
  · filter_upwards [eventually_ge_atTop (max Δ 1)] with T hT
    have hT' : Δ ≤ T := le_trans (le_max_left _ _) hT
    have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
    have hTpos : 0 < T := lt_of_lt_of_le hΔ hT'
    have h1 : ∀ i, |w i * A (g i) (Kclock Δ (θ i) T)| ≤ |w i| * (G * (T * Δ⁻¹ + 1)) := by
      intro i
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc |A (g i) (Kclock Δ (θ i) T)| ≤ G * (Kclock Δ (θ i) T : ℝ) := abs_A_le (hg i) _
        _ ≤ G * (T * Δ⁻¹ + 1) := by
          apply mul_le_mul_of_nonneg_left _ hG
          have hnn : 0 ≤ (T - θ i) / Δ := div_nonneg (by linarith [hθΔ i]) (le_of_lt hΔ)
          have hup := Kclock_upper (Δ := Δ) (θ := θ i) (T := T) hnn
          have hle : (T - θ i) / Δ + 1 ≤ T * Δ⁻¹ + 1 := by
            have hsplit : (T - θ i) / Δ = T * Δ⁻¹ - (θ i) * Δ⁻¹ := by field_simp
            rw [hsplit]
            have hpos : 0 < (θ i) * Δ⁻¹ := mul_pos (hθ0 i) (inv_pos.mpr hΔ)
            linarith
          linarith
    have h2 : |∑ i, w i * A (g i) (Kclock Δ (θ i) T)|
        ≤ ∑ i, |w i| * (G * (T * Δ⁻¹ + 1)) := by
      calc |∑ i, w i * A (g i) (Kclock Δ (θ i) T)|
          ≤ ∑ i, |w i * A (g i) (Kclock Δ (θ i) T)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |w i| * (G * (T * Δ⁻¹ + 1)) := Finset.sum_le_sum fun i _ => h1 i
    rw [familyStair, abs_div, abs_of_pos hTpos]
    calc |∑ i, w i * A (g i) (Kclock Δ (θ i) T)| / T
        ≤ (∑ i, |w i| * (G * (T * Δ⁻¹ + 1))) / T :=
          div_le_div_of_nonneg_right h2 (le_of_lt hTpos)
      _ = (∑ i, |w i|) * G * (Δ⁻¹ + 1 / T) := by
          rw [← Finset.sum_mul]; field_simp
      _ ≤ (∑ i, |w i|) * G * (Δ⁻¹ + 1) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hW hG)
          have : 0 < 1 / T := by positivity
          have hT1' : 1 / T ≤ 1 := by
            rw [div_le_one hTpos]; linarith
          linarith [hT1']


/-- One block: if `N ≥ 1` and `K ∈ {N, N+1}`, the partial sum at `K` differs from `N`
times the Cesàro mean at `N` by at most `G`. -/
lemma stair_block_error {g : ℕ → ℝ} {G : ℝ} (hG : 0 ≤ G) (hg : ∀ k, |g k| ≤ G)
    {N K : ℕ} (hN : 1 ≤ N) (h1 : N ≤ K) (h2 : K ≤ N + 1) :
    |A g K - (N : ℝ) * C g N| ≤ G := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hCeq : (N : ℝ) * C g N = A g N := by
    rw [C]
    field_simp [ne_of_gt hNpos]
  have hK : K = N ∨ K = N + 1 := by omega
  rcases hK with h | h
  · subst h
    rw [hCeq, sub_self, abs_zero]
    exact hG
  · subst h
    have hAsucc : A g (N + 1) = A g N + g N := A_succ g N
    rw [hAsucc, hCeq]
    have hsub : A g N + g N - A g N = g N := by ring
    rw [hsub]
    exact hg N

/-- `liminf` clock-composition lemma. -/
lemma liminf_clock_eq {v : ℕ → ℝ} {m M : ℝ} (hlo : ∀ K, m ≤ v K) (hhi : ∀ K, v K ≤ M)
    {N : ℝ → ℕ} {T : ℕ → ℝ} (hN : Tendsto N atTop atTop) (hT : Tendsto T atTop atTop)
    (hNT : ∀ᶠ K in atTop, N (T K) = K) :
    Filter.liminf (fun t : ℝ => v (N t)) atTop = Filter.liminf v atTop := by
  have hB : ∀ K, |v K| ≤ max |m| |M| := by
    intro K
    have h1 : m ≤ v K := hlo K
    have h2 : v K ≤ M := hhi K
    rw [abs_le]
    constructor
    · have := neg_abs_le m
      have := le_max_left |m| |M|
      linarith
    · have := le_abs_self M
      have := le_max_right |m| |M|
      linarith
  have hvB : ∀ᶠ t : ℝ in atTop, |v (N t)| ≤ max |m| |M| :=
    Eventually.of_forall fun t => hB (N t)
  have h1 := liminf_eq_neg_limsup (l := atTop) (u := fun t : ℝ => v (N t)) hvB
  have hneglo : ∀ K, (-v) K ≥ -M := fun K => by
    show -M ≤ -v K
    have := hhi K
    linarith
  have hnephi : ∀ K, (-v) K ≤ -m := fun K => by
    show -v K ≤ -m
    have := hlo K
    linarith
  have hcomp : Filter.limsup (fun t : ℝ => v (N t) * (-1)) atTop
      = Filter.limsup (fun K => v K * (-1)) atTop := by
    have h2 := limsup_clock_eq (v := fun K => (-v) K) hneglo hnephi hN hT hNT
    simpa [Pi.neg_apply] using h2
  have h2 := liminf_eq_neg_limsup (l := atTop) (u := v) (B := max |m| |M|)
    (Eventually.of_forall hB)
  -- rewrite the limsup of -v(N .)
  have h3 : (fun t : ℝ => -v (N t)) = fun t => v (N t) * (-1) := by funext t; ring
  have h4 : (fun K : ℕ => -v K) = fun K => v K * (-1) := by funext K; ring
  rw [h3, hcomp] at h1
  rw [← h4] at h1
  rw [h1]
  have h2' := liminf_eq_neg_limsup (l := atTop) (u := v) (B := max |m| |M|)
    (Eventually.of_forall hB)
  rw [h2']

/-- The right-inverse clock `K ↦ Δ + K Δ` tends to infinity. -/
lemma tendsto_right_clock (Δ : ℝ) (hΔ : 0 < Δ) :
    Tendsto (fun K : ℕ => Δ + (K : ℝ) * Δ) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  refine eventually_atTop.2 ⟨⌈(b - Δ) / Δ⌉₊, ?_⟩
  intro K hK
  have h1 : (b - Δ) / Δ ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hK)
  rw [div_le_iff₀ hΔ] at h1
  nlinarith


/-- The error estimate: the family staircase at time `T` differs from the weighted Cesàro
mean at the common clock `N(T) = Kclock Δ Δ T` by a quantity bounded as stated. -/
lemma family_diff_bound {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ι → ℕ → ℝ)
    {G Δ : ℝ} (hG : 0 ≤ G) (hg : ∀ i k, |g i k| ≤ G) (hΔ : 0 < Δ)
    (θ : ι → ℝ) (hθ0 : ∀ i, 0 < θ i) (hθΔ : ∀ i, θ i ≤ Δ) :
    ∀ᶠ T : ℝ in atTop,
      |familyStair w g Δ θ T / T - familySigma w g Δ (Kclock Δ Δ T)|
        ≤ (∑ i, |w i|) * G / T
          + |((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹| * ((∑ i, |w i|) * G) := by
  have hW : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hKt : Tendsto (fun T : ℝ => Kclock Δ Δ T) atTop atTop := Kclock_tendsto_atTop hΔ
  filter_upwards [hKt.eventually (eventually_ge_atTop 1), eventually_ge_atTop Δ,
    eventually_gt_atTop (0 : ℝ)] with T hN1 hTΔ hTpos
  set N : ℕ := Kclock Δ Δ T with hNdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlag : ∀ i, |A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N| ≤ G := by
    intro i
    have hs := Kclock_shift (Δ := Δ) (θ := θ i) (T := T) hΔ (hθ0 i) (hθΔ i) hTΔ
    exact stair_block_error hG (hg i) hN1 (by simpa [N] using hs.1) (by simpa [N] using hs.2)
  have hE1 : |∑ i, w i * (A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N)|
      ≤ (∑ i, |w i|) * G := by
    calc |∑ i, w i * (A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N)|
        ≤ ∑ i, |w i * (A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |w i| * |A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N| := by
          refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i, |w i| * G := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlag i) (abs_nonneg _)
      _ = (∑ i, |w i|) * G := by rw [Finset.sum_mul]
  have hE2 : |∑ i, w i * C (g i) N| ≤ (∑ i, |w i|) * G := by
    calc |∑ i, w i * C (g i) N| ≤ ∑ i, |w i * C (g i) N| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |w i| * |C (g i) N| := by refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i, |w i| * G := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (abs_C_le hG (hg i) N) (abs_nonneg _)
      _ = (∑ i, |w i|) * G := by rw [Finset.sum_mul]
  have hsplit : familyStair w g Δ θ T / T - familySigma w g Δ N
      = (1 / T) * (∑ i, w i * (A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N))
        + (((N : ℝ) / T) - Δ⁻¹) * (∑ i, w i * C (g i) N) := by
    unfold familyStair familySigma
    have hsum : (∑ i, w i * A (g i) (Kclock Δ (θ i) T))
        = ∑ i, w i * (A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N)
          + (N : ℝ) * ∑ i, w i * C (g i) N := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    field_simp
    ring
  rw [hsplit]
  have h1 : |(1 / T) * (∑ i, w i * (A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N))|
      = (1 / T) * |∑ i, w i * (A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / T)]
  have h2 : |(((N : ℝ) / T) - Δ⁻¹) * (∑ i, w i * C (g i) N)|
      = |((N : ℝ) / T) - Δ⁻¹| * |∑ i, w i * C (g i) N| := abs_mul _ _
  calc |(1 / T) * (∑ i, w i * (A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N))
        + (((N : ℝ) / T) - Δ⁻¹) * (∑ i, w i * C (g i) N)|
      ≤ |(1 / T) * (∑ i, w i * (A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N))|
        + |(((N : ℝ) / T) - Δ⁻¹) * (∑ i, w i * C (g i) N)| := abs_add_le _ _
    _ = (1 / T) * |∑ i, w i * (A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N)|
        + |((N : ℝ) / T) - Δ⁻¹| * |∑ i, w i * C (g i) N| := by rw [h1, h2]
    _ ≤ (1 / T) * ((∑ i, |w i|) * G) + |((N : ℝ) / T) - Δ⁻¹| * ((∑ i, |w i|) * G) := by
        have hpos : (0 : ℝ) ≤ 1 / T := by positivity
        have hW1 : (0 : ℝ) ≤ (∑ i, |w i|) * G := mul_nonneg hW hG
        have hle1 : (1 / T) * |∑ i, w i * (A (g i) (Kclock Δ (θ i) T) - (N : ℝ) * C (g i) N)|
            ≤ (1 / T) * ((∑ i, |w i|) * G) := mul_le_mul_of_nonneg_left hE1 hpos
        have hle2 : |((N : ℝ) / T) - Δ⁻¹| * |∑ i, w i * C (g i) N|
            ≤ |((N : ℝ) / T) - Δ⁻¹| * ((∑ i, |w i|) * G) :=
          mul_le_mul_of_nonneg_left hE2 (abs_nonneg _)
        linarith
    _ = (∑ i, |w i|) * G / T
          + |((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹| * ((∑ i, |w i|) * G) := by
        rw [hNdef]
        field_simp

/-- **Staircase block law for a finite family (Theorem 3.2, block form): limsup.** -/
theorem family_limsup_eq {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ι → ℕ → ℝ)
    {G Δ : ℝ} (hG : 0 ≤ G) (hg : ∀ i k, |g i k| ≤ G) (hΔ : 0 < Δ)
    (θ : ι → ℝ) (hθ0 : ∀ i, 0 < θ i) (hθΔ : ∀ i, θ i ≤ Δ) :
    Filter.limsup (fun T : ℝ => familyStair w g Δ θ T / T) atTop
      = Filter.limsup (familySigma w g Δ) atTop := by
  have hW : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb := family_bounds w g hG hg hΔ θ hθ0 hθΔ
  obtain ⟨hSig, hStair⟩ := hb
  have hKt : Tendsto (fun T : ℝ => Kclock Δ Δ T) atTop atTop := Kclock_tendsto_atTop hΔ
  have hratN : Tendsto (fun T : ℝ => ((Kclock Δ Δ T : ℕ) : ℝ) / T) atTop (𝓝 Δ⁻¹) :=
    Kclock_tendsto_div (θ := Δ) hΔ
  have hTt : Tendsto (fun K : ℕ => Δ + (K : ℝ) * Δ) atTop atTop := tendsto_right_clock Δ hΔ
  have hNT : ∀ᶠ K : ℕ in atTop, Kclock Δ Δ (Δ + (K : ℝ) * Δ) = K :=
    Eventually.of_forall fun K => Kclock_right_inv (θ := Δ) hΔ K
  have hclock_sig : Filter.limsup (fun T : ℝ => familySigma w g Δ (Kclock Δ Δ T)) atTop
      = Filter.limsup (familySigma w g Δ) atTop :=
    limsup_clock_eq (v := familySigma w g Δ)
      (m := -(Δ⁻¹ * (∑ i, |w i|) * G)) (M := Δ⁻¹ * (∑ i, |w i|) * G)
      (fun K => by have := (abs_le.mp (hSig K)).1; linarith)
      (fun K => (abs_le.mp (hSig K)).2) hKt hTt hNT
  have hdb := family_diff_bound w g hG hg hΔ θ hθ0 hθΔ
  have hdiff : Tendsto
      (fun T : ℝ => familyStair w g Δ θ T / T - familySigma w g Δ (Kclock Δ Δ T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim1 : Tendsto (fun T : ℝ => (∑ i, |w i|) * G / T) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (∑ i, |w i|) * G)).div_atTop
        (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    have hsub : Tendsto (fun T : ℝ => ((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹) atTop (𝓝 0) := by
      have := hratN.sub_const Δ⁻¹
      simpa using this
    have habs : Tendsto (fun T : ℝ => |((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹|) atTop (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero (fun T : ℝ => ((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹)).mp hsub
    have hlim2 : Tendsto
        (fun T : ℝ => |((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹| * ((∑ i, |w i|) * G)) atTop (𝓝 0) := by
      simpa using habs.mul_const ((∑ i, |w i|) * G)
    have hlim := hlim1.add hlim2
    have hlim' : Tendsto (fun T : ℝ => (∑ i, |w i|) * G / T
        + |((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹| * ((∑ i, |w i|) * G)) atTop (𝓝 0) := by
      simpa using hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
      (Eventually.of_forall fun T => abs_nonneg _) hdb
  have hsup := limsup_eq_of_sub_tendsto_zero hdiff hStair
    (Eventually.of_forall fun T => hSig (Kclock Δ Δ T))
  rw [hsup, hclock_sig]

/-- **Staircase block law for a finite family (Theorem 3.2, block form): liminf.** -/
theorem family_liminf_eq {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ι → ℕ → ℝ)
    {G Δ : ℝ} (hG : 0 ≤ G) (hg : ∀ i k, |g i k| ≤ G) (hΔ : 0 < Δ)
    (θ : ι → ℝ) (hθ0 : ∀ i, 0 < θ i) (hθΔ : ∀ i, θ i ≤ Δ) :
    Filter.liminf (fun T : ℝ => familyStair w g Δ θ T / T) atTop
      = Filter.liminf (familySigma w g Δ) atTop := by
  have hW : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb := family_bounds w g hG hg hΔ θ hθ0 hθΔ
  obtain ⟨hSig, hStair⟩ := hb
  have hKt : Tendsto (fun T : ℝ => Kclock Δ Δ T) atTop atTop := Kclock_tendsto_atTop hΔ
  have hratN : Tendsto (fun T : ℝ => ((Kclock Δ Δ T : ℕ) : ℝ) / T) atTop (𝓝 Δ⁻¹) :=
    Kclock_tendsto_div (θ := Δ) hΔ
  have hTt : Tendsto (fun K : ℕ => Δ + (K : ℝ) * Δ) atTop atTop := tendsto_right_clock Δ hΔ
  have hNT : ∀ᶠ K : ℕ in atTop, Kclock Δ Δ (Δ + (K : ℝ) * Δ) = K :=
    Eventually.of_forall fun K => Kclock_right_inv (θ := Δ) hΔ K
  have hclock_inf : Filter.liminf (fun T : ℝ => familySigma w g Δ (Kclock Δ Δ T)) atTop
      = Filter.liminf (familySigma w g Δ) atTop :=
    liminf_clock_eq (v := familySigma w g Δ)
      (m := -(Δ⁻¹ * (∑ i, |w i|) * G)) (M := Δ⁻¹ * (∑ i, |w i|) * G)
      (fun K => by have := (abs_le.mp (hSig K)).1; linarith)
      (fun K => (abs_le.mp (hSig K)).2) hKt hTt hNT
  have hdb := family_diff_bound w g hG hg hΔ θ hθ0 hθΔ
  have hdiff : Tendsto
      (fun T : ℝ => familyStair w g Δ θ T / T - familySigma w g Δ (Kclock Δ Δ T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim1 : Tendsto (fun T : ℝ => (∑ i, |w i|) * G / T) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (∑ i, |w i|) * G)).div_atTop
        (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    have hsub : Tendsto (fun T : ℝ => ((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹) atTop (𝓝 0) := by
      have := hratN.sub_const Δ⁻¹
      simpa using this
    have habs : Tendsto (fun T : ℝ => |((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹|) atTop (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero (fun T : ℝ => ((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹)).mp hsub
    have hlim2 : Tendsto
        (fun T : ℝ => |((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹| * ((∑ i, |w i|) * G)) atTop (𝓝 0) := by
      simpa using habs.mul_const ((∑ i, |w i|) * G)
    have hlim' : Tendsto (fun T : ℝ => (∑ i, |w i|) * G / T
        + |((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹| * ((∑ i, |w i|) * G)) atTop (𝓝 0) := by
      have := hlim1.add hlim2
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
      (Eventually.of_forall fun T => abs_nonneg _) hdb
  have hinf := liminf_eq_of_sub_tendsto_zero hdiff hStair
    (Eventually.of_forall fun T => hSig (Kclock Δ Δ T))
  rw [hinf, hclock_inf]

/-- **Staircase block law for a finite family (Theorem 3.2, block form): convergence.** -/
theorem family_tendsto_iff {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ι → ℕ → ℝ)
    {G Δ : ℝ} (hG : 0 ≤ G) (hg : ∀ i k, |g i k| ≤ G) (hΔ : 0 < Δ)
    (θ : ι → ℝ) (hθ0 : ∀ i, 0 < θ i) (hθΔ : ∀ i, θ i ≤ Δ) (L : ℝ) :
    Tendsto (fun T : ℝ => familyStair w g Δ θ T / T) atTop (𝓝 L)
      ↔ Tendsto (familySigma w g Δ) atTop (𝓝 L) := by
  have hW : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb := family_bounds w g hG hg hΔ θ hθ0 hθΔ
  obtain ⟨hSig, hStair⟩ := hb
  have hSig_bdd : atTop.IsBoundedUnder (· ≤ ·) (familySigma w g Δ) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun K => (abs_le.mp (hSig K)).2)
  have hSig_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) (familySigma w g Δ) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun K => (abs_le.mp (hSig K)).1)
  have hStair_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun T : ℝ => familyStair w g Δ θ T / T) :=
    isBoundedUnder_of_eventually_le (hStair.mono fun T hT => (abs_le.mp hT).2)
  have hStair_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun T : ℝ => familyStair w g Δ θ T / T) :=
    isBoundedUnder_of_eventually_ge (hStair.mono fun T hT => (abs_le.mp hT).1)
  constructor
  · intro hL
    have hs := hL.limsup_eq
    have hi := hL.liminf_eq
    rw [family_limsup_eq w g hG hg hΔ θ hθ0 hθΔ] at hs
    rw [family_liminf_eq w g hG hg hΔ θ hθ0 hθΔ] at hi
    exact tendsto_of_liminf_eq_limsup hi hs hSig_bdd hSig_bdd_ge
  · intro hL
    have hs := hL.limsup_eq
    have hi := hL.liminf_eq
    rw [← family_limsup_eq w g hG hg hΔ θ hθ0 hθΔ] at hs
    rw [← family_liminf_eq w g hG hg hΔ θ hθ0 hθΔ] at hi
    exact tendsto_of_liminf_eq_limsup hi hs hStair_bdd hStair_bdd_ge

end TwistedOpen

namespace TwistedOpen

/-- The clock `K ↦ θ + K Δ` tends to infinity (for `Δ > 0`). -/
lemma tendsto_phase_clock (θ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (fun K : ℕ => θ + (K : ℝ) * Δ) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  refine eventually_atTop.2 ⟨⌈(b - θ) / Δ⌉₊, ?_⟩
  intro K hK
  have h1 : (b - θ) / Δ ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hK)
  rw [div_le_iff₀ hΔ] at h1
  nlinarith

end TwistedOpen

namespace TwistedOpen.Toolbox

/-- The set of subsequential limit points (cluster points) of a real sequence. -/
def SeqCluster (u : ℕ → ℝ) : Set ℝ :=
  {x | MapClusterPt x atTop u}

/-- A point is a cluster point of `u` iff `u` visits every `ε`-neighbourhood of it
arbitrarily late. -/
lemma mem_seqCluster_iff {u : ℕ → ℝ} {x : ℝ} :
    x ∈ SeqCluster u ↔ ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, |u n - x| < ε := by
  change MapClusterPt x atTop u ↔ _
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε N
    have hmem : Metric.ball x ε ∈ 𝓝 x := Metric.ball_mem_nhds x hε
    have hfreq := h _ hmem
    rw [frequently_atTop] at hfreq
    obtain ⟨n, hN, hn⟩ := hfreq N
    exact ⟨n, hN, by simpa [Metric.mem_ball, Real.dist_eq] using hn⟩
  · intro h s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hN, hn⟩ := h ε hε N
    refine ⟨n, hN, ?_⟩
    exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using hn)

/-- The cluster set of a sequence is closed. -/
lemma seqCluster_isClosed (u : ℕ → ℝ) : IsClosed (SeqCluster u) := by
  have h : SeqCluster u = ⋂ N : ℕ, closure (u '' Set.Ici N) := by
    ext x
    simpa [SeqCluster] using
      (mapClusterPt_atTop_iff_forall_mem_closure (x := u) (a := x))
  rw [h]
  exact isClosed_iInter fun N => isClosed_closure

/-- A uniformly bounded sequence has its cluster points in the same interval. -/
lemma seqCluster_subset_Icc_of_abs_le {u : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, |u n| ≤ C) : SeqCluster u ⊆ Set.Icc (-C) C := by
  intro x hx
  change MapClusterPt x atTop u at hx
  rw [mapClusterPt_atTop_iff_forall_mem_closure] at hx
  have hset : u '' Set.Ici 0 ⊆ Set.Icc (-C) C := by
    rintro _ ⟨n, _, rfl⟩
    constructor
    · linarith [neg_abs_le (u n), hb n]
    · linarith [le_abs_self (u n), hb n]
  exact isClosed_Icc.closure_subset_iff.mpr hset (hx 0)

/-- Bolzano--Weierstrass: a uniformly bounded sequence has a cluster point. -/
lemma seqCluster_nonempty_of_bounded {u : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, |u n| ≤ C) : (SeqCluster u).Nonempty := by
  have hmem : ∀ n, u n ∈ Set.Icc (-C) C := by
    intro n
    constructor <;> linarith [neg_abs_le (u n), le_abs_self (u n), hb n]
  obtain ⟨a, ha, phiSeq, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded (s := Set.Icc (-C) C) (Metric.isBounded_Icc (-C) C) hmem
  have ha' : a ∈ Set.Icc (-C) C := by simpa [isClosed_Icc.closure_eq] using ha
  refine ⟨a, ?_⟩
  change MapClusterPt a atTop u
  have hsub : MapClusterPt a atTop (u ∘ phiSeq) := hlim.mapClusterPt
  exact hsub.of_comp hφ.tendsto_atTop

/-- Discrete intermediate crossing: if a sequence starts at or below `z`, ends at or
above `z`, and all its steps on `[p,q]` are at most `ε`, then it comes within `ε`
of `z` somewhere on `[p,q]`. -/
lemma exists_close_crossing {u : ℕ → ℝ} {p q : ℕ} (hpq : p ≤ q)
    {z ε : ℝ} (hε : 0 ≤ ε) (hp : u p ≤ z) (hq : z ≤ u q)
    (hstep : ∀ n, p ≤ n → n < q → |u (n + 1) - u n| ≤ ε) :
    ∃ n, p ≤ n ∧ n ≤ q ∧ |u n - z| ≤ ε := by
  by_cases hzp : z ≤ u p
  · exact ⟨p, le_rfl, hpq, by
      rw [abs_le]
      constructor <;> linarith⟩
  · have hup : u p < z := lt_of_not_ge hzp
    let P : ℕ → Prop := fun d => z ≤ u (p + d)
    have hP : ∃ d, P d := by
      refine ⟨q - p, ?_⟩
      have hpadd : p + (q - p) = q := Nat.add_sub_of_le hpq
      simpa [P, hpadd] using hq
    let d := Nat.find hP
    have hdP : P d := Nat.find_spec hP
    have hdpos : 0 < d := by
      by_contra hnot
      have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
      have hzp' : z ≤ u p := by simpa [P, hd0] using hdP
      exact hup.not_ge hzp'
    have hdm : d - 1 < d := by omega
    have hprev : ¬ P (d - 1) := Nat.find_min hP hdm
    have hPq : P (q - p) := by
      have hpadd : p + (q - p) = q := Nat.add_sub_of_le hpq
      simpa [P, hpadd] using hq
    have hle : d ≤ q - p := Nat.find_min' hP hPq
    have hltprev : u (p + (d - 1)) < z := lt_of_not_ge hprev
    have hstepd : |u (p + d) - u (p + (d - 1))| ≤ ε := by
      have hadd : p + (d - 1) + 1 = p + d := by omega
      have hbound : p ≤ p + (d - 1) ∧ p + (d - 1) < q := by
        constructor <;> omega
      simpa [hadd] using hstep (p + (d - 1)) hbound.1 hbound.2
    have hdP' : z ≤ u (p + d) := hdP
    have hdiff : u (p + d) - u (p + (d - 1)) ≤ ε := (abs_le.mp hstepd).2
    refine ⟨p + d, by omega, by omega, ?_⟩
    rw [abs_le]
    constructor <;> linarith

/-- If a sequence has vanishing increments, then its cluster set is order-convex. -/
lemma seqCluster_ordConvex {u : ℕ → ℝ}
    (hstep : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 0)) :
    ∀ x ∈ SeqCluster u, ∀ y ∈ SeqCluster u, ∀ z, x ≤ z → z ≤ y → z ∈ SeqCluster u := by
  intro x hx y hy z hxz hzy
  rcases eq_or_lt_of_le hxz with rfl | hxzlt
  · exact hx
  rcases eq_or_lt_of_le hzy with rfl | hzylt
  · exact hy
  rw [mem_seqCluster_iff] at hx hy ⊢
  intro ε hε N
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hstep_abs : Tendsto (fun n => |u (n + 1) - u n|) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using hstep.norm
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hstep_abs δ hδ
  let ηx : ℝ := min δ ((z - x) / 2)
  let ηy : ℝ := min δ ((y - z) / 2)
  have hηx : 0 < ηx := lt_min hδ (by linarith)
  have hηy : 0 < ηy := lt_min hδ (by linarith)
  obtain ⟨p, hpN, hpx⟩ := hx ηx hηx (max N N1)
  obtain ⟨q, hqN, hqy⟩ := hy ηy hηy (max p N1)
  have hpq' : p ≤ q := by
    have h1 : p ≤ max p N1 := le_max_left p N1
    exact le_trans h1 hqN
  have hpz : u p ≤ z := by
    have hlt : |u p - x| < ηx := hpx
    have hmid : u p < x + ηx := by
      have := (abs_lt.mp hlt).2
      linarith
    have hηle : ηx ≤ (z - x) / 2 := min_le_right _ _
    linarith
  have hqz : z ≤ u q := by
    have hlt : |u q - y| < ηy := hqy
    have hmid : y - ηy < u q := by
      have := (abs_lt.mp hlt).1
      linarith
    have hηle : ηy ≤ (y - z) / 2 := min_le_right _ _
    linarith
  have hstep_le : ∀ n, p ≤ n → n < q → |u (n + 1) - u n| ≤ δ := by
    intro n hpn hnq
    have hpN1 : N1 ≤ p := le_trans (le_max_right N N1) hpN
    have hnN1 : N1 ≤ n := le_trans hpN1 hpn
    have h := hN1 n hnN1
    have hlt : |u (n + 1) - u n| < δ := by
      simpa [Real.dist_eq] using h
    exact le_of_lt hlt
  obtain ⟨n, hpn, hnq, hnz⟩ := exists_close_crossing hpq' (le_of_lt hδ) hpz hqz hstep_le
  refine ⟨n, ?_, ?_⟩
  · exact le_trans (le_max_left N N1) (le_trans hpN hpn)
  · have hnz' : |u n - z| < ε := by
      dsimp [δ] at hnz
      linarith
    exact hnz'

/-- Under vanishing increments and boundedness, the cluster set is the closed interval
between the liminf and the limsup. -/
theorem seqCluster_eq_Icc_liminf_limsup {u : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, |u n| ≤ C)
    (hstep : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 0)) :
    SeqCluster u = Set.Icc (liminf u atTop) (limsup u atTop) := by
  have hlow : atTop.IsBoundedUnder (· ≥ ·) u :=
    isBoundedUnder_of_eventually_ge (a := -C)
      (Eventually.of_forall fun n => by linarith [neg_abs_le (u n), hb n])
  have hupp : atTop.IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of_eventually_le (a := C)
      (Eventually.of_forall fun n => by linarith [le_abs_self (u n), hb n])
  have hli_cluster : liminf u atTop ∈ SeqCluster u :=
    MapClusterPt.liminf (u := u) (f := atTop) hupp.isCoboundedUnder_ge hlow
  have hls_cluster : limsup u atTop ∈ SeqCluster u :=
    MapClusterPt.limsup (u := u) (f := atTop) hlow.isCoboundedUnder_le hupp
  have hconv := seqCluster_ordConvex hstep
  ext z
  constructor
  · intro hz
    constructor
    · exact MapClusterPt.liminf_le (u := u) (f := atTop) hz hlow
    · exact MapClusterPt.le_limsup (u := u) (f := atTop) hz hupp
  · intro hz
    exact hconv (liminf u atTop) hli_cluster (limsup u atTop) hls_cluster z hz.1 hz.2
/-- Real cluster points of `g : ℝ → ℝ` along `T → ∞`. -/
def RealCluster (g : ℝ → ℝ) : Set ℝ :=
  {x | MapClusterPt x atTop g}

lemma mem_realCluster_iff {g : ℝ → ℝ} {x : ℝ} :
    x ∈ RealCluster g ↔ ∀ ε > 0, ∀ R : ℝ, ∃ T ≥ R, |g T - x| < ε := by
  change MapClusterPt x atTop g ↔ _
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε R
    have hmem : Metric.ball x ε ∈ 𝓝 x := Metric.ball_mem_nhds x hε
    have hfreq := h _ hmem
    rw [frequently_atTop] at hfreq
    obtain ⟨T, hRT, hT⟩ := hfreq R
    exact ⟨T, hRT, by simpa [Metric.mem_ball, Real.dist_eq] using hT⟩
  · intro h s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    rw [frequently_atTop]
    intro R
    obtain ⟨T, hRT, hT⟩ := h ε hε R
    refine ⟨T, hRT, ?_⟩
    exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using hT)

/-- Clock transfer: if `g T - h (Kclock Δ θ T) → 0` and `Kclock Δ θ` has the right
inverse `K ↦ θ + K Δ`, then the real cluster set of `g` is the sequence cluster set of `h`. -/
lemma seqCluster_of_real_clock {Δ θ : ℝ} (hΔ : 0 < Δ) (_hθ : 0 < θ)
    {g : ℝ → ℝ} {h : ℕ → ℝ}
    (hclose : Tendsto (fun T : ℝ => g T - h (TwistedOpen.Kclock Δ θ T)) atTop (𝓝 0)) :
    RealCluster g = SeqCluster h := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_seqCluster_iff]
    intro ε hε N
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose δ hδ
    rw [mem_realCluster_iff] at hx
    have hKt : Tendsto (fun T : ℝ => TwistedOpen.Kclock Δ θ T) atTop atTop :=
      TwistedOpen.Kclock_tendsto_atTop hΔ
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
      (hKt.eventually (eventually_ge_atTop N))
    obtain ⟨T, hTR, hTnear⟩ := hx δ hδ (max R T0)
    have hT0le : T0 ≤ T := le_trans (le_max_right _ _) hTR
    have hRT : R ≤ T := le_trans (le_max_left _ _) hTR
    have hnN : N ≤ TwistedOpen.Kclock Δ θ T := hR T hRT
    have hnT : |g T - h (TwistedOpen.Kclock Δ θ T)| < δ := by
      have := hT0 T hT0le
      simpa [Real.dist_eq] using this
    refine ⟨TwistedOpen.Kclock Δ θ T, hnN, ?_⟩
    have hcalc : |h (TwistedOpen.Kclock Δ θ T) - x|
        ≤ |h (TwistedOpen.Kclock Δ θ T) - g T| + |g T - x| := by
      have hring : h (TwistedOpen.Kclock Δ θ T) - x
          = (h (TwistedOpen.Kclock Δ θ T) - g T) + (g T - x) := by ring
      rw [hring]
      exact abs_add_le _ _
    have heq : |h (TwistedOpen.Kclock Δ θ T) - g T|
        = |g T - h (TwistedOpen.Kclock Δ θ T)| := abs_sub_comm _ _
    have hδ2 : δ + δ = ε := by dsimp [δ]; ring
    linarith [hcalc, heq, hnT, hTnear, hδ2]
  · intro x hx
    rw [mem_realCluster_iff]
    intro ε hε R
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose δ hδ
    have hTt : Tendsto (fun K : ℕ => θ + (K : ℝ) * Δ) atTop atTop :=
      TwistedOpen.tendsto_phase_clock θ hΔ
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hTt (max R T0))
    rw [mem_seqCluster_iff] at hx
    obtain ⟨n, hnN, hnx⟩ := hx δ hδ (max N1 0)
    let T : ℝ := θ + (n : ℝ) * Δ
    have hTinv : TwistedOpen.Kclock Δ θ T = n := TwistedOpen.Kclock_right_inv hΔ n
    have hTn1 : max R T0 ≤ T := hN1 n (le_trans (le_max_left _ _) hnN)
    have hTR : R ≤ T := le_trans (le_max_left _ _) hTn1
    have hT0le : T0 ≤ T := le_trans (le_max_right _ _) hTn1
    have hnT : |g T - h n| < δ := by
      have := hT0 T hT0le
      simpa [Real.dist_eq, T, hTinv] using this
    refine ⟨T, hTR, ?_⟩
    have hcalc : |g T - x| ≤ |g T - h n| + |h n - x| := by
      have hring : g T - x = (g T - h n) + (h n - x) := by ring
      rw [hring]
      exact abs_add_le _ _
    have hδ2 : δ + δ = ε := by dsimp [δ]; ring
    linarith [hcalc, hnT, hnx, hδ2]

end TwistedOpen.Toolbox

namespace TwistedOpen

lemma tendsto_const_div_nat_succ (c : ℝ) :
    Tendsto (fun K : ℕ => c / ((K : ℝ) + 1)) atTop (𝓝 0) := by
  have hden : Tendsto (fun K : ℕ => (K : ℝ) + 1) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    refine eventually_atTop.2 ⟨⌈b⌉₊, ?_⟩
    intro K hK
    have hK' : (⌈b⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have := le_trans (Nat.le_ceil b) hK'
    linarith
  simpa using (tendsto_const_nhds (x := c)).div_atTop hden

/-- The real cluster set of the single-block staircase is the closed interval between
its `liminf` and `limsup` (the limit-point clause of Theorem 3.2). -/
theorem stair_cluster_eq_Icc {a : ℕ → ℝ} {M Δ θ : ℝ} (hM : 0 ≤ M) (ha : ∀ k, |a k| ≤ M)
    (hΔ : 0 < Δ) (hθ : 0 < θ) :
    TwistedOpen.Toolbox.RealCluster (fun T : ℝ => A a (Kclock Δ θ T) / T)
      = Set.Icc (Filter.liminf (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop)
                (Filter.limsup (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop) := by
  let hseq : ℕ → ℝ := fun K => Δ⁻¹ * C a K
  have hseq_bound : ∀ K, |hseq K| ≤ Δ⁻¹ * M := by
    intro K
    have h1 : 0 < Δ⁻¹ := inv_pos.mpr hΔ
    rw [show hseq K = Δ⁻¹ * C a K from rfl, abs_mul, abs_of_pos h1]
    exact mul_le_mul_of_nonneg_left (abs_C_le hM ha K) (le_of_lt h1)
  have hKt : Tendsto (fun T : ℝ => Kclock Δ θ T) atTop atTop := Kclock_tendsto_atTop hΔ
  have hlarge : ∀ᶠ T : ℝ in atTop, 1 ≤ Kclock Δ θ T := hKt.eventually (eventually_ge_atTop 1)
  have hrat := Kclock_tendsto_div (θ := θ) hΔ
  have hsub : Tendsto (fun T : ℝ => ((Kclock Δ θ T : ℕ) : ℝ) / T - Δ⁻¹) atTop (𝓝 0) := by
    have := hrat.sub_const Δ⁻¹
    simpa using this
  have habs : Tendsto (fun T : ℝ => |((Kclock Δ θ T : ℕ) : ℝ) / T - Δ⁻¹|) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero (fun T : ℝ =>
      ((Kclock Δ θ T : ℕ) : ℝ) / T - Δ⁻¹)).mp hsub
  have hdom : Tendsto (fun T : ℝ => |((Kclock Δ θ T : ℕ) : ℝ) / T - Δ⁻¹| * M) atTop (𝓝 0) := by
    simpa using habs.mul_const M
  have hclose : Tendsto (fun T : ℝ => A a (Kclock Δ θ T) / T - hseq (Kclock Δ θ T))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    change Tendsto (fun T : ℝ => |A a (Kclock Δ θ T) / T - hseq (Kclock Δ θ T)|) atTop (𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun T => abs_nonneg _)
    filter_upwards [hlarge, eventually_gt_atTop (0 : ℝ)] with T hT1 hTpos
    have hKpos : 0 < ((Kclock Δ θ T : ℕ) : ℝ) := by exact_mod_cast hT1
    have hu_eq : A a (Kclock Δ θ T) / T - hseq (Kclock Δ θ T)
        = (((Kclock Δ θ T : ℕ) : ℝ) / T - Δ⁻¹) * C a (Kclock Δ θ T) := by
      dsimp [hseq]
      rw [C]
      field_simp [ne_of_gt hKpos, ne_of_gt hTpos]
    rw [hu_eq, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_C_le hM ha _) (abs_nonneg _)
  have hstep : Tendsto (fun K : ℕ => hseq (K + 1) - hseq K) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    change Tendsto (fun K : ℕ => |hseq (K + 1) - hseq K|) atTop (𝓝 0)
    have hdom2 : Tendsto (fun K : ℕ => Δ⁻¹ * (2 * M) / ((K : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_const_div_nat_succ (Δ⁻¹ * (2 * M))
      simpa [div_eq_mul_inv, mul_assoc] using this
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom2
      (Eventually.of_forall fun K => abs_nonneg _)
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hdiff : hseq (K + 1) - hseq K = Δ⁻¹ * (C a (K + 1) - C a K) := by
      dsimp [hseq]; ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
    have hCs := C_step (M := M) ha hK
    have hCs' : |C a (K + 1) - C a K| ≤ 2 * M / ((K : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hCs
    have hmul := mul_le_mul_of_nonneg_left hCs' (le_of_lt (inv_pos.mpr hΔ))
    calc Δ⁻¹ * |C a (K + 1) - C a K| ≤ Δ⁻¹ * (2 * M / ((K : ℝ) + 1)) := hmul
      _ = Δ⁻¹ * (2 * M) / ((K : ℝ) + 1) := by ring
  have hSeq := TwistedOpen.Toolbox.seqCluster_eq_Icc_liminf_limsup (u := hseq)
    (C := Δ⁻¹ * M) hseq_bound hstep
  have hRC := TwistedOpen.Toolbox.seqCluster_of_real_clock (Δ := Δ) (θ := θ) hΔ hθ hclose
  have hlo : ∀ K, -(Δ⁻¹ * M) ≤ hseq K := fun K => by
    have := (abs_le.mp (hseq_bound K)).1; linarith
  have hhi : ∀ K, hseq K ≤ Δ⁻¹ * M := fun K => (abs_le.mp (hseq_bound K)).2
  have hTt : Tendsto (fun K : ℕ => θ + (K : ℝ) * Δ) atTop atTop := tendsto_phase_clock θ hΔ
  have hNT : ∀ᶠ K : ℕ in atTop, Kclock Δ θ (θ + (K : ℝ) * Δ) = K :=
    Eventually.of_forall fun K => Kclock_right_inv hΔ K
  have hratio_hi : ∀ᶠ T : ℝ in atTop, ((Kclock Δ θ T : ℕ) : ℝ) / T < Δ⁻¹ + 1 :=
    tendsto_eventually_lt hrat (lt_add_one (Δ⁻¹))
  have hgbound : ∀ᶠ T : ℝ in atTop,
      |A a (Kclock Δ θ T) / T| ≤ (Δ⁻¹ + 1) * M := by
    filter_upwards [hlarge, hratio_hi, eventually_gt_atTop (0 : ℝ)] with T hT1 hT2 hTpos
    have hKpos : 0 < ((Kclock Δ θ T : ℕ) : ℝ) := by exact_mod_cast hT1
    have hu_eq : A a (Kclock Δ θ T) / T = (((Kclock Δ θ T : ℕ) : ℝ) / T) * C a (Kclock Δ θ T) := by
      rw [C]; field_simp [ne_of_gt hKpos, ne_of_gt hTpos]
    rw [hu_eq, abs_mul]
    have h1 : |((Kclock Δ θ T : ℕ) : ℝ) / T| ≤ Δ⁻¹ + 1 := by
      rw [abs_of_nonneg (div_nonneg (le_of_lt hKpos) (le_of_lt hTpos))]
      exact le_of_lt hT2
    exact mul_le_mul h1 (abs_C_le hM ha _) (abs_nonneg _) (by positivity)
  have hLsup : Filter.limsup (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop
      = Filter.limsup hseq atTop := by
    have h1 := limsup_eq_of_sub_tendsto_zero hclose hgbound
      (Eventually.of_forall fun T => hseq_bound (Kclock Δ θ T))
    have h2 := limsup_clock_eq (v := hseq) hlo hhi hKt hTt hNT
    exact h1.trans h2
  have hLinf : Filter.liminf (fun T : ℝ => A a (Kclock Δ θ T) / T) atTop
      = Filter.liminf hseq atTop := by
    have h1 := liminf_eq_of_sub_tendsto_zero hclose hgbound
      (Eventually.of_forall fun T => hseq_bound (Kclock Δ θ T))
    have h2 := liminf_clock_eq (v := hseq) (m := -(Δ⁻¹ * M)) (M := Δ⁻¹ * M) hlo hhi hKt hTt hNT
    exact h1.trans h2
  rw [hRC, hSeq, hLsup, hLinf]

/-- The family staircase differs from the weighted Cesàro mean at the common clock by an
infinitesimal: `familyStair T/T − familySigma(Kclock Δ Δ T) → 0`. -/
lemma family_diff_tendsto_zero {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ι → ℕ → ℝ)
    {G Δ : ℝ} (hG : 0 ≤ G) (hg : ∀ i k, |g i k| ≤ G) (hΔ : 0 < Δ)
    (θ : ι → ℝ) (hθ0 : ∀ i, 0 < θ i) (hθΔ : ∀ i, θ i ≤ Δ) :
    Tendsto (fun T : ℝ => familyStair w g Δ θ T / T - familySigma w g Δ (Kclock Δ Δ T))
      atTop (𝓝 0) := by
  have hratN : Tendsto (fun T : ℝ => ((Kclock Δ Δ T : ℕ) : ℝ) / T) atTop (𝓝 Δ⁻¹) :=
    Kclock_tendsto_div (θ := Δ) hΔ
  have hdb := family_diff_bound w g hG hg hΔ θ hθ0 hθΔ
  rw [tendsto_zero_iff_abs_tendsto_zero]
  change Tendsto (fun T : ℝ =>
    |familyStair w g Δ θ T / T - familySigma w g Δ (Kclock Δ Δ T)|) atTop (𝓝 0)
  have hlim1 : Tendsto (fun T : ℝ => (∑ i, |w i|) * G / T) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (∑ i, |w i|) * G)).div_atTop
      (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hsub : Tendsto (fun T : ℝ => ((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹) atTop (𝓝 0) := by
    have := hratN.sub_const Δ⁻¹
    simpa using this
  have habs : Tendsto (fun T : ℝ => |((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹|) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero (fun T : ℝ => ((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹)).mp hsub
  have hlim2 : Tendsto
      (fun T : ℝ => |((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹| * ((∑ i, |w i|) * G)) atTop (𝓝 0) := by
    simpa using habs.mul_const ((∑ i, |w i|) * G)
  have hlim := hlim1.add hlim2
  have hlim' : Tendsto (fun T : ℝ => (∑ i, |w i|) * G / T
      + |((Kclock Δ Δ T : ℕ) : ℝ) / T - Δ⁻¹| * ((∑ i, |w i|) * G)) atTop (𝓝 0) := by
    simpa using hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun T => abs_nonneg _) hdb

/-- The cluster set of the weighted Cesàro mean `familySigma` is the closed interval
between its `liminf` and its `limsup`. -/
lemma familySigma_cluster_eq_Icc {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ι → ℕ → ℝ)
    {G Δ : ℝ} (hG : 0 ≤ G) (hg : ∀ i k, |g i k| ≤ G) (hΔ : 0 < Δ)
    (θ : ι → ℝ) (hθ0 : ∀ i, 0 < θ i) (hθΔ : ∀ i, θ i ≤ Δ) :
    TwistedOpen.Toolbox.SeqCluster (familySigma w g Δ)
      = Set.Icc (Filter.liminf (familySigma w g Δ) atTop)
              (Filter.limsup (familySigma w g Δ) atTop) := by
  have hW : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb := family_bounds w g hG hg hΔ θ hθ0 hθΔ
  obtain ⟨hSig, hStair⟩ := hb
  have hbound : ∀ K, |familySigma w g Δ K| ≤ Δ⁻¹ * (∑ i, |w i|) * G := hSig
  have hstep : Tendsto (fun K : ℕ => familySigma w g Δ (K + 1) - familySigma w g Δ K)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    change Tendsto (fun K : ℕ => |familySigma w g Δ (K + 1) - familySigma w g Δ K|)
      atTop (𝓝 0)
    have hdom : Tendsto (fun K : ℕ => Δ⁻¹ * ((∑ i, |w i|) * (2 * G)) / ((K : ℝ) + 1))
        atTop (𝓝 0) := by
      have := tendsto_const_div_nat_succ (Δ⁻¹ * ((∑ i, |w i|) * (2 * G)))
      simpa [div_eq_mul_inv, mul_assoc] using this
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun K => abs_nonneg _)
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hsum_eq : familySigma w g Δ (K + 1) - familySigma w g Δ K
        = Δ⁻¹ * ∑ i, w i * (C (g i) (K + 1) - C (g i) K) := by
      unfold familySigma
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum_eq, abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
    have hsum_bound : |∑ i, w i * (C (g i) (K + 1) - C (g i) K)|
        ≤ (∑ i, |w i|) * (2 * G / ((K : ℝ) + 1)) := by
      calc |∑ i, w i * (C (g i) (K + 1) - C (g i) K)|
          ≤ ∑ i, |w i * (C (g i) (K + 1) - C (g i) K)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |w i| * |C (g i) (K + 1) - C (g i) K| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i, |w i| * (2 * G / ((K : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hCs := C_step (M := G) (hg i) hK
            simpa [Nat.cast_add, Nat.cast_one] using hCs
        _ = (∑ i, |w i|) * (2 * G / ((K : ℝ) + 1)) := by rw [Finset.sum_mul]
    calc Δ⁻¹ * |∑ i, w i * (C (g i) (K + 1) - C (g i) K)|
        ≤ Δ⁻¹ * ((∑ i, |w i|) * (2 * G / ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hsum_bound (le_of_lt (inv_pos.mpr hΔ))
      _ = Δ⁻¹ * ((∑ i, |w i|) * (2 * G)) / ((K : ℝ) + 1) := by ring
  exact TwistedOpen.Toolbox.seqCluster_eq_Icc_liminf_limsup (u := familySigma w g Δ)
    (C := Δ⁻¹ * (∑ i, |w i|) * G) hbound hstep

/-- **Theorem 3.2, cluster-set clause, for a finite family**: the limit-point set of the
normalised family staircase is the closed interval between its `liminf` and `limsup`. -/
theorem family_cluster_eq_Icc {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ι → ℕ → ℝ)
    {G Δ : ℝ} (hG : 0 ≤ G) (hg : ∀ i k, |g i k| ≤ G) (hΔ : 0 < Δ)
    (θ : ι → ℝ) (hθ0 : ∀ i, 0 < θ i) (hθΔ : ∀ i, θ i ≤ Δ) :
    TwistedOpen.Toolbox.RealCluster (fun T : ℝ => familyStair w g Δ θ T / T)
      = Set.Icc (Filter.liminf (fun T : ℝ => familyStair w g Δ θ T / T) atTop)
                (Filter.limsup (fun T : ℝ => familyStair w g Δ θ T / T) atTop) := by
  have hdiff := family_diff_tendsto_zero w g hG hg hΔ θ hθ0 hθΔ
  have hRC := TwistedOpen.Toolbox.seqCluster_of_real_clock (Δ := Δ) (θ := Δ) hΔ hΔ hdiff
  have hSeq := familySigma_cluster_eq_Icc w g hG hg hΔ θ hθ0 hθΔ
  have hlin := family_liminf_eq w g hG hg hΔ θ hθ0 hθΔ
  have hlsup := family_limsup_eq w g hG hg hΔ θ hθ0 hθΔ
  rw [hRC, hSeq, ← hlsup, ← hlin]

/-- **Theorem 3.2 (`thm:A`) for a finite block family**, in the vocabulary of
`twisted_open_defs.lean`: the normalised finite block staircase over `P` has the same
`limsup` and `liminf` as `Sigma`. -/
theorem thm_A_block {r Δ : ℝ} {M σ : Pt → Pt} {P : Finset Pt} {ε : Twist} {G : ℝ}
    (hΔ : 0 < Δ)
    (hθ0 : ∀ d ∈ P, 0 < vartheta r d) (hθΔ : ∀ d ∈ P, vartheta r d ≤ Δ)
    (hG : 0 ≤ G) (hg : ∀ d ∈ P, ∀ k, |gO M σ ε d k| ≤ G) :
    Filter.limsup (fun T : ℝ =>
        (∑ d ∈ P, wO r d * A (gO M σ ε d) (Kclock Δ (vartheta r d) T)) / T) atTop
      = Filter.limsup (fun K : ℕ => Sigma r Δ M σ P ε K) atTop ∧
    Filter.liminf (fun T : ℝ =>
        (∑ d ∈ P, wO r d * A (gO M σ ε d) (Kclock Δ (vartheta r d) T)) / T) atTop
      = Filter.liminf (fun K : ℕ => Sigma r Δ M σ P ε K) atTop ∧
    TwistedOpen.Toolbox.RealCluster (fun T : ℝ =>
        (∑ d ∈ P, wO r d * A (gO M σ ε d) (Kclock Δ (vartheta r d) T)) / T)
      = Set.Icc (Filter.liminf (fun T : ℝ =>
            (∑ d ∈ P, wO r d * A (gO M σ ε d) (Kclock Δ (vartheta r d) T)) / T) atTop)
          (Filter.limsup (fun T : ℝ =>
            (∑ d ∈ P, wO r d * A (gO M σ ε d) (Kclock Δ (vartheta r d) T)) / T) atTop) ∧
    (∀ L : ℝ, Tendsto (fun T : ℝ =>
          (∑ d ∈ P, wO r d * A (gO M σ ε d) (Kclock Δ (vartheta r d) T)) / T) atTop (𝓝 L)
        ↔ Tendsto (fun K : ℕ => Sigma r Δ M σ P ε K) atTop (𝓝 L)) := by
  let w' : {d // d ∈ P} → ℝ := fun d => wO r d.1
  let g' : {d // d ∈ P} → ℕ → ℝ := fun d => gO M σ ε d.1
  let θ' : {d // d ∈ P} → ℝ := fun d => vartheta r d.1
  have hθ0' : ∀ i, 0 < θ' i := fun i => hθ0 i.1 i.2
  have hθΔ' : ∀ i, θ' i ≤ Δ := fun i => hθΔ i.1 i.2
  have hg' : ∀ i k, |g' i k| ≤ G := fun i k => hg i.1 i.2 k
  have hfst : ∀ T : ℝ, familyStair w' g' Δ θ' T
      = ∑ d ∈ P, wO r d * A (gO M σ ε d) (Kclock Δ (vartheta r d) T) := by
    intro T
    rw [familyStair]
    exact Finset.sum_coe_sort P (fun d => wO r d * A (gO M σ ε d) (Kclock Δ (vartheta r d) T))
  have hsig : ∀ K : ℕ, familySigma w' g' Δ K = Sigma r Δ M σ P ε K := by
    intro K
    unfold familySigma Sigma cO C
    simp only [w', g', A]
    rw [Finset.sum_coe_sort P (fun d =>
      wO r d * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, gO M σ ε d k))]
  have hsigf : familySigma w' g' Δ = fun K : ℕ => Sigma r Δ M σ P ε K := funext hsig
  have hfstf : (fun T : ℝ => familyStair w' g' Δ θ' T / T)
      = fun T : ℝ => (∑ d ∈ P, wO r d * A (gO M σ ε d) (Kclock Δ (vartheta r d) T)) / T := by
    funext T; rw [hfst]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := family_limsup_eq (w := w') (g := g') hG hg' hΔ θ' hθ0' hθΔ'
    rw [hsigf] at this
    simpa only [hfst] using this
  · have := family_liminf_eq (w := w') (g := g') hG hg' hΔ θ' hθ0' hθΔ'
    rw [hsigf] at this
    simpa only [hfst] using this
  · have := family_cluster_eq_Icc (w := w') (g := g') hG hg' hΔ θ' hθ0' hθΔ'
    rw [hfstf] at this
    exact this
  · intro L
    have := family_tendsto_iff (w := w') (g := g') hG hg' hΔ θ' hθ0' hθΔ' L
    rw [hsigf, hfstf] at this
    exact this

end TwistedOpen

/-! ## Axiom audit -/

#print axioms TwistedOpen.stair_limsup_eq
#print axioms TwistedOpen.stair_liminf_eq
#print axioms TwistedOpen.stair_tendsto_iff
#print axioms TwistedOpen.family_limsup_eq
#print axioms TwistedOpen.family_liminf_eq
#print axioms TwistedOpen.family_tendsto_iff
#print axioms TwistedOpen.thm_A_block
#print axioms TwistedOpen.stair_cluster_eq_Icc
#print axioms TwistedOpen.familySigma_cluster_eq_Icc
#print axioms TwistedOpen.family_cluster_eq_Icc
