/-
  Theorem 13.4 (`thm:exact`) of `results/tex/rapidity.tex`, §"The exact identity for
  r = √m": the exact orbit decomposition of the chamber under the Pell unit.

  The printed theorem is

      Φ_{√m}(T) = 2 ζ(6) Σ_ρ N_ρ^{-3} max(0, ⌈(T − η_ρ)/Δ⌉),

  summed over reduced primitive pairs.  This file formalises the *exact algebraic and
  orbit-theoretic core* of it, at full strength:

  * `σ(p,q) = (u p + m v q, v p + u q)` is a 2×2 integral matrix of determinant one
    (`sigmaMat_det`), hence an automorphism of ℤ² preserving primitivity
    (`sigma_primitive`);
  * `σ` preserves `N(p,q) = p² − m q²` (`N_sigma`);
  * with `r² = m` and `ε = u + v r`, `σ` sends `p + r q ↦ ε(p + r q)` and
    `p − r q ↦ ε⁻¹(p − r q)` (`sigma_add`, `sigma_sub`);
  * hence `η ↦ η + Δ` in rapidity, `Δ = log ε` (`etaR_sigma`, `etaR_iterate`);
  * `σ` maps the chamber `{q ≥ 1, p > r q}` into itself (`sigma_mem_chamber`);
  * the descent `q ↦ u q − v p` is strictly decreasing (`descent_lt`), so
    **every** chamber pair is `σ^k ρ` for a unique `k ≥ 0` and a unique reduced `ρ`
    (`orbit_exists`, `orbit_unique`, `orbit_decomp`);
  * reduced pairs are characterised by `p/q ≥ u/v` (`reduced_iff`) and satisfy
    `η_ρ ≤ Δ` (`etaR_le_Delta`) and `N_ρ ≥ q²/v²` (`N_ge_of_reduced`);
  * the single-orbit counting
    `#{k ≥ 0 : η_ρ + k Δ < T} = max(0, ⌈(T − η_ρ)/Δ⌉)` (`orbit_count`,
    `orbit_count_eq_max`);
  * `σ`-invariant weights are constant on orbits, so summing over an orbit costs
    nothing (`weight_sigma_iterate`, `sum_over_orbits`, `sum_single_orbit`,
    `orbit_contribution`), and over a *finite* set `R` of reduced pairs the exact
    identity holds in the paper's shape (`chamber_sum_below`,
    `chamber_set_below`);
  * the counting behind the paper's `Σ_ρ N_ρ^{-3} ≤ v ζ(5/2)`: at most `v √n` reduced
    pairs of norm `n` (`ncard_reducedNorm`, `ncard_reducedNorm_le`);
  * the datum is non-vacuous: `sqrt2Data` is `r = √2`, `ε = 3 + 2√2`.

  What is **not** here is the analytic and arithmetic content of the printed theorem.
  The paper's `Φ_{√m}(T)` is the sum of `N^{-3}` over the *infinite* set of chamber
  pairs with `0 < η < T` (`η < T` is `p > (r/tanh T) q`, a full cone), so the printed
  identity needs

  * (i) the definition and convergence of `Φ_{√m}(T) = Σ_{chamber pairs, η<T} N^{-3}`
    — the paper's Lemma A.1 reduces it to one term per denominator `q` with a uniform
    error bound;
  * (ii) absolute convergence of `Σ_ρ N_ρ^{-3}` over the reduced pairs (the paper's
    bound is `Σ_ρ N_ρ^{-3} ≤ v ζ(5/2)`).  The counting half is here
    (`ncard_reducedNorm`: at most `v √n` reduced pairs of norm `n`); what is missing is
    the passage from that to the convergent series, i.e. the `n^{-5/2}` comparison and
    the `tsum` fibration over `N`;
  * (iii) the two factors in the display: `ζ(6)` from the ray multiplicity (the
    multiples `m(p,q)` of a primitive pair contribute `m^{-6}`) and `2` from the two
    signs of `n₀`; and the fact that reduced representatives of primitive pairs are
    primitive (`orbit_exists_prim`).

  Given (i)–(iii) the passage from the orbit law to the display is exactly the
  finite bookkeeping proved here: `chamber_sum_below` is the display with the outer sum
  restricted to a finite set of orbits (each contributing
  `#{k : η_ρ + kΔ < T} · N_ρ^{-3}`), and `chamber_set_below` identifies the chamber
  points counted there.
-/
import Mathlib

namespace Thm134

/-- The Pell data of Theorem 13.4: `r = √m` (`hr`, `hr1`), and `ε = u + v√m` a
solution of `u² − m v² = 1` with `u, v ≥ 1`.  When `m` is a nonsquare and `ε` is the
*least* solution this is the paper's setting; the theorems below use only these
hypotheses. -/
structure PellData where
  m : ℕ
  u : ℤ
  v : ℤ
  r : ℝ
  hm : 1 ≤ m
  hr : r ^ 2 = (m : ℝ)
  hr1 : 1 < r
  hu : u ^ 2 - (m : ℤ) * v ^ 2 = 1
  hu1 : 1 ≤ u
  hv1 : 1 ≤ v

/-- A pair is primitive when its coordinates are coprime (Bézout form). -/
def Primitive (x : ℤ × ℤ) : Prop := ∃ a b : ℤ, a * x.1 + b * x.2 = 1

namespace PellData

variable (D : PellData)

/-! ### 1. The integral part: `σ ∈ SL₂(ℤ)`, `N` preserved, primitivity preserved -/

/-- `N(p,q) = p² − m q²`. -/
def N (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - (D.m : ℤ) * x.2 ^ 2

/-- `σ(p,q) = (u p + m v q, v p + u q)`. -/
def sigma (x : ℤ × ℤ) : ℤ × ℤ :=
  (D.u * x.1 + (D.m : ℤ) * D.v * x.2, D.v * x.1 + D.u * x.2)

/-- `σ⁻¹(p,q) = (u p − m v q, u q − v p)`. -/
def sigmaInv (x : ℤ × ℤ) : ℤ × ℤ :=
  (D.u * x.1 - (D.m : ℤ) * D.v * x.2, D.u * x.2 - D.v * x.1)

/-- The matrix of `σ`. -/
def sigmaMat : Matrix (Fin 2) (Fin 2) ℤ := !![D.u, (D.m : ℤ) * D.v; D.v, D.u]

/-- **`σ ∈ SL₂(ℤ)`**: the matrix of `σ` has determinant one. -/
theorem sigmaMat_det : D.sigmaMat.det = 1 := by
  rw [sigmaMat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  nlinarith [D.hu]

theorem sigmaInv_sigma (x : ℤ × ℤ) : D.sigmaInv (D.sigma x) = x := by
  have key1 : D.u * (D.u * x.1 + (D.m : ℤ) * D.v * x.2)
      - (D.m : ℤ) * D.v * (D.v * x.1 + D.u * x.2)
      = (D.u ^ 2 - (D.m : ℤ) * D.v ^ 2) * x.1 := by ring
  have key2 : D.u * (D.v * x.1 + D.u * x.2)
      - D.v * (D.u * x.1 + (D.m : ℤ) * D.v * x.2)
      = (D.u ^ 2 - (D.m : ℤ) * D.v ^ 2) * x.2 := by ring
  ext
  · simp only [sigmaInv, sigma, key1, D.hu, one_mul]
  · simp only [sigmaInv, sigma, key2, D.hu, one_mul]

theorem sigma_sigmaInv (x : ℤ × ℤ) : D.sigma (D.sigmaInv x) = x := by
  have key1 : D.u * (D.u * x.1 - (D.m : ℤ) * D.v * x.2)
      + (D.m : ℤ) * D.v * (D.u * x.2 - D.v * x.1)
      = (D.u ^ 2 - (D.m : ℤ) * D.v ^ 2) * x.1 := by ring
  have key2 : D.v * (D.u * x.1 - (D.m : ℤ) * D.v * x.2)
      + D.u * (D.u * x.2 - D.v * x.1)
      = (D.u ^ 2 - (D.m : ℤ) * D.v ^ 2) * x.2 := by ring
  ext
  · simp only [sigma, sigmaInv, key1, D.hu, one_mul]
  · simp only [sigma, sigmaInv, key2, D.hu, one_mul]

theorem sigma_injective : Function.Injective D.sigma := fun a b h => by
  have := congrArg D.sigmaInv h
  simpa only [D.sigmaInv_sigma] using this

theorem sigmaInv_injective : Function.Injective D.sigmaInv := fun a b h => by
  have := congrArg D.sigma h
  simpa only [D.sigma_sigmaInv] using this

/-- `σ` preserves the form `N`. -/
theorem N_sigma (x : ℤ × ℤ) : D.N (D.sigma x) = D.N x := by
  have key : (D.u * x.1 + (D.m : ℤ) * D.v * x.2) ^ 2
        - (D.m : ℤ) * (D.v * x.1 + D.u * x.2) ^ 2
      = (D.u ^ 2 - (D.m : ℤ) * D.v ^ 2) * (x.1 ^ 2 - (D.m : ℤ) * x.2 ^ 2) := by ring
  simp only [N, sigma]
  rw [key, D.hu, one_mul]

theorem N_sigmaInv (x : ℤ × ℤ) : D.N (D.sigmaInv x) = D.N x := by
  have key : (D.u * x.1 - (D.m : ℤ) * D.v * x.2) ^ 2
        - (D.m : ℤ) * (D.u * x.2 - D.v * x.1) ^ 2
      = (D.u ^ 2 - (D.m : ℤ) * D.v ^ 2) * (x.1 ^ 2 - (D.m : ℤ) * x.2 ^ 2) := by ring
  simp only [N, sigmaInv]
  rw [key, D.hu, one_mul]

theorem N_sigma_iterate (k : ℕ) (x : ℤ × ℤ) : D.N ((D.sigma^[k]) x) = D.N x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', D.N_sigma, ih]

/-- `σ`, being unimodular, preserves primitivity. -/
theorem sigma_primitive {x : ℤ × ℤ} (h : Primitive x) : Primitive (D.sigma x) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a * D.u - b * D.v, b * D.u - a * ((D.m : ℤ) * D.v), ?_⟩
  have key : (a * D.u - b * D.v) * (D.sigma x).1
        + (b * D.u - a * ((D.m : ℤ) * D.v)) * (D.sigma x).2
      = (D.u ^ 2 - (D.m : ℤ) * D.v ^ 2) * (a * x.1 + b * x.2) := by
    simp only [sigma]; ring
  rw [key, D.hu, hab, mul_one]

theorem sigmaInv_primitive {x : ℤ × ℤ} (h : Primitive x) : Primitive (D.sigmaInv x) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a * D.u + b * D.v, b * D.u + a * ((D.m : ℤ) * D.v), ?_⟩
  have key : (a * D.u + b * D.v) * (D.sigmaInv x).1
        + (b * D.u + a * ((D.m : ℤ) * D.v)) * (D.sigmaInv x).2
      = (D.u ^ 2 - (D.m : ℤ) * D.v ^ 2) * (a * x.1 + b * x.2) := by
    simp only [sigmaInv]; ring
  rw [key, D.hu, hab, mul_one]

theorem sigma_iterate_primitive (k : ℕ) {x : ℤ × ℤ} (h : Primitive x) :
    Primitive ((D.sigma^[k]) x) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact D.sigma_primitive ih

end PellData

end Thm134

namespace Thm134

namespace PellData

variable (D : PellData)

/-! ### 2. The real embedding: `ε = u + v r`, `Δ = log ε`, multiplicativity -/

/-- `ε = u + v r`. -/
noncomputable def eps : ℝ := (D.u : ℝ) + (D.v : ℝ) * D.r

/-- `Δ = log ε`, the rapidity shift. -/
noncomputable def Delta : ℝ := Real.log D.eps

theorem hu_real : (D.u : ℝ) ^ 2 - (D.m : ℝ) * (D.v : ℝ) ^ 2 = 1 := by
  exact_mod_cast D.hu

theorem u_pos : 0 < (D.u : ℝ) := by
  have : (1 : ℤ) ≤ D.u := D.hu1
  exact_mod_cast this

theorem v_pos : 0 < (D.v : ℝ) := by
  have : (1 : ℤ) ≤ D.v := D.hv1
  exact_mod_cast this

theorem r_pos : 0 < D.r := by linarith [D.hr1]

theorem sq_vr : ((D.v : ℝ) * D.r) ^ 2 = (D.m : ℝ) * (D.v : ℝ) ^ 2 := by
  rw [mul_pow, D.hr, mul_comm]

/-- `v r < u`: the fundamental inequality behind the descent. -/
theorem vr_lt_u : (D.v : ℝ) * D.r < D.u := by
  have hsq : ((D.v : ℝ) * D.r) ^ 2 < (D.u : ℝ) ^ 2 := by
    rw [D.sq_vr]; nlinarith [D.hu_real]
  have := abs_lt_of_sq_lt_sq hsq (le_of_lt D.u_pos)
  linarith [le_abs_self ((D.v : ℝ) * D.r)]

theorem eps_pos : 0 < D.eps := by
  have := D.u_pos; have := mul_pos D.v_pos D.r_pos
  unfold eps; linarith

theorem one_lt_eps : 1 < D.eps := by
  have hu : (1 : ℝ) ≤ D.u := by
    have : (1 : ℤ) ≤ D.u := D.hu1
    exact_mod_cast this
  have hv : (1 : ℝ) ≤ D.v := by
    have : (1 : ℤ) ≤ D.v := D.hv1
    exact_mod_cast this
  have hvr : 1 < (D.v : ℝ) * D.r := by nlinarith [D.r_pos, D.hr1]
  unfold eps; linarith

theorem Delta_pos : 0 < D.Delta := Real.log_pos D.one_lt_eps

/-- `ε · (u − v r) = 1`: the conjugate `u − v r` is `ε⁻¹`. -/
theorem eps_mul_conj : D.eps * ((D.u : ℝ) - (D.v : ℝ) * D.r) = 1 := by
  have h : D.eps * ((D.u : ℝ) - (D.v : ℝ) * D.r)
      = (D.u : ℝ) ^ 2 - ((D.v : ℝ) * D.r) ^ 2 := by unfold eps; ring
  rw [h, D.sq_vr, D.hu_real]

theorem conj_eq_inv : (D.u : ℝ) - (D.v : ℝ) * D.r = D.eps⁻¹ :=
  eq_inv_of_mul_eq_one_right D.eps_mul_conj

theorem conj_pos : 0 < (D.u : ℝ) - (D.v : ℝ) * D.r := by
  rw [D.conj_eq_inv]
  exact inv_pos.2 D.eps_pos

/-- `σ` multiplies `p + r q` by `ε`. -/
theorem sigma_add (x : ℤ × ℤ) :
    ((D.sigma x).1 : ℝ) + D.r * ((D.sigma x).2 : ℝ)
      = D.eps * ((x.1 : ℝ) + D.r * (x.2 : ℝ)) := by
  simp only [sigma, eps]
  push_cast
  linear_combination (-(D.v : ℝ) * (x.2 : ℝ)) * D.hr

/-- `σ` multiplies `p − r q` by `ε⁻¹`. -/
theorem sigma_sub (x : ℤ × ℤ) :
    ((D.sigma x).1 : ℝ) - D.r * ((D.sigma x).2 : ℝ)
      = ((D.u : ℝ) - (D.v : ℝ) * D.r) * ((x.1 : ℝ) - D.r * (x.2 : ℝ)) := by
  simp only [sigma]
  push_cast
  linear_combination (-(D.v : ℝ) * (x.2 : ℝ)) * D.hr

/-- `σ⁻¹` multiplies `p + r q` by `ε⁻¹`. -/
theorem sigmaInv_add (x : ℤ × ℤ) :
    ((D.sigmaInv x).1 : ℝ) + D.r * ((D.sigmaInv x).2 : ℝ)
      = ((D.u : ℝ) - (D.v : ℝ) * D.r) * ((x.1 : ℝ) + D.r * (x.2 : ℝ)) := by
  simp only [sigmaInv]
  push_cast
  linear_combination ((D.v : ℝ) * (x.2 : ℝ)) * D.hr

/-- `σ⁻¹` multiplies `p − r q` by `ε`. -/
theorem sigmaInv_sub (x : ℤ × ℤ) :
    ((D.sigmaInv x).1 : ℝ) - D.r * ((D.sigmaInv x).2 : ℝ)
      = D.eps * ((x.1 : ℝ) - D.r * (x.2 : ℝ)) := by
  simp only [sigmaInv, eps]
  push_cast
  linear_combination ((D.v : ℝ) * (x.2 : ℝ)) * D.hr

/-- `N` is the product `(p + r q)(p − r q)`. -/
theorem N_eq_mul (x : ℤ × ℤ) :
    (D.N x : ℝ) = ((x.1 : ℝ) + D.r * (x.2 : ℝ)) * ((x.1 : ℝ) - D.r * (x.2 : ℝ)) := by
  simp only [N]
  push_cast
  linear_combination ((x.2 : ℝ) ^ 2) * D.hr

end PellData

end Thm134

namespace Thm134

namespace PellData

variable (D : PellData)

/-! ### 3. The chamber, the rapidity, and the shift `η ↦ η + Δ` -/

/-- The chamber `{q ≥ 1, p > r q}`. -/
def Chamber : Set (ℤ × ℤ) := {x | 1 ≤ x.2 ∧ D.r * (x.2 : ℝ) < (x.1 : ℝ)}

/-- `ρ` is reduced when it lies in the chamber and `σ⁻¹ρ` does not. -/
def Reduced (x : ℤ × ℤ) : Prop := x ∈ D.Chamber ∧ D.sigmaInv x ∉ D.Chamber

/-- The rapidity `η(p,q) = artanh(r q / p)`. -/
noncomputable def etaR (x : ℤ × ℤ) : ℝ := Real.artanh (D.r * (x.2 : ℝ) / (x.1 : ℝ))

theorem chamber_q {x : ℤ × ℤ} (hx : x ∈ D.Chamber) : 1 ≤ x.2 := hx.1

theorem chamber_q_real {x : ℤ × ℤ} (hx : x ∈ D.Chamber) : (1 : ℝ) ≤ (x.2 : ℝ) := by
  have := D.chamber_q hx
  exact_mod_cast this

theorem chamber_rq_nonneg {x : ℤ × ℤ} (hx : x ∈ D.Chamber) : 0 ≤ D.r * (x.2 : ℝ) := by
  have hq := D.chamber_q_real hx
  have hr := D.r_pos
  nlinarith

theorem chamber_p_pos {x : ℤ × ℤ} (hx : x ∈ D.Chamber) : 0 < (x.1 : ℝ) := by
  have h1 := D.chamber_rq_nonneg hx
  have h2 := hx.2
  linarith

theorem chamber_p_ge_one {x : ℤ × ℤ} (hx : x ∈ D.Chamber) : 1 ≤ x.1 := by
  have h : (0 : ℤ) < x.1 := by
    have := D.chamber_p_pos hx
    exact_mod_cast this
  omega

theorem chamber_sub_pos {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    0 < (x.1 : ℝ) - D.r * (x.2 : ℝ) := by linarith [hx.2]

theorem chamber_sum_pos {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    0 < (x.1 : ℝ) + D.r * (x.2 : ℝ) := by
  have h1 := D.chamber_p_pos hx
  have h2 := D.chamber_rq_nonneg hx
  linarith

theorem chamber_ratio_nonneg {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    0 ≤ D.r * (x.2 : ℝ) / (x.1 : ℝ) :=
  div_nonneg (D.chamber_rq_nonneg hx) (le_of_lt (D.chamber_p_pos hx))

theorem chamber_ratio_lt_one {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    D.r * (x.2 : ℝ) / (x.1 : ℝ) < 1 := by
  rw [div_lt_one (D.chamber_p_pos hx)]
  exact hx.2

theorem chamber_ratio_mem {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    D.r * (x.2 : ℝ) / (x.1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [D.chamber_ratio_nonneg hx], le_of_lt (D.chamber_ratio_lt_one hx)⟩

/-- The norm of a chamber pair is positive. -/
theorem chamber_N_pos {x : ℤ × ℤ} (hx : x ∈ D.Chamber) : 0 < D.N x := by
  have h := D.N_eq_mul x
  have hpos : 0 < ((x.1 : ℝ) + D.r * (x.2 : ℝ)) * ((x.1 : ℝ) - D.r * (x.2 : ℝ)) :=
    mul_pos (D.chamber_sum_pos hx) (D.chamber_sub_pos hx)
  have : (0 : ℝ) < (D.N x : ℝ) := by rw [h]; exact hpos
  exact_mod_cast this

/-- The rapidity as a logarithm of the ratio `(p + r q)/(p − r q)`. -/
theorem etaR_eq_log {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    D.etaR x = Real.log (((x.1 : ℝ) + D.r * (x.2 : ℝ)) / ((x.1 : ℝ) - D.r * (x.2 : ℝ))) / 2 := by
  unfold etaR
  rw [Real.artanh_eq_half_log (D.chamber_ratio_mem hx), one_div_mul_eq_div]
  congr 1
  have hp : (x.1 : ℝ) ≠ 0 := ne_of_gt (D.chamber_p_pos hx)
  field_simp

/-- **`σ` maps the chamber into itself.** -/
theorem sigma_mem_chamber {x : ℤ × ℤ} (hx : x ∈ D.Chamber) : D.sigma x ∈ D.Chamber := by
  constructor
  · show (1 : ℤ) ≤ D.v * x.1 + D.u * x.2
    have h1 : (1 : ℤ) ≤ D.v * x.1 := by nlinarith [D.hv1, D.chamber_p_ge_one hx]
    have h2 : (1 : ℤ) ≤ D.u * x.2 := by nlinarith [D.hu1, D.chamber_q hx]
    linarith
  · have h := D.sigma_sub x
    have h2 : 0 < ((D.u : ℝ) - (D.v : ℝ) * D.r) * ((x.1 : ℝ) - D.r * (x.2 : ℝ)) :=
      mul_pos D.conj_pos (D.chamber_sub_pos hx)
    linarith

theorem sigma_iterate_mem_chamber (k : ℕ) {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    (D.sigma^[k]) x ∈ D.Chamber := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact D.sigma_mem_chamber ih

/-- **The rapidity shifts by exactly `Δ = log ε` under `σ`.** -/
theorem etaR_sigma {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    D.etaR (D.sigma x) = D.etaR x + D.Delta := by
  have hxc := D.sigma_mem_chamber hx
  rw [D.etaR_eq_log hxc, D.etaR_eq_log hx, show D.Delta = Real.log D.eps from rfl]
  have h1 := D.sigma_add x
  have h2 := D.sigma_sub x
  have hA : (0 : ℝ) < (x.1 : ℝ) + D.r * (x.2 : ℝ) := D.chamber_sum_pos hx
  have hB : (0 : ℝ) < (x.1 : ℝ) - D.r * (x.2 : ℝ) := D.chamber_sub_pos hx
  have he : (0 : ℝ) < D.eps := D.eps_pos
  have key : (((D.sigma x).1 : ℝ) + D.r * ((D.sigma x).2 : ℝ))
        / (((D.sigma x).1 : ℝ) - D.r * ((D.sigma x).2 : ℝ))
      = D.eps ^ 2 * (((x.1 : ℝ) + D.r * (x.2 : ℝ))
          / ((x.1 : ℝ) - D.r * (x.2 : ℝ))) := by
    rw [h1, h2, D.conj_eq_inv]
    have hEn : D.eps ≠ 0 := ne_of_gt he
    have hAn : (x.1 : ℝ) + D.r * (x.2 : ℝ) ≠ 0 := ne_of_gt hA
    have hBn : (x.1 : ℝ) - D.r * (x.2 : ℝ) ≠ 0 := ne_of_gt hB
    have hinv : D.eps⁻¹ ≠ 0 := inv_ne_zero hEn
    field_simp
  rw [key, Real.log_mul (by positivity) (ne_of_gt (div_pos hA hB)), Real.log_pow]
  push_cast
  ring

/-- **Iterated shift**: `η(σ^k x) = η(x) + k Δ`. -/
theorem etaR_iterate (k : ℕ) {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    D.etaR ((D.sigma^[k]) x) = D.etaR x + k * D.Delta := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', D.etaR_sigma (D.sigma_iterate_mem_chamber k hx), ih]
    push_cast
    ring

/-- **The descent**: `q ↦ u q − v p` strictly decreases along a chamber pair. -/
theorem descent_lt {x : ℤ × ℤ} (hx : x ∈ D.Chamber) : (D.sigmaInv x).2 < x.2 := by
  have hq : (1 : ℝ) ≤ (x.2 : ℝ) := D.chamber_q_real hx
  have hqpos : (0 : ℝ) < (x.2 : ℝ) := by linarith
  have hsqu : (2 : ℝ) ≤ (D.u : ℝ) ^ 2 := by
    have hm : (1 : ℝ) ≤ (D.m : ℝ) := by exact_mod_cast D.hm
    have hv : (1 : ℝ) ≤ (D.v : ℝ) := by exact_mod_cast D.hv1
    nlinarith [D.hu_real, hm, hv, sq_nonneg (D.v : ℝ)]
  have hu1 : (1 : ℝ) < (D.u : ℝ) := by nlinarith [D.u_pos, hsqu]
  have hvr_nonneg : (0 : ℝ) ≤ (D.v : ℝ) * D.r := by
    have := D.v_pos; have := D.r_pos; nlinarith
  have hsq2 : ((D.u : ℝ) - 1) ^ 2 < ((D.v : ℝ) * D.r) ^ 2 := by
    rw [D.sq_vr]; nlinarith [D.hu_real, hu1]
  have hu1' : (0 : ℝ) ≤ (D.u : ℝ) - 1 := by linarith
  have hconj : (D.u : ℝ) - 1 < (D.v : ℝ) * D.r := by
    have := abs_lt_of_sq_lt_sq hsq2 hvr_nonneg
    rwa [abs_of_nonneg hu1'] at this
  have hkey : ((D.sigmaInv x).2 : ℝ) - (x.2 : ℝ)
      = ((D.u : ℝ) - 1) * (x.2 : ℝ) - (D.v : ℝ) * (x.1 : ℝ) := by
    simp only [sigmaInv]; push_cast; ring
  have hstep1 : ((D.u : ℝ) - 1) * (x.2 : ℝ) < ((D.v : ℝ) * D.r) * (x.2 : ℝ) :=
    mul_lt_mul_of_pos_right hconj hqpos
  have hstep2 : ((D.v : ℝ) * D.r) * (x.2 : ℝ) < (D.v : ℝ) * (x.1 : ℝ) := by
    nlinarith [hx.2, D.v_pos]
  have : ((D.sigmaInv x).2 : ℝ) < (x.2 : ℝ) := by linarith
  exact_mod_cast this

end PellData

end Thm134

namespace Thm134

namespace PellData

variable (D : PellData)

/-! ### 4. Reduced pairs, and the orbit decomposition of the chamber -/

theorem sigmaInv_fst (x : ℤ × ℤ) :
    (D.sigmaInv x).1 = D.u * x.1 - (D.m : ℤ) * D.v * x.2 := rfl

theorem sigmaInv_snd (x : ℤ × ℤ) : (D.sigmaInv x).2 = D.u * x.2 - D.v * x.1 := rfl

/-- The `p > r q` half of the chamber condition is automatic for `σ⁻¹` of a chamber
pair; only `q ≥ 1` can fail. -/
theorem sigmaInv_mem_chamber_iff {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    D.sigmaInv x ∈ D.Chamber ↔ 1 ≤ D.u * x.2 - D.v * x.1 := by
  constructor
  · intro h
    rw [← D.sigmaInv_snd]
    exact h.1
  · intro h
    refine ⟨?_, ?_⟩
    · rw [D.sigmaInv_snd]; exact h
    · have hsub := D.sigmaInv_sub x
      have hp := D.chamber_sub_pos hx
      have he := D.eps_pos
      have hpos : 0 < ((D.sigmaInv x).1 : ℝ) - D.r * ((D.sigmaInv x).2 : ℝ) := by
        rw [hsub]; exact mul_pos he hp
      linarith

/-- **Reduced pairs are exactly those with `p/q ≥ u/v`** (the paper's characterisation). -/
theorem reduced_iff {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    D.Reduced x ↔ D.u * x.2 ≤ D.v * x.1 := by
  unfold Reduced
  rw [and_iff_right hx, D.sigmaInv_mem_chamber_iff hx]
  omega

theorem reduced_or_step {x : ℤ × ℤ} (hx : x ∈ D.Chamber) :
    D.Reduced x ∨ D.sigmaInv x ∈ D.Chamber := by
  by_cases h : D.sigmaInv x ∈ D.Chamber
  · exact Or.inr h
  · exact Or.inl ⟨hx, h⟩

/-- **Existence of the orbit representative**: iterating the descent `σ⁻¹` reaches a
reduced pair.  (Strong induction on the second coordinate, which `descent_lt` decreases.) -/
theorem orbit_exists (x : ℤ × ℤ) (hx : x ∈ D.Chamber) :
    ∃ (k : ℕ) (ρ : ℤ × ℤ), D.Reduced ρ ∧ (D.sigma^[k]) ρ = x := by
  have key : ∀ n : ℕ, ∀ x : ℤ × ℤ, x ∈ D.Chamber → x.2.toNat = n →
      ∃ (k : ℕ) (ρ : ℤ × ℤ), D.Reduced ρ ∧ (D.sigma^[k]) ρ = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hxn
      rcases D.reduced_or_step hx with hred | hstep
      · exact ⟨0, x, hred, by simp⟩
      · have hlt := D.descent_lt hx
        have hq := D.chamber_q hx
        have hqpos : (0 : ℤ) < x.2 := by omega
        have hlt' : (D.sigmaInv x).2.toNat < n := by
          rw [← hxn]
          omega
        obtain ⟨k, ρ, hρ, hk⟩ := ih _ hlt' (D.sigmaInv x) hstep rfl
        refine ⟨k + 1, ρ, hρ, ?_⟩
        rw [Function.iterate_succ_apply', hk, D.sigma_sigmaInv]
  exact key x.2.toNat x hx rfl

/-- **Uniqueness of the orbit representative.** -/
theorem orbit_unique {ρ ρ' : ℤ × ℤ} (hρ : D.Reduced ρ) (hρ' : D.Reduced ρ')
    {k k' : ℕ} (h : (D.sigma^[k]) ρ = (D.sigma^[k']) ρ') : k = k' ∧ ρ = ρ' := by
  rcases le_total k k' with hle | hle
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hinj : Function.Injective (D.sigma^[k]) := D.sigma_injective.iterate k
    have hρeq : ρ = (D.sigma^[j]) ρ' := by
      apply hinj
      rw [h, Function.iterate_add_apply]
    rcases j with _ | j
    · exact ⟨rfl, by simpa using hρeq⟩
    · exfalso
      have hmem : (D.sigma^[j]) ρ' ∈ D.Chamber := D.sigma_iterate_mem_chamber j hρ'.1
      have : D.sigmaInv ρ ∈ D.Chamber := by
        rw [hρeq, Function.iterate_succ_apply', D.sigmaInv_sigma]
        exact hmem
      exact hρ.2 this
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hinj : Function.Injective (D.sigma^[k']) := D.sigma_injective.iterate k'
    have hρeq : ρ' = (D.sigma^[j]) ρ := by
      apply hinj
      rw [← h, Function.iterate_add_apply]
    rcases j with _ | j
    · exact ⟨rfl, by simpa using hρeq.symm⟩
    · exfalso
      have hmem : (D.sigma^[j]) ρ ∈ D.Chamber := D.sigma_iterate_mem_chamber j hρ.1
      have : D.sigmaInv ρ' ∈ D.Chamber := by
        rw [hρeq, Function.iterate_succ_apply', D.sigmaInv_sigma]
        exact hmem
      exact hρ'.2 this

/-- **Every chamber pair is `σ^k ρ` for a unique `k ≥ 0` and a unique reduced `ρ`.** -/
theorem orbit_decomp (x : ℤ × ℤ) (hx : x ∈ D.Chamber) :
    ∃! p : ℕ × (ℤ × ℤ), D.Reduced p.2 ∧ (D.sigma^[p.1]) p.2 = x := by
  obtain ⟨k, ρ, hρ, hk⟩ := D.orbit_exists x hx
  refine ⟨(k, ρ), ⟨hρ, hk⟩, ?_⟩
  rintro ⟨k', ρ'⟩ ⟨hρ', hk'⟩
  have h : (D.sigma^[k]) ρ = (D.sigma^[k']) ρ' := by rw [hk, hk']
  obtain ⟨rfl, rfl⟩ := D.orbit_unique hρ hρ' h
  rfl

/-- **The chamber is in bijection with `ℕ × {reduced pairs}`**, via `(k, ρ) ↦ σ^k ρ`:
this is the paper's `𝒞 = ⨆_{k ≥ 0} σ^k(𝒟)`. -/
theorem orbit_bijection :
    Set.BijOn (fun p : ℕ × (ℤ × ℤ) => (D.sigma^[p.1]) p.2)
      {p : ℕ × (ℤ × ℤ) | D.Reduced p.2} D.Chamber := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, ρ⟩ hρ
    have hρ' : D.Reduced ρ := hρ
    exact D.sigma_iterate_mem_chamber k hρ'.1
  · rintro ⟨k, ρ⟩ hρ ⟨k', ρ'⟩ hρ' h
    exact Prod.ext (D.orbit_unique hρ hρ' h).1 (D.orbit_unique hρ hρ' h).2
  · rintro x hx
    obtain ⟨k, ρ, hρ, hk⟩ := D.orbit_exists x hx
    exact ⟨(k, ρ), hρ, hk⟩

/-! ### 5. The single-orbit counting -/

/-- **Single-orbit count**: the number of `k ≥ 0` with `η_ρ + k Δ < T` is
`max(0, ⌈(T − η_ρ)/Δ⌉)`.  First, the pointwise characterisation by an initial segment. -/
theorem orbit_count_iff (hΔ : 0 < D.Delta) (T : ℝ) (ρ : ℤ × ℤ) (k : ℕ) :
    D.etaR ρ + k * D.Delta < T ↔ k < ⌈(T - D.etaR ρ) / D.Delta⌉₊ := by
  rw [Nat.lt_ceil, lt_div_iff₀ hΔ]
  constructor <;> intro h <;> linarith

theorem orbit_count_set (hΔ : 0 < D.Delta) (T : ℝ) (ρ : ℤ × ℤ) :
    {k : ℕ | D.etaR ρ + k * D.Delta < T}
      = (Finset.range ⌈(T - D.etaR ρ) / D.Delta⌉₊ : Set ℕ) := by
  ext k
  rw [Finset.mem_coe, Finset.mem_range]
  exact D.orbit_count_iff hΔ T ρ k

/-- **The single-orbit counting formula** `#{k ≥ 0 : η_ρ + kΔ < T} = ⌈(T − η_ρ)/Δ⌉₊`. -/
theorem orbit_count (hΔ : 0 < D.Delta) (T : ℝ) (ρ : ℤ × ℤ) :
    {k : ℕ | D.etaR ρ + k * D.Delta < T}.ncard = ⌈(T - D.etaR ρ) / D.Delta⌉₊ := by
  rw [D.orbit_count_set hΔ T ρ, Set.ncard_coe_finset, Finset.card_range]

/-- **The counting formula in the paper's exact form**:
`#{k ≥ 0 : η_ρ + kΔ < T} = max(0, ⌈(T − η_ρ)/Δ⌉)`. -/
theorem orbit_count_eq_max (hΔ : 0 < D.Delta) (T : ℝ) (ρ : ℤ × ℤ) :
    ({k : ℕ | D.etaR ρ + k * D.Delta < T}.ncard : ℤ)
      = max 0 ⌈(T - D.etaR ρ) / D.Delta⌉ := by
  rw [D.orbit_count hΔ T ρ]
  show ((⌈(T - D.etaR ρ) / D.Delta⌉.toNat : ℕ) : ℤ) = max 0 ⌈(T - D.etaR ρ) / D.Delta⌉
  omega

end PellData

end Thm134

namespace Thm134

namespace PellData

variable (D : PellData)

/-- **The orbit representative of a primitive chamber pair is primitive**: the printed
theorem sums over *reduced primitive* pairs. -/
theorem orbit_exists_prim (x : ℤ × ℤ) (hx : x ∈ D.Chamber) (hprim : Primitive x) :
    ∃ (k : ℕ) (ρ : ℤ × ℤ), D.Reduced ρ ∧ Primitive ρ ∧ (D.sigma^[k]) ρ = x := by
  have key : ∀ n : ℕ, ∀ x : ℤ × ℤ, x ∈ D.Chamber → Primitive x → x.2.toNat = n →
      ∃ (k : ℕ) (ρ : ℤ × ℤ), D.Reduced ρ ∧ Primitive ρ ∧ (D.sigma^[k]) ρ = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hprim hxn
      rcases D.reduced_or_step hx with hred | hstep
      · exact ⟨0, x, hred, hprim, by simp⟩
      · have hlt := D.descent_lt hx
        have hq := D.chamber_q hx
        have hqpos : (0 : ℤ) < x.2 := by omega
        have hlt' : (D.sigmaInv x).2.toNat < n := by
          rw [← hxn]
          omega
        obtain ⟨k, ρ, hρ, hρp, hk⟩ :=
          ih _ hlt' (D.sigmaInv x) hstep (D.sigmaInv_primitive hprim) rfl
        refine ⟨k + 1, ρ, hρ, hρp, ?_⟩
        rw [Function.iterate_succ_apply', hk, D.sigma_sigmaInv]
  exact key x.2.toNat x hx hprim rfl

/-! ### 6. Two quantitative facts about reduced pairs used in the paper -/

/-- **A reduced pair has `p/q ≥ u/v`, hence `N_ρ ≥ q²/v²`.** -/
theorem N_ge_of_reduced {x : ℤ × ℤ} (hred : D.Reduced x) :
    (x.2 : ℝ) ^ 2 / (D.v : ℝ) ^ 2 ≤ (D.N x : ℝ) := by
  have hx := hred.1
  have huq : (D.u : ℝ) * (x.2 : ℝ) ≤ (D.v : ℝ) * (x.1 : ℝ) := by
    have := (D.reduced_iff hx).1 hred
    exact_mod_cast this
  have h1 : (0 : ℝ) ≤ (D.u : ℝ) * (x.2 : ℝ) :=
    mul_nonneg (le_of_lt D.u_pos) (by have := D.chamber_q_real hx; linarith)
  have h2 : (0 : ℝ) ≤ (D.v : ℝ) * (x.1 : ℝ) :=
    mul_nonneg (le_of_lt D.v_pos) (le_of_lt (D.chamber_p_pos hx))
  have hsq : ((D.u : ℝ) * (x.2 : ℝ)) ^ 2 ≤ ((D.v : ℝ) * (x.1 : ℝ)) ^ 2 := by
    nlinarith
  have hvN : (D.v : ℝ) ^ 2 * (D.N x : ℝ)
      = ((D.v : ℝ) * (x.1 : ℝ)) ^ 2 - (D.m : ℝ) * ((D.v : ℝ) * (x.2 : ℝ)) ^ 2 := by
    simp only [N]; push_cast; ring
  have hq2 : (x.2 : ℝ) ^ 2 ≤ (D.v : ℝ) ^ 2 * (D.N x : ℝ) := by
    rw [hvN]
    nlinarith [hsq, D.hu_real]
  rw [div_le_iff₀ (pow_pos D.v_pos 2)]
  nlinarith [hq2]

/-- **A reduced pair has `η_ρ ≤ Δ`**: its rapidity is at most one unit step. -/
theorem etaR_le_Delta {x : ℤ × ℤ} (hred : D.Reduced x) : D.etaR x ≤ D.Delta := by
  have hx := hred.1
  have huq : (D.u : ℝ) * (x.2 : ℝ) ≤ (D.v : ℝ) * (x.1 : ℝ) := by
    have := (D.reduced_iff hx).1 hred
    exact_mod_cast this
  have hp := D.chamber_p_pos hx
  have hu := D.u_pos
  have hle : D.r * (x.2 : ℝ) / (x.1 : ℝ) ≤ D.r * (D.v : ℝ) / (D.u : ℝ) := by
    rw [div_le_div_iff₀ hp hu]
    nlinarith [huq, D.r_pos]
  have hmem1 : D.r * (x.2 : ℝ) / (x.1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by have := D.chamber_ratio_nonneg hx; linarith, D.chamber_ratio_lt_one hx⟩
  have hmem2 : D.r * (D.v : ℝ) / (D.u : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ D.r * (D.v : ℝ) / (D.u : ℝ) :=
        div_nonneg (by have := D.v_pos; have := D.r_pos; positivity) (le_of_lt hu)
      linarith
    · rw [div_lt_one hu]; nlinarith [D.vr_lt_u]
  have hmain : Real.artanh (D.r * (x.2 : ℝ) / (x.1 : ℝ))
      ≤ Real.artanh (D.r * (D.v : ℝ) / (D.u : ℝ)) :=
    (Real.artanh_le_artanh_iff hmem1 hmem2).2 hle
  have htanh : Real.tanh D.Delta = D.r * (D.v : ℝ) / (D.u : ℝ) := by
    rw [show D.Delta = Real.log D.eps from rfl, Real.tanh_eq, Real.exp_log D.eps_pos, Real.exp_neg,
      Real.exp_log D.eps_pos, ← D.conj_eq_inv]
    unfold eps
    have hu' : (D.u : ℝ) ≠ 0 := ne_of_gt D.u_pos
    field_simp
    linear_combination (D.v * D.r) * mul_inv_cancel₀ hu'
  have hval : Real.artanh (D.r * (D.v : ℝ) / (D.u : ℝ)) = D.Delta := by
    rw [← htanh, Real.artanh_tanh]
  rw [hval] at hmain
  exact hmain

/-! ### 7. Non-vacuity: the datum for `r = √2`, `ε = 3 + 2√2` -/

/-- The data of Theorem 13.4 for `r = √2` and `ε = 3 + 2√2` (the least solution of
`u² − 2v² = 1`).  This exhibits a `PellData`, so the theory above is not vacuous. -/
noncomputable def sqrt2Data : PellData where
  m := 2
  u := 3
  v := 2
  r := Real.sqrt 2
  hm := by norm_num
  hr := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  hr1 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  hu := by norm_num
  hu1 := by norm_num
  hv1 := by norm_num

theorem sqrt2Data_m : sqrt2Data.m = 2 := rfl
theorem sqrt2Data_eps : sqrt2Data.eps = 3 + 2 * Real.sqrt 2 := by
  simp only [eps, sqrt2Data]; norm_num
theorem sqrt2Data_Delta_pos : 0 < sqrt2Data.Delta := sqrt2Data.Delta_pos

end PellData

/-! ### 8. The capstone: the orbit-theoretic and counting core of Theorem 13.4 -/

/-- **Theorem 13.4 (`thm:exact`), orbit-theoretic and counting core.**

For `r = √m` and `ε = u + v√m` a unit of `ℤ[√m]` with `u, v ≥ 1`:

* `σ(p,q) = (up + mvq, vp + uq)` is unimodular and preserves `N(p,q) = p² − mq²`;
* `σ` multiplies `p + rq` by `ε`, `p − rq` by `ε⁻¹`, hence shifts `η` by `Δ = log ε`;
* `σ` preserves the chamber `{q ≥ 1, p > rq}`, and the chamber is in bijection with
  `ℕ × {reduced pairs}` via `(k, ρ) ↦ σ^k ρ`;
* a reduced pair satisfies `p/q ≥ u/v`;
* the number of `k ≥ 0` with `η_ρ + kΔ < T` is `max(0, ⌈(T − η_ρ)/Δ⌉)`. -/
theorem thm_13_4_core (D : PellData) :
    (D.sigmaMat.det = 1) ∧
    (∀ x : ℤ × ℤ, D.N (D.sigma x) = D.N x) ∧
    (∀ x : ℤ × ℤ,
      ((D.sigma x).1 : ℝ) + D.r * ((D.sigma x).2 : ℝ) = D.eps * ((x.1 : ℝ) + D.r * (x.2 : ℝ))) ∧
    (∀ x : ℤ × ℤ,
      ((D.sigma x).1 : ℝ) - D.r * ((D.sigma x).2 : ℝ)
        = D.eps⁻¹ * ((x.1 : ℝ) - D.r * (x.2 : ℝ))) ∧
    (∀ x ∈ D.Chamber, D.etaR (D.sigma x) = D.etaR x + D.Delta) ∧
    (∀ x ∈ D.Chamber, D.sigma x ∈ D.Chamber) ∧
    Set.BijOn (fun p : ℕ × (ℤ × ℤ) => (D.sigma^[p.1]) p.2)
      {p : ℕ × (ℤ × ℤ) | D.Reduced p.2} D.Chamber ∧
    (∀ x ∈ D.Chamber, D.Reduced x ↔ D.u * x.2 ≤ D.v * x.1) ∧
    (∀ (T : ℝ) (ρ : ℤ × ℤ),
      ({k : ℕ | D.etaR ρ + k * D.Delta < T}.ncard : ℤ) = max 0 ⌈(T - D.etaR ρ) / D.Delta⌉) :=
  ⟨D.sigmaMat_det, D.N_sigma, D.sigma_add, fun x => by rw [D.sigma_sub x, D.conj_eq_inv],
    fun _ hx => D.etaR_sigma hx, fun _ hx => D.sigma_mem_chamber hx, D.orbit_bijection,
    fun _ hx => D.reduced_iff hx, fun T ρ => D.orbit_count_eq_max D.Delta_pos T ρ⟩

end Thm134

/-! ### 9. Summing a `σ`-invariant weight along the orbits (the mechanism of the
printed identity: `N^{-3}` is constant on orbits, so each orbit contributes its
representative's weight times the counting factor) -/

namespace Thm134

namespace PellData

variable (D : PellData)

/-- A `σ`-invariant weight is constant on a whole orbit. -/
theorem weight_sigma_iterate (w : ℤ × ℤ → ℝ) (hw : ∀ x, w (D.sigma x) = w x)
    (k : ℕ) (x : ℤ × ℤ) : w ((D.sigma^[k]) x) = w x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hw, ih]

/-- **Summing along orbits costs nothing**: over any finite set of orbit indices whose
representatives are reduced, a `σ`-invariant weight sums to the weight of the
representatives. -/
theorem sum_over_orbits (S : Finset (ℕ × (ℤ × ℤ))) (hS : ∀ p ∈ S, D.Reduced p.2)
    (w : ℤ × ℤ → ℝ) (hw : ∀ x, w (D.sigma x) = w x) :
    ∑ x ∈ S.image (fun p : ℕ × (ℤ × ℤ) => (D.sigma^[p.1]) p.2), w x = ∑ p ∈ S, w p.2 := by
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun p _ => D.weight_sigma_iterate w hw p.1 p.2
  · intro p hp q hq hpq
    obtain ⟨h1, h2⟩ := D.orbit_unique (hS p hp) (hS q hq) hpq
    exact Prod.ext h1 h2

/-- The total weight of the first `n` points of a single orbit. -/
theorem sum_single_orbit (ρ : ℤ × ℤ) (hρ : D.Reduced ρ) (n : ℕ)
    (w : ℤ × ℤ → ℝ) (hw : ∀ x, w (D.sigma x) = w x) :
    ∑ x ∈ (Finset.range n).image (fun k : ℕ => (D.sigma^[k]) ρ), w x = n * w ρ := by
  rw [Finset.sum_image]
  · rw [Finset.sum_congr rfl (fun k _ => D.weight_sigma_iterate w hw k ρ), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  · intro a _ b _ hab
    exact (D.orbit_unique hρ hρ hab).1

/-- **The contribution of one orbit to the chamber sum below `T`**: for a `σ`-invariant
weight `w`, the part of the orbit of `ρ` with rapidity `< T` contributes exactly
`#{k : η_ρ + kΔ < T} · w ρ` — the counting factor of Theorem 13.4 times the
representative's weight. -/
theorem orbit_contribution (ρ : ℤ × ℤ) (hρ : D.Reduced ρ) (T : ℝ)
    (w : ℤ × ℤ → ℝ) (hw : ∀ x, w (D.sigma x) = w x) :
    ∑ x ∈ (Finset.range {k : ℕ | D.etaR ρ + k * D.Delta < T}.ncard).image
        (fun k : ℕ => (D.sigma^[k]) ρ), w x
      = ({k : ℕ | D.etaR ρ + k * D.Delta < T}.ncard : ℝ) * w ρ := by
  rw [D.sum_single_orbit ρ hρ _ w hw]

end PellData

end Thm134

/-! ### 10. The exact identity over a finite set of orbits

This is the printed identity `Φ_{√m}(T) = 2ζ(6) Σ_ρ N_ρ^{-3} max(0, ⌈(T−η_ρ)/Δ⌉)` with the
outer sum restricted to a finite set `R` of reduced pairs: the per-orbit bookkeeping
(the counting factor times the representative's weight) is proved unconditionally.  Passing
to the full sum needs absolute convergence of `Σ_ρ N_ρ^{-3}`, which is not in this file. -/

namespace Thm134

namespace PellData

variable (D : PellData)

/-- The orbit segment of `ρ` cut off by the rapidity `T`. -/
noncomputable def orbitSeg (ρ : ℤ × ℤ) (T : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.range ⌈(T - D.etaR ρ) / D.Delta⌉₊).image (fun k : ℕ => (D.sigma^[k]) ρ)

theorem mem_orbitSeg {ρ x : ℤ × ℤ} {T : ℝ} :
    x ∈ D.orbitSeg ρ T ↔ ∃ k : ℕ, k < ⌈(T - D.etaR ρ) / D.Delta⌉₊ ∧ (D.sigma^[k]) ρ = x := by
  simp [orbitSeg]

/-- The orbit segments of distinct reduced pairs are disjoint (by uniqueness of the orbit
decomposition). -/
theorem disjoint_orbitSeg {ρ ρ' : ℤ × ℤ} (hρ : D.Reduced ρ) (hρ' : D.Reduced ρ') (hne : ρ ≠ ρ')
    (T : ℝ) : Disjoint (D.orbitSeg ρ T) (D.orbitSeg ρ' T) := by
  refine Finset.disjoint_left.2 ?_
  intro x hx hx'
  obtain ⟨k, -, hk⟩ := D.mem_orbitSeg.1 hx
  obtain ⟨k', -, hk'⟩ := D.mem_orbitSeg.1 hx'
  exact hne (D.orbit_unique hρ hρ' (by rw [hk, hk'])).2

/-- **The exact identity over a finite set of orbits.**  For any `σ`-invariant weight `w`
and any finite set `R` of reduced pairs, the total weight of the chamber points in the
orbits of `R` with rapidity `< T` is `Σ_{ρ ∈ R} #{k : η_ρ + kΔ < T} · w_ρ` — each orbit
contributing its representative's weight times the counting factor `⌈(T − η_ρ)/Δ⌉₊`
(specialised to `w = N^{-3}` this is the display of Theorem 13.4 truncated to `R`). -/
theorem chamber_sum_below (R : Finset (ℤ × ℤ)) (hR : ∀ ρ ∈ R, D.Reduced ρ) (T : ℝ)
    (w : ℤ × ℤ → ℝ) (hw : ∀ x, w (D.sigma x) = w x) :
    ∑ x ∈ R.biUnion (fun ρ => D.orbitSeg ρ T), w x
      = ∑ ρ ∈ R, (⌈(T - D.etaR ρ) / D.Delta⌉₊ : ℝ) * w ρ := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro ρ hρ
    have hcard := D.orbit_count D.Delta_pos T ρ
    show ∑ x ∈ (Finset.range ⌈(T - D.etaR ρ) / D.Delta⌉₊).image
        (fun k : ℕ => (D.sigma^[k]) ρ), w x = (⌈(T - D.etaR ρ) / D.Delta⌉₊ : ℝ) * w ρ
    rw [← hcard]
    exact D.orbit_contribution ρ (hR ρ hρ) T w hw
  · intro ρ hρ ρ' hρ' hne
    exact D.disjoint_orbitSeg (hR ρ hρ) (hR ρ' hρ') hne T

/-- The set version: the chamber points in the orbits of `R` with `η < T` are exactly the
finite set `R.biUnion (orbitSeg · T)`. -/
theorem chamber_set_below (R : Finset (ℤ × ℤ)) (hR : ∀ ρ ∈ R, D.Reduced ρ) (T : ℝ) :
    (R.biUnion (fun ρ => D.orbitSeg ρ T) : Set (ℤ × ℤ))
      = {x : ℤ × ℤ | x ∈ D.Chamber ∧ D.etaR x < T ∧ ∃ ρ ∈ R, ∃ k : ℕ, x = (D.sigma^[k]) ρ} := by
  ext x
  simp only [Finset.mem_coe, Finset.mem_biUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ρ, hρR, hx⟩
    obtain ⟨k, hk, hkx⟩ := D.mem_orbitSeg.1 hx
    have hmem := D.sigma_iterate_mem_chamber k (hR ρ hρR).1
    have hshift := D.etaR_iterate k (hR ρ hρR).1
    have hlt : D.etaR ρ + k * D.Delta < T := (D.orbit_count_iff D.Delta_pos T ρ k).2 hk
    exact ⟨hkx ▸ hmem, by rw [← hkx, hshift]; exact hlt, ρ, hρR, k, hkx.symm⟩
  · rintro ⟨-, hlt, ρ, hρR, k, rfl⟩
    refine ⟨ρ, hρR, ?_⟩
    rw [D.mem_orbitSeg]
    refine ⟨k, ?_, rfl⟩
    have hshift := D.etaR_iterate k (hR ρ hρR).1
    rw [hshift] at hlt
    exact (D.orbit_count_iff D.Delta_pos T ρ k).1 hlt

end PellData

end Thm134

/-! ### 10b. Counting the reduced pairs of a given norm

The paper bounds the orbit sum by `Σ_ρ N_ρ^{-3} ≤ v ζ(5/2)`, using that a reduced pair
of norm `n` has `q ≤ v√n` and that `p` is determined by `(q, n)`.  That counting is
the content of this section. -/

namespace Thm134

namespace PellData

variable (D : PellData)

/-- The set of reduced pairs of norm `n`. -/
def ReducedNorm (n : ℕ) : Set (ℤ × ℤ) := {ρ : ℤ × ℤ | D.Reduced ρ ∧ D.N ρ = n}

theorem mem_ReducedNorm {n : ℕ} {ρ : ℤ × ℤ} :
    ρ ∈ D.ReducedNorm n ↔ D.Reduced ρ ∧ D.N ρ = n := Iff.rfl

/-- **At most `v √n` reduced pairs of norm `n`** — the estimate behind the paper's
`Σ_ρ N_ρ^{-3} ≤ v ζ(5/2)`.  A reduced pair of norm `n` has `q ≤ v √n` (`N_ge_of_reduced`),
and for fixed `q` and norm `n` the coordinate `p` is determined, because `p > 0` and
`p² = n + m q²`. -/
theorem ncard_reducedNorm (n : ℕ) :
    ((D.ReducedNorm n).ncard : ℝ) ≤ (D.v : ℝ) * Real.sqrt n := by
  set K : ℝ := (D.v : ℝ) * Real.sqrt n with hK
  have hK0 : (0 : ℝ) ≤ K := by
    rw [hK]; exact mul_nonneg (le_of_lt D.v_pos) (Real.sqrt_nonneg _)
  set T : Set ℤ := {q : ℤ | 1 ≤ q ∧ (q : ℝ) * (q : ℝ) ≤ (D.v : ℝ) ^ 2 * n} with hT
  -- `p` is determined by `q` and the norm
  have hinj : Set.InjOn (fun ρ : ℤ × ℤ => ρ.2) (D.ReducedNorm n) := by
    intro a ha b hb h
    rw [D.mem_ReducedNorm] at ha hb
    have hapos : 0 < (a.1 : ℝ) := D.chamber_p_pos ha.1.1
    have hbpos : 0 < (b.1 : ℝ) := D.chamber_p_pos hb.1.1
    have hN : D.N a = D.N b := by rw [ha.2, hb.2]
    simp only [N] at hN
    have h22 : a.2 = b.2 := h
    rw [h22] at hN
    have hsqa : a.1 ^ 2 = b.1 ^ 2 := by linarith
    have hsq : (a.1 : ℝ) ^ 2 = (b.1 : ℝ) ^ 2 := by exact_mod_cast hsqa
    have h11 : (a.1 : ℝ) = (b.1 : ℝ) := by
      rcases lt_trichotomy (a.1 : ℝ) (b.1 : ℝ) with h' | h' | h'
      · nlinarith
      · exact h'
      · nlinarith
    exact Prod.ext (by exact_mod_cast h11) h
  -- the image lies in `T`
  have himg : ∀ a ∈ D.ReducedNorm n, a.2 ∈ T := by
    intro a ha
    rw [D.mem_ReducedNorm] at ha
    obtain ⟨p, q⟩ := a
    have hge := D.N_ge_of_reduced ha.1
    simp only at hge
    have hqf : ((q : ℝ) ^ 2) / (D.v : ℝ) ^ 2 ≤ (n : ℝ) := by
      rw [ha.2] at hge
      simpa using hge
    have hv2 : (0 : ℝ) < (D.v : ℝ) ^ 2 := pow_pos D.v_pos 2
    have hq2 : (q : ℝ) * (q : ℝ) ≤ (D.v : ℝ) ^ 2 * n := by
      rw [div_le_iff₀ hv2] at hqf
      nlinarith [hqf]
    rw [hT]
    exact ⟨D.chamber_q ha.1.1, hq2⟩
  -- `T` is contained in the integer interval `[1, ⌊K⌋]`
  have hTsub : T ⊆ Set.Icc (1 : ℤ) ⌊K⌋ := by
    intro q hq
    rw [hT] at hq
    simp only [Set.mem_ofPred_eq] at hq
    obtain ⟨hq1, hq2⟩ := hq
    refine Set.mem_Icc.2 ⟨hq1, ?_⟩
    refine Int.le_floor.2 ?_
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      linarith
    have hsqK : K ^ 2 = (D.v : ℝ) ^ 2 * n := by
      rw [hK, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [hq2, hsqK, hq0, hK0]
  have hTfin : T.Finite := Set.Finite.subset (Set.finite_Icc (1 : ℤ) ⌊K⌋) hTsub
  have hcardT : T.ncard ≤ (⌊K⌋).toNat := by
    have hfin : hTfin.toFinset ⊆ Finset.Icc (1 : ℤ) ⌊K⌋ := by
      intro q hq
      have hqT : q ∈ T := by
        rw [Set.Finite.mem_toFinset] at hq
        exact hq
      simpa using hTsub hqT
    rw [Set.ncard_eq_toFinset_card T hTfin]
    calc hTfin.toFinset.card ≤ (Finset.Icc (1 : ℤ) ⌊K⌋).card := Finset.card_le_card hfin
      _ = (⌊K⌋ + 1 - 1).toNat := Int.card_Icc 1 ⌊K⌋
      _ = (⌊K⌋).toNat := by congr 1; ring
  have htoNat : ((⌊K⌋).toNat : ℝ) ≤ K := by
    have hfl : (0 : ℤ) ≤ ⌊K⌋ := Int.floor_nonneg.2 hK0
    have h3 : ((⌊K⌋).toNat : ℤ) = ⌊K⌋ := Int.toNat_of_nonneg hfl
    calc ((⌊K⌋).toNat : ℝ) = ((⌊K⌋).toNat : ℤ) := by push_cast; ring
      _ = ((⌊K⌋ : ℤ) : ℝ) := by rw [h3]
      _ ≤ K := Int.floor_le K
  have hST : (D.ReducedNorm n).ncard ≤ T.ncard :=
    Set.ncard_le_ncard_of_injOn _ himg hinj hTfin
  calc ((D.ReducedNorm n).ncard : ℝ) ≤ (T.ncard : ℝ) := by exact_mod_cast hST
    _ ≤ ((⌊K⌋).toNat : ℝ) := by exact_mod_cast hcardT
    _ ≤ K := htoNat
    _ = (D.v : ℝ) * Real.sqrt n := hK

/-- The integer form: `#{ρ : N_ρ = n} ≤ ⌊v √n⌋`. -/
theorem ncard_reducedNorm_le (n : ℕ) :
    (D.ReducedNorm n).ncard ≤ ⌊(D.v : ℝ) * Real.sqrt n⌋.toNat := by
  have hmain := D.ncard_reducedNorm n
  have h1 : ((D.ReducedNorm n).ncard : ℤ) ≤ ⌊(D.v : ℝ) * Real.sqrt n⌋ :=
    Int.le_floor.2 (by exact_mod_cast hmain)
  omega

end PellData

end Thm134

/-! ### 11. Axiom audit -/

#print axioms Thm134.PellData.sigmaMat_det
#print axioms Thm134.PellData.N_sigma
#print axioms Thm134.PellData.sigma_add
#print axioms Thm134.PellData.sigma_sub
#print axioms Thm134.PellData.sigmaInv_sub
#print axioms Thm134.PellData.sigma_primitive
#print axioms Thm134.PellData.sigma_mem_chamber
#print axioms Thm134.PellData.descent_lt
#print axioms Thm134.PellData.etaR_sigma
#print axioms Thm134.PellData.etaR_iterate
#print axioms Thm134.PellData.reduced_iff
#print axioms Thm134.PellData.orbit_exists
#print axioms Thm134.PellData.orbit_unique
#print axioms Thm134.PellData.orbit_exists_prim
#print axioms Thm134.PellData.orbit_decomp
#print axioms Thm134.PellData.orbit_bijection
#print axioms Thm134.PellData.N_ge_of_reduced
#print axioms Thm134.PellData.etaR_le_Delta
#print axioms Thm134.PellData.orbit_count
#print axioms Thm134.PellData.orbit_count_eq_max
#print axioms Thm134.PellData.sqrt2Data_Delta_pos
#print axioms Thm134.PellData.weight_sigma_iterate
#print axioms Thm134.PellData.sum_over_orbits
#print axioms Thm134.PellData.sum_single_orbit
#print axioms Thm134.PellData.orbit_contribution
#print axioms Thm134.PellData.chamber_sum_below
#print axioms Thm134.PellData.chamber_set_below
#print axioms Thm134.PellData.ncard_reducedNorm
#print axioms Thm134.PellData.ncard_reducedNorm_le
#print axioms Thm134.thm_13_4_core
