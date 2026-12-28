/-
Kaluza–Klein §2.3: the Poisson identity for Gaussian sums on the n-torus
(Proposition 2.7 of `kk-deep-dive-paper.tex`, Proposition 3.1 of
`kk-classical-reduction.md`).

For `s > 0`, `n ≥ 1`, `L_a > 0`, `V_n = ∏ L_a`:

  ∑_{k ∈ ℤⁿ} exp(−s ∑_a (2π k_a / L_a)²)
    = V_n / (4πs)^{n/2} ∑_{w ∈ ℤⁿ} exp(−∑_a w_a² L_a² / (4s)).

The proof is the product of the one-dimensional Gaussian Poisson summation formula
`Real.tsum_exp_neg_mul_int_sq` from Mathlib, by induction on the number of circles.
-/

import Mathlib

open Real

namespace KKPoisson

noncomputable section

/-- Summability on `ℤ` of a one-dimensional Gaussian `exp (-c n²)` for `c > 0`. -/
lemma summable_exp_neg_sq_int (c : ℝ) (hc : 0 < c) :
    Summable fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2) := by
    refine Real.summable_exp_nat_mul_of_ge (c := -c) (by linarith) (f := fun n : ℕ => (n : ℝ) ^ 2) ?_
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
  refine ⟨?_, ?_⟩
  · simpa only [Int.cast_natCast] using hnat
  · refine hnat.congr fun n => ?_
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq]

/-- One-dimensional Gaussian Poisson summation in the normalisation of Proposition 2.7. -/
theorem poisson_gaussian_one (s L : ℝ) (hs : 0 < s) (hL : 0 < L) :
    (∑' k : ℤ, Real.exp (-s * (2 * Real.pi * (k : ℝ) / L) ^ 2))
      = L / (4 * Real.pi * s) ^ (1 / 2 : ℝ) *
        (∑' w : ℤ, Real.exp (-(w : ℝ) ^ 2 * L ^ 2 / (4 * s))) := by
  have ha : 0 < 4 * Real.pi * s / L ^ 2 := by positivity
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have hL2 : (L ^ 2) ^ (1 / 2 : ℝ) = L := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hL.le]
  have hcoef : 1 / (4 * Real.pi * s / L ^ 2) ^ (1 / 2 : ℝ)
      = L / (4 * Real.pi * s) ^ (1 / 2 : ℝ) := by
    rw [one_div, Real.div_rpow (by positivity) (by positivity), hL2]
    field_simp
  have hexp1 : ∀ k : ℤ, -Real.pi * (4 * Real.pi * s / L ^ 2) * (k : ℝ) ^ 2
      = -s * (2 * Real.pi * (k : ℝ) / L) ^ 2 := by
    intro k
    have hLne : L ≠ 0 := hL.ne'
    field_simp [hLne]
    ring
  have hexp2 : ∀ w : ℤ, -Real.pi / (4 * Real.pi * s / L ^ 2) * (w : ℝ) ^ 2
      = -(w : ℝ) ^ 2 * L ^ 2 / (4 * s) := by
    intro w
    have hsne : s ≠ 0 := hs.ne'
    field_simp [hsne]
  calc (∑' k : ℤ, Real.exp (-s * (2 * Real.pi * (k : ℝ) / L) ^ 2))
      = ∑' k : ℤ, Real.exp (-Real.pi * (4 * Real.pi * s / L ^ 2) * (k : ℝ) ^ 2) := by
          simp_rw [hexp1]
    _ = 1 / (4 * Real.pi * s / L ^ 2) ^ (1 / 2 : ℝ) *
          (∑' w : ℤ, Real.exp (-Real.pi / (4 * Real.pi * s / L ^ 2) * (w : ℝ) ^ 2)) := h
    _ = L / (4 * Real.pi * s) ^ (1 / 2 : ℝ) *
          (∑' w : ℤ, Real.exp (-(w : ℝ) ^ 2 * L ^ 2 / (4 * s))) := by
          rw [hcoef]
          congr 1
          simp_rw [hexp2]

/-- The momentum sum in Proposition 2.7. -/
def momentumSum (n : ℕ) (s : ℝ) (L : Fin n → ℝ) : ℝ :=
  ∑' k : Fin n → ℤ, Real.exp (-s * ∑ a : Fin n, (2 * Real.pi * (k a : ℝ) / L a) ^ 2)

/-- The winding sum in Proposition 2.7. -/
def windingSum (n : ℕ) (s : ℝ) (L : Fin n → ℝ) : ℝ :=
  ∑' w : Fin n → ℤ, Real.exp (-∑ a : Fin n, (w a : ℝ) ^ 2 * (L a) ^ 2 / (4 * s))

/-- The torus volume `V_n = ∏_a L_a`. -/
def torusVolume (n : ℕ) (L : Fin n → ℝ) : ℝ := ∏ a, L a

/-- Splitting a sum over `Fin (n+1) → ℤ` into the first coordinate and the tail,
when the summand factors as a product. -/
theorem tsum_fin_succ_factor {F : (Fin (n + 1) → ℤ) → ℝ}
    {F0 : ℤ → ℝ} {Ft : (Fin n → ℤ) → ℝ}
    (hfac : ∀ p : ℤ × (Fin n → ℤ), F (Fin.cons p.1 p.2) = F0 p.1 * Ft p.2)
    (h0 : Summable F0) (ht : Summable Ft) :
    (∑' k : Fin (n + 1) → ℤ, F k) = (∑' k : ℤ, F0 k) * (∑' k : Fin n → ℤ, Ft k) := by
  let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
  calc (∑' k : Fin (n + 1) → ℤ, F k)
      = ∑' p : ℤ × (Fin n → ℤ), F (e p) := (Equiv.tsum_eq e F).symm
    _ = ∑' p : ℤ × (Fin n → ℤ), F0 p.1 * Ft p.2 := by
          exact tsum_congr fun p => hfac p
    _ = (∑' k : ℤ, F0 k) * (∑' k : Fin n → ℤ, Ft k) := by
          refine (tsum_mul_tsum_of_summable_norm (R := ℝ) ?_ ?_).symm
          · simpa only [Real.norm_eq_abs] using h0.abs
          · simpa only [Real.norm_eq_abs] using ht.abs


/-- Proposition 2.7 (Poisson identity) together with summability of both Gaussian sums. -/
theorem poisson_gaussian_fin_aux (n : ℕ) :
    ∀ (s : ℝ) (L : Fin n → ℝ), 0 < s → (∀ a, 0 < L a) →
      Summable (fun k : Fin n → ℤ =>
        Real.exp (-s * ∑ a : Fin n, (2 * Real.pi * (k a : ℝ) / L a) ^ 2)) ∧
      Summable (fun w : Fin n → ℤ =>
        Real.exp (-∑ a : Fin n, (w a : ℝ) ^ 2 * (L a) ^ 2 / (4 * s))) ∧
      momentumSum n s L =
        torusVolume n L / (4 * Real.pi * s) ^ ((n : ℝ) / 2) * windingSum n s L := by
  induction n with
  | zero =>
      intro s L hs hL
      exact ⟨Summable.of_finite, Summable.of_finite, by
        simp [momentumSum, windingSum, torusVolume]⟩
  | succ n ih =>
      intro s L hs hL
      have hL0 : 0 < L 0 := hL 0
      have hLt : ∀ a : Fin n, 0 < L a.succ := fun a => hL a.succ
      let Lt : Fin n → ℝ := fun a => L a.succ
      obtain ⟨hsumL, hsumR, hid⟩ := ih s Lt hs hLt
      -- the one-dimensional factors
      let f0 : ℤ → ℝ := fun k => Real.exp (-s * (2 * Real.pi * (k : ℝ) / L 0) ^ 2)
      let w0 : ℤ → ℝ := fun w => Real.exp (-(w : ℝ) ^ 2 * (L 0) ^ 2 / (4 * s))
      let g : (Fin n → ℤ) → ℝ := fun kt =>
        Real.exp (-s * ∑ a : Fin n, (2 * Real.pi * (kt a : ℝ) / Lt a) ^ 2)
      let wg : (Fin n → ℤ) → ℝ := fun wt =>
        Real.exp (-∑ a : Fin n, (wt a : ℝ) ^ 2 * (Lt a) ^ 2 / (4 * s))
      have hf0 : Summable f0 := by
        have hc : 0 < s * (2 * Real.pi / L 0) ^ 2 := by positivity
        refine (summable_exp_neg_sq_int _ hc).congr fun k => ?_
        simp only [f0]
        congr 1
        ring
      have hw0 : Summable w0 := by
        have hc : 0 < (L 0) ^ 2 / (4 * s) := by positivity
        refine (summable_exp_neg_sq_int _ hc).congr fun w => ?_
        simp only [w0]
        congr 1
        ring
      have hg : Summable g := by simpa only [g, Lt] using hsumL
      have hwg : Summable wg := by simpa only [wg, Lt] using hsumR
      -- factorisation of the momentum summand
      have hfacL : ∀ p : ℤ × (Fin n → ℤ),
          (fun k : Fin (n + 1) → ℤ =>
            Real.exp (-s * ∑ a : Fin (n + 1), (2 * Real.pi * (k a : ℝ) / L a) ^ 2))
              (Fin.cons p.1 p.2) = f0 p.1 * g p.2 := by
        rintro ⟨k0, kt⟩
        simp only [f0, g]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [show -s * ((2 * Real.pi * (k0 : ℝ) / L 0) ^ 2 +
              ∑ i : Fin n, (2 * Real.pi * (kt i : ℝ) / Lt i) ^ 2)
            = -s * (2 * Real.pi * (k0 : ℝ) / L 0) ^ 2 +
              -s * ∑ i : Fin n, (2 * Real.pi * (kt i : ℝ) / Lt i) ^ 2 by ring]
        rw [Real.exp_add]
      -- factorisation of the winding summand
      have hfacW : ∀ p : ℤ × (Fin n → ℤ),
          (fun w : Fin (n + 1) → ℤ =>
            Real.exp (-∑ a : Fin (n + 1), (w a : ℝ) ^ 2 * (L a) ^ 2 / (4 * s)))
              (Fin.cons p.1 p.2) = w0 p.1 * wg p.2 := by
        rintro ⟨k0, kt⟩
        simp only [w0, wg]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [show -((k0 : ℝ) ^ 2 * (L 0) ^ 2 / (4 * s) +
              ∑ i : Fin n, (kt i : ℝ) ^ 2 * (Lt i) ^ 2 / (4 * s))
            = -((k0 : ℝ) ^ 2 * (L 0) ^ 2 / (4 * s)) +
              -(∑ i : Fin n, (kt i : ℝ) ^ 2 * (Lt i) ^ 2 / (4 * s)) by ring]
        rw [← Real.exp_add]
        congr 1
        ring
      have hmom : momentumSum (n + 1) s L = (∑' k0 : ℤ, f0 k0) * (∑' kt : Fin n → ℤ, g kt) := by
        rw [momentumSum]
        exact tsum_fin_succ_factor (F := fun k : Fin (n + 1) → ℤ =>
          Real.exp (-s * ∑ a : Fin (n + 1), (2 * Real.pi * (k a : ℝ) / L a) ^ 2))
          (F0 := f0) (Ft := g) hfacL hf0 hg
      have hwind : windingSum (n + 1) s L = (∑' k0 : ℤ, w0 k0) * (∑' kt : Fin n → ℤ, wg kt) := by
        rw [windingSum]
        exact tsum_fin_succ_factor (F := fun w : Fin (n + 1) → ℤ =>
          Real.exp (-∑ a : Fin (n + 1), (w a : ℝ) ^ 2 * (L a) ^ 2 / (4 * s)))
          (F0 := w0) (Ft := wg) hfacW hw0 hwg
      -- one-dimensional Poisson summation
      have hpois : (∑' k0 : ℤ, f0 k0) =
          L 0 / (4 * Real.pi * s) ^ (1 / 2 : ℝ) * (∑' w : ℤ, w0 w) := by
        simpa only [f0, w0] using poisson_gaussian_one s (L 0) hs hL0
      -- the induction hypothesis rewritten in terms of `g`, `wg`
      have hg_sum : (∑' kt : Fin n → ℤ, g kt) = momentumSum n s Lt := by
        simp only [g, momentumSum]
      have hwg_sum : (∑' kt : Fin n → ℤ, wg kt) = windingSum n s Lt := by
        simp only [wg, windingSum]
      -- summability of the full sums via the factorisations
      have hsum_mom : Summable (fun k : Fin (n + 1) → ℤ =>
          Real.exp (-s * ∑ a : Fin (n + 1), (2 * Real.pi * (k a : ℝ) / L a) ^ 2)) := by
        let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
        rw [← Equiv.summable_iff e]
        have hcomp : (fun k : Fin (n + 1) → ℤ =>
              Real.exp (-s * ∑ a : Fin (n + 1), (2 * Real.pi * (k a : ℝ) / L a) ^ 2)) ∘ e
            = fun p : ℤ × (Fin n → ℤ) => f0 p.1 * g p.2 := by
          funext p
          exact hfacL p
        rw [hcomp]
        exact Summable.mul_of_nonneg hf0 hg (fun _ => (Real.exp_pos _).le)
          (fun _ => (Real.exp_pos _).le)
      have hsum_wind : Summable (fun w : Fin (n + 1) → ℤ =>
          Real.exp (-∑ a : Fin (n + 1), (w a : ℝ) ^ 2 * (L a) ^ 2 / (4 * s))) := by
        let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
        rw [← Equiv.summable_iff e]
        have hcomp : (fun w : Fin (n + 1) → ℤ =>
              Real.exp (-∑ a : Fin (n + 1), (w a : ℝ) ^ 2 * (L a) ^ 2 / (4 * s))) ∘ e
            = fun p : ℤ × (Fin n → ℤ) => w0 p.1 * wg p.2 := by
          funext p
          exact hfacW p
        rw [hcomp]
        exact Summable.mul_of_nonneg hw0 hwg (fun _ => (Real.exp_pos _).le)
          (fun _ => (Real.exp_pos _).le)
      refine ⟨hsum_mom, hsum_wind, ?_⟩
      rw [hmom, hwind, hpois, hg_sum, hwg_sum, hid]
      have hvol : torusVolume (n + 1) L = L 0 * torusVolume n Lt := by
        simp [torusVolume, Lt, Fin.prod_univ_succ]
      have hrpow : (4 * Real.pi * s) ^ (((n + 1 : ℕ) : ℝ) / 2)
          = (4 * Real.pi * s) ^ (1 / 2 : ℝ) * (4 * Real.pi * s) ^ ((n : ℝ) / 2) := by
        have hpos : 0 < 4 * Real.pi * s := by positivity
        have hcast : (((n + 1 : ℕ) : ℝ) / 2) = 1 / 2 + (n : ℝ) / 2 := by
          push_cast; ring
        rw [hcast, Real.rpow_add hpos]
      rw [hvol, hrpow]
      field_simp

/-- Proposition 2.7 of the KK deep-dive paper (Poisson identity). -/
theorem poisson_gaussian_fin (n : ℕ) (s : ℝ) (hs : 0 < s) (L : Fin n → ℝ)
    (hL : ∀ a, 0 < L a) :
    (∑' k : Fin n → ℤ, Real.exp (-s * ∑ a : Fin n, (2 * Real.pi * (k a : ℝ) / L a) ^ 2))
      = (∏ a, L a) / (4 * Real.pi * s) ^ ((n : ℝ) / 2) *
        (∑' w : Fin n → ℤ, Real.exp (-∑ a : Fin n, (w a : ℝ) ^ 2 * (L a) ^ 2 / (4 * s))) :=
  (poisson_gaussian_fin_aux n s L hs hL).2.2


/-- One-dimensional Poisson summation in the `L/(2√(πs))` normalisation of the note
(`kk-classical-reduction.md`, proof of Proposition 3.1). -/
theorem poisson_gaussian_one_sqrt (s L : ℝ) (hs : 0 < s) (hL : 0 < L) :
    (∑' k : ℤ, Real.exp (-s * (2 * Real.pi * (k : ℝ) / L) ^ 2))
      = L / (2 * Real.sqrt (Real.pi * s)) *
        (∑' w : ℤ, Real.exp (-(w : ℝ) ^ 2 * L ^ 2 / (4 * s))) := by
  rw [poisson_gaussian_one s L hs hL]
  have h4 : (4 * Real.pi * s) ^ (1 / 2 : ℝ) = 2 * Real.sqrt (Real.pi * s) := by
    rw [← Real.sqrt_eq_rpow, show 4 * Real.pi * s = 2 ^ 2 * (Real.pi * s) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h4]

/-- The self-dual `n`-dimensional theta transformation, obtained by taking all `L_a = 1`
in Proposition 2.7. -/
theorem theta_transform_fin (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑' k : Fin n → ℤ, Real.exp (-Real.pi * t * ∑ a : Fin n, (k a : ℝ) ^ 2))
      = t ^ (-(n : ℝ) / 2) *
        (∑' w : Fin n → ℤ, Real.exp (-Real.pi / t * ∑ a : Fin n, (w a : ℝ) ^ 2)) := by
  have hs : 0 < t / (4 * Real.pi) := by positivity
  have h := poisson_gaussian_fin n (t / (4 * Real.pi)) hs (fun _ : Fin n => (1 : ℝ))
    (fun _ => zero_lt_one)
  -- simplify the factors in `h`
  have hL : ∀ k : Fin n → ℤ,
      -(t / (4 * Real.pi)) * ∑ a : Fin n, (2 * Real.pi * (k a : ℝ) / (1 : ℝ)) ^ 2
        = -Real.pi * t * ∑ a : Fin n, (k a : ℝ) ^ 2 := by
    intro k
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [Real.pi_pos.ne']
    ring
  have hW : ∀ w : Fin n → ℤ,
      -∑ a : Fin n, (w a : ℝ) ^ 2 * (1 : ℝ) ^ 2 / (4 * (t / (4 * Real.pi)))
        = -Real.pi / t * ∑ a : Fin n, (w a : ℝ) ^ 2 := by
    intro w
    have htne : t ≠ 0 := ht.ne'
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [Real.pi_pos.ne', htne]
  have hcoe : (∏ _a : Fin n, (1 : ℝ)) / (4 * Real.pi * (t / (4 * Real.pi))) ^ ((n : ℝ) / 2)
      = t ^ (-(n : ℝ) / 2) := by
    have htne : t ≠ 0 := ht.ne'
    have hbase : 4 * Real.pi * (t / (4 * Real.pi)) = t := by field_simp
    rw [hbase, Finset.prod_const_one, one_div, ← Real.rpow_neg ht.le]
    congr 1
    ring
  calc (∑' k : Fin n → ℤ, Real.exp (-Real.pi * t * ∑ a : Fin n, (k a : ℝ) ^ 2))
      = ∑' k : Fin n → ℤ,
          Real.exp (-(t / (4 * Real.pi)) *
            ∑ a : Fin n, (2 * Real.pi * (k a : ℝ) / (1 : ℝ)) ^ 2) := by
          simp_rw [hL]
    _ = ((∏ _a : Fin n, (1 : ℝ)) /
          (4 * Real.pi * (t / (4 * Real.pi))) ^ ((n : ℝ) / 2)) *
          (∑' w : Fin n → ℤ,
            Real.exp (-∑ a : Fin n, (w a : ℝ) ^ 2 * (1 : ℝ) ^ 2 /
              (4 * (t / (4 * Real.pi))))) := h
    _ = t ^ (-(n : ℝ) / 2) *
          (∑' w : Fin n → ℤ, Real.exp (-Real.pi / t * ∑ a : Fin n, (w a : ℝ) ^ 2)) := by
          rw [hcoe]
          congr 1
          simp_rw [hW]

/-- The `n = 2` form of Proposition 2.7 with an explicit pair of circles, summed over `ℤ × ℤ`. -/
theorem poisson_gaussian_two (s L₁ L₂ : ℝ) (hs : 0 < s) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (∑' k : ℤ × ℤ, Real.exp (-s * ((2 * Real.pi * (k.1 : ℝ) / L₁) ^ 2 +
        (2 * Real.pi * (k.2 : ℝ) / L₂) ^ 2)))
      = L₁ * L₂ / (4 * Real.pi * s) *
        (∑' w : ℤ × ℤ, Real.exp (-((w.1 : ℝ) ^ 2 * L₁ ^ 2 +
          (w.2 : ℝ) ^ 2 * L₂ ^ 2) / (4 * s))) := by
  let L : Fin 2 → ℝ := ![L₁, L₂]
  have hL : ∀ a : Fin 2, 0 < L a := by
    intro a
    fin_cases a <;> simpa [L]
  have h := poisson_gaussian_fin 2 s hs L hL
  let e : (ℤ × ℤ) ≃ (Fin 2 → ℤ) := (finTwoArrowEquiv ℤ).symm
  -- rewrite both sums over `Fin 2 → ℤ` as sums over `ℤ × ℤ`
  have hLHS : (∑' k : ℤ × ℤ, Real.exp (-s * ((2 * Real.pi * (k.1 : ℝ) / L₁) ^ 2 +
        (2 * Real.pi * (k.2 : ℝ) / L₂) ^ 2)))
      = ∑' k : Fin 2 → ℤ,
          Real.exp (-s * ∑ a : Fin 2, (2 * Real.pi * (k a : ℝ) / L a) ^ 2) := by
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun k => ?_
    congr 1
    rw [Fin.sum_univ_two]
    simp [L, e, finTwoArrowEquiv]
  have hRHS : (∑' w : ℤ × ℤ, Real.exp (-((w.1 : ℝ) ^ 2 * L₁ ^ 2 +
        (w.2 : ℝ) ^ 2 * L₂ ^ 2) / (4 * s)))
      = ∑' w : Fin 2 → ℤ,
          Real.exp (-∑ a : Fin 2, (w a : ℝ) ^ 2 * (L a) ^ 2 / (4 * s)) := by
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun w => ?_
    congr 1
    rw [Fin.sum_univ_two]
    simp [L, e, finTwoArrowEquiv]
    ring
  rw [hLHS, hRHS, h]
  have hvol : (∏ a : Fin 2, L a) = L₁ * L₂ := by
    rw [Fin.prod_univ_two]
    simp [L]
  have hpow : (4 * Real.pi * s) ^ (((2 : ℕ) : ℝ) / 2) = 4 * Real.pi * s := by
    norm_num
  rw [hvol, hpow]

/-- Equal-length case `L_a = L` for all `a`. -/
theorem poisson_gaussian_uniform (n : ℕ) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) :
    (∑' k : Fin n → ℤ, Real.exp (-s * ∑ a : Fin n, (2 * Real.pi * (k a : ℝ) / L) ^ 2))
      = L ^ n / (4 * Real.pi * s) ^ ((n : ℝ) / 2) *
        (∑' w : Fin n → ℤ,
          Real.exp (-(L ^ 2 / (4 * s)) * ∑ a : Fin n, (w a : ℝ) ^ 2)) := by
  have h := poisson_gaussian_fin n s hs (fun _ : Fin n => L) (fun _ => hL)
  have hprod : (∏ _a : Fin n, L) = L ^ n := by simp
  have hsum : ∀ w : Fin n → ℤ,
      -∑ a : Fin n, (w a : ℝ) ^ 2 * L ^ 2 / (4 * s)
        = -(L ^ 2 / (4 * s)) * ∑ a : Fin n, (w a : ℝ) ^ 2 := by
    intro w
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hprod] at h
  simpa only [hsum] using h

/-- The Poisson step in the proof of Theorem 2.8: multiplying the one-dimensional
identity by the transverse phase-space factor `V (4πs)^{-(D-1)/2}` produces the
`D`-dimensional prefactor `V L (4πs)^{-D/2}` on the winding sum. -/
theorem one_loop_poisson_step (D V s L : ℝ) (hs : 0 < s) (hL : 0 < L) :
    V * (4 * Real.pi * s) ^ (-(D - 1) / 2) *
        (∑' k : ℤ, Real.exp (-s * (2 * Real.pi * (k : ℝ) / L) ^ 2))
      = V * L * (4 * Real.pi * s) ^ (-D / 2) *
        (∑' w : ℤ, Real.exp (-(w : ℝ) ^ 2 * L ^ 2 / (4 * s))) := by
  rw [poisson_gaussian_one s L hs hL]
  have hpos : 0 < 4 * Real.pi * s := by positivity
  have hpow : (-(D - 1) / 2 : ℝ) = (-D / 2) + (1 / 2 : ℝ) := by ring
  rw [hpow, Real.rpow_add hpos]
  have hne : (4 * Real.pi * s) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  field_simp


end

end KKPoisson

#print axioms KKPoisson.poisson_gaussian_one
#print axioms KKPoisson.poisson_gaussian_one_sqrt
#print axioms KKPoisson.poisson_gaussian_fin
#print axioms KKPoisson.poisson_gaussian_two
#print axioms KKPoisson.theta_transform_fin
#print axioms KKPoisson.summable_exp_neg_sq_int
#print axioms KKPoisson.tsum_fin_succ_factor
#print axioms KKPoisson.poisson_gaussian_uniform
#print axioms KKPoisson.one_loop_poisson_step
