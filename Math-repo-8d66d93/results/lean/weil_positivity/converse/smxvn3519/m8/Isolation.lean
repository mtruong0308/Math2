import Mathlib
import FourierDecay

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

set_option maxHeartbeats 800000

namespace WeilIsolation

open WeilEF WeilZeroConv WeilFourier

/-! ## Complex Laplace transform and integration by parts -/

/-- The bilateral Laplace transform `Ψ_g(w) = ∫ g(u) e^{wu} du` of a complex-valued
function `g` on `ℝ`.  For real `f` and `s = w + 1/2` this is `WeilEF.Phi f s`. -/
noncomputable def Psi (g : ℝ → ℂ) (w : ℂ) : ℂ :=
  ∫ u : ℝ, g u * Complex.exp (w * u)

lemma Phi_eq_Psi_real (f : ℝ → ℝ) (s : ℂ) :
    WeilEF.Phi f s = Psi (fun u : ℝ => (f u : ℂ)) (s - 1 / 2) := by
  simp [WeilEF.Phi, Psi, sub_eq_add_neg, mul_comm]

/-- Integration by parts for the bilateral Laplace transform. -/
lemma psi_deriv_ibp {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (w : ℂ) :
    Psi (deriv g) w = -w * Psi g w := by
  have hgdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have hcont_g' : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.continuous
  let v : ℝ → ℂ := fun u => Complex.exp (w * u)
  let v' : ℝ → ℂ := fun u => w * Complex.exp (w * u)
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => w * (y : ℂ)) w x := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul w)
    simpa [v, v', mul_comm] using h1.cexp
  have hu : ∀ x : ℝ, HasDerivAt g (deriv g x) x := fun x => (hgdiff x).hasDerivAt
  have hint1 : Integrable (g * v') := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hg.continuous.mul (by fun_prop)
    · exact hgs.mul_right
  have hint2 : Integrable (deriv g * v) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hcont_g'.mul (by fun_prop)
    · exact hgs.deriv.mul_right
  have hint3 : Integrable (g * v) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hg.continuous.mul (by fun_prop)
    · exact hgs.mul_right
  have h := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g) (v := v) (u' := deriv g) (v' := v')
    (fun x _ => hu x) (fun x _ => hv x) hint1 hint2 hint3
  have hL : ∫ x : ℝ, g x * v' x = w * Psi g w := by
    have hfun : (fun x : ℝ => g x * v' x) = fun x : ℝ => w * (g x * Complex.exp (w * x)) := by
      ext x; simp [v']; ring
    rw [hfun, integral_const_mul]
    rfl
  have hR : ∫ x : ℝ, deriv g x * v x = Psi (deriv g) w := rfl
  rw [hL, hR] at h
  have h' : Psi (deriv g) w = - (w * Psi g w) := by
    rw [h]
    ring
  simpa [neg_mul] using h'

/-- Iterated integration by parts: `Ψ_{g^{(k)}}(w) = (-w)^k Ψ_g(w)`. -/
lemma psi_iteratedDeriv {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (k : ℕ) (w : ℂ) :
    Psi (iteratedDeriv k g) w = (-w) ^ k * Psi g w := by
  induction k generalizing g with
  | zero =>
      simp [Psi]
  | succ k ih =>
      have hgd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
      have hgsd : HasCompactSupport (deriv g) := hgs.deriv
      -- rewrite `iteratedDeriv (k+1) g = iteratedDeriv k (deriv g)`
      rw [iteratedDeriv_succ']
      rw [ih hgd hgsd, psi_deriv_ibp hg hgs w]
      rw [pow_succ]
      ring



/-! ## Polynomial differential operators and exact finite vanishing -/

/-- `iteratedDeriv k g` is `C^∞` if `g` is. -/
lemma contDiff_iteratedDeriv_infty {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k g) := by
  induction k generalizing g with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ k ih =>
      rw [iteratedDeriv_succ']
      exact ih (contDiff_infty_iff_deriv.mp hg).2

/-- `iteratedDeriv k g` has compact support if `g` does. -/
lemma hasCompactSupport_iteratedDeriv {g : ℝ → ℂ} (hgs : HasCompactSupport g) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k g) := by
  induction k generalizing g with
  | zero => simpa [iteratedDeriv_zero] using hgs
  | succ k ih =>
      rw [iteratedDeriv_succ']
      exact ih hgs.deriv

/-- The differential operator `P(-d/du)` attached to a polynomial `P`. -/
noncomputable def polyD (P : Polynomial ℂ) (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    P.coeff k * (-1 : ℂ) ^ k * iteratedDeriv k g u

lemma polyD_contDiff {P : Polynomial ℂ} {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (polyD P g) := by
  unfold polyD
  refine ContDiff.sum ?_
  intro k _
  exact contDiff_const.mul (contDiff_iteratedDeriv_infty hg k)

lemma polyD_hasCompactSupport {P : Polynomial ℂ} {g : ℝ → ℂ} (hgs : HasCompactSupport g) :
    HasCompactSupport (polyD P g) := by
  unfold polyD
  have hfun : (fun u : ℝ => ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (-1 : ℂ) ^ k * iteratedDeriv k g u)
      = ∑ k ∈ Finset.range (P.natDegree + 1),
          (fun u : ℝ => P.coeff k * (-1 : ℂ) ^ k * iteratedDeriv k g u) := by
    ext u
    simp [Finset.sum_apply]
  rw [hfun]
  apply HasCompactSupport.finset_sum
  intro k _
  exact (hasCompactSupport_iteratedDeriv hgs k).mul_left
    (f := fun _ : ℝ => P.coeff k * (-1 : ℂ) ^ k)

/-- The Laplace-transform identity `Ψ_{P(-d/du)g}(w) = P(w) Ψ_g(w)`. -/
lemma psi_polyD {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (P : Polynomial ℂ) (w : ℂ) :
    Psi (polyD P g) w = P.eval w * Psi g w := by
  unfold Psi polyD
  let N := P.natDegree + 1
  have hfun : (fun u : ℝ =>
        (∑ k ∈ Finset.range N,
          P.coeff k * (-1 : ℂ) ^ k * iteratedDeriv k g u) * Complex.exp (w * u))
      = fun u : ℝ => ∑ k ∈ Finset.range N,
          P.coeff k * (-1 : ℂ) ^ k *
            (iteratedDeriv k g u * Complex.exp (w * u)) := by
    ext u
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [hfun, integral_finset_sum]
  · have hterm : ∀ k ∈ Finset.range N,
        ∫ u : ℝ, P.coeff k * (-1 : ℂ) ^ k *
          (iteratedDeriv k g u * Complex.exp (w * u))
        = P.coeff k * (-1 : ℂ) ^ k * ((-w) ^ k * Psi g w) := by
      intro k _
      rw [integral_const_mul]
      congr 1
      exact psi_iteratedDeriv hg hgs k w
    rw [Finset.sum_congr rfl hterm]
    have hsum : (∑ k ∈ Finset.range N,
        P.coeff k * (-1 : ℂ) ^ k * ((-w) ^ k * Psi g w))
        = (∑ k ∈ Finset.range N, P.coeff k * w ^ k) * Psi g w := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [show (-w) ^ k = (-1 : ℂ) ^ k * w ^ k by rw [neg_eq_neg_one_mul, mul_pow]]
      have h2 : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
        rw [← mul_pow]
        norm_num
      calc P.coeff k * (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * w ^ k * Psi g w)
          = P.coeff k * w ^ k * Psi g w * (((-1 : ℂ) ^ k) * (-1 : ℂ) ^ k) := by ring
        _ = P.coeff k * w ^ k * Psi g w := by rw [h2, mul_one]
    rw [hsum]
    exact congrArg (fun t : ℂ => t * Psi g w) (Polynomial.eval_eq_sum_range w).symm
  · intro k _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact continuous_const.mul
        ((contDiff_iteratedDeriv_infty hg k).continuous.mul (by fun_prop))
    · have hcs : HasCompactSupport (fun u : ℝ =>
          iteratedDeriv k g u * Complex.exp (w * u)) :=
        (hasCompactSupport_iteratedDeriv hgs k).mul_right
          (f' := fun u : ℝ => Complex.exp (w * u))
      exact hcs.mul_left (f := fun _ : ℝ => P.coeff k * (-1 : ℂ) ^ k)



/-! ## Symmetrising a complex test function to an even real one -/

/-- The even real part `f(u) = 2 Re(g(u) + g(-u))` of a complex test function. -/
noncomputable def realSymm (g : ℝ → ℂ) : ℝ → ℝ :=
  fun u => 2 * (g u + g (-u)).re

lemma realSymm_apply_complex (g : ℝ → ℂ) (u : ℝ) :
    (realSymm g u : ℂ) =
      g u + g (-u) + starRingEnd ℂ (g u) + starRingEnd ℂ (g (-u)) := by
  unfold realSymm
  have h := (Complex.add_conj (g u + g (-u))).symm
  calc ((2 * (g u + g (-u)).re : ℝ) : ℂ)
      = (g u + g (-u)) + starRingEnd ℂ (g u + g (-u)) := h
    _ = g u + g (-u) + starRingEnd ℂ (g u) + starRingEnd ℂ (g (-u)) := by
        rw [map_add]; ring

lemma realSymm_even (g : ℝ → ℂ) : Function.Even (realSymm g) := by
  intro u
  unfold realSymm
  rw [neg_neg]
  ring

lemma realSymm_contDiff {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (realSymm g) := by
  have hsum : ContDiff ℝ ∞ (fun u : ℝ => g u + g (-u)) :=
    hg.add (hg.comp contDiff_neg)
  have hre : ContDiff ℝ ∞ (fun u : ℝ => (g u + g (-u)).re) :=
    (Complex.reCLM.contDiff).comp hsum
  unfold realSymm
  exact contDiff_const.mul hre

lemma realSymm_hasCompactSupport {g : ℝ → ℂ} (hgs : HasCompactSupport g) :
    HasCompactSupport (realSymm g) := by
  have hneg : HasCompactSupport (fun u : ℝ => g (-u)) := by
    have h := hgs.comp_homeomorph (Homeomorph.neg ℝ)
    simpa [Function.comp_def] using h
  have hsum : HasCompactSupport (fun u : ℝ => g u + g (-u)) := hgs.add hneg
  have hcomp : HasCompactSupport
      ((fun z : ℂ => (2 * z.re : ℝ)) ∘ fun u : ℝ => g u + g (-u)) :=
    hsum.comp_left (g := fun z : ℂ => (2 * z.re : ℝ)) (by simp)
  have hreal : realSymm g = fun x : ℝ => 2 * ((g x).re + (g (-x)).re) := by
    funext x
    simp [realSymm, Complex.add_re]
  have hcomp' : HasCompactSupport (fun x : ℝ => 2 * ((g x).re + (g (-x)).re)) := by
    simpa [Function.comp_def, Complex.add_re] using hcomp
  rw [hreal]
  exact hcomp'

lemma psi_comp_neg (g : ℝ → ℂ) (w : ℂ) :
    Psi (fun u : ℝ => g (-u)) w = Psi g (-w) := by
  unfold Psi
  have hf : (fun u : ℝ => g (-u) * Complex.exp (w * u))
      = fun u : ℝ => (fun v : ℝ => g v * Complex.exp ((-w) * v)) (-u) := by
    funext u
    simp only [Complex.ofReal_neg]
    congr 1
    ring
  rw [hf]
  simpa [Psi] using (MeasureTheory.integral_neg_eq_self
    (fun v : ℝ => g v * Complex.exp ((-w) * v)) volume)

lemma psi_conj (g : ℝ → ℂ) (w : ℂ) :
    Psi (fun u : ℝ => starRingEnd ℂ (g u)) w =
      starRingEnd ℂ (Psi g (starRingEnd ℂ w)) := by
  unfold Psi
  rw [← integral_conj]
  congr 1 with u
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 1
  simp [mul_comm]

/-- The symmetric Laplace transform of `realSymm g`. -/
lemma Phi_realSymm {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (s : ℂ) :
    WeilEF.Phi (realSymm g) s =
      Psi g (s - 1 / 2) + Psi g (-(s - 1 / 2)) +
        starRingEnd ℂ (Psi g (starRingEnd ℂ (s - 1 / 2))) +
        starRingEnd ℂ (Psi g (-(starRingEnd ℂ (s - 1 / 2)))) := by
  set w : ℂ := s - 1 / 2
  rw [Phi_eq_Psi_real]
  change Psi (fun u : ℝ => (realSymm g u : ℂ)) w = _
  have hfun : (fun u : ℝ => (realSymm g u : ℂ)) =
      fun u : ℝ => g u + g (-u) + starRingEnd ℂ (g u) + starRingEnd ℂ (g (-u)) := by
    funext u
    exact realSymm_apply_complex g u
  rw [hfun]
  have hgneg : ContDiff ℝ ∞ (fun u : ℝ => g (-u)) := hg.comp contDiff_neg
  have hgsneg : HasCompactSupport (fun u : ℝ => g (-u)) := by
    have h := hgs.comp_homeomorph (Homeomorph.neg ℝ)
    simpa [Function.comp_def] using h
  have hconj : ContDiff ℝ ∞ (fun u : ℝ => starRingEnd ℂ (g u)) :=
    Complex.conjCLE.contDiff.comp hg
  have hcsconj : HasCompactSupport (fun u : ℝ => starRingEnd ℂ (g u)) := by
    have h := hgs.comp_left (g := (starRingEnd ℂ)) (by simp)
    simpa [Function.comp_def] using h
  have hconjneg : ContDiff ℝ ∞ (fun u : ℝ => starRingEnd ℂ (g (-u))) :=
    Complex.conjCLE.contDiff.comp hgneg
  have hcsconjneg : HasCompactSupport (fun u : ℝ => starRingEnd ℂ (g (-u))) := by
    have h := hgsneg.comp_left (g := (starRingEnd ℂ)) (by simp)
    simpa [Function.comp_def] using h
  have integrable_of (k : ℝ → ℂ) (hk : Continuous k) (hks : HasCompactSupport k) :
      Integrable (fun u : ℝ => k u * Complex.exp (w * u)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hk.mul (by fun_prop)
    · exact hks.mul_right (f' := fun u : ℝ => Complex.exp (w * u))
  have hI1 := integrable_of g hg.continuous hgs
  have hI2 := integrable_of (fun u => g (-u)) hgneg.continuous hgsneg
  have hI3 := integrable_of (fun u => starRingEnd ℂ (g u)) hconj.continuous hcsconj
  have hI4 := integrable_of (fun u => starRingEnd ℂ (g (-u))) hconjneg.continuous hcsconjneg
  have hsplit : (fun u : ℝ =>
      (g u + g (-u) + starRingEnd ℂ (g u) + starRingEnd ℂ (g (-u))) * Complex.exp (w * u))
      = fun u : ℝ =>
          g u * Complex.exp (w * u) + g (-u) * Complex.exp (w * u) +
            starRingEnd ℂ (g u) * Complex.exp (w * u) +
            starRingEnd ℂ (g (-u)) * Complex.exp (w * u) := by
    funext u; ring
  have h12 : Integrable (fun u : ℝ => g u * Complex.exp (w * u) +
      g (-u) * Complex.exp (w * u)) := hI1.add hI2
  have h123 : Integrable (fun u : ℝ => g u * Complex.exp (w * u) +
      g (-u) * Complex.exp (w * u) +
      starRingEnd ℂ (g u) * Complex.exp (w * u)) := h12.add hI3
  calc Psi (fun u : ℝ => g u + g (-u) + starRingEnd ℂ (g u) + starRingEnd ℂ (g (-u))) w
      = ∫ u : ℝ, (g u + g (-u) + starRingEnd ℂ (g u) + starRingEnd ℂ (g (-u))) *
          Complex.exp (w * u) := rfl
    _ = ∫ u : ℝ, (g u * Complex.exp (w * u) + g (-u) * Complex.exp (w * u) +
          starRingEnd ℂ (g u) * Complex.exp (w * u) +
          starRingEnd ℂ (g (-u)) * Complex.exp (w * u)) := by rw [hsplit]
    _ = Psi g w + Psi (fun u : ℝ => g (-u)) w +
          Psi (fun u : ℝ => starRingEnd ℂ (g u)) w +
          Psi (fun u : ℝ => starRingEnd ℂ (g (-u))) w := by
        simp only [Psi]
        rw [integral_add h123 hI4, integral_add h12 hI3, integral_add hI1 hI2]
    _ = Psi g w + Psi g (-w) + starRingEnd ℂ (Psi g (starRingEnd ℂ w)) +
          starRingEnd ℂ (Psi g (-(starRingEnd ℂ w))) := by
        have h4 : Psi (fun u : ℝ => starRingEnd ℂ (g (-u))) w =
            starRingEnd ℂ (Psi g (-(starRingEnd ℂ w))) := by
          have h1 := psi_conj (fun u : ℝ => g (-u)) w
          have h2 := psi_comp_neg g (starRingEnd ℂ w)
          rw [h1, h2]
        rw [psi_comp_neg g w, psi_conj g w, h4]



/-! ## Finite interpolation by an even real test function -/

/-- Standard smooth bump supported in `[-2, 2]` and equal to `1` on `[-1, 1]`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

lemma bump_apply_zero : bump 0 = 1 := by
  have h := bump.one_of_mem_closedBall (x := (0 : ℝ)) (by simpa using bump.rIn_pos.le)
  simpa using h

lemma bump_integral_pos : 0 < ∫ u : ℝ, bump u := by
  refine bump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := 0) bump.hasCompactSupport (fun u => bump.nonneg) ?_
  rw [bump_apply_zero]
  norm_num

lemma psi_const_mul (c : ℂ) (g : ℝ → ℂ) (w : ℂ) :
    Psi (fun u : ℝ => c * g u) w = c * Psi g w := by
  unfold Psi
  have hfun : (fun u : ℝ => c * g u * Complex.exp (w * u))
      = fun u : ℝ => c * (g u * Complex.exp (w * u)) := by
    funext u; ring
  rw [hfun, integral_const_mul]

/-- The polynomial with roots `R`, `∏_{r∈R} (X - r)`. -/
noncomputable def rootPoly (R : Finset ℂ) : Polynomial ℂ :=
  ∏ r ∈ R, (Polynomial.X - Polynomial.C r)

lemma eval_rootPoly (R : Finset ℂ) (w : ℂ) :
    (rootPoly R).eval w = ∏ r ∈ R, (w - r) := by
  simp [rootPoly, Polynomial.eval_prod]

lemma eval_rootPoly_eq_zero_of_mem {R : Finset ℂ} {r : ℂ} (hr : r ∈ R) :
    (rootPoly R).eval r = 0 := by
  rw [eval_rootPoly]
  exact Finset.prod_eq_zero hr (by simp)

lemma eval_rootPoly_ne_zero_of_not_mem {R : Finset ℂ} {w : ℂ} (hw : w ∉ R) :
    (rootPoly R).eval w ≠ 0 := by
  rw [eval_rootPoly]
  intro hprod
  have hzero := Finset.prod_eq_zero_iff.mp hprod
  obtain ⟨r, hr, hwr⟩ := hzero
  exact hw (sub_eq_zero.mp hwr ▸ hr)

/-- Finite interpolation: given an off-line, non-real zero `ρ₀` and a finite set `E` of
nontrivial zeros invariant under `z ↦ 1 - z` and `z ↦ conj z` and disjoint from the
four-point orbit of `ρ₀`, there is an even real `C^∞` compactly supported test function
`f` with `Φ_f(ρ₀) = i` and `Φ_f(z) = 0` for every `z ∈ E`. -/
theorem exists_evenRealTest_interp_finite
    (ρ₀ : ℂ) (hρ₀ : NontrivialZero ρ₀) (hre : ρ₀.re ≠ 1 / 2) (him : ρ₀.im ≠ 0)
    (E : Finset ℂ) (hE : ∀ z ∈ E, NontrivialZero z)
    (hEsym : ∀ z ∈ E, starRingEnd ℂ z ∈ E)
    (hEone : ∀ z ∈ E, 1 - z ∈ E)
    (hEdisj : ∀ z ∈ E, z ≠ ρ₀ ∧ z ≠ starRingEnd ℂ ρ₀ ∧ z ≠ 1 - ρ₀ ∧
      z ≠ 1 - starRingEnd ℂ ρ₀) :
    ∃ f : ℝ → ℝ, EvenRealTest f ∧ WeilEF.Phi f ρ₀ = Complex.I ∧
      ∀ z ∈ E, WeilEF.Phi f z = 0 := by
  set w₀ : ℂ := ρ₀ - 1 / 2 with hw₀def
  have hw₀_ne_zero : w₀ ≠ 0 := by
    intro h
    have him' : w₀.im = 0 := by rw [h]; simp
    simp [hw₀def] at him'
    exact him him'
  have hw₀_ne_conj : w₀ ≠ starRingEnd ℂ w₀ := by
    intro h
    have him' : w₀.im = 0 := Complex.conj_eq_iff_im.mp h.symm
    simp [hw₀def] at him'
    exact him him'
  have hw₀_ne_neg_conj : w₀ ≠ -starRingEnd ℂ w₀ := by
    intro h
    have hre' : w₀.re = 0 := by
      have h' := congrArg Complex.re h
      simp at h'
      linarith
    simp [hw₀def] at hre'
    exact hre (by linarith)
  -- the complex bump-modulated test function
  let g0 : ℝ → ℂ := fun u => (bump u : ℂ) * Complex.exp (-w₀ * u)
  have hg0_contDiff : ContDiff ℝ ∞ g0 := by
    have hb : ContDiff ℝ ∞ (fun u : ℝ => (bump u : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp bump.contDiff
    have hlin : ContDiff ℝ ∞ (fun u : ℝ => -w₀ * (u : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    have hexp : ContDiff ℝ ∞ (fun u : ℝ => Complex.exp (-w₀ * u)) :=
      Complex.contDiff_exp.comp hlin
    exact hb.mul hexp
  have hg0_cs : HasCompactSupport g0 := by
    have h1 : HasCompactSupport (fun u : ℝ => (bump u : ℂ)) :=
      bump.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
    exact h1.mul_right (f' := fun u : ℝ => Complex.exp (-w₀ * u))
  have hpsi0_w₀ : Psi g0 w₀ = ((∫ u : ℝ, bump u : ℝ) : ℂ) := by
    unfold Psi
    have hfun : (fun u : ℝ => g0 u * Complex.exp (w₀ * u))
        = fun u : ℝ => ((bump u : ℝ) : ℂ) := by
      funext u
      dsimp [g0]
      rw [mul_assoc, ← Complex.exp_add]
      simp
    rw [hfun]
    exact integral_ofReal
  have hpsi0_w₀_ne : Psi g0 w₀ ≠ 0 := by
    rw [hpsi0_w₀]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt bump_integral_pos)
  -- the finite root set in the `w = s - 1/2` variable
  let Ew : Finset ℂ := E.image (fun z : ℂ => z - 1 / 2)
  let R : Finset ℂ := insert (-w₀) (insert (starRingEnd ℂ w₀) (insert (-(starRingEnd ℂ w₀)) Ew))
  have hw₀_not_mem_R : w₀ ∉ R := by
    intro hmem
    simp only [R, Ew, Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h | h | h | ⟨z, hz, hzeq⟩
    · apply hw₀_ne_zero
      have h2 : (2 : ℂ) * w₀ = 0 := by
        have h' : w₀ + w₀ = 0 := by
          nth_rewrite 2 [h]
          ring
        simpa [two_mul] using h'
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · exact hw₀_ne_conj h
    · exact hw₀_ne_neg_conj h
    · apply (hEdisj z hz).1
      have := congrArg (fun t : ℂ => t + 1 / 2) hzeq
      simpa [hw₀def] using this
  let Q : Polynomial ℂ := rootPoly R
  have hQ_w₀_ne : Q.eval w₀ ≠ 0 := by
    exact eval_rootPoly_ne_zero_of_not_mem hw₀_not_mem_R
  -- the normalized complex test function
  let c : ℂ := Complex.I / (Q.eval w₀ * Psi g0 w₀)
  let g : ℝ → ℂ := fun u => c * polyD Q g0 u
  have hg_contDiff : ContDiff ℝ ∞ g := by
    exact contDiff_const.mul (polyD_contDiff hg0_contDiff)
  have hg_cs : HasCompactSupport g := by
    have hbase : HasCompactSupport (polyD Q g0) := polyD_hasCompactSupport hg0_cs
    have h := hbase.comp_left (g := fun z : ℂ => c * z) (by simp)
    simpa [g, Function.comp_def] using h
  -- the resulting even real test function
  let f : ℝ → ℝ := realSymm g
  have hf : EvenRealTest f :=
    ⟨realSymm_contDiff hg_contDiff, realSymm_hasCompactSupport hg_cs, realSymm_even g⟩
  refine ⟨f, hf, ?_, ?_⟩
  · -- value at the target
    have hsym := Phi_realSymm hg_contDiff hg_cs ρ₀
    have hw : ρ₀ - 1 / 2 = w₀ := rfl
    rw [hsym, hw]
    have hPsi_g : ∀ w : ℂ, Psi g w = c * Q.eval w * Psi g0 w := by
      intro w
      have h1 := psi_polyD hg0_contDiff hg0_cs Q w
      calc Psi g w = Psi (fun u : ℝ => c * polyD Q g0 u) w := rfl
        _ = c * Psi (polyD Q g0) w := psi_const_mul c _ w
        _ = c * (Q.eval w * Psi g0 w) := by rw [h1]
        _ = c * Q.eval w * Psi g0 w := by ring
    have hnegw_mem : -w₀ ∈ R := Finset.mem_insert_self _ _
    have hconjw_mem : starRingEnd ℂ w₀ ∈ R :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hnegconjw_mem : -(starRingEnd ℂ w₀) ∈ R :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hroot_neg : Q.eval (-w₀) = 0 := eval_rootPoly_eq_zero_of_mem hnegw_mem
    have hroot_conj : Q.eval (starRingEnd ℂ w₀) = 0 :=
      eval_rootPoly_eq_zero_of_mem hconjw_mem
    have hroot_negconj : Q.eval (-(starRingEnd ℂ w₀)) = 0 :=
      eval_rootPoly_eq_zero_of_mem hnegconjw_mem
    rw [hPsi_g w₀, hPsi_g (-w₀), hPsi_g (starRingEnd ℂ w₀), hPsi_g (-(starRingEnd ℂ w₀)),
      hroot_neg, hroot_conj, hroot_negconj]
    have hc : c * Q.eval w₀ * Psi g0 w₀ = Complex.I := by
      simp only [c]
      field_simp [hQ_w₀_ne, hpsi0_w₀_ne]
    rw [hc]
    simp
  · -- exact vanishing at the finite symmetric set
    intro z hz
    have hsym := Phi_realSymm hg_contDiff hg_cs z
    rw [hsym]
    have hPsi_g : ∀ w : ℂ, Psi g w = c * Q.eval w * Psi g0 w := by
      intro w
      have h1 := psi_polyD hg0_contDiff hg0_cs Q w
      calc Psi g w = Psi (fun u : ℝ => c * polyD Q g0 u) w := rfl
        _ = c * Psi (polyD Q g0) w := psi_const_mul c _ w
        _ = c * (Q.eval w * Psi g0 w) := by rw [h1]
        _ = c * Q.eval w * Psi g0 w := by ring
    have hmem : z - 1 / 2 ∈ R := by
      have h1 : z - 1 / 2 ∈ Ew := Finset.mem_image.mpr ⟨z, hz, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem h1))
    have hmem_neg : -(z - 1 / 2) ∈ R := by
      have hz1 : 1 - z ∈ E := hEone z hz
      have h2 : (1 - z) - 1 / 2 ∈ Ew := Finset.mem_image.mpr ⟨1 - z, hz1, rfl⟩
      have heq : (1 - z) - 1 / 2 = -(z - 1 / 2) := by ring
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem h2))
    have hmem_conj : starRingEnd ℂ (z - 1 / 2) ∈ R := by
      have hzc : starRingEnd ℂ z ∈ E := hEsym z hz
      have h2 : starRingEnd ℂ z - 1 / 2 ∈ Ew :=
        Finset.mem_image.mpr ⟨starRingEnd ℂ z, hzc, rfl⟩
      have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
        exact Complex.conj_ofReal _
      have heq : starRingEnd ℂ z - 1 / 2 = starRingEnd ℂ (z - 1 / 2) := by
        rw [map_sub, hhalf]
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem h2))
    have hmem_negconj : -(starRingEnd ℂ (z - 1 / 2)) ∈ R := by
      have hz1 : 1 - z ∈ E := hEone z hz
      have hzc : starRingEnd ℂ (1 - z) ∈ E := hEsym (1 - z) hz1
      have h2 : starRingEnd ℂ (1 - z) - 1 / 2 ∈ Ew :=
        Finset.mem_image.mpr ⟨starRingEnd ℂ (1 - z), hzc, rfl⟩
      have hc : starRingEnd ℂ (1 - z) = 1 - starRingEnd ℂ z := by simp
      have heq : starRingEnd ℂ (1 - z) - 1 / 2 = -(starRingEnd ℂ (z - 1 / 2)) := by
        rw [hc, map_sub]
        have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
          exact Complex.conj_ofReal _
        rw [hhalf]
        ring
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem h2))
    have hroot1 : Q.eval (z - 1 / 2) = 0 := eval_rootPoly_eq_zero_of_mem hmem
    have hroot2 : Q.eval (-(z - 1 / 2)) = 0 := eval_rootPoly_eq_zero_of_mem hmem_neg
    have hroot3 : Q.eval (starRingEnd ℂ (z - 1 / 2)) = 0 := eval_rootPoly_eq_zero_of_mem hmem_conj
    have hroot4 : Q.eval (-(starRingEnd ℂ (z - 1 / 2))) = 0 :=
      eval_rootPoly_eq_zero_of_mem hmem_negconj
    rw [hPsi_g (z - 1 / 2), hPsi_g (-(z - 1 / 2)),
      hPsi_g (starRingEnd ℂ (z - 1 / 2)), hPsi_g (-(starRingEnd ℂ (z - 1 / 2))),
      hroot1, hroot2, hroot3, hroot4]
    simp

end WeilIsolation
