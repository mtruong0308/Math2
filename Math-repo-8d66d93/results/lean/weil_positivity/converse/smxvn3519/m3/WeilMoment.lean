import WeilEFBase
import TargetA

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilMoment

open WeilEF

/-! # Moment / Taylor-coefficient positivity for the Weil quadratic form

This file develops the "Taylor coefficient" (derivative) direction on the zero side of
Weil's criterion.  For an even real test function `f`, the derivatives `f^{(2k)}` are
again even real test functions, and

  `Phi (iteratedDeriv (2*k) f) s = (s - 1/2)^(2*k) * Phi f s`.

Consequently `Q(f^{(2k)}) = sum_rho (rho - 1/2)^(4k) (Phi f rho)^2`, i.e. the Weil
quadratic form evaluated on derivatives computes the even moments of the spectral
variable `z_rho = (rho - 1/2)^2`.  Polarising over finite  real linear combinations of
derivatives gives **positive semidefiniteness of the Hankel matrix**
`(weilMoment f (i+j))_{i,j}` of the zero moments.  This is proved unconditionally from
`WeilPositivity` and the (unconditional in the contour development) `WeilConvergence`.

The last section states a precise separation hypothesis `MomentSeparation` (an off-line,
non-real zero produces a negative value of one of these moment quadratic forms) and
proves `MomentSeparation -> WeilConverse`.  Classically `MomentSeparation` is Weil's
Paley--Wiener peak construction.
-/

/-! ## Smooth compactly supported and even test-function algebra -/

lemma contDiff_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]
  exact hf.iterate_deriv k

lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv

lemma even_iteratedDeriv {f : ℝ → ℝ} (hf : Function.Even f) {k : ℕ} (hk : Even k) :
    Function.Even (iteratedDeriv k f) := by
  intro u
  have hcomp : (fun x : ℝ => f (-x)) = f := by
    funext x
    exact hf x
  have h := iteratedDeriv_comp_neg (𝕜 := ℝ) (F := ℝ) k f u
  rw [hcomp] at h
  have hsign : ((-1 : ℝ) ^ k) = 1 := hk.neg_one_pow
  rw [hsign, one_smul] at h
  exact h.symm

lemma evenRealTest_add {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) :
    EvenRealTest (f + g) := by
  refine ⟨hf.contDiff.add hg.contDiff, ?_, ?_⟩
  · simpa [Pi.add_apply] using
      (HasCompactSupport.add hf.compact_support hg.compact_support)
  · intro u
    simp [Pi.add_apply, hf.even u, hg.even u]

lemma evenRealTest_smul (c : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    EvenRealTest (c • f) := by
  refine ⟨hf.contDiff.const_smul c, ?_, ?_⟩
  · have h := hf.compact_support.smul_right (f' := fun _ : ℝ => c)
    have heq : (f • fun _ : ℝ => c) = c • f := by
      ext u
      simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    rwa [heq] at h
  · intro u
    simp [Pi.smul_apply, hf.even u]

lemma evenRealTest_sub {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) :
    EvenRealTest (f - g) := by
  have h : f - g = f + (-1 : ℝ) • g := by
    ext u
    simp [sub_eq_add_neg]
  rw [h]
  exact evenRealTest_add hf (evenRealTest_smul (-1) hg)

lemma evenRealTest_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, EvenRealTest (f i)) :
    EvenRealTest (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨contDiff_const, ?_, ?_⟩
      · have h0 : HasCompactSupport (0 : ℝ → ℝ) :=
          HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)
        simpa using h0
      · intro u
        simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact evenRealTest_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma evenRealTest_iteratedDeriv_two_mul {f : ℝ → ℝ} (hf : EvenRealTest f) (k : ℕ) :
    EvenRealTest (iteratedDeriv (2 * k) f) := by
  refine ⟨contDiff_iteratedDeriv hf.contDiff (2 * k),
    hasCompactSupport_iteratedDeriv hf.compact_support (2 * k), ?_⟩
  exact even_iteratedDeriv hf.even ⟨k, by ring⟩

/-! ## Linearity of `Phi` and the derivative identity -/

lemma Phi_zero_fun (s : ℂ) : Phi (0 : ℝ → ℝ) s = 0 := by
  simp [Phi]

lemma Phi_add {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) (s : ℂ) :
    Phi (f + g) s = Phi f s + Phi g s := by
  simp only [Phi, Pi.add_apply, Complex.ofReal_add, add_mul]
  exact integral_add (integrable_Phi_integrand hf s) (integrable_Phi_integrand hg s)

lemma Phi_smul (c : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    Phi (c • f) s = (c : ℂ) * Phi f s := by
  simp only [Phi, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [← integral_const_mul]
  congr 1
  ext u
  ring

/-- Integration by parts: `Φ(f', s) = -(s - 1/2) Φ(f, s)` for smooth compactly supported
real `f`. -/
lemma Phi_deriv_eq {f : ℝ → ℝ} (hcd : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (s : ℂ) :
    Phi (deriv f) s = (-(s - 1 / 2)) * Phi f s := by
  set c : ℂ := s - 1 / 2
  have hfd : Differentiable ℝ f := hcd.differentiable (by simp)
  have hu_deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => (f x : ℂ)) ((deriv f u : ℝ) : ℂ) u := by
    intro u
    exact HasDerivAt.ofReal_comp (hfd u).hasDerivAt
  have hv_deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
      (c * Complex.exp (c * (u : ℂ))) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c u := by
      simpa using ((hasDerivAt_id u).ofReal_comp).const_mul c
    simpa [mul_comm] using h1.cexp
  have hfc : Continuous (fun u : ℝ => (f u : ℂ)) := Complex.continuous_ofReal.comp hcd.continuous
  have hfdc : Continuous (fun u : ℝ => ((deriv f u : ℝ) : ℂ)) := by
    have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hcd).2
    exact Complex.continuous_ofReal.comp h1.continuous
  have hsupp_u : HasCompactSupport (fun u : ℝ => (f u : ℂ)) :=
    HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) hcs (by simp)
  have hsupp_u' : HasCompactSupport (fun u : ℝ => ((deriv f u : ℝ) : ℂ)) := by
    have h1 : HasCompactSupport (deriv f) := hcs.deriv
    exact HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) h1 (by simp)
  have hexp_c : Continuous (fun u : ℝ => Complex.exp (c * (u : ℂ))) := by fun_prop
  have hint1 : Integrable (fun u : ℝ => (f u : ℂ) * (c * Complex.exp (c * (u : ℂ)))) :=
    (hfc.mul (hexp_c.const_mul c)).integrable_of_hasCompactSupport
      (hsupp_u.mul_right (f' := fun u : ℝ => c * Complex.exp (c * (u : ℂ))))
  have hint2 : Integrable (fun u : ℝ => ((deriv f u : ℝ) : ℂ) * Complex.exp (c * (u : ℂ))) :=
    (hfdc.mul hexp_c).integrable_of_hasCompactSupport
      (hsupp_u'.mul_right (f' := fun u : ℝ => Complex.exp (c * (u : ℂ))))
  have hint0 : Integrable (fun u : ℝ => (f u : ℂ) * Complex.exp (c * (u : ℂ))) :=
    (hfc.mul hexp_c).integrable_of_hasCompactSupport
      (hsupp_u.mul_right (f' := fun u : ℝ => Complex.exp (c * (u : ℂ))))
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => (f x : ℂ))
    (u' := fun x : ℝ => ((deriv f x : ℝ) : ℂ))
    (v := fun x : ℝ => Complex.exp (c * (x : ℂ)))
    (v' := fun x : ℝ => c * Complex.exp (c * (x : ℂ)))
    (fun x _ => hu_deriv x) (fun x _ => hv_deriv x) hint1 hint2 hint0
  have hleft : (∫ x : ℝ, (f x : ℂ) * (c * Complex.exp (c * (x : ℂ)))) =
      c * Phi f s := by
    simp only [Phi]
    rw [← integral_const_mul]
    congr 1 with u
    ring
  have hright : (∫ x : ℝ, ((deriv f x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ))) =
      Phi (deriv f) s := rfl
  rw [hleft, hright] at hibp
  have hval : Phi (deriv f) s = -(c * Phi f s) := by linear_combination hibp
  calc Phi (deriv f) s = -(c * Phi f s) := hval
    _ = (-(s - 1 / 2)) * Phi f s := by simp only [c]; ring

lemma Phi_iteratedDeriv {f : ℝ → ℝ} (hf : EvenRealTest f) (k : ℕ) (s : ℂ) :
    Phi (iteratedDeriv k f) s = (-(s - 1 / 2)) ^ k * Phi f s := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
      rw [iteratedDeriv_succ,
        Phi_deriv_eq (contDiff_iteratedDeriv hf.contDiff k)
          (hasCompactSupport_iteratedDeriv hf.compact_support k) s, ih]
      ring

lemma neg_pow_two_mul (z : ℂ) (k : ℕ) : (-z) ^ (2 * k) = z ^ (2 * k) := by
  rw [pow_mul (-z) 2 k, pow_mul z 2 k]
  congr 1
  ring

lemma Phi_iteratedDeriv_two_mul {f : ℝ → ℝ} (hf : EvenRealTest f) (k : ℕ) (s : ℂ) :
    Phi (iteratedDeriv (2 * k) f) s = (s - 1 / 2) ^ (2 * k) * Phi f s := by
  rw [Phi_iteratedDeriv hf (2 * k) s, neg_pow_two_mul]

/-! ## Finite derivative combinations and moments -/

noncomputable def linComb {N : ℕ} (c : Fin (N + 1) → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  ∑ i : Fin (N + 1), c i • iteratedDeriv (2 * (i : ℕ)) f

lemma linComb_evenRealTest {N : ℕ} (c : Fin (N + 1) → ℝ) {f : ℝ → ℝ}
    (hf : EvenRealTest f) : EvenRealTest (linComb c f) := by
  unfold linComb
  refine evenRealTest_sum Finset.univ ?_
  intro i _
  exact evenRealTest_smul (c i) (evenRealTest_iteratedDeriv_two_mul hf i)

lemma Phi_linComb {N : ℕ} (c : Fin (N + 1) → ℝ) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (z : ℂ) :
    Phi (linComb c f) z =
      (∑ i : Fin (N + 1), (c i : ℂ) * (z - 1 / 2) ^ (2 * (i : ℕ))) * Phi f z := by
  unfold linComb
  induction (Finset.univ : Finset (Fin (N + 1))) using Finset.induction_on with
  | empty =>
      simp [Phi_zero_fun]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have h_even_rest : EvenRealTest (∑ i ∈ t, c i • iteratedDeriv (2 * (i : ℕ)) f) := by
        refine evenRealTest_sum t ?_
        intro i _
        exact evenRealTest_smul (c i) (evenRealTest_iteratedDeriv_two_mul hf i)
      have h_even_a : EvenRealTest (c a • iteratedDeriv (2 * (a : ℕ)) f) :=
        evenRealTest_smul (c a) (evenRealTest_iteratedDeriv_two_mul hf a)
      rw [Phi_add h_even_a h_even_rest z]
      have ih' : Phi (∑ i ∈ t, c i • iteratedDeriv (2 * (i : ℕ)) f) z =
          (∑ i ∈ t, (c i : ℂ) * (z - 1 / 2) ^ (2 * (i : ℕ))) * Phi f z := by
        simpa [linComb] using ih
      rw [Phi_smul (c a) (iteratedDeriv (2 * (a : ℕ)) f) z,
        Phi_iteratedDeriv_two_mul hf (a : ℕ) z, ih', Finset.sum_insert ha]
      ring

lemma Qtrunc_iteratedDeriv_two_mul {f : ℝ → ℝ} (hf : EvenRealTest f) (k : ℕ) (T : ℝ) :
    Qtrunc (iteratedDeriv (2 * k) f) T =
      ∑ ρ ∈ zeroSet T, ((ρ - 1 / 2) ^ (4 * k)) * (Phi f ρ) ^ 2 := by
  simp only [Qtrunc]
  refine Finset.sum_congr rfl ?_
  intro ρ _
  rw [Phi_iteratedDeriv_two_mul hf k ρ, mul_pow, ← pow_mul]
  congr 2
  ring

noncomputable def momentSum (f : ℝ → ℝ) (n : ℕ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ zeroSet T, ((ρ - 1 / 2) ^ (2 * n)) * (Phi f ρ) ^ 2

noncomputable def bilinQ (f g : ℝ → ℝ) : ℝ :=
  (WeilQ (f + g) - WeilQ (f - g)) / 4

noncomputable def weilMoment (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  bilinQ f (iteratedDeriv (2 * n) f)

lemma Qtrunc_add_sub {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) (T : ℝ) :
    Qtrunc (f + g) T - Qtrunc (f - g) T =
      4 * ∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ := by
  have h1 : ∀ ρ : ℂ, Phi (f + g) ρ = Phi f ρ + Phi g ρ := fun ρ => Phi_add hf hg ρ
  have h2 : ∀ ρ : ℂ, Phi (f - g) ρ = Phi f ρ - Phi g ρ := by
    intro ρ
    have hsub : f - g = f + (-1 : ℝ) • g := by
      ext u; simp [sub_eq_add_neg]
    rw [hsub, Phi_add hf (evenRealTest_smul (-1) hg), Phi_smul]
    simp [sub_eq_add_neg]
  simp only [Qtrunc, h1, h2]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ρ _
  ring

lemma tendsto_bilinQ {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g)
    (hconv : WeilConvergence) :
    Tendsto (fun T : ℝ => (∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ).re) atTop (𝓝 (bilinQ f g)) := by
  have hfg : EvenRealTest (f + g) := evenRealTest_add hf hg
  have hfm : EvenRealTest (f - g) := evenRealTest_sub hf hg
  obtain ⟨Lp, hLp⟩ := hconv (f + g) hfg
  obtain ⟨Lm, hLm⟩ := hconv (f - g) hfm
  have h1 : Tendsto (fun T : ℝ => (Qtrunc (f + g) T).re) atTop (𝓝 (WeilQ (f + g))) := by
    rw [WeilQ_eq_of_tendsto hLp]
    exact hLp
  have h2 : Tendsto (fun T : ℝ => (Qtrunc (f - g) T).re) atTop (𝓝 (WeilQ (f - g))) := by
    rw [WeilQ_eq_of_tendsto hLm]
    exact hLm
  have h3 := (h1.sub h2).div_const 4
  refine h3.congr (fun T => ?_)
  have h := congrArg Complex.re (Qtrunc_add_sub hf hg T)
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_sum] at h
  simp only [Complex.re_sum, Complex.mul_re]
  norm_num at h ⊢
  rw [h]
  ring

lemma tendsto_momentSum {f : ℝ → ℝ} (hf : EvenRealTest f) (n : ℕ)
    (hconv : WeilConvergence) :
    Tendsto (fun T : ℝ => (momentSum f n T).re) atTop (𝓝 (weilMoment f n)) := by
  have hg : EvenRealTest (iteratedDeriv (2 * n) f) := evenRealTest_iteratedDeriv_two_mul hf n
  have h := tendsto_bilinQ hf hg hconv
  refine h.congr (fun T => ?_)
  simp only [momentSum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro ρ _
  rw [Phi_iteratedDeriv_two_mul hf n ρ]
  ring

lemma Qtrunc_linComb {N : ℕ} (c : Fin (N + 1) → ℝ) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    Qtrunc (linComb c f) T =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        ((c i * c j : ℝ) : ℂ) * momentSum f ((i : ℕ) + (j : ℕ)) T := by
  have hPhi : ∀ ρ : ℂ, Phi (linComb c f) ρ =
      ∑ i : Fin (N + 1), (c i : ℂ) * ((ρ - 1 / 2) ^ (2 * (i : ℕ)) * Phi f ρ) := by
    intro ρ
    rw [Phi_linComb c hf ρ, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  simp only [Qtrunc, momentSum]
  calc
    (∑ ρ ∈ zeroSet T, (Phi (linComb c f) ρ) ^ 2)
        = ∑ ρ ∈ zeroSet T, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            ((c i * c j : ℝ) : ℂ) *
              (((ρ - 1 / 2) ^ (2 * ((i : ℕ) + (j : ℕ)))) * (Phi f ρ) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro ρ _
          rw [hPhi ρ, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          have hpow : (ρ - 1 / 2) ^ (2 * (i : ℕ)) * (ρ - 1 / 2) ^ (2 * (j : ℕ)) =
              (ρ - 1 / 2) ^ (2 * ((i : ℕ) + (j : ℕ))) := by
            rw [← pow_add]
            congr 1
            ring
          calc
            ((c i : ℂ) * ((ρ - 1 / 2) ^ (2 * (i : ℕ)) * Phi f ρ)) *
                ((c j : ℂ) * ((ρ - 1 / 2) ^ (2 * (j : ℕ)) * Phi f ρ))
                = (c i : ℂ) * (c j : ℂ) *
                    (((ρ - 1 / 2) ^ (2 * (i : ℕ)) * (ρ - 1 / 2) ^ (2 * (j : ℕ))) *
                      (Phi f ρ) ^ 2) := by ring
            _ = (c i : ℂ) * (c j : ℂ) *
                    (((ρ - 1 / 2) ^ (2 * ((i : ℕ) + (j : ℕ)))) * (Phi f ρ) ^ 2) := by
                  rw [hpow]
            _ = ((c i * c j : ℝ) : ℂ) *
                    (((ρ - 1 / 2) ^ (2 * ((i : ℕ) + (j : ℕ)))) * (Phi f ρ) ^ 2) := by
                  rw [Complex.ofReal_mul]
    _ = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          ((c i * c j : ℝ) : ℂ) * momentSum f ((i : ℕ) + (j : ℕ)) T := by
          simp only [momentSum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.sum_comm]

theorem weilQ_linComb {N : ℕ} (c : Fin (N + 1) → ℝ) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (hconv : WeilConvergence) :
    WeilQ (linComb c f) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        c i * c j * weilMoment f ((i : ℕ) + (j : ℕ)) := by
  have hg : EvenRealTest (linComb c f) := linComb_evenRealTest c hf
  obtain ⟨L, hL⟩ := hconv (linComb c f) hg
  have hQ : WeilQ (linComb c f) = L := WeilQ_eq_of_tendsto hL
  have hlim : Tendsto (fun T : ℝ => (Qtrunc (linComb c f) T).re) atTop
      (𝓝 (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        c i * c j * weilMoment f ((i : ℕ) + (j : ℕ)))) := by
    have hre : ∀ T : ℝ, (Qtrunc (linComb c f) T).re =
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          c i * c j * (momentSum f ((i : ℕ) + (j : ℕ)) T).re := by
      intro T
      rw [Qtrunc_linComb c hf T, Complex.re_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsum : Tendsto (fun T : ℝ =>
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          c i * c j * (momentSum f ((i : ℕ) + (j : ℕ)) T).re) atTop
        (𝓝 (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          c i * c j * weilMoment f ((i : ℕ) + (j : ℕ)))) := by
      exact tendsto_finsetSum Finset.univ (fun i _ =>
        tendsto_finsetSum Finset.univ (fun j _ =>
          (tendsto_momentSum hf ((i : ℕ) + (j : ℕ)) hconv).const_mul (c i * c j)))
    exact hsum.congr (fun T => (hre T).symm)
  rw [hQ]
  exact tendsto_nhds_unique hL hlim

/-- **Hankel positivity of the zero moments.**  Weil positivity implies that for every
even real test `f` the infinite Hankel matrix of moments `weilMoment f (i+j)` is positive
semidefinite. -/
theorem hankel_posSemidef (hpos : WeilPositivity) (hconv : WeilConvergence)
    {f : ℝ → ℝ} (hf : EvenRealTest f) (N : ℕ) (c : Fin (N + 1) → ℝ) :
    0 ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      c i * c j * weilMoment f ((i : ℕ) + (j : ℕ)) := by
  have hg : EvenRealTest (linComb c f) := linComb_evenRealTest c hf
  obtain ⟨L, hL⟩ := hconv (linComb c f) hg
  have hnonneg : 0 ≤ WeilQ (linComb c f) := by
    rw [WeilQ_eq_of_tendsto hL]
    exact hpos (linComb c f) L hg hL
  rwa [weilQ_linComb c hf hconv] at hnonneg

lemma momentSum_zero (f : ℝ → ℝ) (T : ℝ) : momentSum f 0 T = Qtrunc f T := by
  simp [momentSum, Qtrunc]

theorem weilMoment_zero_eq {f : ℝ → ℝ} (hf : EvenRealTest f) (hconv : WeilConvergence) :
    weilMoment f 0 = WeilQ f := by
  obtain ⟨L, hL⟩ := hconv f hf
  have h1 : Tendsto (fun T : ℝ => (momentSum f 0 T).re) atTop (𝓝 (weilMoment f 0)) :=
    tendsto_momentSum hf 0 hconv
  have h2 : Tendsto (fun T : ℝ => (momentSum f 0 T).re) atTop (𝓝 (WeilQ f)) := by
    rw [WeilQ_eq_of_tendsto hL]
    simpa [IsWeilLimit, momentSum_zero] using hL
  exact tendsto_nhds_unique h1 h2

theorem weilMoment_zero_nonneg (hpos : WeilPositivity) (hconv : WeilConvergence)
    {f : ℝ → ℝ} (hf : EvenRealTest f) : 0 ≤ weilMoment f 0 := by
  rw [weilMoment_zero_eq hf hconv]
  obtain ⟨L, hL⟩ := hconv f hf
  rw [WeilQ_eq_of_tendsto hL]
  exact hpos f L hf hL

/-- The derivative moments `weilMoment f (2k)` are nonnegative (diagonal entry of the
Hankel matrix). -/
theorem weilMoment_two_mul_nonneg (hpos : WeilPositivity) (hconv : WeilConvergence)
    {f : ℝ → ℝ} (hf : EvenRealTest f) (k : ℕ) :
    0 ≤ weilMoment f (2 * k) := by
  let idx : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have h := hankel_posSemidef hpos hconv hf k
    (fun i : Fin (k + 1) => if i = idx then (1 : ℝ) else 0)
  have hinner : ∀ i : Fin (k + 1),
      (∑ j : Fin (k + 1),
        (if i = idx then (1 : ℝ) else 0) * (if j = idx then (1 : ℝ) else 0) *
          weilMoment f ((i : ℕ) + (j : ℕ)))
      = if i = idx then weilMoment f ((i : ℕ) + (i : ℕ)) else 0 := by
    intro i
    by_cases hi : i = idx
    · rw [hi]
      simp only [if_true, one_mul]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    · simp [hi]
  have hsum : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      (if i = idx then (1 : ℝ) else 0) * (if j = idx then (1 : ℝ) else 0) *
        weilMoment f ((i : ℕ) + (j : ℕ))) = weilMoment f (2 * k) := by
    rw [Finset.sum_congr rfl (fun i _ => hinner i)]
    rw [Finset.sum_eq_single idx]
    · have hidx : (idx : ℕ) = k := rfl
      simp [hidx, two_mul]
    · intro i _ hi
      simp [hi]
    · simp
  rwa [hsum] at h

/-- The infinite Hankel moment condition: all finite Hankel forms of the moments
`weilMoment f (i+j)` are positive semidefinite. -/
def HankelPositivity : Prop :=
  ∀ (f : ℝ → ℝ), EvenRealTest f → ∀ (N : ℕ) (c : Fin (N + 1) → ℝ),
    0 ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      c i * c j * weilMoment f ((i : ℕ) + (j : ℕ))

/-- Under `WeilConvergence`, Weil positivity is equivalent to `HankelPositivity`. -/
theorem hankelPositivity_iff_weilPositivity (hconv : WeilConvergence) :
    HankelPositivity ↔ WeilPositivity := by
  constructor
  · intro hH f L hf hL
    have h0 := hH f hf 0 (fun _ => 1)
    have hsum : (∑ i : Fin (0 + 1), ∑ j : Fin (0 + 1),
        (1 : ℝ) * 1 * weilMoment f ((i : ℕ) + (j : ℕ))) = weilMoment f 0 := by
      simp
    rw [hsum] at h0
    rw [← WeilQ_eq_of_tendsto hL, ← weilMoment_zero_eq hf hconv]
    exact h0
  · intro hpos f hf N c
    exact hankel_posSemidef hpos hconv hf N c

theorem weilMoment_two_mul_eq_WeilQ {f : ℝ → ℝ} (hf : EvenRealTest f) (k : ℕ) :
    weilMoment f (2 * k) = WeilQ (iteratedDeriv (2 * k) f) := by
  have hg : EvenRealTest (iteratedDeriv (2 * k) f) := evenRealTest_iteratedDeriv_two_mul hf k
  obtain ⟨L, hL⟩ := TargetA.weilConvergence (iteratedDeriv (2 * k) f) hg
  have h1 : Tendsto (fun T : ℝ => (momentSum f (2 * k) T).re) atTop
      (𝓝 (weilMoment f (2 * k))) :=
    tendsto_momentSum hf (2 * k) TargetA.weilConvergence
  have h2 : Tendsto (fun T : ℝ => (momentSum f (2 * k) T).re) atTop
      (𝓝 (WeilQ (iteratedDeriv (2 * k) f))) := by
    rw [WeilQ_eq_of_tendsto hL]
    have hEq : (fun T : ℝ => (momentSum f (2 * k) T).re) =
        fun T : ℝ => (Qtrunc (iteratedDeriv (2 * k) f) T).re := by
      funext T
      rw [Qtrunc_iteratedDeriv_two_mul hf k T]
      simp only [momentSum, show 2 * (2 * k) = 4 * k by ring]
    rw [hEq]
    exact hL
  exact tendsto_nhds_unique h1 h2

/-! ## Separation hypothesis and reduction to `WeilConverse` -/

/-- Classical fact: ζ has no real nontrivial zeros (all its real zeros in `(0,1)` are
absent; equivalently `ζ(s) < 0` for `0 < s < 1`).  It is kept as a separate explicit
input; it is proved in Mathlib-style analysis from the integral representation of `ζ`. -/
def NoRealNontrivialZeros : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.im ≠ 0

/-- **Moment separation hypothesis.**  Every non-real zero off the critical line makes
one of the Hankel moment quadratic forms negative for a suitable even real test function
`f`.  This is the Taylor-coefficient / moment form of Weil's Paley--Wiener peak
construction (choose `f` with `Phi f` peaked at `γ_ρ = (ρ - 1/2)/i` with phase `i`; the
zero quadruple `{±γ_ρ, ±conj γ_ρ}` contributes `-4|A|^2` to `Q(f)`). -/
def MomentSeparation : Prop :=
  ∀ ρ₀ : ℂ, NontrivialZero ρ₀ → ρ₀.im ≠ 0 → ρ₀.re ≠ 1 / 2 →
    ∃ (f : ℝ → ℝ) (N : ℕ) (c : Fin (N + 1) → ℝ),
      EvenRealTest f ∧
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        c i * c j * weilMoment f ((i : ℕ) + (j : ℕ))) < 0

/-- The single-test form of the separation hypothesis: one even real test function with
`weilMoment f 0 = Q(f) < 0`. -/
def PeakSeparation : Prop :=
  ∀ ρ₀ : ℂ, NontrivialZero ρ₀ → ρ₀.im ≠ 0 → ρ₀.re ≠ 1 / 2 →
    ∃ f : ℝ → ℝ, EvenRealTest f ∧ weilMoment f 0 < 0

lemma momentSeparation_of_peakSeparation (h : PeakSeparation) : MomentSeparation := by
  intro ρ₀ hρ him hre
  obtain ⟨f, hf, hneg⟩ := h ρ₀ hρ him hre
  refine ⟨f, 0, fun _ => 1, hf, ?_⟩
  simpa using hneg

/-- Explicit truncation-negativity form of the peak hypothesis: uniformly negative
real parts of `Q_T(f)` for all large `T`. -/
def TruncationNegativity : Prop :=
  ∀ ρ₀ : ℂ, NontrivialZero ρ₀ → ρ₀.im ≠ 0 → ρ₀.re ≠ 1 / 2 →
    ∃ (f : ℝ → ℝ), EvenRealTest f ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ T₀ : ℝ,
      ∀ T : ℝ, T₀ ≤ T → (Qtrunc f T).re ≤ -ε

lemma peakSeparation_of_truncationNegativity (h : TruncationNegativity) : PeakSeparation := by
  intro ρ₀ hρ him hre
  obtain ⟨f, hf, ε, hε, T₀, hT⟩ := h ρ₀ hρ him hre
  obtain ⟨L, hL⟩ := TargetA.weilConvergence f hf
  have hLval : WeilQ f = L := WeilQ_eq_of_tendsto hL
  have hLle : L ≤ -ε :=
    le_of_tendsto hL (Filter.eventually_atTop.mpr ⟨T₀, fun T hT' => hT T hT'⟩)
  refine ⟨f, hf, ?_⟩
  rw [weilMoment_zero_eq hf TargetA.weilConvergence, hLval]
  linarith

lemma truncationNegativity_of_peakSeparation (h : PeakSeparation) : TruncationNegativity := by
  intro ρ₀ hρ him hre
  obtain ⟨f, hf, hneg⟩ := h ρ₀ hρ him hre
  obtain ⟨L, hL⟩ := TargetA.weilConvergence f hf
  have hLval : WeilQ f = L := WeilQ_eq_of_tendsto hL
  have hLneg : L < 0 := by
    rw [← hLval, ← weilMoment_zero_eq hf TargetA.weilConvergence]
    exact hneg
  have hTend : Tendsto (fun T : ℝ => (Qtrunc f T).re) atTop (𝓝 L) := hL
  have hev : ∀ᶠ T : ℝ in atTop, (Qtrunc f T).re < L / 2 := by
    simpa using hTend.eventually (Iio_mem_nhds (show L < L / 2 by linarith))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨f, hf, -(L / 2), by linarith, T₀, fun T hT => ?_⟩
  have := hT₀ T hT
  linarith

lemma peakSeparation_of_momentSeparation (h : MomentSeparation) : PeakSeparation := by
  intro ρ₀ hρ him hre
  obtain ⟨f, N, c, hf, hneg⟩ := h ρ₀ hρ him hre
  have hg : EvenRealTest (linComb c f) := linComb_evenRealTest c hf
  refine ⟨linComb c f, hg, ?_⟩
  rw [weilMoment_zero_eq hg TargetA.weilConvergence,
    weilQ_linComb c hf TargetA.weilConvergence]
  exact hneg

lemma momentSeparation_iff_peakSeparation : MomentSeparation ↔ PeakSeparation :=
  ⟨peakSeparation_of_momentSeparation, momentSeparation_of_peakSeparation⟩

lemma truncationNegativity_iff_momentSeparation :
    TruncationNegativity ↔ MomentSeparation := by
  constructor
  · intro h
    exact momentSeparation_of_peakSeparation (peakSeparation_of_truncationNegativity h)
  · intro h
    exact truncationNegativity_of_peakSeparation (peakSeparation_of_momentSeparation h)

/-- **Reduction theorem**: `NoRealNontrivialZeros`, `WeilConvergence`, and
`MomentSeparation` imply Weil's converse `WeilConverse`. -/
theorem weilConverse_of_momentSeparation
    (hconv : WeilConvergence) (hnoReal : NoRealNontrivialZeros)
    (hsep : MomentSeparation) : WeilConverse := by
  intro hpos s hs htriv hs1
  by_contra hre
  have hnt : NontrivialZero s := ⟨mem_riemannZetaZeros.mpr hs, hs1, htriv⟩
  have him : s.im ≠ 0 := hnoReal s hnt
  obtain ⟨f, N, c, hf, hneg⟩ := hsep s hnt him hre
  have hposM := hankel_posSemidef hpos hconv hf N c
  linarith

theorem weilConverse_of_peakSeparation
    (hconv : WeilConvergence) (hnoReal : NoRealNontrivialZeros)
    (hsep : PeakSeparation) : WeilConverse :=
  weilConverse_of_momentSeparation hconv hnoReal (momentSeparation_of_peakSeparation hsep)

/-! ## Unconditional convergence instantiation -/

/-- Unconditional convergence of the zero sums (proved in the contour development,
`TargetA.weilConvergence`). -/
theorem weilConvergence_unconditional : WeilConvergence := TargetA.weilConvergence

theorem hankel_posSemidef_unconditional (hpos : WeilPositivity)
    {f : ℝ → ℝ} (hf : EvenRealTest f) (N : ℕ) (c : Fin (N + 1) → ℝ) :
    0 ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      c i * c j * weilMoment f ((i : ℕ) + (j : ℕ)) :=
  hankel_posSemidef hpos TargetA.weilConvergence hf N c

theorem hankelPositivity_iff_weilPositivity_unconditional :
    HankelPositivity ↔ WeilPositivity :=
  hankelPositivity_iff_weilPositivity TargetA.weilConvergence

theorem weilConverse_of_momentSeparation_unconditional
    (hnoReal : NoRealNontrivialZeros) (hsep : MomentSeparation) : WeilConverse :=
  weilConverse_of_momentSeparation TargetA.weilConvergence hnoReal hsep

theorem weilConverse_of_peakSeparation_unconditional
    (hnoReal : NoRealNontrivialZeros) (hsep : PeakSeparation) : WeilConverse :=
  weilConverse_of_peakSeparation TargetA.weilConvergence hnoReal hsep

theorem weilMoment_zero_nonneg_unconditional (hpos : WeilPositivity)
    {f : ℝ → ℝ} (hf : EvenRealTest f) : 0 ≤ weilMoment f 0 :=
  weilMoment_zero_nonneg hpos TargetA.weilConvergence hf

theorem weilMoment_two_mul_nonneg_unconditional (hpos : WeilPositivity)
    {f : ℝ → ℝ} (hf : EvenRealTest f) (k : ℕ) : 0 ≤ weilMoment f (2 * k) :=
  weilMoment_two_mul_nonneg hpos TargetA.weilConvergence hf k

theorem weilConverse_of_truncationNegativity_unconditional
    (hnoReal : NoRealNontrivialZeros) (h : TruncationNegativity) : WeilConverse :=
  weilConverse_of_peakSeparation_unconditional hnoReal
    (peakSeparation_of_truncationNegativity h)

end WeilMoment
