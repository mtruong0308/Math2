/-
  Weil's explicit-formula quadratic form and positivity criterion (Task B).

  Formalised here, on top of Mathlib's `riemannZeta`, `riemannZetaZeros` and
  `RiemannHypothesis`:

  * `EvenRealTest f`: real-valued `C^∞` functions on `ℝ` with compact support, even;
  * `fhat f z = ∫ u, f u * exp (I * z * u)` and
    `Phi f s = ∫ u, f u * exp ((s - 1/2) * u) = fhat f ((s - 1/2) / I)`,
    the note's `Φ(s) = f̂((s-1/2)/i)` (kk-weil-explicit-formula.md §1);
  * the normalisation identities `Phi_eq_fhat`, `Phi_conj`, `Phi_one_sub`,
    `Phi_one_eq_Phi_zero` (the two pole terms `Φ(1) = Φ(0)` of (3.1)/(3.2)),
    and `Phi_critical_line` (`Φ(1/2+iγ) = ∫ f(u) cos(γu) du ∈ ℝ`);
  * `NontrivialZero ρ`: a zero of `ζ` with `ρ ≠ 1` and `ρ ≠ -2(n+1)` for all `n : ℕ`
    (so trivial zeros and the pole are excluded);
  * `Qtrunc f T = ∑_{ρ nontrivial, |ρ| ≤ T} (Phi f ρ)^2` — the symmetric truncation
    of the Weil quadratic form `Q(f) = Σ_ρ ĝ((ρ-1/2)/i)` of (4.1), with `g = f * f`
    and `ĝ(z) = F(z)^2` for even real `f`.  Finiteness of the sum follows from
    Mathlib's `IsCompact.inter_riemannZetaZeros_finite` (zeros are discrete and closed);
  * the easy direction `RH_implies_WeilSum_nonneg`: under `RiemannHypothesis` every
    summand is a real square `F(γ)^2 ≥ 0`, hence every symmetric limiting value `L`
    of `Qtrunc f T` satisfies `L.im = 0` and `0 ≤ L.re` (the note's (4.2));
  * `WeilQ f` (a total real function: the limit if it exists, `0` otherwise) and the
    Weil positivity statement `WeilPositivityQ : Prop`;
  * Weil's criterion `RiemannHypothesis ↔ WeilPositivityQ` is proved in the forward
    direction (`weil_criterion_mp`); the converse (Weil 1952, the deep direction) is
    isolated as the explicit hypothesis `WeilConverseQ`.
-/
import Mathlib

open Real Filter MeasureTheory
open scoped Topology ContDiff

open Classical

namespace WeilPositivity

/-! ## 1. Test functions and the transforms `fhat`, `Phi` -/

/-- The class of even real test functions of the note: real-valued, smooth, compactly
supported and even.  (The note works with `f ∈ C_c^∞(ℝ)` even and real; Schwartz
functions are mentioned as an alternative in R7.) -/
structure EvenRealTest (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  compact_support : HasCompactSupport f
  even : Function.Even f

namespace EvenRealTest

lemma continuous {f : ℝ → ℝ} (hf : EvenRealTest f) : Continuous f :=
  hf.contDiff.continuous

lemma integrable {f : ℝ → ℝ} (hf : EvenRealTest f) : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hf.compact_support

end EvenRealTest

/-- The Fourier transform `f̂(z) = ∫_ℝ f(u) e^{i z u} du`, entire in `z`. -/
noncomputable def fhat (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * z * u)

/-- The Mellin transform `Φ(s) = ∫_ℝ f(u) e^{(s-1/2)u} du = f̂((s-1/2)/i)` of the
notes (kk-weil-explicit-formula.md §1). -/
noncomputable def Phi (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ, (f u : ℂ) * Complex.exp ((s - 1 / 2) * u)

/-- The integrand of `Phi` is integrable for a test function (continuous and compactly
supported). -/
lemma integrable_Phi_integrand {f : ℝ → ℝ} (hf : EvenRealTest f) (s : ℂ) :
    Integrable (fun u : ℝ => (f u : ℂ) * Complex.exp ((s - 1 / 2) * u)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (Complex.continuous_ofReal.comp hf.continuous).mul (by fun_prop)
  · have h1 : HasCompactSupport (fun u : ℝ => (f u : ℂ)) :=
      HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) hf.compact_support (by simp)
    exact h1.mul_right (f' := fun u : ℝ => Complex.exp ((s - 1 / 2) * u))

/-- The normalisation relation of the notes: `Φ(s) = f̂((s-1/2)/i)`. -/
theorem Phi_eq_fhat (f : ℝ → ℝ) (s : ℂ) :
    Phi f s = fhat f ((s - 1 / 2) / Complex.I) := by
  simp only [Phi, fhat]
  congr 1 with u
  congr 1
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]

/-- Conjugation symmetry of `Φ`: for real-valued `f`, `conj (Φ f s) = Φ f (conj s)`. -/
theorem Phi_conj (f : ℝ → ℝ) (s : ℂ) :
    starRingEnd ℂ (Phi f s) = Phi f (starRingEnd ℂ s) := by
  simp only [Phi]
  rw [← integral_conj]
  congr 1 with u
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 1
  rw [map_sub]
  simp [Complex.conj_ofNat]

/-- Evenness of `f` gives the functional-equation symmetry `Φ(1 - s) = Φ(s)` of the
Mellin transform. -/
theorem Phi_one_sub (f : ℝ → ℝ) (hf : Function.Even f) (s : ℂ) :
    Phi f (1 - s) = Phi f s := by
  simp only [Phi]
  have h : (fun u : ℝ => (f u : ℂ) * Complex.exp ((1 - s - 1 / 2) * u))
      = fun u : ℝ => (f (-u) : ℂ) * Complex.exp ((s - 1 / 2) * (-u)) := by
    ext u
    rw [hf u]
    congr 2
    ring
  rw [h]
  simpa using (integral_neg_eq_self (fun u : ℝ => (f u : ℂ) * Complex.exp ((s - 1 / 2) * u)) volume)

/-- The two pole terms of the explicit formula coincide for even `f`:
`Φ(1) = Φ(0)` (used in (3.1) → (3.2)). -/
theorem Phi_one_eq_Phi_zero (f : ℝ → ℝ) (hf : Function.Even f) :
    Phi f 1 = Phi f 0 := by
  have h := Phi_one_sub f hf 0
  simpa using h

/-- On the critical line `s = 1/2 + iγ`, `Φ` is the real cosine transform
`F(γ) = ∫ f(u) cos(γu) du`. -/
theorem Phi_critical_line {f : ℝ → ℝ} (hf : EvenRealTest f) (γ : ℝ) :
    Phi f (1 / 2 + Complex.I * γ) =
      Complex.ofReal (∫ u : ℝ, f u * Real.cos (γ * u)) := by
  -- `Φ` is fixed by conjugation, hence real.
  have hconj : starRingEnd ℂ (Phi f (1 / 2 + Complex.I * γ))
      = Phi f (1 / 2 + Complex.I * γ) := by
    rw [Phi_conj]
    have hc : starRingEnd ℂ (1 / 2 + Complex.I * γ) = 1 - (1 / 2 + Complex.I * γ) := by
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal]
      ring
    rw [hc]
    exact Phi_one_sub f hf.even _
  have him : (Phi f (1 / 2 + Complex.I * γ)).im = 0 := Complex.conj_eq_iff_im.mp hconj
  -- real part computation
  have hint : Integrable (fun u : ℝ =>
      (f u : ℂ) * Complex.exp ((1 / 2 + Complex.I * γ - 1 / 2) * u)) := by
    simpa using integrable_Phi_integrand hf (1 / 2 + Complex.I * γ)
  have hre : (Phi f (1 / 2 + Complex.I * γ)).re
      = ∫ u : ℝ, f u * Real.cos (γ * u) := by
    simp only [Phi]
    change Complex.reCLM (∫ u : ℝ,
      (f u : ℂ) * Complex.exp ((1 / 2 + Complex.I * γ - 1 / 2) * u)) = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    congr 1 with u
    have hexp : (1 / 2 + Complex.I * γ - 1 / 2) * u =
        Complex.ofReal (γ * u) * Complex.I := by
      rw [Complex.ofReal_mul]
      ring
    rw [hexp, Complex.exp_ofReal_mul_I]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul,
      mul_one, sub_self]
  apply Complex.ext
  · rw [Complex.ofReal_re, hre]
  · rw [Complex.ofReal_im, him]

/-! ## 2. Nontrivial zeros and the symmetric truncation of `Q(f)` -/

/-- The nontrivial zeros of `ζ`: zeros other than `s = 1` and the trivial zeros
`-2, -4, -6, …`.  This is exactly the zero set summed over in (4.1). -/
def NontrivialZero (ρ : ℂ) : Prop :=
  ρ ∈ riemannZetaZeros ∧ ρ ≠ 1 ∧ ¬ ∃ n : ℕ, ρ = -2 * (n + 1)

lemma NontrivialZero.zeta_eq_zero {ρ : ℂ} (h : NontrivialZero ρ) : riemannZeta ρ = 0 :=
  mem_riemannZetaZeros.mp h.1

/-- The zeros of `ζ` in the closed disc of radius `T`; finite because the disc is
compact and the zero set is discrete (`IsCompact.inter_riemannZetaZeros_finite`). -/
noncomputable def zerosInBall (T : ℝ) : Finset ℂ :=
  ((isCompact_closedBall (0 : ℂ) T).inter_riemannZetaZeros_finite).toFinset

lemma mem_zerosInBall {T : ℝ} {ρ : ℂ} :
    ρ ∈ zerosInBall T ↔ ρ ∈ Metric.closedBall (0 : ℂ) T ∧ riemannZeta ρ = 0 := by
  simp only [zerosInBall, Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_riemannZetaZeros]

/-- The symmetric truncation of the Weil quadratic form:
`Q_T(f) = ∑_{ρ nontrivial, |ρ| ≤ T} Φ(ρ)^2`.  For even real `f` the summand is
`F((ρ-1/2)/i)^2 = ĝ((ρ-1/2)/i)` with `g = f * f`, matching (4.1). -/
noncomputable def Qtrunc (f : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ (zerosInBall T).filter (fun ρ => NontrivialZero ρ), (Phi f ρ) ^ 2

/-- Under RH, each summand of `Qtrunc` is the square of the real number
`F(γ) = ∫ f(u) cos(γu) du`, where `ρ = 1/2 + iγ`. -/
theorem Phi_sq_eq_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ} (hf : EvenRealTest f)
    {ρ : ℂ} (hρ : NontrivialZero ρ) :
    (Phi f ρ) ^ 2 = Complex.ofReal ((∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2) := by
  have hre : ρ.re = 1 / 2 := hRH ρ hρ.1 hρ.2.2 hρ.2.1
  have hρeq : ρ = 1 / 2 + Complex.I * (ρ.im : ℂ) := by
    calc ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
      _ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by rw [hre]; norm_num
      _ = 1 / 2 + Complex.I * (ρ.im : ℂ) := by ring
  calc (Phi f ρ) ^ 2 = (Phi f (1 / 2 + Complex.I * (ρ.im : ℂ))) ^ 2 := by
        conv_lhs => rw [hρeq]
    _ = (Complex.ofReal (∫ u : ℝ, f u * Real.cos (ρ.im * u))) ^ 2 := by
        rw [Phi_critical_line hf ρ.im]
    _ = Complex.ofReal ((∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2) := by
        rw [Complex.ofReal_pow]

/-- Under RH every truncated sum has nonnegative real part. -/
theorem re_Qtrunc_nonneg_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    0 ≤ (Qtrunc f T).re := by
  rw [Qtrunc, Complex.re_sum]
  refine Finset.sum_nonneg ?_
  intro ρ hρ
  rw [Finset.mem_filter] at hρ
  rw [Phi_sq_eq_of_RH hRH hf hρ.2, Complex.ofReal_re]
  exact sq_nonneg _

/-- Under RH every truncated sum is real (`Im = 0`). -/
theorem im_Qtrunc_eq_zero_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    (Qtrunc f T).im = 0 := by
  rw [Qtrunc, Complex.im_sum]
  refine Finset.sum_eq_zero ?_
  intro ρ hρ
  rw [Finset.mem_filter] at hρ
  rw [Phi_sq_eq_of_RH hRH hf hρ.2, Complex.ofReal_im]

/-- Monotonicity of the truncated real parts under RH (the summands are nonnegative
squares and the discs increase). -/
theorem Qtrunc_re_mono_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    (Qtrunc f T₁).re ≤ (Qtrunc f T₂).re := by
  rw [Qtrunc, Qtrunc, Complex.re_sum, Complex.re_sum]
  -- the filtered finset of T₁ is contained in that of T₂
  have hsub : (zerosInBall T₁).filter (fun ρ => NontrivialZero ρ)
      ⊆ (zerosInBall T₂).filter (fun ρ => NontrivialZero ρ) := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ ⊢
    refine ⟨?_, hρ.2⟩
    rw [mem_zerosInBall] at hρ ⊢
    exact ⟨Metric.closedBall_subset_closedBall h hρ.1.1, hρ.1.2⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
  intro ρ hρ _
  rw [Finset.mem_filter] at hρ
  rw [Phi_sq_eq_of_RH hRH hf hρ.2, Complex.ofReal_re]
  exact sq_nonneg _

/-! ## 3. The symmetric limiting sum and the easy direction of Weil's criterion -/

/-- `WeilSum f L` says that the symmetric truncations `Qtrunc f T` converge to `L`
as `T → ∞`.  This is the explicit summability convention for the zero sum (4.1). -/
def WeilSum (f : ℝ → ℝ) (L : ℂ) : Prop :=
  Tendsto (fun T : ℝ => Qtrunc f T) atTop (𝓝 L)

/-- **Easy direction of Weil's criterion** (note (4.2)): under RH, every symmetric
limit of `Qtrunc f T` is a nonnegative real number. -/
theorem RH_implies_WeilSum_nonneg (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) {L : ℂ} (hL : WeilSum f L) :
    L.im = 0 ∧ 0 ≤ L.re := by
  have hre : Tendsto (fun T : ℝ => (Qtrunc f T).re) atTop (𝓝 L.re) :=
    Complex.reCLM.continuous.tendsto L |>.comp hL
  have him : Tendsto (fun T : ℝ => (Qtrunc f T).im) atTop (𝓝 L.im) :=
    Complex.imCLM.continuous.tendsto L |>.comp hL
  have hzero : (fun T : ℝ => (Qtrunc f T).im) =ᶠ[atTop] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
    exact im_Qtrunc_eq_zero_of_RH hRH hf T
  have him0 : L.im = 0 := by
    have h0 : Tendsto (fun T : ℝ => (Qtrunc f T).im) atTop (𝓝 (0 : ℝ)) :=
      Tendsto.congr' hzero.symm tendsto_const_nhds
    exact tendsto_nhds_unique him h0
  refine ⟨him0, ?_⟩
  refine ge_of_tendsto hre ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
  exact re_Qtrunc_nonneg_of_RH hRH hf T

/-- Convergence of the real parts alone. -/
def IsWeilLimit (f : ℝ → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun T : ℝ => (Qtrunc f T).re) atTop (𝓝 L)

/-- Under RH, real convergence of the truncations upgrades to complex convergence
(because the imaginary parts vanish). -/
lemma weilSum_of_isWeilLimit (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) {L : ℝ} (hL : IsWeilLimit f L) :
    WeilSum f (L : ℂ) := by
  unfold WeilSum
  have him0 : Tendsto (fun T : ℝ => (Qtrunc f T).im) atTop (𝓝 (0 : ℝ)) := by
    have hzero : (fun T : ℝ => (Qtrunc f T).im) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
      exact im_Qtrunc_eq_zero_of_RH hRH hf T
    exact Tendsto.congr' hzero.symm tendsto_const_nhds
  have hprod : Tendsto (fun T : ℝ => ((Qtrunc f T).re, (Qtrunc f T).im)) atTop
      (𝓝 (L, 0)) := hL.prodMk_nhds him0
  have hcont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    fun_prop
  have hcomp := (hcont.tendsto (L, (0 : ℝ))).comp hprod
  simp only [Function.comp_def] at hcomp
  have hval : ((L : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (L : ℂ) := by simp
  rw [hval] at hcomp
  exact Tendsto.congr (fun T => Complex.re_add_im (Qtrunc f T)) hcomp

/-- The precise form of Weil positivity: every symmetric limiting value `L` of the
truncated zero sum `Q_T(f)` is nonnegative. -/
def WeilPositivity : Prop :=
  ∀ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f → IsWeilLimit f L → 0 ≤ L

/-- **Easy direction of Weil's criterion**, limit form: under RH every symmetric
limiting value of `Q_T(f)` is nonnegative (note (4.2)). -/
theorem weilPositivity_of_RH (hRH : RiemannHypothesis) : WeilPositivity := by
  intro f L hf hL
  exact (RH_implies_WeilSum_nonneg hRH hf (weilSum_of_isWeilLimit hRH hf hL)).2

/-- The Weil quadratic form `Q(f)` as a total real-valued function: the value of the
symmetric zero sum when it converges, and `0` otherwise (the convergence hypothesis is
kept separate in `IsWeilLimit`). -/
noncomputable def WeilQ (f : ℝ → ℝ) : ℝ :=
  if h : ∃ L : ℝ, IsWeilLimit f L then Classical.choose h else 0

lemma WeilQ_eq_of_tendsto {f : ℝ → ℝ} {L : ℝ} (h : IsWeilLimit f L) : WeilQ f = L := by
  unfold WeilQ
  rw [dif_pos ⟨L, h⟩]
  exact tendsto_nhds_unique (Classical.choose_spec ⟨L, h⟩) h

/-- Convergence of the symmetric zero sum for every even real test function.  For
`f ∈ C_c^∞` this is a standard consequence of absolute convergence of the zero sum
for Schwartz `F = f̂` (note R3); it is not formalised in this file. -/
def WeilConvergence : Prop :=
  ∀ f : ℝ → ℝ, EvenRealTest f → ∃ L : ℝ, IsWeilLimit f L

/-- The Weil positivity statement in the form `∀ f even real, 0 ≤ Q(f)`. -/
def WeilPositivityQ : Prop :=
  ∀ f : ℝ → ℝ, EvenRealTest f → 0 ≤ WeilQ f

/-- Under convergence, the limit form of Weil positivity implies the `Q(f)` form. -/
theorem weilQ_nonneg_of_WeilPositivity (hconv : WeilConvergence)
    (hpos : WeilPositivity) : WeilPositivityQ := by
  intro f hf
  obtain ⟨L, hL⟩ := hconv f hf
  rw [WeilQ_eq_of_tendsto hL]
  exact hpos f L hf hL

/-- **Weil's criterion, forward direction** (proved): RH implies `Q(f) ≥ 0` for every
even real test function.  (Weil 1952; the note's R7.) -/
theorem weil_criterion_mp (hRH : RiemannHypothesis) : WeilPositivityQ := by
  intro f hf
  unfold WeilQ
  by_cases h : ∃ L : ℝ, IsWeilLimit f L
  · rw [dif_pos h]
    exact weilPositivity_of_RH hRH f (Classical.choose h) hf (Classical.choose_spec h)
  · rw [dif_neg h]

/-- **Weil's converse (1952)** — the deep direction: positivity of `Q(f)` for every even
real test function implies the Riemann hypothesis.  This is *not* proved in this file;
it is isolated as an explicit hypothesis. -/
def WeilConverse : Prop :=
  WeilPositivity → RiemannHypothesis

/-- **Weil's criterion** (conditional on the deep converse):
`RH ↔ ∀ f, ∀ L, (symmetric zero sum converges to L) → 0 ≤ L`. -/
theorem weil_criterion_of_converse (hconv : WeilConverse) :
    RiemannHypothesis ↔ WeilPositivity :=
  ⟨weilPositivity_of_RH, hconv⟩

/-- **Weil's criterion in the `Q(f)` form** (conditional on the deep converse together
with convergence of the zero sums for all even real test functions). -/
theorem weil_criterion_Q_of_converse (hconv : WeilConverse) (hlim : WeilConvergence) :
    RiemannHypothesis ↔ WeilPositivityQ := by
  constructor
  · exact weil_criterion_mp
  · intro hQ
    apply hconv
    intro f L hf hL
    obtain ⟨L', hL'⟩ := hlim f hf
    have h1 : WeilQ f = L := WeilQ_eq_of_tendsto hL
    have h2 : WeilQ f = L' := WeilQ_eq_of_tendsto hL'
    rw [← h1]
    exact hQ f hf

end WeilPositivity

/-! ## Axiom audit -/

#print axioms WeilPositivity.Phi_eq_fhat
#print axioms WeilPositivity.Phi_conj
#print axioms WeilPositivity.Phi_one_sub
#print axioms WeilPositivity.Phi_one_eq_Phi_zero
#print axioms WeilPositivity.Phi_critical_line
#print axioms WeilPositivity.mem_zerosInBall
#print axioms WeilPositivity.Phi_sq_eq_of_RH
#print axioms WeilPositivity.re_Qtrunc_nonneg_of_RH
#print axioms WeilPositivity.im_Qtrunc_eq_zero_of_RH
#print axioms WeilPositivity.Qtrunc_re_mono_of_RH
#print axioms WeilPositivity.RH_implies_WeilSum_nonneg
#print axioms WeilPositivity.weilSum_of_isWeilLimit
#print axioms WeilPositivity.weilPositivity_of_RH
#print axioms WeilPositivity.WeilQ_eq_of_tendsto
#print axioms WeilPositivity.weilQ_nonneg_of_WeilPositivity
#print axioms WeilPositivity.weil_criterion_mp
#print axioms WeilPositivity.weil_criterion_of_converse
#print axioms WeilPositivity.weil_criterion_Q_of_converse
