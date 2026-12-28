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

set_option linter.dupNamespace false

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



/-! ## 4. Multiplicity of a zero of `ζ` and the multiplicity-weighted Weil form

The note's sum `Σ_ρ` in (4.1)–(4.2) counts zeros **with multiplicity**.  Mathlib's
`riemannZetaZeros` is a `Set`, so the snapshot above sums over distinct zeros only.
Here we repair this: for `ρ ≠ 1` the analytic order of `ζ` at `ρ` is finite, and we
define `zetaZeroMult ρ : ℕ` as that order.  For a nontrivial zero it is positive, it
agrees with Mathlib's `meromorphicOrderAt riemannZeta ρ` and with the value of the
meromorphic divisor `MeromorphicOn.divisor riemannZeta {1}ᶜ` at `ρ`; and there is
an analytic function `g` with `g ρ ≠ 0` and `ζ z = (z - ρ) ^ m * g z` near `ρ`.
The multiplicity-weighted truncated sum `QmultTrunc f T` is then defined by repeating
each zero `zetaZeroMult ρ` times, and the easy direction of Weil's criterion is proved
for it.
-/

/-- `ζ` is analytic at every point other than the pole `1`. -/
lemma analyticAt_riemannZeta_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    AnalyticAt ℂ riemannZeta z :=
  analyticOn_riemannZeta z (by simpa using hz)

/-- Away from `1`, the analytic order of vanishing of `ζ` is finite. -/
lemma analyticOrderAt_riemannZeta_ne_top {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hzmem : z ∈ ({1}ᶜ : Set ℂ) := by simpa using hz
  refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hpre h2 hzmem ?_
  have h2an : AnalyticAt ℂ riemannZeta (2 : ℂ) := analyticOn_riemannZeta 2 h2
  rw [h2an.analyticOrderAt_eq_zero.mpr (riemannZeta_ne_zero_of_one_le_re (by simp))]
  exact ENat.zero_ne_top

/-- The multiplicity of `ρ` as a zero of `ζ`: the order of vanishing of `ζ` at `ρ`,
as a natural number.  At points where `ζ` does not vanish (and at the pole `1`) this is
`0` by Mathlib's junk-value convention; only nontrivial zeros are used in the sums. -/
noncomputable def zetaZeroMult (ρ : ℂ) : ℕ :=
  analyticOrderNatAt riemannZeta ρ

lemma zetaZeroMult_cast_analyticOrderAt {ρ : ℂ} (hρ : ρ ≠ 1) :
    (zetaZeroMult ρ : ℕ∞) = analyticOrderAt riemannZeta ρ :=
  Nat.cast_analyticOrderNatAt (analyticOrderAt_riemannZeta_ne_top hρ)

/-- A nontrivial zero has positive multiplicity. -/
lemma zetaZeroMult_pos {ρ : ℂ} (hρ : NontrivialZero ρ) : 0 < zetaZeroMult ρ := by
  have hne1 : ρ ≠ 1 := hρ.2.1
  have haz : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta_of_ne_one hne1
  have hord : analyticOrderAt riemannZeta ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨haz, hρ.zeta_eq_zero⟩
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply hord
  rw [← zetaZeroMult_cast_analyticOrderAt hne1, h0]
  simp

/-- The multiplicity agrees with the meromorphic order `meromorphicOrderAt`. -/
lemma meromorphicOrderAt_riemannZeta_eq_cast {ρ : ℂ} (hρ : NontrivialZero ρ) :
    meromorphicOrderAt riemannZeta ρ = ((zetaZeroMult ρ : ℤ) : WithTop ℤ) := by
  have hne1 : ρ ≠ 1 := hρ.2.1
  have haz : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta_of_ne_one hne1
  rw [haz.meromorphicOrderAt_eq, ← zetaZeroMult_cast_analyticOrderAt hne1]
  simp

/-- Local factorization of `ζ` at a nontrivial zero: the multiplicity is the exact
order of vanishing. -/
lemma zetaZeroMult_spec {ρ : ℂ} (hρ : NontrivialZero ρ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      ∀ᶠ z in 𝓝 ρ, riemannZeta z = (z - ρ) ^ (zetaZeroMult ρ) * g z := by
  have hne1 : ρ ≠ 1 := hρ.2.1
  have haz : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta_of_ne_one hne1
  have hcast : analyticOrderAt riemannZeta ρ = (zetaZeroMult ρ : ℕ∞) :=
    (zetaZeroMult_cast_analyticOrderAt hne1).symm
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (haz.analyticOrderAt_eq_natCast).mp hcast
  refine ⟨g, hg_an, hg_ne, ?_⟩
  filter_upwards [hg_eq] with z hz
  simpa [smul_eq_mul] using hz

/-- `ζ` is meromorphic at every point other than `1` (where it is analytic). -/
lemma meromorphicAt_riemannZeta_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    MeromorphicAt riemannZeta z :=
  (analyticAt_riemannZeta_of_ne_one hz).meromorphicAt

/-- `ζ` is meromorphic on its domain of holomorphy `ℂ \ {1}`. -/
lemma meromorphicOn_riemannZeta : MeromorphicOn riemannZeta ({1}ᶜ : Set ℂ) :=
  fun z hz => meromorphicAt_riemannZeta_of_ne_one (by simpa using hz)

/-- The meromorphic divisor of `ζ` on its domain of holomorphy `ℂ \ {1}`
(Mathlib's `MeromorphicOn.divisor`): its value at `z ≠ 1` is the order of `ζ` at `z`
(positive at zeros). -/
noncomputable def zetaDivisor : Function.locallyFinsuppWithin ({1}ᶜ : Set ℂ) ℤ :=
  MeromorphicOn.divisor riemannZeta ({1}ᶜ)

@[simp] lemma zetaDivisor_apply {z : ℂ} (hz : z ≠ 1) :
    zetaDivisor z = (meromorphicOrderAt riemannZeta z).untop₀ := by
  simp [zetaDivisor, MeromorphicOn.divisor_apply meromorphicOn_riemannZeta (by simpa using hz)]

/-- At a nontrivial zero the divisor of `ζ` is the multiplicity. -/
lemma zetaDivisor_apply_nontrivialZero {ρ : ℂ} (hρ : NontrivialZero ρ) :
    zetaDivisor ρ = (zetaZeroMult ρ : ℤ) := by
  rw [zetaDivisor_apply hρ.2.1, meromorphicOrderAt_riemannZeta_eq_cast hρ]
  simp

/-- Conjugation preserves the property of being a nontrivial zero of `ζ`
(uses Mathlib's `riemannZeta_conj`). -/
lemma NontrivialZero_conj {ρ : ℂ} (hρ : NontrivialZero ρ) :
    NontrivialZero (starRingEnd ℂ ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_riemannZetaZeros, riemannZeta_conj, hρ.zeta_eq_zero, map_zero]
  · intro h
    apply hρ.2.1
    have h' := congrArg (starRingEnd ℂ) h
    simpa using h'
  · rintro ⟨n, hn⟩
    apply hρ.2.2
    refine ⟨n, ?_⟩
    have h' := congrArg (starRingEnd ℂ) hn
    have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    simpa [h2] using h'

/-- Multiplicity of a nontrivial zero is invariant under conjugation. -/
lemma zetaZeroMult_conj {ρ : ℂ} (hρ : NontrivialZero ρ) :
    zetaZeroMult (starRingEnd ℂ ρ) = zetaZeroMult ρ := by
  set m := zetaZeroMult ρ
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := zetaZeroMult_spec hρ
  have hρc : NontrivialZero (starRingEnd ℂ ρ) := NontrivialZero_conj hρ
  have hne1c : starRingEnd ℂ ρ ≠ 1 := hρc.2.1
  have hzan : AnalyticAt ℂ riemannZeta (starRingEnd ℂ ρ) :=
    analyticAt_riemannZeta_of_ne_one hne1c
  -- The function `h = conj ∘ g ∘ conj` is analytic at `conj ρ`.
  let h : ℂ → ℂ := starRingEnd ℂ ∘ g ∘ starRingEnd ℂ
  have hcont : Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ ρ)) (𝓝 ρ) := by
    have hc : Continuous (starRingEnd ℂ) := Complex.continuous_conj
    simpa using hc.tendsto (starRingEnd ℂ ρ)
  have hh_an : AnalyticAt ℂ h (starRingEnd ℂ ρ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hg_ev : ∀ᶠ w in 𝓝 ρ, DifferentiableAt ℂ g w :=
      Complex.analyticAt_iff_eventually_differentiableAt.mp hg_an
    filter_upwards [hcont.eventually hg_ev] with w hw
    have hdiff := hw.conj_conj
    simpa only [h, Function.comp_apply, starRingEnd_self_apply] using hdiff
  have hh_ne : h (starRingEnd ℂ ρ) ≠ 0 := by
    simp [h, hg_ne]
  have hlocal : ∀ᶠ w in 𝓝 (starRingEnd ℂ ρ),
      riemannZeta w = (w - starRingEnd ℂ ρ) ^ m * h w := by
    filter_upwards [hcont.eventually hg_eq] with w hw
    calc riemannZeta w
        = starRingEnd ℂ (riemannZeta (starRingEnd ℂ w)) := by
            simp [riemannZeta_conj]
      _ = starRingEnd ℂ ((starRingEnd ℂ w - ρ) ^ m * g (starRingEnd ℂ w)) := by rw [hw]
      _ = (w - starRingEnd ℂ ρ) ^ m * h w := by
            simp [h, map_mul, map_pow, map_sub]
  have hord : analyticOrderAt riemannZeta (starRingEnd ℂ ρ) = (m : ℕ∞) := by
    rw [hzan.analyticOrderAt_eq_natCast]
    exact ⟨h, hh_an, hh_ne, hlocal⟩
  have hcast := zetaZeroMult_cast_analyticOrderAt hne1c
  rw [hord] at hcast
  exact Nat.cast_injective hcast

/-! ## 5. Multiplicity-weighted truncated Weil sums -/

/-- The multiset of nontrivial zeros of `ζ` in the closed ball `|ρ| ≤ T`, with each zero
repeated according to its multiplicity. -/
noncomputable def zerosWithMult (T : ℝ) : Multiset ℂ :=
  ∑ ρ ∈ (zerosInBall T).filter (fun ρ => NontrivialZero ρ),
    Multiset.replicate (zetaZeroMult ρ) ρ

/-- The multiplicity-weighted truncated Weil quadratic form
`Q_T^{mult}(f) = Σ_{ρ nontrivial, |ρ| ≤ T} mult_ρ · Φ(ρ)^2`. -/
noncomputable def QmultTrunc (f : ℝ → ℝ) (T : ℝ) : ℂ :=
  ((zerosWithMult T).map (fun ρ => (Phi f ρ) ^ 2)).sum

/-- Weighted-sum form of `QmultTrunc`. -/
lemma QmultTrunc_eq_sum (f : ℝ → ℝ) (T : ℝ) :
    QmultTrunc f T =
      ∑ ρ ∈ (zerosInBall T).filter (fun ρ => NontrivialZero ρ),
        (zetaZeroMult ρ : ℂ) * (Phi f ρ) ^ 2 := by
  unfold QmultTrunc
  set s := (zerosInBall T).filter (fun ρ => NontrivialZero ρ)
  change ((∑ ρ ∈ s, Multiset.replicate (zetaZeroMult ρ) ρ).map
      (fun ρ => (Phi f ρ) ^ 2)).sum = _
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, ih, nsmul_eq_mul]

/-- Under RH every multiplicity-weighted truncated sum has nonnegative real part. -/
theorem re_QmultTrunc_nonneg_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    0 ≤ (QmultTrunc f T).re := by
  rw [QmultTrunc_eq_sum, Complex.re_sum]
  refine Finset.sum_nonneg ?_
  intro ρ hρ
  rw [Finset.mem_filter] at hρ
  rw [Phi_sq_eq_of_RH hRH hf hρ.2]
  have hcast : (zetaZeroMult ρ : ℂ) = Complex.ofReal (zetaZeroMult ρ : ℝ) := by simp
  rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Under RH every multiplicity-weighted truncated sum is real (`Im = 0`). -/
theorem im_QmultTrunc_eq_zero_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    (QmultTrunc f T).im = 0 := by
  rw [QmultTrunc_eq_sum, Complex.im_sum]
  refine Finset.sum_eq_zero ?_
  intro ρ hρ
  rw [Finset.mem_filter] at hρ
  rw [Phi_sq_eq_of_RH hRH hf hρ.2]
  have hcast : (zetaZeroMult ρ : ℂ) = Complex.ofReal (zetaZeroMult ρ : ℝ) := by simp
  rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Monotonicity of the multiplicity-weighted truncated real parts under RH. -/
theorem QmultTrunc_re_mono_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    (QmultTrunc f T₁).re ≤ (QmultTrunc f T₂).re := by
  rw [QmultTrunc_eq_sum, QmultTrunc_eq_sum, Complex.re_sum, Complex.re_sum]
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
  rw [Phi_sq_eq_of_RH hRH hf hρ.2]
  have hcast : (zetaZeroMult ρ : ℂ) = Complex.ofReal (zetaZeroMult ρ : ℝ) := by simp
  rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Under RH, the multiplicity-weighted truncated real part dominates the distinct-zero
truncated real part: every nontrivial zero has multiplicity at least `1`, and each
summand is a nonnegative square. -/
theorem Qtrunc_re_le_QmultTrunc_re_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    (Qtrunc f T).re ≤ (QmultTrunc f T).re := by
  rw [Qtrunc, QmultTrunc_eq_sum, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum ?_
  intro ρ hρ
  rw [Finset.mem_filter] at hρ
  rw [Phi_sq_eq_of_RH hRH hf hρ.2]
  have hm : (1 : ℝ) ≤ (zetaZeroMult ρ : ℝ) := by
    exact_mod_cast zetaZeroMult_pos hρ.2
  have hsq : 0 ≤ (∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2 := sq_nonneg _
  have h := mul_le_mul_of_nonneg_right hm hsq
  have hcast : (zetaZeroMult ρ : ℂ) = Complex.ofReal (zetaZeroMult ρ : ℝ) := by simp
  rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  simpa [one_mul, mul_comm] using h

/-- Conjugation maps the finite set of nontrivial zeros in the ball `|ρ| ≤ T` to itself. -/
lemma conj_mem_zerosInBall_filter {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ (zerosInBall T).filter (fun ρ => NontrivialZero ρ)) :
    starRingEnd ℂ ρ ∈ (zerosInBall T).filter (fun ρ => NontrivialZero ρ) := by
  rw [Finset.mem_filter] at hρ ⊢
  refine ⟨?_, NontrivialZero_conj hρ.2⟩
  rw [mem_zerosInBall] at hρ ⊢
  refine ⟨?_, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj] using hρ.1.1
  · rw [riemannZeta_conj, hρ.1.2, map_zero]

/-- Splitting a conjugation-invariant finite sum into positive imaginary parts (doubled),
zero imaginary part, and negative imaginary parts (paired with the positive ones). -/
lemma sum_eq_two_mul_pos_add_zero (S : Finset ℂ) (w : ℂ → ℝ)
    (hS : ∀ ρ ∈ S, starRingEnd ℂ ρ ∈ S)
    (hw : ∀ ρ ∈ S, w (starRingEnd ℂ ρ) = w ρ) :
    ∑ ρ ∈ S, w ρ =
      2 * (∑ ρ ∈ S.filter (fun ρ => 0 < ρ.im), w ρ) +
        ∑ ρ ∈ S.filter (fun ρ => ρ.im = 0), w ρ := by
  classical
  have hBA :
      ∑ ρ ∈ S.filter (fun ρ => ρ.im < 0), w ρ =
        ∑ ρ ∈ S.filter (fun ρ => 0 < ρ.im), w ρ := by
    refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ ⊢
      refine ⟨hS ρ hρ.1, ?_⟩
      rw [Complex.conj_im]
      linarith [hρ.2]
    · intro a _ b _ h
      have h' := congrArg (starRingEnd ℂ) h
      simpa using h'
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨starRingEnd ℂ b, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨hS b hb.1, ?_⟩
      rw [Complex.conj_im]
      linarith [hb.2]
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      exact (hw ρ hρ.1).symm
  have hSABC : S =
      S.filter (fun ρ => 0 < ρ.im) ∪ S.filter (fun ρ => ρ.im < 0) ∪
        S.filter (fun ρ => ρ.im = 0) := by
    ext ρ
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hρ
      by_cases hpos : 0 < ρ.im
      · exact Or.inl (Or.inl ⟨hρ, hpos⟩)
      · by_cases hneg : ρ.im < 0
        · exact Or.inl (Or.inr ⟨hρ, hneg⟩)
        · exact Or.inr ⟨hρ, le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)⟩
    · intro h
      rcases h with (h | h) | h <;> exact h.1
  have hABd : Disjoint (S.filter (fun ρ => 0 < ρ.im))
      (S.filter (fun ρ => ρ.im < 0)) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_filter] at hxA hxB
    linarith [hxA.2, hxB.2]
  have hABCd : Disjoint (S.filter (fun ρ => 0 < ρ.im) ∪
      S.filter (fun ρ => ρ.im < 0)) (S.filter (fun ρ => ρ.im = 0)) := by
    rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_left]
      intro x hxA hxC
      rw [Finset.mem_filter] at hxA hxC
      linarith [hxA.2, hxC.2]
    · rw [Finset.disjoint_left]
      intro x hxB hxC
      rw [Finset.mem_filter] at hxB hxC
      linarith [hxB.2, hxC.2]
  calc ∑ ρ ∈ S, w ρ
      = ∑ ρ ∈ S.filter (fun ρ => 0 < ρ.im) ∪ S.filter (fun ρ => ρ.im < 0) ∪
          S.filter (fun ρ => ρ.im = 0), w ρ := by
        conv_lhs => rw [hSABC]
    _ = ∑ ρ ∈ S.filter (fun ρ => 0 < ρ.im) ∪ S.filter (fun ρ => ρ.im < 0), w ρ
          + ∑ ρ ∈ S.filter (fun ρ => ρ.im = 0), w ρ := Finset.sum_union hABCd
    _ = (∑ ρ ∈ S.filter (fun ρ => 0 < ρ.im), w ρ
          + ∑ ρ ∈ S.filter (fun ρ => ρ.im < 0), w ρ)
          + ∑ ρ ∈ S.filter (fun ρ => ρ.im = 0), w ρ := by rw [Finset.sum_union hABd]
    _ = 2 * (∑ ρ ∈ S.filter (fun ρ => 0 < ρ.im), w ρ)
          + ∑ ρ ∈ S.filter (fun ρ => ρ.im = 0), w ρ := by rw [hBA]; ring

/-- Under RH, the multiplicity-weighted truncated sum is the real sum of
`mult_ρ · F(γ_ρ)^2`, where `F(γ) = ∫ f(u) cos(γ u) du`. -/
lemma QmultTrunc_eq_ofReal_sum_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    QmultTrunc f T = Complex.ofReal
      (∑ ρ ∈ (zerosInBall T).filter (fun ρ => NontrivialZero ρ),
        (zetaZeroMult ρ : ℝ) * (∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2) := by
  rw [QmultTrunc_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  rw [Finset.mem_filter] at hρ
  rw [Phi_sq_eq_of_RH hRH hf hρ.2]
  simp [Complex.ofReal_mul]

/-- **Equation (4.2) with multiplicities and an explicit `γ = 0` term**: under RH,
the multiplicity-weighted Weil sum is twice the sum over positive ordinates plus one
term for each zero on the real axis (`γ = 0`). -/
theorem QmultTrunc_re_eq_pairing_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    (QmultTrunc f T).re =
      2 * (∑ ρ ∈ (zerosInBall T).filter (fun ρ => NontrivialZero ρ ∧ 0 < ρ.im),
            (zetaZeroMult ρ : ℝ) * (∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2)
      + ∑ ρ ∈ (zerosInBall T).filter (fun ρ => NontrivialZero ρ ∧ ρ.im = 0),
            (zetaZeroMult ρ : ℝ) * (∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2 := by
  rw [QmultTrunc_eq_ofReal_sum_of_RH hRH hf T, Complex.ofReal_re]
  set S : Finset ℂ := (zerosInBall T).filter (fun ρ => NontrivialZero ρ)
  let w : ℂ → ℝ := fun ρ =>
    (zetaZeroMult ρ : ℝ) * (∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2
  change ∑ ρ ∈ S, w ρ = _
  have hS : ∀ ρ ∈ S, starRingEnd ℂ ρ ∈ S := fun ρ hρ => conj_mem_zerosInBall_filter hρ
  have hw : ∀ ρ ∈ S, w (starRingEnd ℂ ρ) = w ρ := by
    intro ρ hρ
    have hnz : NontrivialZero ρ := (Finset.mem_filter.mp hρ).2
    have hcos : (fun u : ℝ => f u * Real.cos (((starRingEnd ℂ) ρ).im * u))
        = fun u : ℝ => f u * Real.cos (ρ.im * u) := by
      funext u
      rw [Complex.conj_im, neg_mul, Real.cos_neg]
    simp only [w]
    rw [zetaZeroMult_conj hnz, hcos]
  have hA : S.filter (fun ρ => 0 < ρ.im) =
      (zerosInBall T).filter (fun ρ => NontrivialZero ρ ∧ 0 < ρ.im) := by
    ext ρ
    simp [S, Finset.mem_filter, and_assoc]
  have hC : S.filter (fun ρ => ρ.im = 0) =
      (zerosInBall T).filter (fun ρ => NontrivialZero ρ ∧ ρ.im = 0) := by
    ext ρ
    simp [S, Finset.mem_filter, and_assoc]
  rw [sum_eq_two_mul_pos_add_zero S w hS hw, hA, hC]

/-! ## 6. Symmetric limits and Weil's criterion for the multiplicity-weighted form -/

/-- `WeilMultSum f L` says that the multiplicity-weighted symmetric truncations
`QmultTrunc f T` converge to `L` as `T → ∞`. -/
def WeilMultSum (f : ℝ → ℝ) (L : ℂ) : Prop :=
  Tendsto (fun T : ℝ => QmultTrunc f T) atTop (𝓝 L)

/-- **Easy direction of Weil's criterion** (note (4.2)) for the multiplicity-weighted
zero sum: under RH every symmetric limit is a nonnegative real number. -/
theorem RH_implies_WeilMultSum_nonneg (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) {L : ℂ} (hL : WeilMultSum f L) :
    L.im = 0 ∧ 0 ≤ L.re := by
  have hre : Tendsto (fun T : ℝ => (QmultTrunc f T).re) atTop (𝓝 L.re) :=
    Complex.reCLM.continuous.tendsto L |>.comp hL
  have him : Tendsto (fun T : ℝ => (QmultTrunc f T).im) atTop (𝓝 L.im) :=
    Complex.imCLM.continuous.tendsto L |>.comp hL
  have hzero : (fun T : ℝ => (QmultTrunc f T).im) =ᶠ[atTop] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
    exact im_QmultTrunc_eq_zero_of_RH hRH hf T
  have him0 : L.im = 0 := by
    have h0 : Tendsto (fun T : ℝ => (QmultTrunc f T).im) atTop (𝓝 (0 : ℝ)) :=
      Tendsto.congr' hzero.symm tendsto_const_nhds
    exact tendsto_nhds_unique him h0
  refine ⟨him0, ?_⟩
  refine ge_of_tendsto hre ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
  exact re_QmultTrunc_nonneg_of_RH hRH hf T

/-- Convergence of the real parts of the multiplicity-weighted truncations. -/
def IsWeilMultLimit (f : ℝ → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun T : ℝ => (QmultTrunc f T).re) atTop (𝓝 L)

/-- Under RH, real convergence of the multiplicity-weighted truncations upgrades to
complex convergence. -/
lemma weilMultSum_of_isWeilMultLimit (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) {L : ℝ} (hL : IsWeilMultLimit f L) :
    WeilMultSum f (L : ℂ) := by
  unfold WeilMultSum
  have him0 : Tendsto (fun T : ℝ => (QmultTrunc f T).im) atTop (𝓝 (0 : ℝ)) := by
    have hzero : (fun T : ℝ => (QmultTrunc f T).im) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
      exact im_QmultTrunc_eq_zero_of_RH hRH hf T
    exact Tendsto.congr' hzero.symm tendsto_const_nhds
  have hprod : Tendsto (fun T : ℝ => ((QmultTrunc f T).re, (QmultTrunc f T).im)) atTop
      (𝓝 (L, 0)) := hL.prodMk_nhds him0
  have hcont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    fun_prop
  have hcomp := (hcont.tendsto (L, (0 : ℝ))).comp hprod
  simp only [Function.comp_def] at hcomp
  have hval : ((L : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (L : ℂ) := by simp
  rw [hval] at hcomp
  exact Tendsto.congr (fun T => Complex.re_add_im (QmultTrunc f T)) hcomp

/-- Multiplicity-weighted Weil positivity: every symmetric limiting value of the
multiplicity-weighted truncated zero sum is nonnegative. -/
def WeilMultPositivity : Prop :=
  ∀ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f → IsWeilMultLimit f L → 0 ≤ L

/-- **Easy direction of Weil's criterion**, limit form, for multiplicity-weighted sums. -/
theorem weilMultPositivity_of_RH (hRH : RiemannHypothesis) : WeilMultPositivity := by
  intro f L hf hL
  exact (RH_implies_WeilMultSum_nonneg hRH hf (weilMultSum_of_isWeilMultLimit hRH hf hL)).2

/-- The multiplicity-weighted Weil quadratic form `Q^{mult}(f)` as a total real function:
the value of the symmetric zero sum when it converges, and `0` otherwise. -/
noncomputable def WeilMultQ (f : ℝ → ℝ) : ℝ :=
  if h : ∃ L : ℝ, IsWeilMultLimit f L then Classical.choose h else 0

lemma WeilMultQ_eq_of_tendsto {f : ℝ → ℝ} {L : ℝ} (h : IsWeilMultLimit f L) :
    WeilMultQ f = L := by
  unfold WeilMultQ
  rw [dif_pos ⟨L, h⟩]
  exact tendsto_nhds_unique (Classical.choose_spec ⟨L, h⟩) h

/-- Convergence of the multiplicity-weighted symmetric zero sum for every even real test
function.  This is the analogue of `WeilConvergence` for the multiplicity-weighted sum;
it is not proved in this file (it follows from absolute convergence of the zero sum for
`C_c^∞` test functions, note R3). -/
def WeilMultConvergence : Prop :=
  ∀ f : ℝ → ℝ, EvenRealTest f → ∃ L : ℝ, IsWeilMultLimit f L

/-- The multiplicity-weighted Weil positivity statement in the form
`∀ f even real, 0 ≤ Q^{mult}(f)`. -/
def WeilMultPositivityQ : Prop :=
  ∀ f : ℝ → ℝ, EvenRealTest f → 0 ≤ WeilMultQ f

theorem weilMultQ_nonneg_of_WeilMultPositivity (hconv : WeilMultConvergence)
    (hpos : WeilMultPositivity) : WeilMultPositivityQ := by
  intro f hf
  obtain ⟨L, hL⟩ := hconv f hf
  rw [WeilMultQ_eq_of_tendsto hL]
  exact hpos f L hf hL

/-- **Weil's criterion, forward direction** for the multiplicity-weighted form: RH
implies `Q^{mult}(f) ≥ 0` for every even real test function. -/
theorem weil_mult_criterion_mp (hRH : RiemannHypothesis) : WeilMultPositivityQ := by
  intro f hf
  unfold WeilMultQ
  by_cases h : ∃ L : ℝ, IsWeilMultLimit f L
  · rw [dif_pos h]
    exact weilMultPositivity_of_RH hRH f (Classical.choose h) hf (Classical.choose_spec h)
  · rw [dif_neg h]

/-- **Weil's converse (1952)** for the multiplicity-weighted form — the deep direction:
positivity of `Q^{mult}(f)` for every even real test function implies the Riemann
hypothesis.  This is *not* proved in this file; it is isolated as an explicit hypothesis. -/
def WeilMultConverse : Prop :=
  WeilMultPositivity → RiemannHypothesis

/-- **Weil's criterion** for the multiplicity-weighted form (conditional on the deep
converse): `RH ↔ ∀ f, ∀ L, Q_T^{mult}(f) → L ⇒ 0 ≤ L`. -/
theorem weil_mult_criterion_of_converse (hconv : WeilMultConverse) :
    RiemannHypothesis ↔ WeilMultPositivity :=
  ⟨weilMultPositivity_of_RH, hconv⟩

/-- **Weil's criterion in the `Q^{mult}(f)` form** (conditional on the deep converse
together with convergence of the multiplicity-weighted zero sums for all even real test
functions). -/
theorem weil_mult_criterion_Q_of_converse (hconv : WeilMultConverse)
    (hlim : WeilMultConvergence) :
    RiemannHypothesis ↔ WeilMultPositivityQ := by
  constructor
  · exact weil_mult_criterion_mp
  · intro hQ
    apply hconv
    intro f L hf hL
    obtain ⟨L', hL'⟩ := hlim f hf
    have h1 : WeilMultQ f = L := WeilMultQ_eq_of_tendsto hL
    have h2 : WeilMultQ f = L' := WeilMultQ_eq_of_tendsto hL'
    rw [← h1]
    exact hQ f hf

/-! ## 7. Relation with the distinct-zero sum -/

/-- If all nontrivial zeros in the ball `|ρ| ≤ T` are simple, the multiplicity-weighted
truncated sum agrees with the distinct-zero snapshot sum `Qtrunc`. -/
theorem QmultTrunc_eq_Qtrunc_of_simple {f : ℝ → ℝ} {T : ℝ}
    (hsimple : ∀ ρ ∈ (zerosInBall T).filter (fun ρ => NontrivialZero ρ),
      zetaZeroMult ρ = 1) :
    QmultTrunc f T = Qtrunc f T := by
  rw [QmultTrunc_eq_sum, Qtrunc]
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  rw [hsimple ρ hρ]
  simp

/-- Global simplicity of the nontrivial zeros of `ζ` (not known unconditionally; under RH
it is equivalent to simplicity on the critical line, also open). -/
def AllNontrivialZerosSimple : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → zetaZeroMult ρ = 1

/-- Under global simplicity the multiplicity-weighted truncations coincide with the
distinct-zero truncations for every `T` and every test function. -/
theorem QmultTrunc_eq_Qtrunc_of_all_simple (hsimple : AllNontrivialZerosSimple)
    (f : ℝ → ℝ) (T : ℝ) :
    QmultTrunc f T = Qtrunc f T := by
  refine QmultTrunc_eq_Qtrunc_of_simple ?_
  intro ρ hρ
  exact hsimple ρ (Finset.mem_filter.mp hρ).2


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

#print axioms WeilPositivity.analyticAt_riemannZeta_of_ne_one
#print axioms WeilPositivity.analyticOrderAt_riemannZeta_ne_top
#print axioms WeilPositivity.zetaZeroMult
#print axioms WeilPositivity.zetaZeroMult_cast_analyticOrderAt
#print axioms WeilPositivity.zetaZeroMult_pos
#print axioms WeilPositivity.meromorphicOrderAt_riemannZeta_eq_cast
#print axioms WeilPositivity.zetaZeroMult_spec
#print axioms WeilPositivity.NontrivialZero_conj
#print axioms WeilPositivity.zetaZeroMult_conj
#print axioms WeilPositivity.meromorphicAt_riemannZeta_of_ne_one
#print axioms WeilPositivity.meromorphicOn_riemannZeta
#print axioms WeilPositivity.zetaDivisor
#print axioms WeilPositivity.zetaDivisor_apply
#print axioms WeilPositivity.zetaDivisor_apply_nontrivialZero
#print axioms WeilPositivity.zerosWithMult
#print axioms WeilPositivity.QmultTrunc
#print axioms WeilPositivity.QmultTrunc_eq_sum
#print axioms WeilPositivity.re_QmultTrunc_nonneg_of_RH
#print axioms WeilPositivity.im_QmultTrunc_eq_zero_of_RH
#print axioms WeilPositivity.QmultTrunc_re_mono_of_RH
#print axioms WeilPositivity.Qtrunc_re_le_QmultTrunc_re_of_RH
#print axioms WeilPositivity.WeilMultSum
#print axioms WeilPositivity.RH_implies_WeilMultSum_nonneg
#print axioms WeilPositivity.IsWeilMultLimit
#print axioms WeilPositivity.weilMultSum_of_isWeilMultLimit
#print axioms WeilPositivity.WeilMultPositivity
#print axioms WeilPositivity.weilMultPositivity_of_RH
#print axioms WeilPositivity.WeilMultQ
#print axioms WeilPositivity.WeilMultQ_eq_of_tendsto
#print axioms WeilPositivity.WeilMultConvergence
#print axioms WeilPositivity.WeilMultPositivityQ
#print axioms WeilPositivity.weilMultQ_nonneg_of_WeilMultPositivity
#print axioms WeilPositivity.weil_mult_criterion_mp
#print axioms WeilPositivity.WeilMultConverse
#print axioms WeilPositivity.weil_mult_criterion_of_converse
#print axioms WeilPositivity.weil_mult_criterion_Q_of_converse
#print axioms WeilPositivity.QmultTrunc_eq_Qtrunc_of_simple
#print axioms WeilPositivity.AllNontrivialZerosSimple
#print axioms WeilPositivity.QmultTrunc_eq_Qtrunc_of_all_simple

#print axioms WeilPositivity.conj_mem_zerosInBall_filter
#print axioms WeilPositivity.sum_eq_two_mul_pos_add_zero
#print axioms WeilPositivity.QmultTrunc_eq_ofReal_sum_of_RH
#print axioms WeilPositivity.QmultTrunc_re_eq_pairing_of_RH
