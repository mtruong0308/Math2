/-
  Independent audit lemmas for the m1 snapshot `Snapshot.lean`
  (Weil positivity, Task B).

  These lemmas do not modify the snapshot; they supply statement-level checks
  and corrections identified in REPORT.md:

  * pole-term normalisation `Φ(1) = F(-i/2)`, `Φ(0) = F(i/2)`, `Φ(1)=Φ(0)`
    (note (3.1)/(3.2)/(4.7): `2 F(i/2)^2`);
  * conjugation symmetry of the nontrivial zero set and of the truncation
    (note (4.2): pairing `ρ ↔ conj ρ`);
  * the distinct-zero truncation under RH equals the sum of real squares and
    splits into `2 * (positive ordinates) + (zero at 1/2, if present)`;
  * ball truncation vs vertical-strip truncation under RH (reparametrisation
    `|ρ| ≤ √(T²+1/4) ↔ |Im ρ| ≤ T`);
  * nonnegative multiplicity weights preserve the RH positivity.
-/
import Mathlib
import Snapshot

open Real Filter MeasureTheory
open scoped Topology ComplexConjugate
open Classical

open WeilPositivity

namespace WeilAudit

/-- The nontrivial zeros in the closed ball of radius `T` (same filter as
`Qtrunc`, packaged as a named finset). -/
noncomputable def zBall (T : ℝ) : Finset ℂ :=
  (zerosInBall T).filter (fun ρ => NontrivialZero ρ)

lemma mem_zBall {T : ℝ} {ρ : ℂ} :
    ρ ∈ zBall T ↔ ρ ∈ zerosInBall T ∧ NontrivialZero ρ := by
  simp [zBall]

/-! ## 1. Pole terms and the Fourier/Mellin convention -/

/-- `F(i/2) = Φ(0)` in the note's convention `F(z)=∫ f(u)e^{izu}du`,
`Φ(s)=∫ f(u)e^{(s-1/2)u}du`.  This is the pole term `F(i/2)^2` of (4.7). -/
theorem fhat_I_div_two_eq_Phi_zero (f : ℝ → ℝ) :
    fhat f (Complex.I / 2) = Phi f 0 := by
  simp only [fhat, Phi]
  apply integral_congr_ae
  filter_upwards with u
  have h' : Complex.I * (Complex.I / 2) = (0 - 1 / 2 : ℂ) := by
    rw [show Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 by ring,
      Complex.I_mul_I]
    norm_num
  have hexp : Complex.I * (Complex.I / 2) * (u : ℂ) = (0 - 1 / 2 : ℂ) * (u : ℂ) := by
    rw [h']
  rw [hexp]

/-- `Φ(1) = F(-i/2)`. -/
theorem Phi_one_eq_fhat_neg_I_div_two (f : ℝ → ℝ) :
    Phi f 1 = fhat f (-Complex.I / 2) := by
  rw [Phi_eq_fhat]
  congr 1
  field_simp
  rw [Complex.I_sq]
  norm_num

/-- The two pole terms of (3.1) are equal for even `f`, equivalently
`F(i/2) = F(-i/2)`; this gives the `2 F(i/2)^2` of (4.7). -/
theorem fhat_I_div_two_eq_fhat_neg_I_div_two {f : ℝ → ℝ} (hf : Function.Even f) :
    fhat f (Complex.I / 2) = fhat f (-Complex.I / 2) := by
  rw [fhat_I_div_two_eq_Phi_zero, ← Phi_one_eq_fhat_neg_I_div_two]
  exact (Phi_one_eq_Phi_zero f hf).symm

/-! ## 2. Conjugation symmetry of zeros and summands -/

/-- The nontrivial-zero predicate is invariant under complex conjugation. -/
theorem NontrivialZero.conj {ρ : ℂ} (h : NontrivialZero ρ) :
    NontrivialZero (conj ρ) := by
  refine ⟨mem_riemannZetaZeros.mpr ?_, ?_, ?_⟩
  · rw [riemannZeta_conj, mem_riemannZetaZeros.mp h.1, map_zero]
  · intro hc
    apply h.2.1
    have := congrArg conj hc
    simpa using this
  · rintro ⟨n, hn⟩
    apply h.2.2
    refine ⟨n, ?_⟩
    have hc := congrArg conj hn
    simpa [Complex.conj_ofNat, Complex.conj_natCast] using hc

/-- The closed ball of zeros is invariant under conjugation. -/
theorem conj_mem_zerosInBall {T : ℝ} {ρ : ℂ} (h : ρ ∈ zerosInBall T) :
    conj ρ ∈ zerosInBall T := by
  rw [mem_zerosInBall] at h ⊢
  refine ⟨?_, ?_⟩
  · simpa [Complex.norm_conj] using h.1
  · rw [riemannZeta_conj, h.2, map_zero]

/-- Conjugation preserves membership in `zBall T`. -/
theorem conj_mem_zBall {T : ℝ} {ρ : ℂ} (h : ρ ∈ zBall T) : conj ρ ∈ zBall T := by
  rw [mem_zBall] at h ⊢
  exact ⟨conj_mem_zerosInBall h.1, NontrivialZero.conj h.2⟩

/-- Conjugation invariance of `(Phi f ρ)^2` under RH. -/
theorem Phi_sq_conj_eq_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) {ρ : ℂ} (hρ : NontrivialZero ρ) :
    (Phi f (conj ρ)) ^ 2 = (Phi f ρ) ^ 2 := by
  have hconj : Phi f (conj ρ) = conj (Phi f ρ) := (Phi_conj f ρ).symm
  rw [hconj, ← map_pow]
  have hreal : conj ((Phi f ρ) ^ 2) = (Phi f ρ) ^ 2 := by
    rw [Phi_sq_eq_of_RH hRH hf hρ]
    simp
  exact hreal

/-! ## 3. The distinct-zero truncation as a sum of real squares -/

/-- Under RH, the truncation is the sum of the real squares
`F(Im ρ)^2 = (∫ f(u) cos(Im ρ · u) du)^2`. -/
theorem Qtrunc_eq_ofReal_sum_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    Qtrunc f T = Complex.ofReal
      (∑ ρ ∈ zBall T, (∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2) := by
  unfold Qtrunc
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  exact Phi_sq_eq_of_RH hRH hf (Finset.mem_filter.mp hρ).2

/-- The negative-imaginary zeros contribute the same as the positive-imaginary
ones, by `ρ ↦ conj ρ`. -/
theorem sum_neg_eq_sum_pos_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    (∑ ρ ∈ (zBall T).filter (fun ρ => ρ.im < 0), (Phi f ρ) ^ 2)
      = ∑ ρ ∈ (zBall T).filter (fun ρ => 0 < ρ.im), (Phi f ρ) ^ 2 := by
  refine Finset.sum_bij (fun ρ _ => conj ρ) ?_ ?_ ?_ ?_
  · intro ρ hρ
    simp only [Finset.mem_filter] at hρ ⊢
    exact ⟨conj_mem_zBall hρ.1, by simpa using hρ.2⟩
  · intro ρ₁ _ ρ₂ _ h
    exact star_injective h
  · intro ρ hρ
    simp only [Finset.mem_filter] at hρ
    refine ⟨conj ρ, ?_, Complex.conj_conj ρ⟩
    simp only [Finset.mem_filter]
    exact ⟨conj_mem_zBall hρ.1, by simpa using hρ.2⟩
  · intro ρ hρ
    simp only [Finset.mem_filter] at hρ
    have hz : NontrivialZero ρ := (mem_zBall.mp hρ.1).2
    exact (Phi_sq_conj_eq_of_RH hRH hf hz).symm

/-- Under RH, the only nontrivial zero with `Im ρ = 0` is `ρ = 1/2`. -/
theorem eq_half_of_im_eq_zero_of_RH (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : NontrivialZero ρ) (him : ρ.im = 0) : ρ = 1 / 2 := by
  have hre := hRH ρ hρ.zeta_eq_zero hρ.2.2 hρ.2.1
  apply Complex.ext
  · simp [hre]
  · simp [him]

/-- The `Im ρ = 0` part of the truncation is the single term at `ρ = 1/2`
if `1/2` is a zero in the ball, and zero otherwise. -/
theorem sum_im_eq_zero_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (_hf : EvenRealTest f) (T : ℝ) :
    (∑ ρ ∈ (zBall T).filter (fun ρ => ρ.im = 0), (Phi f ρ) ^ 2)
      = if (1 / 2 : ℂ) ∈ zBall T then (Phi f (1 / 2)) ^ 2 else 0 := by
  by_cases h : (1 / 2 : ℂ) ∈ zBall T
  · have hsingle : (zBall T).filter (fun ρ => ρ.im = 0) = {1 / 2} := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hρZ, him0⟩
        exact eq_half_of_im_eq_zero_of_RH hRH (mem_zBall.mp hρZ).2 him0
      · intro hρ
        subst hρ
        refine ⟨h, ?_⟩
        norm_num
    rw [hsingle, Finset.sum_singleton, if_pos h]
  · have hempty : (zBall T).filter (fun ρ => ρ.im = 0) = ∅ := by
      ext ρ
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hρZ, him0⟩
      exact h (eq_half_of_im_eq_zero_of_RH hRH (mem_zBall.mp hρZ).2 him0 ▸ hρZ)
    rw [hempty, Finset.sum_empty, if_neg h]

/-- **Note (4.2), distinct-zero truncation, paired form.**  Under RH,
`Q_T(f) = 2 Σ_{Im ρ>0} Φ(ρ)^2 + (Φ(1/2)^2 if 1/2 is a zero in the ball)`,
and each `Φ(ρ)^2 = F(Im ρ)^2` is a real square. -/
theorem Qtrunc_eq_pair_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    Qtrunc f T =
      (if (1 / 2 : ℂ) ∈ zBall T then (Phi f (1 / 2)) ^ 2 else 0)
      + 2 * ∑ ρ ∈ (zBall T).filter (fun ρ => 0 < ρ.im), (Phi f ρ) ^ 2 := by
  have hsum : Qtrunc f T =
      (∑ ρ ∈ (zBall T).filter (fun ρ => 0 < ρ.im), (Phi f ρ) ^ 2)
      + (∑ ρ ∈ (zBall T).filter (fun ρ => ρ.im < 0), (Phi f ρ) ^ 2)
      + (∑ ρ ∈ (zBall T).filter (fun ρ => ρ.im = 0), (Phi f ρ) ^ 2) := by
    let P := (zBall T).filter (fun ρ => 0 < ρ.im)
    let N := (zBall T).filter (fun ρ => ρ.im < 0)
    let Z0 := (zBall T).filter (fun ρ => ρ.im = 0)
    have hcover : zBall T = P ∪ (N ∪ Z0) := by
      ext ρ
      simp only [P, N, Z0, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hρ
        rcases lt_trichotomy ρ.im 0 with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨hρ, hlt⟩)
        · exact Or.inr (Or.inr ⟨hρ, heq⟩)
        · exact Or.inl ⟨hρ, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hPN : Disjoint P (N ∪ Z0) := by
      rw [Finset.disjoint_union_right]
      constructor
      · rw [Finset.disjoint_filter]; intro ρ _ h1 h2; exact absurd h2 (not_lt.mpr h1.le)
      · rw [Finset.disjoint_filter]; intro ρ _ h1 h2; linarith
    have hNZ : Disjoint N Z0 := by
      rw [Finset.disjoint_filter]; intro ρ _ h1 h2; linarith
    calc Qtrunc f T = ∑ ρ ∈ zBall T, (Phi f ρ) ^ 2 := rfl
      _ = ∑ ρ ∈ P ∪ (N ∪ Z0), (Phi f ρ) ^ 2 := by rw [hcover]
      _ = (∑ ρ ∈ P, (Phi f ρ) ^ 2) + (∑ ρ ∈ N ∪ Z0, (Phi f ρ) ^ 2) :=
            Finset.sum_union hPN
      _ = (∑ ρ ∈ P, (Phi f ρ) ^ 2)
            + ((∑ ρ ∈ N, (Phi f ρ) ^ 2) + (∑ ρ ∈ Z0, (Phi f ρ) ^ 2)) := by
            rw [Finset.sum_union hNZ]
      _ = _ := by simp only [P, N, Z0]; ring
  rw [hsum, sum_neg_eq_sum_pos_of_RH hRH hf T, sum_im_eq_zero_of_RH hRH hf T]
  ring

/-! ## 4. Ball truncation versus vertical-strip truncation -/

/-- The vertical-strip truncation (filtering by `|Im ρ| ≤ T` inside the ball
that contains the critical-line zeros with `|Im ρ| ≤ T`). -/
noncomputable def Qstrip (f : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ (zBall (Real.sqrt (T ^ 2 + 1 / 4))).filter (fun ρ => |ρ.im| ≤ T),
    (Phi f ρ) ^ 2

/-- Under RH, the ball cutoff `|ρ| ≤ √(T²+1/4)` is exactly the strip cutoff
`|Im ρ| ≤ T` for `T ≥ 0`.  This is audit caveat (ii): the snapshot's ball
truncation and the note's strip truncation differ only by this reparametrisation
(on RH). -/
theorem Qstrip_eq_Qtrunc_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (_hf : EvenRealTest f) {T : ℝ} (hT : 0 ≤ T) :
    Qstrip f T = Qtrunc f (Real.sqrt (T ^ 2 + 1 / 4)) := by
  have hQ : Qtrunc f (Real.sqrt (T ^ 2 + 1 / 4)) =
      ∑ ρ ∈ zBall (Real.sqrt (T ^ 2 + 1 / 4)), (Phi f ρ) ^ 2 := rfl
  rw [hQ]
  unfold Qstrip
  congr 1
  ext ρ
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hρ, _⟩
    exact hρ
  · intro hρ
    refine ⟨hρ, ?_⟩
    have hball := (mem_zBall.mp hρ).1
    have hnz := (mem_zBall.mp hρ).2
    rw [mem_zerosInBall] at hball
    have hre : ρ.re = 1 / 2 := hRH ρ hball.2 hnz.2.2 hnz.2.1
    have hnorm_le : ‖ρ‖ ≤ Real.sqrt (T ^ 2 + 1 / 4) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball.1
    have hsq_le : ‖ρ‖ ^ 2 ≤ (Real.sqrt (T ^ 2 + 1 / 4)) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg ρ) hnorm_le 2
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ T ^ 2 + 1 / 4)] at hsq_le
    rw [Complex.sq_norm, Complex.normSq_apply, hre] at hsq_le
    have himsq : ρ.im ^ 2 ≤ T ^ 2 := by nlinarith
    have habs : |ρ.im| ≤ |T| := by
      exact (sq_le_sq.mp (by simpa [sq_abs] using himsq))
    rwa [abs_of_nonneg hT] at habs

/-! ## 5. Multiplicity weights -/

/-- Any nonnegative real weighting of the distinct zeros (in particular the
multiplicity function `ρ ↦ m(ρ)`, which is a nonnegative integer) preserves the
RH positivity of the zero-side sum.  This is a purely algebraic observation:
the snapshot's termwise proof only needs nonnegative summands. -/
theorem weighted_Qtrunc_re_nonneg_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (w : ℂ → ℝ) (hw : ∀ ρ, 0 ≤ w ρ) (T : ℝ) :
    0 ≤ (∑ ρ ∈ zBall T, (w ρ : ℂ) * (Phi f ρ) ^ 2).re := by
  rw [Complex.re_sum]
  refine Finset.sum_nonneg ?_
  intro ρ hρ
  rw [Phi_sq_eq_of_RH hRH hf (mem_zBall.mp hρ).2]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hw ρ) (sq_nonneg _)

/-- The same weighted sum is real under RH. -/
theorem weighted_Qtrunc_im_eq_zero_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (_hf : EvenRealTest f) (w : ℂ → ℝ) (T : ℝ) :
    (∑ ρ ∈ zBall T, (w ρ : ℂ) * (Phi f ρ) ^ 2).im = 0 := by
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero ?_
  intro ρ hρ
  rw [Phi_sq_eq_of_RH hRH _hf (mem_zBall.mp hρ).2]
  rw [← Complex.ofReal_mul, Complex.ofReal_im]

/-! ## 6. Real-part convergence versus complex convergence -/

/-- The faithful complex convergence of the truncated zero sums.  The snapshot's
`WeilConvergence` asks only for convergence of the real parts; without RH that
is weaker.  Under RH the two notions coincide (the imaginary parts vanish
eventually, `im_Qtrunc_eq_zero_of_RH`). -/
def WeilConvergenceC : Prop :=
  ∀ f : ℝ → ℝ, EvenRealTest f → ∃ L : ℂ, WeilSum f L

theorem weilConvergenceC_iff_of_RH (hRH : RiemannHypothesis) :
    WeilConvergenceC ↔ WeilConvergence := by
  constructor
  · intro h f hf
    obtain ⟨L, hL⟩ := h f hf
    exact ⟨L.re, Complex.reCLM.continuous.tendsto L |>.comp hL⟩
  · intro h f hf
    obtain ⟨L, hL⟩ := h f hf
    exact ⟨(L : ℂ), weilSum_of_isWeilLimit hRH hf hL⟩

/-! ## 7. Junk-value behaviour of `WeilQ` -/

/-- If the real-part truncations do not converge, `WeilQ` takes the junk value
`0`.  This makes `weil_criterion_mp : RH → WeilPositivityQ` formally true but
vacuous on non-convergent test functions; the faithful form is
`weilPositivity_of_RH` (limit form) or the version assuming `WeilConvergence`. -/
theorem WeilQ_eq_zero_of_no_limit {f : ℝ → ℝ}
    (h : ¬ ∃ L : ℝ, IsWeilLimit f L) : WeilQ f = 0 := by
  unfold WeilQ
  rw [dif_neg h]

end WeilAudit

#print axioms WeilAudit.fhat_I_div_two_eq_Phi_zero
#print axioms WeilAudit.Phi_one_eq_fhat_neg_I_div_two
#print axioms WeilAudit.fhat_I_div_two_eq_fhat_neg_I_div_two
#print axioms WeilAudit.NontrivialZero.conj
#print axioms WeilAudit.conj_mem_zerosInBall
#print axioms WeilAudit.conj_mem_zBall
#print axioms WeilAudit.Phi_sq_conj_eq_of_RH
#print axioms WeilAudit.Qtrunc_eq_ofReal_sum_of_RH
#print axioms WeilAudit.sum_neg_eq_sum_pos_of_RH
#print axioms WeilAudit.eq_half_of_im_eq_zero_of_RH
#print axioms WeilAudit.sum_im_eq_zero_of_RH
#print axioms WeilAudit.Qtrunc_eq_pair_of_RH
#print axioms WeilAudit.Qstrip_eq_Qtrunc_of_RH
#print axioms WeilAudit.weighted_Qtrunc_re_nonneg_of_RH
#print axioms WeilAudit.weighted_Qtrunc_im_eq_zero_of_RH
#print axioms WeilAudit.WeilConvergenceC
#print axioms WeilAudit.weilConvergenceC_iff_of_RH
#print axioms WeilAudit.WeilQ_eq_zero_of_no_limit
