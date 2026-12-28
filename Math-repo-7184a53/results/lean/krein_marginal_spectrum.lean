import Mathlib

/-!
# Paper E, Theorem 5.3: the corrected marginal spectrum on a factor of signature `(1,1)`

The printed statement gives the spectrum of `η_A ρ_A` as `{(1 ± √5)/2}`.  The corrected statement
is `{-(1 + √5)/2, (√5 - 1)/2}`: the printed pair is the *negative* of the correct one.  Both pairs
have determinant `-1`, so the printed check of the determinant could not detect the error; the
trace does, since the printed pair sums to `1` while `trace (η_A ρ_A) = -1`.

This file formalises the decisive part of the correction for the concrete real matrices
`ρ = !![0,-1;1,1]` and `η_A = diag(1,-1)`.  Contents:

* `etaA_mul_rho` : `η_A ρ = !![0,-1;-1,-1]`, hence `trace = -1` and `det = -1`
  (`trace_etaA_rho`, `det_etaA_rho`), and it is symmetric (`etaA_rho_isSymm`);
* `spectrum_corrected` : `λ` is an eigenvalue of `η_A ρ` iff `λ = -(1+√5)/2 ∨ λ = (√5-1)/2`;
  `spectrum_set_eq` states this as an equality of sets, `spectrum_ne_printed_set` as the
  inequality of sets against the printed pair;
* `not_printed_left_eigenvalue`, `not_printed_right_eigenvalue` : *neither* printed value is an
  eigenvalue.  `printed_pair_not_spectrum` states the same through the trace argument the paper
  now uses: two distinct eigenvalues of a `2 × 2` matrix sum to its trace
  (`add_eq_trace_of_two_eigenvalues`), but the printed pair sums to `1` while
  `trace (η_A ρ) = -1`.  `det_matches_both_pairs` records why the determinant could not catch
  the error: *both* pairs have determinant `-1`;
* `etaA_rho_has_neg_eigenvalue` : the explicit eigenvector `![1, φ]` for the eigenvalue `-φ`,
  where `φ = (1+√5)/2` satisfies `φ² = φ + 1` (`phi_sq`);
* `exists_neg_eigenvalue_of_det_neg` : a real `2 × 2` matrix with negative determinant has a
  negative eigenvalue (symmetry is not needed; the paper's symmetric phrasing is
  `isSymm_exists_neg_eigenvalue_of_det_neg`);
* `etaA_rho_not_posSemidef` : `η_A ρ` is not positive semidefinite.  This is the paper's route:
  `ρ_A = η_A D_A` with `D_A ⪰ 0` and `η_A ρ_A ⪰ 0` together force `det = 0`
  (`det_eq_zero_of_both_posSemidef`), whereas `det (η_A ρ) = -1`;
* `corrected_max_lt_one`, `printed_max_gt_one`, `corrected_min_lt_neg_one` : the corrected
  spectrum lies in `(-(1+√5)/2, (√5-1)/2) ⊂ (-∞, 1)`, with largest eigenvalue `< 1`; the
  printed set has largest member `> 1`.

Formalisation note.  Everything is stated over `ℝ`.  This is a choice of witness, not a limit
of Mathlib: `ℂ` does carry a `PartialOrder` under `open scoped ComplexOrder`, so
`Matrix.PosSemidef` can be stated over `ℂ`.  All matrices here are real, so nothing is lost.
-/

namespace KreinMarginalSpectrum

open Matrix

/-- `η_A = diag(1,-1)` on a factor of signature `(1,1)`. -/
def etaA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The real matrix `ρ = !![0,-1;1,1]` of paper E, Theorem 5.3; `trace ρ = 1`, `det ρ = 1`. -/
def rho : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 1]

/-- The golden ratio `φ = (1+√5)/2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)

theorem phi_def : phi = (1 + Real.sqrt 5) / 2 := rfl

theorem phi_pos : 0 < phi := by
  rw [phi_def]
  have h := sqrt5_pos
  linarith

/-- The defining relation of the golden ratio: `φ² = φ + 1`. -/
theorem phi_sq : phi ^ 2 = phi + 1 := by
  rw [phi_def]
  have h := sqrt5_sq
  linear_combination h / 4

theorem phi_sub_one : phi - 1 = (Real.sqrt 5 - 1) / 2 := by
  rw [phi_def]; ring

theorem neg_phi_eq : -phi = -((1 + Real.sqrt 5) / 2) := by
  rw [phi_def]

/-! ## 1. The product `η_A ρ` and its trace and determinant -/

/-- `η_A ρ = !![0,-1;-1,-1]`. -/
theorem etaA_mul_rho : etaA * rho = !![0, -1; -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [etaA, rho, Matrix.mul_apply, Fin.sum_univ_two]

/-- `trace (η_A ρ) = -1`. -/
theorem trace_etaA_rho : (etaA * rho).trace = -1 := by
  rw [etaA_mul_rho, Matrix.trace_fin_two]
  norm_num

/-- `det (η_A ρ) = -1`. -/
theorem det_etaA_rho : (etaA * rho).det = -1 := by
  rw [etaA_mul_rho, Matrix.det_fin_two]
  norm_num

theorem etaA_rho_isSymm : (etaA * rho).IsSymm := by
  rw [Matrix.IsSymm, etaA_mul_rho]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem trace_rho : rho.trace = 1 := by
  rw [rho, Matrix.trace_fin_two]; norm_num

theorem det_rho : rho.det = 1 := by
  rw [rho, Matrix.det_fin_two]; norm_num

/-! ## 1b. `ρ` is not a Krein state: the conclusion of paper E, Theorem 5.3 -/

/-- `η_A` is an involution: `η_A * η_A = 1`. -/
theorem etaA_mul_etaA : etaA * etaA = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [etaA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- If `ρ = η_A D` then `D = η_A ρ` (multiply by `η_A` on the left). -/
theorem eq_etaA_mul_of_eq_etaA_mul {D : Matrix (Fin 2) (Fin 2) ℝ} (h : rho = etaA * D) :
    D = etaA * rho := by
  rw [h, ← Matrix.mul_assoc, etaA_mul_etaA, Matrix.one_mul]

/-- If `ρ = η_A D` then `trace D = trace (η_A ρ) = -1`. -/
theorem trace_eq_neg_one_of_factor {D : Matrix (Fin 2) (Fin 2) ℝ} (h : rho = etaA * D) :
    D.trace = -1 := by
  rw [eq_etaA_mul_of_eq_etaA_mul h, trace_etaA_rho]

/-- If `ρ = η_A D` then `det D = det (η_A ρ) = -1`. -/
theorem det_eq_neg_one_of_factor {D : Matrix (Fin 2) (Fin 2) ℝ} (h : rho = etaA * D) :
    D.det = -1 := by
  rw [eq_etaA_mul_of_eq_etaA_mul h, det_etaA_rho]

/-- **Paper E, Theorem 5.3, conclusion.**  `ρ` is not a Krein state: there is no positive
semidefinite `D` with `ρ = η_A D`.  Such a `D` would equal `η_A ρ`, whose trace is `-1 < 0`,
while a positive semidefinite matrix has nonnegative trace.  (Its determinant is `-1 < 0` too,
which is the paper's second invariant.) -/
theorem no_posSemidef_factor {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.PosSemidef) :
    rho ≠ etaA * D := by
  intro h
  have htr : D.trace = -1 := trace_eq_neg_one_of_factor h
  have h0 : 0 ≤ D.trace := hD.trace_nonneg
  linarith

/-- The same, in the form of the paper's conclusion: no `D ⪰ 0` with `ρ = η_A D` exists. -/
theorem rho_not_krein_state :
    ¬ ∃ D : Matrix (Fin 2) (Fin 2) ℝ, D.PosSemidef ∧ rho = etaA * D := by
  rintro ⟨D, hD, h⟩
  exact no_posSemidef_factor hD h

/-! ## 2. The eigenvalues: `-φ` and `φ - 1`, i.e. `-(1+√5)/2` and `(√5-1)/2` -/

/-- The vector `![1, φ]` is an eigenvector of `η_A ρ` with eigenvalue `-φ`. -/
theorem etaA_rho_mulVec_phi : (etaA * rho) *ᵥ ![1, phi] = (-phi) • ![1, phi] := by
  ext i
  fin_cases i <;>
    simp [etaA_mul_rho, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination phi_sq

/-! ## 2a. The characteristic polynomial: `λ² + λ - 1` -/

/-- The characteristic-polynomial identity for `2 × 2` matrices. -/
theorem det_sub_smul_one (M : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    (M - mu • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = mu ^ 2 - M.trace * mu + M.det := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp
  ring

/-- `η_A ρ` has characteristic polynomial `λ² + λ - 1`, so its eigenvalues solve
`λ² + λ - 1 = 0`. -/
theorem det_etaA_rho_sub (lam : ℝ) :
    (etaA * rho - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = lam ^ 2 + lam - 1 := by
  rw [det_sub_smul_one, trace_etaA_rho, det_etaA_rho]
  ring

/-- `-φ` and `φ - 1` are exactly the eigenvalues of `η_A ρ`. -/
theorem spectrum_iff (lam : ℝ) :
    (etaA * rho - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      lam = -phi ∨ lam = phi - 1 := by
  rw [det_etaA_rho_sub]
  have hfac : lam ^ 2 + lam - 1 = (lam + phi) * (lam - (phi - 1)) := by
    linear_combination phi_sq
  constructor
  · intro h
    rw [hfac] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact Or.inl (by linear_combination h')
    · exact Or.inr (by linear_combination h')
  · rintro (rfl | h)
    · linear_combination phi_sq
    · subst h; linear_combination phi_sq

/-- The corrected spectrum of `η_A ρ` in the paper's radical form: `-(1+√5)/2` and `(√5-1)/2`. -/
theorem spectrum_corrected (lam : ℝ) :
    (etaA * rho - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      lam = -((1 + Real.sqrt 5) / 2) ∨ lam = (Real.sqrt 5 - 1) / 2 := by
  rw [spectrum_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (by rw [h, neg_phi_eq])
    · exact Or.inr (by rw [h, phi_sub_one])
  · rintro (h | h)
    · exact Or.inl (by rw [h, ← neg_phi_eq])
    · exact Or.inr (by rw [h, ← phi_sub_one])

theorem neg_phi_is_eigenvalue :
    (etaA * rho - (-((1 + Real.sqrt 5) / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 :=
  (spectrum_corrected _).mpr (Or.inl rfl)

theorem phi_sub_one_is_eigenvalue :
    (etaA * rho - ((Real.sqrt 5 - 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 :=
  (spectrum_corrected _).mpr (Or.inr rfl)

theorem corrected_pair_trace : -((1 + Real.sqrt 5) / 2) + (Real.sqrt 5 - 1) / 2 = -1 := by
  ring

theorem corrected_pair_det : -((1 + Real.sqrt 5) / 2) * ((Real.sqrt 5 - 1) / 2) = -1 := by
  have h := sqrt5_sq
  nlinarith [h]

/-- The spectrum of `η_A ρ`, as a set, *is* the corrected set `{-(1+√5)/2, (√5-1)/2}`. -/
theorem spectrum_set_eq :
    {lam : ℝ | (etaA * rho - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0} =
      {-((1 + Real.sqrt 5) / 2), (Real.sqrt 5 - 1) / 2} := by
  ext lam
  simp only [Set.mem_ofPred_eq]
  rw [spectrum_corrected]
  simp

/-! ## 2b. A negative eigenvalue, exhibited -/

/-- The eigenvector `![1, φ]` for the eigenvalue `-φ`. -/
theorem etaA_rho_has_neg_eigenvalue :
    ∃ (v : Fin 2 → ℝ) (mu : ℝ), v ≠ 0 ∧ mu < 0 ∧ (etaA * rho) *ᵥ v = mu • v := by
  refine ⟨![1, phi], -phi, ?_, by linarith [phi_pos], etaA_rho_mulVec_phi⟩
  intro h
  have h0 := congrFun h 0
  simp at h0

/-! ## 2c. The printed pair `{(1 ± √5)/2}` is not the spectrum -/

/-- The printed pair `{(1-√5)/2, (1+√5)/2}` sums to `1`. -/
theorem printed_pair_trace : (1 - Real.sqrt 5) / 2 + (1 + Real.sqrt 5) / 2 = 1 := by
  ring

theorem printed_pair_det : (1 - Real.sqrt 5) / 2 * ((1 + Real.sqrt 5) / 2) = -1 := by
  have h := sqrt5_sq
  nlinarith [h]

theorem printed_pair_distinct : (1 - Real.sqrt 5) / 2 ≠ (1 + Real.sqrt 5) / 2 := by
  intro h
  have hpos := sqrt5_pos
  linarith

/-- Two distinct eigenvalues of a real `2 × 2` matrix sum to its trace. -/
theorem add_eq_trace_of_two_eigenvalues {M : Matrix (Fin 2) (Fin 2) ℝ} {lam mu : ℝ}
    (h1 : (M - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0)
    (h2 : (M - mu • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0) (hne : lam ≠ mu) :
    lam + mu = M.trace := by
  rw [det_sub_smul_one] at h1 h2
  have hkey : (lam - mu) * (lam + mu - M.trace) = 0 := by nlinarith [h1, h2]
  rcases mul_eq_zero.mp hkey with h' | h'
  · exact absurd (by linarith : lam = mu) hne
  · linarith

/-- **The printed spectrum is wrong.**  The trace argument the paper now uses: `η_A ρ` has
`trace = -1`, but the eigenvalues of `η_A ρ` would sum to the trace, while the printed pair sums
to `1`. -/
theorem printed_pair_not_spectrum :
    ¬ ((etaA * rho - ((1 - Real.sqrt 5) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
        (etaA * rho - ((1 + Real.sqrt 5) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0) := by
  rintro ⟨h1, h2⟩
  have hsum := add_eq_trace_of_two_eigenvalues h1 h2 printed_pair_distinct
  rw [printed_pair_trace, trace_etaA_rho] at hsum
  norm_num at hsum

/-- The spectrum of `η_A ρ` is **not** the printed set `{(1-√5)/2, (1+√5)/2}`. -/
theorem spectrum_ne_printed_set :
    {lam : ℝ | (etaA * rho - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0} ≠
      {(1 - Real.sqrt 5) / 2, (1 + Real.sqrt 5) / 2} := by
  intro h
  have h1 : (1 - Real.sqrt 5) / 2 ∈
      {lam : ℝ | (etaA * rho - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0} := by
    rw [h]; simp
  have h2 : (1 + Real.sqrt 5) / 2 ∈
      {lam : ℝ | (etaA * rho - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0} := by
    rw [h]; simp
  exact printed_pair_not_spectrum ⟨h1, h2⟩

/-- Neither printed value is an eigenvalue of `η_A ρ`. -/
theorem not_printed_left_eigenvalue :
    (etaA * rho - ((1 - Real.sqrt 5) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
  rw [det_etaA_rho_sub]
  intro h
  have h5 := sqrt5_sq
  nlinarith [h5, h]

theorem not_printed_right_eigenvalue :
    (etaA * rho - ((1 + Real.sqrt 5) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
  rw [det_etaA_rho_sub]
  intro h
  have h5 := sqrt5_sq
  nlinarith [h5, h]

/-- The printed pair is the negative of the corrected one; this is why the two pairs agree in
the determinant and differ only in the trace. -/
theorem printed_pair_is_neg_corrected :
    (1 - Real.sqrt 5) / 2 = -((Real.sqrt 5 - 1) / 2) ∧
      (1 + Real.sqrt 5) / 2 = -(-((1 + Real.sqrt 5) / 2)) := by
  constructor <;> ring

/-- Both candidate pairs have determinant `-1`, which is `det (η_A ρ)`: the determinant cannot
distinguish them, only the trace can.  (This is presumably why the printed argument, which
checked the determinant, went through.) -/
theorem det_matches_both_pairs :
    (etaA * rho).det = (1 - Real.sqrt 5) / 2 * ((1 + Real.sqrt 5) / 2) ∧
      (etaA * rho).det = -((1 + Real.sqrt 5) / 2) * ((Real.sqrt 5 - 1) / 2) := by
  constructor
  · rw [det_etaA_rho]; exact printed_pair_det.symm
  · rw [det_etaA_rho]; exact corrected_pair_det.symm

theorem det_etaA_rho_ne_one : (etaA * rho).det ≠ 1 := by
  rw [det_etaA_rho]
  norm_num

theorem trace_ne_printed_sum :
    Matrix.trace (etaA * rho) ≠ (1 - Real.sqrt 5) / 2 + (1 + Real.sqrt 5) / 2 := by
  rw [printed_pair_trace, trace_etaA_rho]
  norm_num

/-! ## 2d. Size of the two spectra: the corrected one stays below `1`, the printed one does not -/

/-- The corrected largest eigenvalue is below `1`. -/
theorem corrected_max_lt_one : (Real.sqrt 5 - 1) / 2 < 1 := by
  have h5 := sqrt5_sq
  have hpos := sqrt5_pos
  nlinarith

/-- The printed largest value is above `1`. -/
theorem printed_max_gt_one : 1 < (1 + Real.sqrt 5) / 2 := by
  have h5 := sqrt5_sq
  have hpos := sqrt5_pos
  nlinarith

/-- The corrected smallest eigenvalue is below `-1`. -/
theorem corrected_min_lt_neg_one : -((1 + Real.sqrt 5) / 2) < -1 := by
  have h5 := sqrt5_sq
  have hpos := sqrt5_pos
  nlinarith

/-! ## 3. Negative determinant forces a negative eigenvalue, and non-positive-semidefiniteness -/

/-- **A real `2 × 2` matrix with negative determinant has a negative eigenvalue.**  The
characteristic polynomial `λ² - t λ + d` has discriminant `t² - 4d > 0`, so it has real roots
`(t ± s)/2`; their product is `d < 0`, so the smaller one is negative.  Symmetry is not needed. -/
theorem exists_neg_eigenvalue_of_det_neg {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det < 0) :
    ∃ (v : Fin 2 → ℝ) (mu : ℝ), v ≠ 0 ∧ mu < 0 ∧ M *ᵥ v = mu • v := by
  set t := M.trace with ht
  set d := M.det with hd
  have hdneg : d < 0 := by rw [hd]; exact hdet
  have hdis : 0 < t ^ 2 - 4 * d := by nlinarith [sq_nonneg t]
  set s := Real.sqrt (t ^ 2 - 4 * d) with hs
  have hs_sq : s ^ 2 = t ^ 2 - 4 * d := by
    rw [hs]
    exact Real.sq_sqrt (le_of_lt hdis)
  have hs_pos : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.2 hdis
  set mu := (t - s) / 2 with hmu
  set nu := (t + s) / 2 with hnu
  have hprod : mu * nu = d := by
    rw [hmu, hnu]
    nlinarith [hs_sq]
  have hlt : mu < nu := by
    rw [hmu, hnu]; linarith [hs_pos]
  have hmuneg : mu < 0 := by nlinarith [hprod, hlt, hdneg]
  have hchar : (M - mu • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    rw [det_sub_smul_one, ← ht, ← hd, hmu]
    nlinarith [hs_sq]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hchar
  refine ⟨v, mu, hv0, hmuneg, ?_⟩
  have h2 := hv
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  exact sub_eq_zero.mp h2

/-- The paper's phrasing: a real *symmetric* `2 × 2` matrix with negative determinant has a
negative eigenvalue. -/
theorem isSymm_exists_neg_eigenvalue_of_det_neg {M : Matrix (Fin 2) (Fin 2) ℝ} (_hM : M.IsSymm)
    (hdet : M.det < 0) :
    ∃ (v : Fin 2 → ℝ) (mu : ℝ), v ≠ 0 ∧ mu < 0 ∧ M *ᵥ v = mu • v :=
  exists_neg_eigenvalue_of_det_neg hdet

/-- A real `2 × 2` matrix with negative determinant is not positive semidefinite, by
`Matrix.PosSemidef.det_nonneg`. -/
theorem not_posSemidef_of_det_neg {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det < 0) :
    ¬ M.PosSemidef := by
  intro h
  exact absurd h.det_nonneg (not_le.mpr hdet)

theorem etaA_rho_det_neg : (etaA * rho).det < 0 := by
  rw [det_etaA_rho]
  norm_num

/-- **`η_A ρ` is not positive semidefinite.**  Note that this alone does not separate the
printed from the corrected spectrum: both pairs consist of one negative and one positive number,
and both have determinant `-1`.  The trace is what discriminates
(`printed_pair_not_spectrum`). -/
theorem etaA_rho_not_posSemidef : ¬ (etaA * rho).PosSemidef :=
  not_posSemidef_of_det_neg etaA_rho_det_neg

/-- The same conclusion from the quadratic form, with the explicit witness `![1, φ]`:
`![1,φ] ⬝ (η_A ρ ![1,φ]) = -(3φ+1) < 0`. -/
theorem etaA_rho_not_posSemidef_quadratic : ¬ (etaA * rho).PosSemidef := by
  intro h
  have hq := h.dotProduct_mulVec_nonneg ![1, phi]
  rw [etaA_rho_mulVec_phi] at hq
  simp [dotProduct, Fin.sum_univ_two] at hq
  nlinarith [phi_pos, phi_sq]

/-- The paper's route: if `ρ_A = η_A D_A` with `D_A ⪰ 0` **and** `ρ_A ⪰ 0`, then
`det ρ_A = 0`, because `det (η_A D) = -det D` while both determinants are nonnegative. -/
theorem det_eq_zero_of_both_posSemidef {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.PosSemidef)
    (h : (etaA * D).PosSemidef) : (etaA * D).det = 0 := by
  have h1 : 0 ≤ D.det := hD.det_nonneg
  have h2 : 0 ≤ (etaA * D).det := h.det_nonneg
  have h3 : (etaA * D).det = -D.det := by
    rw [Matrix.det_mul]
    have h4 : etaA.det = -1 := by
      rw [etaA, Matrix.det_fin_two]
      norm_num
    rw [h4]
    ring
  linarith

end KreinMarginalSpectrum

#print axioms KreinMarginalSpectrum.sqrt5_sq
#print axioms KreinMarginalSpectrum.sqrt5_pos
#print axioms KreinMarginalSpectrum.phi_def
#print axioms KreinMarginalSpectrum.phi_pos
#print axioms KreinMarginalSpectrum.phi_sub_one
#print axioms KreinMarginalSpectrum.neg_phi_eq
#print axioms KreinMarginalSpectrum.etaA_mul_rho
#print axioms KreinMarginalSpectrum.trace_etaA_rho
#print axioms KreinMarginalSpectrum.det_etaA_rho
#print axioms KreinMarginalSpectrum.etaA_rho_isSymm
#print axioms KreinMarginalSpectrum.etaA_mul_etaA
#print axioms KreinMarginalSpectrum.eq_etaA_mul_of_eq_etaA_mul
#print axioms KreinMarginalSpectrum.trace_eq_neg_one_of_factor
#print axioms KreinMarginalSpectrum.det_eq_neg_one_of_factor
#print axioms KreinMarginalSpectrum.no_posSemidef_factor
#print axioms KreinMarginalSpectrum.rho_not_krein_state
#print axioms KreinMarginalSpectrum.trace_rho
#print axioms KreinMarginalSpectrum.det_rho
#print axioms KreinMarginalSpectrum.phi_sq
#print axioms KreinMarginalSpectrum.etaA_rho_mulVec_phi
#print axioms KreinMarginalSpectrum.det_sub_smul_one
#print axioms KreinMarginalSpectrum.det_etaA_rho_sub
#print axioms KreinMarginalSpectrum.spectrum_iff
#print axioms KreinMarginalSpectrum.spectrum_corrected
#print axioms KreinMarginalSpectrum.neg_phi_is_eigenvalue
#print axioms KreinMarginalSpectrum.phi_sub_one_is_eigenvalue
#print axioms KreinMarginalSpectrum.corrected_pair_trace
#print axioms KreinMarginalSpectrum.corrected_pair_det
#print axioms KreinMarginalSpectrum.spectrum_set_eq
#print axioms KreinMarginalSpectrum.spectrum_ne_printed_set
#print axioms KreinMarginalSpectrum.etaA_rho_has_neg_eigenvalue
#print axioms KreinMarginalSpectrum.printed_pair_trace
#print axioms KreinMarginalSpectrum.printed_pair_det
#print axioms KreinMarginalSpectrum.printed_pair_distinct
#print axioms KreinMarginalSpectrum.add_eq_trace_of_two_eigenvalues
#print axioms KreinMarginalSpectrum.printed_pair_not_spectrum
#print axioms KreinMarginalSpectrum.not_printed_left_eigenvalue
#print axioms KreinMarginalSpectrum.not_printed_right_eigenvalue
#print axioms KreinMarginalSpectrum.printed_pair_is_neg_corrected
#print axioms KreinMarginalSpectrum.det_matches_both_pairs
#print axioms KreinMarginalSpectrum.det_etaA_rho_ne_one
#print axioms KreinMarginalSpectrum.corrected_max_lt_one
#print axioms KreinMarginalSpectrum.printed_max_gt_one
#print axioms KreinMarginalSpectrum.corrected_min_lt_neg_one
#print axioms KreinMarginalSpectrum.trace_ne_printed_sum
#print axioms KreinMarginalSpectrum.exists_neg_eigenvalue_of_det_neg
#print axioms KreinMarginalSpectrum.isSymm_exists_neg_eigenvalue_of_det_neg
#print axioms KreinMarginalSpectrum.not_posSemidef_of_det_neg
#print axioms KreinMarginalSpectrum.etaA_rho_det_neg
#print axioms KreinMarginalSpectrum.etaA_rho_not_posSemidef
#print axioms KreinMarginalSpectrum.etaA_rho_not_posSemidef_quadratic
#print axioms KreinMarginalSpectrum.det_eq_zero_of_both_posSemidef
