/-
  Paper C (*Quantum channels on Krein spaces*), Theorem 3.1: the extreme points of the
  Krein state set.

  The paper's state set is `S_η = {η D : D ⪰ 0, Tr (η D) = 1}` (`thm:states`).  Theorem 3.1
  claims that its extreme points are exactly `η |v⟩⟨v|` with `[v,v] = 1`.

  Everything here is finite dimensional and algebraic: over `ℝ`, for a finite index type `ι`,
  we prove the general theorem that for a positive semidefinite `D` and *any* real-linear
  functional `φ` with `φ D = 1`, `D` is an extreme point of `{A ⪰ 0 : φ A = 1}` if and only if
  `D = v vᵀ` is rank one.  Applied to `φ = Tr (η ·)` this is Theorem 3.1's extremality claim in
  the `D`-picture (the paper's `D` is our `D`, the paper's state is `ρ = η D`); the last section
  transfers it to the paper's own normalisation, `ext S_η = {η |v⟩⟨v| : [v,v] = 1}`.

  Nothing analytic is used: there is no spectral theorem, no eigenvalue, no limit.  The two
  engines are

  * the Cauchy–Schwarz inequality for the semidefinite form `(x,y) ↦ x ⬝ᵥ (D *ᵥ y)`, which gives
    the exact rank-one decomposition `D = (D x)(D x)ᵀ / (x ⬝ᵥ D x) + (D − ...)` of any `D` with
    a positive direction, and
  * the elementary fact that an extreme point of the *trace-one* slice must be the whole of each
    face it lies in, which in rank `≥ 2` is violated by rescaling the two summands.
-/
import Mathlib

set_option autoImplicit false

noncomputable section

open Matrix

namespace KreinStates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## 1. The semidefinite toolkit -/

/-- A positive semidefinite real matrix is symmetric. -/
theorem transpose_eq_of_posSemidef {D : Matrix ι ι ℝ} (hD : D.PosSemidef) : Dᵀ = D := by
  ext i j
  simpa using hD.isHermitian.apply i j

/-- The form `(x,y) ↦ x ⬝ᵥ (D *ᵥ y)` of a positive semidefinite `D` is symmetric. -/
theorem dotProduct_mulVec_comm {D : Matrix ι ι ℝ} (hD : D.PosSemidef) (x y : ι → ℝ) :
    x ⬝ᵥ (D *ᵥ y) = y ⬝ᵥ (D *ᵥ x) := by
  rw [← dotProduct_transpose_mulVec (A := D) (x := y) (y := x), transpose_eq_of_posSemidef hD]

/-- Expansion of the semidefinite form along the line `x + t • y`. -/
theorem dotProduct_quadratic {D : Matrix ι ι ℝ} (hD : D.PosSemidef) (x y : ι → ℝ) (t : ℝ) :
    (x + t • y) ⬝ᵥ (D *ᵥ (x + t • y))
      = x ⬝ᵥ (D *ᵥ x) + 2 * t * (x ⬝ᵥ (D *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (D *ᵥ y)) := by
  have hsym : x ⬝ᵥ (D *ᵥ y) = y ⬝ᵥ (D *ᵥ x) := dotProduct_mulVec_comm hD x y
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_dotProduct, add_dotProduct, smul_eq_mul]
  rw [hsym]
  ring

/-- **Cauchy–Schwarz for a positive semidefinite matrix.** -/
theorem sq_dotProduct_le {D : Matrix ι ι ℝ} (hD : D.PosSemidef) (x y : ι → ℝ) :
    (x ⬝ᵥ (D *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (D *ᵥ x)) * (y ⬝ᵥ (D *ᵥ y)) := by
  set qx := x ⬝ᵥ (D *ᵥ x) with hqx
  set c := x ⬝ᵥ (D *ᵥ y) with hc
  set qy := y ⬝ᵥ (D *ᵥ y) with hqy
  have hq : ∀ t : ℝ, 0 ≤ qx + 2 * t * c + t ^ 2 * qy := by
    intro t
    rw [hqx, hc, hqy, ← dotProduct_quadratic hD]
    exact hD.dotProduct_mulVec_nonneg _
  have hqy0 : 0 ≤ qy := by rw [hqy]; exact hD.dotProduct_mulVec_nonneg y
  rcases eq_or_lt_of_le hqy0 with h0 | hpos
  · have hc0 : c = 0 := by
      by_contra hne
      have h1 := hq (-(qx + 1) / (2 * c))
      have h6 : (-(qx + 1) / (2 * c)) ^ 2 * qy = 0 := by rw [← h0]; ring
      have h5 : qx + 2 * (-(qx + 1) / (2 * c)) * c = -1 := by
        field_simp
        ring
      linarith [h1, h6, h5]
    rw [hc0, ← h0]
    norm_num
  · have h1 := hq (-c / qy)
    have h2 : 0 ≤ qy * (qx + 2 * (-c / qy) * c + (-c / qy) ^ 2 * qy) :=
      mul_nonneg (le_of_lt hpos) h1
    have h3 : qy * (qx + 2 * (-c / qy) * c + (-c / qy) ^ 2 * qy) = qy * qx - c ^ 2 := by
      field_simp
      ring
    linarith [h3 ▸ h2]

/-- The rank-one matrix `w wᵀ` is Hermitian. -/
theorem isHermitian_vecMulVec_self (w : ι → ℝ) : (vecMulVec w w).IsHermitian := by
  refine Matrix.IsHermitian.ext ?_
  intro i j
  simp [vecMulVec, mul_comm]

/-- **Subtracting the rank-one piece.**  For `D ⪰ 0` and `0 < x ⬝ᵥ (D *ᵥ x)`, the matrix
`D - (D x)(D x)ᵀ / (x ⬝ᵥ D x)` is again positive semidefinite. -/
theorem posSemidef_sub_rankOne {D : Matrix ι ι ℝ} (hD : D.PosSemidef) (x : ι → ℝ)
    (hx : 0 < x ⬝ᵥ (D *ᵥ x)) :
    (D - (x ⬝ᵥ (D *ᵥ x))⁻¹ • vecMulVec (D *ᵥ x) (D *ᵥ x)).PosSemidef := by
  set c := x ⬝ᵥ (D *ᵥ x) with hc
  set w := D *ᵥ x with hw
  have hcpos : 0 < c := hx
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact hD.isHermitian.sub ((isHermitian_vecMulVec_self w).smul (IsSelfAdjoint.all _))
  · intro z
    have hval : z ⬝ᵥ ((D - c⁻¹ • vecMulVec w w) *ᵥ z)
        = z ⬝ᵥ (D *ᵥ z) - c⁻¹ * (z ⬝ᵥ w) ^ 2 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
      have h1 : vecMulVec w w *ᵥ z = (w ⬝ᵥ z) • w := by
        rw [vecMulVec_mulVec]
        simp
      rw [h1, dotProduct_smul, dotProduct_comm z w]
      ring
    simp only [star_trivial]
    rw [hval]
    have hzw : z ⬝ᵥ w = x ⬝ᵥ (D *ᵥ z) := by
      rw [hw]
      exact dotProduct_mulVec_comm hD z x
    have hcs : (x ⬝ᵥ (D *ᵥ z)) ^ 2 ≤ c * (z ⬝ᵥ (D *ᵥ z)) := by
      have h := sq_dotProduct_le hD x z
      rw [← hc] at h
      exact h
    have hfin : c⁻¹ * (x ⬝ᵥ (D *ᵥ z)) ^ 2 ≤ z ⬝ᵥ (D *ᵥ z) := by
      rw [inv_mul_le_iff₀ hcpos]
      linarith [hcs]
    rw [hzw]
    linarith [hfin]

/-- A vector that is null for the semidefinite form of `D` lies in the kernel of `D`. -/
theorem mulVec_eq_zero_of_dot_self_eq_zero {D : Matrix ι ι ℝ} (hD : D.PosSemidef) {z : ι → ℝ}
    (h : z ⬝ᵥ (D *ᵥ z) = 0) : D *ᵥ z = 0 := by
  funext i
  have hcos : z ⬝ᵥ (D *ᵥ (Pi.single i 1)) = 0 := by
    have hcs := sq_dotProduct_le hD z (Pi.single i 1)
    rw [h, Matrix.mulVec_single_one, single_one_dotProduct, zero_mul] at hcs
    have h2 : z ⬝ᵥ D.col i = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hcs (sq_nonneg _))
    rwa [Matrix.mulVec_single_one]
  exact (single_one_dotProduct i (D *ᵥ z)).symm.trans
    ((dotProduct_mulVec_comm hD (Pi.single i 1) z).trans hcos)

/-- The self-pairing of a nonzero vector is positive. -/
theorem dotProduct_self_pos {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hv (funext hc)
  obtain ⟨i, hi⟩ := hex
  simp only [dotProduct]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j)) ⟨i, Finset.mem_univ i, by
    simpa using mul_self_pos.mpr hi⟩

/-- If a positive semidefinite `D` kills the orthogonal complement of `v ≠ 0`, then `D` is a
multiple of the rank-one matrix `v vᵀ`. -/
theorem eq_smul_vecMulVec_of_kill_orth {D : Matrix ι ι ℝ} (hD : D.PosSemidef) {v : ι → ℝ}
    (hv : v ≠ 0) (h : ∀ u : ι → ℝ, v ⬝ᵥ u = 0 → D *ᵥ u = 0) :
    ∃ lam : ℝ, D = lam • vecMulVec v v := by
  have hvv : 0 < v ⬝ᵥ v := dotProduct_self_pos hv
  have hvvne : v ⬝ᵥ v ≠ 0 := ne_of_gt hvv
  have hDx : ∀ x : ι → ℝ, D *ᵥ x = ((v ⬝ᵥ x) / (v ⬝ᵥ v)) • (D *ᵥ v) := by
    intro x
    have hu : v ⬝ᵥ (x - ((v ⬝ᵥ x) / (v ⬝ᵥ v)) • v) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      field_simp
      ring
    have h0 : D *ᵥ (x - ((v ⬝ᵥ x) / (v ⬝ᵥ v)) • v) = 0 := h _ hu
    calc D *ᵥ x = D *ᵥ ((x - ((v ⬝ᵥ x) / (v ⬝ᵥ v)) • v) + ((v ⬝ᵥ x) / (v ⬝ᵥ v)) • v) := by
          rw [sub_add_cancel]
      _ = D *ᵥ (x - ((v ⬝ᵥ x) / (v ⬝ᵥ v)) • v)
            + D *ᵥ (((v ⬝ᵥ x) / (v ⬝ᵥ v)) • v) := by rw [Matrix.mulVec_add]
      _ = 0 + ((v ⬝ᵥ x) / (v ⬝ᵥ v)) • (D *ᵥ v) := by rw [h0, Matrix.mulVec_smul]
      _ = ((v ⬝ᵥ x) / (v ⬝ᵥ v)) • (D *ᵥ v) := by rw [zero_add]
  have hDv : D *ᵥ v = ((v ⬝ᵥ (D *ᵥ v)) / (v ⬝ᵥ v)) • v := by
    funext i
    have h1 : (D *ᵥ v) i = v ⬝ᵥ (D *ᵥ (Pi.single i 1)) :=
      (single_one_dotProduct i (D *ᵥ v)).symm.trans (dotProduct_mulVec_comm hD (Pi.single i 1) v)
    have h2 : v ⬝ᵥ (D *ᵥ (Pi.single i 1))
        = ((v ⬝ᵥ (D *ᵥ v)) / (v ⬝ᵥ v)) * (v ⬝ᵥ (Pi.single i 1)) := by
      rw [hDx (Pi.single i 1), dotProduct_smul, smul_eq_mul]
      ring
    rw [h1, h2]
    simp only [dotProduct_single_one, Pi.smul_apply, smul_eq_mul]
  refine ⟨(v ⬝ᵥ (D *ᵥ v)) / (v ⬝ᵥ v) ^ 2, ?_⟩
  ext i j
  have h4 : D i j = (v j / (v ⬝ᵥ v)) * (D *ᵥ v) i := by
    have h := congrFun (hDx (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one, dotProduct_single_one, Matrix.col_apply, Pi.smul_apply,
      smul_eq_mul] at h
    exact h
  have h5 : (D *ᵥ v) i = ((v ⬝ᵥ (D *ᵥ v)) / (v ⬝ᵥ v)) * v i := by
    have h := congrFun hDv i
    simpa using h
  have h6 : (((v ⬝ᵥ (D *ᵥ v)) / (v ⬝ᵥ v) ^ 2) • vecMulVec v v) i j
      = ((v ⬝ᵥ (D *ᵥ v)) / (v ⬝ᵥ v) ^ 2) * (v i * v j) := by
    simp [vecMulVec]
  rw [h4, h5, h6]
  field_simp


/-! ## 3. Extreme points of the trace-one slice -/

/-- The affine slice `{A ⪰ 0 : φ A = r}` of the semidefinite cone. -/
def Slice (φ : Matrix ι ι ℝ →ₗ[ℝ] ℝ) (r : ℝ) : Set (Matrix ι ι ℝ) :=
  {A | A.PosSemidef ∧ φ A = r}

/-- `x` is an extreme point of the set `S`: it lies in `S` and is not a nontrivial midpoint of two
points of `S`. -/
def IsExtremeIn {α : Type*} [Add α] (S : Set α) (x : α) : Prop :=
  x ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a + b = x + x → a = x

variable (φ : Matrix ι ι ℝ →ₗ[ℝ] ℝ)

/-- **Rank-one points of the slice are extreme.** -/
theorem extreme_of_rankOne {D : Matrix ι ι ℝ} (hD : D.PosSemidef) (hφ : φ D = 1)
    {v : ι → ℝ} (hv : D = vecMulVec v v) : IsExtremeIn (Slice φ 1) D := by
  refine ⟨⟨hD, hφ⟩, ?_⟩
  intro A hA B hB hAB
  obtain ⟨hApsd, hAphi⟩ := hA
  obtain ⟨hBpsd, hBphi⟩ := hB
  have hvne : v ≠ 0 := by
    intro hv0
    rw [hv0] at hv
    have hzero : vecMulVec (0 : ι → ℝ) (0 : ι → ℝ) = 0 := by simp
    rw [hv, hzero, map_zero] at hφ
    exact zero_ne_one hφ
  -- any `z` orthogonal to `v` is annihilated by both `A` and `D`, hence by `A - D`
  have hkill : ∀ z : ι → ℝ, v ⬝ᵥ z = 0 → (A - D) *ᵥ z = 0 := by
    intro z hz
    have hz2 : z ⬝ᵥ (vecMulVec v v *ᵥ z) = 0 := by
      rw [vecMulVec_mulVec, dotProduct_smul, hz]
      simp
    have hsum : z ⬝ᵥ (A *ᵥ z) + z ⬝ᵥ (B *ᵥ z) = 0 := by
      calc z ⬝ᵥ (A *ᵥ z) + z ⬝ᵥ (B *ᵥ z) = z ⬝ᵥ (A *ᵥ z + B *ᵥ z) :=
            (dotProduct_add _ _ _).symm
        _ = z ⬝ᵥ ((A + B) *ᵥ z) := by rw [Matrix.add_mulVec]
        _ = z ⬝ᵥ ((D + D) *ᵥ z) := by rw [hAB]
        _ = 0 := by
            rw [Matrix.add_mulVec, dotProduct_add, hv, hz2]
            ring
    have hAz : z ⬝ᵥ (A *ᵥ z) = 0 := by
      have h1 : 0 ≤ z ⬝ᵥ (A *ᵥ z) := hApsd.dotProduct_mulVec_nonneg z
      have h2 : 0 ≤ z ⬝ᵥ (B *ᵥ z) := hBpsd.dotProduct_mulVec_nonneg z
      linarith
    have hAz0 : A *ᵥ z = 0 := by
      refine mulVec_eq_zero_of_dot_self_eq_zero hApsd ?_
      rw [dotProduct_mulVec_comm hApsd z z]
      exact hAz
    have hDz0 : D *ᵥ z = 0 := by
      rw [hv, vecMulVec_mulVec, hz]
      simp
    rw [Matrix.sub_mulVec, hAz0, hDz0, sub_zero]
  have hkillA : ∀ z : ι → ℝ, v ⬝ᵥ z = 0 → A *ᵥ z = 0 := by
    intro z hz
    have h1 := hkill z hz
    have hDz0 : D *ᵥ z = 0 := by
      rw [hv, vecMulVec_mulVec, hz]
      simp
    have h2 : A *ᵥ z = (A - D) *ᵥ z + D *ᵥ z := by
      rw [Matrix.sub_mulVec]
      abel
    rw [h2, h1, hDz0, add_zero]
  obtain ⟨lam, hlam⟩ := eq_smul_vecMulVec_of_kill_orth hApsd hvne hkillA
  have hphi_vv : φ (vecMulVec v v) = 1 := by rw [← hv]; exact hφ
  have hlam1 : lam = 1 := by
    rw [hlam, map_smul, smul_eq_mul, hphi_vv, mul_one] at hAphi
    exact hAphi
  rw [hlam, hlam1, one_smul]
  exact hv.symm


/-- A positive multiple of a rank-one matrix is again of the form `v vᵀ`. -/
theorem exists_vecMulVec_of_smul {c : ℝ} (hc : 0 < c) {w : ι → ℝ} :
    ∃ v : ι → ℝ, c⁻¹ • vecMulVec w w = vecMulVec v v := by
  refine ⟨(Real.sqrt c)⁻¹ • w, ?_⟩
  ext a b
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (Real.sqrt c)⁻¹ * w a * ((Real.sqrt c)⁻¹ * w b)
      = ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) * (w a * w b) by ring]
  rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hc), inv_mul_eq_div]

/-- **Non-rank-one points of the slice are not extreme.**  The two summands of the exact
rank-one decomposition are rescaled so that both land on the slice with the same total. -/
theorem not_extreme_of_not_rankOne {D : Matrix ι ι ℝ} (hD : D.PosSemidef) (hφ : φ D = 1)
    (hne : ∀ v : ι → ℝ, D ≠ vecMulVec v v) : ¬ IsExtremeIn (Slice φ 1) D := by
  rintro ⟨-, hext⟩
  have hDne : D ≠ 0 := by
    rintro rfl
    rw [map_zero] at hφ
    exact zero_ne_one hφ
  obtain ⟨i0, hi0⟩ : ∃ i0, 0 < D i0 i0 := by
    by_contra h
    push_neg at h
    have hzero : D.trace = 0 := by
      rw [Matrix.trace]
      exact Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hD.diag_nonneg)
    rw [hD.trace_eq_zero_iff.mp hzero] at hDne
    exact hDne rfl
  set x : ι → ℝ := Pi.single i0 1 with hx
  have hxdot : 0 < x ⬝ᵥ (D *ᵥ x) := by
    rw [hx, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
    exact hi0
  set w : ι → ℝ := D *ᵥ x with hw
  set A : Matrix ι ι ℝ := (x ⬝ᵥ (D *ᵥ x))⁻¹ • vecMulVec w w with hA
  have hcpos : 0 < x ⬝ᵥ (D *ᵥ x) := hxdot
  have hApsd : A.PosSemidef := by
    rw [hA]
    simpa using (Matrix.posSemidef_vecMulVec_self_star w).smul
      (le_of_lt (inv_pos.mpr hcpos))
  have hBpsd : (D - A).PosSemidef := by
    rw [hA]
    exact posSemidef_sub_rankOne hD x hxdot
  have hAx : A *ᵥ x = D *ᵥ x := by
    have h1 : vecMulVec w w *ᵥ x = (w ⬝ᵥ x) • w := by
      rw [vecMulVec_mulVec]
      simp
    rw [hA, Matrix.smul_mulVec, h1, smul_smul, ← hw, dotProduct_comm w x,
      inv_mul_cancel₀ (ne_of_gt hxdot), one_smul, hw]
  have hBx : (D - A) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, hAx, sub_self]
  have hBne : D - A ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_vecMulVec_of_smul hcpos (w := w)
    apply hne v
    rw [← hv, ← hA, sub_eq_zero.mp h0]
  set alpha : ℝ := φ A with halpha
  have hphiB : φ (D - A) = 1 - alpha := by
    rw [map_sub, hφ, ← halpha]
  set E : Matrix ι ι ℝ := (1 - alpha) • A - alpha • (D - A) with hE
  have hphiE : φ E = 0 := by
    have h1 : φ ((1 - alpha) • A) = (1 - alpha) * alpha := by
      rw [map_smul, smul_eq_mul, halpha]
    have h2 : φ (alpha • (D - A)) = alpha * (1 - alpha) := by
      rw [map_smul, smul_eq_mul, hphiB]
    rw [hE, map_sub, h1, h2]
    ring
  have hEne : E ≠ 0 := by
    intro h0
    have hwne : w ≠ 0 := by
      intro h
      rw [h] at hxdot
      simp at hxdot
    have hEx : E *ᵥ x = (1 - alpha) • w := by
      have h1 : ((1 - alpha) • A) *ᵥ x = (1 - alpha) • w := by
        rw [Matrix.smul_mulVec, hAx, hw]
      have h2 : (alpha • (D - A)) *ᵥ x = 0 := by
        rw [Matrix.smul_mulVec, hBx, smul_zero]
      rw [hE, Matrix.sub_mulVec, h1, h2, sub_zero]
    have hx0 : E *ᵥ x = 0 := by rw [h0, Matrix.zero_mulVec]
    rw [hEx] at hx0
    have hα1 : alpha = 1 := by
      rcases smul_eq_zero.mp hx0 with h | h
      · linarith
      · exact absurd h hwne
    apply hBne
    have h : A - D = 0 := by
      rw [hE, hα1] at h0
      simpa using h0
    rw [← neg_sub A D, h, neg_zero]
  set eps : ℝ := (|1 - alpha| + |alpha| + 1)⁻¹ with heps
  have hepspos : 0 < eps := by rw [heps]; positivity
  have hSpos : 0 < |1 - alpha| + |alpha| + 1 := by positivity
  have hepsS : eps * (|1 - alpha| + |alpha| + 1) = 1 := by
    rw [heps]
    exact inv_mul_cancel₀ (ne_of_gt hSpos)
  have hb1 : eps * |1 - alpha| ≤ 1 := by
    have h1 : eps * |1 - alpha| ≤ eps * (|1 - alpha| + |alpha| + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hepspos)
      linarith [abs_nonneg alpha]
    linarith
  have hb2 : eps * |alpha| ≤ 1 := by
    have h1 : eps * |alpha| ≤ eps * (|1 - alpha| + |alpha| + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hepspos)
      linarith [abs_nonneg (1 - alpha)]
    linarith
  have hx1 : |eps * (1 - alpha)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hepspos]
    exact hb1
  have hx2 : |eps * alpha| ≤ 1 := by
    rw [abs_mul, abs_of_pos hepspos]
    exact hb2
  have hc1 : 0 ≤ 1 + eps * (1 - alpha) := by
    have := (abs_le.mp hx1).1
    linarith
  have hc2 : 0 ≤ 1 - eps * alpha := by
    have := (abs_le.mp hx2).2
    linarith
  have hc3 : 0 ≤ 1 - eps * (1 - alpha) := by
    have := (abs_le.mp hx1).2
    linarith
  have hc4 : 0 ≤ 1 + eps * alpha := by
    have := (abs_le.mp hx2).1
    linarith
  have hDA : D = A + (D - A) := by abel
  have hD1 : D + eps • E
      = (1 + eps * (1 - alpha)) • A + (1 - eps * alpha) • (D - A) := by
    conv_lhs => rw [hDA, hE]
    module
  have hD2 : D - eps • E
      = (1 - eps * (1 - alpha)) • A + (1 + eps * alpha) • (D - A) := by
    conv_lhs => rw [hDA, hE]
    module
  have hpsd1 : (D + eps • E).PosSemidef := by
    rw [hD1]
    exact (hApsd.smul hc1).add (hBpsd.smul hc2)
  have hpsd2 : (D - eps • E).PosSemidef := by
    rw [hD2]
    exact (hApsd.smul hc3).add (hBpsd.smul hc4)
  have hphi1 : φ (D + eps • E) = 1 := by
    rw [map_add, map_smul, hφ, hphiE, smul_eq_mul, mul_zero, add_zero]
  have hphi2 : φ (D - eps • E) = 1 := by
    rw [map_sub, map_smul, hφ, hphiE, smul_eq_mul, mul_zero, sub_zero]
  have hmid : (D + eps • E) + (D - eps • E) = D + D := by abel
  have hres := hext (D + eps • E) ⟨hpsd1, hphi1⟩ (D - eps • E) ⟨hpsd2, hphi2⟩ hmid
  have hzero : eps • E = 0 := by
    have h1 : D + eps • E = D + 0 := by
      rw [add_zero]
      exact hres
    exact add_left_cancel h1
  have hE0 : E = 0 := by
    rcases smul_eq_zero.mp hzero with h | h
    · exact absurd h (ne_of_gt hepspos)
    · exact h
  exact hEne hE0

theorem extreme_iff_rankOne (D : Matrix ι ι ℝ) (hD : D.PosSemidef) (hφ : φ D = 1) :
    IsExtremeIn (Slice φ 1) D ↔ ∃ v : ι → ℝ, D = vecMulVec v v := by
  constructor
  · intro hext
    by_contra hne
    exact not_extreme_of_not_rankOne φ hD hφ (fun v hv => hne ⟨v, hv⟩) hext
  · rintro ⟨v, rfl⟩
    exact extreme_of_rankOne φ hD hφ rfl


/-! ## 4. Paper C, Theorem 3.1 (`thm:states`): the state set of signature `(p,q)` -/

/-- The Krein form of signature `(p,q)`: `η = diag (1_p, -1_q)` on `Fin p ⊕ Fin q`. -/
def eta (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks 1 0 0 (-1)

/-- The linear functional `A ↦ Tr (η A)` whose value is the paper's indefinite trace. -/
def phiEta (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ →ₗ[ℝ] ℝ where
  toFun A := (eta p q * A).trace
  map_add' A B := by simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c A := by simp [Matrix.mul_smul, Matrix.trace_smul]

/-- **Paper C, Theorem 3.1, extremality claim.**  For `η = diag (1_p, -1_q)` and a positive
semidefinite `D` with `Tr (η D) = 1`, `D` is an extreme point of
`{A ⪰ 0 : Tr (η A) = 1}` — the `D`-picture of the Krein state set `S_η = {η D}` — exactly when
`D = v vᵀ` is rank one.  In the state picture (`ρ = η D`) this says that the extreme points of
`S_η` are the `η v vᵀ` with `[v,v] = Tr (η v vᵀ) = 1`. -/
theorem krein_state_extreme_iff (p q : ℕ) (D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (hD : D.PosSemidef) (h : (eta p q * D).trace = 1) :
    IsExtremeIn (Slice (phiEta p q) 1) D ↔ ∃ v : Fin p ⊕ Fin q → ℝ, D = vecMulVec v v :=
  extreme_iff_rankOne (phiEta p q) D hD h

/-- The rank-one points of the slice are exactly the `v vᵀ` with `[v,v] = 1`, so the extreme
points of the state set are the ones the paper names. -/
theorem krein_state_extreme_iff' (p q : ℕ) (D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (hD : D.PosSemidef) (h : (eta p q * D).trace = 1) :
    IsExtremeIn (Slice (phiEta p q) 1) D
      ↔ ∃ v : Fin p ⊕ Fin q → ℝ, D = vecMulVec v v ∧ v ⬝ᵥ (eta p q *ᵥ v) = 1 := by
  rw [krein_state_extreme_iff p q D hD h]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, hv, ?_⟩
    have hT : (eta p q)ᵀ = eta p q := by
      rw [eta, Matrix.fromBlocks_transpose]
      simp
    have h2 := h
    rw [hv, Matrix.trace_mul_comm, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec] at h2
    rw [← hT, Matrix.vecMul_transpose] at h2
    exact h2
  · rintro ⟨v, hv, -⟩
    exact ⟨v, hv⟩

end KreinStates

/-! ## Axiom audit -/

#print axioms KreinStates.transpose_eq_of_posSemidef
#print axioms KreinStates.dotProduct_mulVec_comm
#print axioms KreinStates.dotProduct_quadratic
#print axioms KreinStates.sq_dotProduct_le
#print axioms KreinStates.isHermitian_vecMulVec_self
#print axioms KreinStates.posSemidef_sub_rankOne
#print axioms KreinStates.mulVec_eq_zero_of_dot_self_eq_zero
#print axioms KreinStates.dotProduct_self_pos
#print axioms KreinStates.eq_smul_vecMulVec_of_kill_orth
#print axioms KreinStates.extreme_of_rankOne
#print axioms KreinStates.exists_vecMulVec_of_smul
#print axioms KreinStates.not_extreme_of_not_rankOne
#print axioms KreinStates.extreme_iff_rankOne
#print axioms KreinStates.krein_state_extreme_iff
#print axioms KreinStates.krein_state_extreme_iff'
