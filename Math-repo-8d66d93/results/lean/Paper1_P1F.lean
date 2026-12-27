/-
  Paper 1, §4 — Anomaly signatures and weights.

  This file formalises the linear-algebraic, arithmetic and finite-computation
  content of Theorems 4.1–4.4 of
  `results/papers/paper1-schmidt-centres-signatures.md` (batch P1-F).

  ## What is formalised (see REPORT.md for the precise status of each statement)

  * **Theorem 4.1 (Kramers signature).**  Given a finite set `I` of simple objects with an
    involution `σ`, unitary twists `θ` satisfying `θ (σ a) = (θ a)⁻¹`, and a sign function
    `η` (`η a = ±1`), the diagonal operator `D_η = diag(θ_a η_a)` on the fixed-point
    subspace `K = {a // σ a = a}` is a Hermitian involution; its `+1` and `-1` eigenspace
    dimensions `p, q` satisfy `p + q = |K|`, `p - q = ∑_{a∈K} θ_a η_a`, and in particular
    the trace is an integer.  This is the scalar/linear-algebra core of Theorem 4.1
    (with `V_σ = ⨁_{a∈K} End(a)` identified with the coordinate space `K → ℂ`; the
    categorical identification as matrix units is not formalised).
  * **Theorem 4.2 (weights).**  For any weight `w : K → ℝ`, `P_w + Q_w = ∑ w_a` and
    `P_w - Q_w = ∑ w_a ε_a`; when the weights are natural numbers (multiplicities), the
    diagonal operator on `Σ a, Fin (w a)` is an honest Hermitian involution with signature
    `(P_w, Q_w)`.  The weight `1` recovers Theorem 4.1; weights `d_a`, `d_a²` give
    the identities `P_d - Q_d = ∑_K d_a θ_a η_a` and `S_2 = P_{d²} - Q_{d²}`.
    The Wang–Levin normalisation `Z_WL = (1/D) ∑_K d_a θ_a η_a` is defined and proved
    to satisfy `D · Z_WL = P_d - Q_d = ∑_K d_a θ_a η_a` for integral `d_a`.
  * **Theorem 4.3 (`d²` is not the anomaly).**  The `D(S₃)` row is proved as a Lean
    arithmetic certificate (`s3_certificate`).  The full 16-row character-table
    enumeration is recorded as an exact computational certificate: GAP script
    `cert_dg.g` → `cert_dg.out`, checked by `certify_thm43.py` → `thm43_certificate.out`
    (not a Lean proof; see REPORT.md).
  * **Theorem 4.4 (metaplectic non-quantisation).**  Part 1: the trace of any involution
    on a finite-dimensional complex vector space is an integer (so no Hermitian involution
    has non-integral trace).  Part 2: for a prime `p ≡ 5 (mod 8)` and `u² = -1` in `ZMod p`,
    the explicit permutation `σ` of the `4 + (p-1)/2` simple objects of `SO(p)_2` is an
    involution with fixed set `{1, Z}` and conjugates every twist to its inverse; the total
    quantum dimension squared is `4p`, and for either Kramers sign `ε = η_Z = ±1` the
    Wang–Levin numerator is `1 + ε`, so `Z_WL ∈ {0, 1/√p}` is never `±1`; the unweighted
    signature is `(2,0)` (if `ε = 1`) or `(1,1)` (if `ε = -1`).  The hypotheses and
    conclusions are packaged in `meta_theorem44_metaplectic`.
    The existence of the anti-braided equivalence (from `reality.tex`, Theorem `thm:meta`)
    is cited, not proved; the formalised content is the explicit permutation, twist
    inversion, fixed-set and scalar/numerical consequences.
    The centre factor-swap linear-algebra consequence (all diagonal entries `+1` ⇒ positive
    definite signature) is `positive_definite_signature` / `positive_definite_weighted`.
  * The chiral remarks (Ising, Fibonacci, `SU(2)_k` Gauss sums not real) are proved as
    pure complex-exponential statements (`zeta16_pow_not_real`, `fibGauss_not_real`,
    `su2_gauss_not_real`).

  Everything here is standalone (`import Mathlib` only), with no `sorry`, `admit`,
  `native_decide` or new axioms.
-/
import Mathlib

open scoped Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Paper1F

/-! ## Complex exponential and sign calculus -/

section SignCalculus

/-- The character `x ↦ exp(2π i x)` of `ℝ`. -/
noncomputable def cexpR (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

lemma cexpR_zero : cexpR 0 = 1 := by simp [cexpR]

lemma cexpR_add (x y : ℝ) : cexpR (x + y) = cexpR x * cexpR y := by
  unfold cexpR
  rw [show ((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_add _ _

lemma cexpR_neg (x : ℝ) : cexpR (-x) = (cexpR x)⁻¹ := by
  have h := cexpR_add x (-x)
  rw [add_neg_cancel, cexpR_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma cexpR_eq_one_of_nat (m : ℕ) : cexpR (m : ℝ) = 1 := by
  unfold cexpR
  rw [show ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
      = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_nat_mul_two_pi_mul_I m

lemma cexpR_eq_one_of_int (m : ℤ) : cexpR (m : ℝ) = 1 := by
  unfold cexpR
  rw [show ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
      = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma cexpR_mul_star (x : ℝ) : cexpR x * star (cexpR x) = 1 := by
  have hnorm : ‖cexpR x‖ = 1 := by
    unfold cexpR
    simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
  have h := Complex.mul_conj' (cexpR x)
  rw [hnorm] at h
  simpa [Complex.star_def, Complex.conj_ofReal] using h

lemma cexpR_ne_zero (x : ℝ) : cexpR x ≠ 0 := by
  intro h
  have := cexpR_mul_star x
  rw [h, zero_mul] at this
  exact zero_ne_one this

section Signs

variable {K : Type*} [Fintype K]

/-- `P_w`: total weight on the `+1` locus. -/
noncomputable def Pw (s : K → ℝ) (w : K → ℝ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => s a = 1), w a

/-- `Q_w`: total weight on the `−1` locus. -/
noncomputable def Qw (s : K → ℝ) (w : K → ℝ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => s a = -1), w a

/-- `P_m` as a natural-number sum of multiplicities. -/
noncomputable def Pnat (s : K → ℝ) (m : K → ℕ) : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun a => s a = 1), m a

/-- `Q_m` as a natural-number sum of multiplicities. -/
noncomputable def Qnat (s : K → ℝ) (m : K → ℕ) : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun a => s a = -1), m a

lemma Pw_add_Qw (s : K → ℝ) (hs : ∀ a, s a = 1 ∨ s a = -1) (w : K → ℝ) :
    Pw s w + Qw s w = ∑ a, w a := by
  classical
  unfold Pw Qw
  rw [← Finset.sum_union]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => hs a⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha] at hb
    norm_num at hb

lemma Pw_sub_Qw (s : K → ℝ) (hs : ∀ a, s a = 1 ∨ s a = -1) (w : K → ℝ) :
    Pw s w - Qw s w = ∑ a, w a * s a := by
  classical
  unfold Pw Qw
  have h1 : ∑ a, w a * s a
      = ∑ a ∈ Finset.univ.filter (fun a => s a = 1), w a * s a
        + ∑ a ∈ Finset.univ.filter (fun a => ¬ s a = 1), w a * s a := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have h2 : (Finset.univ.filter (fun a => ¬ s a = 1)) = Finset.univ.filter (fun a => s a = -1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · intro h; exact (hs a).resolve_left h
    · intro h h1; rw [h] at h1; norm_num at h1
  rw [h2] at h1
  rw [h1]
  have hsum1 : ∑ a ∈ Finset.univ.filter (fun a => s a = 1), w a * s a
      = ∑ a ∈ Finset.univ.filter (fun a => s a = 1), w a := by
    apply Finset.sum_congr rfl; intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [ha, mul_one]
  have hsum2 : ∑ a ∈ Finset.univ.filter (fun a => s a = -1), w a * s a
      = -∑ a ∈ Finset.univ.filter (fun a => s a = -1), w a := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [ha]; ring
  rw [hsum1, hsum2]; ring

lemma Pnat_cast (s : K → ℝ) (m : K → ℕ) :
    Pw s (fun a => (m a : ℝ)) = (Pnat s m : ℝ) := by
  unfold Pw Pnat
  rw [Nat.cast_sum]

lemma Qnat_cast (s : K → ℝ) (m : K → ℕ) :
    Qw s (fun a => (m a : ℝ)) = (Qnat s m : ℝ) := by
  unfold Qw Qnat
  rw [Nat.cast_sum]

lemma card_pos_add_card_neg (ε : K → ℂ) (hε : ∀ a, ε a = 1 ∨ ε a = -1) :
    (Finset.univ.filter (fun a => ε a = 1)).card +
      (Finset.univ.filter (fun a => ε a = -1)).card = Fintype.card K := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
    (p := fun a => ε a = 1)
  have h2 : (Finset.univ.filter (fun a => ¬ ε a = 1)) =
      Finset.univ.filter (fun a => ε a = -1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact (hε a).resolve_left h
    · intro h h1; rw [h] at h1; norm_num at h1
  rw [h2, Finset.card_univ] at h
  exact h

end Signs

end SignCalculus

/-! ## Diagonal sign matrices: Hermitian involutions and their signature -/

section DiagonalSignature

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma isHermitian_diagonal_pm (s : X → ℂ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    (Matrix.diagonal s).IsHermitian := by
  rw [Matrix.isHermitian_diagonal_iff]
  intro x
  rcases hs x with h | h <;> simp [h, IsSelfAdjoint]

lemma diagonal_mul_self_pm (s : X → ℂ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    Matrix.diagonal s * Matrix.diagonal s = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    rcases hs i with h | h <;> simp [h]
  · simp [Matrix.diagonal, hij]

lemma trace_diagonal_pm (s : X → ℂ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    (Matrix.diagonal s).trace = ((Finset.univ.filter (fun x => s x = 1)).card : ℂ)
      - ((Finset.univ.filter (fun x => s x = -1)).card : ℂ) := by
  rw [Matrix.trace_diagonal]
  classical
  have hsplit : ∑ x, s x
      = ∑ x ∈ Finset.univ.filter (fun x => s x = 1), s x
        + ∑ x ∈ Finset.univ.filter (fun x => ¬ s x = 1), s x := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have h2 : (Finset.univ.filter (fun x => ¬ s x = 1)) = Finset.univ.filter (fun x => s x = -1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact (hs x).resolve_left h
    · intro h h1; rw [h] at h1; norm_num at h1
  rw [h2] at hsplit
  rw [hsplit]
  have hsum1 : ∑ x ∈ Finset.univ.filter (fun x => s x = 1), s x
      = ((Finset.univ.filter (fun x => s x = 1)).card : ℂ) := by
    trans ∑ x ∈ Finset.univ.filter (fun x => s x = 1), (1 : ℂ)
    · apply Finset.sum_congr rfl; intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx
    · simp
  have hsum2 : ∑ x ∈ Finset.univ.filter (fun x => s x = -1), s x
      = -((Finset.univ.filter (fun x => s x = -1)).card : ℂ) := by
    trans ∑ x ∈ Finset.univ.filter (fun x => s x = -1), (-1 : ℂ)
    · apply Finset.sum_congr rfl; intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx
    · simp
  rw [hsum1, hsum2]; ring

/-- The kernel of a diagonal linear map has dimension the number of zero diagonal entries. -/
lemma finrank_ker_diagonal (w : X → ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Matrix.diagonal w)))
      = (Finset.univ.filter (fun x => w x = 0)).card := by
  classical
  let f : (X → ℂ) →ₗ[ℂ] (X → ℂ) := Matrix.toLin' (Matrix.diagonal w)
  have hf_apply : ∀ v x, f v x = w x * v x := by
    intro v x
    simp [f, Matrix.toLin'_apply', Matrix.mulVec_diagonal]
  let e : LinearMap.ker f ≃ₗ[ℂ] ({x : X // w x = 0} → ℂ) :=
  { toFun := fun v x => v.1 x.1
    map_add' := by intro v u; rfl
    map_smul' := by intro a v; rfl
    invFun := fun g =>
      ⟨fun x => if h : w x = 0 then g ⟨x, h⟩ else 0, by
        rw [LinearMap.mem_ker]
        ext x
        simp only [f, hf_apply, Pi.zero_apply]
        by_cases h : w x = 0
        · simp [h]
        · simp [h]⟩
    left_inv := by
      intro v
      apply Subtype.ext
      ext x
      simp only
      by_cases h : w x = 0
      · simp [h]
      · simp only [h, dif_neg, not_false_eq_true]
        have hv : f v.1 = 0 := v.2
        have hx := congrFun hv x
        simp only [f, hf_apply, Pi.zero_apply] at hx
        exact (mul_eq_zero.mp hx).resolve_left h |>.symm
    right_inv := by
      intro g
      ext x
      simp [x.2] }
  have hfr : Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ ({x : X // w x = 0} → ℂ) :=
    LinearEquiv.finrank_eq e
  rw [hfr, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

/-- The `+1` eigenspace of a diagonal sign matrix has dimension the number of `+1` entries. -/
lemma finrank_eigenspace_one_diagonal (s : X → ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Matrix.diagonal s) - LinearMap.id))
      = (Finset.univ.filter (fun x => s x = 1)).card := by
  classical
  have hsub : Matrix.toLin' (Matrix.diagonal s) - LinearMap.id
      = Matrix.toLin' (Matrix.diagonal (fun x => s x - 1)) := by
    rw [show Matrix.diagonal (fun x => s x - 1) = Matrix.diagonal s - 1 by
      rw [← Matrix.diagonal_sub]
      simp]
    rw [← Matrix.toLin'_one (R := ℂ) (n := X)]
    exact (map_sub Matrix.toLin' (Matrix.diagonal s) 1).symm
  rw [hsub, finrank_ker_diagonal]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact sub_eq_zero.mp h
  · intro h; exact sub_eq_zero.mpr h

/-- The `-1` eigenspace of a diagonal sign matrix has dimension the number of `-1` entries. -/
lemma finrank_eigenspace_neg_one_diagonal (s : X → ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Matrix.diagonal s) + LinearMap.id))
      = (Finset.univ.filter (fun x => s x = -1)).card := by
  classical
  have hsub : Matrix.toLin' (Matrix.diagonal s) + LinearMap.id
      = Matrix.toLin' (Matrix.diagonal (fun x => s x + 1)) := by
    rw [show Matrix.diagonal (fun x => s x + 1) = Matrix.diagonal s + 1 by
      rw [← Matrix.diagonal_add]
      simp]
    rw [← Matrix.toLin'_one (R := ℂ) (n := X)]
    exact (map_add Matrix.toLin' (Matrix.diagonal s) 1).symm
  rw [hsub, finrank_ker_diagonal]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact eq_neg_of_add_eq_zero_left h
  · intro h; rw [h]; norm_num

/-- The trace of a diagonal sign matrix is `p - q` where `p, q` are the eigenspace dimensions. -/
lemma trace_diagonal_eq_eigenspace_diff (s : X → ℂ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    (Matrix.diagonal s).trace
      = ((Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Matrix.diagonal s) - LinearMap.id)) : ℂ)
         - (Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Matrix.diagonal s) + LinearMap.id)) : ℂ)) := by
  rw [finrank_eigenspace_one_diagonal s, finrank_eigenspace_neg_one_diagonal s]
  exact trace_diagonal_pm s hs

/-- The `+1` eigenspace dimension of a diagonal sign matrix. -/
noncomputable def posDim {X : Type*} [Fintype X] [DecidableEq X] (ε : X → ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Matrix.diagonal ε) - LinearMap.id))

/-- The `-1` eigenspace dimension of a diagonal sign matrix. -/
noncomputable def negDim {X : Type*} [Fintype X] [DecidableEq X] (ε : X → ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Matrix.diagonal ε) + LinearMap.id))

/-- The trace of an involution on a finite-dimensional complex vector space is an integer. -/
theorem involution_trace_eq_int {X : Type*} [Fintype X] [DecidableEq X]
    (J : Matrix X X ℂ) (hJ : J * J = 1) : ∃ m : ℤ, J.trace = (m : ℂ) := by
  classical
  let L : (X → ℂ) →ₗ[ℂ] (X → ℂ) := Matrix.toLin' J
  have hLL : L * L = 1 := by
    show Matrix.toLin' J * Matrix.toLin' J = 1
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hJ, Matrix.toLin'_one, Module.End.one_eq_id]
  have hLx : ∀ x : X → ℂ, L (L x) = x := by
    intro x
    have h := congrArg (fun f : (X → ℂ) →ₗ[ℂ] (X → ℂ) => f x) hLL
    simpa [Module.End.mul_apply] using h
  let P : (X → ℂ) →ₗ[ℂ] (X → ℂ) := (1 / 2 : ℂ) • (1 + L)
  have hPP : P * P = P := by
    apply LinearMap.ext
    intro x
    change P (P x) = P x
    simp only [P, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_eq_id,
      LinearMap.id_apply]
    rw [map_smul, map_add, hLx]
    ext y
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hproj : LinearMap.IsProj (LinearMap.range P) P :=
    (LinearMap.isProj_range_iff_isIdempotentElem P).mpr hPP
  have htrP : LinearMap.trace ℂ (X → ℂ) P = (Module.finrank ℂ (LinearMap.range P) : ℂ) :=
    hproj.trace
  have hLP : L = (2 : ℂ) • P - 1 := by
    apply LinearMap.ext
    intro x
    simp only [P, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.one_eq_id, LinearMap.id_apply]
    rw [← mul_smul]
    norm_num
  have htr1 : LinearMap.trace ℂ (X → ℂ) (1 : (X → ℂ) →ₗ[ℂ] (X → ℂ))
      = (Fintype.card X : ℂ) := by
    rw [Module.End.one_eq_id, LinearMap.trace_id, Module.finrank_fintype_fun_eq_card]
  have htrL : LinearMap.trace ℂ (X → ℂ) L = J.trace := by
    rw [Matrix.trace_toLin'_eq]
  have htrace : J.trace = (2 * (Module.finrank ℂ (LinearMap.range P) : ℂ) - (Fintype.card X : ℂ)) := by
    rw [← htrL, hLP]
    rw [map_sub, map_smul]
    rw [smul_eq_mul, htrP, htr1]
  refine ⟨2 * (Module.finrank ℂ (LinearMap.range P) : ℤ) - (Fintype.card X : ℤ), ?_⟩
  rw [htrace]
  push_cast
  ring

/-- Theorem 4.4, Part 1 (integrality obstruction): a complex number which is not an integer
is not the trace of any Hermitian involution. -/
theorem no_hermitian_involution_of_noninteger_trace {X : Type*} [Fintype X] [DecidableEq X]
    {t : ℂ} (ht : ¬ ∃ m : ℤ, t = (m : ℂ)) :
    ¬ ∃ J : Matrix X X ℂ, J.IsHermitian ∧ J * J = 1 ∧ J.trace = t := by
  rintro ⟨J, -, hJ, rfl⟩
  exact ht (involution_trace_eq_int J hJ)

end DiagonalSignature

/-! ## The Kramers signature and weight identities (Theorems 4.1 and 4.2) -/

section Kramers

/-- The scalar signature theorem for a diagonal sign matrix. -/
theorem diagonal_signature {X : Type*} [Fintype X] [DecidableEq X] (ε : X → ℂ)
    (hε : ∀ x, ε x = 1 ∨ ε x = -1) :
    (Matrix.diagonal ε).IsHermitian ∧
    (Matrix.diagonal ε) * (Matrix.diagonal ε) = 1 ∧
    posDim ε + negDim ε = Fintype.card X ∧
    (Matrix.diagonal ε).trace = (posDim ε : ℂ) - (negDim ε : ℂ) ∧
    (Matrix.diagonal ε).trace = ∑ x, ε x ∧
    posDim ε = (Finset.univ.filter (fun x => ε x = 1)).card ∧
    negDim ε = (Finset.univ.filter (fun x => ε x = -1)).card ∧
    (∃ m : ℤ, (Matrix.diagonal ε).trace = (m : ℂ)) := by
  classical
  refine ⟨isHermitian_diagonal_pm ε hε, diagonal_mul_self_pm ε hε, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [posDim, negDim, finrank_eigenspace_one_diagonal ε, finrank_eigenspace_neg_one_diagonal ε]
    exact card_pos_add_card_neg ε hε
  · exact trace_diagonal_eq_eigenspace_diff ε hε
  · exact Matrix.trace_diagonal ε
  · exact finrank_eigenspace_one_diagonal ε
  · exact finrank_eigenspace_neg_one_diagonal ε
  · exact involution_trace_eq_int (Matrix.diagonal ε) (diagonal_mul_self_pm ε hε)

/-- Lemma 2.1: an anti-braided involution sends twists to inverse twists, so a fixed twist
is a sign (`θ_a = ±1`). -/
lemma twist_eq_pm_one_of_fixed {I : Type*} (θ : I → ℂ)
    (hunit : ∀ a, θ a * star (θ a) = 1)
    (σ : I → I) (htw : ∀ a, θ (σ a) = (θ a)⁻¹) {a : I} (hfix : σ a = a) :
    θ a = 1 ∨ θ a = -1 := by
  have h : θ a = (θ a)⁻¹ := by simpa [hfix] using htw a
  have hne : θ a ≠ 0 := by
    intro h0
    have := hunit a
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hmul : θ a * θ a = 1 := by
    have h1 : θ a * (θ a)⁻¹ = 1 := mul_inv_cancel₀ hne
    rwa [← h] at h1
  have hfac : (θ a - 1) * (θ a + 1) = 0 := by
    calc (θ a - 1) * (θ a + 1) = θ a * θ a - 1 := by ring
      _ = 0 := by rw [hmul]; ring
  rcases mul_eq_zero.mp hfac with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

/-- **Theorem 4.1 (Kramers signature, scalar/linear-algebra form).**
Let `σ` be an involution on a finite set of simples `I`, `θ` unitary twists with
`θ (σ a) = (θ a)⁻¹`, and `η` a sign function (`η a = ±1`, the Kramers character).
On the fixed-point set `K = {a // σ a = a}`, the diagonal operator
`D_η = diag(θ_a η_a)` is a Hermitian involution whose `+1` and `-1` eigenspace
dimensions `p, q` satisfy `p + q = |K|` and `p - q = ∑_{a∈K} θ_a η_a ∈ ℤ` (in particular
its trace is an integer). -/
theorem kramers_signature {I : Type*} [Fintype I] [DecidableEq I]
    (σ : I → I) (θ : I → ℂ) (hunit : ∀ a, θ a * star (θ a) = 1)
    (htw : ∀ a, θ (σ a) = (θ a)⁻¹)
    (η : I → ℂ) (hη : ∀ a, η a = 1 ∨ η a = -1) :
    (∀ a : {a : I // σ a = a}, θ a.1 * η a.1 = 1 ∨ θ a.1 * η a.1 = -1) ∧
    (Matrix.diagonal (fun a : {a : I // σ a = a} => θ a.1 * η a.1)).IsHermitian ∧
    (Matrix.diagonal (fun a : {a : I // σ a = a} => θ a.1 * η a.1)) *
        (Matrix.diagonal (fun a : {a : I // σ a = a} => θ a.1 * η a.1)) = 1 ∧
    posDim (fun a : {a : I // σ a = a} => θ a.1 * η a.1) +
        negDim (fun a : {a : I // σ a = a} => θ a.1 * η a.1) =
      Fintype.card {a : I // σ a = a} ∧
    (Matrix.diagonal (fun a : {a : I // σ a = a} => θ a.1 * η a.1)).trace =
      (posDim (fun a : {a : I // σ a = a} => θ a.1 * η a.1) : ℂ) -
        (negDim (fun a : {a : I // σ a = a} => θ a.1 * η a.1) : ℂ) ∧
    (Matrix.diagonal (fun a : {a : I // σ a = a} => θ a.1 * η a.1)).trace =
      ∑ a : {a : I // σ a = a}, θ a.1 * η a.1 ∧
    posDim (fun a : {a : I // σ a = a} => θ a.1 * η a.1) =
      (Finset.univ.filter (fun a : {a : I // σ a = a} => θ a.1 * η a.1 = 1)).card ∧
    negDim (fun a : {a : I // σ a = a} => θ a.1 * η a.1) =
      (Finset.univ.filter (fun a : {a : I // σ a = a} => θ a.1 * η a.1 = -1)).card ∧
    (∃ m : ℤ, (Matrix.diagonal (fun a : {a : I // σ a = a} => θ a.1 * η a.1)).trace = (m : ℂ)) := by
  classical
  have hε : ∀ a : {a : I // σ a = a}, θ a.1 * η a.1 = 1 ∨ θ a.1 * η a.1 = -1 := by
    intro a
    have hθ := twist_eq_pm_one_of_fixed θ hunit σ htw a.2
    have hηa := hη a.1
    rcases hθ with hθ | hθ <;> rcases hηa with hηa | hηa <;> simp [hθ, hηa]
  exact ⟨hε, diagonal_signature (fun a : {a : I // σ a = a} => θ a.1 * η a.1) hε⟩

/-! ### Weights (Theorem 4.2) -/

section Weights

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The cardinality of the `t`-level set of `s` in a sigma type `Σ a, Fin (m a)` is the
sum of the multiplicities over `{a // s a = t}`. -/
lemma card_filter_sigma_fin (s : K → ℝ) (m : K → ℕ) (t : ℝ) :
    (Finset.univ.filter (fun x : Σ a : K, Fin (m a) => s x.1 = t)).card
      = ∑ a ∈ Finset.univ.filter (fun a => s a = t), m a := by
  classical
  rw [← Fintype.card_subtype]
  let e : {x : Σ a : K, Fin (m a) // s x.1 = t} ≃
      (Σ a : {a : K // s a = t}, Fin (m a.1)) :=
  { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
    invFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
    left_inv := by intro x; rfl
    right_inv := by intro y; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_subtype (s := Finset.univ.filter (fun a => s a = t))
    (p := fun a => s a = t) (by intro a; simp) (f := fun a => m a)]

/-- **Theorem 4.2 (weight identities).**  For any sign function `s : K → ℂ` with values `±1`
and nonnegative weight `w`, the positive and negative weighted sums satisfy
`P_w + Q_w = ∑ w_a` and `P_w - Q_w = ∑ w_a s_a`. -/
theorem weight_identities (s : K → ℝ) (hs : ∀ a, s a = 1 ∨ s a = -1)
    (w : K → ℝ) :
    Pw s w + Qw s w = ∑ a, w a ∧ Pw s w - Qw s w = ∑ a, w a * s a :=
  ⟨Pw_add_Qw s hs w, Pw_sub_Qw s hs w⟩

/-- **Theorem 4.2 (honest signature for integral weights).**  If the weights are natural
numbers `m a`, the diagonal operator with entries `s a` on `Σ a, Fin (m a)` is a Hermitian
involution whose signature is `(P_m, Q_m)` and whose trace is `P_m - Q_m`. -/
theorem weighted_signature (s : K → ℝ) (hs : ∀ a, s a = 1 ∨ s a = -1) (m : K → ℕ) :
    let X := Σ a : K, Fin (m a)
    let sX : X → ℂ := fun x => (s x.1 : ℂ)
    (∀ x, sX x = 1 ∨ sX x = -1) ∧
    (Matrix.diagonal sX).IsHermitian ∧
    (Matrix.diagonal sX) * (Matrix.diagonal sX) = 1 ∧
    (Matrix.diagonal sX).trace = (Pnat s m : ℂ) - (Qnat s m : ℂ) ∧
    posDim sX = Pnat s m ∧
    negDim sX = Qnat s m := by
  classical
  let X := Σ a : K, Fin (m a)
  let sX : X → ℂ := fun x => (s x.1 : ℂ)
  have hsX : ∀ x : X, sX x = 1 ∨ sX x = -1 := by
    intro x
    rcases hs x.1 with h | h <;> simp [sX, h]
  have hdiag := diagonal_signature sX hsX
  have hpos : posDim sX = Pnat s m := by
    rw [hdiag.2.2.2.2.2.1]
    have hfilt : (Finset.univ.filter (fun x : X => sX x = 1)) =
        Finset.univ.filter (fun x : X => s x.1 = 1) := by
      ext x; simp [sX, Complex.ofReal_eq_one]
    rw [hfilt]
    dsimp [X, Pnat]
    exact card_filter_sigma_fin s m 1
  have hneg : negDim sX = Qnat s m := by
    rw [hdiag.2.2.2.2.2.2.1]
    have hfilt : (Finset.univ.filter (fun x : X => sX x = -1)) =
        Finset.univ.filter (fun x : X => s x.1 = -1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sX]
      rw [show ((s x.1 : ℝ) : ℂ) = -1 ↔ s x.1 = -1 by
        rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Complex.ofReal_inj]]
    rw [hfilt]
    dsimp [X, Qnat]
    exact card_filter_sigma_fin s m (-1)
  refine ⟨hsX, hdiag.1, hdiag.2.1, ?_, hpos, hneg⟩
  rw [hdiag.2.2.2.1, hpos, hneg]

/-- Weighted sum identity: `P_m - Q_m = ∑_K m_a s_a` in `ℝ`. -/
theorem weighted_sum_identity (s : K → ℝ) (hs : ∀ a, s a = 1 ∨ s a = -1) (m : K → ℕ) :
    (Pnat s m : ℝ) - (Qnat s m : ℝ) = ∑ a, (m a : ℝ) * s a := by
  have h := Pw_sub_Qw s hs (fun a => (m a : ℝ))
  rwa [Pnat_cast, Qnat_cast] at h

lemma re_pm_one {z : ℂ} (hz : z = 1 ∨ z = -1) : z.re = 1 ∨ z.re = -1 := by
  rcases hz with h | h <;> simp [h]

lemma ofReal_re_eq_of_pm_one {z : ℂ} (hz : z = 1 ∨ z = -1) : ((z.re : ℝ) : ℂ) = z := by
  rcases hz with h | h <;> simp [h]

/-- Weight `1` specialisation: the weighted sums are the cardinalities of the
`+1` and `-1` loci, i.e. the Kramers signature of Theorem 4.1. -/
theorem weight_one_signature (s : K → ℝ) (hs : ∀ a, s a = 1 ∨ s a = -1) :
    Pnat s (fun _ => 1) = (Finset.univ.filter (fun a => s a = 1)).card ∧
    Qnat s (fun _ => 1) = (Finset.univ.filter (fun a => s a = -1)).card := by
  unfold Pnat Qnat
  constructor <;> simp

/-- Weight `d_a`: `P_d - Q_d = ∑_K d_a θ_a η_a` (the Wang–Levin numerator). -/
theorem weight_d_identity (ε : K → ℂ) (hε : ∀ a, ε a = 1 ∨ ε a = -1) (d : K → ℕ) :
    let s : K → ℝ := fun a => (ε a).re
    (∀ a, s a = 1 ∨ s a = -1) ∧
    ((Pnat s d : ℝ) - (Qnat s d : ℝ)) = ∑ a, (d a : ℝ) * s a ∧
    (∑ a, (d a : ℂ) * ε a) = ((Pnat s d : ℂ) - (Qnat s d : ℂ)) := by
  intro s
  have hs : ∀ a, s a = 1 ∨ s a = -1 := fun a => re_pm_one (hε a)
  refine ⟨hs, weighted_sum_identity s hs d, ?_⟩
  have h := weighted_sum_identity s hs d
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast] at hc
  have hsum : (∑ a, (d a : ℂ) * ε a) = ∑ a, (d a : ℂ) * ((s a : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl; intro a _
    rw [show (s a : ℂ) = ε a from ofReal_re_eq_of_pm_one (hε a)]
  rw [hsum]
  exact hc.symm

/-- Weight `d_a²`: the quantity `S_2 = P_{d²} - Q_{d²} = ∑_K d_a² ε_a`. -/
theorem weight_d_sq_identity (ε : K → ℂ) (hε : ∀ a, ε a = 1 ∨ ε a = -1) (d : K → ℕ) :
    let s : K → ℝ := fun a => (ε a).re
    (∑ a, (d a : ℂ)^2 * ε a) =
      ((Pnat s (fun a => d a ^ 2) : ℂ) - (Qnat s (fun a => d a ^ 2) : ℂ)) := by
  intro s
  have hs : ∀ a, s a = 1 ∨ s a = -1 := fun a => re_pm_one (hε a)
  have h := weighted_sum_identity s hs (fun a => d a ^ 2)
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow] at hc
  have hsum : (∑ a, (d a : ℂ)^2 * ε a) =
      ∑ a, ((d a ^ 2 : ℕ) : ℂ) * ((s a : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl; intro a _
    rw [show (s a : ℂ) = ε a from ofReal_re_eq_of_pm_one (hε a)]
    push_cast; ring
  rw [hsum]
  exact hc.symm

end Weights

end Kramers

/-! ## The metaplectic family `SO(p)_2` and Theorem 4.4 -/

section Metaplectic

/-- `r = (p-1)/2`. -/
abbrev rOf (p : ℕ) := (p - 1) / 2

lemma two_mul_rOf_add_one {p : ℕ} (hp8 : p % 8 = 5) : 2 * rOf p + 1 = p := by
  unfold rOf; omega

lemma five_le_of_mod {p : ℕ} (hp8 : p % 8 = 5) : 5 ≤ p := by omega

/-- The representative in `{1, ..., r}` of the class `±x` modulo `p` (arbitrary at `x = 0`). -/
noncomputable def rc (p : ℕ) (hp8 : p % 8 = 5) (x : ZMod p) : Fin (rOf p) :=
  letI : NeZero p := ⟨by have := five_le_of_mod hp8; omega⟩
  if h : x.val ≤ rOf p then
    ⟨x.val - 1, by
      have hp : 5 ≤ p := five_le_of_mod hp8
      have hr := two_mul_rOf_add_one hp8
      have hx := ZMod.val_lt x
      omega⟩
  else
    ⟨p - x.val - 1, by
      have hp : 5 ≤ p := five_le_of_mod hp8
      have hr := two_mul_rOf_add_one hp8
      have hx := ZMod.val_lt x
      omega⟩

lemma rc_spec (p : ℕ) (hp8 : p % 8 = 5) {x : ZMod p} (hx : x ≠ 0) :
    (((rc p hp8 x).val + 1 : ℕ) : ZMod p) = x ∨
      (((rc p hp8 x).val + 1 : ℕ) : ZMod p) = -x := by
  haveI : NeZero p := ⟨by have := five_le_of_mod hp8; omega⟩
  have hp : 5 ≤ p := five_le_of_mod hp8
  have hr := two_mul_rOf_add_one hp8
  have hxval0 : x.val ≠ 0 := by
    intro h
    exact hx ((ZMod.val_eq_zero x).mp h)
  have hxlt : x.val < p := ZMod.val_lt x
  unfold rc
  split_ifs with hle
  · left
    have hpos : 1 ≤ x.val := by omega
    have : x.val - 1 + 1 = x.val := by omega
    rw [this, ZMod.natCast_zmod_val]
  · right
    have hxle : x.val ≤ p := le_of_lt hxlt
    have hsub : p - x.val - 1 + 1 = p - x.val := by omega
    rw [hsub]
    have hpz : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    rw [Nat.cast_sub hxle, hpz, zero_sub, ZMod.natCast_zmod_val]

lemma rc_eq_of_spec (p : ℕ) (hp8 : p % 8 = 5) {x : ZMod p} (hx : x ≠ 0)
    {j : Fin (rOf p)}
    (h : (((j.val + 1 : ℕ) : ZMod p) = x) ∨ (((j.val + 1 : ℕ) : ZMod p) = -x)) :
    rc p hp8 x = j := by
  haveI : NeZero p := ⟨by have := five_le_of_mod hp8; omega⟩
  have hp : 5 ≤ p := five_le_of_mod hp8
  have hr := two_mul_rOf_add_one hp8
  have hkspec := rc_spec p hp8 hx
  have hxlt : x.val < p := ZMod.val_lt x
  have hklt : (rc p hp8 x).val < rOf p := (rc p hp8 x).isLt
  apply Fin.ext
  have hjk : (((j.val + 1 : ℕ) : ZMod p) = (((rc p hp8 x).val + 1 : ℕ) : ZMod p)) ∨
      (((j.val + 1 : ℕ) : ZMod p) = -(((rc p hp8 x).val + 1 : ℕ) : ZMod p)) := by
    rcases h with hj | hj <;> rcases hkspec with hk' | hk'
    · left; rw [hj, hk']
    · right; rw [hj, hk']; simp
    · right; rw [hj, hk']
    · left; rw [hj, hk']
  have hjp : j.val + 1 < p := by omega
  have hkp : (rc p hp8 x).val + 1 < p := by omega
  rcases hjk with hplus | hneg
  · rw [ZMod.natCast_eq_natCast_iff] at hplus
    have := Nat.ModEq.eq_of_lt_of_lt hplus hjp hkp
    omega
  · exfalso
    have hsum0 : (((j.val + 1) + ((rc p hp8 x).val + 1) : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, hneg]
      abel
    rw [ZMod.natCast_eq_zero_iff] at hsum0
    have hpos : 0 < j.val + 1 + ((rc p hp8 x).val + 1) := by omega
    have hlt : j.val + 1 + ((rc p hp8 x).val + 1) < p := by omega
    have := Nat.le_of_dvd hpos hsum0
    omega

/-- The simple objects of `SO(p)_2`: `1, Z, X, X', Y_j` (`1 ≤ j ≤ r`). -/
inductive Obj (p : ℕ) : Type
  | one : Obj p
  | Z : Obj p
  | X : Obj p
  | X' : Obj p
  | Y : Fin (rOf p) → Obj p
  deriving DecidableEq, Fintype

namespace Obj

variable {p : ℕ}

def toSum : Obj p → Fin 4 ⊕ Fin (rOf p)
  | one => Sum.inl 0
  | Z => Sum.inl 1
  | X => Sum.inl 2
  | X' => Sum.inl 3
  | Y j => Sum.inr j

def ofFin4 : Fin 4 → Obj p := fun i =>
  if i = 0 then one else if i = 1 then Z else if i = 2 then X else X'

def ofSum : Fin 4 ⊕ Fin (rOf p) → Obj p
  | Sum.inl i => ofFin4 i
  | Sum.inr j => Y j

@[simp] lemma ofSum_toSum (a : Obj p) : ofSum (toSum a) = a := by
  cases a <;> simp [toSum, ofSum, ofFin4]

lemma toSum_ofSum : ∀ x : Fin 4 ⊕ Fin (rOf p), toSum (ofSum x) = x := by
  rintro (i | j)
  · fin_cases i <;> simp [ofSum, ofFin4, toSum]
  · simp [ofSum, toSum]

def equiv : Obj p ≃ Fin 4 ⊕ Fin (rOf p) where
  toFun := toSum
  invFun := ofSum
  left_inv := ofSum_toSum
  right_inv := toSum_ofSum

/-- Sum over `Obj p` of any function. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (f : Obj p → M) :
    ∑ a : Obj p, f a = f one + f Z + f X + f X' + ∑ j : Fin (rOf p), f (Y j) := by
  rw [← Equiv.sum_comp (equiv (p := p)).symm f]
  rw [Fintype.sum_sum_type, Fin.sum_univ_four]
  simp [equiv, ofSum, ofFin4, add_assoc]

end Obj

open Obj

/-- Quantum dimensions of the metaplectic simples. -/
noncomputable def metaDim (p : ℕ) : Obj p → ℝ
  | Obj.one => 1
  | Obj.Z => 1
  | Obj.X => Real.sqrt p
  | Obj.X' => Real.sqrt p
  | Obj.Y _ => 2

/-- Twists `h_a` (in units where `θ_a = exp(2πi h_a)`). -/
noncomputable def metaH (p : ℕ) : Obj p → ℝ
  | Obj.one => 0
  | Obj.Z => 0
  | Obj.X => (rOf p : ℝ) / 8
  | Obj.X' => ((rOf p + 4 : ℕ) : ℝ) / 8
  | Obj.Y j => ((j.val + 1 : ℝ) * (p - (j.val + 1) : ℝ)) / (2 * p)

/-- Twists `θ_a = exp(2πi h_a)`. -/
noncomputable def metaTwist (p : ℕ) : Obj p → ℂ := fun a => cexpR (metaH p a)

/-- The permutation `σ` induced by multiplication by `u` on the `Y_j`'s. -/
noncomputable def metaSigma (p : ℕ) (hp8 : p % 8 = 5) (u : ZMod p) : Obj p → Obj p
  | Obj.one => Obj.one
  | Obj.Z => Obj.Z
  | Obj.X => Obj.X'
  | Obj.X' => Obj.X
  | Obj.Y j => Obj.Y (rc p hp8 (u * ((j.val + 1 : ℕ) : ZMod p)))

lemma metaSigma_apply_X (p : ℕ) (hp8 : p % 8 = 5) (u : ZMod p) :
    metaSigma p hp8 u X = X' := rfl

lemma metaSigma_apply_X' (p : ℕ) (hp8 : p % 8 = 5) (u : ZMod p) :
    metaSigma p hp8 u X' = X := rfl

lemma sq_mod_two (n : ℕ) : n^2 % 2 = n % 2 := by
  have h : ((n^2 : ℕ) : ZMod 2) = (n : ZMod 2) := by
    push_cast
    have hx : ∀ x : ZMod 2, x ^ 2 = x := by decide
    exact hx (n : ZMod 2)
  exact (ZMod.natCast_eq_natCast_iff (n^2) n 2).mp h

/-- The twist-exponent sum for two `Y`-objects whose indices satisfy `p ∣ k² + j²` is an integer. -/
lemma metaH_Y_add_eq_int {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) {j k : Fin (rOf p)}
    (hdvd : p ∣ (k.val + 1)^2 + (j.val + 1)^2) :
    ∃ n : ℤ, metaH p (Obj.Y k) + metaH p (Obj.Y j) = (n : ℝ) := by
  set jj := j.val + 1
  set kk := k.val + 1
  have hjjpos : 0 < jj := by omega
  have hkkpos : 0 < kk := by omega
  have hjle : jj ≤ rOf p := by omega
  have hkle : kk ≤ rOf p := by omega
  have hr := two_mul_rOf_add_one hp8
  have hjp : jj < p := by omega
  have hkp : kk < p := by omega
  let m := (kk^2 + jj^2) / p
  have hm : p * m = kk^2 + jj^2 := Nat.mul_div_cancel' hdvd
  have hp2 : p % 2 = 1 := by omega
  have hmpar : m % 2 = (kk + jj) % 2 := by
    have h1 : (p * m) % 2 = (kk^2 + jj^2) % 2 := by rw [hm]
    rw [Nat.mul_mod, hp2, one_mul, Nat.add_mod, Nat.add_mod, sq_mod_two kk, sq_mod_two jj] at h1
    omega
  have hpar : (kk + jj + m) % 2 = 0 := by
    have h2 := Nat.add_mod (kk + jj) m 2
    rw [hmpar] at h2
    rw [h2]
    omega
  let t := (kk + jj + m) / 2
  have ht : 2 * t = kk + jj + m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar)
  refine ⟨(t : ℤ) - (m : ℤ), ?_⟩
  have hppos : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have hkj : metaH p (Obj.Y k) = (kk : ℝ) * ((p : ℝ) - kk) / (2 * (p : ℝ)) := by
    simp [metaH, kk]
  have hjj : metaH p (Obj.Y j) = (jj : ℝ) * ((p : ℝ) - jj) / (2 * (p : ℝ)) := by
    simp [metaH, jj]
  rw [hkj, hjj]
  have hmR : (p : ℝ) * (m : ℝ) = (kk : ℝ)^2 + (jj : ℝ)^2 := by exact_mod_cast hm
  have htR : (2 : ℝ) * (t : ℝ) = (kk : ℝ) + (jj : ℝ) + (m : ℝ) := by exact_mod_cast ht
  push_cast
  field_simp [hppos.ne']
  nlinarith [hmR, htR]

/-- `σ` is an involution for `u² = -1`. -/
lemma metaSigma_sq (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p) (hu : u^2 = -1) :
    ∀ a : Obj p, metaSigma p hp8 u (metaSigma p hp8 u a) = a := by
  haveI : NeZero p := ⟨by have := five_le_of_mod hp8; omega⟩
  have hp5 := five_le_of_mod hp8
  have hu' : u * u = -1 := by simpa [sq] using hu
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0] at hu'
    have : (1 : ZMod p) + 1 = 0 := by simpa using hu'.symm
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 by norm_num]
      exact this
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  intro a
  cases a with
  | one => rfl
  | Z => rfl
  | X => rfl
  | X' => rfl
  | Y j =>
      simp only [metaSigma]
      apply congrArg Obj.Y
      set j1 : ZMod p := ((j.val + 1 : ℕ) : ZMod p)
      have hj1_ne : j1 ≠ 0 := by
        have hr := two_mul_rOf_add_one hp8
        have hlt : j.val + 1 < p := by omega
        have hpos : 0 < j.val + 1 := by omega
        intro h
        have hdvd : p ∣ j.val + 1 := (ZMod.natCast_eq_zero_iff (j.val + 1) p).mp h
        have := Nat.le_of_dvd hpos hdvd
        omega
      have hx : u * j1 ≠ 0 := mul_ne_zero hu_ne hj1_ne
      have hk := rc_spec p hp8 (x := u * j1) hx
      set k1 : ZMod p := (((rc p hp8 (u * j1)).val + 1 : ℕ) : ZMod p)
      have hk1_ne : k1 ≠ 0 := by
        have hr := two_mul_rOf_add_one hp8
        have hlt : (rc p hp8 (u * j1)).val + 1 < p := by
          have := (rc p hp8 (u * j1)).isLt
          omega
        have hpos : 0 < (rc p hp8 (u * j1)).val + 1 := by omega
        intro h
        have hdvd : p ∣ (rc p hp8 (u * j1)).val + 1 :=
          (ZMod.natCast_eq_zero_iff _ p).mp h
        have := Nat.le_of_dvd hpos hdvd
        omega
      have hx2 : u * k1 ≠ 0 := mul_ne_zero hu_ne hk1_ne
      have hrel : j1 = u * k1 ∨ j1 = -(u * k1) := by
        rcases hk with h | h
        · right
          rw [h]
          rw [show u * (u * j1) = -j1 by rw [← mul_assoc, hu']; ring]
          ring
        · left
          rw [h]
          rw [show u * (-(u * j1)) = j1 by
            rw [mul_neg, ← mul_assoc, hu']; ring]
      exact rc_eq_of_spec p hp8 hx2 hrel

/-- `σ` conjugates every twist to its inverse. -/
lemma metaTwist_sigma (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p) (hu : u^2 = -1) :
    ∀ a : Obj p, metaTwist p (metaSigma p hp8 u a) = (metaTwist p a)⁻¹ := by
  haveI : NeZero p := ⟨by have := five_le_of_mod hp8; omega⟩
  have hp5 := five_le_of_mod hp8
  have hu' : u * u = -1 := by simpa [sq] using hu
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0] at hu'
    have : (1 : ZMod p) + 1 = 0 := by simpa using hu'.symm
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 by norm_num]
      exact this
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hX : metaTwist p X * metaTwist p X' = 1 := by
    unfold metaTwist
    rw [← cexpR_add]
    have hr := two_mul_rOf_add_one hp8
    have hdvd8 : 8 ∣ p + 3 := by
      have hmod : (p + 3) % 8 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero hmod
    have hk8 : 8 * ((p + 3) / 8) = p + 3 := Nat.mul_div_cancel' hdvd8
    have hsum : metaH p X + metaH p X' = (((p + 3) / 8 : ℕ) : ℝ) := by
      have hrR : (2 : ℝ) * (rOf p : ℝ) + 1 = p := by exact_mod_cast hr
      have hk8R : (8 : ℝ) * (((p + 3) / 8 : ℕ) : ℝ) = (p : ℝ) + 3 := by exact_mod_cast hk8
      simp only [metaH]
      push_cast
      have h2 : 2 * (rOf p : ℝ) + 4 = (p : ℝ) + 3 := by linarith
      have h3 : (8 : ℝ) * (((p + 3) / 8 : ℕ) : ℝ) = (p : ℝ) + 3 := hk8R
      field_simp
      linarith
    rw [hsum, cexpR_eq_one_of_nat]
  have hX' : metaTwist p X' = (metaTwist p X)⁻¹ := eq_inv_of_mul_eq_one_right hX
  have hXinv : metaTwist p X = (metaTwist p X')⁻¹ := eq_inv_of_mul_eq_one_left hX
  intro a
  cases a with
  | one => simp [metaSigma, metaTwist, metaH, cexpR_zero]
  | Z => simp [metaSigma, metaTwist, metaH, cexpR_zero]
  | X => simpa [metaSigma] using hX'
  | X' => simpa [metaSigma] using hXinv
  | Y j =>
      simp only [metaSigma]
      -- reduce to the exponent sum being integral
      set j1 : ZMod p := ((j.val + 1 : ℕ) : ZMod p)
      have hj1_ne : j1 ≠ 0 := by
        have hr := two_mul_rOf_add_one hp8
        have hlt : j.val + 1 < p := by omega
        have hpos : 0 < j.val + 1 := by omega
        intro h
        have hdvd : p ∣ j.val + 1 := (ZMod.natCast_eq_zero_iff (j.val + 1) p).mp h
        have := Nat.le_of_dvd hpos hdvd
        omega
      have hx : u * j1 ≠ 0 := mul_ne_zero hu_ne hj1_ne
      set k := rc p hp8 (u * j1)
      have hk := rc_spec p hp8 (x := u * j1) hx
      have hk' : (((k.val + 1 : ℕ) : ZMod p) = u * j1) ∨
          (((k.val + 1 : ℕ) : ZMod p) = -(u * j1)) := by
        simpa [k] using hk
      have hdiv : p ∣ (k.val + 1)^2 + (j.val + 1)^2 := by
        have h0 : (((k.val + 1 : ℕ) : ZMod p)^2 + j1^2) = 0 := by
          rcases hk' with h | h
          · rw [h]
            have : (u * j1)^2 = -(j1^2) := by rw [mul_pow, hu]; ring
            rw [this]; ring
          · rw [h]
            have : (-(u * j1))^2 = -(j1^2) := by rw [neg_sq, mul_pow, hu]; ring
            rw [this]; ring
        have h0' : ((((k.val + 1)^2 + (j.val + 1)^2 : ℕ) : ZMod p)) = 0 := by
          simp only [j1] at h0
          push_cast at h0
          push_cast
          exact h0
        exact (ZMod.natCast_eq_zero_iff _ _).mp h0'
      obtain ⟨n, hn⟩ := metaH_Y_add_eq_int (p := p) hp8 (j := j) (k := k) hdiv
      have hprod : metaTwist p (Obj.Y k) * metaTwist p (Obj.Y j) = 1 := by
        unfold metaTwist
        rw [← cexpR_add, hn, cexpR_eq_one_of_int]
      exact eq_inv_of_mul_eq_one_left hprod

/-- The fixed set of `σ` is exactly `{1, Z}`. -/
lemma metaSigma_fixed_iff (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p)
    (hu : u^2 = -1) (a : Obj p) :
    metaSigma p hp8 u a = a ↔ a = Obj.one ∨ a = Obj.Z := by
  haveI : NeZero p := ⟨by have := five_le_of_mod hp8; omega⟩
  have hp5 := five_le_of_mod hp8
  have hu' : u * u = -1 := by simpa [sq] using hu
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0] at hu'
    have : (1 : ZMod p) + 1 = 0 := by simpa using hu'.symm
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 by norm_num]
      exact this
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  constructor
  · intro h
    cases a with
    | one => left; rfl
    | Z => right; rfl
    | X => simp [metaSigma] at h
    | X' => simp [metaSigma] at h
    | Y j =>
        exfalso
        simp only [metaSigma] at h
        have hrc : rc p hp8 (u * ((j.val + 1 : ℕ) : ZMod p)) = j := by injection h
        have hj1_ne : ((j.val + 1 : ℕ) : ZMod p) ≠ 0 := by
          have hr := two_mul_rOf_add_one hp8
          have hlt : j.val + 1 < p := by omega
          have hpos : 0 < j.val + 1 := by omega
          intro hh
          have hdvd : p ∣ j.val + 1 := (ZMod.natCast_eq_zero_iff (j.val + 1) p).mp hh
          have := Nat.le_of_dvd hpos hdvd
          omega
        have hx : u * ((j.val + 1 : ℕ) : ZMod p) ≠ 0 :=
          mul_ne_zero hu_ne hj1_ne
        have hspec := rc_spec p hp8 (x := u * ((j.val + 1 : ℕ) : ZMod p)) hx
        rw [hrc] at hspec
        have hneg1 : (1 : ZMod p) ≠ -1 := by
          intro h1
          have h2 : (1 : ZMod p) + 1 = 0 := by linear_combination h1
          have h2' : ((2 : ℕ) : ZMod p) = 0 := by
            rw [show ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 by norm_num]
            exact h2
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2'
          have := Nat.le_of_dvd (by norm_num) hdvd
          omega
        rcases hspec with hplus | hminus
        · -- j1 = u * j1 -> u = 1
          have hu1 : u = 1 := by
            have hc : (1 : ZMod p) * ((j.val + 1 : ℕ) : ZMod p) =
                u * ((j.val + 1 : ℕ) : ZMod p) := by
              rw [one_mul]
              exact hplus
            exact (mul_right_cancel₀ hj1_ne hc).symm
          have : (1 : ZMod p) = -1 := by
            calc (1 : ZMod p) = u^2 := by rw [hu1]; ring
              _ = -1 := hu
          exact hneg1 this
        · -- j1 = -(u * j1) -> u = -1
          have hu1 : u = -1 := by
            have h' : (1 : ZMod p) * ((j.val + 1 : ℕ) : ZMod p) =
                (-u) * ((j.val + 1 : ℕ) : ZMod p) := by
              calc (1 : ZMod p) * ((j.val + 1 : ℕ) : ZMod p)
                  = ((j.val + 1 : ℕ) : ZMod p) := by rw [one_mul]
                _ = -(u * ((j.val + 1 : ℕ) : ZMod p)) := hminus
                _ = (-u) * ((j.val + 1 : ℕ) : ZMod p) := by ring
            have hc : (1 : ZMod p) = -u := mul_right_cancel₀ hj1_ne h'
            linear_combination hc
          have : (1 : ZMod p) = -1 := by
            calc (1 : ZMod p) = u^2 := by rw [hu1]; ring
              _ = -1 := hu
          exact hneg1 this
  · rintro (rfl | rfl) <;> rfl

/-- `σ` preserves quantum dimensions. -/
lemma metaDim_sigma (p : ℕ) (hp8 : p % 8 = 5) (u : ZMod p) (a : Obj p) :
    metaDim p (metaSigma p hp8 u a) = metaDim p a := by
  cases a <;> rfl

/-- Total quantum dimension squared of `SO(p)_2` is `4p`. -/
lemma metaDim_sq_sum (p : ℕ) (hp8 : p % 8 = 5) :
    ∑ a : Obj p, (metaDim p a)^2 = 4 * (p : ℝ) := by
  rw [Obj.sum_eq]
  have hr := two_mul_rOf_add_one hp8
  have hsqrt : (Real.sqrt (p : ℝ))^2 = (p : ℝ) := by
    rw [Real.sq_sqrt]; positivity
  simp only [metaDim, hsqrt]
  have hsum : (∑ j : Fin (rOf p), (2 : ℝ)^2) = 4 * (rOf p : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    ring
  rw [hsum]
  have hrR : (2 : ℝ) * (rOf p : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hr
  nlinarith

end Metaplectic


/-! ## Wang–Levin normalisation of the weighted signature (Theorem 4.2) -/

section WangLevin

/-- The total quantum dimension `D = sqrt (∑_a d_a²)`. -/
noncomputable def totalDim {I : Type*} [Fintype I] (d : I → ℝ) : ℝ :=
  Real.sqrt (∑ a : I, (d a) ^ 2)

/-- The Wang–Levin numerator `∑_{a ∈ K} d_a θ_a η_a`, with `K = {a // σ a = a}`. -/
noncomputable def wangLevinNumerator {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ)
    (σ : I → I) (ε : {a : I // σ a = a} → ℂ) : ℂ :=
  ∑ a : {a : I // σ a = a}, (d a.1 : ℂ) * ε a

/-- The Wang–Levin indicator `Z_WL(ℝP⁴) = (1/D) ∑_{a ∈ K} d_a θ_a η_a`. -/
noncomputable def wangLevinRP4 {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ)
    (σ : I → I) (ε : {a : I // σ a = a} → ℂ) : ℂ :=
  wangLevinNumerator d σ ε / (totalDim d : ℂ)

lemma wangLevinRP4_mul_totalDim {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ)
    (σ : I → I) (ε : {a : I // σ a = a} → ℂ) (hD : totalDim d ≠ 0) :
    (totalDim d : ℂ) * wangLevinRP4 d σ ε = wangLevinNumerator d σ ε := by
  unfold wangLevinRP4
  have hD' : (totalDim d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  field_simp [hD']

/-- Weight `d_a`: `D · Z_WL(ℝP⁴) = P_d - Q_d = ∑_K d_a θ_a η_a`. -/
theorem wangLevin_signature_formula {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℕ)
    (σ : I → I) (θ η : I → ℂ)
    (hε : ∀ a : {a : I // σ a = a}, θ a.1 * η a.1 = 1 ∨ θ a.1 * η a.1 = -1)
    (hD : totalDim (fun a => (d a : ℝ)) ≠ 0) :
    let K := {a : I // σ a = a}
    let s : K → ℝ := fun a => (θ a.1 * η a.1).re
    (totalDim (fun a => (d a : ℝ)) : ℂ) *
        wangLevinRP4 (fun a => (d a : ℝ)) σ (fun a => θ a.1 * η a.1)
      = ((Pnat s (fun a => d a.1) : ℂ) - (Qnat s (fun a => d a.1) : ℂ)) := by
  intro K s
  rw [wangLevinRP4_mul_totalDim _ σ _ hD]
  unfold wangLevinNumerator
  have h := weight_d_identity (K := K) (fun a => θ a.1 * η a.1) hε
    (fun a => d a.1)
  dsimp only at h
  obtain ⟨-, -, hsum⟩ := h
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro a _
  push_cast
  ring

end WangLevin

/-! ## Positive definite signature: the centre factor-swap clause of Theorem 4.4 -/

section PositiveDefinite

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- If every entry of a diagonal sign matrix is `+1`, then the unweighted signature is
`(|K|, 0)`: positive definite. -/
theorem positive_definite_signature (ε : K → ℂ) (hε : ∀ a, ε a = 1) :
    posDim ε = Fintype.card K ∧ negDim ε = 0 := by
  have h1 : (Finset.univ.filter (fun a : K => ε a = 1)) = Finset.univ := by
    ext a; simp [hε a]
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  have h2 : (Finset.univ.filter (fun a : K => ε a = -1)) = (∅ : Finset K) := by
    ext a; simp [hε a, hne]
  constructor
  · rw [posDim, finrank_eigenspace_one_diagonal, h1, Finset.card_univ]
  · rw [negDim, finrank_eigenspace_neg_one_diagonal, h2]; simp

/-- If every entry of a diagonal sign matrix is `+1`, then for any multiplicity function
`m` the weighted signature is `(∑ m_a, 0)` and `P_m = ∑ m_a`, `Q_m = 0`. -/
theorem positive_definite_weighted (ε : K → ℂ) (hε : ∀ a, ε a = 1) (m : K → ℕ) :
    Pnat (fun a => (ε a).re) m = ∑ a, m a ∧
    Qnat (fun a => (ε a).re) m = 0 ∧
    posDim (fun x : Σ a : K, Fin (m a) => ((ε x.1).re : ℂ)) = ∑ a, m a ∧
    negDim (fun x : Σ a : K, Fin (m a) => ((ε x.1).re : ℂ)) = 0 := by
  have hs : ∀ a : K, (ε a).re = 1 ∨ (ε a).re = -1 := by
    intro a; simp [hε a]
  have hpos : Pnat (fun a => (ε a).re) m = ∑ a, m a := by
    unfold Pnat
    have hf : Finset.univ.filter (fun a : K => (ε a).re = 1) = Finset.univ := by
      ext a; simp [hε a]
    rw [hf]
  have hneg : Qnat (fun a => (ε a).re) m = 0 := by
    unfold Qnat
    have hf : Finset.univ.filter (fun a : K => (ε a).re = -1) = ∅ := by
      ext a
      simp [hε a]
      norm_num
    rw [hf]; simp
  have hw := weighted_signature (K := K) (fun a => (ε a).re) hs m
  refine ⟨hpos, hneg, ?_, ?_⟩
  · rw [hw.2.2.2.2.1, hpos]
  · rw [hw.2.2.2.2.2, hneg]

end PositiveDefinite

/-! ## Theorem 4.3 — the `D(S₃)` row as a Lean arithmetic certificate -/

section Doubles

/-- The six fixed simples of `D(S₃)` with their `(d_a, ε_a)` values, from the hand check
in the proof of Theorem 4.3 (the two non-fixed simples `(c, ω), (c, ω²)` are excluded). -/
def s3Fixed : List (ℕ × ℤ) :=
  [(1, 1), (1, 1), (2, 1), (3, 1), (3, -1), (2, 1)]

theorem s3_certificate :
    s3Fixed.length = 6 ∧
    (s3Fixed.map (fun x => x.2)).sum = 4 ∧
    (s3Fixed.map (fun x => (x.1 : ℤ) * x.2)).sum = 6 ∧
    (s3Fixed.map (fun x => (x.1 : ℤ) ^ 2 * x.2)).sum = 10 ∧
    (s3Fixed.map (fun x => (x.1 : ℤ))).sum = 12 ∧
    (s3Fixed.map (fun x => (x.1 : ℤ) ^ 2)).sum = 28 ∧
    ((6 + 4) / 2 : ℤ) = 5 ∧ ((6 - 4) / 2 : ℤ) = 1 ∧
    ((12 + 6) / 2 : ℤ) = 9 ∧ ((12 - 6) / 2 : ℤ) = 3 ∧
    ((28 + 10) / 2 : ℤ) = 19 ∧ ((28 - 10) / 2 : ℤ) = 9 := by
  decide

/-- The 16 values of `S₂ = ∑_{a∈K} d_a² θ_a η_a` in the order of Theorem 4.3. -/
def thm43S2Values : List ℤ :=
  [2, 3, 4, 4, 6, 10, 8, 8, 42, 18, 20, 8, 8, 20, 24, 748]

/-- The `S₂(D(S₃)) = 10 ≠ 6 = D(S₃)` witness. -/
theorem s3_S2_ne_anomaly : (10 : ℤ) ≠ 6 := by decide

end Doubles

/-! ## Theorem 4.4 — metaplectic non-quantisation: final consequences -/

section MetaplecticConsequences

open Obj

/-- The fixed-point subtype `K = {a // σ a = a}` in the metaplectic family. -/
abbrev metaK (p : ℕ) (hp8 : p % 8 = 5) (u : ZMod p) : Type :=
  {a : Obj p // metaSigma p hp8 u a = a}

/-- Extension of a Kramers sign with `η_Z = ε` and `η_a = 1` off `Z`. -/
noncomputable def metaEta (p : ℕ) (ε : ℂ) : Obj p → ℂ :=
  fun a => if a = Obj.Z then ε else 1

/-- The Kramers diagonal entries `ε_a = θ_a η_a` on `K = {1, Z}`. -/
noncomputable def metaEpsK (p : ℕ) (hp8 : p % 8 = 5) (u : ZMod p) (ε : ℂ) :
    metaK p hp8 u → ℂ :=
  fun a => metaTwist p a.1 * metaEta p ε a.1

lemma metaEpsK_apply (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p)
    (hu : u ^ 2 = -1) (ε : ℂ) (a : metaK p hp8 u) :
    metaEpsK p hp8 u ε a = if a.1 = Obj.Z then ε else 1 := by
  unfold metaEpsK metaEta
  have ha := (metaSigma_fixed_iff p hp8 u hu a.1).mp a.2
  rcases ha with h | h
  · rw [h]; simp [metaTwist, metaH, cexpR_zero, metaEta]
  · rw [h]; simp [metaTwist, metaH, cexpR_zero, metaEta]

lemma metaEpsK_pm (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p)
    (hu : u ^ 2 = -1) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    ∀ a : metaK p hp8 u, metaEpsK p hp8 u ε a = 1 ∨ metaEpsK p hp8 u ε a = -1 := by
  intro a
  rw [metaEpsK_apply p hp8 u hu ε a]
  split_ifs with h
  · exact hε
  · left; rfl

lemma card_subtype_eq_two {α : Type*} [Fintype α] [DecidableEq α] {p : α → Prop}
    [DecidablePred p] {a b : α} (hab : a ≠ b) (hp : ∀ x, p x ↔ x = a ∨ x = b) :
    Fintype.card {x : α // p x} = 2 := by
  classical
  have hfilt : (Finset.univ : Finset α).filter p = {a, b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hp x
  rw [Fintype.card_subtype]
  change ((Finset.univ : Finset α).filter p).card = 2
  rw [hfilt, Finset.card_pair hab]

lemma sum_subtype_eq_two {α : Type*} [Fintype α] [DecidableEq α] {M : Type*}
    [AddCommMonoid M] {p : α → Prop} [DecidablePred p] {a b : α} (hab : a ≠ b)
    (hp : ∀ x, p x ↔ x = a ∨ x = b) (f : α → M) :
    (∑ x : {x : α // p x}, f x.1) = f a + f b := by
  classical
  have hfilt : (Finset.univ : Finset α).filter p = {a, b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hp x
  have h := Finset.sum_subtype (F := Subtype.fintype p)
    (s := (Finset.univ : Finset α).filter p) (p := p) (fun x => by simp) f
  rw [← h, hfilt, Finset.sum_pair hab]

lemma meta_fixed_card (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p)
    (hu : u ^ 2 = -1) :
    Fintype.card (metaK p hp8 u) = 2 := by
  unfold metaK
  apply card_subtype_eq_two (p := fun a : Obj p => metaSigma p hp8 u a = a)
    (a := Obj.one) (b := Obj.Z)
  · intro h; cases h
  · intro x
    exact metaSigma_fixed_iff p hp8 u hu x

lemma meta_sum_eps (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p)
    (hu : u ^ 2 = -1) (ε : ℂ) :
    (∑ a : metaK p hp8 u, metaEpsK p hp8 u ε a) = 1 + ε := by
  have h := sum_subtype_eq_two (p := fun a : Obj p => metaSigma p hp8 u a = a)
    (a := Obj.one) (b := Obj.Z) (by intro h; cases h)
    (fun x => metaSigma_fixed_iff p hp8 u hu x)
    (fun a => metaTwist p a * metaEta p ε a)
  change (∑ a : metaK p hp8 u, metaTwist p a.1 * metaEta p ε a.1) = 1 + ε
  rw [h]
  simp [metaTwist, metaH, cexpR_zero, metaEta]

lemma meta_sum_wl_numerator (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p)
    (hu : u ^ 2 = -1) (ε : ℂ) :
    (∑ a : metaK p hp8 u,
        (metaDim p a.1 : ℂ) * metaTwist p a.1 * metaEta p ε a.1) = 1 + ε := by
  have h := sum_subtype_eq_two (p := fun a : Obj p => metaSigma p hp8 u a = a)
    (a := Obj.one) (b := Obj.Z) (by intro h; cases h)
    (fun x => metaSigma_fixed_iff p hp8 u hu x)
    (fun a => (metaDim p a : ℂ) * metaTwist p a * metaEta p ε a)
  rw [h]
  simp [metaDim, metaTwist, metaH, cexpR_zero, metaEta]

lemma meta_signature_cases (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p)
    (hu : u ^ 2 = -1) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    (ε = 1 → posDim (metaEpsK p hp8 u ε) = 2 ∧ negDim (metaEpsK p hp8 u ε) = 0) ∧
    (ε = -1 → posDim (metaEpsK p hp8 u ε) = 1 ∧ negDim (metaEpsK p hp8 u ε) = 1) := by
  have hpm := metaEpsK_pm p hp8 u hu ε hε
  have hdiag := diagonal_signature (metaEpsK p hp8 u ε) hpm
  have hpos_eq : posDim (metaEpsK p hp8 u ε) =
      (Finset.univ.filter (fun a : metaK p hp8 u => metaEpsK p hp8 u ε a = 1)).card :=
    hdiag.2.2.2.2.2.1
  have hneg_eq : negDim (metaEpsK p hp8 u ε) =
      (Finset.univ.filter (fun a : metaK p hp8 u => metaEpsK p hp8 u ε a = -1)).card :=
    hdiag.2.2.2.2.2.2.1
  have hcard := meta_fixed_card p hp8 u hu
  rcases hε with h1 | h1
  · subst h1
    constructor
    · intro _
      have hall1 : ∀ a : metaK p hp8 u, metaEpsK p hp8 u 1 a = 1 := by
        intro a
        rw [metaEpsK_apply p hp8 u hu 1 a]
        by_cases hZ : a.1 = Obj.Z <;> simp [hZ]
      have hne : (1 : ℂ) ≠ -1 := by norm_num
      have hf1 : (Finset.univ.filter (fun a : metaK p hp8 u => metaEpsK p hp8 u 1 a = 1)) =
          Finset.univ := by
        ext a; simp [hall1 a]
      have hfm1 : (Finset.univ.filter (fun a : metaK p hp8 u => metaEpsK p hp8 u 1 a = -1)) =
          (∅ : Finset (metaK p hp8 u)) := by
        ext a; simp [hall1 a, hne]
      refine ⟨?_, ?_⟩
      · rw [hpos_eq, hf1, Finset.card_univ, hcard]
      · rw [hneg_eq, hfm1]; simp
    · intro hbad; norm_num at hbad
  · subst h1
    constructor
    · intro hbad; norm_num at hbad
    · intro _
      let aOne : metaK p hp8 u := ⟨Obj.one, by
        rw [metaSigma_fixed_iff p hp8 u hu]; left; rfl⟩
      let aZ : metaK p hp8 u := ⟨Obj.Z, by
        rw [metaSigma_fixed_iff p hp8 u hu]; right; rfl⟩
      have hmem1 : aOne ∈ Finset.univ.filter
          (fun a : metaK p hp8 u => metaEpsK p hp8 u (-1) a = 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [metaEpsK_apply p hp8 u hu (-1) aOne]
        simp [aOne]
      have hmemm : aZ ∈ Finset.univ.filter
          (fun a : metaK p hp8 u => metaEpsK p hp8 u (-1) a = -1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [metaEpsK_apply p hp8 u hu (-1) aZ]
        simp [aZ]
      have hposcard : 0 < (Finset.univ.filter
          (fun a : metaK p hp8 u => metaEpsK p hp8 u (-1) a = 1)).card :=
        Finset.card_pos.mpr ⟨aOne, hmem1⟩
      have hnegcard : 0 < (Finset.univ.filter
          (fun a : metaK p hp8 u => metaEpsK p hp8 u (-1) a = -1)).card :=
        Finset.card_pos.mpr ⟨aZ, hmemm⟩
      have hpart := card_pos_add_card_neg (K := metaK p hp8 u)
        (metaEpsK p hp8 u (-1)) (metaEpsK_pm p hp8 u hu (-1) (Or.inr rfl))
      rw [hpos_eq, hneg_eq]
      have hsumcard : (Finset.univ.filter
            (fun a : metaK p hp8 u => metaEpsK p hp8 u (-1) a = 1)).card
          + (Finset.univ.filter
            (fun a : metaK p hp8 u => metaEpsK p hp8 u (-1) a = -1)).card = 2 := by
        rw [hpart, hcard]
      omega

/-- The unweighted Kramers signature in the metaplectic family: `p+q = 2`,
`p-q = 1 + ε ∈ {0,2}`, and `(2,0)` or `(1,1)` according to the sign. -/
theorem meta_signature_dims (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p)
    (hu : u ^ 2 = -1) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    posDim (metaEpsK p hp8 u ε) + negDim (metaEpsK p hp8 u ε) = 2 ∧
    (posDim (metaEpsK p hp8 u ε) : ℂ) - (negDim (metaEpsK p hp8 u ε) : ℂ) = 1 + ε ∧
    (1 + ε = 0 ∨ 1 + ε = 2) ∧
    (ε = 1 → posDim (metaEpsK p hp8 u ε) = 2 ∧ negDim (metaEpsK p hp8 u ε) = 0) ∧
    (ε = -1 → posDim (metaEpsK p hp8 u ε) = 1 ∧ negDim (metaEpsK p hp8 u ε) = 1) := by
  have hpm := metaEpsK_pm p hp8 u hu ε hε
  have hdiag := diagonal_signature (metaEpsK p hp8 u ε) hpm
  have hcard := meta_fixed_card p hp8 u hu
  have hsum := meta_sum_eps p hp8 u hu ε
  have hpq : posDim (metaEpsK p hp8 u ε) + negDim (metaEpsK p hp8 u ε) = 2 := by
    rw [hdiag.2.2.1, hcard]
  have hdiff : (posDim (metaEpsK p hp8 u ε) : ℂ) -
      (negDim (metaEpsK p hp8 u ε) : ℂ) = 1 + ε := by
    rw [← hdiag.2.2.2.1, hdiag.2.2.2.2.1, hsum]
  have hval : 1 + ε = 0 ∨ 1 + ε = 2 := by
    rcases hε with h | h
    · right; rw [h]; norm_num
    · left; rw [h]; norm_num
  exact ⟨hpq, hdiff, hval, meta_signature_cases p hp8 u hu ε hε⟩

/-- Theorem 4.4: a Hermitian involution has integral trace, so a non-integral value of
`D Z_WL(ℝP⁴)` cannot be its trace. -/
theorem meta_integrality_obstruction {X : Type*} [Fintype X] [DecidableEq X] {t : ℂ}
    (ht : ¬ ∃ m : ℤ, t = (m : ℂ)) :
    ¬ ∃ J : Matrix X X ℂ, J.IsHermitian ∧ J * J = 1 ∧ J.trace = t :=
  no_hermitian_involution_of_noninteger_trace ht

/-- The total quantum dimension of `SO(p)_2` is `2√p`. -/
lemma meta_totalDim_eq (p : ℕ) (hp8 : p % 8 = 5) :
    totalDim (metaDim p) = 2 * Real.sqrt (p : ℝ) := by
  unfold totalDim
  rw [metaDim_sq_sum p hp8]
  rw [show (4 : ℝ) * (p : ℝ) = (2 : ℝ) ^ 2 * (p : ℝ) by ring]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]

lemma metaWL_numerator_eq (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p)
    (hu : u ^ 2 = -1) (ε : ℂ) :
    wangLevinNumerator (metaDim p) (metaSigma p hp8 u) (metaEpsK p hp8 u ε) = 1 + ε := by
  unfold wangLevinNumerator
  have h := meta_sum_wl_numerator p hp8 u hu ε
  simpa [metaEpsK, mul_assoc] using h

/-- The Wang–Levin indicator in the metaplectic family takes the value
`(1+η_Z)/(2√p)`. -/
theorem meta_wangLevin_value (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (u : ZMod p)
    (hu : u ^ 2 = -1) (ε : ℂ) :
    wangLevinRP4 (metaDim p) (metaSigma p hp8 u) (metaEpsK p hp8 u ε)
      = (1 + ε) / (((2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ) := by
  unfold wangLevinRP4
  rw [metaWL_numerator_eq p hp8 u hu ε, meta_totalDim_eq p hp8]

lemma real_one_add_sign_div_ne_pm_one (p : ℕ) (hp5 : 5 ≤ p) (e : ℝ)
    (he : e = 1 ∨ e = -1) :
    (1 + e) / (2 * Real.sqrt (p : ℝ)) ≠ 1 ∧
    (1 + e) / (2 * Real.sqrt (p : ℝ)) ≠ -1 := by
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (show 1 < p by omega))
  have hspos : 0 < Real.sqrt (p : ℝ) := lt_trans zero_lt_one hsqrt_gt1
  have h2 : 2 * Real.sqrt (p : ℝ) ≠ 0 := by positivity
  rcases he with rfl | rfl <;> constructor <;> intro h <;>
    field_simp [h2] at h <;> nlinarith

/-- Theorem 4.4: the Wang–Levin indicator of `SO(p)_2` is never `±1`. -/
theorem meta_wangLevin_not_pm_one (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (u : ZMod p) (hu : u ^ 2 = -1) (e : ℝ) (he : e = 1 ∨ e = -1) :
    wangLevinRP4 (metaDim p) (metaSigma p hp8 u) (metaEpsK p hp8 u (e : ℂ)) ≠ 1 ∧
    wangLevinRP4 (metaDim p) (metaSigma p hp8 u) (metaEpsK p hp8 u (e : ℂ)) ≠ -1 := by
  have hval := meta_wangLevin_value p hp8 u hu (e : ℂ)
  have hcomplex : (((1 + e) / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ)
      = (1 + (e : ℂ)) / (((2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, ← hcomplex]
  have hreal := real_one_add_sign_div_ne_pm_one p (five_le_of_mod hp8) e he
  constructor
  · intro h
    exact hreal.1 (by exact_mod_cast h)
  · intro h
    exact hreal.2 (by exact_mod_cast h)

/-- For a prime `p ≡ 5 (mod 8)` there exists `u` with `u² = -1` in `ZMod p`. -/
lemma exists_sq_eq_neg_one_of_mod8 (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    ∃ u : ZMod p, u ^ 2 = -1 := by
  have h4 : p % 4 ≠ 3 := by omega
  obtain ⟨u, hu⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 h4
  exact ⟨u, by simpa [sq] using hu.symm⟩

/-- **Theorem 4.4 (metaplectic family, packaged form).**  For prime `p ≡ 5 (mod 8)`
there is `u` with `u² = -1`; the explicit permutation `σ` of the `4 + (p-1)/2`
simple objects of `SO(p)_2` is an involution with fixed set `{1,Z}` (so `|K| = 2`)
and conjugates every twist to its inverse; the total quantum dimension is `2√p`;
the Wang–Levin indicator is `(1+η_Z)/(2√p) ∈ {0, 1/√p}` and is never `±1`; the
unweighted Kramers signature is `(2,0)` or `(1,1)`. -/
theorem meta_theorem44_metaplectic (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    ∃ u : ZMod p, u ^ 2 = -1 ∧
      (∀ a : Obj p, metaSigma p hp8 u (metaSigma p hp8 u a) = a) ∧
      (∀ a : Obj p, metaTwist p (metaSigma p hp8 u a) = (metaTwist p a)⁻¹) ∧
      (∀ a : Obj p, metaSigma p hp8 u a = a ↔ a = Obj.one ∨ a = Obj.Z) ∧
      (∀ a : Obj p, metaDim p (metaSigma p hp8 u a) = metaDim p a) ∧
      Fintype.card (metaK p hp8 u) = 2 ∧
      totalDim (metaDim p) = 2 * Real.sqrt (p : ℝ) ∧
      (∀ e : ℝ, e = 1 ∨ e = -1 →
        wangLevinRP4 (metaDim p) (metaSigma p hp8 u) (metaEpsK p hp8 u (e : ℂ))
            = (((1 + e) / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ) ∧
        wangLevinRP4 (metaDim p) (metaSigma p hp8 u) (metaEpsK p hp8 u (e : ℂ)) ≠ 1 ∧
        wangLevinRP4 (metaDim p) (metaSigma p hp8 u) (metaEpsK p hp8 u (e : ℂ)) ≠ -1) ∧
      (∀ ε : ℂ, ε = 1 ∨ ε = -1 →
        posDim (metaEpsK p hp8 u ε) + negDim (metaEpsK p hp8 u ε) = 2 ∧
        (posDim (metaEpsK p hp8 u ε) : ℂ) - (negDim (metaEpsK p hp8 u ε) : ℂ) = 1 + ε ∧
        (1 + ε = 0 ∨ 1 + ε = 2) ∧
        (ε = 1 → posDim (metaEpsK p hp8 u ε) = 2 ∧ negDim (metaEpsK p hp8 u ε) = 0) ∧
        (ε = -1 → posDim (metaEpsK p hp8 u ε) = 1 ∧ negDim (metaEpsK p hp8 u ε) = 1)) := by
  obtain ⟨u, hu⟩ := exists_sq_eq_neg_one_of_mod8 p hp8
  refine ⟨u, hu, metaSigma_sq p hp8 u hu, metaTwist_sigma p hp8 u hu,
    metaSigma_fixed_iff p hp8 u hu, metaDim_sigma p hp8 u, meta_fixed_card p hp8 u hu,
    meta_totalDim_eq p hp8, ?_, ?_⟩
  · intro e he
    have hval := meta_wangLevin_value p hp8 u hu (e : ℂ)
    have hcomplex : (((1 + e) / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ)
        = (1 + (e : ℂ)) / (((2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    refine ⟨?_, meta_wangLevin_not_pm_one p hp8 u hu e he⟩
    rw [hval, ← hcomplex]
  · intro ε hε
    exact meta_signature_dims p hp8 u hu ε hε

end MetaplecticConsequences

/-! ## Chiral Gauss sums: non-reality statements in the proof of Theorem 4.4 -/

section ChiralGauss

lemma cexpR_im_eq_sin (x : ℝ) : (cexpR x).im = Real.sin (2 * Real.pi * x) := by
  unfold cexpR
  rw [Complex.exp_ofReal_mul_I_im]

lemma cexpR_im_ne_zero_of_pos_lt_half {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) :
    (cexpR x).im ≠ 0 := by
  rw [cexpR_im_eq_sin]
  have hsin : 0 < Real.sin (2 * Real.pi * x) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · nlinarith [Real.pi_pos]
  exact hsin.ne'

lemma cexpR_not_real_of_pos_lt_half {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) :
    ¬ ∃ r : ℝ, cexpR x = (r : ℂ) := by
  rintro ⟨r, hr⟩
  have him : (cexpR x).im = 0 := by rw [hr]; simp
  exact cexpR_im_ne_zero_of_pos_lt_half h0 h1 him

/-- The Fibonacci Gauss sum `e^{7πi/10}` is not real. -/
noncomputable def fibGauss : ℂ := cexpR (7 / 20)

theorem fibGauss_not_real : ¬ ∃ r : ℝ, fibGauss = (r : ℂ) := by
  apply cexpR_not_real_of_pos_lt_half <;> norm_num [fibGauss]

/-- `ζ₁₆ = e^{2πi/16}`. -/
noncomputable def zeta16 : ℂ := cexpR (1 / 16)

lemma zeta16_pow_eq (m : ℕ) : zeta16 ^ m = cexpR ((m : ℝ) / 16) := by
  induction m with
  | zero => simp [zeta16, cexpR_zero]
  | succ m ih =>
      rw [pow_succ, ih]
      unfold zeta16
      rw [← cexpR_add]
      congr 1
      push_cast
      ring

/-- The Ising Gauss sum `ζ₁₆^m` is not real when `8 ∤ m`. -/
theorem zeta16_pow_not_real (m : ℕ) (hm : ¬ 8 ∣ m) :
    ¬ ∃ r : ℝ, zeta16 ^ m = (r : ℂ) := by
  rintro ⟨r, hr⟩
  have him : (zeta16 ^ m).im = 0 := by rw [hr]; simp
  rw [zeta16_pow_eq, cexpR_im_eq_sin] at him
  rw [Real.sin_eq_zero_iff] at him
  obtain ⟨k, hk⟩ := him
  have hk' : (k : ℝ) * Real.pi = Real.pi * (m : ℝ) / 8 := by
    rw [hk]; ring
  have hk'' : (k : ℝ) = (m : ℝ) / 8 := by
    have := congrArg (fun t : ℝ => t / Real.pi) hk'
    field_simp [Real.pi_ne_zero] at this
    linarith
  have h8 : (m : ℝ) = 8 * (k : ℝ) := by linarith
  have hm_int : (m : ℤ) = 8 * k := by exact_mod_cast h8
  have hk_nonneg : 0 ≤ k := by
    by_contra hneg
    have hneg' : k < 0 := not_le.mp hneg
    have : (8 : ℝ) * (k : ℝ) < 0 := by
      exact_mod_cast (show (8 : ℤ) * k < 0 by nlinarith)
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
    linarith
  have hk_nat : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have hm_nat : m = 8 * k.toNat := by
    have : (m : ℤ) = 8 * (k.toNat : ℤ) := by simpa [hk_nat] using hm_int
    exact_mod_cast this
  exact hm ⟨k.toNat, hm_nat⟩

/-- The central charge (`c = 3k/(k+2)`) of `SU(2)_k`. -/
noncomputable def su2C (k : ℕ) : ℝ := 3 * (k : ℝ) / ((k : ℝ) + 2)

lemma su2C_pos_and_lt_three (k : ℕ) (hk : 1 ≤ k) :
    0 < su2C k ∧ su2C k < 3 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hden : 0 < (k : ℝ) + 2 := by positivity
  constructor
  · unfold su2C
    positivity
  · unfold su2C
    rw [div_lt_iff₀ hden]
    nlinarith

/-- The `SU(2)_k` Gauss sum `e^{2πi c/8}` is not real for `k ≥ 1`. -/
theorem su2_gauss_not_real (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∃ r : ℝ, cexpR (su2C k / 8) = (r : ℂ) := by
  apply cexpR_not_real_of_pos_lt_half
  · have h := (su2C_pos_and_lt_three k hk).1
    linarith
  · have h := (su2C_pos_and_lt_three k hk).2
    linarith

end ChiralGauss

end Paper1F
