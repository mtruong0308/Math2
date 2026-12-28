/-
  ==============================================================================
  B05-04, Theorem 6: index rigidity under odd deformations
  ==============================================================================

  Paper (results/funnel_tier1/NEW_THEOREMS.tex, B05-04 section):

  Theorem 6 (index rigidity under odd deformations).  For every s > 0 and every real
  smooth odd f, with
      Q_{1,s,f} := D_s + M_f,   Q_{2,s,f} := i R Q_{1,s,f},   H_{s,f} := Q_{1,s,f}²,
  one has
      {Q_{a,s,f}, Q_{b,s,f}} = 2 δ_{ab} H_{s,f},   {Q_{a,s,f}, R} = 0,   [Q_{a,s,f}, H_{s,f}] = 0,
  and
      Tr(R e^{-β H_{s,f}}) = 1   for all β > 0.
  Thus dim ker(Q_{1,s,f}|_{H_even}) − dim ker(Q_{1,s,f}|_{H_odd}) = 1.

  ------------------------------------------------------------------------------
  WHAT IS FORMALIZED HERE (see report.md for the full status):

  Part A (ABSTRACT FORM): the algebra of Theorem 6.  For ANY complex vector space V
  and any linear maps R, Q₁ on V with R² = 1 and R Q₁ = − Q₁ R (i.e. R Q₁ R = −Q₁,
  which is what an "odd" operator satisfies), the operators
      Q₂ := i R Q₁,      H := Q₁²,      Qc := (1 − R) Q₁ / √2
  satisfy {Q₁,Q₁} = 2H = {Q₂,Q₂}, {Q₁,Q₂} = 0, R Q₂ = − Q₂ R, [Q₁,H] = [Q₂,H] = 0 and
  Qc² = 0.  No analytic input.

  Part B (FINITE-DIMENSIONAL FORM): the index-rigidity clause.  For a finite-dimensional
  complex inner product space E, a self-adjoint involution R and a self-adjoint Q with
  R Q R = −Q, the graded kernel dimension
      dim(ker Q ∩ ker(R − 1)) − dim(ker Q ∩ ker(R + 1))
  equals dim ker(R − 1) − dim ker(R + 1) and is therefore independent of Q.  This is
  the finite-dimensional mechanism behind the deformation invariance of the Witten
  index (the continuum limit and the trace-class/heat-kernel continuity of the paper's
  proof are NOT formalized).

  The truncated-circle instantiation (modes |n| ≤ K) is in Part C:
  with E = ℂ^{2K+1}, R the reflection n ↦ −n, D the diagonal Dirac operator and
  F ANY self-adjoint odd operator, dim ker(R−1) = K+1, dim ker(R+1) = K, so the graded
  index of Q = D + F equals 1 for every odd self-adjoint deformation F.  This proves
  the truncated special case of the "Thus dim ker(...) = 1" clause.
  ==============================================================================
-/

import Mathlib

set_option maxHeartbeats 800000

noncomputable section

namespace B0504

open scoped BigOperators

/-! ## Part A: the algebra of an odd deformation (abstract form) -/

section AbstractAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma apply_odd {R Q : Module.End ℂ V} (hRQ : R * Q = -(Q * R)) (v : V) :
    R (Q v) = - Q (R v) := by
  have h := congrArg (fun L : Module.End ℂ V => L v) hRQ
  simpa using h

lemma apply_odd' {R Q : Module.End ℂ V} (hRQ : R * Q = -(Q * R)) (v : V) :
    Q (R v) = - R (Q v) := by
  have h := apply_odd hRQ v
  rw [h, neg_neg]

lemma apply_involution {R : Module.End ℂ V} (hR : R * R = 1) (v : V) : R (R v) = v := by
  have h := congrArg (fun L : Module.End ℂ V => L v) hR
  simpa using h

/-- `Q₂² = Q₁²` for `Q₂ = i R Q₁`. -/
theorem thm6_Q2_sq (R Q1 : Module.End ℂ V) (hR : R * R = 1)
    (hRQ : R * Q1 = -(Q1 * R)) :
    (Complex.I • (R * Q1)) * (Complex.I • (R * Q1)) = Q1 * Q1 := by
  ext v
  simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul]
  rw [apply_odd hRQ]
  rw [apply_involution hR]
  rw [smul_smul, Complex.I_mul_I]
  simp only [neg_smul, one_smul, neg_neg]

/-- `{Q₁, Q₂} = 0` for `Q₂ = i R Q₁` and `R Q₁ = - Q₁ R`. -/
theorem thm6_anticommutator (R Q1 : Module.End ℂ V) (_hR : R * R = 1)
    (hRQ : R * Q1 = -(Q1 * R)) :
    Q1 * (Complex.I • (R * Q1)) + (Complex.I • (R * Q1)) * Q1 = 0 := by
  ext v
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, map_smul,
    LinearMap.zero_apply]
  rw [apply_odd' hRQ, smul_neg, neg_add_cancel]

/-- `R Q₂ = - Q₂ R` for `Q₂ = i R Q₁`. -/
theorem thm6_odd_Q2 (R Q1 : Module.End ℂ V) (hR : R * R = 1)
    (hRQ : R * Q1 = -(Q1 * R)) :
    R * (Complex.I • (R * Q1)) = -((Complex.I • (R * Q1)) * R) := by
  ext v
  simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.smul_apply, map_smul]
  rw [apply_involution hR, apply_odd hRQ, apply_involution hR]
  rw [smul_neg, neg_neg]

/-- `[Q₁, Q₁²] = 0`. -/
theorem thm6_comm_Q1 (Q1 : Module.End ℂ V) : Q1 * (Q1 * Q1) = (Q1 * Q1) * Q1 := by
  rw [mul_assoc]

/-- `[Q₂, Q₁²] = 0` for `Q₂ = i R Q₁`. -/
theorem thm6_comm_Q2 (R Q1 : Module.End ℂ V) (_hR : R * R = 1)
    (hRQ : R * Q1 = -(Q1 * R)) :
    (Complex.I • (R * Q1)) * (Q1 * Q1) = (Q1 * Q1) * (Complex.I • (R * Q1)) := by
  ext v
  simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul]
  congr 1
  rw [show Q1 (R (Q1 v)) = - R (Q1 (Q1 v)) from apply_odd' hRQ (Q1 v), map_neg,
    show Q1 (R (Q1 (Q1 v))) = - R (Q1 (Q1 (Q1 v))) from apply_odd' hRQ (Q1 (Q1 v)), neg_neg]

/-- The complex supercharge `Qc = (1 - R) Q₁ / √2` squares to zero. -/
theorem thm6_complex_supercharge (R Q1 : Module.End ℂ V) (hR : R * R = 1)
    (hRQ : R * Q1 = -(Q1 * R)) :
    ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ((1 - R) * Q1)) *
      ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ((1 - R) * Q1)) = 0 := by
  have h1 : Q1 * (1 - R) = (1 + R) * Q1 := by
    have hQR : Q1 * R = -(R * Q1) := by rw [hRQ, neg_neg]
    rw [mul_sub, mul_one, hQR, sub_neg_eq_add, add_mul, one_mul]
  have h2 : (1 - R) * (1 + R) = 0 := by
    rw [mul_add, mul_one, sub_mul, one_mul, hR]
    abel
  have h3 : ((1 - R) * Q1) * ((1 - R) * Q1) = 0 := by
    calc ((1 - R) * Q1) * ((1 - R) * Q1)
        = (1 - R) * (Q1 * (1 - R)) * Q1 := by
          simp [mul_assoc]
      _ = (1 - R) * ((1 + R) * Q1) * Q1 := by rw [h1]
      _ = ((1 - R) * (1 + R)) * (Q1 * Q1) := by
          simp [mul_assoc]
      _ = 0 := by rw [h2, zero_mul]
  rw [smul_mul_smul, h3, smul_zero]

/-- Theorem 6, algebra part (abstract form), bundled. -/
theorem thm6_algebra (R Q1 : Module.End ℂ V) (hR : R * R = 1)
    (hRQ : R * Q1 = -(Q1 * R)) :
    let Q2 : Module.End ℂ V := Complex.I • (R * Q1)
    let H : Module.End ℂ V := Q1 * Q1
    (Q1 * Q1 + Q1 * Q1 = H + H) ∧ (Q2 * Q2 = H) ∧
    (Q1 * Q2 + Q2 * Q1 = 0) ∧ (R * Q2 = -(Q2 * R)) ∧
    (Q1 * H = H * Q1) ∧ (Q2 * H = H * Q2) := by
  intro Q2 H
  refine ⟨by rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact thm6_Q2_sq R Q1 hR hRQ
  · exact thm6_anticommutator R Q1 hR hRQ
  · exact thm6_odd_Q2 R Q1 hR hRQ
  · exact thm6_comm_Q1 Q1
  · exact thm6_comm_Q2 R Q1 hR hRQ

end AbstractAlgebra

/-! ## Part B: finite-dimensional graded-index rigidity -/

section IndexRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- For a self-adjoint involution `R` and a self-adjoint `Q` with `R Q R = -Q`, the
graded kernel dimension equals `dim ker(R − 1) − dim ker(R + 1)`, independently of `Q`. -/
theorem finrank_graded_kernel_rigidity (R Q : Module.End ℂ E)
    (_hR2 : R * R = 1) (hQsym : Q.IsSymmetric)
    (hRQ : R * Q = -(Q * R)) :
    Module.finrank ℂ ↥(LinearMap.ker Q ⊓ LinearMap.ker (R - 1))
        + Module.finrank ℂ ↥(LinearMap.ker (R + 1))
      = Module.finrank ℂ ↥(LinearMap.ker Q ⊓ LinearMap.ker (R + 1))
        + Module.finrank ℂ ↥(LinearMap.ker (R - 1)) := by
  have hRQ' : ∀ x : E, R (Q x) = - Q (R x) := by
    intro x
    have h := congrArg (fun L : Module.End ℂ E => L x) hRQ
    simpa using h
  set Vp : Submodule ℂ E := LinearMap.ker (R - 1) with hVp
  set Vm : Submodule ℂ E := LinearMap.ker (R + 1) with hVm
  have mem_p : ∀ x : E, x ∈ Vp ↔ R x = x := by
    intro x
    rw [hVp, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply]
    exact sub_eq_zero
  have mem_m : ∀ x : E, x ∈ Vm ↔ R x = -x := by
    intro x
    rw [hVm, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply]
    exact eq_neg_iff_add_eq_zero.symm
  have hQp : ∀ x ∈ Vp, Q x ∈ Vm := by
    intro x hx
    rw [mem_m]
    rw [hRQ' x, (mem_p x).mp hx]
  have hQm : ∀ x ∈ Vm, Q x ∈ Vp := by
    intro x hx
    rw [mem_p]
    rw [hRQ' x, (mem_m x).mp hx, map_neg, neg_neg]
  set A : Vp →ₗ[ℂ] E := Q.comp Vp.subtype with hA
  have hAker : A.ker.map Vp.subtype = LinearMap.ker Q ⊓ Vp := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [LinearMap.mem_ker] at hx
      rw [Submodule.mem_inf]
      refine ⟨?_, x.2⟩
      rw [LinearMap.mem_ker]
      rw [← hx]
      rfl
    · intro hy
      rw [Submodule.mem_inf] at hy
      refine ⟨⟨y, hy.2⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      show Q y = 0
      exact (LinearMap.mem_ker).mp hy.1
  have hfinA : Module.finrank ℂ ↥(LinearMap.ker Q ⊓ Vp) + Module.finrank ℂ A.range
      = Module.finrank ℂ Vp := by
    have h1 : Module.finrank ℂ ↥(LinearMap.ker Q ⊓ Vp) = Module.finrank ℂ A.ker := by
      rw [← hAker, Submodule.finrank_map_subtype_eq]
    rw [h1, add_comm]
    exact LinearMap.finrank_range_add_finrank_ker A
  have hArange_le : A.range ≤ Vm := by
    rintro y ⟨x, rfl⟩
    exact hQp (x : E) x.2
  set W' : Submodule ℂ Vm := A.range.comap Vm.subtype with hW'
  have hW'fin : Module.finrank ℂ W' = Module.finrank ℂ A.range := by
    have hmap : W'.map Vm.subtype = A.range := by
      rw [hW']
      ext y
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨z, hz⟩, hz', rfl⟩; exact hz'
      · intro hy
        exact ⟨⟨y, hArange_le hy⟩, hy, rfl⟩
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have horth : (W'ᗮ).map Vm.subtype = LinearMap.ker Q ⊓ Vm := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨z, hz⟩, hzorth, rfl⟩
      rw [Submodule.mem_inf]
      refine ⟨?_, hz⟩
      rw [LinearMap.mem_ker]
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      have hQz : Q z ∈ Vp := hQm z hz
      have hwmem : (⟨Q (Q z), hQp (Q z) hQz⟩ : Vm) ∈ W' := by
        rw [hW', Submodule.mem_comap]
        exact ⟨⟨Q z, hQz⟩, rfl⟩
      have h := hzorth ⟨Q (Q z), hQp (Q z) hQz⟩ hwmem
      rw [Submodule.coe_inner] at h
      rwa [hQsym (Q z) z] at h
    · intro hy
      rw [Submodule.mem_inf] at hy
      obtain ⟨hyker, hym⟩ := hy
      refine ⟨⟨y, hym⟩, ?_, rfl⟩
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hwrange : (w : E) ∈ A.range := by
        have h := hw
        rw [hW'] at h
        exact h
      obtain ⟨x, hx⟩ := hwrange
      rw [Submodule.coe_inner]
      have hx' : Q (x : E) = (w : E) := hx
      rw [← hx', hQsym]
      rw [LinearMap.mem_ker.mp hyker, inner_zero_right]
  have hfinM : Module.finrank ℂ ↥(LinearMap.ker Q ⊓ Vm) + Module.finrank ℂ A.range
      = Module.finrank ℂ Vm := by
    have h1 : Module.finrank ℂ ↥(LinearMap.ker Q ⊓ Vm) = Module.finrank ℂ ↥(W'ᗮ) := by
      rw [← horth, Submodule.finrank_map_subtype_eq]
    rw [h1, ← hW'fin]
    rw [add_comm]
    exact Submodule.finrank_add_finrank_orthogonal W'
  omega

end IndexRigidity

/-! ## Part C: the truncated circle model (modes |n| ≤ K) -/

section TruncatedCircle

/-- The mode attached to the index `i` of `Fin (2K+1)`: `n = i - K ∈ [-K, K]`. -/
def mode (K : ℕ) (i : Fin (2*K+1)) : ℤ := ((i : ℕ) : ℤ) - K

@[simp] lemma mode_apply (K : ℕ) (i : Fin (2*K+1)) : mode K i = ((i : ℕ) : ℤ) - K := rfl

def revF (K : ℕ) (i : Fin (2*K+1)) : Fin (2*K+1) :=
  ⟨2*K - (i : ℕ), by have := i.isLt; omega⟩

@[simp] lemma revF_val (K : ℕ) (i : Fin (2*K+1)) : (revF K i : ℕ) = 2*K - (i : ℕ) := rfl

lemma revF_revF (K : ℕ) (i : Fin (2*K+1)) : revF K (revF K i) = i := by
  apply Fin.ext
  simp only [revF_val]
  omega

lemma mode_revF (K : ℕ) (i : Fin (2*K+1)) : mode K (revF K i) = - mode K i := by
  simp only [mode_apply, revF_val]
  omega

def revEquiv (K : ℕ) : Equiv.Perm (Fin (2*K+1)) where
  toFun := revF K
  invFun := revF K
  left_inv := revF_revF K
  right_inv := revF_revF K

def Rop (K : ℕ) : Module.End ℂ (EuclideanSpace ℂ (Fin (2*K+1))) where
  toFun f := WithLp.toLp 2 (fun i => f.ofLp (revF K i))
  map_add' f g := by
    ext i; simp
  map_smul' a f := by
    ext i; simp

@[simp] lemma Rop_ofLp (K : ℕ) (f : EuclideanSpace ℂ (Fin (2*K+1))) (i : Fin (2*K+1)) :
    (Rop K f).ofLp i = f.ofLp (revF K i) := rfl

lemma Rop_mul_Rop (K : ℕ) : Rop K * Rop K = 1 := by
  ext f i
  simp only [Module.End.mul_apply, Rop_ofLp, revF_revF, Module.End.one_apply]

lemma Rop_symm (K : ℕ) : (Rop K).IsSymmetric := by
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i, y.ofLp i * star ((Rop K x).ofLp i)) = (∑ i, (Rop K y).ofLp i * star (x.ofLp i))
  have h := Equiv.sum_comp (revEquiv K) (fun j => y.ofLp j * star (x.ofLp (revF K j)))
  simp only [revEquiv, Equiv.coe_fn_mk, revF_revF] at h
  simp only [Rop_ofLp]
  exact h.symm


/-! ### Diagonal operators -/

def diagOp {N : ℕ} (c : Fin N → ℂ) : Module.End ℂ (EuclideanSpace ℂ (Fin N)) where
  toFun f := WithLp.toLp 2 (fun i => c i * f.ofLp i)
  map_add' f g := by ext i; simp [mul_add]
  map_smul' a f := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] lemma diagOp_ofLp {N : ℕ} (c : Fin N → ℂ) (f : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (diagOp c f).ofLp i = c i * f.ofLp i := rfl

lemma star_ofReal' (r : ℝ) : star ((r : ℂ)) = (r : ℂ) := by simp

lemma diagOp_symm {N : ℕ} {c : Fin N → ℂ} (hc : ∀ i, star (c i) = c i) :
    (diagOp c).IsSymmetric := by
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i, y.ofLp i * star ((diagOp c x).ofLp i))
      = (∑ i, (diagOp c y).ofLp i * star (x.ofLp i))
  apply Finset.sum_congr rfl
  intro i _
  rw [diagOp_ofLp, diagOp_ofLp, star_mul, hc i]
  ring

lemma isSymmetric_add {N : ℕ} {T S : Module.End ℂ (EuclideanSpace ℂ (Fin N))}
    (hT : T.IsSymmetric) (hS : S.IsSymmetric) : (T + S).IsSymmetric := by
  intro x y
  have h1 : (T + S) x = T x + S x := rfl
  have h2 : (T + S) y = T y + S y := rfl
  rw [h1, h2, inner_add_left, inner_add_right, hT x y, hS x y]

/-- Real sign of an integer. -/
def sgnZ (n : ℤ) : ℝ := if n < 0 then -1 else if n = 0 then 0 else 1

lemma sgnZ_neg_eq (n : ℤ) : sgnZ (-n) = - sgnZ n := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · have h' : 0 < -n := by omega
    unfold sgnZ
    rw [if_pos h, if_neg (by omega : ¬ -n < 0), if_neg (by omega : ¬ -n = 0)]
    ring
  · simp [sgnZ]
  · have h' : -n < 0 := by omega
    unfold sgnZ
    rw [if_neg (by omega : ¬ n < 0), if_neg (by omega : ¬ n = 0), if_pos h']

def absPow (s : ℝ) (n : ℤ) : ℝ := |(n : ℝ)| ^ s

lemma absPow_neg (s : ℝ) (n : ℤ) : absPow s (-n) = absPow s n := by
  unfold absPow; simp

def diracSymbol (s : ℝ) (n : ℤ) : ℝ := sgnZ n * absPow s n

lemma diracSymbol_neg (s : ℝ) (n : ℤ) : diracSymbol s (-n) = - diracSymbol s n := by
  unfold diracSymbol
  rw [sgnZ_neg_eq, absPow_neg]; ring

/-- The truncated Dirac operator: diagonal with symbol `sgn(n)|n|^s`, `|n| ≤ K`. -/
def Dtr (K : ℕ) (s : ℝ) : Module.End ℂ (EuclideanSpace ℂ (Fin (2*K+1))) :=
  diagOp (fun i => ((diracSymbol s (mode K i) : ℝ) : ℂ))

lemma Dtr_symm (K : ℕ) (s : ℝ) : (Dtr K s).IsSymmetric := by
  apply diagOp_symm
  intro i
  simp

lemma Rop_mul_Dtr (K : ℕ) (s : ℝ) : Rop K * Dtr K s = -(Dtr K s * Rop K) := by
  ext f i
  show (Rop K (Dtr K s f)).ofLp i = -((Dtr K s (Rop K f)).ofLp i)
  simp only [Rop_ofLp, Dtr, diagOp_ofLp]
  have h : diracSymbol s (mode K (revF K i)) = - diracSymbol s (mode K i) := by
    rw [mode_revF, diracSymbol_neg]
  have hcast : ((diracSymbol s (mode K (revF K i)) : ℝ) : ℂ)
      = - ((diracSymbol s (mode K i) : ℝ) : ℂ) := by
    rw [h]; simp
  rw [hcast]
  ring


/-! ### The `R`-symmetric part: dimension K+1 -/

lemma mode_bound (K : ℕ) (i : Fin (2*K+1)) : -(K : ℤ) ≤ mode K i ∧ mode K i ≤ K := by
  have := i.isLt
  simp only [mode_apply]
  omega

lemma natAbs_mode_lt (K : ℕ) (i : Fin (2*K+1)) : Int.natAbs (mode K i) < K + 1 := by
  have h := mode_bound K i
  omega

lemma natAbs_eq_of_nonneg' {m : ℤ} (h : 0 ≤ m) : (Int.natAbs m : ℤ) = m :=
  Int.natAbs_of_nonneg h

lemma natAbs_eq_of_neg' {m : ℤ} (h : m < 0) : (Int.natAbs m : ℤ) = -m := by
  rw [← Int.natAbs_neg m]
  exact Int.natAbs_of_nonneg (by omega)

/-- Extend `v : Fin (K+1) → ℂ` to an `R`-symmetric function on the modes `|n| ≤ K`. -/
def symExt (K : ℕ) (v : Fin (K+1) → ℂ) : EuclideanSpace ℂ (Fin (2*K+1)) :=
  WithLp.toLp 2 (fun i => v ⟨Int.natAbs (mode K i), natAbs_mode_lt K i⟩)

lemma symExt_ofLp (K : ℕ) (v : Fin (K+1) → ℂ) (i : Fin (2*K+1)) :
    (symExt K v).ofLp i = v ⟨Int.natAbs (mode K i), natAbs_mode_lt K i⟩ := rfl

lemma symExt_mem (K : ℕ) (v : Fin (K+1) → ℂ) :
    symExt K v ∈ LinearMap.ker (Rop K - 1) := by
  rw [LinearMap.mem_ker]
  have h : Rop K (symExt K v) = symExt K v := by
    ext i
    simp only [Rop_ofLp, symExt_ofLp]
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk]
    rw [mode_revF]
    omega
  rw [LinearMap.sub_apply, h, Module.End.one_apply, sub_self]

def symRestr (K : ℕ) : ↥(LinearMap.ker (Rop K - 1)) →ₗ[ℂ] (Fin (K+1) → ℂ) where
  toFun f j := f.1.ofLp ⟨K + (j : ℕ), by have := j.isLt; omega⟩
  map_add' f g := by funext j; simp
  map_smul' a f := by funext j; simp

@[simp] lemma symRestr_apply (K : ℕ) (f : ↥(LinearMap.ker (Rop K - 1))) (j : Fin (K+1)) :
    symRestr K f j = f.1.ofLp ⟨K + (j : ℕ), by have := j.isLt; omega⟩ := rfl

lemma symRestr_symExt (K : ℕ) (v : Fin (K+1) → ℂ) :
    symRestr K (⟨symExt K v, symExt_mem K v⟩) = v := by
  funext j
  rw [symRestr_apply, symExt_ofLp]
  congr 1
  apply Fin.ext
  simp only [Fin.val_mk, mode_apply]
  have := j.isLt
  omega

lemma symExt_symRestr (K : ℕ) (f : ↥(LinearMap.ker (Rop K - 1))) :
    symExt K (symRestr K f) = f.1 := by
  have hf : Rop K f.1 = f.1 := by
    have h := f.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h
    exact h
  ext i
  rw [symExt_ofLp]
  have key : f.1.ofLp ⟨K + Int.natAbs (mode K i), by have := natAbs_mode_lt K i; omega⟩
      = f.1.ofLp i := by
    rcases lt_trichotomy (mode K i) 0 with h | h | h
    · have hidx : (⟨K + Int.natAbs (mode K i), by have := natAbs_mode_lt K i; omega⟩ :
            Fin (2*K+1)) = revF K i := by
        apply Fin.ext
        simp only [Fin.val_mk, revF_val]
        have hm : (Int.natAbs (mode K i) : ℤ) = - mode K i := natAbs_eq_of_neg' h
        have hi := i.isLt
        simp only [mode_apply] at hm hi ⊢
        omega
      rw [hidx]
      have := congrArg (fun z : EuclideanSpace ℂ (Fin (2*K+1)) => z.ofLp i) hf
      simpa [Rop_ofLp] using this
    · have hi : (i : ℕ) = K := by
        simp only [mode_apply] at h
        omega
      have h0 : Int.natAbs (mode K i) = 0 := by rw [h]; rfl
      have hidx : (⟨K + Int.natAbs (mode K i), by have := natAbs_mode_lt K i; omega⟩ :
            Fin (2*K+1)) = i := by
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
      rw [hidx]
    · have hidx : (⟨K + Int.natAbs (mode K i), by have := natAbs_mode_lt K i; omega⟩ :
            Fin (2*K+1)) = i := by
        apply Fin.ext
        have hm : (Int.natAbs (mode K i) : ℤ) = mode K i := natAbs_eq_of_nonneg' (le_of_lt h)
        have hh := h
        simp only [mode] at hh hm ⊢
        omega
      rw [hidx]
  exact key


lemma symEquiv_finrank (K : ℕ) : Module.finrank ℂ ↥(LinearMap.ker (Rop K - 1)) = K + 1 := by
  have hinj : Function.Injective (symRestr K) := by
    intro f g h
    apply Subtype.ext
    rw [← symExt_symRestr K f, ← symExt_symRestr K g, h]
  have hsurj : Function.Surjective (symRestr K) := by
    intro v
    exact ⟨⟨symExt K v, symExt_mem K v⟩, symRestr_symExt K v⟩
  have e := LinearEquiv.ofBijective (symRestr K) ⟨hinj, hsurj⟩
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-! ### The `R`-antisymmetric part: dimension K -/

lemma anti_index_lt (K : ℕ) (i : Fin (2*K+1)) (h : mode K i ≠ 0) :
    Int.natAbs (mode K i) - 1 < K := by
  have hb := mode_bound K i
  have h1 : 1 ≤ Int.natAbs (mode K i) := by omega
  have h2 : Int.natAbs (mode K i) ≤ K := by omega
  omega

/-- Extend `v : Fin K → ℂ` to an `R`-antisymmetric function on the modes `|n| ≤ K`. -/
def antiExt (K : ℕ) (v : Fin K → ℂ) : EuclideanSpace ℂ (Fin (2*K+1)) :=
  WithLp.toLp 2 (fun i => if h : mode K i = 0 then 0
    else (if 0 < mode K i then (1:ℂ) else -1) *
      v ⟨Int.natAbs (mode K i) - 1, anti_index_lt K i h⟩)

lemma antiExt_ofLp (K : ℕ) (v : Fin K → ℂ) (i : Fin (2*K+1)) :
    (antiExt K v).ofLp i = if h : mode K i = 0 then 0
      else (if 0 < mode K i then (1:ℂ) else -1) *
        v ⟨Int.natAbs (mode K i) - 1, anti_index_lt K i h⟩ := rfl

lemma antiExt_mem (K : ℕ) (v : Fin K → ℂ) :
    antiExt K v ∈ LinearMap.ker (Rop K + 1) := by
  rw [LinearMap.mem_ker]
  have h : Rop K (antiExt K v) = - antiExt K v := by
    ext i
    rw [Rop_ofLp]
    simp only [WithLp.ofLp_neg, Pi.neg_apply, antiExt_ofLp]
    by_cases h0 : mode K i = 0
    · have hrev0 : mode K (revF K i) = 0 := by rw [mode_revF, h0, neg_zero]
      rw [dif_pos hrev0, dif_pos h0]
      exact neg_zero.symm
    · have hrevne : mode K (revF K i) ≠ 0 := by rw [mode_revF]; omega
      rw [dif_neg hrevne, dif_neg h0]
      have hfin : (⟨Int.natAbs (mode K (revF K i)) - 1, anti_index_lt K (revF K i) hrevne⟩ : Fin K)
          = ⟨Int.natAbs (mode K i) - 1, anti_index_lt K i h0⟩ := by
        apply Fin.ext
        simp only [Fin.val_mk]
        rw [mode_revF, Int.natAbs_neg]
      have hsign : (if (0:ℤ) < mode K (revF K i) then (1:ℂ) else -1)
          = -(if (0:ℤ) < mode K i then (1:ℂ) else -1) := by
        rw [mode_revF]
        rcases lt_or_gt_of_ne h0 with hm | hm
        · rw [if_pos (by omega : (0:ℤ) < - mode K i), if_neg (by omega : ¬ (0:ℤ) < mode K i)]
          norm_num
        · rw [if_neg (by omega : ¬ (0:ℤ) < - mode K i), if_pos hm]
      rw [hfin, hsign]
      ring
  rw [LinearMap.add_apply, Module.End.one_apply, h]
  exact neg_add_cancel _

def antiRestr (K : ℕ) : ↥(LinearMap.ker (Rop K + 1)) →ₗ[ℂ] (Fin K → ℂ) where
  toFun f j := f.1.ofLp ⟨K + 1 + (j : ℕ), by have := j.isLt; omega⟩
  map_add' f g := by funext j; simp
  map_smul' a f := by funext j; simp

@[simp] lemma antiRestr_apply (K : ℕ) (f : ↥(LinearMap.ker (Rop K + 1))) (j : Fin K) :
    antiRestr K f j = f.1.ofLp ⟨K + 1 + (j : ℕ), by have := j.isLt; omega⟩ := rfl

lemma antiRestr_antiExt (K : ℕ) (v : Fin K → ℂ) :
    antiRestr K (⟨antiExt K v, antiExt_mem K v⟩) = v := by
  funext j
  rw [antiRestr_apply, antiExt_ofLp]
  have hmode : mode K ⟨K + 1 + (j : ℕ), by have := j.isLt; omega⟩ = (j : ℤ) + 1 := by
    simp only [mode_apply]; have := j.isLt; omega
  have h0 : mode K ⟨K + 1 + (j : ℕ), by have := j.isLt; omega⟩ ≠ 0 := by omega
  have hpos : (0:ℤ) < mode K ⟨K + 1 + (j : ℕ), by have := j.isLt; omega⟩ := by omega
  rw [dif_neg h0, if_pos hpos]
  have hfin : (⟨Int.natAbs (mode K ⟨K + 1 + (j : ℕ), by have := j.isLt; omega⟩) - 1,
        anti_index_lt K _ h0⟩ : Fin K) = j := by
    apply Fin.ext
    simp only [Fin.val_mk]
    have h2 : (Int.natAbs (mode K ⟨K + 1 + (j : ℕ), by have := j.isLt; omega⟩) : ℤ)
        = (j : ℤ) + 1 := by
      rw [natAbs_eq_of_nonneg' (le_of_lt hpos), hmode]
    omega
  rw [hfin]
  simp

lemma antiExt_antiRestr (K : ℕ) (f : ↥(LinearMap.ker (Rop K + 1))) :
    antiExt K (antiRestr K f) = f.1 := by
  have hf : Rop K f.1 = - f.1 := by
    have h := f.2
    rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, add_eq_zero_iff_eq_neg] at h
    exact h
  ext i
  rw [antiExt_ofLp]
  rcases lt_trichotomy (mode K i) 0 with hm | hm | hm
  · -- mode i < 0
    have h0 : mode K i ≠ 0 := by omega
    rw [dif_neg h0, if_neg (by omega : ¬ (0:ℤ) < mode K i)]
    have hidx : (⟨K + 1 + (Int.natAbs (mode K i) - 1), by
        have := anti_index_lt K i h0; omega⟩ : Fin (2*K+1)) = revF K i := by
      apply Fin.ext
      simp only [Fin.val_mk, revF_val]
      have hna : (Int.natAbs (mode K i) : ℤ) = - mode K i := natAbs_eq_of_neg' hm
      have hge : (1:ℤ) ≤ Int.natAbs (mode K i) := by omega
      have hmode : mode K i = ((i : ℕ) : ℤ) - K := rfl
      have hi := i.isLt
      omega
    have hval : (antiRestr K f) ⟨Int.natAbs (mode K i) - 1, anti_index_lt K i h0⟩
        = f.1.ofLp (revF K i) := by
      rw [antiRestr_apply, hidx]
    rw [hval]
    have hneg := congrArg (fun z : EuclideanSpace ℂ (Fin (2*K+1)) => z.ofLp i) hf
    simp only [Rop_ofLp, WithLp.ofLp_neg, Pi.neg_apply] at hneg
    rw [hneg]
    ring
  · -- mode i = 0
    rw [dif_pos hm]
    have hi : (i : ℕ) = K := by
      simp only [mode_apply] at hm; omega
    have hfix : revF K i = i := by
      apply Fin.ext
      simp only [revF_val, hi]
      omega
    have hneg := congrArg (fun z : EuclideanSpace ℂ (Fin (2*K+1)) => z.ofLp i) hf
    simp only [Rop_ofLp, WithLp.ofLp_neg, Pi.neg_apply, hfix] at hneg
    have h2 : f.1.ofLp i + f.1.ofLp i = 0 := by
      nth_rewrite 1 [hneg]
      ring
    have h3 : (2:ℂ) * f.1.ofLp i = 0 := by rw [two_mul]; exact h2
    have hz : f.1.ofLp i = 0 := by
      rcases mul_eq_zero.mp h3 with h' | h'
      · exact absurd h' two_ne_zero
      · exact h'
    rw [hz]
  · -- mode i > 0
    have h0 : mode K i ≠ 0 := by omega
    rw [dif_neg h0, if_pos hm]
    have hidx : (⟨K + 1 + (Int.natAbs (mode K i) - 1), by
        have := anti_index_lt K i h0; omega⟩ : Fin (2*K+1)) = i := by
      apply Fin.ext
      simp only [Fin.val_mk]
      have hna : (Int.natAbs (mode K i) : ℤ) = mode K i := natAbs_eq_of_nonneg' (le_of_lt hm)
      have hi := i.isLt
      have hh := hm
      simp only [mode] at hh hna ⊢
      omega
    have hval : (antiRestr K f) ⟨Int.natAbs (mode K i) - 1, anti_index_lt K i h0⟩
        = f.1.ofLp i := by
      rw [antiRestr_apply, hidx]
    rw [hval]
    simp

lemma antiEquiv_finrank (K : ℕ) : Module.finrank ℂ ↥(LinearMap.ker (Rop K + 1)) = K := by
  have hinj : Function.Injective (antiRestr K) := by
    intro f g h
    apply Subtype.ext
    rw [← antiExt_antiRestr K f, ← antiExt_antiRestr K g, h]
  have hsurj : Function.Surjective (antiRestr K) := by
    intro v
    exact ⟨⟨antiExt K v, antiExt_mem K v⟩, antiRestr_antiExt K v⟩
  have e := LinearEquiv.ofBijective (antiRestr K) ⟨hinj, hsurj⟩
  rw [e.finrank_eq, Module.finrank_fin_fun]



/-- Theorem 6, truncated finite special case: on the `2K+1` Fourier modes `|n| ≤ K`,
for every self-adjoint `F` that is odd for the reflection `R` (the truncated analogue of
`F = M_f` with `f` odd), the self-adjoint operator `Q = D_s + F` has graded index
`dim ker(Q ∩ V_+) − dim ker(Q ∩ V_−) = 1`:  the `+`-graded kernel has dimension one
more than the `−`-graded kernel, for every odd self-adjoint deformation `F`. -/
theorem thm6_truncated_index_one (K : ℕ) (s : ℝ)
    (F : Module.End ℂ (EuclideanSpace ℂ (Fin (2*K+1))))
    (hFsym : F.IsSymmetric)
    (hFR : Rop K * F = -(F * Rop K)) :
    Module.finrank ℂ ↥(LinearMap.ker (Dtr K s + F) ⊓ LinearMap.ker (Rop K - 1))
      = Module.finrank ℂ ↥(LinearMap.ker (Dtr K s + F) ⊓ LinearMap.ker (Rop K + 1)) + 1 := by
  have hQsym : (Dtr K s + F).IsSymmetric := isSymmetric_add (Dtr_symm K s) hFsym
  have hRQ : Rop K * (Dtr K s + F) = -((Dtr K s + F) * Rop K) := by
    rw [mul_add, add_mul, Rop_mul_Dtr, hFR, neg_add]
  have hrig := finrank_graded_kernel_rigidity (Rop K) (Dtr K s + F) (Rop_mul_Rop K) hQsym hRQ
  rw [symEquiv_finrank K, antiEquiv_finrank K] at hrig
  omega

/-- The undeformed truncation (`F = 0`): graded index 1. -/
theorem thm6_truncated_index_one_undeformed (K : ℕ) (s : ℝ) :
    Module.finrank ℂ ↥(LinearMap.ker (Dtr K s) ⊓ LinearMap.ker (Rop K - 1))
      = Module.finrank ℂ ↥(LinearMap.ker (Dtr K s) ⊓ LinearMap.ker (Rop K + 1)) + 1 := by
  have h0sym : (0 : Module.End ℂ (EuclideanSpace ℂ (Fin (2*K+1)))).IsSymmetric := by
    intro x y; simp
  have h0R : Rop K * (0 : Module.End ℂ (EuclideanSpace ℂ (Fin (2*K+1))))
      = -(0 * Rop K) := by simp
  have h := thm6_truncated_index_one K s 0 h0sym h0R
  have hD : (Dtr K s + 0 : Module.End ℂ (EuclideanSpace ℂ (Fin (2*K+1)))) = Dtr K s :=
    add_zero _
  rw [hD] at h
  exact h

/-- A diagonal operator with a Hermitian (real) symbol `c` is symmetric. -/
lemma Rop_mul_diagOp (K : ℕ) (c : Fin (2*K+1) → ℂ) (hc : ∀ i, c (revF K i) = - c i) :
    Rop K * diagOp c = -(diagOp c * Rop K) := by
  ext f i
  show (Rop K (diagOp c f)).ofLp i = -((diagOp c (Rop K f)).ofLp i)
  simp only [Rop_ofLp, diagOp_ofLp]
  rw [hc i]
  ring

/-- Theorem 6, truncated finite special case with a concrete diagonal (Fourier-multiplier)
odd self-adjoint deformation `F = diag(c)`: the graded index of `D_s + diag(c)` is 1
for every real odd symbol `c` (the truncated analogue of `f` odd). -/
theorem thm6_truncated_index_one_diag (K : ℕ) (s : ℝ) (c : Fin (2*K+1) → ℂ)
    (hcsym : ∀ i, star (c i) = c i) (hcodd : ∀ i, c (revF K i) = - c i) :
    Module.finrank ℂ ↥(LinearMap.ker (Dtr K s + diagOp c) ⊓ LinearMap.ker (Rop K - 1))
      = Module.finrank ℂ ↥(LinearMap.ker (Dtr K s + diagOp c) ⊓ LinearMap.ker (Rop K + 1)) + 1 :=
  thm6_truncated_index_one K s (diagOp c) (diagOp_symm hcsym) (Rop_mul_diagOp K c hcodd)

end TruncatedCircle

#print axioms B0504.thm6_algebra
#print axioms B0504.thm6_complex_supercharge
#print axioms B0504.finrank_graded_kernel_rigidity
#print axioms B0504.symEquiv_finrank
#print axioms B0504.antiEquiv_finrank
#print axioms B0504.thm6_truncated_index_one
#print axioms B0504.thm6_truncated_index_one_undeformed
#print axioms B0504.Rop_mul_diagOp
#print axioms B0504.thm6_truncated_index_one_diag

end B0504
