/-
  Paper 1, Theorem 3.1 — Centre factor-swap signatures.

  This file formalises the linear-algebraic content of Theorem 3.1 of
  "Braid Schmidt spectra, centre signatures and anomaly invariants of modular
  tensor categories" (results/papers/paper1-schmidt-centres-signatures.md, §3.2).

  Theorem 3.1 (paper): let C be a UMTC, g ∈ Aut^br(C), and on
  Z(C) = C ⊠ C^rev put σ_g(a,b) = (g⁻¹ b, g a).  Then σ_g is an anti-braided
  involution; for a tuple of σ_g-fixed simples X_i = (a_i, g a_i), with
  V = Hom_{Z(C)}(1, X_1 ⊗ ... ⊗ X_n) and U the induced involution, one has
      dim V = M²,   Tr U = M,   M = dim Hom_C(1, a_1 ⊗ ... ⊗ a_n),
  hence the signature of U is (p, q) = (M(M+1)/2, M(M-1)/2).

  What is formalised here is the complete linear-algebraic argument at the end of
  the proof: if V, W are finite-dimensional complex vector spaces and G : V ≃ W
  is a linear equivalence (with H = G⁻¹), then the operator
      U = (H ⊗ G) ∘ flip : V ⊗ W → V ⊗ W
  is an involution with trace dim V = dim W and with +1 / -1 eigenspace dimensions
  (dim V)(dim V + 1)/2 and (dim V)(dim V - 1)/2.

  The categorical reduction is *not* formalised: Mathlib has braided monoidal
  categories (`CategoryTheory.BraidedCategory`) and the Drinfeld centre
  (`CategoryTheory.Center`), but no UMTC / modular tensor category API, no
  anti-braided functors, and no braided product category for `C ⊠ C^rev`.  The
  categorical inputs used by the linear-algebraic proof are exactly:
    * V ≅ W_a ⊗ W_{ga} (product-category Hom identification),
    * dim W_a = dim W_{ga} = M (g is an equivalence, g(1) ≅ 1),
    * U = (H ⊗ G) ∘ flip with H = G⁻¹ (action of σ_g = (g⁻¹ ⊠ g) ∘ τ).
-/
import Mathlib

open TensorProduct
open scoped TensorProduct

namespace Paper1FactorSwap

noncomputable section

/-! ## The product-form factor-swap operator -/

section FactorSwap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The product-form factor-swap operator `U = (H ⊗ G) ∘ flip` on `V ⊗ W`, where
`G : V ≃ W` and `H = G⁻¹`.  On pure tensors, `U(u ⊗ v) = G⁻¹ v ⊗ G u`. -/
def factorSwapMap (G : V ≃ₗ[ℂ] W) : (V ⊗[ℂ] W) →ₗ[ℂ] (V ⊗[ℂ] W) :=
  (TensorProduct.map G.symm.toLinearMap G.toLinearMap) ∘ₗ (TensorProduct.comm ℂ V W).toLinearMap

@[simp] lemma factorSwapMap_tmul (G : V ≃ₗ[ℂ] W) (u : V) (v : W) :
    factorSwapMap G (u ⊗ₜ[ℂ] v) = G.symm v ⊗ₜ[ℂ] G u := by
  simp [factorSwapMap]

/-- `U` is an involution: `U ∘ U = id`. -/
lemma factorSwapMap_comp_self (G : V ≃ₗ[ℂ] W) :
    (factorSwapMap G).comp (factorSwapMap G) = LinearMap.id := by
  apply TensorProduct.ext'
  intro u v
  simp

/-- The trace identity `Tr((H ⊗ G) ∘ flip) = Tr(H ∘ G)` for linear maps
`G : V → W` and `H : W → V` on finite-dimensional complex vector spaces
(the identity used in the proof of Theorem 3.1). -/
lemma trace_tensorMap_comp_comm [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (G : V →ₗ[ℂ] W) (H : W →ₗ[ℂ] V) :
    LinearMap.trace ℂ (V ⊗[ℂ] W)
        ((TensorProduct.map H G) ∘ₗ (TensorProduct.comm ℂ V W).toLinearMap)
      = LinearMap.trace ℂ V (H.comp G) := by
  classical
  set m := Module.finrank ℂ V
  set n := Module.finrank ℂ W
  let bV : Module.Basis (Fin m) ℂ V := Module.finBasis ℂ V
  let bW : Module.Basis (Fin n) ℂ W := Module.finBasis ℂ W
  let A : Matrix (Fin n) (Fin m) ℂ := LinearMap.toMatrix bV bW G
  let B : Matrix (Fin m) (Fin n) ℂ := LinearMap.toMatrix bW bV H
  have hdiag : ∀ (i : Fin m) (j : Fin n),
      LinearMap.toMatrix (bV.tensorProduct bW) (bV.tensorProduct bW)
          ((TensorProduct.map H G) ∘ₗ (TensorProduct.comm ℂ V W).toLinearMap) (i, j) (i, j)
        = B i j * A j i := by
    intro i j
    rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply]
    have hcomm : (TensorProduct.comm ℂ V W) (bV i ⊗ₜ[ℂ] bW j) = bW j ⊗ₜ[ℂ] bV i := rfl
    have hmap : (TensorProduct.map H G) (bW j ⊗ₜ[ℂ] bV i) = H (bW j) ⊗ₜ[ℂ] G (bV i) := by
      simp
    change (bV.tensorProduct bW).repr ((TensorProduct.map H G)
      ((TensorProduct.comm ℂ V W) (bV i ⊗ₜ[ℂ] bW j))) (i, j) = B i j * A j i
    rw [hcomm, hmap, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
    simp only [A, B, LinearMap.toMatrix_apply]
    exact mul_comm _ _
  rw [LinearMap.trace_eq_matrix_trace ℂ (bV.tensorProduct bW)]
  have htrace : Matrix.trace
      (LinearMap.toMatrix (bV.tensorProduct bW) (bV.tensorProduct bW)
        ((TensorProduct.map H G) ∘ₗ (TensorProduct.comm ℂ V W).toLinearMap))
      = (B * A).trace := by
    rw [Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply]
    calc ∑ x : Fin m × Fin n,
            LinearMap.toMatrix (bV.tensorProduct bW) (bV.tensorProduct bW)
              ((TensorProduct.map H G) ∘ₗ (TensorProduct.comm ℂ V W).toLinearMap) x x
        = ∑ x : Fin m × Fin n, B x.1 x.2 * A x.2 x.1 := by
          exact Finset.sum_congr rfl (fun x _ => hdiag x.1 x.2)
      _ = ∑ i, ∑ j, B i j * A j i := Fintype.sum_prod_type _
      _ = ∑ i, (B * A) i i := by simp only [Matrix.mul_apply]
  rw [htrace]
  rw [← LinearMap.toMatrix_comp bV bW bV H G] at *
  rw [← LinearMap.trace_eq_matrix_trace ℂ bV (H.comp G)]

/-- Trace identity `Tr((H ⊗ G) ∘ flip) = Tr(H G) = dim V` (with `H = G⁻¹`). -/
lemma trace_factorSwapMap [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (G : V ≃ₗ[ℂ] W) :
    LinearMap.trace ℂ (V ⊗[ℂ] W) (factorSwapMap G) = (Module.finrank ℂ V : ℂ) := by
  have h := trace_tensorMap_comp_comm (V := V) (W := W) G.toLinearMap G.symm.toLinearMap
  have hcomp : G.symm.toLinearMap.comp G.toLinearMap = LinearMap.id := by
    ext x; simp
  rw [hcomp, LinearMap.trace_id] at h
  exact h

/-- Dimension of the tensor product: `dim(V ⊗ W) = (dim V)²`. -/
lemma finrank_tensorProduct_eq_sq [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (G : V ≃ₗ[ℂ] W) :
    Module.finrank ℂ (V ⊗[ℂ] W) = (Module.finrank ℂ V) ^ 2 := by
  rw [Module.finrank_tensorProduct, ← G.finrank_eq]
  ring

/-- The `g = id` case: the factor swap on `V ⊗ V` is the commutation (flip) map. -/
lemma factorSwapMap_refl (V : Type*) [AddCommGroup V] [Module ℂ V] :
    factorSwapMap (LinearEquiv.refl ℂ V) = (TensorProduct.comm ℂ V V).toLinearMap := by
  apply TensorProduct.ext'
  intro u v
  simp [factorSwapMap]

end FactorSwap

/-! ## Involutions on finite-dimensional complex vector spaces -/

section Involution

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- For an involution `T` on a complex vector space, `ker (T - 1)` and `ker (T + 1)` are
complementary subspaces. -/
lemma isCompl_ker_sub_one_add_one (T : E →ₗ[ℂ] E) (hT : T.comp T = LinearMap.id) :
    IsCompl (LinearMap.ker (T - LinearMap.id)) (LinearMap.ker (T + LinearMap.id)) := by
  have hTT : ∀ y, T (T y) = y := fun y => by
    have := congrArg (fun f : E →ₗ[ℂ] E => f y) hT
    simpa using this
  constructor
  · rw [disjoint_iff_inf_le]
    intro x hx
    rw [Submodule.mem_inf] at hx
    have h1 : T x = x := by
      have := hx.1
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
      exact this
    have h2 : T x = -x := by
      have := hx.2
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
        add_eq_zero_iff_eq_neg] at this
      exact this
    have hxneg : x = -x := h1.symm.trans h2
    have h2x : (2 : ℂ) • x = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg]
      exact hxneg
    simpa using h2x
  · rw [codisjoint_iff_le_sup]
    intro x _
    rw [Submodule.mem_sup']
    refine ⟨⟨(1/2 : ℂ) • (x + T x), ?_⟩, ⟨(1/2 : ℂ) • (x - T x), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      rw [map_smul, map_add, hTT]
      module
    · rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
      rw [map_smul, map_sub, hTT]
      module
    · module

/-- The trace of an involution `T` is the difference of the dimensions of its `+1` and `-1`
eigenspaces. -/
lemma trace_eq_finrank_ker_sub_one_sub_ker_add_one
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (hT : T.comp T = LinearMap.id) :
    LinearMap.trace ℂ E T =
      ((Module.finrank ℂ (LinearMap.ker (T - LinearMap.id)) : ℂ) -
        (Module.finrank ℂ (LinearMap.ker (T + LinearMap.id)) : ℂ)) := by
  classical
  let p := LinearMap.ker (T - LinearMap.id)
  let q := LinearMap.ker (T + LinearMap.id)
  have hcompl : IsCompl p q := isCompl_ker_sub_one_add_one T hT
  let e : (p × q) ≃ₗ[ℂ] E := Submodule.prodEquivOfIsCompl p q hcompl
  have hTx : ∀ x : p, T (x : E) = (x : E) := by
    intro x
    have hx := x.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    exact hx
  have hTy : ∀ y : q, T (y : E) = -(y : E) := by
    intro y
    have hy := y.2
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hy
    exact hy
  have hconj : e.symm.conj T = LinearMap.prodMap (LinearMap.id : p →ₗ[ℂ] p) (-LinearMap.id) := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearMap.prodMap_apply]
    rw [show e (x, y) = (x : E) + (y : E) from
      Submodule.coe_prodEquivOfIsCompl' p q hcompl (x, y)]
    rw [map_add, hTx x, hTy y, ← sub_eq_add_neg, map_sub]
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left p q hcompl x,
      Submodule.prodEquivOfIsCompl_symm_apply_right p q hcompl y]
    simp
  have htrace : LinearMap.trace ℂ E T = LinearMap.trace ℂ (p × q) (e.symm.conj T) := by
    rw [← LinearMap.trace_conj' (e.symm.conj T) e]
    simp
  rw [htrace, hconj, LinearMap.trace_prodMap', LinearMap.trace_id]
  have hneg : LinearMap.trace ℂ q (-(LinearMap.id : q →ₗ[ℂ] q)) = -(Module.finrank ℂ q : ℂ) := by
    have h := map_neg (LinearMap.trace ℂ q) (LinearMap.id : q →ₗ[ℂ] q)
    rw [LinearMap.trace_id] at h
    exact h
  rw [hneg]
  ring

/-- Dimension count companion of `trace_eq_finrank_ker_sub_one_sub_ker_add_one`. -/
lemma finrank_eq_finrank_ker_sub_one_add_ker_add_one
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (hT : T.comp T = LinearMap.id) :
    Module.finrank ℂ E =
      Module.finrank ℂ (LinearMap.ker (T - LinearMap.id)) +
        Module.finrank ℂ (LinearMap.ker (T + LinearMap.id)) := by
  classical
  let p := LinearMap.ker (T - LinearMap.id)
  let q := LinearMap.ker (T + LinearMap.id)
  have hcompl : IsCompl p q := isCompl_ker_sub_one_add_one T hT
  let e : (p × q) ≃ₗ[ℂ] E := Submodule.prodEquivOfIsCompl p q hcompl
  have h := e.finrank_eq
  rw [Module.finrank_prod] at h
  exact h.symm

/-- An involution on an `M²`-dimensional complex vector space with trace `M` has signature
`(M(M+1)/2, M(M-1)/2)`. -/
lemma signature_of_involution [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E)
    (hT : T.comp T = LinearMap.id) (M : ℕ)
    (hdim : Module.finrank ℂ E = M ^ 2) (htr : LinearMap.trace ℂ E T = (M : ℂ)) :
    Module.finrank ℂ (LinearMap.ker (T - LinearMap.id)) = M * (M + 1) / 2 ∧
      Module.finrank ℂ (LinearMap.ker (T + LinearMap.id)) = M * (M - 1) / 2 := by
  set p := Module.finrank ℂ (LinearMap.ker (T - LinearMap.id))
  set q := Module.finrank ℂ (LinearMap.ker (T + LinearMap.id))
  have hadd : p + q = M ^ 2 := by
    have h := finrank_eq_finrank_ker_sub_one_add_ker_add_one T hT
    omega
  have hsub : (p : ℂ) - (q : ℂ) = (M : ℂ) := by
    have h := trace_eq_finrank_ker_sub_one_sub_ker_add_one T hT
    rw [htr] at h
    exact h.symm
  have hsubZ : (p : ℤ) - (q : ℤ) = (M : ℤ) := by
    exact_mod_cast hsub
  have haddZ : (p : ℤ) + (q : ℤ) = (M : ℤ) ^ 2 := by
    exact_mod_cast hadd
  have h2pZ : 2 * (p : ℤ) = (M : ℤ) * ((M : ℤ) + 1) := by linarith
  have h2qZ : 2 * (q : ℤ) = (M : ℤ) * ((M : ℤ) - 1) := by linarith
  have h2p : 2 * p = M * (M + 1) := by
    have : ((2 * p : ℕ) : ℤ) = ((M * (M + 1) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have h2q : 2 * q = M * (M - 1) := by
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · subst hM0
      simp at hadd ⊢
      omega
    · have hM1 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := Nat.cast_sub hMpos
      have : ((2 * q : ℕ) : ℤ) = ((M * (M - 1) : ℕ) : ℤ) := by
        push_cast; rw [hM1]; linarith
      exact_mod_cast this
  constructor
  · omega
  · omega

/-- The signature `(p, q)` of an involution `T`: dimensions of the `+1` and `-1`
eigenspaces. -/
def signature (T : E →ₗ[ℂ] E) : ℕ × ℕ :=
  (Module.finrank ℂ (LinearMap.ker (T - LinearMap.id)),
    Module.finrank ℂ (LinearMap.ker (T + LinearMap.id)))

end Involution

/-! ## Theorem 3.1: the centre factor-swap signature -/

section MainTheorem

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- **Paper 1, Theorem 3.1 (linear-algebraic form).**
For finite-dimensional complex vector spaces `V, W` with a linear equivalence
`G : V ≃ W`, the operator `U = (G⁻¹ ⊗ G) ∘ flip` on `V ⊗ W` is an involution
with `dim (V ⊗ W) = (dim V)²`, `Tr U = dim V`, and eigenspace dimensions
`(dim V)(dim V + 1)/2` and `(dim V)(dim V - 1)/2`.

In the categorical setting of Theorem 3.1, `V = W_a = Hom_C(1, a_1 ⊗ ... ⊗ a_n)`,
`W = W_{ga} = Hom_C(1, g(a_1 ⊗ ... ⊗ a_n))`, `G = g_*`, `M = dim V`, and
`U` is the involution induced by `σ_g` on `Hom_{Z(C)}(1, X_1 ⊗ ... ⊗ X_n)`. -/
theorem theorem31_signature (G : V ≃ₗ[ℂ] W) :
    let U := factorSwapMap G
    let M := Module.finrank ℂ V
    U.comp U = LinearMap.id ∧
      Module.finrank ℂ (V ⊗[ℂ] W) = M ^ 2 ∧
      LinearMap.trace ℂ (V ⊗[ℂ] W) U = (M : ℂ) ∧
      Module.finrank ℂ (LinearMap.ker (U - LinearMap.id)) = M * (M + 1) / 2 ∧
      Module.finrank ℂ (LinearMap.ker (U + LinearMap.id)) = M * (M - 1) / 2 := by
  intro U M
  have hU : U.comp U = LinearMap.id := factorSwapMap_comp_self G
  have hdim : Module.finrank ℂ (V ⊗[ℂ] W) = M ^ 2 := finrank_tensorProduct_eq_sq G
  have htr : LinearMap.trace ℂ (V ⊗[ℂ] W) U = (M : ℂ) := trace_factorSwapMap G
  have hsig := signature_of_involution U hU M hdim htr
  exact ⟨hU, hdim, htr, hsig.1, hsig.2⟩

/-- **Paper 1, Theorem 3.1, signature form.**  The signature of `U = (G⁻¹ ⊗ G) ∘ flip`
on `V ⊗ W` is `(M(M+1)/2, M(M-1)/2)` with `M = dim V`. -/
theorem signature_factorSwapMap (G : V ≃ₗ[ℂ] W) :
    signature (factorSwapMap G) =
      (Module.finrank ℂ V * (Module.finrank ℂ V + 1) / 2,
        Module.finrank ℂ V * (Module.finrank ℂ V - 1) / 2) := by
  have h := theorem31_signature G
  dsimp only at h
  exact Prod.ext h.2.2.2.1 h.2.2.2.2

/-- **Corollary of Theorem 3.1 (the `g = id` / centre-signature case).**
On `V ⊗ V`, the flip `τ(u ⊗ v) = v ⊗ u` is an involution with trace `M = dim V`
and eigenspace dimensions `M(M+1)/2` (symmetric tensors) and `M(M-1)/2`
(exterior tensors). -/
theorem corollary_centresig (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    let τ := (TensorProduct.comm ℂ V V).toLinearMap
    let M := Module.finrank ℂ V
    τ.comp τ = LinearMap.id ∧
      Module.finrank ℂ (V ⊗[ℂ] V) = M ^ 2 ∧
      LinearMap.trace ℂ (V ⊗[ℂ] V) τ = (M : ℂ) ∧
      Module.finrank ℂ (LinearMap.ker (τ - LinearMap.id)) = M * (M + 1) / 2 ∧
      Module.finrank ℂ (LinearMap.ker (τ + LinearMap.id)) = M * (M - 1) / 2 := by
  intro τ M
  have h := theorem31_signature (V := V) (W := V) (LinearEquiv.refl ℂ V)
  dsimp only at h ⊢
  rw [factorSwapMap_refl] at h
  exact h

/-- Arithmetic consequences of the signature formula: `q = 0` iff `M ≤ 1`, and the form is
indefinite (`p > 0` and `q > 0`) iff `M ≥ 2`. -/
theorem signature_definiteness (M : ℕ) :
    (M * (M - 1) / 2 = 0 ↔ M ≤ 1) ∧
      (0 < M * (M + 1) / 2 ∧ 0 < M * (M - 1) / 2 ↔ 2 ≤ M) := by
  constructor
  · constructor
    · intro h
      by_contra hM
      have h2 : 2 ≤ M := by omega
      obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
      have hpos : 0 < (k + 2) * (k + 2 - 1) / 2 := by
        apply Nat.div_pos
        · have hk : k + 2 - 1 = k + 1 := by omega
          rw [hk]; nlinarith
        · norm_num
      omega
    · intro hM
      interval_cases M <;> decide
  · constructor
    · rintro ⟨hp, hq⟩
      by_contra hM
      have h1 : M ≤ 1 := by omega
      interval_cases M <;> simp at hq
    · intro hM
      obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
      constructor
      · apply Nat.div_pos
        · nlinarith
        · norm_num
      · apply Nat.div_pos
        · have hk : k + 2 - 1 = k + 1 := by omega
          rw [hk]; nlinarith
        · norm_num

end MainTheorem

end

end Paper1FactorSwap
