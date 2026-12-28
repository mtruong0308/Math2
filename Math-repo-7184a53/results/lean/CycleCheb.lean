/-
  CycleCheb.lean

  Swarm smy6knuxp, member m6 (direction d6).

  Polynomial/Chebyshev form of the cycle Laplacian characteristic polynomial:
      prod_{k=0}^{N-1} (X - lambda_k) = 2 (T_N(X/2 - 1) - (-1)^N),
  with lambda_k = 4 sin^2(pi k / N).  Proved via the root-of-unity factorisation
  of X^N - 1 and the trigonometric Chebyshev identity.

  Self-contained: `import Mathlib` only.
-/

import Mathlib

set_option maxHeartbeats 800000

namespace CycleCheb

open Finset Complex Polynomial

noncomputable def lam (N k : ℕ) : ℝ :=
  4 * (Real.sin (Real.pi * k / N)) ^ 2

lemma lam_eq_cos (N k : ℕ) :
    lam N k = 2 - 2 * Real.cos (2 * Real.pi * k / N) := by
  unfold lam
  have h := Real.cos_two_mul (Real.pi * k / N)
  have hs := Real.sin_sq (Real.pi * k / N)
  have harg : 2 * Real.pi * k / N = 2 * (Real.pi * k / N) := by ring
  rw [harg, h]
  nlinarith

noncomputable def zeta (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / N)

lemma zeta_pow_eq_exp (N k : ℕ) (hN : N ≠ 0) :
    zeta N ^ k = Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

lemma expI_add_inv (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      ↑(2 * Real.cos θ) := by
  have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I θ
  rw [Complex.inv_eq_conj hnorm, Complex.add_conj]
  have hre : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
    rw [Complex.exp_re]
    simp
  rw [hre]

lemma zeta_pow_add_inv (N i : ℕ) (hN : N ≠ 0) :
    zeta N ^ i + (zeta N ^ i)⁻¹ = ↑(2 * Real.cos (2 * Real.pi * i / N)) := by
  rw [zeta_pow_eq_exp N i hN]
  exact expI_add_inv (2 * Real.pi * i / N)

/-- Pointwise trigonometric product identity behind the Chebyshev formula. -/
lemma prod_pointwise (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) :
    ∏ i ∈ Finset.range N,
        (2 * Real.cos θ - 2 * Real.cos (2 * Real.pi * i / N)) =
      2 * (Real.cos ((N : ℝ) * θ) - 1) := by
  have hN0 : N ≠ 0 := by omega
  have hNpos : 0 < N := by omega
  have hζ : IsPrimitiveRoot (zeta N) N := Complex.isPrimitiveRoot_exp N hN0
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hcast : ((∏ i ∈ Finset.range N,
        (2 * Real.cos θ - 2 * Real.cos (2 * Real.pi * i / N)) : ℝ) : ℂ) =
      ∏ i ∈ Finset.range N,
        ((↑(2 * Real.cos θ) : ℂ) - ↑(2 * Real.cos (2 * Real.pi * i / N))) := by
    rw [Complex.ofReal_prod]
    simp
  have hstep : ∀ i ∈ Finset.range N,
      z * ((↑(2 * Real.cos θ) : ℂ) - ↑(2 * Real.cos (2 * Real.pi * i / N))) =
        (z - zeta N ^ i) * (z - (zeta N ^ i)⁻¹) := by
    intro i hi
    have hzsum : z + z⁻¹ = ↑(2 * Real.cos θ) := expI_add_inv θ
    have hasum : zeta N ^ i + (zeta N ^ i)⁻¹ =
        ↑(2 * Real.cos (2 * Real.pi * i / N)) := zeta_pow_add_inv N i hN0
    have ha0 : zeta N ^ i ≠ 0 := pow_ne_zero i (hζ.ne_zero hN0)
    rw [← hzsum, ← hasum]
    field_simp [hz0, ha0]
    ring
  have hprod : ∏ i ∈ Finset.range N,
        (z * ((↑(2 * Real.cos θ) : ℂ) - ↑(2 * Real.cos (2 * Real.pi * i / N)))) =
      ∏ i ∈ Finset.range N,
        ((z - zeta N ^ i) * (z - (zeta N ^ i)⁻¹)) :=
    Finset.prod_congr rfl hstep
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  simp only [Finset.prod_const, Finset.card_range] at hprod
  have hA : ∏ i ∈ Finset.range N, (z - zeta N ^ i) = z ^ N - 1 := by
    have e := X_pow_sub_C_eq_prod (hζ := hζ) (α := (1 : ℂ)) (a := (1 : ℂ)) hNpos
      (by simp : (1 : ℂ) ^ N = 1)
    have h := congr_arg (Polynomial.eval z) e
    simpa [Polynomial.eval_prod, mul_one] using h.symm
  have hB : ∏ i ∈ Finset.range N, (z - (zeta N ^ i)⁻¹) = z ^ N - 1 := by
    have hζinv : IsPrimitiveRoot (zeta N)⁻¹ N := hζ.inv
    have e := X_pow_sub_C_eq_prod (hζ := hζinv) (α := (1 : ℂ)) (a := (1 : ℂ)) hNpos
      (by simp : (1 : ℂ) ^ N = 1)
    have h := congr_arg (Polynomial.eval z) e
    simpa [Polynomial.eval_prod, inv_pow, mul_one] using h.symm
  have hmain : z ^ N *
      (∏ i ∈ Finset.range N,
        ((↑(2 * Real.cos θ) : ℂ) - ↑(2 * Real.cos (2 * Real.pi * i / N)))) =
      (z ^ N - 1) ^ 2 := by
    rw [hprod, hA, hB]
    ring
  have hF : ((∏ i ∈ Finset.range N,
        (2 * Real.cos θ - 2 * Real.cos (2 * Real.pi * i / N)) : ℝ) : ℂ) =
      (z ^ N - 1) ^ 2 / z ^ N := by
    rw [hcast]
    rw [eq_div_iff (pow_ne_zero N hz0), mul_comm]
    exact hmain
  have hzNsum : z ^ N + (z ^ N)⁻¹ = ↑(2 * Real.cos ((N : ℝ) * θ)) := by
    have hzpow : z ^ N = Complex.exp ((((N : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      show (Complex.exp ((θ : ℂ) * Complex.I)) ^ N = _
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hzpow]
    exact expI_add_inv ((N : ℝ) * θ)
  have hFval : ((∏ i ∈ Finset.range N,
        (2 * Real.cos θ - 2 * Real.cos (2 * Real.pi * i / N)) : ℝ) : ℂ) =
      ↑(2 * Real.cos ((N : ℝ) * θ)) - 2 := by
    rw [hF, ← hzNsum]
    have hzN0 : z ^ N ≠ 0 := pow_ne_zero N hz0
    field_simp [hzN0]
    ring
  have hFval' : ((∏ i ∈ Finset.range N,
        (2 * Real.cos θ - 2 * Real.cos (2 * Real.pi * i / N)) : ℝ) : ℂ) =
      ↑(2 * (Real.cos ((N : ℝ) * θ) - 1)) := by
    rw [hFval]
    push_cast
    ring
  exact Complex.ofReal_injective hFval'

/-! ### From the trigonometric product to a polynomial identity -/

private noncomputable def polyCos (N : ℕ) : ℝ[X] :=
  ∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * i / N)))

private noncomputable def polyCheb (N : ℕ) : ℝ[X] :=
  2 * ((Polynomial.Chebyshev.T ℝ (N : ℤ)).comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) - 1)

lemma T_comp_neg_X (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.Chebyshev.T ℝ (n : ℤ) := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C]
  rw [Polynomial.Chebyshev.T_eval_neg, Int.cast_negOnePow_natCast]

private lemma polyCos_eq_polyCheb (N : ℕ) (hN : 1 ≤ N) :
    polyCos N = polyCheb N := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hmem : ∀ θ : ℝ,
      2 * Real.cos θ ∈ { x : ℝ | Polynomial.eval x (polyCos N) =
        Polynomial.eval x (polyCheb N) } := by
    intro θ
    simp only [Set.mem_ofPred_eq]
    have hL : Polynomial.eval (2 * Real.cos θ) (polyCos N) =
        ∏ i ∈ Finset.range N,
          (2 * Real.cos θ - 2 * Real.cos (2 * Real.pi * i / N)) := by
      rw [polyCos, Polynomial.eval_prod]
      simp [Polynomial.eval_sub]
    have hR : Polynomial.eval (2 * Real.cos θ) (polyCheb N) =
        2 * (Real.cos ((N : ℝ) * θ) - 1) := by
      rw [polyCheb]
      have hx : (1 / 2 : ℝ) * (2 * Real.cos θ) = Real.cos θ := by ring
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_ofNat,
        Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
      rw [hx]
      have hT := Polynomial.Chebyshev.T_real_cos θ (N : ℤ)
      simp only [Int.cast_natCast] at hT
      rw [hT]
    rw [hL, prod_pointwise N hN θ, hR]
  have hInf : (Set.Icc (0 : ℝ) Real.pi).Infinite := Set.Icc_infinite Real.pi_pos
  have hInj : Set.InjOn (fun θ : ℝ => 2 * Real.cos θ) (Set.Icc (0 : ℝ) Real.pi) := by
    intro a ha b hb hab
    apply Real.injOn_cos ha hb
    linarith
  have hImg : ((fun θ : ℝ => 2 * Real.cos θ) '' Set.Icc (0 : ℝ) Real.pi).Infinite :=
    Set.Infinite.image hInj hInf
  exact hImg.mono (by
    rintro x ⟨θ, -, rfl⟩
    exact hmem θ)

lemma T_comp_neg (n : ℕ) (p : ℝ[X]) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).comp (-p) =
      Polynomial.C ((-1 : ℝ) ^ n) * (Polynomial.Chebyshev.T ℝ (n : ℤ)).comp p := by
  have h : -p = (-Polynomial.X).comp p := by simp
  rw [h, ← Polynomial.comp_assoc, T_comp_neg_X]
  rw [Polynomial.mul_comp, Polynomial.C_comp]

private lemma polyCos_comp (N : ℕ) :
    (polyCos N).comp (Polynomial.C (2 : ℝ) - Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ N) *
        ∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (lam N k)) := by
  rw [polyCos, Polynomial.prod_comp]
  have hterm : ∀ i : ℕ,
      (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * i / N))).comp
          (Polynomial.C (2 : ℝ) - Polynomial.X) =
        -(Polynomial.X - Polynomial.C (lam N i)) := by
    intro i
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, lam_eq_cos]
    simp only [map_sub, map_ofNat]
    ring
  rw [Finset.prod_congr rfl (fun i _ => hterm i)]
  rw [Finset.prod_neg, Finset.card_range]
  congr 1
  rw [show (-1 : ℝ[X]) = Polynomial.C (-1) by simp, ← Polynomial.C_pow]

private lemma polyCheb_comp (N : ℕ) :
    (polyCheb N).comp (Polynomial.C (2 : ℝ) - Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ N) *
        (2 * ((Polynomial.Chebyshev.T ℝ (N : ℤ)).comp
          (Polynomial.C (1 / 2 : ℝ) * Polynomial.X - 1) -
          Polynomial.C ((-1 : ℝ) ^ N))) := by
  rw [polyCheb]
  have h2 : (2 : ℝ[X]) = Polynomial.C (2 : ℝ) := (Polynomial.C_ofNat 2).symm
  rw [h2, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.C_comp]
  have hinner :
      ((Polynomial.Chebyshev.T ℝ (N : ℤ)).comp
        (Polynomial.C (1 / 2 : ℝ) * Polynomial.X)).comp
          (Polynomial.C (2 : ℝ) - Polynomial.X) =
      (Polynomial.Chebyshev.T ℝ (N : ℤ)).comp
        (-(Polynomial.C (1 / 2 : ℝ) * Polynomial.X - 1)) := by
    rw [Polynomial.comp_assoc]
    congr 1
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    have hhalf : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (2 : ℝ) = 1 := by
      rw [← Polynomial.C_mul]
      norm_num
    calc
      Polynomial.C (1 / 2 : ℝ) * (Polynomial.C (2 : ℝ) - Polynomial.X)
          = Polynomial.C (1 / 2 : ℝ) * Polynomial.C (2 : ℝ) -
              Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by ring
      _ = 1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by rw [hhalf]
      _ = -(Polynomial.C (1 / 2 : ℝ) * Polynomial.X - 1) := by ring
  rw [hinner, T_comp_neg]
  set c : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ N)
  set Tp : ℝ[X] := (Polynomial.Chebyshev.T ℝ (N : ℤ)).comp
    (Polynomial.C (1 / 2 : ℝ) * Polynomial.X - 1)
  have hsq : c * c = 1 := by
    rw [show c * c = Polynomial.C ((-1 : ℝ) ^ N * (-1 : ℝ) ^ N) from
      (Polynomial.C_mul).symm]
    have hval : ((-1 : ℝ) ^ N) * ((-1 : ℝ) ^ N) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hval, Polynomial.C_1]
  calc
    Polynomial.C (2 : ℝ) * (c * Tp - 1) =
        Polynomial.C (2 : ℝ) * c * Tp - Polynomial.C (2 : ℝ) := by ring
    _ = Polynomial.C (2 : ℝ) * c * Tp -
          Polynomial.C (2 : ℝ) * (c * c) := by rw [hsq]; ring
    _ = c * (Polynomial.C (2 : ℝ) * (Tp - c)) := by ring

lemma cheb_arg_eq :
    (Polynomial.X / 2 : Polynomial ℝ) = Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by
  have h2 : (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) := (Polynomial.C_ofNat 2).symm
  rw [h2, Polynomial.div_C]
  norm_num

/-- The characteristic polynomial of the `N`-cycle graph Laplacian in Chebyshev form. -/
theorem prod_lam_charpoly (N : ℕ) (hN : 1 ≤ N) :
    ∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (lam N k)) =
      2 * ((Polynomial.Chebyshev.T ℝ (N : ℤ)).comp (Polynomial.X / 2 - 1) -
        Polynomial.C ((-1 : ℝ) ^ N)) := by
  rw [cheb_arg_eq]
  have h := congr_arg (fun p : ℝ[X] => p.comp (Polynomial.C (2 : ℝ) - Polynomial.X))
    (polyCos_eq_polyCheb N hN)
  rw [polyCos_comp, polyCheb_comp] at h
  have hc : Polynomial.C ((-1 : ℝ) ^ N) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]
    exact pow_ne_zero N (by norm_num)
  exact mul_left_cancel₀ hc h

end CycleCheb

#print axioms CycleCheb.prod_lam_charpoly
