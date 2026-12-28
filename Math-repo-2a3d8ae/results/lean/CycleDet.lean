/-
  CycleDet.lean

  Swarm smy6knuxp, member m6 (direction d6).

  Spectral determinant of the N-cycle graph Laplacian via roots of unity:
  with lambda_k = 4 sin^2(pi k / N) (k = 0,...,N-1),
      prod_{k=1}^{N-1} lambda_k = N^2,
      prod_{k=1}^{N-1} lambda_k^s = N^{2s}   (s > 0),
  i.e. the determinant clauses of B05-04 Theorem 8.

  Self-contained: `import Mathlib` only.
-/

import Mathlib

set_option maxHeartbeats 800000

namespace CycleDet

open Finset Complex

/-! ### The eigenvalues of the N-cycle Laplacian -/

/-- `lam N k = 4 sin^2(pi k / N)`, the `k`-th Fourier eigenvalue of the
cycle graph Laplacian `(L_N u)(j) = 2u(j) - u(j+1) - u(j-1)` on `Z/N Z`. -/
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

lemma lam_nonneg (N k : ℕ) : 0 ≤ lam N k := by
  unfold lam
  positivity

lemma lam_pos {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hk2 : k < N) :
    0 < lam N k := by
  unfold lam
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx0 : 0 < Real.pi * k / N := by positivity
  have hxpi : Real.pi * k / N < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have hklt : (k : ℝ) < N := by exact_mod_cast hk2
    nlinarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  positivity

lemma lam_symm {N k : ℕ} (hk : k ≤ N) :
    lam N (N - k) = lam N k := by
  rw [lam_eq_cos, lam_eq_cos]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
    have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := by
      rw [Nat.cast_sub hk]
    have h : 2 * Real.pi * ((N - k : ℕ) : ℝ) / N =
        2 * Real.pi - 2 * Real.pi * k / N := by
      rw [hsub]
      field_simp
    rw [h, Real.cos_two_pi_sub]

/-! ### The primitive root of unity and the complex factorisation -/

/-- `zeta N = exp(2 pi i / N)`, a primitive `N`-th root of unity. -/
noncomputable def zeta (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / N)

lemma zeta_pow_eq_exp (N k : ℕ) (hN : N ≠ 0) :
    zeta N ^ k = Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

lemma zeta_pow_eq (N k : ℕ) (hN : N ≠ 0) :
    zeta N ^ k =
      ↑(Real.cos (2 * Real.pi * k / N)) + ↑(Real.sin (2 * Real.pi * k / N)) * Complex.I := by
  rw [zeta_pow_eq_exp N k hN, Complex.exp_ofReal_mul_I]

lemma zeta_pow_re (N k : ℕ) (hN : N ≠ 0) :
    (zeta N ^ k).re = Real.cos (2 * Real.pi * k / N) := by
  rw [zeta_pow_eq_exp N k hN, Complex.exp_re]
  simp

lemma zeta_pow_mul_zeta_pow {N k : ℕ} (hN : N ≠ 0) (hk : k ≤ N) :
    zeta N ^ k * zeta N ^ (N - k) = 1 := by
  rw [← pow_add, Nat.add_sub_of_le hk]
  exact (Complex.isPrimitiveRoot_exp N hN).pow_eq_one

lemma zeta_pow_sub_eq_conj {N k : ℕ} (hN : N ≠ 0) (hk : k ≤ N) :
    zeta N ^ (N - k) = (starRingEnd ℂ) (zeta N ^ k) := by
  have hnorm : ‖zeta N ^ k‖ = 1 := by
    rw [zeta_pow_eq_exp N k hN]
    exact Complex.norm_exp_ofReal_mul_I _
  have hinv : zeta N ^ (N - k) = (zeta N ^ k)⁻¹ :=
    eq_inv_of_mul_eq_one_right (zeta_pow_mul_zeta_pow hN hk)
  rw [hinv, Complex.inv_eq_conj hnorm]

lemma zeta_pow_add_conj {N k : ℕ} (hN : N ≠ 0) (hk : k ≤ N) :
    zeta N ^ k + zeta N ^ (N - k) =
      ↑(2 * Real.cos (2 * Real.pi * k / N)) := by
  rw [zeta_pow_sub_eq_conj hN hk, Complex.add_conj, zeta_pow_re N k hN]

lemma lam_cast_eq (N k : ℕ) (hN : N ≠ 0) (hk : k ≤ N) :
    (lam N k : ℂ) = (1 - zeta N ^ k) * (1 - zeta N ^ (N - k)) := by
  rw [lam_eq_cos]
  have hsum := zeta_pow_add_conj hN hk
  have hprod := zeta_pow_mul_zeta_pow hN hk
  have hfac : (1 - zeta N ^ k) * (1 - zeta N ^ (N - k)) =
      2 - (zeta N ^ k + zeta N ^ (N - k)) := by
    calc
      (1 - zeta N ^ k) * (1 - zeta N ^ (N - k))
          = 1 - (zeta N ^ k + zeta N ^ (N - k)) +
              zeta N ^ k * zeta N ^ (N - k) := by ring
      _ = 2 - (zeta N ^ k + zeta N ^ (N - k)) := by rw [hprod]; ring
  rw [hfac, hsum]
  push_cast
  ring

/-! ### The product formula `prod_{k=1}^{N-1} lambda_k = N^2` -/

lemma prod_one_sub_zeta (N : ℕ) (hN : 1 ≤ N) :
    ∏ k ∈ Finset.Ico 1 N, (1 - zeta N ^ k) = (N : ℂ) := by
  have hN0 : N ≠ 0 := by omega
  have hζ : IsPrimitiveRoot (zeta N) N := Complex.isPrimitiveRoot_exp N hN0
  obtain ⟨n, rfl⟩ : ∃ n, n + 1 = N := ⟨N - 1, Nat.sub_add_cancel hN⟩
  have h := hζ.prod_one_sub_pow_eq_order
  rw [Finset.prod_Ico_eq_prod_range (fun k => 1 - zeta (n + 1) ^ k) 1 (n + 1)]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]
  have h' : ∏ k ∈ Finset.range n, (1 - zeta (n + 1) ^ (1 + k)) = (n : ℂ) + 1 := by
    simpa [add_comm] using h
  rw [h']
  push_cast
  ring

lemma prod_one_sub_zeta_reflect (N : ℕ) (hN : 1 ≤ N) :
    ∏ k ∈ Finset.Ico 1 N, (1 - zeta N ^ k) =
      ∏ k ∈ Finset.Ico 1 N, (1 - zeta N ^ (N - k)) := by
  have h := Finset.prod_Ico_reflect (fun j => 1 - zeta N ^ j) 1 (m := N) (n := N)
    (by omega : N ≤ N + 1)
  have h1 : N + 1 - N = 1 := by omega
  have h2 : N + 1 - 1 = N := by omega
  rw [h1, h2] at h
  exact h.symm

theorem prod_lam (N : ℕ) (hN : 1 ≤ N) :
    ∏ k ∈ Finset.Ico 1 N, lam N k = (N : ℝ) ^ 2 := by
  have hN0 : N ≠ 0 := by omega
  have hC : ((∏ k ∈ Finset.Ico 1 N, lam N k : ℝ) : ℂ) = (N : ℂ) ^ 2 := by
    rw [Complex.ofReal_prod]
    have hterm : ∀ k ∈ Finset.Ico 1 N,
        (lam N k : ℂ) = (1 - zeta N ^ k) * (1 - zeta N ^ (N - k)) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact lam_cast_eq N k hN0 (le_of_lt hk.2)
    rw [Finset.prod_congr rfl hterm]
    rw [Finset.prod_mul_distrib]
    rw [← prod_one_sub_zeta_reflect N hN]
    rw [prod_one_sub_zeta N hN]
    ring
  have hR : ((∏ k ∈ Finset.Ico 1 N, lam N k : ℝ) : ℂ) = ((N : ℝ) ^ 2 : ℝ) := by
    push_cast at hC ⊢
    simpa [sq] using hC
  exact Complex.ofReal_injective hR

theorem prod_lam_rpow (N : ℕ) (hN : 1 ≤ N) (s : ℝ) :
    ∏ k ∈ Finset.Ico 1 N, (lam N k) ^ s = (N : ℝ) ^ (2 * s) := by
  have hnonneg : ∀ k ∈ Finset.Ico 1 N, 0 ≤ lam N k :=
    fun k _ => lam_nonneg N k
  rw [Real.finsetProd_rpow _ _ hnonneg s, prod_lam N hN]
  have hx : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [← Real.rpow_natCast (N : ℝ) 2]
  exact (Real.rpow_mul hx (2 : ℝ) s).symm

/-- Paper-normalised odd-cycle form (`N = 2M+1`) of `prod_lam`. -/
theorem prod_lam_odd (M : ℕ) :
    ∏ k ∈ Finset.Ico 1 (2 * M + 1), lam (2 * M + 1) k = ((2 * M + 1 : ℕ) : ℝ) ^ 2 :=
  prod_lam (2 * M + 1) (by omega)

/-- Paper-normalised odd-cycle form (`N = 2M+1`) of `prod_lam_rpow`. -/
theorem prod_lam_odd_rpow (M : ℕ) (s : ℝ) :
    ∏ k ∈ Finset.Ico 1 (2 * M + 1), (lam (2 * M + 1) k) ^ s =
      ((2 * M + 1 : ℕ) : ℝ) ^ (2 * s) :=
  prod_lam_rpow (2 * M + 1) (by omega) s


end CycleDet

#print axioms CycleDet.prod_lam
#print axioms CycleDet.prod_lam_rpow
#print axioms CycleDet.prod_lam_odd
#print axioms CycleDet.prod_lam_odd_rpow
