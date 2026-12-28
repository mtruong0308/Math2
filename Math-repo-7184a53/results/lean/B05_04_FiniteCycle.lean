import Mathlib

/-!
  B05-04 finite-dimensional cycle block.
  * Theorem 8: exact finite-dimensional fractional SUSY on an odd cycle N=2M+1.
  * Proposition 9: even-cycle obstruction (no self-adjoint Q with Q^2=(L_N)^s and RQR=-Q).
  Self-contained, only `import Mathlib`.
-/

noncomputable section
open Complex Real ZMod

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace B0504

variable {N : ℕ} [NeZero N]

abbrev V (N : ℕ) := ZMod N → ℂ

def e (k : ZMod N) : V N := fun j => ZMod.stdAddChar (k * j)

lemma stdAddChar_apply_exp_nat (m : ℕ) :
    ZMod.stdAddChar ((m : ℕ) : ZMod N) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) / (N : ℝ)) := by
  exact ZMod.toCircle_natCast (N := N) m

lemma e_apply_exp (k j : ZMod N) :
    e k j = Complex.exp (2 * Real.pi * Complex.I * ((k.val * j.val : ℕ) : ℝ) / (N : ℝ)) := by
  unfold e
  have hk : ((k.val : ℕ) : ZMod N) = k := ZMod.natCast_zmod_val k
  have hj : ((j.val : ℕ) : ZMod N) = j := ZMod.natCast_zmod_val j
  have h1 : k * j = ((k.val * j.val : ℕ) : ZMod N) := by
    calc k * j = ((k.val : ℕ) : ZMod N) * ((j.val : ℕ) : ZMod N) := by rw [hk, hj]
      _ = ((k.val * j.val : ℕ) : ZMod N) := (Nat.cast_mul _ _).symm
  rw [h1, stdAddChar_apply_exp_nat]

lemma e_add_right (k j l : ZMod N) : e k (j + l) = e k j * e k l := by
  unfold e
  rw [mul_add, AddChar.map_add_eq_mul]

lemma e_add_left (k l j : ZMod N) : e (k + l) j = e k j * e l j := by
  unfold e
  rw [add_mul, AddChar.map_add_eq_mul]

lemma e_zero_right (k : ZMod N) : e k 0 = 1 := by
  unfold e
  simp

lemma e_one (k : ZMod N) : e k 1 = ZMod.stdAddChar k := by
  unfold e; rw [mul_one]

lemma e_neg (k j : ZMod N) : e (-k) j = e k (-j) := by
  unfold e; congr 1; ring

lemma stdAddChar_star (x : ZMod N) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hnorm : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
    rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  have hinv : (ZMod.stdAddChar x : ℂ)⁻¹ = ZMod.stdAddChar (-x) := by
    have hmul : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    exact inv_eq_of_mul_eq_one_right hmul
  rw [Complex.star_def, ← Complex.inv_eq_conj hnorm]
  exact hinv

lemma e_conj (k j : ZMod N) : star (e k j) = e (-k) j := by
  unfold e
  rw [stdAddChar_star]
  congr 1
  ring

lemma e_conj' (k j : ZMod N) : star (e k j) = e k (-j) := by
  rw [e_conj, e_neg]

/-! ### Character orthogonality and the discrete Fourier transform -/

lemma sum_stdAddChar_mul (t : ZMod N) :
    ∑ j : ZMod N, ZMod.stdAddChar (t * j) = if t = 0 then (N : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [if_neg ht]
    have hne : AddChar.mulShift (ZMod.stdAddChar (N := N)) t ≠ 1 := by
      intro h
      have h1 : ZMod.stdAddChar (t * 1) = 1 := by
        have := congrArg (fun f : AddChar (ZMod N) ℂ => f 1) h
        simpa using this
      rw [mul_one] at h1
      have h2 : ZMod.stdAddChar t = ZMod.stdAddChar (0 : ZMod N) := by
        rw [h1, AddChar.map_zero_eq_one]
      exact ht (ZMod.injective_stdAddChar h2)
    have hsum := AddChar.sum_eq_zero_of_ne_one hne
    simpa [AddChar.mulShift_apply] using hsum

/-- Our notation for the discrete Fourier transform on `ZMod N`. -/
abbrev DFT (N : ℕ) [NeZero N] : V N ≃ₗ[ℂ] V N := ZMod.dft (N := N) (E := ℂ)

lemma dft_apply' (u : V N) (k : ZMod N) :
    DFT N u k = ∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * u j := by
  rw [ZMod.dft_apply]
  rfl

lemma dft_e (k l : ZMod N) : DFT N (e k) l = if l = k then (N : ℂ) else 0 := by
  rw [dft_apply']
  have hterm : ∀ j : ZMod N, ZMod.stdAddChar (-(j * l)) * e k j =
      ZMod.stdAddChar ((k - l) * j) := by
    intro j
    unfold e
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [sum_stdAddChar_mul (N := N) (k - l)]
  by_cases hkl : k = l
  · subst hkl; simp
  · have hne : k - l ≠ 0 := sub_ne_zero.mpr hkl
    simp [hne, hkl, eq_comm]

lemma dft_e_eq_smul_single (k : ZMod N) :
    DFT N (e k) = (N : ℂ) • (Pi.single k (1 : ℂ) : V N) := by
  funext l
  rw [dft_e]
  by_cases h : l = k
  · subst h; simp
  · simp [h]

lemma dft_symm_single (k : ZMod N) :
    (DFT N).symm (Pi.single k (1 : ℂ)) = (N : ℂ)⁻¹ • e k := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  apply (DFT N).symm_apply_eq.mpr
  rw [LinearEquiv.map_smul, dft_e_eq_smul_single, smul_smul, inv_mul_cancel₀ hN, one_smul]

def diagLin (a : ZMod N → ℂ) : V N →ₗ[ℂ] V N :=
  LinearMap.pi (fun k => a k • LinearMap.proj k)

lemma diagLin_apply (a : ZMod N → ℂ) (c : V N) (k : ZMod N) :
    diagLin a c k = a k * c k := by
  simp [diagLin]

/-- Operator diagonal in the Fourier basis `e k` with eigenvalues `a k`. -/
def Diag (a : ZMod N → ℂ) : V N →ₗ[ℂ] V N :=
  (DFT N).symm.toLinearMap.comp ((diagLin a).comp (DFT N).toLinearMap)

lemma diagLin_smul_single (a : ZMod N → ℂ) (k : ZMod N) (c : ℂ) :
    diagLin a (c • (Pi.single k (1 : ℂ) : V N)) =
      (a k * c) • (Pi.single k (1 : ℂ) : V N) := by
  funext l
  rw [diagLin_apply]
  by_cases h : l = k
  · subst h; simp
  · simp [h]

lemma diag_e (a : ZMod N → ℂ) (k : ZMod N) : Diag a (e k) = a k • e k := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold Diag
  change (DFT N).symm (diagLin a ((DFT N).toLinearMap (e k))) = a k • e k
  have h1 : (DFT N).toLinearMap (e k) = (N : ℂ) • (Pi.single k (1 : ℂ) : V N) :=
    dft_e_eq_smul_single k
  rw [h1, diagLin_smul_single, LinearEquiv.map_smul, dft_symm_single]
  rw [smul_smul]
  congr 1
  rw [mul_assoc, mul_inv_cancel₀ hN, mul_one]

lemma eq_sum_fourier (u : V N) :
    u = ∑ k : ZMod N, ((N : ℂ)⁻¹ * DFT N u k) • e k := by
  have hF_expand : DFT N u =
      ∑ k : ZMod N, (DFT N u k) • (Pi.single k (1 : ℂ) : V N) := by
    rw [← Finset.univ_sum_single (DFT N u)]
    apply Finset.sum_congr rfl
    intro k hk
    funext l
    by_cases h : l = k
    · subst h; simp
    · simp [h]
  calc u = (DFT N).symm (DFT N u) := ((DFT N).symm_apply_apply u).symm
    _ = (DFT N).symm (∑ k : ZMod N, (DFT N u k) • (Pi.single k (1 : ℂ) : V N)) :=
          congrArg (DFT N).symm hF_expand
    _ = ∑ k : ZMod N, (DFT N u k) • (DFT N).symm (Pi.single k (1 : ℂ) : V N) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [LinearEquiv.map_smul]
    _ = ∑ k : ZMod N, (DFT N u k) • ((N : ℂ)⁻¹ • e k) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [dft_symm_single]
    _ = ∑ k : ZMod N, ((N : ℂ)⁻¹ * DFT N u k) • e k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [smul_smul, mul_comm]

lemma Diag_eq_of_eq_on_e {A B : V N →ₗ[ℂ] V N}
    (h : ∀ k, A (e k) = B (e k)) : A = B := by
  apply LinearMap.ext
  intro u
  conv_lhs => rw [eq_sum_fourier u]
  conv_rhs => rw [eq_sum_fourier u]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [LinearMap.map_smul, LinearMap.map_smul, h k]

end B0504

namespace B0504

variable {N : ℕ} [NeZero N]

/-! ### The cycle Laplacian and its eigenvalues -/

/-- The nearest-neighbour cycle graph Laplacian `(L u)(j) = 2u(j) - u(j+1) - u(j-1)`. -/
def Lap (N : ℕ) [NeZero N] : V N →ₗ[ℂ] V N where
  toFun u j := 2 * u j - u (j + 1) - u (j - 1)
  map_add' u v := by funext j; simp only [Pi.add_apply]; ring
  map_smul' c u := by funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring_nf

/-- The classical cycle eigenvalues `λ_k = 4 sin²(π k / N)`. -/
def lam (N : ℕ) [NeZero N] (k : ZMod N) : ℝ :=
  4 * (Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ))) ^ 2

lemma lam_zero (N : ℕ) [NeZero N] : lam N 0 = 0 := by
  simp [lam]

lemma lam_nonneg (N : ℕ) [NeZero N] (k : ZMod N) : 0 ≤ lam N k := by
  unfold lam; positivity

lemma lam_eq_complex (k : ZMod N) :
    (lam N k : ℂ) = 2 - ZMod.stdAddChar k - ZMod.stdAddChar (-k) := by
  unfold lam
  set x : ℝ := Real.pi * (k.val : ℝ) / (N : ℝ)
  set θ : ℝ := 2 * x
  have hz : ZMod.stdAddChar k = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    simp only [θ, x]
    push_cast
    field_simp
  have hzneg : ZMod.stdAddChar (-k) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [← stdAddChar_star k, hz, Complex.star_def, ← Complex.exp_conj]
    congr 1
    rw [map_mul]
    simp [Complex.conj_ofReal, Complex.conj_I]
  rw [hz, hzneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  have hcos : Real.cos θ = 1 - 2 * Real.sin x ^ 2 := by
    have h := Real.sin_sq_eq_half_sub x
    dsimp [θ]
    linarith
  have hsinneg : Real.sin (-θ) = -Real.sin θ := Real.sin_neg θ
  have hcosneg : Real.cos (-θ) = Real.cos θ := Real.cos_neg θ
  rw [hsinneg, hcosneg, hcos]
  simp only [x, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_neg]
  ring

lemma lap_e (k : ZMod N) : Lap N (e k) = (lam N k : ℂ) • e k := by
  funext j
  have h1 : e k (j + 1) = e k j * ZMod.stdAddChar k := by
    rw [e_add_right, e_one]
  have h2 : e k (j - 1) = e k j * ZMod.stdAddChar (-k) := by
    rw [sub_eq_add_neg, e_add_right]
    have h : e k (-1) = ZMod.stdAddChar (-k) := by
      unfold e; congr 1; ring
    rw [h]
  simp only [Lap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, h1, h2,
    lam_eq_complex]
  ring

lemma lap_eq_Diag : Lap N = Diag (fun k : ZMod N => (lam N k : ℂ)) := by
  apply Diag_eq_of_eq_on_e
  intro k
  rw [lap_e, diag_e]

end B0504

namespace B0504

variable {N : ℕ} [NeZero N]

/-! ### Inner product, self-adjointness, reflection -/

/-- Standard Hermitian inner product on `V N = ℂ^{ZMod N}` (conjugate-linear in first slot). -/
def ip (u v : V N) : ℂ := ∑ j : ZMod N, star (u j) * v j

lemma ip_e_e (k l : ZMod N) : ip (e k) (e l) = if l = k then (N : ℂ) else 0 := by
  unfold ip
  have hterm : ∀ j : ZMod N, star (e k j) * e l j = ZMod.stdAddChar ((l - k) * j) := by
    intro j
    rw [e_conj]
    unfold e
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [sum_stdAddChar_mul (N := N) (l - k)]
  by_cases h : l = k
  · subst h; simp
  · have hne : l - k ≠ 0 := sub_ne_zero.mpr h
    simp [hne, h]

lemma ip_fourier_sums (c d : ZMod N → ℂ) :
    ip (∑ k : ZMod N, c k • e k) (∑ l : ZMod N, d l • e l) =
      (N : ℂ) * ∑ k : ZMod N, star (c k) * d k := by
  unfold ip
  have h1 : ∀ j : ZMod N, (∑ k : ZMod N, c k • e k) j = ∑ k, c k * e k j := by
    intro j; simp
  have h2 : ∀ j : ZMod N, (∑ l : ZMod N, d l • e l) j = ∑ l, d l * e l j := by
    intro j; simp
  simp_rw [h1, h2]
  have hstar : ∀ j : ZMod N, star (∑ k : ZMod N, c k * e k j) =
      ∑ k : ZMod N, star (e k j) * star (c k) := by
    intro j
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [star_mul]
  simp_rw [hstar]
  simp_rw [Finset.sum_mul_sum]
  -- factor terms using orthogonality of the Fourier modes
  have hfac : ∀ (k l : ZMod N),
      (∑ j : ZMod N, star (e k j) * star (c k) * (d l * e l j)) =
        star (c k) * d l * ip (e k) (e l) := by
    intro k l
    unfold ip
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hcollapse : ∀ k : ZMod N,
      (∑ l : ZMod N, star (c k) * d l * (if l = k then (N : ℂ) else 0)) =
        star (c k) * d k * (N : ℂ) := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro l hl hlk
      simp [hlk]
    · intro hk; simp at hk
  -- reorder sums ∑ j ∑ k ∑ l -> ∑ k ∑ l ∑ j
  have hswap1 : (∑ j : ZMod N, ∑ k : ZMod N, ∑ l : ZMod N,
      star (e k j) * star (c k) * (d l * e l j)) =
      ∑ k : ZMod N, ∑ j : ZMod N, ∑ l : ZMod N,
      star (e k j) * star (c k) * (d l * e l j) := Finset.sum_comm
  rw [hswap1, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  simp_rw [hfac, ip_e_e, hcollapse]
  ring

lemma diag_apply (a : ZMod N → ℂ) (u : V N) :
    Diag a u = ∑ k : ZMod N, ((N : ℂ)⁻¹ * DFT N u k * a k) • e k := by
  conv_lhs => rw [eq_sum_fourier u]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [LinearMap.map_smul, diag_e, smul_smul, mul_assoc]

lemma Diag_selfAdjoint (a : ZMod N → ℂ) (ha : ∀ k, star (a k) = a k) (u v : V N) :
    ip (Diag a u) v = ip u (Diag a v) := by
  rw [diag_apply a u, diag_apply a v]
  conv_lhs => rw [eq_sum_fourier v]
  conv_rhs => rw [eq_sum_fourier u]
  rw [ip_fourier_sums, ip_fourier_sums]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [show ((N : ℂ)⁻¹ * DFT N u k * a k) = a k * ((N : ℂ)⁻¹ * DFT N u k) by ring]
  rw [star_mul, ha k]
  ring

/-- Site reflection `(R u)(j) = u(-j)`. -/
def refl (N : ℕ) [NeZero N] : V N →ₗ[ℂ] V N where
  toFun u j := u (-j)
  map_add' u v := by funext j; simp
  map_smul' c u := by funext j; simp

lemma refl_apply (u : V N) (j : ZMod N) : refl N u j = u (-j) := rfl

lemma refl_e (k : ZMod N) : refl N (e k) = e (-k) := by
  funext j
  rw [refl_apply]
  exact (e_neg k j).symm

lemma refl_selfAdjoint (u v : V N) : ip (refl N u) v = ip u (refl N v) := by
  unfold ip
  apply Fintype.sum_equiv (Equiv.neg (ZMod N))
  intro j
  simp [refl_apply]

lemma refl_refl (u : V N) : refl N (refl N u) = u := by
  funext j; simp [refl_apply]

end B0504

namespace B0504

variable {N : ℕ} [NeZero N]

lemma lam_neg (k : ZMod N) : lam N (-k) = lam N k := by
  apply Complex.ofReal_injective
  rw [lam_eq_complex, lam_eq_complex, neg_neg]
  ring

lemma lam_pos (k : ZMod N) (hk : k ≠ 0) : 0 < lam N k := by
  unfold lam
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hk0 : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk ((ZMod.val_eq_zero k).mp h))
  have hkN : k.val < N := ZMod.val_lt k
  have hx0 : 0 < Real.pi * (k.val : ℝ) / (N : ℝ) := by
    apply div_pos
    · exact mul_pos Real.pi_pos (by exact_mod_cast hk0)
    · exact hNpos
  have hxpi : Real.pi * (k.val : ℝ) / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have : (k.val : ℝ) < (N : ℝ) := by exact_mod_cast hkN
    nlinarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  have h2 : 0 < (Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ))) ^ 2 := sq_pos_of_pos hs
  nlinarith

/-! ### The odd-cycle operator `Q_s` -/

/-- The sign function on Fourier modes of an odd cycle:
`ε_0 = 0`, `ε_k = +1` for `1 ≤ k ≤ M`, `ε_k = -1` for `M < k < 2M+1`. -/
def eps (M : ℕ) (k : ZMod (2 * M + 1)) : ℂ :=
  if k = 0 then 0 else if k.val ≤ M then 1 else -1

lemma eps_zero (M : ℕ) : eps M 0 = 0 := by simp [eps]

lemma eps_neg (M : ℕ) (k : ZMod (2 * M + 1)) : eps M (-k) = -eps M k := by
  unfold eps
  by_cases hk : k = 0
  · simp [hk]
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    rw [if_neg hnk, if_neg hk]
    have hv : (-k).val = 2 * M + 1 - k.val := by
      rw [ZMod.neg_val, if_neg hk]
    rw [hv]
    have hlt : k.val < 2 * M + 1 := ZMod.val_lt k
    have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk ((ZMod.val_eq_zero k).mp h))
    by_cases hle : k.val ≤ M
    · have hnot : ¬ (2 * M + 1 - k.val ≤ M) := by omega
      rw [if_pos hle, if_neg hnot]; try ring
    · have hle' : 2 * M + 1 - k.val ≤ M := by omega
      rw [if_neg hle, if_pos hle']; try ring

lemma eps_sq (M : ℕ) (k : ZMod (2 * M + 1)) (hk : k ≠ 0) : eps M k * eps M k = 1 := by
  unfold eps
  rw [if_neg hk]
  split_ifs <;> ring

lemma star_eps (M : ℕ) (k : ZMod (2 * M + 1)) : star (eps M k) = eps M k := by
  unfold eps
  split_ifs <;> simp

/-- The odd-cycle fractional supercharge, diagonal in the Fourier basis:
`Q_s e_k = ε_k λ_k^{s/2} e_k`. -/
def Qs (M : ℕ) (s : ℝ) : V (2 * M + 1) →ₗ[ℂ] V (2 * M + 1) :=
  Diag (fun k : ZMod (2 * M + 1) => eps M k * (((lam (2 * M + 1) k) ^ (s / 2) : ℝ) : ℂ))

/-- Spectral fractional power of the cycle Laplacian: `e_k ↦ λ_k^s e_k`. -/
def fracLap (N : ℕ) [NeZero N] (s : ℝ) : V N →ₗ[ℂ] V N :=
  Diag (fun k : ZMod N => (((lam N k) ^ s : ℝ) : ℂ))

lemma Qs_e (M : ℕ) (s : ℝ) (k : ZMod (2 * M + 1)) :
    Qs M s (e k) = (eps M k * (((lam (2 * M + 1) k) ^ (s / 2) : ℝ) : ℂ)) • e k := by
  rw [Qs, diag_e]

lemma Qs_sq (M : ℕ) (s : ℝ) (hs : 0 < s) :
    (Qs M s).comp (Qs M s) = fracLap (2 * M + 1) s := by
  apply Diag_eq_of_eq_on_e
  intro k
  rw [LinearMap.comp_apply, Qs_e, LinearMap.map_smul, Qs_e, fracLap, diag_e]
  rw [smul_smul]
  congr 1
  by_cases hk : k = 0
  · subst hk
    have h0 : lam (2 * M + 1) 0 = 0 := lam_zero _
    rw [eps_zero, zero_mul, mul_zero, h0]
    simp [Real.zero_rpow (ne_of_gt hs)]
  · have hpos : 0 < lam (2 * M + 1) k := lam_pos k hk
    have hsq : eps M k * eps M k = 1 := eps_sq M k hk
    set r : ℝ := (lam (2 * M + 1) k) ^ (s / 2)
    calc eps M k * (r : ℂ) * (eps M k * (r : ℂ))
        = (eps M k * eps M k) * ((r : ℂ) * (r : ℂ)) := by ring
      _ = (r : ℂ) * (r : ℂ) := by rw [hsq, one_mul]
      _ = ((r * r : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
      _ = (((lam (2 * M + 1) k) ^ s : ℝ) : ℂ) := by
          congr 1
          have h := Real.rpow_add hpos (s / 2) (s / 2)
          have hs' : s / 2 + s / 2 = s := by ring
          rw [hs'] at h
          dsimp [r]
          exact h.symm

lemma Qs_selfAdjoint (M : ℕ) (s : ℝ) (u v : V (2 * M + 1)) :
    ip (Qs M s u) v = ip u (Qs M s v) := by
  apply Diag_selfAdjoint
  intro k
  rw [star_mul, star_eps, Complex.star_def, Complex.conj_ofReal]
  ring_nf

lemma refl_Qs_refl (M : ℕ) (s : ℝ) :
    (refl (2 * M + 1)).comp ((Qs M s).comp (refl (2 * M + 1))) = -Qs M s := by
  apply Diag_eq_of_eq_on_e
  intro k
  rw [LinearMap.comp_apply, LinearMap.comp_apply, refl_e, Qs_e, LinearMap.map_smul, refl_e,
    neg_neg]
  rw [LinearMap.neg_apply, Qs_e]
  have hcoef : eps M (-k) * (((lam (2 * M + 1) (-k)) ^ (s / 2) : ℝ) : ℂ) =
      -(eps M k * (((lam (2 * M + 1) k) ^ (s / 2) : ℝ) : ℂ)) := by
    rw [eps_neg, lam_neg]; ring
  rw [hcoef, neg_smul]

/-! ### Heat kernel and the R-weighted trace -/

/-- Spectral heat operator `e^{-β Q_s²}`, diagonal in the Fourier basis with entries
`exp(-β λ_k^s)`. -/
def heat (N : ℕ) [NeZero N] (s β : ℝ) : V N →ₗ[ℂ] V N :=
  Diag (fun k : ZMod N => (Real.exp (-β * (lam N k) ^ s) : ℂ))

/-- Basis of `V N` given by the normalised Fourier modes `N⁻¹ e_k`. -/
def eb (N : ℕ) [NeZero N] : Module.Basis (ZMod N) ℂ (V N) :=
  (Pi.basisFun ℂ (ZMod N)).map (DFT N).symm

lemma eb_apply (k : ZMod N) : eb N k = (N : ℂ)⁻¹ • e k := by
  unfold eb
  rw [Module.Basis.map_apply, Pi.basisFun_apply, dft_symm_single]

lemma heat_eb (s β : ℝ) (k : ZMod N) :
    heat N s β (eb N k) = (Real.exp (-β * (lam N k) ^ s) : ℂ) • eb N k := by
  calc heat N s β (eb N k)
      = heat N s β ((N : ℂ)⁻¹ • e k) := by rw [eb_apply]
    _ = (N : ℂ)⁻¹ • heat N s β (e k) := by rw [LinearMap.map_smul]
    _ = (N : ℂ)⁻¹ • ((Real.exp (-β * (lam N k) ^ s) : ℂ) • e k) := by rw [heat, diag_e]
    _ = (Real.exp (-β * (lam N k) ^ s) : ℂ) • ((N : ℂ)⁻¹ • e k) := by
        rw [smul_smul, smul_smul, mul_comm]
    _ = (Real.exp (-β * (lam N k) ^ s) : ℂ) • eb N k := by rw [eb_apply]

lemma refl_eb (k : ZMod N) : refl N (eb N k) = eb N (-k) := by
  rw [eb_apply, LinearMap.map_smul, refl_e, eb_apply]

lemma trace_eq_sum_repr (T : V N →ₗ[ℂ] V N) :
    LinearMap.trace ℂ (V N) T = ∑ k : ZMod N, ((eb N).repr (T (eb N k))) k := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (eb N) T]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

lemma trace_refl_heat (M : ℕ) (s β : ℝ) (hs : 0 < s) :
    LinearMap.trace ℂ (V (2 * M + 1))
      ((refl (2 * M + 1)).comp (heat (2 * M + 1) s β)) = 1 := by
  rw [trace_eq_sum_repr]
  have hterm : ∀ k : ZMod (2 * M + 1),
      ((eb (2 * M + 1)).repr
        (((refl (2 * M + 1)).comp (heat (2 * M + 1) s β)) (eb (2 * M + 1) k))) k =
      (if -k = k then (Real.exp (-β * (lam (2 * M + 1) k) ^ s) : ℂ) else 0) := by
    intro k
    rw [LinearMap.comp_apply, heat_eb, LinearMap.map_smul, refl_eb]
    rw [LinearEquiv.map_smul]
    have hrepr : ((eb (2 * M + 1)).repr (eb (2 * M + 1) (-k))) k =
        if -k = k then 1 else 0 := by
      rw [Module.Basis.repr_self_apply]
    simp [hrepr, Finsupp.single_apply]
  simp_rw [hterm]
  rw [Finset.sum_eq_single 0]
  · have hlam0 : lam (2 * M + 1) 0 = 0 := lam_zero _
    simp [hlam0, Real.zero_rpow (ne_of_gt hs)]
  · intro k hk hk0
    have hneg : -k ≠ k := by
      intro h
      have := (ZMod.neg_eq_self_iff k).mp h
      rcases this with h0 | h2
      · exact hk0 h0
      · omega
    simp [hneg]
  · intro h0; simp at h0

end B0504

namespace B0504

variable {N : ℕ} [NeZero N]

/-! ### The partition function `Z_{N,s}(β)` -/

lemma sum_zmod_eq_sum_range (f : ZMod N → ℂ) :
    ∑ k : ZMod N, f k = ∑ i ∈ Finset.range N, f (i : ZMod N) := by
  symm
  refine Finset.sum_bij (s := Finset.range N) (t := Finset.univ)
    (f := fun i : ℕ => f ((i : ℕ) : ZMod N)) (g := f) (fun i _ => (i : ZMod N)) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_univ _
  · intro i hi j hj hij
    have hiv : ((i : ZMod N)).val = i := ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
    have hjv : ((j : ZMod N)).val = j := ZMod.val_cast_of_lt (Finset.mem_range.mp hj)
    have h := congrArg ZMod.val hij
    rw [hiv, hjv] at h
    exact h
  · intro b hb
    refine ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ?_⟩
    exact ZMod.natCast_zmod_val b
  · intro i hi; rfl

lemma sum_zmod_odd (M : ℕ) (f : ZMod (2 * M + 1) → ℂ)
    (hf : ∀ k, f (-k) = f k) :
    ∑ k : ZMod (2 * M + 1), f k =
      f 0 + 2 * ∑ m ∈ Finset.range M, f ((m + 1 : ℕ) : ZMod (2 * M + 1)) := by
  let g : ℕ → ℂ := fun i => f ((i : ℕ) : ZMod (2 * M + 1))
  rw [sum_zmod_eq_sum_range]
  have hsplit : ∑ i ∈ Finset.range (2 * M + 1), g i =
      ∑ i ∈ Finset.range (2 * M), g (i + 1) + g 0 := by
    simpa using Finset.sum_range_succ' g (2 * M)
  have hsplit2 : ∑ i ∈ Finset.range (2 * M), g (i + 1) =
      ∑ i ∈ Finset.range M, g (i + 1) + ∑ i ∈ Finset.range M, g (M + i + 1) := by
    have h := Finset.sum_range_add (fun x => g (x + 1)) M M
    have h2M : M + M = 2 * M := by ring
    rw [h2M] at h
    exact h
  have hsymm : ∑ i ∈ Finset.range M, g (M + i + 1) =
      ∑ i ∈ Finset.range M, g ((M - 1 - i) + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiM : i < M := Finset.mem_range.mp hi
    unfold g
    have hsum : (M + i + 1) + ((M - 1 - i) + 1) = 2 * M + 1 := by omega
    have hcast : (((M + i + 1 : ℕ) : ZMod (2 * M + 1)) +
        (((M - 1 - i) + 1 : ℕ) : ZMod (2 * M + 1))) = 0 := by
      rw [← Nat.cast_add, hsum]
      simp
    have hneg : (((M + i + 1 : ℕ) : ZMod (2 * M + 1))) =
        - (((M - 1 - i) + 1 : ℕ) : ZMod (2 * M + 1)) := by
      rw [eq_neg_iff_add_eq_zero]
      exact hcast
    rw [hneg, hf]
  have hreflect : ∑ i ∈ Finset.range M, g ((M - 1 - i) + 1) =
      ∑ i ∈ Finset.range M, g (i + 1) := by
    have h := Finset.sum_range_reflect (fun j => g (j + 1)) M
    exact h
  have hg0 : g 0 = f 0 := by simp [g]
  rw [hsplit, hsplit2, hsymm, hreflect, hg0]
  ring

lemma trace_heat (s β : ℝ) :
    LinearMap.trace ℂ (V N) (heat N s β) =
      ∑ k : ZMod N, (Real.exp (-β * (lam N k) ^ s) : ℂ) := by
  rw [trace_eq_sum_repr]
  apply Finset.sum_congr rfl
  intro k hk
  rw [heat_eb, LinearEquiv.map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

end B0504

namespace B0504

variable {N : ℕ} [NeZero N]

lemma trace_heat_odd (M : ℕ) (s β : ℝ) (hs : 0 < s) :
    LinearMap.trace ℂ (V (2 * M + 1)) (heat (2 * M + 1) s β) =
      (1 : ℂ) + 2 * ∑ m ∈ Finset.range M,
        (Real.exp (-β * (lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1))) ^ s) : ℂ) := by
  rw [trace_heat]
  have hf : ∀ k : ZMod (2 * M + 1),
      (Real.exp (-β * (lam (2 * M + 1) (-k)) ^ s) : ℂ) =
      (Real.exp (-β * (lam (2 * M + 1) k) ^ s) : ℂ) := by
    intro k; rw [lam_neg]
  rw [sum_zmod_odd M (fun k => (Real.exp (-β * (lam (2 * M + 1) k) ^ s) : ℂ)) hf]
  congr 1
  · have h0 : lam (2 * M + 1) 0 = 0 := lam_zero _
    simp [h0, Real.zero_rpow (ne_of_gt hs)]

/-! ### The determinant identities -/

lemma lam_eq_factor (k : ZMod N) :
    (lam N k : ℂ) =
      (1 - ZMod.stdAddChar k) * (1 - ZMod.stdAddChar (-k)) := by
  rw [lam_eq_complex]
  have hmul : ZMod.stdAddChar k * ZMod.stdAddChar (-k) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  ring_nf
  rw [hmul]
  ring

lemma stdAddChar_eq_prim_pow (m : ℕ) :
    ZMod.stdAddChar ((m : ℕ) : ZMod N) =
      (Complex.exp (2 * Real.pi * Complex.I / (N : ℝ))) ^ m := by
  rw [stdAddChar_apply_exp_nat]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

lemma prod_zmod_erase_eq_prod_range (g : ZMod N → ℂ) :
    ∏ k ∈ Finset.univ.erase (0 : ZMod N), g k =
      ∏ m ∈ Finset.range (N - 1), g ((m + 1 : ℕ) : ZMod N) := by
  symm
  refine Finset.prod_bij (s := Finset.range (N - 1)) (t := Finset.univ.erase (0 : ZMod N))
    (f := fun m : ℕ => g ((m + 1 : ℕ) : ZMod N)) (g := g)
    (fun m _ => ((m + 1 : ℕ) : ZMod N)) ?_ ?_ ?_ ?_
  · intro m hm
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hzero
    have hmN : m + 1 < N := by
      have := Finset.mem_range.mp hm
      omega
    have hval : (((m + 1 : ℕ) : ZMod N)).val = m + 1 := ZMod.val_cast_of_lt hmN
    rw [hzero, ZMod.val_zero] at hval
    omega
  · intro m1 hm1 m2 hm2 heq
    have h1 : m1 + 1 < N := by have := Finset.mem_range.mp hm1; omega
    have h2 : m2 + 1 < N := by have := Finset.mem_range.mp hm2; omega
    have h := congrArg ZMod.val heq
    rw [ZMod.val_cast_of_lt h1, ZMod.val_cast_of_lt h2] at h
    omega
  · intro k hk
    have hk0 : k ≠ 0 := by
      have := Finset.mem_erase.mp hk
      exact this.1
    have hkval : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 ((ZMod.val_eq_zero k).mp h))
    have hklt : k.val < N := ZMod.val_lt k
    refine ⟨k.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k.val)]
    exact ZMod.natCast_zmod_val k
  · intro m hm; rfl

lemma prod_one_sub_stdAddChar (M : ℕ) :
    ∏ k ∈ Finset.univ.erase (0 : ZMod (2 * M + 1)), (1 - ZMod.stdAddChar k) =
      ((2 * M + 1 : ℕ) : ℂ) := by
  rw [prod_zmod_erase_eq_prod_range]
  have hμ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((2 * M + 1 : ℕ) : ℝ)))
      (2 * M + 1) := by
    have h0 : 2 * M + 1 ≠ 0 := by omega
    have h := Complex.isPrimitiveRoot_exp (2 * M + 1) h0
    simpa using h
  have h := hμ.prod_one_sub_pow_eq_order (n := 2 * M)
  have hN : 2 * M + 1 = (2 * M) + 1 := by ring
  -- rewrite product over range (2M+1-1)=range (2M)
  have hrange : 2 * M + 1 - 1 = 2 * M := by omega
  rw [hrange]
  calc ∏ m ∈ Finset.range (2 * M), (1 - ZMod.stdAddChar ((m + 1 : ℕ) : ZMod (2 * M + 1)))
      = ∏ m ∈ Finset.range (2 * M),
          (1 - (Complex.exp (2 * Real.pi * Complex.I / ((2 * M + 1 : ℕ) : ℝ))) ^ (m + 1)) := by
        apply Finset.prod_congr rfl
        intro m hm
        rw [stdAddChar_eq_prim_pow]
    _ = ((2 * M : ℕ) : ℂ) + 1 := h
    _ = ((2 * M + 1 : ℕ) : ℂ) := by push_cast; ring

lemma prod_lam_real (M : ℕ) :
    ∏ k ∈ Finset.univ.erase (0 : ZMod (2 * M + 1)), lam (2 * M + 1) k =
      ((2 * M + 1 : ℝ)) ^ 2 := by
  apply Complex.ofReal_injective
  have hcast : ((∏ k ∈ Finset.univ.erase (0 : ZMod (2 * M + 1)), lam (2 * M + 1) k : ℝ) : ℂ) =
      ∏ k ∈ Finset.univ.erase (0 : ZMod (2 * M + 1)), (lam (2 * M + 1) k : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  have hfactor : ∀ k : ZMod (2 * M + 1),
      (lam (2 * M + 1) k : ℂ) =
        (1 - ZMod.stdAddChar k) * (1 - ZMod.stdAddChar (-k)) :=
    fun k => lam_eq_factor k
  simp_rw [hfactor, Finset.prod_mul_distrib]
  have h2 : ∏ k ∈ Finset.univ.erase (0 : ZMod (2 * M + 1)), (1 - ZMod.stdAddChar (-k)) =
      ∏ k ∈ Finset.univ.erase (0 : ZMod (2 * M + 1)), (1 - ZMod.stdAddChar k) := by
    apply Finset.prod_bij (fun k _ => -k)
    · intro k hk
      exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩
    · intro k1 hk1 k2 hk2 h
      simpa using congrArg Neg.neg h
    · intro k hk
      refine ⟨-k, ?_, ?_⟩
      · exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩
      · simp
    · intro k hk; simp
  rw [h2, prod_one_sub_stdAddChar]
  push_cast
  ring

/-- The prime determinant `det'((L_N)^s) = ∏_{k≠0} λ_k^s`. -/
def detPrime (N : ℕ) [NeZero N] (s : ℝ) : ℝ :=
  ∏ k ∈ Finset.univ.erase (0 : ZMod N), (lam N k) ^ s

lemma Finset.prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
      rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma detPrime_eq (M : ℕ) (s : ℝ) :
    detPrime (2 * M + 1) s = ((2 * M + 1 : ℝ)) ^ (2 * s) := by
  unfold detPrime
  have hnonneg : ∀ k ∈ Finset.univ.erase (0 : ZMod (2 * M + 1)),
      0 ≤ lam (2 * M + 1) k := by
    intro k hk; exact lam_nonneg _ k
  rw [Finset.prod_rpow_nonneg _ _ hnonneg s]
  rw [prod_lam_real]
  have hNpos : (0 : ℝ) ≤ (2 * M + 1 : ℝ) := by positivity
  have hx2 : ((2 * M + 1 : ℝ)) ^ 2 = ((2 * M + 1 : ℝ)) ^ (2 : ℝ) :=
    (Real.rpow_natCast ((2 * M + 1 : ℝ)) 2).symm
  rw [hx2]
  exact (Real.rpow_mul hNpos 2 s).symm

end B0504

namespace B0504

variable {N : ℕ} [NeZero N]

/-! ### Even-cycle obstruction -/

lemma lam_le_four (N : ℕ) [NeZero N] (k : ZMod N) : lam N k ≤ 4 := by
  unfold lam
  have h := Real.sin_sq_le_one (Real.pi * (k.val : ℝ) / (N : ℝ))
  nlinarith

lemma lam_eq_four_iff (K : ℕ) (hK : 0 < K) [NeZero (2 * K)] (k : ZMod (2 * K)) :
    lam (2 * K) k = 4 ↔ k = (K : ZMod (2 * K)) := by
  constructor
  · intro h
    unfold lam at h
    have hsin_sq : (Real.sin (Real.pi * (k.val : ℝ) / ((2 * K : ℕ) : ℝ))) ^ 2 = 1 := by
      nlinarith
    have hsin : Real.sin (Real.pi * (k.val : ℝ) / ((2 * K : ℕ) : ℝ)) = 1 ∨
        Real.sin (Real.pi * (k.val : ℝ) / ((2 * K : ℕ) : ℝ)) = -1 := sq_eq_one_iff.mp hsin_sq
    have hval_lt : k.val < 2 * K := ZMod.val_lt k
    have h2Kpos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by positivity
    rcases hsin with h1 | h1
    · rw [Real.sin_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hx_eq : Real.pi * (k.val : ℝ) / ((2 * K : ℕ) : ℝ) =
          Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := hn.symm
      have h2Kcast : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hEq : (k.val : ℝ) = (K : ℝ) + (n : ℝ) * (4 * (K : ℝ)) := by
        rw [h2Kcast] at hx_eq
        field_simp [Real.pi_ne_zero, hKposR.ne'] at hx_eq
        nlinarith [hx_eq]
      have hn0 : n = 0 := by
        by_contra hn0
        rcases lt_or_gt_of_ne hn0 with hlt | hgt
        · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          have hk0 : (0 : ℝ) ≤ k.val := by positivity
          have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
          have : (k.val : ℝ) ≤ -3 * (K : ℝ) := by nlinarith
          nlinarith
        · have hnr : (n : ℝ) ≥ 1 := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
          have hklt : (k.val : ℝ) < (2 * K : ℝ) := by exact_mod_cast hval_lt
          have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
          have : (k.val : ℝ) ≥ 5 * (K : ℝ) := by nlinarith
          nlinarith
      subst hn0
      have hkval : k.val = K := by
        have : (k.val : ℝ) = (K : ℝ) := by simpa using hEq
        exact_mod_cast this
      rw [← ZMod.natCast_zmod_val k, hkval]
    · exfalso
      rw [Real.sin_eq_neg_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hx_eq : Real.pi * (k.val : ℝ) / ((2 * K : ℕ) : ℝ) =
          -(Real.pi / 2) + (n : ℝ) * (2 * Real.pi) := hn.symm
      have h2Kcast : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hEq : (k.val : ℝ) = -(K : ℝ) + (n : ℝ) * (4 * (K : ℝ)) := by
        rw [h2Kcast] at hx_eq
        field_simp [Real.pi_ne_zero, hKposR.ne'] at hx_eq
        nlinarith [hx_eq]
      have hle : (0 : ℝ) ≤ k.val := by positivity
      have hlt : (k.val : ℝ) < (2 * K : ℝ) := by exact_mod_cast hval_lt
      rcases le_or_gt n 0 with hnle | hngt
      · have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast hnle
        have : (k.val : ℝ) ≤ -(K : ℝ) := by nlinarith
        nlinarith
      · have hnr : (n : ℝ) ≥ 1 := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
        have : (k.val : ℝ) ≥ 3 * (K : ℝ) := by nlinarith
        nlinarith
  · intro hk
    subst hk
    unfold lam
    have hval : ((K : ℕ) : ZMod (2 * K)).val = K := by
      rw [ZMod.val_cast_of_lt (by omega)]
    rw [hval]
    have harg : Real.pi * (K : ℝ) / ((2 * K : ℕ) : ℝ) = Real.pi / 2 := by
      have h2K : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      rw [h2K]
      field_simp
    rw [harg, Real.sin_pi_div_two]
    norm_num

lemma lam_lt_four (K : ℕ) (hK : 0 < K) [NeZero (2 * K)] (k : ZMod (2 * K))
    (hk : k ≠ (K : ZMod (2 * K))) : lam (2 * K) k < 4 := by
  have hle := lam_le_four (N := 2 * K) k
  have hne : lam (2 * K) k ≠ 4 := fun h => hk ((lam_eq_four_iff K hK k).mp h)
  exact lt_of_le_of_ne hle hne

lemma rpow_lam_eq_four (K : ℕ) (hK : 0 < K) [NeZero (2 * K)] (s : ℝ) (hs : 0 < s) (k : ZMod (2 * K)) :
    (lam (2 * K) k) ^ s = (4 : ℝ) ^ s ↔ k = (K : ZMod (2 * K)) := by
  constructor
  · intro h
    by_contra hk
    have hlt := lam_lt_four K hK k hk
    have h0 : 0 ≤ lam (2 * K) k := lam_nonneg _ k
    have hlt2 : (lam (2 * K) k) ^ s < (4 : ℝ) ^ s :=
      (Real.rpow_lt_rpow_iff h0 (by norm_num) hs).mpr hlt
    linarith
  · intro hk
    rw [hk]
    rw [(lam_eq_four_iff K hK (K : ZMod (2 * K))).mpr rfl]

lemma dft_sum_smul_e (a : ZMod N → ℂ) (l : ZMod N) :
    DFT N (∑ k : ZMod N, a k • e k) l = (N : ℂ) * a l := by
  have hsum : DFT N (∑ k : ZMod N, a k • e k) l =
      ∑ k : ZMod N, DFT N (a k • e k) l := by
    rw [map_sum, Finset.sum_apply]
  rw [hsum]
  have hterm : ∀ k : ZMod N, DFT N (a k • e k) l =
      if k = l then (N : ℂ) * a k else 0 := by
    intro k
    rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, dft_e]
    by_cases hkl : k = l
    · subst hkl; simp [mul_comm]
    · have hlk : l ≠ k := Ne.symm hkl
      simp [hlk, hkl]
  simp_rw [hterm]
  rw [Finset.sum_eq_single l]
  · simp [mul_comm]
  · intro k hk hkl
    simp [hkl]
  · intro hl; simp at hl

lemma fracLap_eigenspace_simple (K : ℕ) (hK : 0 < K) [NeZero (2 * K)] (s : ℝ) (hs : 0 < s)
    (x : V (2 * K)) (hx : fracLap (2 * K) s x = (((4 : ℝ) ^ s : ℝ) : ℂ) • x) :
    ∃ c : ℂ, x = c • e ((K : ℕ) : ZMod (2 * K)) := by
  let N : ℕ := 2 * K
  haveI : NeZero N := ⟨by dsimp [N]; omega⟩
  let c : ZMod N → ℂ := fun k => ((N : ℂ)⁻¹) * DFT N x k
  have hNzero : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- expansion of x
  have hxsum : x = ∑ k : ZMod N, c k • e k := eq_sum_fourier x
  -- fracLap expansion via diag_apply
  have hfrac : fracLap N s x =
      ∑ k : ZMod N, (c k * (((lam N k) ^ s : ℝ) : ℂ)) • e k := by
    change Diag (fun k : ZMod N => (((lam N k) ^ s : ℝ) : ℂ)) x = _
    rw [diag_apply]
  have hDFTeq : ∀ l : ZMod N,
      (N : ℂ) * (c l * (((lam N l) ^ s : ℝ) : ℂ)) =
        (((4 : ℝ) ^ s : ℝ) : ℂ) * ((N : ℂ) * c l) := by
    intro l
    have h := congrArg (fun u : V N => DFT N u l) hx
    -- h : DFT (fracLap x) l = DFT ((4^s) • x) l
    have hL : DFT N (fracLap N s x) l =
        (N : ℂ) * (c l * (((lam N l) ^ s : ℝ) : ℂ)) := by
      rw [hfrac]
      rw [dft_sum_smul_e]
    have hR : DFT N (((((4 : ℝ) ^ s : ℝ) : ℂ)) • x) l =
        (((4 : ℝ) ^ s : ℝ) : ℂ) * ((N : ℂ) * c l) := by
      rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      -- DFT x l = N * c l
      dsimp [c]
      field_simp
    rw [hL, hR] at h
    exact h
  have hc_zero : ∀ l : ZMod N, l ≠ ((K : ℕ) : ZMod N) → c l = 0 := by
    intro l hl
    have heq := hDFTeq l
    have hN : (N : ℂ) ≠ 0 := hNzero
    have hcancel : c l * (((lam N l) ^ s : ℝ) : ℂ) =
        (((4 : ℝ) ^ s : ℝ) : ℂ) * c l := by
      have := heq
      field_simp [hN] at this
      linear_combination this
    have hrne : (lam (2 * K) l) ^ s ≠ (4 : ℝ) ^ s := by
      intro h
      exact hl ((rpow_lam_eq_four K hK s hs l).mp h)
    have hcastne : (((lam N l) ^ s : ℝ) : ℂ) - (((4 : ℝ) ^ s : ℝ) : ℂ) ≠ 0 := by
      intro h
      apply hrne
      apply Complex.ofReal_injective
      exact sub_eq_zero.mp (by simpa using h)
    have hprod : c l * ((((lam N l) ^ s : ℝ) : ℂ) - (((4 : ℝ) ^ s : ℝ) : ℂ)) = 0 := by
      rw [mul_sub, hcancel]; ring
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · exfalso; exact hcastne h
  refine ⟨c ((K : ℕ) : ZMod N), ?_⟩
  calc x = ∑ l : ZMod N, c l • e l := hxsum
    _ = c ((K : ℕ) : ZMod N) • e ((K : ℕ) : ZMod N) := by
        refine Finset.sum_eq_single ((K : ℕ) : ZMod N) ?_ ?_
        · intro l hl hlk
          rw [hc_zero l hlk, zero_smul]
        · intro hmem; simp at hmem

lemma e_ne_zero (k : ZMod N) : e k ≠ 0 := by
  intro h
  have := congrArg (fun f : V N => f 0) h
  simp [e] at this

/-- **Proposition 9 (even-cycle obstruction)**, finite-dimensional form. -/
theorem even_cycle_no_supercharge (K : ℕ) (hK : 0 < K) [NeZero (2 * K)] (s : ℝ) (hs : 0 < s)
    (Q : V (2 * K) →ₗ[ℂ] V (2 * K))
    (hQself : ∀ u v, ip (Q u) v = ip u (Q v))
    (hQ2 : Q.comp Q = fracLap (2 * K) s)
    (hQanti : (refl (2 * K)).comp (Q.comp (refl (2 * K))) = -Q) :
    False := by
  let N : ℕ := 2 * K
  haveI : NeZero N := ⟨by dsimp [N]; omega⟩
  let k0 : ZMod N := ((K : ℕ) : ZMod N)
  have hk0_neg : -k0 = k0 := by
    have hsum : k0 + k0 = 0 := by
      dsimp [k0, N]
      rw [← Nat.cast_add]
      have h : K + K = 2 * K := by ring
      rw [h]
      simp
    exact (eq_neg_iff_add_eq_zero.mpr hsum).symm
  have hrefl_k0 : refl N (e k0) = e k0 := by
    rw [refl_e, hk0_neg]
  have hlam4 : lam N k0 = 4 := (lam_eq_four_iff K hK k0).mpr rfl
  have hfrac_k0 : fracLap N s (e k0) = (((4 : ℝ) ^ s : ℝ) : ℂ) • e k0 := by
    change Diag (fun k : ZMod N => (((lam N k) ^ s : ℝ) : ℂ)) (e k0) = _
    rw [diag_e]
    congr 1
    rw [hlam4]
  -- Q preserves the eigenspace
  have hQcomm : ∀ u : V N, Q (fracLap N s u) = fracLap N s (Q u) := by
    intro u
    rw [← hQ2]
    rfl
  -- eigenvector for 4^s
  have hQk0eig : fracLap N s (Q (e k0)) = (((4 : ℝ) ^ s : ℝ) : ℂ) • Q (e k0) := by
    rw [← hQcomm, hfrac_k0, LinearMap.map_smul]
  obtain ⟨c, hc⟩ := fracLap_eigenspace_simple K hK s hs (Q (e k0)) hQk0eig
  -- anti-commutation with R forces c = 0
  have hanti := congrArg (fun T : V N →ₗ[ℂ] V N => T (e k0)) hQanti
  simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hanti
  rw [hrefl_k0] at hanti
  rw [hc] at hanti
  rw [LinearMap.map_smul, hrefl_k0] at hanti
  -- hanti : c • e k0 = -(c • e k0)
  have hene : e k0 ≠ 0 := e_ne_zero k0
  have hc0 : c = 0 := by
    have h2 : c • e k0 = (-c) • e k0 := by
      simpa [neg_smul] using hanti
    have hsub : (c - (-c)) • e k0 = 0 := by
      rw [sub_smul, h2, sub_self]
    have hscalar : c - (-c) = 0 := by
      have := congrArg (fun f : V N => f 0) hsub
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      have hval : e k0 0 = 1 := by simp [e]
      rw [hval, mul_one] at this
      exact this
    linear_combination hscalar / 2
  rw [hc0, zero_smul] at hc
  -- contradiction: fracLap (e k0) = Q(Q(e k0)) = 0 but equals 4^s e k0 ≠ 0
  have hQ2e : fracLap N s (e k0) = 0 := by
    rw [← hQ2]
    change Q (Q (e k0)) = 0
    rw [hc, LinearMap.map_zero]
  have h4ne : (((4 : ℝ) ^ s : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact ne_of_gt (Real.rpow_pos_of_pos (by norm_num) s)
  have hne0 : (((4 : ℝ) ^ s : ℝ) : ℂ) • e k0 ≠ 0 := by
    intro h
    have := congrArg (fun f : V N => f 0) h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    have hval : e k0 0 = 1 := by simp [e]
    rw [hval, mul_one] at this
    exact h4ne this
  rw [hfrac_k0] at hQ2e
  exact hne0 hQ2e

end B0504

namespace B0504

lemma prod_lam_range (M : ℕ) :
    ∏ m ∈ Finset.range (2 * M),
        lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1)) =
      ((2 * M + 1 : ℝ)) ^ 2 := by
  apply Complex.ofReal_injective
  have hcast1 : ((∏ m ∈ Finset.range (2 * M),
      lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1)) : ℝ) : ℂ) =
      ∏ m ∈ Finset.range (2 * M),
        (lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1)) : ℂ) := by
    push_cast
    rfl
  rw [hcast1]
  have h := prod_zmod_erase_eq_prod_range (N := 2 * M + 1)
    (g := fun k : ZMod (2 * M + 1) => (lam (2 * M + 1) k : ℂ))
  have hN : 2 * M + 1 - 1 = 2 * M := by omega
  rw [hN] at h
  rw [← h]
  have hcast2 : ((∏ k ∈ Finset.univ.erase (0 : ZMod (2 * M + 1)),
      lam (2 * M + 1) k : ℝ) : ℂ) =
      ∏ k ∈ Finset.univ.erase (0 : ZMod (2 * M + 1)),
        (lam (2 * M + 1) k : ℂ) := by
    push_cast
    rfl
  rw [← hcast2, prod_lam_real M]


lemma detPrime_range (M : ℕ) (s : ℝ) :
    ∏ m ∈ Finset.range (2 * M),
        (lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1))) ^ s =
      ((2 * M + 1 : ℝ)) ^ (2 * s) := by
  have hnonneg : ∀ m ∈ Finset.range (2 * M),
      0 ≤ lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1)) := by
    intro m hm
    exact lam_nonneg _ _
  rw [Finset.prod_rpow_nonneg _ _ hnonneg s, prod_lam_range]
  have hNpos : (0 : ℝ) ≤ (2 * M + 1 : ℝ) := by positivity
  have hx2 : ((2 * M + 1 : ℝ)) ^ 2 = ((2 * M + 1 : ℝ)) ^ (2 : ℝ) :=
    (Real.rpow_natCast ((2 * M + 1 : ℝ)) 2).symm
  rw [hx2]
  exact (Real.rpow_mul hNpos 2 s).symm

/-- **B05-04 Theorem 8 (exact finite-dimensional fractional SUSY on an odd cycle)**.
For `N = 2M+1`, the cycle Laplacian `Lap N` has Fourier eigenvectors `e k` with
eigenvalues `lam N k = 4 sin^2(pi k / N)`; the signed spectral square root `Qs M s`
is self-adjoint, odd under the reflection `refl N`, squares to the spectral fractional
Laplacian `fracLap N s`, has `R`-weighted heat trace `1`, partition function
`1 + 2 sum_{k=1}^M exp(-beta lam_k^s)`, and the determinant identities
`prod_{k != 0} lam_k = N^2` and `detPrime N s = N^(2s)`. -/
theorem theorem8_odd_cycle (M : ℕ) (s : ℝ) (hs : 0 < s) :
    (∀ k : ZMod (2 * M + 1),
        Lap (2 * M + 1) (e k) = (lam (2 * M + 1) k : ℂ) • e k) ∧
    (Lap (2 * M + 1) = Diag (fun k : ZMod (2 * M + 1) => (lam (2 * M + 1) k : ℂ))) ∧
    (∀ k : ZMod (2 * M + 1), refl (2 * M + 1) (e k) = e (-k)) ∧
    (∀ u v : V (2 * M + 1), ip (Qs M s u) v = ip u (Qs M s v)) ∧
    ((refl (2 * M + 1)).comp ((Qs M s).comp (refl (2 * M + 1))) = -Qs M s) ∧
    ((Qs M s).comp (Qs M s) = fracLap (2 * M + 1) s) ∧
    (∀ β : ℝ, LinearMap.trace ℂ (V (2 * M + 1))
      ((refl (2 * M + 1)).comp (heat (2 * M + 1) s β)) = 1) ∧
    (∀ β : ℝ, LinearMap.trace ℂ (V (2 * M + 1)) (heat (2 * M + 1) s β) =
      (1 : ℂ) + 2 * ∑ m ∈ Finset.range M,
        (Real.exp (-β * (lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1))) ^ s) : ℂ)) ∧
    (∏ k ∈ Finset.univ.erase (0 : ZMod (2 * M + 1)), lam (2 * M + 1) k =
      ((2 * M + 1 : ℝ)) ^ 2) ∧
    (∏ m ∈ Finset.range (2 * M),
        lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1)) =
      ((2 * M + 1 : ℝ)) ^ 2) ∧
    (detPrime (2 * M + 1) s = ((2 * M + 1 : ℝ)) ^ (2 * s)) ∧
    (∏ m ∈ Finset.range (2 * M),
        (lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1))) ^ s =
      ((2 * M + 1 : ℝ)) ^ (2 * s)) := by
  refine ⟨fun k => lap_e k, lap_eq_Diag, fun k => refl_e k, fun u v => Qs_selfAdjoint M s u v,
    refl_Qs_refl M s, Qs_sq M s hs, fun β => trace_refl_heat M s β hs,
    fun β => trace_heat_odd M s β hs, prod_lam_real M, prod_lam_range M, detPrime_eq M s,
    detPrime_range M s⟩

/-- **B05-04 Proposition 9 (even-cycle obstruction)** (finite-dimensional form).
For `N = 2K` even and `s > 0`, there is no linear operator `Q` on `V_{2K}` that is
self-adjoint, has `Q^2 = (L_N)^s` (the spectral fractional Laplacian `fracLap`),
and satisfies `R Q R = -Q`. -/
theorem prop9_even_cycle_obstruction (K : ℕ) (hK : 0 < K) [NeZero (2 * K)]
    (s : ℝ) (hs : 0 < s) (Q : V (2 * K) →ₗ[ℂ] V (2 * K))
    (hQself : ∀ u v, ip (Q u) v = ip u (Q v))
    (hQ2 : Q.comp Q = fracLap (2 * K) s)
    (hQanti : (refl (2 * K)).comp (Q.comp (refl (2 * K))) = -Q) :
    False :=
  even_cycle_no_supercharge K hK s hs Q hQself hQ2 hQanti

end B0504

#print axioms B0504.theorem8_odd_cycle
#print axioms B0504.prop9_even_cycle_obstruction
#print axioms B0504.even_cycle_no_supercharge
