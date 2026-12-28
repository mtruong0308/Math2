/-
  ==============================================================================
  B05-04, Theorem 2 and Corollary 3: spectrum, parity pairing, Witten index
  ==============================================================================

  Paper (results/funnel_tier1/NEW_THEOREMS.tex, B05-04 section):

  Theorem 2 (spectrum, parity pairing, Witten index).  With e_n^± = (e_n ± e_{-n})/√2
  (n ≥ 1), e_0^+ = e_0, one has R e_n^± = ± e_n^±, R e_0^+ = e_0^+, and for n ≥ 1
      Q_1 e_n^+ = n^s e_n^-,  Q_1 e_n^- = n^s e_n^+,
      Q_2 e_n^+ = -i n^s e_n^-, Q_2 e_n^- = i n^s e_n^+.
  The spectrum of H_s is {0} ∪ {n^{2s} : n = 1,2,...}, with ker H_s = ℂ e_0^+
  one-dimensional (even) and each n^{2s} (n ≥ 1) of multiplicity two, with one even
  and one odd eigenvector.  The Witten supertrace is independent of β > 0 and s > 0:
      Tr(R e^{-β H_s}) = 1.
  Consequently the graded index is ind(Q_1) = 1, supersymmetry is unbroken, and H_s has
  the unique ground state e_0 with energy 0.

  Corollary 3 (equivariant index).  With U_θ e_n = e^{i n θ} e_n,
      Tr(R U_θ e^{-β H_s}) = 1   for every β > 0, s > 0, θ ∈ ℝ/2πℤ.

  ------------------------------------------------------------------------------
  FORMALIZATION CHOICE (stated explicitly; see report.md).

  The Hilbert space L²(T, dx/2π) with its Fourier basis e_n is replaced by its
  Fourier-coefficient model ℓ²(ℤ), i.e. the space of coefficient families
  f : ℤ → ℂ.  All operators of the theorem are diagonal (or the reflection) in this
  basis, so their identities are identities of linear maps on ℤ → ℂ.  The unitary
  identification ℓ²(ℤ) ≅ L²(T) (Plancherel) is NOT formalized here; every statement
  below is an exact statement about the coefficient model, and the dictionary with
  the paper is coefficient-wise.
  ==============================================================================
-/

import Mathlib

set_option maxHeartbeats 800000

noncomputable section

namespace B0504

open scoped BigOperators

/-! ## The coefficient model: integers, signs, absolute values -/

/-- Real sign of an integer: -1, 0 or 1. -/
def sgnZ (n : ℤ) : ℝ := if n < 0 then -1 else if n = 0 then 0 else 1

@[simp] lemma sgnZ_zero : sgnZ 0 = 0 := by simp [sgnZ]

lemma sgnZ_neg {n : ℤ} (hn : n < 0) : sgnZ n = -1 := by unfold sgnZ; simp only [if_pos hn]

lemma sgnZ_pos {n : ℤ} (hn : 0 < n) : sgnZ n = 1 := by
  unfold sgnZ
  simp only [if_neg (by omega : ¬ n < 0), if_neg (by omega : ¬ n = 0)]

lemma sgnZ_ne_zero {n : ℤ} (hn : n ≠ 0) : sgnZ n ≠ 0 := by
  rcases lt_or_gt_of_ne hn with h | h
  · simp [sgnZ_neg h]
  · simp [sgnZ_pos h]

lemma sgnZ_neg_eq (n : ℤ) : sgnZ (-n) = - sgnZ n := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · have h' : 0 < -n := by omega
    rw [sgnZ_neg h, sgnZ_pos h', neg_neg]
  · simp
  · have h' : -n < 0 := by omega
    rw [sgnZ_pos h, sgnZ_neg h']

lemma sgnZ_mul_self (n : ℤ) : sgnZ n * sgnZ n = if n = 0 then 0 else 1 := by
  rcases eq_or_ne n 0 with rfl | h
  · simp
  · rcases lt_or_gt_of_ne h with h' | h'
    · rw [sgnZ_neg h', if_neg h]; norm_num
    · rw [sgnZ_pos h', if_neg h]; norm_num

/-- `|n|^s` for an integer `n`, as a real number. -/
def absPow (s : ℝ) (n : ℤ) : ℝ := |(n : ℝ)| ^ s

lemma absPow_nonneg (s : ℝ) (n : ℤ) : 0 ≤ absPow s n := Real.rpow_nonneg (abs_nonneg _) _

lemma absPow_pos {s : ℝ} {n : ℤ} (hn : n ≠ 0) : 0 < absPow s n := by
  have h : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  exact Real.rpow_pos_of_pos h s

lemma absPow_zero {s : ℝ} (hs : 0 < s) : absPow s 0 = 0 := by
  unfold absPow
  simp [Real.zero_rpow (ne_of_gt hs)]

lemma absPow_neg (s : ℝ) (n : ℤ) : absPow s (-n) = absPow s n := by
  unfold absPow; simp

lemma absPow_two_mul {s : ℝ} (hs : 0 < s) (n : ℤ) :
    absPow s n * absPow s n = (|(n : ℝ)|) ^ (2 * s) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [absPow_zero hs, Real.zero_rpow (by positivity : (2 * s) ≠ 0)]
  · have h : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    unfold absPow
    rw [← Real.rpow_add h, show s + s = 2 * s by ring]

lemma absPow_two_mul_eq_iff {s : ℝ} (hs : 0 < s) {m : ℤ} {n : ℤ} (hn : 0 ≤ n) :
    (|(m : ℝ)|) ^ (2 * s) = (|(n : ℝ)|) ^ (2 * s) ↔ m = n ∨ m = -n := by
  rw [Real.rpow_left_inj (abs_nonneg _) (by positivity) (by positivity : (2 * s) ≠ 0)]
  have hn' : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (by exact_mod_cast hn)
  rw [hn', abs_eq (by exact_mod_cast hn : (0 : ℝ) ≤ n)]
  constructor
  · rintro (h | h)
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · rintro (rfl | rfl)
    · left; simp
    · right; simp

/-- The fractional Dirac symbol `sgn(n)|n|^s`. -/
def diracSymbol (s : ℝ) (n : ℤ) : ℝ := sgnZ n * absPow s n

lemma diracSymbol_neg (s : ℝ) (n : ℤ) : diracSymbol s (-n) = - diracSymbol s n := by
  unfold diracSymbol
  rw [sgnZ_neg_eq, absPow_neg]; ring

lemma diracSymbol_ne_zero {s : ℝ} {n : ℤ} (hn : n ≠ 0) :
    diracSymbol s n ≠ 0 :=
  mul_ne_zero (sgnZ_ne_zero hn) (ne_of_gt (absPow_pos hn))

lemma diracSymbol_sq {s : ℝ} (hs : 0 < s) (n : ℤ) :
    diracSymbol s n * diracSymbol s n = (|(n : ℝ)|) ^ (2 * s) := by
  unfold diracSymbol
  rw [mul_mul_mul_comm, sgnZ_mul_self]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [absPow_zero hs, Real.zero_rpow (by positivity : (2 * s) ≠ 0)]
  · rw [if_neg hn, one_mul, absPow_two_mul hs]

/-! ## Linear operators on the coefficient space -/

/-- Pointwise multiplication operator on coefficient families. -/
def diag (c : ℤ → ℂ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun f n := c n * f n
  map_add' f g := by funext n; simp [mul_add]
  map_smul' a f := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] lemma diag_apply (c : ℤ → ℂ) (f : ℤ → ℂ) (n : ℤ) : diag c f n = c n * f n := rfl

@[simp] lemma diag_comp_diag (c d : ℤ → ℂ) :
    (diag c) * (diag d) = diag (fun n => c n * d n) := by
  ext f n
  simp only [Module.End.mul_apply, diag_apply, mul_assoc]

@[simp] lemma diag_one : diag (fun _ => (1 : ℂ)) = 1 := by
  ext f n; simp [diag]

/-- The spectral fractional Dirac operator `D_s`, with symbol `sgn(n)|n|^s`. -/
def Ds (s : ℝ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) :=
  diag fun n => ((diracSymbol s n : ℝ) : ℂ)

/-- The fractional Laplacian `H_s`, with symbol `|n|^{2s}`. -/
def Hs (s : ℝ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) :=
  diag fun n => (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ)

@[simp] lemma Ds_apply (s : ℝ) (f : ℤ → ℂ) (n : ℤ) :
    Ds s f n = ((diracSymbol s n : ℝ) : ℂ) * f n := rfl

@[simp] lemma Hs_apply (s : ℝ) (f : ℤ → ℂ) (n : ℤ) :
    Hs s f n = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) * f n := rfl

/-- `H_s = D_s²` (the squares agree on every coefficient family). -/
theorem Hs_eq_Ds_mul_Ds {s : ℝ} (hs : 0 < s) : Hs s = Ds s * Ds s := by
  ext f n
  rw [Module.End.mul_apply, Hs_apply, Ds_apply, Ds_apply, ← mul_assoc,
    ← Complex.ofReal_mul, diracSymbol_sq hs]

/-- The reflection `R : (R f)(n) = f(-n)`, i.e. `R e_n = e_{-n}`. -/
def Rop : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun f n := f (-n)
  map_add' f g := by funext n; simp
  map_smul' a f := by funext n; simp

@[simp] lemma Rop_apply (f : ℤ → ℂ) (n : ℤ) : Rop f n = f (-n) := rfl

@[simp] lemma Rop_comp_Rop : Rop * Rop = 1 := by
  ext f n; simp

/-- `R D_s R = -D_s`, equivalently `R D_s = - D_s R`. -/
theorem Rop_mul_Ds (s : ℝ) : Rop * Ds s = - (Ds s * Rop) := by
  ext f n
  have hcast : ((diracSymbol s (-n) : ℝ) : ℂ) = - ((diracSymbol s n : ℝ) : ℂ) := by
    rw [diracSymbol_neg]; simp
  simp only [Module.End.mul_apply, Rop_apply, Ds_apply, LinearMap.neg_apply, Pi.neg_apply]
  rw [hcast]
  ring

/-- The second supercharge `Q_2 = i R D_s`. -/
def Q2 (s : ℝ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) := Complex.I • (Rop * Ds s)

@[simp] lemma Q2_apply (s : ℝ) (f : ℤ → ℂ) (n : ℤ) :
    Q2 s f n = Complex.I * Ds s f (-n) := by
  simp [Q2, Module.End.mul_apply]

/-- `e^{-β H_s}`: the diagonal operator with symbol `exp(-β|n|^{2s})`. -/
def heat (s β : ℝ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) :=
  diag fun n => (((Real.exp (-β * (|(n : ℝ)|) ^ (2 * s))) : ℝ) : ℂ)

@[simp] lemma heat_apply (s β : ℝ) (f : ℤ → ℂ) (n : ℤ) :
    heat s β f n = (((Real.exp (-β * (|(n : ℝ)|) ^ (2 * s))) : ℝ) : ℂ) * f n := rfl

/-- The rotation `U_θ e_n = e^{i n θ} e_n`. -/
def rot (θ : ℝ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) :=
  diag fun n => Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))

@[simp] lemma rot_apply (θ : ℝ) (f : ℤ → ℂ) (n : ℤ) :
    rot θ f n = Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * f n := rfl

/-! ## Standard basis vectors and the even/odd combinations -/

/-- The standard basis coefficient vector `e_n`. -/
def e (n : ℤ) : ℤ → ℂ := Pi.single n (1 : ℂ)

@[simp] lemma e_apply (n m : ℤ) : e n m = if m = n then (1 : ℂ) else 0 :=
  Pi.single_apply n 1 m

@[simp] lemma e_self (n : ℤ) : e n n = 1 := by simp [e_apply]

lemma e_of_ne {n m : ℤ} (h : m ≠ n) : e n m = 0 := by simp [e_apply, h]

lemma e_ne_zero (n : ℤ) : e n ≠ 0 := by
  intro h
  have := congrFun h n
  simp at this

@[simp] lemma Ds_e (s : ℝ) (n : ℤ) :
    Ds s (e n) = ((diracSymbol s n : ℝ) : ℂ) • e n := by
  funext m
  simp only [Ds_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : m = n
  · simp [e_apply, h]
  · simp [e_apply, h]

@[simp] lemma Hs_e (s : ℝ) (n : ℤ) :
    Hs s (e n) = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) • e n := by
  funext m
  simp only [Hs_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : m = n
  · simp [e_apply, h]
  · simp [e_apply, h]

@[simp] lemma Rop_e (n : ℤ) : Rop (e n) = e (-n) := by
  funext m
  simp only [Rop_apply, e_apply]
  by_cases h : m = -n
  · subst h; simp
  · have h' : -m ≠ n := by omega
    simp [h, h']

lemma Q2_e (s : ℝ) (n : ℤ) :
    Q2 s (e n) = (Complex.I * ((diracSymbol s n : ℝ) : ℂ)) • e (-n) := by
  funext m
  simp only [Q2_apply, Ds_apply, e_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : m = -n
  · subst h
    simp only [neg_neg, mul_one, if_true]
  · have h' : -m ≠ n := by omega
    simp [h, h']

/-- `e_n^± = (e_n ± e_{-n})/√2` for `n ≥ 1`. -/
def eP (n : ℤ) : ℤ → ℂ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (e n + e (-n))
def eM (n : ℤ) : ℤ → ℂ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (e n - e (-n))

@[simp] lemma Rop_eP (n : ℤ) : Rop (eP n) = eP n := by
  unfold eP
  rw [map_smul, map_add, Rop_e, Rop_e, neg_neg, add_comm]

@[simp] lemma Rop_eM (n : ℤ) : Rop (eM n) = - eM n := by
  unfold eM
  rw [map_smul, map_sub, Rop_e, Rop_e, neg_neg, ← neg_sub (e n) (e (-n)), smul_neg]

/-! ## The unnormalized even/odd combinations and the parity-pairing formulas -/

/-- `f_n^+ = e_n + e_{-n}` (unnormalized `√2 e_n^+`). -/
def fP (n : ℤ) : ℤ → ℂ := e n + e (-n)
/-- `f_n^- = e_n - e_{-n}` (unnormalized `√2 e_n^-`). -/
def fM (n : ℤ) : ℤ → ℂ := e n - e (-n)

lemma eP_eq (n : ℤ) : eP n = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • fP n := rfl
lemma eM_eq (n : ℤ) : eM n = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • fM n := rfl

@[simp] lemma Rop_fP (n : ℤ) : Rop (fP n) = fP n := by
  unfold fP
  rw [map_add, Rop_e, Rop_e, neg_neg, add_comm]

@[simp] lemma Rop_fM (n : ℤ) : Rop (fM n) = - fM n := by
  unfold fM
  rw [map_sub, Rop_e, Rop_e, neg_neg, ← neg_sub (e n) (e (-n))]

lemma diracSymbol_of_pos {s : ℝ} {n : ℤ} (hn : 1 ≤ n) :
    diracSymbol s n = (n : ℝ) ^ s := by
  unfold diracSymbol absPow
  have hn0 : (0 : ℤ) ≤ n := by omega
  rw [sgnZ_pos (by omega), one_mul, abs_of_nonneg (by exact_mod_cast hn0)]

lemma Hs_coeff_eq (s : ℝ) (n : ℤ) :
    (((|((-n : ℤ) : ℝ)|) ^ (2 * s) : ℝ) : ℂ) = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) := by
  push_cast
  rw [abs_neg]

@[simp] lemma Hs_fP (s : ℝ) (n : ℤ) :
    Hs s (fP n) = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) • fP n := by
  unfold fP
  rw [map_add, Hs_e, Hs_e, Hs_coeff_eq, ← smul_add]

@[simp] lemma Hs_fM (s : ℝ) (n : ℤ) :
    Hs s (fM n) = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) • fM n := by
  unfold fM
  rw [map_sub, Hs_e, Hs_e, Hs_coeff_eq, ← smul_sub]

theorem Ds_fP {s : ℝ} {n : ℤ} (hn : 1 ≤ n) :
    Ds s (fP n) = (((n : ℝ) ^ s : ℝ) : ℂ) • fM n := by
  unfold fP fM
  rw [map_add, Ds_e, Ds_e, diracSymbol_of_pos hn, diracSymbol_neg, diracSymbol_of_pos hn]
  push_cast
  rw [neg_smul, ← sub_eq_add_neg, smul_sub]

theorem Ds_fM {s : ℝ} {n : ℤ} (hn : 1 ≤ n) :
    Ds s (fM n) = (((n : ℝ) ^ s : ℝ) : ℂ) • fP n := by
  unfold fP fM
  rw [map_sub, Ds_e, Ds_e, diracSymbol_of_pos hn, diracSymbol_neg, diracSymbol_of_pos hn]
  push_cast
  rw [neg_smul, sub_neg_eq_add, ← smul_add]

theorem Q2_fP {s : ℝ} {n : ℤ} (hn : 1 ≤ n) :
    Q2 s (fP n) = (-(Complex.I * (((n : ℝ) ^ s : ℝ) : ℂ))) • fM n := by
  unfold Q2
  rw [LinearMap.smul_apply, Module.End.mul_apply, Ds_fP hn, map_smul, Rop_fM,
    smul_smul, smul_neg, neg_smul]

theorem Q2_fM {s : ℝ} {n : ℤ} (hn : 1 ≤ n) :
    Q2 s (fM n) = (Complex.I * (((n : ℝ) ^ s : ℝ) : ℂ)) • fP n := by
  unfold Q2
  rw [LinearMap.smul_apply, Module.End.mul_apply, Ds_fM hn, map_smul, Rop_fP, smul_smul]

/-! ## Theorem 2: parity pairing for `e_n^± = (e_n ± e_{-n})/√2` -/

theorem Ds_eP {s : ℝ} {n : ℤ} (hn : 1 ≤ n) :
    Ds s (eP n) = (((n : ℝ) ^ s : ℝ) : ℂ) • eM n := by
  rw [eP_eq, eM_eq, map_smul, Ds_fP hn, smul_smul, smul_smul, mul_comm]

theorem Ds_eM {s : ℝ} {n : ℤ} (hn : 1 ≤ n) :
    Ds s (eM n) = (((n : ℝ) ^ s : ℝ) : ℂ) • eP n := by
  rw [eP_eq, eM_eq, map_smul, Ds_fM hn, smul_smul, smul_smul, mul_comm]

theorem Q2_eP {s : ℝ} {n : ℤ} (hn : 1 ≤ n) :
    Q2 s (eP n) = (-(Complex.I * (((n : ℝ) ^ s : ℝ) : ℂ))) • eM n := by
  rw [eP_eq, eM_eq, map_smul, Q2_fP hn, smul_smul, smul_smul, mul_comm]

theorem Q2_eM {s : ℝ} {n : ℤ} (hn : 1 ≤ n) :
    Q2 s (eM n) = (Complex.I * (((n : ℝ) ^ s : ℝ) : ℂ)) • eP n := by
  rw [eP_eq, eM_eq, map_smul, Q2_fM hn, smul_smul, smul_smul, mul_comm]

@[simp] lemma Hs_eP {s : ℝ} (n : ℤ) :
    Hs s (eP n) = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) • eP n := by
  rw [eP_eq, map_smul, Hs_fP, smul_smul, smul_smul, mul_comm]

@[simp] lemma Hs_eM {s : ℝ} (n : ℤ) :
    Hs s (eM n) = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) • eM n := by
  rw [eM_eq, map_smul, Hs_fM, smul_smul, smul_smul, mul_comm]

/-! ## Theorem 2: spectrum of `H_s` and kernel of `D_s` -/

theorem Ds_kernel {s : ℝ} (_hs : 0 < s) (f : ℤ → ℂ) :
    Ds s f = 0 ↔ f = f 0 • e 0 := by
  constructor
  · intro h
    funext m
    by_cases hm : m = 0
    · subst hm
      simp [e_apply]
    · have hcoef : ((diracSymbol s m : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast diracSymbol_ne_zero (s := s) hm
      have hfm : f m = 0 := by
        have hm0 := congrFun h m
        simp only [Ds_apply, Pi.zero_apply] at hm0
        exact (mul_eq_zero.mp hm0).resolve_left hcoef
      simp [e_apply, hm, hfm]
  · intro hf
    rw [hf]
    funext m
    by_cases hm : m = 0
    · subst hm
      simp [diracSymbol]
    · simp [e_apply, hm]

theorem Hs_kernel {s : ℝ} (hs : 0 < s) (f : ℤ → ℂ) :
    Hs s f = 0 ↔ f = f 0 • e 0 := by
  constructor
  · intro h
    funext m
    by_cases hm : m = 0
    · subst hm
      simp [e_apply]
    · have hpos : (0 : ℝ) < |(m : ℝ)| ^ (2 * s) :=
        Real.rpow_pos_of_pos (abs_pos.mpr (by exact_mod_cast hm)) _
      have hcoef : (((|(m : ℝ)|) ^ (2 * s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hfm : f m = 0 := by
        have hm0 := congrFun h m
        simp only [Hs_apply, Pi.zero_apply] at hm0
        exact (mul_eq_zero.mp hm0).resolve_left hcoef
      simp [e_apply, hm, hfm]
  · intro hf
    rw [hf]
    funext m
    by_cases hm : m = 0
    · subst hm
      simp [e_apply, Real.zero_rpow (by positivity : (2 * s) ≠ 0)]
    · simp [e_apply, hm]

/-- Every nonzero eigenvalue of `H_s` on the coefficient space is `|n|^{2s}`. -/
theorem Hs_eigenvalue {s : ℝ} (_hs : 0 < s) {f : ℤ → ℂ} {lam : ℂ} (hf : f ≠ 0)
    (h : Hs s f = lam • f) : ∃ n : ℤ, lam = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) := by
  obtain ⟨m, hm⟩ : ∃ m, f m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (funext fun m => by simpa using hcon m)
  refine ⟨m, ?_⟩
  have hm0 := congrFun h m
  simp only [Hs_apply, Pi.smul_apply, smul_eq_mul] at hm0
  exact (mul_right_cancel₀ hm hm0).symm

/-- The `|n|^{2s}`-eigenspace of `H_s` is exactly `span{e_n, e_{-n}}` (multiplicity 2). -/
theorem Hs_eigenspace {s : ℝ} (hs : 0 < s) {n : ℤ} (hn : 1 ≤ n) (f : ℤ → ℂ)
    (h : Hs s f = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) • f) :
    f = f n • e n + f (-n) • e (-n) := by
  funext m
  have hm := congrFun h m
  simp only [Hs_apply, Pi.smul_apply, smul_eq_mul] at hm
  by_cases hmn : m = n
  · subst hmn
    have hne' : m ≠ -m := by omega
    simp [e_apply, hne']
  · by_cases hmneg : m = -n
    · subst hmneg
      have hne' : -n ≠ n := by omega
      simp [e_apply, hne']
    · have hne : (|(m : ℝ)|) ^ (2 * s) ≠ (|(n : ℝ)|) ^ (2 * s) := by
        intro heq
        rcases (absPow_two_mul_eq_iff hs (m := m) (n := n) (by omega)).mp heq with h' | h'
        · exact hmn h'
        · exact hmneg h'
      have hcoef : (((|(m : ℝ)|) ^ (2 * s) : ℝ) : ℂ) - (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) ≠ 0 := by
        intro hz
        have hz' : ((|(m : ℝ)|) ^ (2 * s) : ℝ) = (|(n : ℝ)|) ^ (2 * s) := by
          have := sub_eq_zero.mp hz
          exact_mod_cast this
        exact hne hz'
      have hfm : f m = 0 := by
        have hzero : ((((|(m : ℝ)|) ^ (2 * s) : ℝ) : ℂ) - ((|(n : ℝ)|) ^ (2 * s) : ℝ)) * f m = 0 := by
          rw [sub_mul, hm, sub_self]
        exact (mul_eq_zero.mp hzero).resolve_left hcoef
      simp [e_apply, hmn, hmneg, hfm]

/-- Theorem 2, spectrum clause: the spectrum of `H_s` is `{0} ∪ {n^{2s} : n ≥ 1}`, the
zero eigenspace is one-dimensional (`ℂ e_0^+`), and every `n^{2s}` (`n ≥ 1`) has
multiplicity two with one even and one odd eigenvector. -/
theorem theorem2_spectrum {s : ℝ} (hs : 0 < s) :
    (∀ f : ℤ → ℂ, Hs s f = 0 ↔ f = f 0 • e 0) ∧
    (∀ (f : ℤ → ℂ) (lam : ℂ), Hs s f = lam • f → f ≠ 0 →
      ∃ n : ℤ, lam = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ)) ∧
    (∀ (n : ℤ), 1 ≤ n → ∀ f : ℤ → ℂ,
      Hs s f = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) • f →
      f = f n • e n + f (-n) • e (-n)) ∧
    (∀ n : ℤ, 1 ≤ n →
      Rop (eP n) = eP n ∧ Rop (eM n) = - eM n ∧
      Hs s (eP n) = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) • eP n ∧
      Hs s (eM n) = (((|(n : ℝ)|) ^ (2 * s) : ℝ) : ℂ) • eM n ∧
      eP n ≠ 0 ∧ eM n ≠ 0) := by
  refine ⟨Hs_kernel hs, fun f lam h hf => Hs_eigenvalue hs hf h, fun n hn f h => Hs_eigenspace hs hn f h,
    fun n hn => ⟨Rop_eP n, Rop_eM n, Hs_eP n, Hs_eM n, ?_, ?_⟩⟩
  · -- eP n ≠ 0
    intro h
    have h1 := congrFun h n
    rw [eP_eq] at h1
    simp only [fP, Pi.smul_apply, Pi.add_apply, e_apply, if_true, smul_eq_mul] at h1
    have hne : n ≠ -n := by omega
    simp [hne] at h1
  · intro h
    have h1 := congrFun h n
    rw [eM_eq] at h1
    simp only [fM, Pi.smul_apply, Pi.sub_apply, e_apply, if_true, smul_eq_mul] at h1
    have hne : n ≠ -n := by omega
    simp [hne] at h1

/-! ## Theorem 2: the Witten supertrace and the graded index -/

/-- Coefficient-space pairing `⟨f, g⟩ = Σ_n conj(f n) · g n`. -/
def ip (f g : ℤ → ℂ) : ℂ := ∑' n : ℤ, (starRingEnd ℂ (f n)) * g n

lemma ip_e (n : ℤ) (g : ℤ → ℂ) : ip (e n) g = g n := by
  unfold ip
  rw [tsum_eq_single n]
  · simp
  · intro m hm
    simp [e_apply, hm]

/-- The supertrace `Tr(R e^{-β H_s})`, computed as the sum of the diagonal matrix
elements `⟨e_n, R e^{-β H_s} e_n⟩` in the Fourier basis. -/
def supertrace (s β : ℝ) : ℂ := ∑' n : ℤ, ip (e n) (Rop (heat s β (e n)))

lemma supertrace_term {s : ℝ} (hs : 0 < s) (β : ℝ) (n : ℤ) :
    ip (e n) (Rop (heat s β (e n))) = if n = 0 then 1 else 0 := by
  rw [ip_e]
  by_cases hn : n = 0
  · subst hn
    simp [heat_apply, e_apply, Real.zero_rpow (by positivity : (2 * s) ≠ 0)]
  · have h1 : -n ≠ n := by omega
    simp [heat_apply, e_apply, h1, hn]

/-- Theorem 2, Witten-index clause: `Tr(R e^{-β H_s}) = 1` for every `β > 0`, `s > 0`. -/
theorem theorem2_supertrace_eq_one {s β : ℝ} (hs : 0 < s) (_hβ : 0 < β) :
    supertrace s β = 1 := by
  unfold supertrace
  simp_rw [supertrace_term hs β]
  simp [tsum_ite_eq]

/-- The graded zero-mode dimensions: the even kernel of `Q_1 = D_s` is `ℂ e_0`, the odd
kernel is `0`. -/
theorem theorem2_graded_kernel {s : ℝ} (hs : 0 < s) :
    (∀ f : ℤ → ℂ, Ds s f = 0 → Rop f = f → f = f 0 • e 0) ∧
    (∀ f : ℤ → ℂ, Ds s f = 0 → Rop f = -f → f = 0) ∧
    (∀ c : ℂ, Ds s (c • e 0) = 0 ∧ Rop (c • e 0) = c • e 0) ∧
    (∀ f : ℤ → ℂ, Ds s f = 0 → Rop f = f → f ≠ 0 → f 0 ≠ 0) := by
  refine ⟨fun f h0 _ => (Ds_kernel hs f).mp h0, ?_, ?_, ?_⟩
  · intro f h0 hR
    have hf : f = f 0 • e 0 := (Ds_kernel hs f).mp h0
    have hRf : Rop f = f := by
      rw [hf, map_smul, Rop_e]
      simp
    have hneg : f = -f := hRf.symm.trans hR
    have hf2 : f + f = 0 := by
      have h := neg_add_cancel f
      rwa [← hneg] at h
    have htwo : (2 : ℂ) • f = 0 := by rw [two_smul]; exact hf2
    rcases smul_eq_zero.mp htwo with h' | h'
    · exact absurd h' two_ne_zero
    · exact h'
  · intro c
    constructor
    · rw [Ds_kernel hs]
      simp
    · rw [map_smul, Rop_e]
      simp
  · intro f h0 _ hf0 h
    apply hf0
    rw [(Ds_kernel hs f).mp h0, h]
    simp

/-- Theorem 2, parity-pairing clauses, bundled. -/
theorem theorem2_parity_pairing {s : ℝ} {n : ℤ} (hn : 1 ≤ n) :
    Rop (eP n) = eP n ∧ Rop (eM n) = - eM n ∧
    Ds s (eP n) = (((n : ℝ) ^ s : ℝ) : ℂ) • eM n ∧
    Ds s (eM n) = (((n : ℝ) ^ s : ℝ) : ℂ) • eP n ∧
    Q2 s (eP n) = (-(Complex.I * (((n : ℝ) ^ s : ℝ) : ℂ))) • eM n ∧
    Q2 s (eM n) = (Complex.I * (((n : ℝ) ^ s : ℝ) : ℂ)) • eP n :=
  ⟨Rop_eP n, Rop_eM n, Ds_eP hn, Ds_eM hn, Q2_eP hn, Q2_eM hn⟩

/-! ## Corollary 3: the equivariant index -/

/-- `Tr(R U_θ e^{-β H_s})`, computed as a sum of diagonal matrix elements. -/
def supertraceRot (s β θ : ℝ) : ℂ :=
  ∑' n : ℤ, ip (e n) (Rop (rot θ (heat s β (e n))))

lemma supertraceRot_term {s : ℝ} (hs : 0 < s) (β θ : ℝ) (n : ℤ) :
    ip (e n) (Rop (rot θ (heat s β (e n)))) = if n = 0 then 1 else 0 := by
  rw [ip_e]
  by_cases hn : n = 0
  · subst hn
    simp [rot_apply, heat_apply, e_apply, Real.zero_rpow (by positivity : (2 * s) ≠ 0)]
  · have h1 : -n ≠ n := by omega
    simp [rot_apply, heat_apply, e_apply, h1, hn]

/-- Corollary 3 (equivariant index): `Tr(R U_θ e^{-β H_s}) = 1` for every `β > 0`,
`s > 0` and `θ`. -/
theorem corollary3_equivariant_trace_eq_one {s β θ : ℝ} (hs : 0 < s) (_hβ : 0 < β) :
    supertraceRot s β θ = 1 := by
  unfold supertraceRot
  simp_rw [supertraceRot_term hs β θ]
  simp [tsum_ite_eq]

/-! ## Axiom audit -/

#print axioms B0504.theorem2_parity_pairing
#print axioms B0504.theorem2_spectrum
#print axioms B0504.theorem2_supertrace_eq_one
#print axioms B0504.theorem2_graded_kernel
#print axioms B0504.corollary3_equivariant_trace_eq_one
#print axioms B0504.Hs_eq_Ds_mul_Ds
#print axioms B0504.Rop_mul_Ds

end B0504
