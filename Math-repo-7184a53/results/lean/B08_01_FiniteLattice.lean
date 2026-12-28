/-
  ==============================================================================
  B08_01_FiniteLattice.lean

  Swarm smy6knuxp, member m1 (direction d3).

  Self-contained Lean 4 formalization (import Mathlib only) of the finite-lattice
  algebraic core of report B08-01:

  * paper Corollary 1.2 (exact trace identity), for every finite torus
    Lambda_{ε,M} = (ε Z / M Z)^3 with N = M/ε ∈ ℕ, N ≥ 1:
        ∑_{i=1}^3 Q_ii(φ) = (s - 3/2) S^kin_ε(φ) - (3/2) S^pot_ε(φ)
    pointwise in the real field configuration φ.
  * the symbol identity (1.14): ∑_i b_ii(k) = s q_ε(k)^{2s} = s λ_ε(k);
  * the finite Fourier/Parseval step (the corrected normalization B_ij(z) =
    N^{-3} ∑_k e^{ik·z} b_ij(k) of the paper);
  * reality of the diagonal Fourier kernel: b_ii(-k) = b_ii(k), B_ii(z) real.

  The statement `B0801.corollary_1_2` below is the full paper statement for the
  finite torus (no truncation in N and no approximation of the lattice measure).

  Headline theorem: B0801.corollary_1_2.
  ==============================================================================
-/
import Mathlib
set_option maxHeartbeats 800000
open Real Complex Finset

namespace B0801
abbrev Site (N : ℕ) := Fin 3 → ZMod N
variable {N : ℕ} [NeZero N]

noncomputable def dotChar (k : Site N) : AddChar (Site N) ℂ :=
  (ZMod.stdAddChar (N := N)).compAddMonoidHom
    { toFun := fun z : Site N => ∑ i : Fin 3, z i * k i
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] }

@[simp] lemma dotChar_apply (k z : Site N) :
    dotChar k z = ZMod.stdAddChar (∑ i : Fin 3, z i * k i) := rfl

lemma dotChar_neg_apply (k x : Site N) : dotChar (-k) x = dotChar k (-x) := by
  rw [dotChar_apply, dotChar_apply]
  congr 1
  simp [mul_neg, Finset.sum_neg_distrib]

noncomputable def Fsum (φ : Site N → ℝ) (k : Site N) : ℂ :=
  ∑ x : Site N, (φ x : ℂ) * dotChar k x

lemma Fsum_neg_eq_sum_neg (φ : Site N → ℝ) (k : Site N) :
    Fsum φ (-k) = ∑ x, (φ x : ℂ) * dotChar k (-x) := by
  unfold Fsum
  exact Finset.sum_congr rfl fun x _ => by rw [dotChar_neg_apply]

lemma Fsum_mul_neg (φ : Site N → ℝ) (k : Site N) :
    Fsum φ k * Fsum φ (-k) =
      ∑ x, ∑ y, (φ x : ℂ) * dotChar k (x - y) * (φ y : ℂ) := by
  rw [Fsum_neg_eq_sum_neg, Fsum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hxy : x + -y = x - y := by abel
  rw [show (φ x : ℂ) * dotChar k x * ((φ y : ℂ) * dotChar k (-y))
        = (φ x : ℂ) * (φ y : ℂ) * (dotChar k x * dotChar k (-y)) by ring]
  rw [← AddChar.map_add_eq_mul, hxy]
  ring

noncomputable def Bc (b : Site N → ℝ) (z : Site N) : ℂ :=
  Complex.ofReal (((N : ℝ)^3)⁻¹) * ∑ k : Site N, dotChar k z * (b k : ℂ)

lemma Bc_step (b : Site N → ℝ) (φ : Site N → ℝ) (x y : Site N) :
    (φ x : ℂ) * Bc b (x - y) * (φ y : ℂ)
      = Complex.ofReal (((N : ℝ)^3)⁻¹) * ∑ k : Site N, (φ x : ℂ) * dotChar k (x - y) * (φ y : ℂ) * (b k : ℂ) := by
  rw [Bc]
  calc
    (φ x : ℂ) * (Complex.ofReal (((N : ℝ)^3)⁻¹) * ∑ k : Site N, dotChar k (x - y) * (b k : ℂ)) * (φ y : ℂ)
        = Complex.ofReal (((N : ℝ)^3)⁻¹) * ((φ x : ℂ) * (∑ k : Site N, dotChar k (x - y) * (b k : ℂ)) * (φ y : ℂ)) := by ring
    _ = Complex.ofReal (((N : ℝ)^3)⁻¹) * (((φ x : ℂ) * (∑ k : Site N, dotChar k (x - y) * (b k : ℂ))) * (φ y : ℂ)) := rfl
    _ = Complex.ofReal (((N : ℝ)^3)⁻¹) * ((∑ k : Site N, (φ x : ℂ) * (dotChar k (x - y) * (b k : ℂ))) * (φ y : ℂ)) := by
          rw [Finset.mul_sum]
    _ = Complex.ofReal (((N : ℝ)^3)⁻¹) * (∑ k : Site N, (φ x : ℂ) * (dotChar k (x - y) * (b k : ℂ)) * (φ y : ℂ)) := by
          rw [Finset.sum_mul]
    _ = Complex.ofReal (((N : ℝ)^3)⁻¹) * ∑ k : Site N, (φ x : ℂ) * dotChar k (x - y) * (φ y : ℂ) * (b k : ℂ) := by
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring

lemma quadratic_kernel (b : Site N → ℝ) (φ : Site N → ℝ) :
    ∑ x : Site N, ∑ y : Site N, (φ x : ℂ) * Bc b (x - y) * (φ y : ℂ)
      = Complex.ofReal (((N : ℝ)^3)⁻¹) * ∑ k : Site N, (b k : ℂ) * Fsum φ k * Fsum φ (-k) := by
  simp_rw [Bc_step]
  have hpull : (∑ x : Site N, ∑ y : Site N, Complex.ofReal (((N : ℝ)^3)⁻¹) *
        ∑ k : Site N, (φ x : ℂ) * dotChar k (x - y) * (φ y : ℂ) * (b k : ℂ))
      = Complex.ofReal (((N : ℝ)^3)⁻¹) * ∑ x : Site N, ∑ y : Site N, ∑ k : Site N,
          (φ x : ℂ) * dotChar k (x - y) * (φ y : ℂ) * (b k : ℂ) := by
    simp only [Finset.mul_sum]
  rw [hpull]
  congr 1
  have hswap : (∑ x : Site N, ∑ y : Site N, ∑ k : Site N,
        (φ x : ℂ) * dotChar k (x - y) * (φ y : ℂ) * (b k : ℂ))
      = ∑ k : Site N, (b k : ℂ) * ∑ x : Site N, ∑ y : Site N,
          (φ x : ℂ) * dotChar k (x - y) * (φ y : ℂ) := by
    calc
      (∑ x : Site N, ∑ y : Site N, ∑ k : Site N,
          (φ x : ℂ) * dotChar k (x - y) * (φ y : ℂ) * (b k : ℂ))
          = ∑ x : Site N, ∑ k : Site N, ∑ y : Site N,
              (φ x : ℂ) * dotChar k (x - y) * (φ y : ℂ) * (b k : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ k : Site N, ∑ x : Site N, ∑ y : Site N,
              (φ x : ℂ) * dotChar k (x - y) * (φ y : ℂ) * (b k : ℂ) := by
            rw [Finset.sum_comm]
      _ = ∑ k : Site N, (b k : ℂ) * ∑ x : Site N, ∑ y : Site N,
              (φ x : ℂ) * dotChar k (x - y) * (φ y : ℂ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fsum_mul_neg φ k]
  ring

section RealDefs

noncomputable def v (ε : ℝ) (k : Site N) (i : Fin 3) : ℝ :=
  (2 / ε) * Real.sin (Real.pi * ((k i).val : ℝ) / (N : ℝ))

noncomputable def q2 (ε : ℝ) (k : Site N) : ℝ :=
  ∑ i : Fin 3, (v ε k i) ^ 2

omit [NeZero N] in
lemma q2_nonneg (ε : ℝ) (k : Site N) : 0 ≤ q2 ε k := by
  unfold q2
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

noncomputable def lam (ε s : ℝ) (k : Site N) : ℝ := (q2 ε k) ^ s

noncomputable def bii (ε s : ℝ) (k : Site N) (i : Fin 3) : ℝ :=
  s * (q2 ε k) ^ (s - 1) * (v ε k i) ^ 2

omit [NeZero N] in
lemma sum_bii (ε s : ℝ) (hs : 0 < s) (k : Site N) :
    ∑ i : Fin 3, bii ε s k i = s * lam ε s k := by
  unfold bii lam
  rw [← Finset.mul_sum]
  have hq : 0 ≤ q2 ε k := q2_nonneg ε k
  have hexp : q2 ε k ^ (s - 1) * q2 ε k = q2 ε k ^ s := by
    have h := Real.rpow_add' hq (x := q2 ε k) (y := s - 1) (z := 1) (by linarith : s - 1 + 1 ≠ 0)
    rw [Real.rpow_one] at h
    have hs1 : s - 1 + 1 = s := by ring
    rw [hs1] at h
    exact h.symm
  have hq2 : (∑ i : Fin 3, (v ε k i) ^ 2) = q2 ε k := rfl
  rw [hq2, mul_assoc, hexp]

noncomputable def Lfrac (ε s : ℝ) (φ : Site N → ℝ) (x : Site N) : ℝ :=
  ((N : ℝ)^3)⁻¹ *
    (∑ k : Site N, (lam ε s k : ℂ) * Fsum φ k * dotChar k (-x)).re

noncomputable def Skin (ε s : ℝ) (φ : Site N → ℝ) : ℝ :=
  ε^3 * ∑ x : Site N, φ x * Lfrac ε s φ x

noncomputable def quadForm (ε : ℝ) (φ : Site N → ℝ) (b : Site N → ℝ) : ℝ :=
  (Complex.ofReal (ε^3) * ∑ x : Site N, ∑ y : Site N, (φ x : ℂ) * Bc b (x - y) * (φ y : ℂ)).re

lemma quadForm_eq (ε : ℝ) (φ : Site N → ℝ) (b : Site N → ℝ) :
    quadForm ε φ b = ε^3 * ((N : ℝ)^3)⁻¹ *
      ∑ k : Site N, b k * (Fsum φ k * Fsum φ (-k)).re := by
  unfold quadForm
  rw [quadratic_kernel b φ]
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
  have hinner : ∀ k : Site N,
      (((b k : ℂ) * Fsum φ k) * Fsum φ (-k)).re
        = b k * (Fsum φ k * Fsum φ (-k)).re := by
    intro k
    rw [mul_assoc, Complex.re_ofReal_mul]
  simp_rw [hinner]
  ring

end RealDefs

section TraceIdentity

lemma quadForm_lam_eq_Skin (ε s : ℝ) (φ : Site N → ℝ) :
    quadForm ε φ (fun k => lam ε s k) = Skin ε s φ := by
  rw [quadForm_eq]
  unfold Skin Lfrac
  rw [show (∑ x : Site N, φ x * (((N : ℝ)^3)⁻¹ *
        (∑ k : Site N, (lam ε s k : ℂ) * Fsum φ k * dotChar k (-x)).re))
      = ((N : ℝ)^3)⁻¹ * ∑ x : Site N, φ x *
        (∑ k : Site N, (lam ε s k : ℂ) * Fsum φ k * dotChar k (-x)).re by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring]
  rw [show (∑ x : Site N, φ x *
        (∑ k : Site N, (lam ε s k : ℂ) * Fsum φ k * dotChar k (-x)).re)
      = (∑ x : Site N, ∑ k : Site N,
          (φ x : ℂ) * ((lam ε s k : ℂ) * Fsum φ k * dotChar k (-x))).re by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Complex.re_ofReal_mul _ _).symm]
  rw [Finset.sum_comm]
  have hinner : ∀ k : Site N,
      ∑ x : Site N, (φ x : ℂ) * ((lam ε s k : ℂ) * Fsum φ k * dotChar k (-x))
        = (lam ε s k : ℂ) * Fsum φ k * Fsum φ (-k) := by
    intro k
    rw [Fsum_neg_eq_sum_neg φ k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hinner]
  rw [Complex.re_sum]
  rw [show ε^3 * (((N : ℝ)^3)⁻¹ * ∑ i : Site N,
        ((lam ε s i : ℂ) * Fsum φ i * Fsum φ (-i)).re)
      = (ε^3 * ((N : ℝ)^3)⁻¹) * ∑ i : Site N,
        ((lam ε s i : ℂ) * Fsum φ i * Fsum φ (-i)).re by ring]
  refine congrArg (fun t : ℝ => (ε^3 * ((N : ℝ)^3)⁻¹) * t) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, Complex.re_ofReal_mul]

lemma quadForm_sum_fin3 (ε : ℝ) (φ : Site N → ℝ) (b : Fin 3 → Site N → ℝ) :
    quadForm ε φ (fun k => ∑ i : Fin 3, b i k)
      = ∑ i : Fin 3, quadForm ε φ (b i) := by
  rw [quadForm_eq]
  rw [show ∑ i : Fin 3, quadForm ε φ (b i)
      = ε^3 * ((N : ℝ)^3)⁻¹ *
          ∑ i : Fin 3, ∑ k : Site N, b i k * (Fsum φ k * Fsum φ (-k)).re by
    simp_rw [quadForm_eq]
    rw [← Finset.mul_sum]]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]

lemma quadForm_const_mul (ε : ℝ) (φ : Site N → ℝ) (c : ℝ) (b : Site N → ℝ) :
    quadForm ε φ (fun k => c * b k) = c * quadForm ε φ b := by
  rw [quadForm_eq]
  have h1 : (∑ k : Site N, c * b k * (Fsum φ k * Fsum φ (-k)).re)
      = c * ∑ k : Site N, b k * (Fsum φ k * Fsum φ (-k)).re := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, quadForm_eq]
  ring

end TraceIdentity

section Corollary12

noncomputable def Spot (ε m2 r lam : ℝ) (φ : Site N → ℝ) : ℝ :=
  2 * ε^3 * ∑ x : Site N,
    (((m2 - r) / 2) * (φ x)^2 + (lam / 4) * (φ x)^4)

noncomputable def Stot (ε s m2 r lam : ℝ) (φ : Site N → ℝ) : ℝ :=
  Skin ε s φ + Spot ε m2 r lam φ

noncomputable def Qii (ε s m2 r lam : ℝ) (φ : Site N → ℝ) (i : Fin 3) : ℝ :=
  quadForm ε φ (fun k => bii ε s k i) - (1 / 2) * Stot ε s m2 r lam φ

theorem corollary_1_2 (ε s m2 r lamc : ℝ) (hs : 0 < s) (φ : Site N → ℝ) :
    ∑ i : Fin 3, Qii ε s m2 r lamc φ i
      = (s - 3 / 2) * Skin ε s φ - (3 / 2) * Spot ε m2 r lamc φ := by
  have hQ : (∑ i : Fin 3, Qii ε s m2 r lamc φ i)
      = (∑ i : Fin 3, quadForm ε φ (fun k => bii ε s k i))
        - (3 / 2) * Stot ε s m2 r lamc φ := by
    unfold Qii
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.mul_sum]
    norm_num
    ring
  rw [hQ]
  rw [show (∑ i : Fin 3, quadForm ε φ (fun k => bii ε s k i))
      = quadForm ε φ (fun k => ∑ i : Fin 3, bii ε s k i) by
    rw [quadForm_sum_fin3]]
  rw [show (fun k : Site N => ∑ i : Fin 3, bii ε s k i)
      = fun k => s * lam ε s k by
    funext k
    exact sum_bii ε s hs k]
  rw [quadForm_const_mul]
  rw [quadForm_lam_eq_Skin]
  unfold Stot
  ring

end Corollary12

section Evenness

lemma v_neg_sq (ε : ℝ) (k : Site N) (i : Fin 3) :
    (v ε (-k) i) ^ 2 = (v ε k i) ^ 2 := by
  unfold v
  simp only [Pi.neg_apply]
  have hval : (-(k i)).val = if k i = 0 then 0 else N - (k i).val := ZMod.neg_val (k i)
  by_cases h : k i = 0
  · simp [h]
  · rw [hval, if_neg h]
    have hn : (k i).val < N := ZMod.val_lt (k i)
    have hcast : ((N - (k i).val : ℕ) : ℝ) = (N : ℝ) - ((k i).val : ℝ) := by
      exact Nat.cast_sub (le_of_lt hn)
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    rw [hcast]
    have harg : Real.pi * ((N : ℝ) - ((k i).val : ℝ)) / (N : ℝ)
        = Real.pi - Real.pi * ((k i).val : ℝ) / (N : ℝ) := by
      field_simp [hN]
    rw [harg, Real.sin_pi_sub]

lemma q2_neg (ε : ℝ) (k : Site N) : q2 ε (-k) = q2 ε k := by
  unfold q2
  exact Finset.sum_congr rfl fun i _ => by rw [v_neg_sq]

lemma lam_neg (ε s : ℝ) (k : Site N) : lam ε s (-k) = lam ε s k := by
  unfold lam
  rw [q2_neg]

lemma bii_neg (ε s : ℝ) (k : Site N) (i : Fin 3) : bii ε s (-k) i = bii ε s k i := by
  unfold bii
  rw [q2_neg, v_neg_sq]

lemma dotChar_star (k z : Site N) : (starRingEnd ℂ) (dotChar k z) = dotChar k (-z) := by
  have h1 : ‖dotChar k z‖ = 1 := AddChar.norm_apply (dotChar k) z
  have hmul : dotChar k z * dotChar k (-z) = 1 := by
    rw [← AddChar.map_add_eq_mul]
    simp
  rw [← Complex.inv_eq_conj h1]
  exact inv_eq_of_mul_eq_one_right hmul

lemma dotChar_neg_swap (k z : Site N) : dotChar k (-z) = dotChar (-k) z := by
  rw [dotChar_neg_apply]

lemma Bc_even_real (b : Site N → ℝ) (hb : ∀ k, b (-k) = b k) (z : Site N) :
    (starRingEnd ℂ) (Bc b z) = Bc b z := by
  unfold Bc
  have hsum : (starRingEnd ℂ)
      (∑ k : Site N, dotChar k z * (b k : ℂ))
      = ∑ k : Site N, dotChar (-k) z * (b k : ℂ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, dotChar_star, dotChar_neg_swap]
    simp
  rw [map_mul, hsum]
  have hNstar : (starRingEnd ℂ) (Complex.ofReal (((N : ℝ)^3)⁻¹)) =
      Complex.ofReal (((N : ℝ)^3)⁻¹) := by simp
  rw [hNstar]
  congr 1
  -- reindex k -> -k
  rw [← Equiv.sum_comp (Equiv.neg (Site N))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.neg_apply, neg_neg]
  rw [hb k]

lemma Bc_even_eq_re (b : Site N → ℝ) (hb : ∀ k, b (-k) = b k) (z : Site N) :
    Bc b z = (Bc b z).re := by
  exact (Complex.conj_eq_iff_re.mp (Bc_even_real b hb z)).symm

end Evenness

section PaperSymbols

omit [NeZero N] in
lemma q2_eq_cos (ε : ℝ) (hε : ε ≠ 0) (k : Site N) :
    q2 ε k = (2 / ε^2) * ∑ i : Fin 3,
      (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / (N : ℝ))) := by
  unfold q2 v
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsin2 : 2 * Real.sin (Real.pi * ((k i).val : ℝ) / (N : ℝ)) ^ 2
      = 1 - Real.cos (2 * (Real.pi * ((k i).val : ℝ) / (N : ℝ))) := by
    have h1 := Real.cos_two_mul (Real.pi * ((k i).val : ℝ) / (N : ℝ))
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * ((k i).val : ℝ) / (N : ℝ))
    linarith
  have hcos : 2 * (Real.pi * ((k i).val : ℝ) / (N : ℝ))
      = 2 * Real.pi * ((k i).val : ℝ) / (N : ℝ) := by ring
  rw [← hcos, ← hsin2]
  field_simp [hε]

/-- The periodic mixed-stencil symbol `u_i(k) = ε⁻¹ sin(ε k_i)`. -/
noncomputable def u (ε : ℝ) (k : Site N) (i : Fin 3) : ℝ :=
  (1 / ε) * Real.sin (2 * Real.pi * ((k i).val : ℝ) / (N : ℝ))

/-- Off-diagonal stress kernel symbols `b_ij(k) = s q^{2s-2} u_i u_j`, `i ≠ j`. -/
noncomputable def bijOff (ε s : ℝ) (k : Site N) (i j : Fin 3) : ℝ :=
  s * (q2 ε k) ^ (s - 1) * u ε k i * u ε k j

end PaperSymbols

section RealKernel

lemma quadForm_eq_real_parts (ε : ℝ) (φ : Site N → ℝ) (b : Site N → ℝ) :
    quadForm ε φ b
      = ε^3 * ∑ x : Site N, ∑ y : Site N,
          φ x * (Bc b (x - y)).re * φ y := by
  unfold quadForm
  rw [Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [show (φ x : ℂ) * Bc b (x - y) * (φ y : ℂ)
        = (φ x : ℂ) * (Bc b (x - y) * (φ y : ℂ)) by ring]
  rw [Complex.re_ofReal_mul]
  rw [show Bc b (x - y) * (φ y : ℂ) = (φ y : ℂ) * Bc b (x - y) by ring]
  rw [Complex.re_ofReal_mul]
  ring

lemma quadForm_eq_complex (ε : ℝ) (φ : Site N → ℝ) (b : Site N → ℝ)
    (hb : ∀ k, b (-k) = b k) :
    (quadForm ε φ b : ℂ)
      = Complex.ofReal (ε^3) * ∑ x : Site N, ∑ y : Site N,
          (φ x : ℂ) * Bc b (x - y) * (φ y : ℂ) := by
  rw [quadForm_eq_real_parts]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Bc_even_eq_re b hb (x - y)]
  simp only [Complex.ofReal_re]

/-- The paper's diagonal kernel `B_ii(z) = N^{-3} ∑_k e^{ik·z} b_ii(k)`, as a complex number. -/
noncomputable def Bii (ε s : ℝ) (i : Fin 3) (z : Site N) : ℂ :=
  Bc (fun k => bii ε s k i) z

lemma Bii_eq_re (ε s : ℝ) (i : Fin 3) (z : Site N) :
    Bii ε s i z = (Bii ε s i z).re :=
  Bc_even_eq_re (fun k => bii ε s k i) (fun k => bii_neg ε s k i) z

end RealKernel

section Conjugacy

lemma Fsum_neg_conj (φ : Site N → ℝ) (k : Site N) :
    Fsum φ (-k) = (starRingEnd ℂ) (Fsum φ k) := by
  rw [Fsum_neg_eq_sum_neg, Fsum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal, dotChar_star]

lemma Lfrac_complex_conj (ε s : ℝ) (φ : Site N → ℝ) (x : Site N) :
    (starRingEnd ℂ)
        (∑ k : Site N, (lam ε s k : ℂ) * Fsum φ k * dotChar k (-x))
      = ∑ k : Site N, (lam ε s k : ℂ) * Fsum φ k * dotChar k (-x) := by
  rw [map_sum]
  have hterm : ∀ k : Site N,
      (starRingEnd ℂ) ((lam ε s k : ℂ) * Fsum φ k * dotChar k (-x))
        = (lam ε s k : ℂ) * Fsum φ (-k) * dotChar k x := by
    intro k
    rw [map_mul, map_mul, Complex.conj_ofReal, Fsum_neg_conj, dotChar_star]
    simp
  simp_rw [hterm]
  -- reindex k -> -k
  rw [← Equiv.sum_comp (Equiv.neg (Site N))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.neg_apply, neg_neg, lam_neg]
  rw [show dotChar (-k) x = dotChar k (-x) by rw [dotChar_neg_apply]]

end Conjugacy

lemma Lfrac_eq_complex (ε s : ℝ) (φ : Site N → ℝ) (x : Site N) :
    (Lfrac ε s φ x : ℂ)
      = Complex.ofReal (((N : ℝ)^3)⁻¹) *
          ∑ k : Site N, (lam ε s k : ℂ) * Fsum φ k * dotChar k (-x) := by
  unfold Lfrac
  push_cast
  rw [Complex.conj_eq_iff_re.mp (Lfrac_complex_conj ε s φ x)]

end B0801

/-! ## Axiom audit -/
#print axioms B0801.sum_bii
#print axioms B0801.quadForm_eq
#print axioms B0801.quadForm_lam_eq_Skin
#print axioms B0801.quadForm_eq_complex
#print axioms B0801.Lfrac_eq_complex
#print axioms B0801.corollary_1_2
#print axioms B0801.Bc_even_real
#print axioms B0801.Bii_eq_re
