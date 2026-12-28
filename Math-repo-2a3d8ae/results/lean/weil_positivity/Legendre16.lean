/-
  Finite-dimensional 16-mode Legendre positivity certificate (Task B, note R9 / §5).

  This file is *independent* of the analytic zero sum.  It proves the
  finite-dimensional linear-algebra core of the numerical certificate in
  `results/kk-weil-explicit-formula.md` §5 (Table 5.1):

    If `A : Matrix (Fin 16) (Fin 16) ℝ` is Hermitian and entrywise within
    `η` of the explicitly given rational matrix
        B = Lᴴ L + c • 1
    and `16 * η < c`, then `A` is positive definite.

  The rational matrices `L05`, `L08` below are the lower-triangular Cholesky
  factors (rounded to 12 and 20 decimal digits) of `A^(L) - c I`, where `A^(L)`
  is the 16x16 matrix of the polarized Weil form in the even Legendre basis
  with `L = 0.5` and `L = 0.8` from note Table 5.1, computed in
  `verify_legendre16.py` at 100-digit precision (compare 50-digit run:
  max entry difference < 3.3e-32 for both L).  The external script verifies
  |A^(L)_{ij} - B_{ij}| ≤ η.  The analytic identification of A^(L) with the
  note's Q relies on the prime-only explicit formula (4.7), which is a named
  hypothesis in the note/audit (F6) and is not formalised in Mathlib; it is
  NOT proved here.

  Everything proved in this file is kernel-checked (no unfinished proofs) and uses only
  [propext, Classical.choice, Quot.sound].
-/
import Mathlib

open Matrix
open scoped BigOperators

namespace WeilFinite16

/-! ## General finite-dimensional perturbation lemmas -/

/-- Chebyshev/Cauchy–Schwarz for `Fin n`. -/
lemma sq_sum_abs_le_card_mul_sum_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    (∑ i, |x i|) ^ 2 ≤ (Fintype.card n : ℝ) * ∑ i, (x i) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|)
  simpa [Finset.card_univ, sq_abs] using h

/-- The entrywise perturbation bound for quadratic forms. -/
lemma abs_quad_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hclose : ∀ i j, |A i j - B i j| ≤ η) (x : n → ℝ) :
    |x ⬝ᵥ ((A - B) *ᵥ x)| ≤ η * (Fintype.card n : ℝ) * (x ⬝ᵥ x) := by
  have hsum : x ⬝ᵥ ((A - B) *ᵥ x) =
      ∑ i, ∑ j, x i * (A i j - B i j) * x j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  have hstep1 : |∑ i, ∑ j, x i * (A i j - B i j) * x j|
      ≤ ∑ i, ∑ j, |x i| * η * |x j| := by
    calc |∑ i, ∑ j, x i * (A i j - B i j) * x j|
        ≤ ∑ i, |∑ j, x i * (A i j - B i j) * x j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |x i * (A i j - B i j) * x j| := by
          refine Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |x i| * η * |x j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |x i| * |A i j - B i j| ≤ |x i| * η :=
            mul_le_mul_of_nonneg_left (hclose i j) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hsum2 : (∑ i, ∑ j, |x i| * η * |x j|)
      = η * (∑ i, |x i|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcs := sq_sum_abs_le_card_mul_sum_sq x
  have hx2 : (∑ i, (x i) ^ 2) = x ⬝ᵥ x := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  calc |∑ i, ∑ j, x i * (A i j - B i j) * x j|
      ≤ ∑ i, ∑ j, |x i| * η * |x j| := hstep1
    _ = η * (∑ i, |x i|) ^ 2 := hsum2
    _ ≤ η * ((Fintype.card n : ℝ) * ∑ i, (x i) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hη
    _ = η * (Fintype.card n : ℝ) * (x ⬝ᵥ x) := by rw [hx2]; ring

/-- Quantitative lower bound for `B = Lᴴ L + c • 1`. -/
lemma bound_conjTranspose_mul_self_add {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℝ) (c : ℝ) (_hc : 0 < c) :
    ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (((Lᴴ * L) + c • (1 : Matrix n n ℝ)) *ᵥ x) := by
  intro x
  have hpsd : 0 ≤ x ⬝ᵥ ((Lᴴ * L) *ᵥ x) := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self L).dotProduct_mulVec_nonneg x
    simpa using h
  have hsplit : x ⬝ᵥ (((Lᴴ * L) + c • (1 : Matrix n n ℝ)) *ᵥ x)
      = x ⬝ᵥ ((Lᴴ * L) *ᵥ x) + x ⬝ᵥ ((c • (1 : Matrix n n ℝ)) *ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  have hone : x ⬝ᵥ ((c • (1 : Matrix n n ℝ)) *ᵥ x) = c * (x ⬝ᵥ x) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    simp [smul_eq_mul]
  rw [hsplit, hone]
  linarith

/-- Perturbation lemma: if `B` has quadratic form at least `c ‖x‖²` and `A`
is entrywise within `η` of `B`, then `A` is positive definite once
`card n * η < c`. -/
theorem posDef_of_entrywise_close {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (c η : ℝ) (_hc : 0 < c) (hη : 0 ≤ η)
    (hB : ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x))
    (hclose : ∀ i j, |A i j - B i j| ≤ η)
    (hsmall : (Fintype.card n : ℝ) * η < c)
    (hA : A.IsHermitian) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA ?_
  intro x hx
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hxx_ne : x ⬝ᵥ x ≠ 0 := by
    intro h0
    exact hx (dotProduct_self_eq_zero.mp h0)
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne hxx_nonneg (Ne.symm hxx_ne)
  have hdiff : x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x) + x ⬝ᵥ ((A - B) *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hE := abs_quad_sub_le A B η hη hclose x
  have hE' := abs_le.mp hE
  have hBx := hB x
  have hpos : 0 < c - (Fintype.card n : ℝ) * η := by linarith
  have hmul : 0 < (c - (Fintype.card n : ℝ) * η) * (x ⬝ᵥ x) := mul_pos hpos hxx
  have h1 : x ⬝ᵥ (A *ᵥ x) ≥ c * (x ⬝ᵥ x) - η * (Fintype.card n : ℝ) * (x ⬝ᵥ x) := by
    rw [hdiff]
    linarith [hBx, hE'.1]
  have h2 : c * (x ⬝ᵥ x) - η * (Fintype.card n : ℝ) * (x ⬝ᵥ x)
      = (c - (Fintype.card n : ℝ) * η) * (x ⬝ᵥ x) := by ring
  rw [h2] at h1
  exact lt_of_lt_of_le hmul h1

/-! ## The two concrete rational Cholesky certificates -/

/-- Rounded lower Cholesky factor of `A^(0.5) - 10^{-8} I`
(denominator `10^12`). -/
def L05 : Matrix (Fin 16) (Fin 16) ℚ :=
!![
    (296672547557 : ℚ) / 1000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (725307632501 : ℚ) / 1000000000000, (134886651021 : ℚ) / 1000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (451894600223 : ℚ) / 500000000000, (338979551947 : ℚ) / 1000000000000, (103992787497 : ℚ) / 500000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (67713552359 : ℚ) / 500000000000, (-223751734933 : ℚ) / 1000000000000, (1190338449363 : ℚ) / 1000000000000, (62853195239 : ℚ) / 1000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (29731019473 : ℚ) / 200000000000, (90934345863 : ℚ) / 250000000000, (580396837503 : ℚ) / 1000000000000, (314922724819 : ℚ) / 500000000000, (213001115027 : ℚ) / 250000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (285080074863 : ℚ) / 1000000000000, (-238305950711 : ℚ) / 1000000000000, (-16274428689 : ℚ) / 500000000000, (1001368587587 : ℚ) / 1000000000000, (-65617096659 : ℚ) / 250000000000, (874644060791 : ℚ) / 1000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-31640774093 : ℚ) / 1000000000000, (19067712021 : ℚ) / 1000000000000, (109210902831 : ℚ) / 1000000000000, (1916722621 : ℚ) / 200000000000, (342301273293 : ℚ) / 1000000000000, (836531702523 : ℚ) / 1000000000000, (134798299609 : ℚ) / 125000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (37589238941 : ℚ) / 250000000000, (36405716141 : ℚ) / 1000000000000, (181463620649 : ℚ) / 1000000000000, (312340183 : ℚ) / 2000000000, (-9999731151 : ℚ) / 250000000000, (-69317651001 : ℚ) / 1000000000000, (25028372771 : ℚ) / 62500000000, (5738048223 : ℚ) / 4000000000, 0, 0, 0, 0, 0, 0, 0, 0;
    (3069178487 : ℚ) / 31250000000, (-63093207457 : ℚ) / 500000000000, (-33550953253 : ℚ) / 1000000000000, (-42893554517 : ℚ) / 1000000000000, (41616622273 : ℚ) / 500000000000, (139124668647 : ℚ) / 1000000000000, (204989263513 : ℚ) / 1000000000000, (47085147759 : ℚ) / 125000000000, (177921717957 : ℚ) / 125000000000, 0, 0, 0, 0, 0, 0, 0;
    (-5967138117 : ℚ) / 250000000000, (11441406757 : ℚ) / 200000000000, (34667925879 : ℚ) / 500000000000, (55942803113 : ℚ) / 500000000000, (50652226293 : ℚ) / 1000000000000, (38413812273 : ℚ) / 200000000000, (18687768537 : ℚ) / 1000000000000, (42162458907 : ℚ) / 500000000000, (248426358913 : ℚ) / 1000000000000, (194674481537 : ℚ) / 125000000000, 0, 0, 0, 0, 0, 0;
    (135654477743 : ℚ) / 1000000000000, (-11866751653 : ℚ) / 250000000000, (85008034497 : ℚ) / 1000000000000, (46701591173 : ℚ) / 1000000000000, (5013733287 : ℚ) / 250000000000, (-17367772463 : ℚ) / 250000000000, (43735943901 : ℚ) / 1000000000000, (1036371121 : ℚ) / 25000000000, (113286669359 : ℚ) / 500000000000, (170291548283 : ℚ) / 500000000000, (753467106719 : ℚ) / 500000000000, 0, 0, 0, 0, 0;
    (1190654037 : ℚ) / 200000000000, (-40567673549 : ℚ) / 1000000000000, (-15331121621 : ℚ) / 500000000000, (-64128259533 : ℚ) / 1000000000000, (56425375143 : ℚ) / 1000000000000, (59893054811 : ℚ) / 500000000000, (36093618043 : ℚ) / 1000000000000, (87668858991 : ℚ) / 500000000000, (3432087981 : ℚ) / 50000000000, (63111586917 : ℚ) / 1000000000000, (258560653451 : ℚ) / 1000000000000, (809804915957 : ℚ) / 500000000000, 0, 0, 0, 0;
    (18712728949 : ℚ) / 1000000000000, (3307564613 : ℚ) / 100000000000, (16859984959 : ℚ) / 250000000000, (59509416881 : ℚ) / 500000000000, (366920367 : ℚ) / 100000000000, (53630879573 : ℚ) / 1000000000000, (2168363157 : ℚ) / 31250000000, (-9264993341 : ℚ) / 1000000000000, (194838949 : ℚ) / 1000000000000, (65779692639 : ℚ) / 1000000000000, (13200133083 : ℚ) / 62500000000, (19613364029 : ℚ) / 62500000000, (786939462131 : ℚ) / 500000000000, 0, 0, 0;
    (23638728919 : ℚ) / 250000000000, (-60113134723 : ℚ) / 1000000000000, (16810039409 : ℚ) / 500000000000, (-3214259989 : ℚ) / 100000000000, (24682164897 : ℚ) / 500000000000, (-6031411073 : ℚ) / 1000000000000, (-9598404077 : ℚ) / 250000000000, (17980732217 : ℚ) / 1000000000000, (87663704979 : ℚ) / 1000000000000, (8666864351 : ℚ) / 62500000000, (71128596207 : ℚ) / 1000000000000, (16379524721 : ℚ) / 250000000000, (128674919807 : ℚ) / 500000000000, (1673088760639 : ℚ) / 1000000000000, 0, 0;
    (-3581998817 : ℚ) / 125000000000, (1386489429 : ℚ) / 200000000000, (-1099544423 : ℚ) / 62500000000, (-5760339 : ℚ) / 800000000, (2646626507 : ℚ) / 250000000000, (34573631759 : ℚ) / 500000000000, (9536602251 : ℚ) / 200000000000, (22070808973 : ℚ) / 200000000000, (29191244241 : ℚ) / 500000000000, (2051989207 : ℚ) / 200000000000, (552931083 : ℚ) / 200000000000, (3364772161 : ℚ) / 50000000000, (41199589661 : ℚ) / 200000000000, (289481503661 : ℚ) / 1000000000000, (813595360769 : ℚ) / 500000000000, 0;
    (55158013157 : ℚ) / 1000000000000, (-1722801811 : ℚ) / 1000000000000, (6294412767 : ℚ) / 100000000000, (79292268681 : ℚ) / 1000000000000, (866118221 : ℚ) / 50000000000, (12136079099 : ℚ) / 500000000000, (10383148187 : ℚ) / 250000000000, (-21414767103 : ℚ) / 1000000000000, (-22067153013 : ℚ) / 1000000000000, (3885442119 : ℚ) / 1000000000000, (17036076401 : ℚ) / 200000000000, (130158034743 : ℚ) / 1000000000000, (32464605191 : ℚ) / 500000000000, (1387426779 : ℚ) / 20000000000, (10407018417 : ℚ) / 40000000000, (857867339661 : ℚ) / 500000000000
  ]

def c05 : ℚ := 1 / 100000000
def eta05 : ℚ := 1 / 100000000000

noncomputable def L05R : Matrix (Fin 16) (Fin 16) ℝ := L05.map (algebraMap ℚ ℝ)

/-- The rational certificate matrix `B05 = L05ᴴ L05 + c05 • 1`. -/
noncomputable def B05 : Matrix (Fin 16) (Fin 16) ℝ :=
  L05Rᴴ * L05R + (c05 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ)

theorem bound_L05 : ∀ x : Fin 16 → ℝ,
    (c05 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B05 *ᵥ x) :=
  bound_conjTranspose_mul_self_add L05R (c05 : ℝ) (by norm_num [c05])

theorem B05_isHermitian : B05.IsHermitian := by
  unfold B05
  refine IsHermitian.add (Matrix.isHermitian_conjTranspose_mul_self L05R) ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

/-- The concrete rational certificate matrix `B05` is positive definite. -/
theorem B05_posDef : B05.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos B05_isHermitian ?_
  intro x hx
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hxx_ne : x ⬝ᵥ x ≠ 0 := by
    intro h0
    exact hx (dotProduct_self_eq_zero.mp h0)
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne hxx_nonneg (Ne.symm hxx_ne)
  have hc : (0 : ℝ) < (c05 : ℝ) := by norm_num [c05]
  have h := bound_L05 x
  have hlt : 0 < x ⬝ᵥ (B05 *ᵥ x) := lt_of_lt_of_le (mul_pos hc hxx) h
  simpa using hlt

/-- **Finite-dimensional 16-mode positivity certificate, L = 0.5.**
Any Hermitian 16x16 real matrix entrywise within `10^{-11}` of `B05` is
positive definite. -/
theorem legendre16_L05_posDef_of_entrywise_bound
    (A : Matrix (Fin 16) (Fin 16) ℝ) (hA : A.IsHermitian)
    (hclose : ∀ i j : Fin 16, |A i j - B05 i j| ≤ (eta05 : ℝ)) :
    A.PosDef :=
  posDef_of_entrywise_close A B05 (c05 : ℝ) (eta05 : ℝ)
    (by norm_num [c05]) (by norm_num [eta05])
    bound_L05 hclose (by norm_num [c05, eta05]) hA

/-- Rounded lower Cholesky factor of `A^(0.8) - 2·10^{-16} I`
(denominator `10^20`). -/
def L08 : Matrix (Fin 16) (Fin 16) ℚ :=
!![
    (28332676357744499393 : ℚ) / 100000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (3889069930307175751 : ℚ) / 6250000000000000000, (4625657986530411491 : ℚ) / 100000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (17828283101280852531 : ℚ) / 25000000000000000000, (5108739601847215719 : ℚ) / 20000000000000000000, (674506885444358241 : ℚ) / 10000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (888219222726560613 : ℚ) / 2000000000000000000, (2156884445083582547 : ℚ) / 3125000000000000000, (34625632859736749481 : ℚ) / 100000000000000000000, (10687512312875953 : ℚ) / 250000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (2527350600202405773 : ℚ) / 50000000000000000000, (77715643055268989521 : ℚ) / 100000000000000000000, (15172208157588926197 : ℚ) / 25000000000000000000, (36846500206422291637 : ℚ) / 100000000000000000000, (487257375004311269 : ℚ) / 20000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (42611261364772896857 : ℚ) / 100000000000000000000, (-12690733192209273139 : ℚ) / 25000000000000000000, (3925527384037978791 : ℚ) / 100000000000000000000, (115764632012533488549 : ℚ) / 100000000000000000000, (18754842635662876827 : ℚ) / 100000000000000000000, (1018596697352460459 : ℚ) / 20000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-30373905699597059749 : ℚ) / 100000000000000000000, (5569519490127716441 : ℚ) / 20000000000000000000, (1832724439621356361 : ℚ) / 5000000000000000000, (8968064119430951201 : ℚ) / 12500000000000000000, (348476945417193219 : ℚ) / 625000000000000000, (10287586947499256207 : ℚ) / 25000000000000000000, (2245531923368490453 : ℚ) / 50000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (7572848210016970629 : ℚ) / 20000000000000000000, (18369631014293067927 : ℚ) / 50000000000000000000, (-17861934189222175021 : ℚ) / 50000000000000000000, (-9922139870476443503 : ℚ) / 100000000000000000000, (69266408393475074319 : ℚ) / 100000000000000000000, (80203425484651365393 : ℚ) / 100000000000000000000, (44786170914375069151 : ℚ) / 100000000000000000000, (78159638530780817 : ℚ) / 2000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0;
    (1000993284494807591 : ℚ) / 25000000000000000000, (-20162718923979375213 : ℚ) / 100000000000000000000, (18016725783057049179 : ℚ) / 50000000000000000000, (6878802571041442813 : ℚ) / 100000000000000000000, (-37266291585983424389 : ℚ) / 100000000000000000000, (58609982843414412417 : ℚ) / 100000000000000000000, (2695317525602417863 : ℚ) / 2500000000000000000, (18884776760922602683 : ℚ) / 50000000000000000000, (10888597185483523649 : ℚ) / 100000000000000000000, 0, 0, 0, 0, 0, 0, 0;
    (438691971003898231 : ℚ) / 100000000000000000000, (-4009155876206365771 : ℚ) / 100000000000000000000, (3583135844996087207 : ℚ) / 50000000000000000000, (21499873589541321 : ℚ) / 1000000000000000000, (18780928374076497431 : ℚ) / 50000000000000000000, (6604150807676607 : ℚ) / 62500000000000000, (-3221150884577552373 : ℚ) / 20000000000000000000, (4137393063488623891 : ℚ) / 3125000000000000000, (44471147909582219367 : ℚ) / 100000000000000000000, (14382954744031719181 : ℚ) / 100000000000000000000, 0, 0, 0, 0, 0, 0;
    (8543651237940141089 : ℚ) / 100000000000000000000, (11390176146101366231 : ℚ) / 50000000000000000000, (-11161104488424541733 : ℚ) / 100000000000000000000, (9582671172230459293 : ℚ) / 50000000000000000000, (-6900481202992446067 : ℚ) / 100000000000000000000, (-6693281705139438791 : ℚ) / 20000000000000000000, (1990028515348851999 : ℚ) / 4000000000000000000, (9795372624046102163 : ℚ) / 20000000000000000000, (4425743978245799 : ℚ) / 312500000000000000, (12454893673584165461 : ℚ) / 12500000000000000000, (594112122546364457 : ℚ) / 6250000000000000000, 0, 0, 0, 0, 0;
    (-362736008367230987 : ℚ) / 100000000000000000000, (-20859366391454856713 : ℚ) / 100000000000000000000, (20223257869138051867 : ℚ) / 100000000000000000000, (-29546358608439647 : ℚ) / 250000000000000000, (17943931410097280891 : ℚ) / 100000000000000000000, (61351416440007320657 : ℚ) / 100000000000000000000, (-7175481325640705983 : ℚ) / 50000000000000000000, (-10975728541972039061 : ℚ) / 25000000000000000000, (13721724867461821779 : ℚ) / 50000000000000000000, (20993756305444058453 : ℚ) / 20000000000000000000, (3667942852165722999 : ℚ) / 5000000000000000000, (1709952200349914147 : ℚ) / 10000000000000000000, 0, 0, 0, 0;
    (10263402230737788049 : ℚ) / 100000000000000000000, (29547809874137496721 : ℚ) / 100000000000000000000, (-12331123343858527067 : ℚ) / 100000000000000000000, (33200478063258166241 : ℚ) / 100000000000000000000, (-2729278026778640003 : ℚ) / 25000000000000000000, (-7758792169372275389 : ℚ) / 20000000000000000000, (691587862705554273 : ℚ) / 20000000000000000000, (22015924774456137977 : ℚ) / 100000000000000000000, (31595209856784350189 : ℚ) / 100000000000000000000, (-4567194489526174839 : ℚ) / 100000000000000000000, (12499469645267324241 : ℚ) / 12500000000000000000, (81429034143382539267 : ℚ) / 100000000000000000000, (811089882967334639 : ℚ) / 3125000000000000000, 0, 0, 0;
    (5828283211304348877 : ℚ) / 100000000000000000000, (-2330019703118886349 : ℚ) / 10000000000000000000, (24446373802239268833 : ℚ) / 100000000000000000000, (-7610252811179425999 : ℚ) / 25000000000000000000, (1423230607139110249 : ℚ) / 10000000000000000000, (15330999085524556741 : ℚ) / 100000000000000000000, (9878647506562715579 : ℚ) / 100000000000000000000, (5060027533400101447 : ℚ) / 25000000000000000000, (-3834179346115767377 : ℚ) / 10000000000000000000, (16996337771516776139 : ℚ) / 100000000000000000000, (-7684941677026422507 : ℚ) / 50000000000000000000, (85477450795328223751 : ℚ) / 100000000000000000000, (97351027565845289309 : ℚ) / 100000000000000000000, (18341716116253393883 : ℚ) / 50000000000000000000, 0, 0;
    (-2459122670084064601 : ℚ) / 50000000000000000000, (1147054325146291103 : ℚ) / 12500000000000000000, (-5300185434906830059 : ℚ) / 50000000000000000000, (1998475478946687833 : ℚ) / 12500000000000000000, (59424818732169327 : ℚ) / 1250000000000000000, (50766456022365943 : ℚ) / 50000000000000000000, (5782187535139621281 : ℚ) / 50000000000000000000, (-870416690193629721 : ℚ) / 50000000000000000000, (31761208464552045783 : ℚ) / 100000000000000000000, (-745776249815385831 : ℚ) / 100000000000000000000, (14699276996913611749 : ℚ) / 100000000000000000000, (-8910855702740827591 : ℚ) / 25000000000000000000, (79355748376929777309 : ℚ) / 100000000000000000000, (105347555556343535703 : ℚ) / 100000000000000000000, (72852784233106991 : ℚ) / 156250000000000000, 0;
    (1074769037397344063 : ℚ) / 25000000000000000000, (5649112399015750617 : ℚ) / 100000000000000000000, (95634650746736249 : ℚ) / 10000000000000000000, (2505401559105302361 : ℚ) / 25000000000000000000, (-263616249049557669 : ℚ) / 25000000000000000000, (11942831057025438387 : ℚ) / 100000000000000000000, (-2023594180374975223 : ℚ) / 100000000000000000000, (-5626982633170208627 : ℚ) / 100000000000000000000, (950225091567913953 : ℚ) / 20000000000000000000, (6605844886175902207 : ℚ) / 100000000000000000000, (224377629641522247 : ℚ) / 50000000000000000000, (17588245364187489189 : ℚ) / 50000000000000000000, (-10547085787689351877 : ℚ) / 50000000000000000000, (3595114596959918673 : ℚ) / 100000000000000000000, (158393194090306009803 : ℚ) / 100000000000000000000, (25771784250714744779 : ℚ) / 100000000000000000000
  ]

def c08 : ℚ := 1 / 5000000000000000
def eta08 : ℚ := 1 / 10000000000000000000

noncomputable def L08R : Matrix (Fin 16) (Fin 16) ℝ := L08.map (algebraMap ℚ ℝ)

/-- The rational certificate matrix `B08 = L08ᴴ L08 + c08 • 1`. -/
noncomputable def B08 : Matrix (Fin 16) (Fin 16) ℝ :=
  L08Rᴴ * L08R + (c08 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ)

theorem bound_L08 : ∀ x : Fin 16 → ℝ,
    (c08 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B08 *ᵥ x) :=
  bound_conjTranspose_mul_self_add L08R (c08 : ℝ) (by norm_num [c08])

theorem B08_isHermitian : B08.IsHermitian := by
  unfold B08
  refine IsHermitian.add (Matrix.isHermitian_conjTranspose_mul_self L08R) ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

/-- The concrete rational certificate matrix `B08` is positive definite. -/
theorem B08_posDef : B08.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos B08_isHermitian ?_
  intro x hx
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hxx_ne : x ⬝ᵥ x ≠ 0 := by
    intro h0
    exact hx (dotProduct_self_eq_zero.mp h0)
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne hxx_nonneg (Ne.symm hxx_ne)
  have hc : (0 : ℝ) < (c08 : ℝ) := by norm_num [c08]
  have h := bound_L08 x
  have hlt : 0 < x ⬝ᵥ (B08 *ᵥ x) := lt_of_lt_of_le (mul_pos hc hxx) h
  simpa using hlt

/-- **Finite-dimensional 16-mode positivity certificate, L = 0.8.**
Any Hermitian 16x16 real matrix entrywise within `10^{-19}` of `B08` is
positive definite. -/
theorem legendre16_L08_posDef_of_entrywise_bound
    (A : Matrix (Fin 16) (Fin 16) ℝ) (hA : A.IsHermitian)
    (hclose : ∀ i j : Fin 16, |A i j - B08 i j| ≤ (eta08 : ℝ)) :
    A.PosDef :=
  posDef_of_entrywise_close A B08 (c08 : ℝ) (eta08 : ℝ)
    (by norm_num [c08]) (by norm_num [eta08])
    bound_L08 hclose (by norm_num [c08, eta08]) hA

end WeilFinite16

#print axioms WeilFinite16.sq_sum_abs_le_card_mul_sum_sq
#print axioms WeilFinite16.abs_quad_sub_le
#print axioms WeilFinite16.bound_conjTranspose_mul_self_add
#print axioms WeilFinite16.posDef_of_entrywise_close
#print axioms WeilFinite16.bound_L05
#print axioms WeilFinite16.B05_isHermitian
#print axioms WeilFinite16.B05_posDef
#print axioms WeilFinite16.legendre16_L05_posDef_of_entrywise_bound
#print axioms WeilFinite16.bound_L08
#print axioms WeilFinite16.B08_isHermitian
#print axioms WeilFinite16.B08_posDef
#print axioms WeilFinite16.legendre16_L08_posDef_of_entrywise_bound
