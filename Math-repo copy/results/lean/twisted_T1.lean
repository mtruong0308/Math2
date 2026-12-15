/-
  The `φ`-ladder algebra of `results/tex/twisted.tex` — target T1 of the
  twisted-amplitude formalisation.

  Paper notation.  At `r = φ` the ladder coordinate is `n = (n₄,n₀) ↦ n₄ + n₀φ` in the
  maximal order `ℤ[φ]` (open problem 4 of the note), the norm form is
  `N(x,y) = x² + x·y − y²`, and `M = [[1,1],[1,2]]` is multiplication by the totally
  positive unit `φ² = 1 + φ`, whose norm is `1` (see `N_mul`, `N_one_one`, `N_Mact`).

  What this file proves (nothing else is claimed):

  * `N_MactZ`, `Nv_mulVec`, `Nv_pow_mulVec`, `N_pow` — `N(Mx) = N(x)` for every `x ∈ ℤ²`, hence `N` is
    constant on every ladder `{M^k x : k ≥ 0}`.  This is the invariant that makes the
    ladder weight `w_O = ((r−r′)/(2r·N_O))³` of `twisted.tex` §2 well defined, and it is
    the statement the note uses at `φ` ("`Q` is not `M`-invariant" for `√D`, but `N_R`
    is).
  * `N_mul`, `N_one_one`, `N_phi`, `four_N`, `N_phi_unit` — `N` is the multiplicative
    norm form of `ℚ(√5)` (`4N(x,y) = (2x+y)² − 5y²`), `N(1) = 1`, `N(φ) = −1`, and the
    norm `−1` unit is `(x,y) ↦ (y, x+y)`.
  * `MZ_det`, `MZ_sq` — `M ∈ SL₂(ℤ)` and `M² = 2·I + 3·[[0,1],[1,1]]` over `ℤ`.
  * `M3_sq`, `M3_pow_four`, `M3_orderOf` — over `ℤ/3` the reduction of `M` satisfies
    `M² = −1` and `M⁴ = 1`, and has order exactly `4`.
  * `L`, `line`, `L_cover_aux`, `L_unique_aux`, `existsUnique_zero`, `line_zero`–`line_three`,
    `lines_card`, `lines_union`, `lines_disjoint` — the four linear forms `x`, `x+y`, `x−y`,
    `y` vanish on four lines of `(ℤ/3)²`, each of cardinality `3` (the origin and two
    nonzero classes), and these partition the eight nonzero classes: **every nonzero class
    of `(ℤ/3)²` lies on exactly one of the four lines.**
  * `L_zero_comp_Mact`–`L_three_comp_Mact`, `Mact_mem_line_zero`–`Mact_mem_line_three`,
    `Mact_sq`, `Mact_pow_four` — the matrix `M` acts on `(ℤ/3)²` as the product of the two
    2-cycles `x ↔ x+y` and `y ↔ x−y` of lines, and `M² = −1` fixes every line.
  * (`cor:period` / `cor:phi` of the note, linear-algebra part only) `orderOf M2phi = 3`:
    at `φ` the reduction of `M` mod `2` has order `3` on the three nonzero classes of
    `(ℤ/2)²`, so the three nontrivial characters have equal ladder period.
  * (`rem:s8` of the note) at `√8` the reduction of `M` mod `2` is not the identity, and
    yet the character `(-1)^{n₄}` is fixed, while `(-1)^{n₀}` has order `2`.
-/
import Mathlib

namespace TwistedPhiLadder

/-! ## 1. The form `N`, the matrix `M`, and invariance over `ℤ` -/

/-- The norm form of `ℤ[φ]` in `φ`-coordinates `n = (x,y) ↦ x + y·φ`:
`N(x,y) = x² + x·y − y²`.  (`twisted.tex`, open problem 4: `N_R(n₄ + φn₀)`.) -/
def N (x y : ℤ) : ℤ := x ^ 2 + x * y - y ^ 2

/-- `M = [[1,1],[1,2]]` as a matrix over `ℤ`. -/
def MZ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 2]

/-- The same action, on pairs: `x ↦ (x₁ + x₂, x₁ + 2x₂)`. -/
def MactZ (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + v.2, v.1 + 2 * v.2)

/-- `Nv v = N(v₀, v₁)` for a column vector `v : ℤ²`. -/
def Nv (v : Fin 2 → ℤ) : ℤ := N (v 0) (v 1)

/-- The main invariance: `N(Mx) = N(x)` for every `x ∈ ℤ²`. -/
theorem N_MactZ (v : ℤ × ℤ) : N (MactZ v).1 (MactZ v).2 = N v.1 v.2 := by
  obtain ⟨x, y⟩ := v
  simp only [MactZ, N]
  ring

/-- `N` is multiplicative: `N(uv) = N(u)N(v)` for the product
`(a,b)(x,y) = (ax + by, ay + bx + by)` of `ℤ[φ]` in `φ`-coordinates. -/
theorem N_mul (a b x y : ℤ) :
    N (a * x + b * y) (a * y + b * x + b * y) = N a b * N x y := by
  simp only [N]; ring

/-- `N(1) = 1`: the unit `1 + φ = φ²` has norm `1`. -/
theorem N_one_one : N 1 1 = 1 := by simp [N]

/-- `N(φ) = −1`: `φ` is the norm `−1` unit of `ℤ[φ]`. -/
theorem N_phi : N 0 1 = -1 := by simp [N]

/-- Multiplication by `1 + φ = φ²` is exactly `M`. -/
theorem MactZ_eq_mul (v : ℤ × ℤ) :
    MactZ v = (1 * v.1 + 1 * v.2, 1 * v.2 + 1 * v.1 + 1 * v.2) := by
  obtain ⟨x, y⟩ := v
  simp only [MactZ, Prod.mk.injEq]
  constructor <;> ring

/-- `N(Mx) = N(x)` is multiplicativity and `N(φ²) = 1`. -/
theorem N_MactZ' (v : ℤ × ℤ) : N (MactZ v).1 (MactZ v).2 = N 1 1 * N v.1 v.2 := by
  rw [N_MactZ, N_one_one, one_mul]

/-- `4·N(x,y) = (2x+y)² − 5y²`: `N` is the norm of `ℚ(√5)` in `φ`-coordinates. -/
theorem four_N (x y : ℤ) : 4 * N x y = (2 * x + y) ^ 2 - 5 * y ^ 2 := by
  simp only [N]; ring

/-- The norm `−1` unit `(x,y) ↦ (y, x+y)` (multiplication by `φ`) changes the sign of `N`. -/
theorem N_phi_unit (x y : ℤ) : N y (x + y) = - N x y := by
  simp only [N]; ring

theorem MZ_det : MZ.det = 1 := by
  simp [MZ, Matrix.det_fin_two]

/-- `M² = 2·I + 3·[[0,1],[1,1]]` over `ℤ`; reduced mod `3` this is `−I`. -/
theorem MZ_sq : MZ * MZ = !![2, 3; 3, 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- `N(Mv) = N(v)` for column vectors, i.e. the matrix form of `N_MactZ`. -/
theorem Nv_mulVec (v : Fin 2 → ℤ) : Nv (MZ.mulVec v) = Nv v := by
  have h0 : MZ.mulVec v 0 = v 0 + v 1 := by
    simp [MZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : MZ.mulVec v 1 = v 0 + 2 * v 1 := by
    simp [MZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Nv, N, h0, h1]
  ring

/-- The ladder invariant: `N(M^k x) = N(x)` for every `k ≥ 0`.  Hence `N` is constant on
the ladder `{M^k x}` and the weight `w_O ∝ N_O^{-3}` is well defined. -/
theorem Nv_pow_mulVec (k : ℕ) : ∀ v : Fin 2 → ℤ, Nv ((MZ ^ k).mulVec v) = Nv v := by
  induction k with
  | zero => intro v; simp
  | succ n ih =>
      intro v
      rw [pow_succ, ← Matrix.mulVec_mulVec, ih, Nv_mulVec]

/-- Pair form of the ladder invariant, with `M^k` acting on pairs. -/
theorem N_pow (k : ℕ) : ∀ v : ℤ × ℤ, N ((MactZ^[k]) v).1 ((MactZ^[k]) v).2 = N v.1 v.2 := by
  intro v
  induction k generalizing v with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, N_MactZ]

/-! ## 2. `M` over `ℤ/3`: `M² = −1`, `M⁴ = 1`, order `4` -/

/-- `M = [[1,1],[1,2]]` over `ℤ/3`. -/
def M3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, 2]

/-- `M3` is the reduction of `MZ` mod `3`. -/
theorem M3_eq_cast : M3 = (Int.castRingHom (ZMod 3)).mapMatrix MZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M3, MZ, RingHom.mapMatrix]

/-- `M² = −1` over `ℤ/3`. -/
theorem M3_sq : M3 * M3 = -1 := by
  rw [M3_eq_cast, ← map_mul, MZ_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `M² = −1` in power form. -/
theorem M3_sq_pow : M3 ^ 2 = -1 := by
  rw [pow_two]
  exact M3_sq

/-- `M² ≠ 1` over `ℤ/3` (`−1 ≠ 1` there), so `M` does not have order `2`. -/
theorem M3_sq_ne_one : M3 ^ 2 ≠ 1 := by
  rw [M3_sq_pow]
  decide

theorem M3_ne_one : M3 ≠ 1 := by decide

/-- `M⁴ = 1` over `ℤ/3`, deduced from `M² = −1`. -/
theorem M3_pow_four : M3 ^ 4 = 1 := by
  calc M3 ^ 4 = M3 ^ (2 * 2) := by norm_num
    _ = (M3 ^ 2) ^ 2 := pow_mul ..
    _ = (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 2 := by rw [M3_sq_pow]
    _ = 1 := by rw [pow_two, neg_mul_neg, one_mul]

/-- The order of `M` in `GL₂(ℤ/3)` is exactly `4`. -/
theorem M3_orderOf : orderOf M3 = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨M3_pow_four, ?_⟩
  intro m hm _
  interval_cases m <;> decide

/-! ## 3. The four forms, and the four lines that partition `(ℤ/3)² ∖ {0}` -/

/-- The four linear forms `x`, `x+y`, `x−y`, `y` on `(ℤ/3)²`. -/
def L : Fin 4 → (ZMod 3 × ZMod 3) → ZMod 3
  | 0 => fun v => v.1
  | 1 => fun v => v.1 + v.2
  | 2 => fun v => v.1 - v.2
  | 3 => fun v => v.2

/-- The line cut out by the `i`-th form. -/
def line (i : Fin 4) : Finset (ZMod 3 × ZMod 3) :=
  Finset.univ.filter (fun v => L i v = 0)

theorem mem_line (i : Fin 4) (v : ZMod 3 × ZMod 3) : v ∈ line i ↔ L i v = 0 := by
  simp [line]

/-- Covering: every nonzero class lies on at least one of the four lines. -/
theorem L_cover_aux : ∀ v : ZMod 3 × ZMod 3, v ≠ 0 →
    (L 0 v = 0 ∨ L 1 v = 0 ∨ L 2 v = 0 ∨ L 3 v = 0) := by decide

/-- Separation: a nonzero class lies on at most one of the four lines. -/
theorem L_unique_aux : ∀ v : ZMod 3 × ZMod 3, v ≠ 0 →
    ∀ i j : Fin 4, L i v = 0 → L j v = 0 → i = j := by decide

/-- **Every nonzero class of `(ℤ/3)²` lies on exactly one of the four lines.** -/
theorem existsUnique_zero (v : ZMod 3 × ZMod 3) (hv : v ≠ 0) : ∃! i : Fin 4, L i v = 0 := by
  rcases L_cover_aux v hv with h | h | h | h
  · exact ⟨0, h, fun j hj => L_unique_aux v hv j 0 hj h⟩
  · exact ⟨1, h, fun j hj => L_unique_aux v hv j 1 hj h⟩
  · exact ⟨2, h, fun j hj => L_unique_aux v hv j 2 hj h⟩
  · exact ⟨3, h, fun j hj => L_unique_aux v hv j 3 hj h⟩

/-- The `x`-line is `{(0,1), (0,2)}` together with the origin. -/
theorem line_zero : line 0 = ({0, (0, 1), (0, 2)} : Finset (ZMod 3 × ZMod 3)) := by decide

/-- The `(x+y)`-line is `{(1,2), (2,1)}` together with the origin. -/
theorem line_one : line 1 = ({0, (1, 2), (2, 1)} : Finset (ZMod 3 × ZMod 3)) := by decide

/-- The `(x−y)`-line is `{(1,1), (2,2)}` together with the origin. -/
theorem line_two : line 2 = ({0, (1, 1), (2, 2)} : Finset (ZMod 3 × ZMod 3)) := by decide

/-- The `y`-line is `{(1,0), (2,0)}` together with the origin. -/
theorem line_three : line 3 = ({0, (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod 3)) := by decide

/-- Each line has three classes: the origin and two nonzero classes. -/
theorem lines_card (i : Fin 4) : (line i).card = 3 := by
  fin_cases i <;> decide

/-- The four lines exhaust `(ℤ/3)²`. -/
theorem lines_union : line 0 ∪ line 1 ∪ line 2 ∪ line 3 = Finset.univ := by decide

/-- The four lines meet pairwise only in the origin: their nonzero parts are disjoint. -/
theorem lines_disjoint (i j : Fin 4) (hij : i ≠ j) :
    (line i \ {0}) ∩ (line j \ {0}) = ∅ := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- The nonzero parts are pairwise disjoint, in `Disjoint` form. -/
theorem lines_disjoint' (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (line i \ {0}) (line j \ {0}) := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  exact lines_disjoint i j hij

/-! ## 4. `M` permutes the four lines -/

/-- The reduction of `M` mod `3`, acting on pairs. -/
def Mact (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (v.1 + v.2, v.1 + 2 * v.2)

/-- The pair action is the matrix action. -/
def toVec (v : ZMod 3 × ZMod 3) : Fin 2 → ZMod 3 := ![v.1, v.2]

theorem toVec_Mact : ∀ v : ZMod 3 × ZMod 3, toVec (Mact v) = M3.mulVec (toVec v) := by decide

/-- `x ∘ M = (x+y)`. -/
theorem L_zero_comp_Mact : ∀ v : ZMod 3 × ZMod 3, L 0 (Mact v) = L 1 v := by decide

/-- `(x+y) ∘ M = −x`. -/
theorem L_one_comp_Mact : ∀ v : ZMod 3 × ZMod 3, L 1 (Mact v) = - L 0 v := by decide

/-- `(x−y) ∘ M = −y`. -/
theorem L_two_comp_Mact : ∀ v : ZMod 3 × ZMod 3, L 2 (Mact v) = - L 3 v := by decide

/-- `y ∘ M = (x−y)`. -/
theorem L_three_comp_Mact : ∀ v : ZMod 3 × ZMod 3, L 3 (Mact v) = L 2 v := by decide

/-- `M` maps the `(x+y)`-line onto the `x`-line. -/
theorem Mact_mem_line_zero (v : ZMod 3 × ZMod 3) : Mact v ∈ line 0 ↔ v ∈ line 1 := by
  rw [mem_line, mem_line, L_zero_comp_Mact]

/-- `M` maps the `x`-line onto the `(x+y)`-line. -/
theorem Mact_mem_line_one (v : ZMod 3 × ZMod 3) : Mact v ∈ line 1 ↔ v ∈ line 0 := by
  rw [mem_line, mem_line, L_one_comp_Mact, neg_eq_zero]

/-- `M` maps the `y`-line onto the `(x−y)`-line. -/
theorem Mact_mem_line_two (v : ZMod 3 × ZMod 3) : Mact v ∈ line 2 ↔ v ∈ line 3 := by
  rw [mem_line, mem_line, L_two_comp_Mact, neg_eq_zero]

/-- `M` maps the `(x−y)`-line onto the `y`-line. -/
theorem Mact_mem_line_three (v : ZMod 3 × ZMod 3) : Mact v ∈ line 3 ↔ v ∈ line 2 := by
  rw [mem_line, mem_line, L_three_comp_Mact]

/-- `M² = −1` on `(ℤ/3)²`. -/
theorem Mact_sq : ∀ v : ZMod 3 × ZMod 3, Mact (Mact v) = -v := by decide

/-- `M⁴ = 1` on `(ℤ/3)²`. -/
theorem Mact_pow_four : ∀ v : ZMod 3 × ZMod 3, Mact (Mact (Mact (Mact v))) = v := by decide

/-- Each of the four forms is odd: `L i (−v) = −L i v`. -/
theorem L_neg_aux : ∀ (i : Fin 4) (v : ZMod 3 × ZMod 3), L i (-v) = - L i v := by decide

/-- Since `M² = −1` fixes every line, `M` induces the permutation
`(x ↔ x+y)(y ↔ x−y)` of the four lines: a product of two 2-cycles. -/
theorem Mact_sq_mem_line (i : Fin 4) (v : ZMod 3 × ZMod 3) :
    Mact (Mact v) ∈ line i ↔ v ∈ line i := by
  rw [Mact_sq, mem_line, mem_line, L_neg_aux, neg_eq_zero]

/-! ## 5. The period algebra: `cor:phi` at `φ` and `rem:s8` at `√8`, mod `2` -/

/-- At `φ`, `M = [[1,1],[1,2]] ≡ [[1,1],[1,0]] (mod 2)` has order `3` in `GL₂(ℤ/2)`, and
its transpose cycles the three nonzero classes of `(ℤ/2)²` (`M2phi_transpose_cycle`).
This is the linear-algebra content of `cor:phi` ("the matrix `M` has order `3` on the
three non-zero classes"). -/
def M2phi : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 1, 0]

theorem M2phi_orderOf : orderOf M2phi = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm _
  interval_cases m <;> decide

/-- The reduction of `M = [[1,1],[1,2]]` mod `2`. -/
theorem M2phi_eq_cast : M2phi = (Int.castRingHom (ZMod 2)).mapMatrix MZ := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [M2phi, MZ, RingHom.mapMatrix]
  all_goals decide

/-- `Mᵀ = M (mod 2)` cycles the three nontrivial characters of `(ℤ/2)²`:
`(1,0) ↦ (1,1) ↦ (0,1) ↦ (1,0)`.  This is the class-cycle statement of `cor:phi`. -/
theorem M2phi_transpose_cycle :
    M2phi.transpose.mulVec ![(1 : ZMod 2), 0] = ![(1 : ZMod 2), 1] ∧
    M2phi.transpose.mulVec ![(1 : ZMod 2), 1] = ![(0 : ZMod 2), 1] ∧
    M2phi.transpose.mulVec ![(0 : ZMod 2), 1] = ![(1 : ZMod 2), 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> decide)

/-- At `√8` the unit matrix is `M = [[3,8],[1,3]]`, which is `[[1,0],[1,1]] (mod 2)`:
not the identity. -/
def M8 : Matrix (Fin 2) (Fin 2) ℤ := !![3, 8; 1, 3]

/-- `M` at `√8`, reduced mod `2`, is `[[1,0],[1,1]] ≠ 1`. -/
theorem M8_mod_two_ne_one : (Int.castRingHom (ZMod 2)).mapMatrix M8 ≠ 1 := by decide

/-- At `√8` the exponent vector `(1,0) = e` of `(-1)^{n₄}` is fixed by `Mᵀ (mod 2)`. -/
theorem M8_transpose_fixes_e10 :
    ((Int.castRingHom (ZMod 2)).mapMatrix M8).transpose.mulVec ![(1 : ZMod 2), 0]
      = ![(1 : ZMod 2), 0] := by decide

/-- At `√8` the exponent vector `(0,1)` of `(-1)^{n₀}` is moved, with order `2`: `h = 2`
(`rem:s8`). -/
theorem M8_transpose_ord_n0 :
    ((Int.castRingHom (ZMod 2)).mapMatrix M8).transpose.mulVec ![(0 : ZMod 2), 1]
        = ![(1 : ZMod 2), 1] ∧
      ((Int.castRingHom (ZMod 2)).mapMatrix M8).transpose.mulVec ![(1 : ZMod 2), 1]
        = ![(0 : ZMod 2), 1] := by
  constructor
  · ext i
    fin_cases i
    all_goals simp [M8, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    all_goals decide
  · ext i
    fin_cases i
    all_goals simp [M8, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    all_goals decide

end TwistedPhiLadder

/-! ## Axiom audit -/

#print axioms TwistedPhiLadder.N_MactZ
#print axioms TwistedPhiLadder.N_mul
#print axioms TwistedPhiLadder.Nv_pow_mulVec
#print axioms TwistedPhiLadder.N_pow
#print axioms TwistedPhiLadder.M3_sq
#print axioms TwistedPhiLadder.M3_pow_four
#print axioms TwistedPhiLadder.M3_orderOf
#print axioms TwistedPhiLadder.existsUnique_zero
#print axioms TwistedPhiLadder.lines_card
#print axioms TwistedPhiLadder.lines_union
#print axioms TwistedPhiLadder.lines_disjoint'
#print axioms TwistedPhiLadder.Mact_sq_mem_line
#print axioms TwistedPhiLadder.Mact_pow_four
#print axioms TwistedPhiLadder.M2phi_orderOf
#print axioms TwistedPhiLadder.M2phi_transpose_cycle
#print axioms TwistedPhiLadder.M8_transpose_ord_n0
