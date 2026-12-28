import Erg

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma PellData_u_gt_one (P : PellData) : 1 < P.u := by
  have hu := P.u_pos
  have hv := P.v_pos
  have hD : (0 : ℤ) < (P.D : ℤ) := by exact_mod_cast (lt_trans zero_lt_one P.D_gt_one)
  have hu_ge : 1 ≤ P.u := by omega
  have hu_ne : P.u ≠ 1 := by
    intro h1
    have hv2 : (0 : ℤ) < P.v ^ 2 := pow_pos hv 2
    have hmul : (0 : ℤ) < (P.D : ℤ) * P.v ^ 2 := mul_pos hD hv2
    have hnorm := P.norm
    rw [h1] at hnorm
    nlinarith
  omega

lemma Mmul_iter_form (P : PellData) (k : ℕ) :
    ∃ A B : ℤ, A ^ 2 - (P.D : ℤ) * B ^ 2 = 1 ∧
      (1 ≤ k → 1 < A ∧ 0 < B) ∧
      (∀ a b : ℤ, (Mmul P)^[k] (a, b) =
        (A * a + (P.D : ℤ) * B * b, B * a + A * b)) := by
  induction k with
  | zero =>
      refine ⟨1, 0, by norm_num, by omega, fun a b => ?_⟩
      simp
  | succ k ih =>
      obtain ⟨A, B, hnorm, hpos, hform⟩ := ih
      by_cases hk : k = 0
      · subst k
        refine ⟨P.u, P.v, P.norm, ?_, fun a b => ?_⟩
        · intro _
          exact ⟨PellData_u_gt_one P, P.v_pos⟩
        · change Mmul P (a, b) =
            (P.u * a + (P.D : ℤ) * P.v * b, P.v * a + P.u * b)
          rfl
      · have hk1 : 1 ≤ k := by omega
        obtain ⟨hA, hB⟩ := hpos hk1
        let A' : ℤ := P.u * A + (P.D : ℤ) * P.v * B
        let B' : ℤ := P.v * A + P.u * B
        have hu := PellData_u_gt_one P
        have hDpos : (0 : ℤ) < (P.D : ℤ) := by
          exact_mod_cast (lt_trans zero_lt_one P.D_gt_one)
        have hv := P.v_pos
        have hu0 := P.u_pos
        have hA' : 1 < A' := by
          have h1 : 1 < P.u * A := by nlinarith
          have hrest : 0 ≤ (P.D : ℤ) * P.v * B := by positivity
          dsimp [A']
          nlinarith
        have hB' : 0 < B' := by
          have h1 : 0 < P.v * A := mul_pos hv (by omega)
          have h2 : 0 < P.u * B := mul_pos hu0 hB
          dsimp [B']
          linarith
        have hnorm' : A' ^ 2 - (P.D : ℤ) * B' ^ 2 = 1 := by
          have hident : A' ^ 2 - (P.D : ℤ) * B' ^ 2 =
              (P.u ^ 2 - (P.D : ℤ) * P.v ^ 2) * (A ^ 2 - (P.D : ℤ) * B ^ 2) := by
            dsimp [A', B']
            ring
          rw [P.norm, hnorm] at hident
          simpa using hident
        refine ⟨A', B', hnorm', ?_, fun a b => ?_⟩
        · intro _
          exact ⟨hA', hB'⟩
        · rw [Function.iterate_succ_apply']
          rw [hform a b]
          simp only [Mmul]
          dsimp [A', B']
          ring

lemma Mmul_iter_form_no_period (P : PellData) {k : ℕ} (hk : 1 ≤ k)
    {a b : ℤ} (hab : (a, b) ≠ 0) :
    (Mmul P)^[k] (a, b) ≠ (a, b) := by
  obtain ⟨A, B, hnorm, hpos, hform⟩ := Mmul_iter_form P k
  obtain ⟨hA, hB⟩ := hpos hk
  intro heq
  have h := hform a b
  rw [heq] at h
  have hx : A * a + (P.D : ℤ) * B * b = a := (congrArg Prod.fst h).symm
  have hy : B * a + A * b = b := (congrArg Prod.snd h).symm
  have h1 : (A - 1) * a + (P.D : ℤ) * B * b = 0 := by linarith
  have h2 : B * a + (A - 1) * b = 0 := by linarith
  have hmul : ((A - 1) ^ 2 - (P.D : ℤ) * B ^ 2) * a = 0 := by
    have hcalc : ((A - 1) ^ 2 - (P.D : ℤ) * B ^ 2) * a =
        (A - 1) * ((A - 1) * a + (P.D : ℤ) * B * b) -
          ((P.D : ℤ) * B) * (B * a + (A - 1) * b) := by ring
    rw [hcalc, h1, h2]
    ring
  have hcoef : (A - 1) ^ 2 - (P.D : ℤ) * B ^ 2 = -2 * (A - 1) := by
    have h := hnorm
    nlinarith
  rw [hcoef] at hmul
  have hA1 : A - 1 ≠ 0 := by omega
  have ha : a = 0 := by
    have hne : (-2 * (A - 1)) ≠ 0 := by
      intro h0
      have : A - 1 = 0 := by nlinarith
      exact hA1 this
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hb : b = 0 := by
    have hDpos : (0 : ℤ) < (P.D : ℤ) := by
      exact_mod_cast (lt_trans zero_lt_one P.D_gt_one)
    have hDB : (P.D : ℤ) * B ≠ 0 := by positivity
    have h3 := h1
    rw [ha] at h3
    have : (P.D : ℤ) * B * b = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hDB
  apply hab
  ext <;> simp [ha, hb]

lemma funToPair_Mfun (P : PellData) (n : Fin 2 → ℤ) :
    funToPair (Mfun P n) = Mmul P (funToPair n) := by
  simp [Mfun, funToPair_pairToFun]

lemma funToPair_Mfun_iter (P : PellData) (k : ℕ) (n : Fin 2 → ℤ) :
    funToPair ((Mfun P)^[k] n) = (Mmul P)^[k] (funToPair n) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', funToPair_Mfun, ih]

lemma Mmul_injective (P : PellData) : Function.Injective (Mmul P) := by
  intro x y hxy
  have hleft : ∀ z : ℤ × ℤ,
      (P.u * (Mmul P z).1 - (P.D : ℤ) * P.v * (Mmul P z).2,
        -P.v * (Mmul P z).1 + P.u * (Mmul P z).2) = z := by
    intro z
    obtain ⟨a, b⟩ := z
    simp only [Mmul]
    have h1 : P.u * (P.u * a + (P.D : ℤ) * P.v * b) -
        (P.D : ℤ) * P.v * (P.v * a + P.u * b) = a := by
      linear_combination a * P.norm
    have h2 : -P.v * (P.u * a + (P.D : ℤ) * P.v * b) +
        P.u * (P.v * a + P.u * b) = b := by
      linear_combination b * P.norm
    exact Prod.ext h1 h2
  have h := congrArg (fun z : ℤ × ℤ =>
    (P.u * z.1 - (P.D : ℤ) * P.v * z.2,
      -P.v * z.1 + P.u * z.2)) hxy
  calc x = (P.u * (Mmul P x).1 - (P.D : ℤ) * P.v * (Mmul P x).2,
        -P.v * (Mmul P x).1 + P.u * (Mmul P x).2) := (hleft x).symm
    _ = (P.u * (Mmul P y).1 - (P.D : ℤ) * P.v * (Mmul P y).2,
        -P.v * (Mmul P y).1 + P.u * (Mmul P y).2) := h
    _ = y := hleft y

lemma Mfun_iter_injective_of_ne_zero (P : PellData) {n : Fin 2 → ℤ} (hn : n ≠ 0) :
    Function.Injective (fun k : ℕ => (Mfun P)^[k] n) := by
  have hp : funToPair n ≠ 0 := by
    intro h
    apply hn
    funext i
    fin_cases i <;> simp [funToPair] at h <;> simp [h.1, h.2]
  suffices h : ∀ k l : ℕ, k < l → (Mfun P)^[k] n = (Mfun P)^[l] n → k = l by
    intro k l hkl
    rcases lt_trichotomy k l with hlt | heq | hgt
    · exact h k l hlt hkl
    · exact heq
    · exact (h l k hgt hkl.symm).symm
  intro k l hlt hkl
  by_contra hne
  have hpair := congrArg funToPair hkl
  rw [funToPair_Mfun_iter, funToPair_Mfun_iter] at hpair
  let d := l - k
  have hl : l = k + d := by omega
  rw [hl, Function.iterate_add_apply] at hpair
  have hinj : ∀ m : ℕ, Function.Injective ((Mmul P)^[m]) := by
    intro m
    induction m with
    | zero => exact Function.injective_id
    | succ m ih =>
        have heq : (Mmul P)^[m + 1] = (Mmul P) ∘ (Mmul P)^[m] := by
          funext x
          rw [Function.iterate_succ_apply']
          rfl
        rw [heq]
        exact (Mmul_injective P).comp ih
  have hfix : (Mmul P)^[d] (funToPair n) = funToPair n := by
    apply hinj k
    rw [hpair]
  have hd1 : 1 ≤ d := by omega
  exact Mmul_iter_form_no_period P hd1 hp hfix

end T7

end
