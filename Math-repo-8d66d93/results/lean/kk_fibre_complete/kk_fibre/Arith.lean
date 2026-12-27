import SigmaCount
open PhiOrbit

namespace Fibre

theorem rho_one : rho 1 = 1 := by
  classical
  haveI : NeZero (1:ℕ) := ⟨by omega⟩
  rw [rho, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  refine ⟨⟨0, ?_⟩, ?_⟩
  · exact Subsingleton.elim _ _
  · intro x
    apply Subtype.ext
    exact Subsingleton.elim _ _

theorem rho_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : m.Coprime n) :
    rho (m * n) = rho m * rho n := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero (m * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have e := ZMod.chineseRemainder hcop
  have equiv : {v : ZMod (m * n) // v ^ 2 - v - 1 = 0} ≃
      ({v : ZMod m // v ^ 2 - v - 1 = 0} × {v : ZMod n // v ^ 2 - v - 1 = 0}) :=
  { toFun := fun v =>
      ⟨⟨(e v.1).1, by
        have h := congr_arg (fun x : ZMod m × ZMod n => x.1)
          (show e (v.1 ^ 2 - v.1 - 1) = 0 by rw [v.2, map_zero])
        simpa using h⟩,
      ⟨(e v.1).2, by
        have h := congr_arg (fun x : ZMod m × ZMod n => x.2)
          (show e (v.1 ^ 2 - v.1 - 1) = 0 by rw [v.2, map_zero])
        simpa using h⟩⟩
    invFun := fun p => ⟨e.symm (p.1.1, p.2.1), by
      apply e.injective
      have h := e.apply_symm_apply (p.1.1, p.2.1)
      simp only [map_sub, map_pow, map_one, map_zero, h]
      exact Prod.ext p.1.2 p.2.2⟩
    left_inv := fun v => by
      apply Subtype.ext
      show e.symm (e v.1) = v.1
      exact e.symm_apply_apply v.1
    right_inv := fun p => by
      apply Prod.ext
      · apply Subtype.ext
        show (e (e.symm (p.1.1, p.2.1))).1 = p.1.1
        rw [e.apply_symm_apply]
      · apply Subtype.ext
        show (e (e.symm (p.1.1, p.2.1))).2 = p.2.1
        rw [e.apply_symm_apply] }
  show Nat.card {v : ZMod (m * n) // v ^ 2 - v - 1 = 0} = _ * _
  rw [Nat.card_congr equiv, Nat.card_prod]
  rfl


end Fibre
