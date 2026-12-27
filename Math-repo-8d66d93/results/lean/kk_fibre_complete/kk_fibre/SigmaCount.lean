import TripleCount
open PhiOrbit

namespace Fibre

/-- Integer representatives of roots of `X²-X-1` mod `u`. -/
abbrev VSet (u : ℕ) : Type :=
  {v : ℤ // 0 ≤ v ∧ v < (u : ℤ) ∧ (u : ℤ) ∣ v ^ 2 - v - 1}

/-- The model sigma type: `u | N` with `N/u` a square, and a root of `X²-X-1` mod `u`. -/
abbrev SigmaType (N : ℕ) : Type :=
  Σ u : {u : ℕ // u ∈ N.divisors.filter (fun u => IsSquare (N / u))}, VSet u.1

noncomputable def dataToSigma (N : ℕ) (hN : 1 ≤ N) (p : TripleData N) : SigmaType N :=
  ⟨⟨p.1.2.1, by
    obtain ⟨⟨d, u, v⟩, hd, hu, hv0, hvu, hdiv, hNd⟩ := p
    dsimp only at hd hu hv0 hvu hdiv hNd ⊢
    have hu_dvd : u ∣ N := ⟨d ^ 2, by rw [← hNd, mul_comm]⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Nat.mem_divisors]; exact ⟨hu_dvd, by omega⟩
    · refine ⟨d, ?_⟩
      have h1 : N / u * u = d ^ 2 * u := by rw [Nat.div_mul_cancel hu_dvd, hNd]
      have h2 : N / u = d ^ 2 := Nat.mul_right_cancel (by omega : 0 < u) h1
      rw [h2]; ring⟩,
    ⟨p.1.2.2, by
    obtain ⟨⟨d, u, v⟩, hd, hu, hv0, hvu, hdiv, hNd⟩ := p
    dsimp only at hd hu hv0 hvu hdiv hNd ⊢
    exact ⟨hv0, hvu, hdiv⟩⟩⟩

noncomputable def sigmaToData (N : ℕ) (hN : 1 ≤ N) (q : SigmaType N) : TripleData N :=
  ⟨(Nat.sqrt (N / q.1.1), q.1.1, q.2.1), by
    obtain ⟨⟨u, hu⟩, ⟨v, hv0, hvu, hdiv⟩⟩ := q
    dsimp only
    obtain ⟨hu_mem, hsq⟩ := Finset.mem_filter.mp hu
    have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu_mem
    have hu_dvd : u ∣ N := (Nat.mem_divisors.mp hu_mem).1
    have hsqrt : Nat.sqrt (N / u) ^ 2 = N / u := by
      obtain ⟨r, hr⟩ := hsq
      have h1 : N / u = r ^ 2 := by rw [hr]; ring
      rw [h1, Nat.sqrt_eq']
    have hd1 : 1 ≤ Nat.sqrt (N / u) := by
      have hne : N / u ≠ 0 := by
        intro h0
        have := Nat.div_mul_cancel hu_dvd
        rw [h0, zero_mul] at this
        omega
      have h2 : 1 ≤ Nat.sqrt (N / u) ^ 2 := by rw [hsqrt]; omega
      nlinarith
    refine ⟨hd1, hu_pos, hv0, hvu, hdiv, ?_⟩
    rw [hsqrt, Nat.div_mul_cancel hu_dvd]⟩

@[simp] theorem sigmaToData_coe (N : ℕ) (hN : 1 ≤ N) (q : SigmaType N) :
    ((sigmaToData N hN q : TripleData N) : ℕ × ℕ × ℤ) =
      (Nat.sqrt (N / q.1.1), q.1.1, q.2.1) := rfl

@[simp] theorem dataToSigma_fst (N : ℕ) (hN : 1 ≤ N) (p : TripleData N) :
    (dataToSigma N hN p).1.1 = p.1.2.1 := rfl

@[simp] theorem dataToSigma_snd (N : ℕ) (hN : 1 ≤ N) (p : TripleData N) :
    (dataToSigma N hN p).2.1 = p.1.2.2 := rfl

theorem sigmaToData_dataToSigma (N : ℕ) (hN : 1 ≤ N) (p : TripleData N) :
    sigmaToData N hN (dataToSigma N hN p) = p := by
  obtain ⟨⟨d, u, v⟩, hd, hu, hv0, hvu, hdiv, hNd⟩ := p
  dsimp only at hd hu hv0 hvu hdiv hNd
  have hu_dvd : u ∣ N := ⟨d ^ 2, by rw [← hNd, mul_comm]⟩
  have hu_pos : 0 < u := by omega
  have hd_sq : d ^ 2 = N / u := by
    have h1 : N / u * u = d ^ 2 * u := by rw [Nat.div_mul_cancel hu_dvd, hNd]
    exact (Nat.mul_right_cancel hu_pos h1).symm
  have ha : (dataToSigma N hN ⟨(d, u, v), hd, hu, hv0, hvu, hdiv, hNd⟩).1.1 = u := by
    rw [dataToSigma_fst]
  have hb : (dataToSigma N hN ⟨(d, u, v), hd, hu, hv0, hvu, hdiv, hNd⟩).2.1 = v := by
    rw [dataToSigma_snd]
  apply Subtype.ext
  rw [sigmaToData_coe]
  apply Prod.ext
  · change Nat.sqrt (N / (dataToSigma N hN ⟨(d, u, v), hd, hu, hv0, hvu, hdiv, hNd⟩).1.1) = d
    rw [ha, ← hd_sq, Nat.sqrt_eq']
  · apply Prod.ext
    · exact ha
    · exact hb

theorem dataToSigma_sigmaToData (N : ℕ) (hN : 1 ≤ N) (q : SigmaType N) :
    dataToSigma N hN (sigmaToData N hN q) = q := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv0, hvu, hdiv⟩⟩ := q
  set t := sigmaToData N hN ⟨⟨u, hu⟩, ⟨v, hv0, hvu, hdiv⟩⟩
  have hco : (t : ℕ × ℕ × ℤ) = (Nat.sqrt (N / u), u, v) :=
    sigmaToData_coe N hN ⟨⟨u, hu⟩, ⟨v, hv0, hvu, hdiv⟩⟩
  have hdval : t.1.2.1 = u := by
    have h := congr_arg (fun x : ℕ × ℕ × ℤ => x.2.1) hco
    simpa [t] using h
  have hd2 : t.1.2.2 = v := by
    have h := congr_arg (fun x : ℕ × ℕ × ℤ => x.2.2) hco
    simpa [t] using h
  have hfst : (dataToSigma N hN t).1.1 = u := by
    rw [dataToSigma_fst]; exact hdval
  have hsnd : (dataToSigma N hN t).2.1 = v := by
    rw [dataToSigma_snd]; exact hd2
  apply Sigma.ext
  · apply Subtype.ext; exact hfst
  · have hpred : ∀ x : ℤ,
        (0 ≤ x ∧ x < ((dataToSigma N hN t).1.1 : ℤ) ∧
            ((dataToSigma N hN t).1.1 : ℤ) ∣ x ^ 2 - x - 1) ↔
          (0 ≤ x ∧ x < (u : ℤ) ∧ (u : ℤ) ∣ x ^ 2 - x - 1) := by
      intro x; rw [hfst]
    rw [Subtype.heq_iff_coe_eq hpred]
    exact hsnd

/-- Bijection between `TripleData N` and the model sigma type. -/
noncomputable def dataEquivSigma (N : ℕ) (hN : 1 ≤ N) :
    TripleData N ≃ SigmaType N :=
  { toFun := dataToSigma N hN
    invFun := sigmaToData N hN
    left_inv := sigmaToData_dataToSigma N hN
    right_inv := dataToSigma_sigmaToData N hN }

theorem VSet_finite (u : ℕ) (hu : 1 ≤ u) : Finite (VSet u) := by
  refine Finite.of_injective (fun x : VSet u => (⟨x.1.toNat, by have := x.2; omega⟩ : Fin u)) ?_
  intro x y h
  apply Subtype.ext
  have hx : ((x.1.toNat : ℕ) : ℤ) = x.1 := Int.toNat_of_nonneg x.2.1
  have hy : ((y.1.toNat : ℕ) : ℤ) = y.1 := Int.toNat_of_nonneg y.2.1
  have h' : x.1.toNat = y.1.toNat := congr_arg Fin.val h
  omega

/-- The integer-root count agrees with `rho`. -/
theorem rho_eq_rhoZ (u : ℕ) (hu : 1 ≤ u) :
    Nat.card (VSet u) = rho u := by
  classical
  haveI : NeZero u := ⟨by omega⟩
  haveI : Finite (VSet u) := VSet_finite u hu
  haveI : Fintype (VSet u) := Fintype.ofFinite (VSet u)
  haveI : Fintype {v : ZMod u // v ^ 2 - v - 1 = 0} := by
    haveI : Fintype (ZMod u) := inferInstance
    infer_instance
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨(x.1 : ZMod u), ?_⟩
      invFun := fun w => ⟨((w.1.val : ℕ) : ℤ), ?_, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.1 ^ 2 - x.1 - 1) u).mpr x.2.2.2
    push_cast at h
    exact h
  · exact_mod_cast Nat.zero_le w.1.val
  · have := ZMod.val_lt w.1
    exact_mod_cast this
  · have hv : (((w.1.val : ℕ)) : ZMod u) = w.1 := ZMod.natCast_zmod_val w.1
    have h := w.2
    rw [← hv] at h
    have h2 : ((((w.1.val : ℕ) : ℤ) ^ 2 - ((w.1.val : ℕ) : ℤ) - 1 : ℤ) : ZMod u) = 0 := by
      push_cast
      exact h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ u).mp h2
  · intro x
    apply Subtype.ext
    have h := ZMod.val_intCast (n := u) x.1
    rw [Int.emod_eq_of_lt x.2.1 x.2.2.1] at h
    have h' : (((x.1 : ZMod u).val : ℕ) : ℤ) = x.1 := by exact_mod_cast h
    -- need equality of underlying integers
    simpa using h'
  · intro w
    apply Subtype.ext
    simpa using ZMod.natCast_zmod_val w.1

theorem card_tripleData_eq (N : ℕ) (hN : 1 ≤ N) :
    Nat.card (TripleData N) = squareDivSum N := by
  classical
  rw [Nat.card_congr (dataEquivSigma N hN)]
  haveI hfin : ∀ u : {u : ℕ // u ∈ N.divisors.filter (fun u => IsSquare (N / u))},
      Fintype (VSet u.1) := fun u => by
    have hu_mem : u.1 ∈ N.divisors := (Finset.mem_filter.mp u.2).1
    have hpos : 0 < u.1 := Nat.pos_of_mem_divisors hu_mem
    haveI : Finite (VSet u.1) := VSet_finite u.1 (by omega)
    exact Fintype.ofFinite (VSet u.1)
  rw [Nat.card_sigma]
  rw [Finset.sum_coe_sort (N.divisors.filter (fun u => IsSquare (N / u))) (fun u => Nat.card (VSet u))]
  rw [squareDivSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hsq : IsSquare (N / u)
  · rw [if_pos hsq, if_pos hsq]
    exact rho_eq_rhoZ u (Nat.pos_of_mem_divisors hu)
  · rw [if_neg hsq, if_neg hsq]

end Fibre
