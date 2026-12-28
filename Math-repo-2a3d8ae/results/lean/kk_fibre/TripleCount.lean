import Count
open PhiOrbit

namespace Fibre

/-- `rho u` = number of roots of `X² - X - 1` in `ZMod u`. -/
noncomputable def rho (u : ℕ) : ℕ := Nat.card {v : ZMod u // v ^ 2 - v - 1 = 0}

/-- The square-divisor sum `Σ_{u | N, N/u square} rho u`. -/
noncomputable def squareDivSum (N : ℕ) : ℕ :=
  ∑ u ∈ N.divisors, if IsSquare (N / u) then rho u else 0

/-- Data `(d,u,v)` with `d² u = N`, `0 ≤ v < u` and `u | v²-v-1`. -/
abbrev TripleData (N : ℕ) : Type :=
  {p : ℕ × ℕ × ℤ // 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < (p.2.1 : ℤ) ∧
      (p.2.1 : ℤ) ∣ p.2.2 ^ 2 - p.2.2 - 1 ∧ p.1 ^ 2 * p.2.1 = N}

/-! ### Equivalence of HNF triples and `TripleData` -/

noncomputable def tripleToData (N : ℕ)
    (t : {t : ℤ × ℤ × ℤ // GoodTriple t.1 t.2.1 t.2.2 ∧ t.1 * t.2.2 = (N : ℤ)}) :
    TripleData N := by
  obtain ⟨⟨A, B, C⟩, hG, hAC⟩ := t
  have hHNF : isHNF A B C := hG.1
  have hA1 : 1 ≤ A := hHNF.1
  have hC1 : 1 ≤ C := hHNF.2.1
  have hB0 : 0 ≤ B := hHNF.2.2.1
  have hBA : B < A := hHNF.2.2.2
  have hCA : C ∣ A := hG.2.1
  have hCB : C ∣ B := hG.2.2.1
  have hdiv : (A / C) ∣ (B / C) ^ 2 - (B / C) - 1 := hG.2.2.2
  have hCpos : 0 < C := by omega
  have hAeq : A = C * (A / C) := (Int.mul_ediv_cancel' hCA).symm
  have hBeq : B = C * (B / C) := (Int.mul_ediv_cancel' hCB).symm
  have hu1 : 1 ≤ A / C := by
    by_contra h
    have h' : A / C ≤ 0 := by omega
    have h2 : C * (A / C) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hCpos) h'
    linarith
  have hv0 : 0 ≤ B / C := by
    by_contra h
    have h' : B / C < 0 := by omega
    have h2 : C * (B / C) < 0 := mul_neg_of_pos_of_neg hCpos h'
    linarith
  have hvu : B / C < A / C := by
    by_contra h
    have h' : A / C ≤ B / C := by omega
    have h2 : C * (A / C) ≤ C * (B / C) := mul_le_mul_of_nonneg_left h' (le_of_lt hCpos)
    linarith
  have hCtoNat : (C.toNat : ℤ) = C := Int.toNat_of_nonneg (by omega)
  have huToNat : ((A / C).toNat : ℤ) = A / C := Int.toNat_of_nonneg (by omega)
  have hCnat : 1 ≤ C.toNat := by omega
  have hunat : 1 ≤ (A / C).toNat := by
    have h := hu1
    have h2 : 0 ≤ A / C := by omega
    omega
  refine ⟨(C.toNat, (A / C).toNat, B / C), hCnat, hunat, hv0, ?_, ?_, ?_⟩
  · rw [huToNat]; exact hvu
  · rw [huToNat]; exact hdiv
  · have h1 : (C.toNat : ℤ) ^ 2 * ((A / C).toNat : ℤ) = (N : ℤ) := by
      rw [hCtoNat, huToNat, sq]
      nlinarith [hAeq, hAC]
    exact_mod_cast h1

noncomputable def dataToTriple (N : ℕ) (p : TripleData N) :
    {t : ℤ × ℤ × ℤ // GoodTriple t.1 t.2.1 t.2.2 ∧ t.1 * t.2.2 = (N : ℤ)} := by
  obtain ⟨⟨d, u, v⟩, hd, hu, hv0, hvu, hdiv, hN⟩ := p
  have hd1 : (1:ℤ) ≤ (d:ℤ) := by exact_mod_cast hd
  have hu1 : (1:ℤ) ≤ (u:ℤ) := by exact_mod_cast hu
  have hvu' : v < (u:ℤ) := by exact_mod_cast hvu
  have hdne : (d:ℤ) ≠ 0 := by omega
  refine ⟨((d:ℤ) * (u:ℤ), (d:ℤ) * v, (d:ℤ)), ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · nlinarith
  · exact hd1
  · exact mul_nonneg (by omega) hv0
  · nlinarith
  · exact ⟨(u:ℤ), by push_cast; ring⟩
  · exact ⟨v, by push_cast; ring⟩
  · have h1 : ((d:ℤ) * (u:ℤ)) / (d:ℤ) = (u:ℤ) := Int.mul_ediv_cancel_left _ hdne
    have h2 : ((d:ℤ) * v) / (d:ℤ) = v := Int.mul_ediv_cancel_left _ hdne
    rw [h1, h2]
    exact hdiv
  · have h1 : ((d:ℤ) ^ 2 * (u:ℤ)) = (N : ℤ) := by
      have h2 : ((d ^ 2 * u : ℕ) : ℤ) = (N : ℤ) := by rw [hN]
      push_cast at h2
      exact h2
    nlinarith [h1]

@[simp] theorem tripleToData_coe (N : ℕ)
    (t : {t : ℤ × ℤ × ℤ // GoodTriple t.1 t.2.1 t.2.2 ∧ t.1 * t.2.2 = (N : ℤ)}) :
    ((tripleToData N t : TripleData N) : ℕ × ℕ × ℤ) =
      (t.1.2.2.toNat, (t.1.1 / t.1.2.2).toNat, t.1.2.1 / t.1.2.2) := by
  obtain ⟨⟨A, B, C⟩, hG, hAC⟩ := t
  rfl

@[simp] theorem dataToTriple_coe (N : ℕ) (p : TripleData N) :
    ((dataToTriple N p : {t : ℤ × ℤ × ℤ // GoodTriple t.1 t.2.1 t.2.2 ∧ t.1 * t.2.2 = (N : ℤ)}) :
        ℤ × ℤ × ℤ) =
      ((p.1.1 : ℤ) * (p.1.2.1 : ℤ), (p.1.1 : ℤ) * p.1.2.2, (p.1.1 : ℤ)) := by
  obtain ⟨⟨d, u, v⟩, hd, hu, hv0, hvu, hdiv, hN⟩ := p
  rfl

theorem dataToTriple_tripleToData (N : ℕ)
    (t : {t : ℤ × ℤ × ℤ // GoodTriple t.1 t.2.1 t.2.2 ∧ t.1 * t.2.2 = (N : ℤ)}) :
    dataToTriple N (tripleToData N t) = t := by
  obtain ⟨⟨A, B, C⟩, hG, hAC⟩ := t
  have hHNF : isHNF A B C := hG.1
  have hC1 : 1 ≤ C := hHNF.2.1
  have hA1 : 1 ≤ A := hHNF.1
  have hCA : C ∣ A := hG.2.1
  have hCB : C ∣ B := hG.2.2.1
  have hCpos : 0 < C := by omega
  have hAeq : A = C * (A / C) := (Int.mul_ediv_cancel' hCA).symm
  have hBeq : B = C * (B / C) := (Int.mul_ediv_cancel' hCB).symm
  have hu1 : 1 ≤ A / C := by
    by_contra h
    have h' : A / C ≤ 0 := by omega
    have h2 : C * (A / C) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hCpos) h'
    linarith
  have hCtoNat : (C.toNat : ℤ) = C := Int.toNat_of_nonneg (by omega)
  have huToNat : ((A / C).toNat : ℤ) = A / C := Int.toNat_of_nonneg (by omega)
  apply Subtype.ext
  rw [dataToTriple_coe, tripleToData_coe]
  simp only
  rw [hCtoNat, huToNat]
  ext
  · exact hAeq.symm
  · exact hBeq.symm
  · rfl

theorem tripleToData_dataToTriple (N : ℕ) (p : TripleData N) :
    tripleToData N (dataToTriple N p) = p := by
  obtain ⟨⟨d, u, v⟩, hd, hu, hv0, hvu, hdiv, hN⟩ := p
  have hdpos : (1:ℤ) ≤ (d:ℤ) := by exact_mod_cast hd
  have hdne : (d:ℤ) ≠ 0 := by omega
  have huEq : ((d:ℤ) * (u:ℤ)) / (d:ℤ) = (u:ℤ) := Int.mul_ediv_cancel_left _ hdne
  have hvEq : ((d:ℤ) * v) / (d:ℤ) = v := Int.mul_ediv_cancel_left _ hdne
  apply Subtype.ext
  rw [tripleToData_coe, dataToTriple_coe]
  simp only
  rw [huEq, hvEq]
  ext
  · exact Int.toNat_natCast d
  · exact Int.toNat_natCast u
  · rfl

/-- Bijection between HNF triples of index `N` and `TripleData N`. -/
noncomputable def tripleEquivData (N : ℕ) :
    {t : ℤ × ℤ × ℤ // GoodTriple t.1 t.2.1 t.2.2 ∧ t.1 * t.2.2 = (N : ℤ)} ≃ TripleData N :=
  { toFun := tripleToData N
    invFun := dataToTriple N
    left_inv := dataToTriple_tripleToData N
    right_inv := tripleToData_dataToTriple N }

end Fibre
