import Euclid
open PhiOrbit

namespace Fibre

/-! ## 1. Subgroups of `ℤ` -/

theorem addSubgroup_int_eq_multiples (S : AddSubgroup ℤ) (hne : S ≠ ⊥) :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ x : ℤ, x ∈ S ↔ C ∣ x := by
  classical
  have hx : ∃ x ∈ S, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext x
    simp only [AddSubgroup.mem_bot]
    exact ⟨fun h => hcon x h, fun h => by rw [h]; exact S.zero_mem⟩
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ S := by
    obtain ⟨x, hxS, hx0⟩ := hx
    refine ⟨x.natAbs, ?_, ?_⟩
    · omega
    · rw [Int.natCast_natAbs]
      rcases le_total 0 x with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h]; exact S.neg_mem hxS
  set C : ℕ := Nat.find hex with hCdef
  have hCspec : 0 < C ∧ (C : ℤ) ∈ S := Nat.find_spec hex
  have hCpos : 0 < C := hCspec.1
  have hCS : (C : ℤ) ∈ S := hCspec.2
  have hCpos' : (0 : ℤ) < (C : ℤ) := by exact_mod_cast hCpos
  refine ⟨(C : ℤ), by omega, fun x => ?_⟩
  constructor
  · intro hxS
    have hdecomp : (C : ℤ) * (x / (C : ℤ)) + x % (C : ℤ) = x := Int.mul_ediv_add_emod x (C : ℤ)
    have hrem : x % (C : ℤ) ∈ S := by
      have h1 : x % (C : ℤ) = x - (C : ℤ) * (x / (C : ℤ)) := by linarith
      rw [h1]
      exact S.sub_mem hxS (by simpa [mul_comm] using S.zsmul_mem hCS (x / (C : ℤ)))
    by_cases hzero : x % (C : ℤ) = 0
    · exact Int.dvd_of_emod_eq_zero hzero
    · exfalso
      have hpos : 0 < x % (C : ℤ) :=
        lt_of_le_of_ne (Int.emod_nonneg x (by omega)) (Ne.symm hzero)
      have hlt : x % (C : ℤ) < C := Int.emod_lt_of_pos x hCpos'
      have hP : 0 < (x % (C : ℤ)).toNat ∧ (((x % (C : ℤ)).toNat : ℤ) ∈ S) := by
        refine ⟨by omega, ?_⟩
        rw [Int.toNat_of_nonneg (le_of_lt hpos)]
        exact hrem
      have := Nat.find_min' hex hP
      omega
  · intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    rw [hk]
    simpa [mul_comm] using S.zsmul_mem hCS k

/-! ## 2. The omega-step on coordinates and HNF lattices -/

/-- In coordinates `(p,q)` (representing `alpha (p,q) = p - q ω`), multiplication by `ω`. -/
def wstep (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.2 - v.1)

@[simp] theorem wstep_fst (v : ℤ × ℤ) : (wstep v).1 = -v.2 := rfl
@[simp] theorem wstep_snd (v : ℤ × ℤ) : (wstep v).2 = v.2 - v.1 := rfl

theorem alpha_wstep (v : ℤ × ℤ) : QuadraticAlgebra.omega * alpha v = alpha (wstep v) := by
  obtain ⟨p, q⟩ := v
  exact alpha_mul_omega p q

/-- An additive subgroup of `ℤ²` stable under multiplication by `ω` ("ideal" in coordinates). -/
def IsIdeal (L : AddSubgroup (ℤ × ℤ)) : Prop := ∀ x ∈ L, wstep x ∈ L

/-- Closure under multiplication by `alpha (a,b) = a - b ω`. -/
theorem IsIdeal.mul_coords {L : AddSubgroup (ℤ × ℤ)} (hL : IsIdeal L) {x : ℤ × ℤ} (hx : x ∈ L)
    (a b : ℤ) : (a * x.1 + b * x.2, a * x.2 + b * x.1 - b * x.2) ∈ L := by
  have h : (a * x.1 + b * x.2, a * x.2 + b * x.1 - b * x.2)
      = a • x - b • wstep x := by
    obtain ⟨p, q⟩ := x
    ext <;> simp [wstep] <;> ring
  rw [h]
  exact L.sub_mem (L.zsmul_mem hx a) (L.zsmul_mem (hL x hx) b)

/-- The HNF lattice with parameters `(A,B,C)`: span of `(A,0)` and `(B,C)`. -/
def hnfLat (A B C : ℤ) : Set (ℤ × ℤ) := {x | ∃ m n : ℤ, x = (m * A + n * B, n * C)}

def isHNF (A B C : ℤ) : Prop := 1 ≤ A ∧ 1 ≤ C ∧ 0 ≤ B ∧ B < A

theorem hnfLat_zero (A B C : ℤ) : (0, 0) ∈ hnfLat A B C := ⟨0, 0, by simp⟩

theorem hnfLat_add {A B C : ℤ} {x y : ℤ × ℤ} (hx : x ∈ hnfLat A B C) (hy : y ∈ hnfLat A B C) :
    x + y ∈ hnfLat A B C := by
  obtain ⟨m, n, rfl⟩ := hx
  obtain ⟨m', n', rfl⟩ := hy
  exact ⟨m + m', n + n', by ext <;> simp <;> ring⟩

theorem hnfLat_neg {A B C : ℤ} {x : ℤ × ℤ} (hx : x ∈ hnfLat A B C) : -x ∈ hnfLat A B C := by
  obtain ⟨m, n, rfl⟩ := hx
  exact ⟨-m, -n, by ext <;> simp <;> ring⟩

theorem hnfLat_zsmul {A B C : ℤ} {x : ℤ × ℤ} (hx : x ∈ hnfLat A B C) (k : ℤ) :
    k • x ∈ hnfLat A B C := by
  obtain ⟨m, n, rfl⟩ := hx
  refine ⟨k * m, k * n, ?_⟩
  ext <;> simp <;> ring

def hnfLat_addSubgroup (A B C : ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := hnfLat A B C
  zero_mem' := hnfLat_zero A B C
  add_mem' := fun hx hy => hnfLat_add hx hy
  neg_mem' := fun hx => hnfLat_neg hx

theorem mem_hnfLat_basis_left (A B C : ℤ) : (A, 0) ∈ hnfLat A B C := ⟨1, 0, by simp⟩
theorem mem_hnfLat_basis_right (A B C : ℤ) : (B, C) ∈ hnfLat A B C := ⟨0, 1, by simp⟩

end Fibre

namespace Fibre

/-! ## 3. HNF classification of ideals -/

theorem wstep_add (x y : ℤ × ℤ) : wstep (x + y) = wstep x + wstep y := by
  ext <;> simp [wstep] <;> ring

theorem wstep_zsmul (k : ℤ) (x : ℤ × ℤ) : wstep (k • x) = k • wstep x := by
  ext <;> simp [wstep] <;> ring

theorem norm_coords_mem {L : AddSubgroup (ℤ × ℤ)} (hL : IsIdeal L) {x : ℤ × ℤ} (hx : x ∈ L) :
    (x.1 ^ 2 - x.1 * x.2 - x.2 ^ 2, 0) ∈ L := by
  have h := hL.mul_coords hx (x.1 - x.2) (-x.2)
  have h' : ((x.1 - x.2) * x.1 + (-x.2) * x.2,
      (x.1 - x.2) * x.2 + (-x.2) * x.1 - (-x.2) * x.2)
      = (x.1 ^ 2 - x.1 * x.2 - x.2 ^ 2, 0) := by
    ext <;> simp <;> ring
  rwa [h'] at h

theorem Nform_ne_zero_of_ne_zero {x : ℤ × ℤ} (hx : x ≠ 0) :
    x.1 ^ 2 - x.1 * x.2 - x.2 ^ 2 ≠ 0 := by
  intro h
  apply hx
  have h1 : (alpha x).norm = 0 := by rw [norm_alpha']; simp [Nform, h]
  have h2 : alpha x = 0 := (norm_eq_zero_iff' (alpha x)).mp h1
  have h3 : alpha x = alpha 0 := by rw [h2]; ext <;> simp [alpha]
  exact alpha_injective h3

theorem exists_hnf (L : AddSubgroup (ℤ × ℤ)) (hL : IsIdeal L) (hne : L ≠ ⊥) :
    ∃ A B C : ℤ, isHNF A B C ∧ (L : Set (ℤ × ℤ)) = hnfLat A B C := by
  classical
  have hx : ∃ x ∈ L, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext x
    simp only [AddSubgroup.mem_bot]
    exact ⟨fun h => hcon x h, fun h => by rw [h]; exact L.zero_mem⟩
  let S : AddSubgroup ℤ :=
    { carrier := {q | ∃ p : ℤ, (p, q) ∈ L}
      zero_mem' := ⟨0, L.zero_mem⟩
      add_mem' := by
        rintro q1 q2 ⟨p1, h1⟩ ⟨p2, h2⟩
        exact ⟨p1 + p2, by
          have : (p1 + p2, q1 + q2) = (p1, q1) + (p2, q2) := rfl
          rw [this]; exact L.add_mem h1 h2⟩
      neg_mem' := by
        rintro q ⟨p, h⟩
        exact ⟨-p, by
          have : (-p, -q) = -(p, q) := rfl
          rw [this]; exact L.neg_mem h⟩ }
  have hSne : S ≠ ⊥ := by
    obtain ⟨x, hxL, hx0⟩ := hx
    by_contra hSB
    have hmem : ∀ q ∈ S, q = 0 := by
      intro q hq
      have : q ∈ (⊥ : AddSubgroup ℤ) := by rw [← hSB]; exact hq
      simpa using this
    have h2 : x.2 = 0 := hmem x.2 ⟨x.1, hxL⟩
    have hw : wstep x ∈ L := hL x hxL
    have h1 : x.2 - x.1 = 0 := hmem (x.2 - x.1) ⟨-x.2, by simpa [wstep] using hw⟩
    have hxzero : x = 0 := by
      have hx1 : x.1 = 0 := by omega
      have hx2 : x.2 = 0 := by omega
      ext <;> simp [hx1, hx2]
    exact hx0 hxzero
  obtain ⟨C, hC1, hSC⟩ := addSubgroup_int_eq_multiples S hSne
  let T : AddSubgroup ℤ :=
    { carrier := {p | (p, 0) ∈ L}
      zero_mem' := L.zero_mem
      add_mem' := by
        rintro p1 p2 h1 h2
        exact L.add_mem h1 h2
      neg_mem' := by
        rintro p hp
        exact L.neg_mem hp }
  have hTne : T ≠ ⊥ := by
    obtain ⟨x, hxL, hx0⟩ := hx
    have hN : (x.1 ^ 2 - x.1 * x.2 - x.2 ^ 2, 0) ∈ L := norm_coords_mem hL hxL
    have hNne : x.1 ^ 2 - x.1 * x.2 - x.2 ^ 2 ≠ 0 := Nform_ne_zero_of_ne_zero hx0
    intro hTB
    have hmem : ∀ p ∈ T, p = 0 := by
      intro p hp
      have : p ∈ (⊥ : AddSubgroup ℤ) := by rw [← hTB]; exact hp
      simpa using this
    exact hNne (hmem _ hN)
  obtain ⟨A, hA1, hTA⟩ := addSubgroup_int_eq_multiples T hTne
  have hCmem : C ∈ S := (hSC C).mpr dvd_rfl
  obtain ⟨B0, hB0⟩ := hCmem
  have hA0 : (0:ℤ) < A := by omega
  have hC0 : (0:ℤ) < C := by omega
  refine ⟨A, B0 % A, C, ⟨hA1, hC1, Int.emod_nonneg B0 (by omega), Int.emod_lt_of_pos B0 hA0⟩, ?_⟩
  have hB0decomp : A * (B0 / A) + B0 % A = B0 := Int.mul_ediv_add_emod B0 A
  ext x
  constructor
  · intro hxL
    obtain ⟨p, q⟩ := x
    have hqS : q ∈ S := ⟨p, hxL⟩
    have hCdvd : C ∣ q := (hSC q).mp hqS
    obtain ⟨n, hn⟩ := hCdvd
    have hzero : (p - n * B0, (0:ℤ)) ∈ L := by
      have hsub : (p - n * B0, (0:ℤ)) = (p, q) - n • (B0, C) := by
        ext <;> simp [hn] <;> ring
      rw [hsub]
      exact L.sub_mem hxL (L.zsmul_mem hB0 n)
    have hTdvd : A ∣ p - n * B0 := (hTA (p - n * B0)).mp hzero
    obtain ⟨m, hm⟩ := hTdvd
    refine ⟨m + n * (B0 / A), n, ?_⟩
    have hB0decomp : A * (B0 / A) + B0 % A = B0 := Int.mul_ediv_add_emod B0 A
    ext
    · show p = (m + n * (B0 / A)) * A + n * (B0 % A)
      have hp2 : p = A * m + n * B0 := by linarith
      calc p = A * m + n * B0 := hp2
        _ = A * m + n * (A * (B0 / A) + B0 % A) := by rw [hB0decomp]
        _ = (m + n * (B0 / A)) * A + n * (B0 % A) := by ring
    · show q = n * C
      rw [hn, mul_comm]
  · rintro ⟨m, n, rfl⟩
    have hA0mem : (A, 0) ∈ L := (hTA A).mpr dvd_rfl
    have hBCmem : (B0 % A, C) ∈ L := by
      have hdecomp : (B0 % A, C) = (B0, C) - (B0 / A) • (A, (0:ℤ)) := by
        have h1 : B0 % A = B0 - (B0 / A) * A := by
          linarith [hB0decomp, mul_comm A (B0 / A)]
        ext
        · simpa using h1
        · simp
      rw [hdecomp]
      exact L.sub_mem hB0 (L.zsmul_mem hA0mem (B0 / A))
    have : (m * A + n * (B0 % A), n * C) = m • (A, (0:ℤ)) + n • (B0 % A, C) := by
      ext <;> simp <;> ring
    rw [this]
    exact L.add_mem (L.zsmul_mem hA0mem m) (L.zsmul_mem hBCmem n)

lemma eq_of_dvd_of_dvd_pos {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (h1 : y ∣ x) (h2 : x ∣ y) : x = y := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨k', hk'⟩ := h2
  have hxne : x ≠ 0 := by omega
  have hkpos : 0 < k := by
    by_contra hle
    push Not at hle
    have : y * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hy) hle
    omega
  have hk'pos : 0 < k' := by
    by_contra hle
    push Not at hle
    have : x * k' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hx) hle
    omega
  have h : x = x * (k' * k) := by
    calc x = y * k := hk
      _ = (x * k') * k := by rw [hk']
      _ = x * (k' * k) := by ring
  have h1' : (1:ℤ) = k' * k := by
    have h' : x * 1 = x * (k' * k) := by rw [mul_one]; exact h
    exact mul_left_cancel₀ hxne h'
  have hk1 : k = 1 := by
    have hk1 : 1 ≤ k := by omega
    have hk1' : 1 ≤ k' := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hk1')]
  rw [hk, hk1, mul_one]

theorem hnf_unique {A B C A' B' C' : ℤ} (h : isHNF A B C) (h' : isHNF A' B' C')
    (heq : hnfLat A B C = hnfLat A' B' C') : A = A' ∧ B = B' ∧ C = C' := by
  have hA1 := h.1; have hC1 := h.2.1; have hB0 := h.2.2.1; have hBA := h.2.2.2
  have hA1' := h'.1; have hC1' := h'.2.1; have hB0' := h'.2.2.1; have hBA' := h'.2.2.2
  have hAA' : A' ∣ A := by
    have hmem : (A, (0:ℤ)) ∈ hnfLat A' B' C' := by rw [← heq]; exact mem_hnfLat_basis_left A B C
    obtain ⟨m, n, hmn⟩ := hmem
    have h2 : n * C' = 0 := by simpa using congr_arg Prod.snd hmn
    have hn : n = 0 := by nlinarith
    have h1 : A = m * A' + n * B' := by simpa using congr_arg Prod.fst hmn
    rw [hn] at h1
    exact ⟨m, by linarith⟩
  have hA'A : A ∣ A' := by
    have hmem : (A', (0:ℤ)) ∈ hnfLat A B C := by rw [heq]; exact mem_hnfLat_basis_left A' B' C'
    obtain ⟨m, n, hmn⟩ := hmem
    have h2 : n * C = 0 := by simpa using congr_arg Prod.snd hmn
    have hn : n = 0 := by nlinarith
    have h1 : A' = m * A + n * B := by simpa using congr_arg Prod.fst hmn
    rw [hn] at h1
    exact ⟨m, by linarith⟩
  have hAeq : A = A' := eq_of_dvd_of_dvd_pos (by omega) (by omega) hAA' hA'A
  subst hAeq
  have hCC' : C' ∣ C := by
    have hmem : (B, C) ∈ hnfLat A B' C' := by rw [← heq]; exact mem_hnfLat_basis_right A B C
    obtain ⟨m, n, hmn⟩ := hmem
    have h2 : C = n * C' := by simpa using congr_arg Prod.snd hmn
    exact ⟨n, by linarith⟩
  have hC'C : C ∣ C' := by
    have hmem : (B', C') ∈ hnfLat A B C := by rw [heq]; exact mem_hnfLat_basis_right A B' C'
    obtain ⟨m, n, hmn⟩ := hmem
    have h2 : C' = n * C := by simpa using congr_arg Prod.snd hmn
    exact ⟨n, by linarith⟩
  have hCeq : C = C' := eq_of_dvd_of_dvd_pos (by omega) (by omega) hCC' hC'C
  subst hCeq
  -- B = B'
  have hmem : (B, C) ∈ hnfLat A B' C := by rw [← heq]; exact mem_hnfLat_basis_right A B C
  obtain ⟨m, n, hmn⟩ := hmem
  have h2 : n * C = C := by simpa using (congr_arg Prod.snd hmn).symm
  have hn : n = 1 := by nlinarith
  have h1 : B = m * A + n * B' := by simpa using congr_arg Prod.fst hmn
  rw [hn] at h1
  have hB' : B' = B - m * A := by linarith
  have hm0 : m = 0 := by
    by_contra hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have : m ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ m := by omega
      nlinarith
  rw [hm0] at hB'
  exact ⟨rfl, by linarith, rfl⟩

/-- Characterization of ω-stability of the HNF lattice `hnfLat A B C` for `isHNF A B C`. -/
theorem isIdeal_hnf_iff {A B C : ℤ} (h : isHNF A B C) :
    IsIdeal (hnfLat_addSubgroup A B C) ↔
      C ∣ A ∧ C ∣ B ∧ (A / C) ∣ (B / C) ^ 2 - (B / C) - 1 := by
  have hA : 0 < A := by linarith [h.1]
  have hC : 0 < C := by linarith [h.2.1]
  have hCne : C ≠ 0 := by omega
  constructor
  · intro hL
    have h1 : wstep (A, 0) ∈ hnfLat A B C := hL (A, 0) (mem_hnfLat_basis_left A B C)
    obtain ⟨m, n, hmn⟩ := h1
    have h2 : -A = n * C := by simpa [wstep] using congr_arg Prod.snd hmn
    have hCA : C ∣ A := ⟨-n, by
      calc A = -(-A) := by ring
        _ = -(n * C) := by rw [h2]
        _ = C * (-n) := by ring⟩
    have h3 : wstep (B, C) ∈ hnfLat A B C := hL (B, C) (mem_hnfLat_basis_right A B C)
    obtain ⟨m', n', hmn'⟩ := h3
    have h4 : C - B = n' * C := by simpa [wstep] using congr_arg Prod.snd hmn'
    have hCB : C ∣ B := ⟨1 - n', by
      calc B = C - (C - B) := by ring
        _ = C - n' * C := by rw [h4]
        _ = C * (1 - n') := by ring⟩
    refine ⟨hCA, hCB, ?_⟩
    obtain ⟨u, hu⟩ := hCA
    obtain ⟨v, hv⟩ := hCB
    have hAC : A / C = u := Int.ediv_eq_of_eq_mul_right hCne hu
    have hBC : B / C = v := Int.ediv_eq_of_eq_mul_right hCne hv
    rw [hAC, hBC]
    have hn' : n' = 1 - v := by
      have : C - C * v = n' * C := by rw [← hv]; exact h4
      have : C * (1 - v) = C * n' := by linarith
      have := mul_left_cancel₀ hCne this
      linarith
    have hfirst : -C = m' * (C * u) + n' * (C * v) := by
      have h0 : -C = m' * A + n' * B := by simpa [wstep] using congr_arg Prod.fst hmn'
      rw [hu, hv] at h0
      exact h0
    rw [hn'] at hfirst
    have hkey : C * (-1) = C * (m' * u + (1 - v) * v) := by linarith
    have hkey' : -1 = m' * u + (1 - v) * v := mul_left_cancel₀ hCne hkey
    refine ⟨m', ?_⟩
    have h := hkey'
    ring_nf at h ⊢
    linarith
  · rintro ⟨hCA, hCB, hdiv⟩
    obtain ⟨u, hu⟩ := hCA
    obtain ⟨v, hv⟩ := hCB
    have hAC : A / C = u := Int.ediv_eq_of_eq_mul_right hCne hu
    have hBC : B / C = v := Int.ediv_eq_of_eq_mul_right hCne hv
    rw [hAC, hBC] at hdiv
    obtain ⟨K, hK⟩ := hdiv
    intro x hx
    obtain ⟨m, n, rfl⟩ := hx
    have heq : (m * A + n * B, n * C) = m • (A, (0:ℤ)) + n • (B, C) := by
      ext <;> simp <;> ring
    rw [heq]
    show wstep (m • (A, (0:ℤ)) + n • (B, C)) ∈ hnfLat A B C
    rw [wstep_add, wstep_zsmul, wstep_zsmul]
    have h1 : wstep (A, (0:ℤ)) ∈ hnfLat A B C := by
      refine ⟨v, -u, ?_⟩
      ext
      · simp [wstep]; rw [hu, hv]; ring
      · simp [wstep]; rw [hu]; ring
    have h2 : wstep (B, C) ∈ hnfLat A B C := by
      refine ⟨K, 1 - v, ?_⟩
      ext
      · simp [wstep]; rw [hu, hv]; nlinarith [hK]
      · simp [wstep]; rw [hv]; ring
    exact hnfLat_add (hnfLat_zsmul h1 m) (hnfLat_zsmul h2 n)

end Fibre
