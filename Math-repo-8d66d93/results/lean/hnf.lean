import Mathlib

namespace HNFB2

abbrev V : Type := ℤ × ℤ

def hnfLat (a : ℕ) (b : ℤ) (d : ℕ) : AddSubgroup V :=
  AddSubgroup.closure {((a : ℤ), b), ((0 : ℤ), (d : ℤ))}

lemma zsmul_mk (m a b : ℤ) : m • ((a, b) : V) = (m * a, m * b) := by simp [Prod.smul_mk]

theorem mem_hnfLat {a d : ℕ} {b x y : ℤ} :
    (x, y) ∈ hnfLat a b d ↔ ∃ m k : ℤ, m * (a : ℤ) = x ∧ m * b + k * (d : ℤ) = y := by
  rw [hnfLat, AddSubgroup.mem_closure_pair]
  constructor
  · rintro ⟨m, k, h⟩
    rw [zsmul_mk, zsmul_mk, Prod.mk_add_mk, mul_zero, add_zero, Prod.mk.injEq] at h
    exact ⟨m, k, h.1, h.2⟩
  · rintro ⟨m, k, h1, h2⟩
    exact ⟨m, k, by rw [zsmul_mk, zsmul_mk, Prod.mk_add_mk, mul_zero, add_zero, h1, h2]⟩

theorem index_hnfLat (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (b : ℤ) :
    (hnfLat a b d).index = a * d := by
  classical
  have hcard : Nat.card (V ⧸ hnfLat a b d) = a * d := by
    have hbij : Nat.card (V ⧸ hnfLat a b d) = Nat.card (Fin a × Fin d) := by
      refine Nat.card_congr (Equiv.symm (Equiv.ofBijective (fun p : Fin a × Fin d =>
        (QuotientAddGroup.mk (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)) : V ⧸ hnfLat a b d)) ⟨?_, ?_⟩))
      · rintro ⟨i, j⟩ ⟨i', j'⟩ heq
        have hmem : -(((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) + (((i' : ℕ) : ℤ), ((j' : ℕ) : ℤ))
            ∈ hnfLat a b d := QuotientAddGroup.eq.mp heq
        have hmem' : (((i' : ℕ) : ℤ) - ((i : ℕ) : ℤ), ((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ))
            ∈ hnfLat a b d := by simpa [sub_eq_neg_add] using hmem
        rw [mem_hnfLat] at hmem'
        obtain ⟨m, k, hm, hk⟩ := hmem'
        have hmi : m = 0 := by
          by_contra hne
          have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
          have h2 : |m| * (a : ℤ) = |((i' : ℕ) : ℤ) - ((i : ℕ) : ℤ)| := by
            rw [← hm, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (a : ℤ))]
          have h3 : |((i' : ℕ) : ℤ) - ((i : ℕ) : ℤ)| < (a : ℤ) := by
            rw [abs_lt]
            have := i.isLt; have := i'.isLt
            constructor <;> omega
          nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (a : ℤ) by positivity)]
        have hkj : k = 0 := by
          subst hmi
          have hk' : k * (d : ℤ) = ((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ) := by
            simpa using hk
          by_contra hne
          have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
          have h2 : |k| * (d : ℤ) = |((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := by
            rw [← hk', abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ))]
          have h3 : |((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ)| < (d : ℤ) := by
            rw [abs_lt]
            have := j.isLt; have := j'.isLt
            constructor <;> omega
          nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (d : ℤ) by positivity)]
        subst hmi; subst hkj
        simp only [zero_mul, zero_add] at hm hk
        have hi : i = i' := by
          have h : ((i : ℕ) : ℤ) = ((i' : ℕ) : ℤ) := by omega
          omega
        have hj : j = j' := by
          have h : ((j : ℕ) : ℤ) = ((j' : ℕ) : ℤ) := by omega
          omega
        simp [hi, hj]
      · intro z
        induction z using QuotientAddGroup.induction_on with
        | _ p =>
          obtain ⟨x, y⟩ := p
          set q := x / (a : ℤ) with hq
          set r := x % (a : ℤ) with hr
          set s := (y - q * b) / (d : ℤ) with hs
          set t := (y - q * b) % (d : ℤ) with ht
          have hx : (a : ℤ) * q + r = x := Int.mul_ediv_add_emod x (a : ℤ)
          have hy : (d : ℤ) * s + t = y - q * b := Int.mul_ediv_add_emod (y - q * b) (d : ℤ)
          have hr0 : 0 ≤ r := Int.emod_nonneg x (by exact_mod_cast ha.ne')
          have hra : r < (a : ℤ) := Int.emod_lt_of_pos x (by exact_mod_cast ha)
          have ht0 : 0 ≤ t := Int.emod_nonneg _ (by exact_mod_cast hd.ne')
          have htd : t < (d : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hd)
          have hrt : r.toNat < a := (Int.toNat_lt hr0).mpr hra
          have htt : t.toNat < d := (Int.toNat_lt ht0).mpr htd
          refine ⟨(⟨r.toNat, hrt⟩, ⟨t.toNat, htt⟩), ?_⟩
          have key : (QuotientAddGroup.mk ((r, t) : V) : V ⧸ hnfLat a b d)
              = QuotientAddGroup.mk ((x, y) : V) := by
            refine QuotientAddGroup.eq.mpr ?_
            have hmem' : (-((r, t) : V) + ((x, y) : V)) = ((x - r), (y - t)) := by
              simp [sub_eq_neg_add]
            rw [hmem', mem_hnfLat]
            exact ⟨q, s, by linarith, by linarith⟩
          have h1 : (((⟨r.toNat, hrt⟩ : Fin a) : ℕ) : ℤ) = r := by
            rw [Fin.val_mk, Int.toNat_of_nonneg hr0]
          have h2 : (((⟨t.toNat, htt⟩ : Fin d) : ℕ) : ℤ) = t := by
            rw [Fin.val_mk, Int.toNat_of_nonneg ht0]
          show (QuotientAddGroup.mk ((((⟨r.toNat, hrt⟩ : Fin a) : ℕ) : ℤ),
            (((⟨t.toNat, htt⟩ : Fin d) : ℕ) : ℤ)) : V ⧸ hnfLat a b d) = _
          rw [h1, h2]
          exact key
    rw [hbij, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  rw [AddSubgroup.index_eq_card, hcard]

/-! ## Extracting the diagonal entries out of the lattice -/

/-- The first coordinates of `hnfLat a b d` are exactly the multiples of `a`. -/
theorem hnfLat_fst_map (a d : ℕ) (b : ℤ) :
    (hnfLat a b d).map (AddMonoidHom.fst ℤ ℤ) = AddSubgroup.zmultiples (a : ℤ) := by
  ext x
  rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨⟨x', y'⟩, hmem, hx⟩
    rw [mem_hnfLat] at hmem
    obtain ⟨m, k, hm, hk⟩ := hmem
    have hx' : x' = x := hx
    exact ⟨m, by rw [zsmul_eq_mul, Int.cast_id, hm, hx']⟩
  · rintro ⟨m, hm⟩
    rw [zsmul_eq_mul, Int.cast_id] at hm
    exact ⟨(x, m * b), by rw [mem_hnfLat]; exact ⟨m, 0, hm, by rw [zero_mul, add_zero]⟩, rfl⟩

/-- The elements of `hnfLat a b d` with vanishing first coordinate are the multiples of `d`. -/
theorem zero_fst_hnfLat {a d : ℕ} {b y : ℤ} (ha : 0 < a) :
    ((0 : ℤ), y) ∈ hnfLat a b d ↔ ∃ k : ℤ, k * (d : ℤ) = y := by
  rw [mem_hnfLat]
  constructor
  · rintro ⟨m, k, hm, hk⟩
    have hm0 : m = 0 := by
      rcases Int.mul_eq_zero.mp hm with h | h
      · exact h
      · exact absurd h (by exact_mod_cast ha.ne')
    subst hm0
    exact ⟨k, by rw [zero_mul, zero_add] at hk; exact hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨0, k, by simp, by rw [zero_mul, zero_add]; exact hk⟩

/-- **The HNF pair is a basis**: coordinates in the lattice `hnfLat a b d` are unique. -/
theorem hnfLat_repr_unique {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℤ) {m k m' k' : ℤ}
    (h : m * (a : ℤ) = m' * (a : ℤ) ∧ m * b + k * (d : ℤ) = m' * b + k' * (d : ℤ)) :
    m = m' ∧ k = k' := by
  have ha' : ((a : ℕ) : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd' : ((d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm : m = m' := by
    have := h.1
    exact mul_right_cancel₀ ha' (by rw [this])
  subst hm
  have hk : k = k' := by
    have h4 := h.2
    have : k * (d : ℤ) = k' * (d : ℤ) := by linarith [h4]
    exact mul_right_cancel₀ hd' this
  exact ⟨rfl, hk⟩

/-! ## Existence of the Hermite normal form -/

theorem exists_hnf (H : AddSubgroup V) (hn : H.index ≠ 0) :
    ∃ (a d : ℕ) (b : ℤ), 0 < a ∧ 0 < d ∧ 0 ≤ b ∧ b < (d : ℤ) ∧ a * d = H.index ∧
      H = hnfLat a b d := by
  classical
  have hnpos : 0 < H.index := Nat.pos_of_ne_zero hn
  -- the images of `H` under the two projections, and the index multiples
  have hmem : ∀ v : V, (H.index : ℤ) • v ∈ H := fun v => AddSubgroup.nsmul_index_mem H v
  have hx0 : ((H.index : ℤ), (0 : ℤ)) ∈ H := by simpa using hmem ((1 : ℤ), (0 : ℤ))
  have h0y : ((0 : ℤ), (H.index : ℤ)) ∈ H := by simpa using hmem ((0 : ℤ), (1 : ℤ))
  set A : AddSubgroup ℤ := H.map (AddMonoidHom.fst ℤ ℤ) with hAdef
  set K : AddSubgroup ℤ := H.comap (AddMonoidHom.inr ℤ ℤ) with hKdef
  have hA_ne : A ≠ ⊥ := by
    intro hbot
    have h : (H.index : ℤ) ∈ A := AddSubgroup.mem_map_of_mem _ hx0
    rw [hbot] at h
    simp only [AddSubgroup.mem_bot] at h
    exact hn (by exact_mod_cast h)
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    have h : (H.index : ℤ) ∈ K := h0y
    rw [hbot] at h
    simp only [AddSubgroup.mem_bot] at h
    exact hn (by exact_mod_cast h)
  obtain ⟨a₀, hA₀⟩ := Int.subgroup_cyclic A
  obtain ⟨d₀, hK₀⟩ := Int.subgroup_cyclic K
  set a : ℕ := a₀.natAbs with hadef
  set d : ℕ := d₀.natAbs with hddef
  have ha : 0 < a := by
    rw [hadef, Int.natAbs_pos]
    intro h
    exact hA_ne (by rw [hA₀, h]; simp)
  have hd : 0 < d := by
    rw [hddef, Int.natAbs_pos]
    intro h
    exact hK_ne (by rw [hK₀, h]; simp)
  have haz : (a : ℤ) = a₀ ∨ (a : ℤ) = -a₀ := by
    rcases Int.natAbs_eq a₀ with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  have hdz : (d : ℤ) = d₀ ∨ (d : ℤ) = -d₀ := by
    rcases Int.natAbs_eq d₀ with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  have hA' : A = AddSubgroup.zmultiples (a : ℤ) := by
    rw [hA₀, show AddSubgroup.closure {a₀} = AddSubgroup.zmultiples a₀ from
      (AddSubgroup.zmultiples_eq_closure a₀).symm]
    rcases haz with h | h
    · rw [← h]
    · rw [show a₀ = -((a : ℤ)) from by rw [h]; simp, AddSubgroup.zmultiples_neg]
  have hK' : K = AddSubgroup.zmultiples (d : ℤ) := by
    rw [hK₀, show AddSubgroup.closure {d₀} = AddSubgroup.zmultiples d₀ from
      (AddSubgroup.zmultiples_eq_closure d₀).symm]
    rcases hdz with h | h
    · rw [← h]
    · rw [show d₀ = -((d : ℤ)) from by rw [h]; simp, AddSubgroup.zmultiples_neg]
  -- the second diagonal entry gives a point `(0,d) ∈ H`
  have h0d : ((0 : ℤ), ((d : ℕ) : ℤ)) ∈ H := by
    have h : ((d : ℕ) : ℤ) ∈ K := by rw [hK']; exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩
    exact h
  -- a point of `H` with first coordinate `a`
  have ha_mem : ((a : ℕ) : ℤ) ∈ A := by
    rw [hA']; exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩
  obtain ⟨v, hvH, hv⟩ := AddSubgroup.mem_map.mp ha_mem
  obtain ⟨vx, vy⟩ := v
  have hv' : vx = ((a : ℕ) : ℤ) := hv
  have hmem_ab : (((a : ℕ) : ℤ), vy) ∈ H := hv' ▸ hvH
  -- reduce the second coordinate modulo `d`
  set q : ℤ := vy / (d : ℤ) with hq
  set b : ℤ := vy % (d : ℤ) with hbdef
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by exact_mod_cast hd.ne')
  have hbd : b < (d : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hd)
  have hy_eq : (d : ℤ) * q + b = vy := Int.mul_ediv_add_emod vy (d : ℤ)
  have hmem_ab' : (((a : ℕ) : ℤ), b) ∈ H := by
    have hq0d : q • ((0 : ℤ), ((d : ℕ) : ℤ)) ∈ H := Submodule.smul_mem H.toIntSubmodule q h0d
    have hsub := H.sub_mem hmem_ab hq0d
    have heq : (((a : ℕ) : ℤ), vy) - q • ((0 : ℤ), ((d : ℕ) : ℤ)) = (((a : ℕ) : ℤ), b) := by
      rw [zsmul_mk, Prod.mk_sub_mk, mul_zero, sub_zero]
      exact Prod.ext rfl (by linarith [hy_eq])
    rwa [heq] at hsub
  -- the two containments
  have hL_le : hnfLat a b d ≤ H := by
    rw [hnfLat, AddSubgroup.closure_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hmem_ab'
    · exact h0d
  have hH_le : H ≤ hnfLat a b d := by
    rintro ⟨x, y⟩ hxy
    have hxA : x ∈ A := AddSubgroup.mem_map_of_mem _ hxy
    rw [hA', AddSubgroup.mem_zmultiples_iff] at hxA
    obtain ⟨m, hm⟩ := hxA
    rw [zsmul_eq_mul, Int.cast_id] at hm
    have hsub : ((x, y) : V) - m • ((((a : ℕ) : ℤ)), b) ∈ H :=
      H.sub_mem hxy (Submodule.smul_mem H.toIntSubmodule m hmem_ab')
    have heq : ((x, y) : V) - m • ((((a : ℕ) : ℤ)), b) = ((0 : ℤ), y - m * b) := by
      rw [zsmul_mk, Prod.mk_sub_mk]
      exact Prod.ext (by linarith [hm]) rfl
    have hzero : ((0 : ℤ), y - m * b) ∈ H := by rwa [heq] at hsub
    have hKmem : y - m * b ∈ K := hzero
    rw [hK', AddSubgroup.mem_zmultiples_iff] at hKmem
    obtain ⟨k, hk⟩ := hKmem
    rw [zsmul_eq_mul, Int.cast_id] at hk
    rw [mem_hnfLat]
    exact ⟨m, k, hm, by linarith⟩
  have hHL : H = hnfLat a b d := le_antisymm hH_le hL_le
  refine ⟨a, d, b, ha, hd, hb0, hbd, ?_, hHL⟩
  rw [hHL, index_hnfLat a d ha hd b]

/-! ## Uniqueness of the Hermite normal form -/

theorem hnf_unique {a a' d d' b b' : ℕ} (ha : 0 < a) (hd : 0 < d) (hbd : b < d)
    (ha' : 0 < a') (hd' : 0 < d') (hbd' : b' < d')
    (h : hnfLat a (b : ℤ) d = hnfLat a' (b' : ℤ) d') :
    a = a' ∧ b = b' ∧ d = d' := by
  classical
  -- the second diagonal entry
  have hdd' : ((d : ℕ) : ℤ) ∣ ((d' : ℕ) : ℤ) := by
    have h1 : ((0 : ℤ), ((d' : ℕ) : ℤ)) ∈ hnfLat a (b : ℤ) d := by
      rw [h, mem_hnfLat]
      exact ⟨0, 1, by simp, by simp⟩
    rw [zero_fst_hnfLat ha] at h1
    obtain ⟨k, hk⟩ := h1
    exact ⟨k, by rw [← hk, mul_comm]⟩
  have hd'd : ((d' : ℕ) : ℤ) ∣ ((d : ℕ) : ℤ) := by
    have h1 : ((0 : ℤ), ((d : ℕ) : ℤ)) ∈ hnfLat a' (b' : ℤ) d' := by
      rw [← h, mem_hnfLat]
      exact ⟨0, 1, by simp, by simp⟩
    rw [zero_fst_hnfLat ha'] at h1
    obtain ⟨k, hk⟩ := h1
    exact ⟨k, by rw [← hk, mul_comm]⟩
  have hd_eq : d = d' := by
    have hz : ((d : ℕ) : ℤ) = ((d' : ℕ) : ℤ) :=
      Int.dvd_antisymm (by positivity) (by positivity) hdd' hd'd
    exact_mod_cast hz
  -- the first diagonal entry
  have ha_eq : a = a' := by
    have hmap : AddSubgroup.zmultiples ((a : ℕ) : ℤ) = AddSubgroup.zmultiples ((a' : ℕ) : ℤ) := by
      rw [← hnfLat_fst_map, ← hnfLat_fst_map, h]
    have h1 : ((a : ℕ) : ℤ) ∈ AddSubgroup.zmultiples ((a' : ℕ) : ℤ) := by
      rw [← hmap]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩
    have h2 : ((a' : ℕ) : ℤ) ∈ AddSubgroup.zmultiples ((a : ℕ) : ℤ) := by
      rw [hmap]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩
    have hdvd1 : ((a : ℕ) : ℤ) ∣ ((a' : ℕ) : ℤ) := by
      rw [AddSubgroup.mem_zmultiples_iff] at h2
      obtain ⟨k, hk⟩ := h2
      rw [zsmul_eq_mul, Int.cast_id] at hk
      exact ⟨k, by rw [← hk, mul_comm]⟩
    have hdvd2 : ((a' : ℕ) : ℤ) ∣ ((a : ℕ) : ℤ) := by
      rw [AddSubgroup.mem_zmultiples_iff] at h1
      obtain ⟨k, hk⟩ := h1
      rw [zsmul_eq_mul, Int.cast_id] at hk
      exact ⟨k, by rw [← hk, mul_comm]⟩
    have hz : ((a : ℕ) : ℤ) = ((a' : ℕ) : ℤ) :=
      Int.dvd_antisymm (by positivity) (by positivity) hdvd1 hdvd2
    exact_mod_cast hz
  have hacast : ((a : ℕ) : ℤ) = ((a' : ℕ) : ℤ) := by rw [ha_eq]
  -- the middle entry
  have hb_eq : b = b' := by
    have h1 : (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) ∈ hnfLat a' (b' : ℤ) d' := by
      rw [← h, mem_hnfLat]
      exact ⟨1, 0, by simp, by simp⟩
    rw [mem_hnfLat] at h1
    obtain ⟨m, k, hm, hk⟩ := h1
    have ha'_pos : (0 : ℤ) < ((a' : ℕ) : ℤ) := by exact_mod_cast ha'
    have hm1 : m = 1 := by
      have h2 : m * ((a' : ℕ) : ℤ) = 1 * ((a' : ℕ) : ℤ) := by
        rw [one_mul]
        conv_rhs => rw [← hacast]
        exact hm
      exact mul_right_cancel₀ ha'_pos.ne' h2
    have hk' : ((b : ℕ) : ℤ) = ((b' : ℕ) : ℤ) + k * ((d' : ℕ) : ℤ) := by
      rw [← hk, hm1, one_mul]
    have hbound : |((b : ℕ) : ℤ) - ((b' : ℕ) : ℤ)| < ((d' : ℕ) : ℤ) := by
      rw [abs_lt]
      have hb_d : (b : ℕ) < d' := hd_eq ▸ hbd
      constructor <;> omega
    have hk0 : k = 0 := by
      have h1 : ((b : ℕ) : ℤ) - ((b' : ℕ) : ℤ) = k * ((d' : ℕ) : ℤ) := by linarith
      have h2 : |k| * ((d' : ℕ) : ℤ) = |((b : ℕ) : ℤ) - ((b' : ℕ) : ℤ)| := by
        rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((d' : ℕ) : ℤ))]
      have h3 : |k| * ((d' : ℕ) : ℤ) < ((d' : ℕ) : ℤ) := by rw [h2]; exact hbound
      have hpos : (0 : ℤ) < ((d' : ℕ) : ℤ) := by exact_mod_cast hd'
      have h4 : |k| < 1 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_le_mul_of_nonneg_right hcon hpos.le]
      exact Int.abs_lt_one_iff.mp h4
    rw [hk0] at hk'
    simp only [zero_mul, add_zero] at hk'
    exact_mod_cast hk'
  exact ⟨ha_eq, hb_eq, hd_eq⟩

/-! ## The number-form statement, and the bijection with `σ(n)` -/

/-- Existence of the Hermite normal form, with all entries natural numbers. -/
theorem exists_hnf_nat (H : AddSubgroup V) (hn : H.index ≠ 0) :
    ∃ (a d b : ℕ), 0 < a ∧ 0 < d ∧ b < d ∧ a * d = H.index ∧ H = hnfLat a (b : ℤ) d := by
  obtain ⟨a, d, b, ha, hd, hb0, hbd, hindex, hHL⟩ := exists_hnf H hn
  refine ⟨a, d, b.toNat, ha, hd, ?_, hindex, ?_⟩
  · have h1 : ((b.toNat : ℕ) : ℤ) < ((d : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hb0]; exact hbd
    exact_mod_cast h1
  · rw [hHL, show ((b.toNat : ℕ) : ℤ) = b from Int.toNat_of_nonneg hb0]

/-- **Hermite normal form, existence and uniqueness.**  Every subgroup of `ℤ²` of finite index `n`
has a unique basis `((a,b),(0,d))` with `a, d ≥ 1`, `a * d = n` and `0 ≤ b < d`. -/
theorem exists_unique_hnf (H : AddSubgroup V) (hn : H.index ≠ 0) :
    ∃! p : ℕ × ℕ × ℕ, 0 < p.1 ∧ 0 < p.2.2 ∧ p.1 * p.2.2 = H.index ∧ p.2.1 < p.2.2 ∧
      H = hnfLat p.1 (p.2.1 : ℤ) p.2.2 := by
  obtain ⟨a, d, b, ha, hd, hbd, hindex, hHL⟩ := exists_hnf_nat H hn
  refine ⟨(a, b, d), ⟨ha, hd, hindex, hbd, hHL⟩, ?_⟩
  rintro ⟨a', b', d'⟩ ⟨ha', hd', hmul, hlt, hEq⟩
  have hpos : 0 < a' * d' := by rw [hmul]; exact Nat.pos_of_ne_zero hn
  have ha'pos : 0 < a' := Nat.pos_of_mul_pos_right hpos
  have hd'pos : 0 < d' := Nat.pos_of_mul_pos_left hpos
  have huniq := hnf_unique ha hd hbd ha'pos hd'pos hlt (by rw [← hHL, hEq])
  obtain ⟨e1, e2, e3⟩ := huniq
  subst e1; subst e2; subst e3
  rfl

/-- The Hermite-normal-form data of determinant `n`: triples `(a,b,d)` with `a*d = n`, `b < d`. -/
abbrev HNFData (n : ℕ) : Type := {p : ℕ × ℕ × ℕ // p.1 * p.2.2 = n ∧ p.2.1 < p.2.2}

theorem hnfData_index {n : ℕ} (hn : 0 < n) (p : HNFData n) :
    (hnfLat p.1.1 (p.1.2.1 : ℤ) p.1.2.2).index = n := by
  have hmul : p.1.1 * p.1.2.2 = n := p.2.1
  have hpos : 0 < p.1.1 * p.1.2.2 := by rw [hmul]; exact hn
  rw [index_hnfLat _ _ (Nat.pos_of_mul_pos_right hpos) (Nat.pos_of_mul_pos_left hpos), hmul]

/-- The HNF triple of index `n` read as a subgroup of index `n`. -/
def hnfDataToSubgroup (n : ℕ) (hn : 0 < n) (p : HNFData n) : {H : AddSubgroup V // H.index = n} :=
  ⟨hnfLat p.1.1 (p.1.2.1 : ℤ) p.1.2.2, hnfData_index hn p⟩

/-- Distinct Hermite-normal-form data give distinct subgroups (this is **injectivity** of the
triple-to-sublattice map). -/
theorem hnfDataToSubgroup_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (hnfDataToSubgroup n hn) := by
  rintro ⟨⟨a, b, d⟩, hmul, hlt⟩ ⟨⟨a', b', d'⟩, hmul', hlt'⟩ heq
  simp only [hnfDataToSubgroup, Subtype.mk.injEq] at heq
  have hpos : 0 < a * d := by rw [hmul]; exact hn
  have hpos' : 0 < a' * d' := by rw [hmul']; exact hn
  have huniq := hnf_unique (Nat.pos_of_mul_pos_right hpos) (Nat.pos_of_mul_pos_left hpos) hlt
    (Nat.pos_of_mul_pos_right hpos') (Nat.pos_of_mul_pos_left hpos') hlt' heq
  obtain ⟨e1, e2, e3⟩ := huniq
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  exact ⟨e1, e2, e3⟩

/-- Every subgroup of index `n` has a Hermite normal form (this is **surjectivity** of the
triple-to-sublattice map, i.e. the existence half of the HNF theorem). -/
theorem hnfDataToSubgroup_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (hnfDataToSubgroup n hn) := by
  rintro ⟨H, hH⟩
  obtain ⟨a, d, b, ha, hd, hbd, hindex, hHL⟩ := exists_hnf_nat H (by rw [hH]; exact hn.ne')
  refine ⟨⟨(a, b, d), ?_, hbd⟩, ?_⟩
  · rw [hindex, hH]
  · simp only [hnfDataToSubgroup, Subtype.mk.injEq]
    exact hHL.symm

/-- **The bijection** between index-`n` subgroups of `ℤ²` and Hermite-normal-form data. -/
theorem hnfData_bijective (n : ℕ) (hn : 0 < n) :
    Function.Bijective (hnfDataToSubgroup n hn) :=
  ⟨hnfDataToSubgroup_injective n hn, hnfDataToSubgroup_surjective n hn⟩

/-- The count of index-`n` subgroups is the count of Hermite-normal-form data. -/
theorem natCard_index_eq_hnfData (n : ℕ) (hn : 0 < n) :
    Nat.card {H : AddSubgroup V // H.index = n} = Nat.card (HNFData n) :=
  Nat.card_congr (Equiv.symm (Equiv.ofBijective _ (hnfData_bijective n hn)))

/-- The triple-to-sublattice map is injective on data of index `n > 0` (note that it is *not*
injective for `n = 0`: `(1,0,0)` and `(2,0,0)` both give the same, infinite-index, lattice). -/
theorem hnfLat_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (fun p : HNFData n => hnfLat p.1.1 (p.1.2.1 : ℤ) p.1.2.2) := by
  rintro p p' heq
  have := hnfDataToSubgroup_injective n hn
  apply this
  simp only [hnfDataToSubgroup, Subtype.mk.injEq]
  exact heq

/-! ## The `σ(n)` count, copied verbatim from `results/lean/converse_finite.lean` -/

namespace ConverseD

/-- The `b`-th Hermite-normal-form triple with column `d`. -/
def hnfFun (n d b : ℕ) : ℕ × ℕ × ℕ := (n / d, b, d)

/-- Hermite-normal-form data of determinant `n`: the triples `(a,b,d)` with `a*d = n`, `0 ≤ b < d`. -/
def hnfSet (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (n.divisors).biUnion (fun d => (Finset.range d).image (hnfFun n d))

theorem hnfFun_inj (n d : ℕ) : Function.Injective (hnfFun n d) := by
  intro b1 b2 h
  have := congrArg (fun q : ℕ × ℕ × ℕ => q.2.1) h
  simpa [hnfFun] using this

theorem mem_hnfSet {n : ℕ} (hn : 0 < n) {p : ℕ × ℕ × ℕ} :
    p ∈ hnfSet n ↔ p.1 * p.2.2 = n ∧ p.2.1 < p.2.2 := by
  constructor
  · intro hp
    simp only [hnfSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨d, hd, b, hb, rfl⟩ := hp
    exact ⟨Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd), hb⟩
  · rintro ⟨hmul, hlt⟩
    have hdpos : 0 < p.2.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    have hdvd : p.2.2 ∣ n := ⟨p.1, by rw [mul_comm]; exact hmul.symm⟩
    have hdiv : n / p.2.2 = p.1 := by
      rw [← hmul]
      exact Nat.mul_div_cancel p.1 hdpos
    refine Finset.mem_biUnion.mpr ⟨p.2.2, Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨p.2.1, Finset.mem_range.mpr hlt, ?_⟩
    simp only [hnfFun, hdiv]

/-- **The index count**: there are `σ(n) = ∑_{d | n} d` Hermite-normal-form data of
determinant `n`. -/
theorem card_hnfSet (n : ℕ) : (hnfSet n).card = ∑ d ∈ n.divisors, d := by
  rw [hnfSet, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.card_image_of_injective _ (hnfFun_inj n d), Finset.card_range]
  · intro d hd d' hd' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image, Finset.mem_range] at hp hp'
    obtain ⟨b, hb, rfl⟩ := hp
    obtain ⟨b', hb', hbp⟩ := hp'
    exact hne (by simpa [hnfFun] using (congrArg (fun q : ℕ × ℕ × ℕ => q.2.2) hbp).symm)

theorem hnf_card_eq_sigma (n : ℕ) :
    (hnfSet n).card = ArithmeticFunction.sigma 1 n := by
  rw [card_hnfSet, ArithmeticFunction.sigma_apply]
  simp

end ConverseD

open scoped ArithmeticFunction.sigma in
/-- The Hermite-normal-form data are counted by `σ(n)`. -/
theorem natCard_hnfData_eq_sigma (n : ℕ) (hn : 0 < n) :
    Nat.card (HNFData n) = (ConverseD.hnfSet n).card := by
  classical
  have h1 : Nat.card (HNFData n) = Nat.card {p : ℕ × ℕ × ℕ // p ∈ ConverseD.hnfSet n} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro p
    exact (ConverseD.mem_hnfSet hn).symm
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **The number of index-`n` sublattices of `ℤ²` is `σ(n)`.** -/
theorem card_index_eq_sigma (n : ℕ) (hn : 0 < n) :
    Nat.card {H : AddSubgroup V // H.index = n} = ArithmeticFunction.sigma 1 n := by
  rw [natCard_index_eq_hnfData n hn, natCard_hnfData_eq_sigma n hn, ConverseD.hnf_card_eq_sigma]

end HNFB2

/-! ## Axiom checks -/

#print axioms HNFB2.mem_hnfLat
#print axioms HNFB2.index_hnfLat
#print axioms HNFB2.hnfLat_fst_map
#print axioms HNFB2.zero_fst_hnfLat
#print axioms HNFB2.hnfLat_repr_unique
#print axioms HNFB2.exists_hnf
#print axioms HNFB2.hnf_unique
#print axioms HNFB2.exists_hnf_nat
#print axioms HNFB2.exists_unique_hnf
#print axioms HNFB2.hnfData_index
#print axioms HNFB2.hnfDataToSubgroup_injective
#print axioms HNFB2.hnfDataToSubgroup_surjective
#print axioms HNFB2.hnfData_bijective
#print axioms HNFB2.natCard_index_eq_hnfData
#print axioms HNFB2.hnfLat_injective
#print axioms HNFB2.ConverseD.hnf_card_eq_sigma
#print axioms HNFB2.natCard_hnfData_eq_sigma
#print axioms HNFB2.card_index_eq_sigma
