import Dense2

set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma PellData_irrational_r (P : PellData) : Irrational P.r := by
  rw [PellData.r]
  exact irrational_sqrt_natCast_iff.mpr P.D_nonsquare

def Bset (P : PellData) : AddSubgroup ℝ :=
  AddSubgroup.closure ({1 / 2, 1 / (2 * P.r)} : Set ℝ)

lemma Bset_mem_half (P : PellData) : (1 / 2 : ℝ) ∈ Bset P :=
  AddSubgroup.subset_closure (by simp)

lemma Bset_mem_inv (P : PellData) : (1 / (2 * P.r) : ℝ) ∈ Bset P :=
  AddSubgroup.subset_closure (by simp)

lemma Bset_mem_iff (P : PellData) {b : ℝ} :
    b ∈ Bset P ↔ ∃ m n : ℤ, (m : ℝ) * (1 / 2) + (n : ℝ) * (1 / (2 * P.r)) = b := by
  unfold Bset
  rw [AddSubgroup.mem_closure_pair]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    rw [zsmul_eq_mul, zsmul_eq_mul] at h
    linarith
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    rw [zsmul_eq_mul, zsmul_eq_mul]
    linarith

lemma Bset_dense (P : PellData) : Dense (Bset P : Set ℝ) := by
  rcases AddSubgroup.dense_or_cyclic (Bset P) with h | ⟨a, ha⟩
  · exact h
  · exfalso
    have h1 : (1 / 2 : ℝ) ∈ Bset P := Bset_mem_half P
    have h2 : (1 / (2 * P.r) : ℝ) ∈ Bset P := Bset_mem_inv P
    rw [ha] at h1 h2
    obtain ⟨m, hm⟩ := AddSubgroup.mem_closure_singleton.mp h1
    obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.mp h2
    rw [zsmul_eq_mul] at hm hn
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      norm_num at hm
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hn
      have hrpos := P.r_pos
      have hpos : (0 : ℝ) < 1 / (2 * P.r) := by positivity
      linarith
    have hr0 : P.r ≠ 0 := ne_of_gt P.r_pos
    have h1'' : (m : ℝ) * (a * 2) = 1 := by
      have : (m : ℝ) * a * 2 = 1 := by rw [hm]; ring
      ring_nf at this ⊢
      exact this
    have h2' : (n : ℝ) * P.r * (a * 2) = 1 := by
      have h2raw : (n : ℝ) * a * (2 * P.r) = 1 := by
        rw [hn]
        field_simp [P.r_pos.ne']
      ring_nf at h2raw ⊢
      exact h2raw
    have heq : (n : ℝ) * P.r = (m : ℝ) := by
      calc (n : ℝ) * P.r
          = (n : ℝ) * P.r * ((m : ℝ) * (a * 2)) := by rw [h1'']; ring
        _ = (m : ℝ) * ((n : ℝ) * P.r * (a * 2)) := by ring
        _ = (m : ℝ) := by rw [h2']; ring
    have hratio : P.r = (m : ℝ) / (n : ℝ) := by
      field_simp [hn0]
      linarith
    exact (PellData_irrational_r P) ⟨(m : ℚ) / (n : ℚ), by
      push_cast
      rw [hratio]⟩

lemma ptR_int_eq_zero (z : ℤ × ℤ) : ptR ((z.1 : ℝ), (z.2 : ℝ)) = 0 := by
  ext
  · change (((z.1 : ℤ) : ℝ) : AddT) = 0
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨z.1, ?_⟩
    simp
  · change (((z.2 : ℤ) : ℝ) : AddT) = 0
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨z.2, ?_⟩
    simp

lemma Ureal_add (P : PellData) (w u : ℝ × ℝ) :
    Ureal P (w + u) = Ureal P w + Ureal P u := by
  ext <;> simp [Ureal] <;> ring

lemma Ureal_iter_add (P : PellData) (k : ℕ) (w u : ℝ × ℝ) :
    (Ureal P)^[k] (w + u) = (Ureal P)^[k] w + (Ureal P)^[k] u := by
  induction k generalizing w u with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      rw [ih, Ureal_add]

lemma Ureal_iter_int (P : PellData) (k : ℕ) (z : ℤ × ℤ) :
    ∃ z' : ℤ × ℤ, (Ureal P)^[k] ((z.1 : ℝ), (z.2 : ℝ)) =
      ((z'.1 : ℝ), (z'.2 : ℝ)) := by
  induction k with
  | zero => exact ⟨z, by simp⟩
  | succ k ih =>
      obtain ⟨z', hz'⟩ := ih
      refine ⟨(P.u * z'.1 + P.v * z'.2,
          ((P.D : ℤ) * P.v) * z'.1 + P.u * z'.2), ?_⟩
      rw [Function.iterate_succ_apply', hz']
      ext <;> simp [Ureal] <;> push_cast <;> ring

def vu (P : PellData) : ℝ × ℝ := (1, P.r)

lemma Bset_decomp_vu (P : PellData) {b : ℝ} (hb : b ∈ Bset P) :
    ∃ m n : ℤ, b • vu P = ((m : ℝ), (n : ℝ)) + (b - m) • vs P := by
  obtain ⟨m, n, hmn⟩ := (Bset_mem_iff P).mp hb
  refine ⟨m, n, ?_⟩
  ext
  · change b * 1 = (m : ℝ) + (b - (m : ℝ)) * 1
    ring
  · change b * P.r = (n : ℝ) + (b - (m : ℝ)) * (-P.r)
    have hr : P.r ≠ 0 := ne_of_gt P.r_pos
    have h2 : 2 * b * P.r = (n : ℝ) + (m : ℝ) * P.r := by
      have hb' := hmn
      field_simp [hr] at hb'
      nlinarith
    nlinarith

lemma Ureal_iter_b_vs_tendsto (P : PellData) {b : ℝ} (hb : b ∈ Bset P) :
    Tendsto (fun k : ℕ => (Ureal P)^[k] (b • vs P)) atTop (𝓝 (0, 0)) := by
  have hcoord : ∀ k : ℕ, (Ureal P)^[k] (b • vs P) =
      ((b * (lamInv P)^k), ((b * (lamInv P)^k) * (-P.r))) := by
    intro k
    rw [Ureal_iter_smul, Ureal_iter_vs]
    ext <;> simp [vs] <;> ring
  have h1 : Tendsto (fun k : ℕ => b * (lamInv P)^k) atTop (𝓝 0) := by
    simpa using (lamInv_pow_tendsto_zero P).const_mul b
  have h2 : Tendsto (fun k : ℕ => (b * (lamInv P)^k) * (-P.r)) atTop (𝓝 0) := by
    simpa using h1.mul_const (-P.r)
  have hpair : Tendsto (fun k : ℕ =>
      ((b * (lamInv P)^k), (b * (lamInv P)^k) * (-P.r))) atTop (𝓝 (0, 0)) :=
    h1.prodMk_nhds h2
  refine hpair.congr (fun k => ?_)
  rw [hcoord k]

lemma Ureal_iter_b_vs_ptR_tendsto (P : PellData) {b : ℝ} (hb : b ∈ Bset P) :
    Tendsto (fun k : ℕ => ptR ((Ureal P)^[k] (b • vs P))) atTop (𝓝 0) := by
  have hcomp := continuous_ptR.tendsto (0, 0) |>.comp (Ureal_iter_b_vs_tendsto P hb)
  rw [ptR_zero] at hcomp
  exact hcomp

lemma Ureal_iter_b_vu_ptR_tendsto (P : PellData) {b : ℝ} (hb : b ∈ Bset P) :
    Tendsto (fun k : ℕ => ptR ((Ureal P)^[k] (b • vu P))) atTop (𝓝 0) := by
  obtain ⟨m, n, hdecomp⟩ := Bset_decomp_vu P hb
  have hcoord : ∀ k : ℕ, (Ureal P)^[k] (b • vu P) =
      (Ureal P)^[k] ((m : ℝ), (n : ℝ)) + (b - m) • (Ureal P)^[k] (vs P) := by
    intro k
    rw [hdecomp, Ureal_iter_add, Ureal_iter_smul]
  have hzero_int : ∀ k : ℕ, ptR ((Ureal P)^[k] ((m : ℝ), (n : ℝ))) = 0 := by
    intro k
    obtain ⟨z', hz'⟩ := Ureal_iter_int P k (m, n)
    rw [hz']
    exact ptR_int_eq_zero z'
  have hsecond : Tendsto (fun k : ℕ =>
      ptR (((b - m) * (lamInv P)^k) • vs P)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun k : ℕ =>
        (((b - m) * (lamInv P)^k), (((b - m) * (lamInv P)^k) * (-P.r))))
        atTop (𝓝 (0, 0)) := by
      have h1 : Tendsto (fun k : ℕ => (b - m) * (lamInv P)^k) atTop (𝓝 0) := by
        simpa using (lamInv_pow_tendsto_zero P).const_mul (b - m)
      have h2 : Tendsto (fun k : ℕ => ((b - m) * (lamInv P)^k) * (-P.r))
          atTop (𝓝 0) := by simpa using h1.mul_const (-P.r)
      exact h1.prodMk_nhds h2
    have hcomp := continuous_ptR.tendsto (0, 0) |>.comp hreal
    rw [ptR_zero] at hcomp
    refine hcomp.congr (fun k => ?_)
    apply congrArg ptR
    ext <;> simp [vs] <;> ring
  have hfirst : Tendsto (fun k : ℕ =>
      ptR ((Ureal P)^[k] ((m : ℝ), (n : ℝ)))) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => (0 : Torus)) atTop (𝓝 0) := tendsto_const_nhds
    refine hconst.congr (fun k => ?_)
    exact (hzero_int k).symm
  have hsum : Tendsto (fun k : ℕ =>
      ptR ((Ureal P)^[k] ((m : ℝ), (n : ℝ))) +
        ptR (((b - m) * (lamInv P)^k) • vs P)) atTop (𝓝 0) := by
    simpa using hfirst.add hsecond
  refine hsum.congr (fun k => ?_)
  rw [hcoord k, ptR_add]
  rw [hzero_int k, zero_add]
  congr 1
  rw [Ureal_iter_vs, smul_smul]
  simp

lemma int_cast_addT (n : ℤ) : (((n : ℝ)) : AddT) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  simp

def phiVs (P : PellData) (t : ℝ) : Torus := ptR (t • vs P)

lemma denseRange_phiVs (P : PellData) : DenseRange (phiVs P) := by
  change Dense (Set.range (phiVs P))
  rw [dense_iff_inter_open]
  intro O hO hne
  rcases hne with ⟨z, hz⟩
  obtain ⟨z1, z2⟩ := z
  obtain ⟨u, v, hu, hv, hzu, hzv, hsub⟩ := (isOpen_prod_iff.mp hO) z1 z2 hz
  obtain ⟨t0, ht0⟩ := QuotientAddGroup.mk_surjective z1
  let c : AddT := ((-(P.r * t0) : ℝ) : AddT)
  let W : Set AddT := {y : AddT | y + c ∈ v}
  have hWopen : IsOpen W := by
    have hcont : Continuous (fun y : AddT => y + c) := continuous_id.add continuous_const
    exact IsOpen.preimage hcont hv
  have hWne : W.Nonempty := by
    refine ⟨z2 - c, ?_⟩
    have : z2 - c + c = z2 := sub_add_cancel z2 c
    simpa [W, this] using hzv
  have hdense : DenseRange (fun n : ℤ => n • ((-P.r : ℝ) : AddT)) := by
    have h := (AddCircle.denseRange_zsmul_coe_iff (a := -P.r) (p := 1)).mpr (by
      have hneg : Irrational (-P.r) := (PellData_irrational_r P).neg
      simpa using hneg)
    simpa using h
  obtain ⟨n, hnW⟩ := hdense.exists_mem_open hWopen hWne
  refine ⟨phiVs P (t0 + (n : ℝ)), hsub ?_, ?_⟩
  · constructor
    · -- first coordinate
      have hcoord : (phiVs P (t0 + (n : ℝ))).1 = (((t0 + (n : ℝ)) : ℝ) : AddT) := by
        simp [phiVs, ptR, vs]
      rw [hcoord]
      have h1 : (((t0 + (n : ℝ)) : ℝ) : AddT) = ((t0 : ℝ) : AddT) := by
        rw [AddCircle.coe_add, int_cast_addT, add_zero]
      rw [h1, ht0]
      exact hzu
    · -- second coordinate
      have hcoord2 : (phiVs P (t0 + (n : ℝ))).2 =
          (((-(P.r * (t0 + (n : ℝ)))) : ℝ) : AddT) := by
        simp [phiVs, ptR, vs]
        ring_nf
      rw [hcoord2]
      have hcoeff : n • ((-P.r : ℝ) : AddT) = ((((n : ℝ) * (-P.r)) : ℝ) : AddT) := by
        rw [addT_zsmul_coe]
      have hsecond : (((-(P.r * (t0 + (n : ℝ)))) : ℝ) : AddT) =
          n • ((-P.r : ℝ) : AddT) + c := by
        rw [hcoeff]
        dsimp [c]
        rw [← sub_eq_add_neg, ← AddCircle.coe_sub, ← AddCircle.coe_neg]
        congr 1
        ring
      rw [hsecond]
      exact hnW
  · exact ⟨t0 + (n : ℝ), rfl⟩

lemma continuous_phiVs (P : PellData) : Continuous (phiVs P) := by
  unfold phiVs
  exact continuous_ptR.comp (continuous_id.smul continuous_const)

lemma denseRange_phiVs_Bset (P : PellData) :
    DenseRange (fun b : (Bset P : Set ℝ) => phiVs P b.1) := by
  have hd : Dense (Bset P : Set ℝ) := Bset_dense P
  have hcont := continuous_phiVs P
  have hsub : Set.range (phiVs P) ⊆
      closure (Set.range (fun b : (Bset P : Set ℝ) => phiVs P b.1)) := by
    intro x hx
    obtain ⟨t, rfl⟩ := hx
    have ht : t ∈ closure (Bset P : Set ℝ) := by
      rw [hd.closure_eq]
      trivial
    have himg := image_closure_subset_closure_image hcont (s := (Bset P : Set ℝ))
    have hmem : phiVs P t ∈ phiVs P '' closure (Bset P : Set ℝ) := ⟨t, ht, rfl⟩
    have h2 := himg hmem
    have hrange_eq : Set.range (fun b : (Bset P : Set ℝ) => phiVs P b.1) =
        phiVs P '' (Bset P : Set ℝ) := by
      ext y
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨b.1, b.2, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, rfl⟩
    rw [hrange_eq]
    exact h2
  have hrange : closure (Set.range (fun b : (Bset P : Set ℝ) => phiVs P b.1)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ closure (Set.range (phiVs P)) := by
      rw [(denseRange_iff_closure_range.mp (denseRange_phiVs P))]
      trivial
    have := closure_mono hsub hx
    rwa [closure_closure] at this
  exact denseRange_iff_closure_range.mpr hrange

lemma tendsto_B_of_orbits_zero (P : PellData) (x : Torus)
    (h1 : Tendsto (fun k : ℕ => (U P)^[k] x) atTop (𝓝 0))
    (h2 : Tendsto (fun k : ℕ => (U P)^[k] (sigT x)) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ => B P K x) atTop
      (𝓝 (2 * (TwistedOpen3.Setup.Z6 * P.W))) := by
  have hc1 := (continuous_H P).tendsto 0 |>.comp h1
  have hc2 := (continuous_H P).tendsto 0 |>.comp h2
  have hsum := hc1.add hc2
  have hre : Tendsto (fun k : ℕ =>
      (H P ((U P)^[k] x) + H P ((U P)^[k] (sigT x))).re) atTop
      (𝓝 ((H P 0 + H P 0).re)) :=
    Complex.continuous_re.tendsto _ |>.comp hsum
  have hlim : (H P 0 + H P 0).re = 2 * (TwistedOpen3.Setup.Z6 * P.W) := by
    have hz : zeta6 = TwistedOpen3.Setup.Z6 := rfl
    rw [H_zero, hz]
    simp [Complex.add_re]
    ring
  rw [hlim] at hre
  have hces := hre.cesaro
  refine hces.congr (fun K => ?_)
  rfl

lemma Ueta_dense (P : PellData) {η : ℝ} (hη : 0 < η) : Dense (Ueta P η) := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨b, hbW⟩ := (denseRange_phiVs_Bset P).exists_mem_open hW hWne
  have hb : (b : ℝ) ∈ Bset P := b.2
  let x : Torus := phiVs P b.1
  have hxW : x ∈ W := hbW
  -- orbits of x and sigT x tend to 0
  have h1 : Tendsto (fun k : ℕ => (U P)^[k] x) atTop (𝓝 0) := by
    have := Ureal_iter_b_vs_ptR_tendsto P hb
    refine this.congr (fun k => ?_)
    dsimp [x, phiVs]
    exact ptR_U_iter P k (b.1 • vs P)
  have hsig : sigT x = ptR ((b : ℝ) • vu P) := by
    dsimp [x, phiVs]
    rw [sigT_ptR]
    congr 1
    ext <;> simp [vs, vu] <;> ring
  have h2 : Tendsto (fun k : ℕ => (U P)^[k] (sigT x)) atTop (𝓝 0) := by
    rw [hsig]
    have := Ureal_iter_b_vu_ptR_tendsto P hb
    refine this.congr (fun k => ?_)
    exact ptR_U_iter P k ((b : ℝ) • vu P)
  have hB := tendsto_B_of_orbits_zero P x h1 h2
  have hH0z : TwistedOpen3.Setup.Z6 = zeta6 := rfl
  have hlim : 2 * (TwistedOpen3.Setup.Z6 * P.W) = 2 * H0 P := by
    simp [H0, hH0z]
  rw [hlim] at hB
  have hlim_eq : Filter.limsup (fun K : ℕ => B P K x) atTop = 2 * H0 P :=
    hB.limsup_eq
  have hpos := H0_pos P
  refine ⟨x, hxW, ?_⟩
  show H0 P - η ≤ Filter.limsup (fun K : ℕ => B P K x) atTop
  rw [hlim_eq]
  linarith

end T7

end
