/-
  Paper 2, §6.2–6.3 and §7 (batch P2-H).

  Contents:
  * `ConjOutLift`: the outer action θ : G/P → Out(P) induced by conjugation
    lifts to Aut(P).
  * Lemma 6.6 (general group-theoretic lifting lemma), fully proved.
  * Corollary for Z(P) = 1.
  * Lemma 6.7 (abstract group-theoretic core): the map
    Φ : G/P →* V₄ × Q, gP ↦ (ψ(gP), π(g)) is an isomorphism and N/P is
    central in G/P.
  * Theorem 6.8(1), forward direction (lift ⇒ splitting) in the abstract form,
    and the first clause of Theorem 6.8(2).
  * Theorem 6.11: the binary-code dictionary for A₁ⁿ (doubly-even
    self-orthogonal codes and minimum weight ≥ 8).

  Statements not formalised here are listed in REPORT.md with precise gaps.
-/
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open QuotientGroup

namespace Paper2P2H

/-! ## The centre of a subgroup and the outer-action lift -/

variable {G : Type*} [Group G]

/-- The centre `Z(P)` of a subgroup `P ≤ G`, viewed as a subgroup of `G`:
elements of `P` commuting with all of `P`. -/
def zcenter (P : Subgroup G) : Subgroup G :=
  P ⊓ Subgroup.centralizer (P : Set G)

@[simp] lemma mem_zcenter {P : Subgroup G} {x : G} :
    x ∈ zcenter P ↔ x ∈ P ∧ ∀ y ∈ P, y * x = x * y := by
  simp [zcenter, Subgroup.mem_centralizer_iff]

/-- The outer action `θ : G/P → Out(P)` induced by conjugation lifts to a
homomorphism `α : G/P →* Aut(P)`.

We avoid the quotient group `Out(P)` and state the lift condition directly:
for every `g : G` there is `p ∈ P` with `α(gP) = conj_{g p}` on `P`. -/
def ConjOutLift (P : Subgroup G) [P.Normal] : Prop :=
  ∃ α : G ⧸ P →* MulAut P,
    ∀ g : G, ∃ p : P, α (QuotientGroup.mk g) = MulAut.conjNormal (g * (p : G))

/-- Lemma 6.6 (general lifting lemma). For a normal subgroup `P ⊴ G`, the outer
action `θ : G/P → Out(P)` lifts to `Aut(P)` iff there is a subgroup `H ≤ G`
with `H P = G` (set product) and `H ∩ P ⊆ Z(P)`. -/
theorem six_six (P : Subgroup G) [P.Normal] :
    ConjOutLift P ↔
      ∃ H : Subgroup G,
        (∀ g : G, ∃ h ∈ H, ∃ p ∈ P, h * p = g) ∧ H ⊓ P ≤ zcenter P := by
  classical
  constructor
  · rintro ⟨α, hα⟩
    -- `H = {g : G | α(gP) = conj_g}`.
    let H : Subgroup G :=
      { carrier := {g : G | α (QuotientGroup.mk g) = MulAut.conjNormal g}
        one_mem' := by simp
        mul_mem' := by
          intro x y hx hy
          change α (QuotientGroup.mk (x * y)) = MulAut.conjNormal (x * y)
          rw [QuotientGroup.mk_mul, map_mul, hx, hy, map_mul]
        inv_mem' := by
          intro x hx
          change α (QuotientGroup.mk x⁻¹) = MulAut.conjNormal x⁻¹
          rw [QuotientGroup.mk_inv, map_inv, hx, map_inv] }
    refine ⟨H, ?_, ?_⟩
    · -- `H P = G`: if `α(gP) = conj_g ∘ Inn(p)` then `g p ∈ H` and `g = (g p) p⁻¹`.
      intro g
      obtain ⟨p, hp⟩ := hα g
      refine ⟨g * (p : G), ?_, (p⁻¹ : P), (p⁻¹ : P).2, ?_⟩
      · change α (QuotientGroup.mk (g * (p : G))) = MulAut.conjNormal (g * (p : G))
        rw [QuotientGroup.mk_mul, map_mul, hp]
        have hp1 : QuotientGroup.mk (p : G) = 1 :=
          (QuotientGroup.eq_one_iff (N := P) (p : G)).mpr p.2
        rw [hp1, map_one, mul_one, map_mul]
      · simp
    · -- `H ∩ P ≤ Z(P)`.
      intro x hx
      have hxH : x ∈ H := hx.1
      have hxP : x ∈ P := hx.2
      change α (QuotientGroup.mk x) = MulAut.conjNormal x at hxH
      have hx1 : α (QuotientGroup.mk x) = 1 := by
        rw [(QuotientGroup.eq_one_iff (N := P) x).mpr hxP, map_one]
      have hconj : MulAut.conjNormal (H := P) x = 1 := by rw [← hxH, hx1]
      rw [mem_zcenter]
      refine ⟨hxP, ?_⟩
      intro y hy
      have h := congrArg (fun f : MulAut P => f ⟨y, hy⟩) hconj
      simp only [MulAut.one_apply] at h
      have h' : x * y * x⁻¹ = y := congrArg Subtype.val h
      calc y * x = (x * y * x⁻¹) * x := by rw [h']
        _ = x * y := by group
  · rintro ⟨H, hHP, hZ⟩
    -- The map `q : H →* G/P` is surjective with kernel `H ∩ P`.
    let q : H →* G ⧸ P := (QuotientGroup.mk' P).comp H.subtype
    have hq : Function.Surjective q := by
      intro x
      induction x using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨h, hh, p, hpP, hg⟩ := hHP g
        refine ⟨⟨h, hh⟩, ?_⟩
        change QuotientGroup.mk h = QuotientGroup.mk g
        rw [← hg, QuotientGroup.mk_mul]
        have hp1 : QuotientGroup.mk p = 1 := (QuotientGroup.eq_one_iff (N := P) p).mpr hpP
        rw [hp1, mul_one]
    let K : Subgroup H := q.ker
    let f : H →* MulAut P := MulAut.conjNormal.comp H.subtype
    have hf : K ≤ f.ker := by
      intro x hx
      change f x = 1
      have hxq : q x = 1 := hx
      have hxP : (x : G) ∈ P := by
        apply (QuotientGroup.eq_one_iff (N := P) (x : G)).mp
        simpa [q] using hxq
      have hxZ : (x : G) ∈ zcenter P := hZ ⟨x.2, hxP⟩
      apply MulEquiv.ext
      intro y
      apply Subtype.ext
      simp only [f, MonoidHom.comp_apply, MulAut.conjNormal_apply, MulAut.one_apply]
      change (x : G) * (y : G) * (x : G)⁻¹ = (y : G)
      have hcomm : (y : G) * (x : G) = (x : G) * (y : G) :=
        (Subgroup.mem_centralizer_iff.mp hxZ.2) (y : G) y.2
      rw [← hcomm]
      group
    let e : H ⧸ K ≃* G ⧸ P := QuotientGroup.quotientKerEquivOfSurjective q hq
    let α : G ⧸ P →* MulAut P :=
      (QuotientGroup.lift K f hf).comp e.symm.toMonoidHom
    refine ⟨α, ?_⟩
    intro g
    obtain ⟨h, hh, p, hpP, hg⟩ := hHP g
    -- `α(hP) = conj_h`.
    have hαh : α (QuotientGroup.mk h) = MulAut.conjNormal h := by
      have he : e (QuotientGroup.mk (⟨h, hh⟩ : H)) = QuotientGroup.mk h := by
        change QuotientGroup.kerLift q (QuotientGroup.mk (⟨h, hh⟩ : H)) = QuotientGroup.mk h
        rw [QuotientGroup.kerLift_mk]
        simp [q]
      have h1 : α (QuotientGroup.mk h) =
          QuotientGroup.lift K f hf (QuotientGroup.mk (⟨h, hh⟩ : H)) := by
        change QuotientGroup.lift K f hf (e.symm (QuotientGroup.mk h)) = _
        rw [← he, MulEquiv.symm_apply_apply]
      rw [h1, QuotientGroup.lift_mk]
      simp [f]
    -- replace `g` by `h * p`
    refine ⟨⟨p, hpP⟩⁻¹, ?_⟩
    have hmk : ((g : G) : G ⧸ P) = ((h : G) : G ⧸ P) := by
      rw [← hg, QuotientGroup.mk_mul]
      have hp1 : ((p : G) : G ⧸ P) = 1 :=
        (QuotientGroup.eq_one_iff (N := P) p).mpr hpP
      rw [hp1, mul_one]
    rw [hmk, hαh]
    congr 1
    rw [← hg]
    simp

/-- Corollary of Lemma 6.6: if `Z(P) = 1`, lifting is equivalent to the
existence of a complement `H` to `P` in `G` (`HP = G`, `H ∩ P = 1`). -/
theorem six_six_centerless (P : Subgroup G) [P.Normal] (hZ : zcenter P = ⊥) :
    ConjOutLift P ↔
      ∃ H : Subgroup G,
        (∀ g : G, ∃ h ∈ H, ∃ p ∈ P, h * p = g) ∧ H ⊓ P = ⊥ := by
  rw [six_six P]
  constructor
  · rintro ⟨H, hHP, hZP⟩
    refine ⟨H, hHP, ?_⟩
    rw [eq_bot_iff]
    intro x hx
    have hxZ := hZP hx
    rw [hZ] at hxZ
    simpa using hxZ
  · rintro ⟨H, hHP, hbot⟩
    refine ⟨H, hHP, ?_⟩
    rw [hbot]
    exact bot_le


/-- If `K ≤ N_G(H)`, every element of `H ⊔ K` is a product `a * b` with
`a ∈ H`, `b ∈ K`. -/
lemma mem_sup_iff_exists_mul_of_le_normalizer {H K : Subgroup G}
    (hK : K ≤ Subgroup.normalizer (H : Set G)) (g : G) :
    g ∈ H ⊔ K ↔ ∃ a ∈ H, ∃ b ∈ K, a * b = g := by
  let P : Subgroup G :=
    { carrier := {g | ∃ a ∈ H, ∃ b ∈ K, a * b = g}
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro x y ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
        have hb1n : b1 ∈ Subgroup.normalizer (H : Set G) := hK hb1
        have hconj : b1 * a2 * b1⁻¹ ∈ H :=
          ((Subgroup.mem_normalizer_iff.mp hb1n) a2).mp ha2
        refine ⟨a1 * (b1 * a2 * b1⁻¹), H.mul_mem ha1 hconj,
          b1 * b2, K.mul_mem hb1 hb2, ?_⟩
        group
      inv_mem' := by
        rintro x ⟨a, ha, b, hb, rfl⟩
        have hbn : b⁻¹ ∈ Subgroup.normalizer (H : Set G) :=
          (Subgroup.normalizer (H : Set G)).inv_mem (hK hb)
        have hconj : b⁻¹ * a⁻¹ * b ∈ H := by
          simpa using ((Subgroup.mem_normalizer_iff.mp hbn) a⁻¹).mp (H.inv_mem ha)
        refine ⟨b⁻¹ * a⁻¹ * b, hconj, b⁻¹, K.inv_mem hb, ?_⟩
        group }
  have hP : P = H ⊔ K := by
    apply le_antisymm
    · rintro x ⟨a, ha, b, hb, rfl⟩
      exact Subgroup.mul_mem_sup ha hb
    · apply sup_le
      · intro x hx
        exact ⟨x, hx, 1, K.one_mem, mul_one x⟩
      · intro x hx
        exact ⟨1, H.one_mem, x, hx, one_mul x⟩
  rw [← hP]
  rfl

/-! ## Lemma 6.7: the abstract structure of `G/P` -/

/-- The cyclic group of order 2, multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- The Klein four group `V₄ = C₂ × C₂`. -/
abbrev V4 : Type := C2 × C2

instance : Fintype V4 := inferInstance
instance : CommGroup V4 := inferInstance

@[simp] lemma nat_card_V4 : Nat.card V4 = 4 := by
  simp [V4, C2]

section SixSeven

variable {G Q : Type*} [Group G] [Group Q]
variable (P N : Subgroup G) [P.Normal] [N.Normal] (hPN : P ≤ N)
variable (π : G →* Q) (hπ : Function.Surjective π) (hker : π.ker = N)
variable (ψ : G ⧸ P →* V4)

/-- The restriction of `ψ` to the image of `N` in `G/P`, as a homomorphism
`N →* V₄`. -/
def psiN : N →* V4 := ψ.comp ((QuotientGroup.mk' P).comp N.subtype)

@[simp] lemma psiN_apply (n : N) : psiN P N ψ n = ψ (QuotientGroup.mk (n : G)) := rfl

/-- The induced homomorphism `N/P →* V₄`. -/
def psiNP (ψ : G ⧸ P →* V4) (hPN : P ≤ N) : N ⧸ (P.subgroupOf N) →* V4 :=
  QuotientGroup.lift (P.subgroupOf N) (psiN P N ψ) (by
    intro x hx
    change ψ (QuotientGroup.mk (x : G)) = 1
    rw [(QuotientGroup.eq_one_iff (N := P) (x : G)).mpr hx, map_one])

@[simp] lemma psiNP_mk (n : N) :
    psiNP P N ψ hPN (QuotientGroup.mk n) = ψ (QuotientGroup.mk (n : G)) := by
  simp [psiNP, psiN, QuotientGroup.lift_mk]

lemma psiN_surjective_of_psiNP_surjective
    (h : Function.Surjective (psiNP P N ψ hPN)) :
    Function.Surjective (psiN P N ψ) := by
  intro v
  obtain ⟨x, hx⟩ := h v
  induction x using QuotientGroup.induction_on with
  | H n => exact ⟨n, by rwa [psiNP_mk] at hx⟩

lemma psiN_eq_one_iff {hPN : P ≤ N}
    (h : Function.Bijective (psiNP P N ψ hPN)) (n : N) :
    ψ (QuotientGroup.mk (n : G)) = 1 ↔ (n : G) ∈ P := by
  constructor
  · intro h1
    have h2 : psiNP P N ψ hPN (QuotientGroup.mk n) = 1 := by rwa [psiNP_mk]
    have h3 : QuotientGroup.mk n = 1 := h.1 (by rw [h2, map_one])
    exact (QuotientGroup.eq_one_iff (N := P.subgroupOf N) n).mp h3
  · intro hn
    rw [(QuotientGroup.eq_one_iff (N := P) (n : G)).mpr hn, map_one]

/-- The map `Φ : G/P →* V₄ × Q`, `gP ↦ (ψ(gP), π(g))`. -/
noncomputable def sixSevenMap : G ⧸ P →* V4 × Q :=
  ψ.prod (QuotientGroup.lift P π (by rw [hker]; exact hPN))

@[simp] lemma sixSevenMap_mk (g : G) :
    sixSevenMap P N hPN π hker ψ (QuotientGroup.mk g) =
      (ψ (QuotientGroup.mk g), π g) := by
  simp [sixSevenMap, QuotientGroup.lift_mk]

include hπ

/-- Lemma 6.7 (abstract group-theoretic core). Assume `P ≤ N` are normal
subgroups of `G`, `π : G →* Q` is surjective with kernel `N`, and
`ψ : G/P →* V₄` restricts to a bijection `N → V₄` (equivalently
`N/P ≅ V₄`). Then:

1. `Φ : G/P →* V₄ × Q`, `gP ↦ (ψ(gP), π(g))` is an isomorphism;
2. `N/P` is central in `G/P`. -/
theorem six_seven (hψ : Function.Bijective (psiNP P N ψ hPN)) :
    Function.Bijective (sixSevenMap P N hPN π hker ψ) ∧
      (∀ n : N, ∀ g : G,
        ((n : G) : G ⧸ P) * (g : G ⧸ P) =
          (g : G ⧸ P) * ((n : G) : G ⧸ P)) := by
  classical
  have hinj : Function.Injective (sixSevenMap P N hPN π hker ψ) := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with
    | H g =>
      induction y using QuotientGroup.induction_on with
      | H h =>
        rw [sixSevenMap_mk, sixSevenMap_mk, Prod.mk.injEq] at hxy
        obtain ⟨hψgh, hπgh⟩ := hxy
        have hπgh' : π g = π h := by simpa using hπgh
        have hmemN : g * h⁻¹ ∈ N := by
          rw [← hker]
          change π (g * h⁻¹) = 1
          rw [map_mul, map_inv, hπgh', mul_inv_cancel]
        have hψcomm : ψ (QuotientGroup.mk (g * h⁻¹)) = 1 := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, hψgh]
          simp
        have hmemP : g * h⁻¹ ∈ P :=
          (psiN_eq_one_iff (P := P) (N := N) (ψ := ψ) (hPN := hPN) hψ ⟨g * h⁻¹, hmemN⟩).mp hψcomm
        have h1 : (((g * h⁻¹ : G) : G ⧸ P)) = 1 :=
          (QuotientGroup.eq_one_iff (N := P) (g * h⁻¹)).mpr hmemP
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
        have hgh' : ((g : G) : G ⧸ P) = ((h : G) : G ⧸ P) := by
          calc ((g : G) : G ⧸ P) = (((g : G) : G ⧸ P) * ((h : G) : G ⧸ P)⁻¹) *
                ((h : G) : G ⧸ P) := by group
            _ = 1 * ((h : G) : G ⧸ P) := by rw [h1]
            _ = ((h : G) : G ⧸ P) := one_mul _
        rw [hgh']
  have hsurj : Function.Surjective (sixSevenMap P N hPN π hker ψ) := by
    rintro ⟨v, q⟩
    obtain ⟨g, rfl⟩ := hπ q
    obtain ⟨n, hn⟩ := psiN_surjective_of_psiNP_surjective (P := P) (N := N) (ψ := ψ) (hPN := hPN) hψ.2 (v * (ψ (QuotientGroup.mk g))⁻¹)
    refine ⟨QuotientGroup.mk (g * (n : G)), ?_⟩
    rw [sixSevenMap_mk]
    have hn' : ψ (QuotientGroup.mk (n : G)) = v * (ψ (QuotientGroup.mk g))⁻¹ := hn
    have hπn : π (n : G) = 1 := by
      have : (n : G) ∈ π.ker := by rw [hker]; exact n.2
      exact this
    rw [map_mul, QuotientGroup.mk_mul, map_mul, hn', hπn, mul_one]
    refine Prod.ext ?_ ?_
    · simp only
      rw [mul_comm (ψ (QuotientGroup.mk g)) (v * (ψ (QuotientGroup.mk g))⁻¹)]
      group
    · rfl
  refine ⟨⟨hinj, hsurj⟩, ?_⟩
  intro n g
  apply hinj
  rw [map_mul, map_mul, sixSevenMap_mk, sixSevenMap_mk]
  have hπn : π (n : G) = 1 := by
    have : (n : G) ∈ π.ker := by rw [hker]; exact n.2
    exact this
  rw [hπn]
  simp only [Prod.mk_mul_mk]
  refine Prod.ext ?_ ?_
  · exact mul_comm _ _
  · simp


include hPN hker in
/-- Theorem 6.8(1), forward direction (abstract form). In the setting of
Lemma 6.7, if `Z(P) = 1` and `θ` lifts to `Aut(P)`, then `π : G →* Q`
splits. This is the direction of Theorem 6.8(1) that does not need any
extra hypothesis on the subgroup `V ≤ N`. -/
theorem six_eight_one_lift_implies_split
    (hψ : Function.Bijective (psiNP P N ψ hPN))
    (hZ : zcenter P = ⊥) (hlift : ConjOutLift P) :
    ∃ s : Q →* G, π.comp s = MonoidHom.id Q := by
  classical
  obtain ⟨H, hHP, hbot⟩ := (six_six_centerless P hZ).mp hlift
  have hΦbij := (six_seven P N hPN π hπ hker ψ hψ).1
  have hΦinj := hΦbij.1
  have hΦsurj := hΦbij.2
  let Φ := sixSevenMap P N hPN π hker ψ
  let φ : H →* V4 × Q := Φ.comp ((QuotientGroup.mk' P).comp H.subtype)
  have hφinj : Function.Injective φ := by
    intro x y hxy
    change Φ (QuotientGroup.mk (x : G)) = Φ (QuotientGroup.mk (y : G)) at hxy
    have hmk : ((x : G) : G ⧸ P) = ((y : G) : G ⧸ P) := hΦinj hxy
    have hmemP : (x : G) * (y : G)⁻¹ ∈ P := by
      have h2 : (((x : G) * (y : G)⁻¹ : G) : G ⧸ P) = 1 := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff (N := P) _).mp h2
    have hmemH : (x : G) * (y : G)⁻¹ ∈ H := H.mul_mem x.2 (H.inv_mem y.2)
    have hmem : (x : G) * (y : G)⁻¹ ∈ H ⊓ P := ⟨hmemH, hmemP⟩
    rw [hbot] at hmem
    have hx1 : (x : G) * (y : G)⁻¹ = 1 := by simpa using hmem
    apply Subtype.ext
    calc (x : G) = (x : G) * (y : G)⁻¹ * (y : G) := by group
      _ = 1 * (y : G) := by rw [hx1]
      _ = (y : G) := one_mul _
  have hφsurj : Function.Surjective φ := by
    rintro ⟨v, q⟩
    obtain ⟨x, hx⟩ := hΦsurj (v, q)
    induction x using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨h, hh, p, hpP, hg⟩ := hHP g
      refine ⟨⟨h, hh⟩, ?_⟩
      change Φ (QuotientGroup.mk (h : G)) = (v, q)
      have hmk : ((h : G) : G ⧸ P) = ((g : G) : G ⧸ P) := by
        rw [← hg, QuotientGroup.mk_mul]
        have hp1 : ((p : G) : G ⧸ P) = 1 :=
          (QuotientGroup.eq_one_iff (N := P) p).mpr hpP
        rw [hp1, mul_one]
      rw [hmk]
      exact hx
  let φe : H ≃* V4 × Q := MulEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  let s : Q →* G := H.subtype.comp (φe.symm.toMonoidHom.comp (MonoidHom.inr V4 Q))
  refine ⟨s, ?_⟩
  ext q
  change π (s q) = q
  have hφ : φ (φe.symm (1, q)) = (1, q) := φe.apply_symm_apply (1, q)
  change π (((φe.symm (1, q)) : H) : G) = q
  have h2 := congrArg Prod.snd hφ
  change (Φ (QuotientGroup.mk (((φe.symm (1, q)) : H) : G))).2 = q at h2
  rw [sixSevenMap_mk] at h2
  exact h2


include hPN hker in
/-- Theorem 6.8(1), converse direction, with the extra hypothesis that is needed
to make the paper's cardinality argument valid: a complement `V ≤ N` to `P`
inside `N` is assumed to be normalized by the range of the section `s`.
Under this hypothesis (and `Z(P) = 1`) the section gives a lift. -/
theorem six_eight_one_split_implies_lift_of_normalized
    (hψ : Function.Bijective (psiNP P N ψ hPN))
    (hZ : zcenter P = ⊥)
    (s : Q →* G) (hs : π.comp s = MonoidHom.id Q)
    (V : Subgroup G) (hVle : V ≤ N) (hVP : V ⊓ P = ⊥)
    (hψV : Function.Bijective (fun v : V => ψ (QuotientGroup.mk (v : G))))
    (hKnorm : ∀ (q : Q) (v : G), v ∈ V → s q * v * (s q)⁻¹ ∈ V) :
    ConjOutLift P := by
  classical
  let K : Subgroup G := s.range
  have hKn : K ≤ Subgroup.normalizer (V : Set G) := by
    rw [Subgroup.le_normalizer_iff]
    intro k hk v hv
    obtain ⟨q, rfl⟩ := hk
    exact hKnorm q v hv
  let H : Subgroup G := V ⊔ K
  have hHmem : ∀ g : G, g ∈ H ↔ ∃ a ∈ V, ∃ b ∈ K, a * b = g := by
    intro g
    exact mem_sup_iff_exists_mul_of_le_normalizer hKn g
  have hkerP : ∀ n : N, ψ (QuotientGroup.mk (n : G)) = 1 ↔ (n : G) ∈ P := by
    intro n
    exact psiN_eq_one_iff (P := P) (N := N) (ψ := ψ) (hPN := hPN) hψ n
  have hπs : ∀ q : Q, π (s q) = q := by
    intro q
    have := congrArg (fun f : Q →* Q => f q) hs
    simpa [MonoidHom.comp_apply] using this
  have hHP : ∀ g : G, ∃ h ∈ H, ∃ p ∈ P, h * p = g := by
    intro g
    let q : Q := π g
    let k : G := s q
    have hkK : k ∈ K := ⟨q, rfl⟩
    have hkπ : π k = q := by simpa [k] using hπs q
    have hnN : g * k⁻¹ ∈ N := by
      rw [← hker]
      change π (g * k⁻¹) = 1
      rw [map_mul, map_inv, hkπ]
      simp [q]
    obtain ⟨v, hv⟩ := hψV.2 (psiN P N ψ ⟨g * k⁻¹, hnN⟩)
    have hvn : ψ (QuotientGroup.mk (v : G)) = ψ (QuotientGroup.mk (g * k⁻¹)) := by
      simpa [psiN] using hv
    have hvinN : (v : G) ∈ N := hVle v.2
    have hpnN : (v : G)⁻¹ * (g * k⁻¹) ∈ N :=
      N.mul_mem (N.inv_mem hvinN) hnN
    have hppsi : ψ (QuotientGroup.mk ((v : G)⁻¹ * (g * k⁻¹))) = 1 := by
      rw [QuotientGroup.mk_mul, map_mul, QuotientGroup.mk_inv, map_inv, hvn]
      simp
    have hpP : (v : G)⁻¹ * (g * k⁻¹) ∈ P :=
      (hkerP ⟨(v : G)⁻¹ * (g * k⁻¹), hpnN⟩).mp hppsi
    have hp'P : k⁻¹ * ((v : G)⁻¹ * (g * k⁻¹)) * k ∈ P := by
      have hconj := Subgroup.Normal.conj_mem (H := P) (inferInstance : P.Normal)
        ((v : G)⁻¹ * (g * k⁻¹)) hpP k⁻¹
      simpa using hconj
    refine ⟨(v : G) * k, ?_, k⁻¹ * ((v : G)⁻¹ * (g * k⁻¹)) * k, hp'P, ?_⟩
    · exact (hHmem _).mpr ⟨v, v.2, k, hkK, rfl⟩
    · group
  have hbot : H ⊓ P = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxH : x ∈ H := hx.1
    have hxP : x ∈ P := hx.2
    obtain ⟨a, ha, b, hbK, rfl⟩ := (hHmem x).mp hxH
    obtain ⟨q, rfl⟩ := hbK
    have haN : a ∈ N := hVle ha
    have hxN : a * s q ∈ N := hPN hxP
    have hsqN : s q ∈ N := by
      have h1 : a⁻¹ * (a * s q) ∈ N := N.mul_mem (N.inv_mem haN) hxN
      simpa [mul_assoc] using h1
    have hπsq0 : π (s q) = 1 := by
      have : s q ∈ π.ker := by rwa [hker]
      exact this
    have hq1 : q = 1 := by
      rw [← hπs q, hπsq0]
    subst hq1
    have haP : a ∈ P := by
      simpa using hxP
    have haVP : a ∈ V ⊓ P := ⟨ha, haP⟩
    rw [hVP] at haVP
    have ha1 : a = 1 := by simpa using haVP
    rw [Subgroup.mem_bot]
    simp [ha1]
  have hHPz : H ⊓ P ≤ zcenter P := by
    rw [hbot]
    exact bot_le
  exact (six_six P).mpr ⟨H, hHP, hHPz⟩

end SixSeven



/-! ## Theorem 6.11: the binary-code dictionary for `A₁ⁿ` -/

section A1Code

/-- The binary space `𝔽₂ⁿ`. -/
abbrev F2 (n : ℕ) := Fin n → ZMod 2

/-- Hamming weight. -/
def wt {n : ℕ} (x : F2 n) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

/-- Size of the intersection of the supports of `x` and `y`. -/
def iwt {n : ℕ} (x y : F2 n) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0 ∧ y i ≠ 0)).card

lemma card_filter_univ {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ i, if p i then (1 : ℕ) else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

lemma wt_eq_zero_iff {n : ℕ} (x : F2 n) : wt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    by_contra hi
    have hmem : i ∈ Finset.univ.filter (fun i => x i ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hpos : 0 < (Finset.univ.filter (fun i => x i ≠ 0)).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    have h0 : (Finset.univ.filter (fun i => x i ≠ 0)).card = 0 := by
      simpa [wt] using h
    omega
  · intro hx
    subst hx
    simp [wt]

/-- Weight identity: `wt(x+y) + 2·|supp x ∩ supp y| = wt x + wt y`. -/
lemma wt_add {n : ℕ} (x y : F2 n) :
    wt (x + y) + 2 * iwt x y = wt x + wt y := by
  have hterm : ∀ i : Fin n,
      (if (x + y) i ≠ 0 then (1 : ℕ) else 0) +
          2 * (if x i ≠ 0 ∧ y i ≠ 0 then 1 else 0) =
        (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0) := by
    intro i
    have hdec : ∀ a b : ZMod 2,
        (if a + b ≠ 0 then (1 : ℕ) else 0) +
            2 * (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) =
          (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by decide
    exact hdec (x i) (y i)
  have hw : wt (x + y) = ∑ i : Fin n, (if (x + y) i ≠ 0 then (1 : ℕ) else 0) := by
    rw [wt, card_filter_univ]
  have hxw : wt x = ∑ i : Fin n, (if x i ≠ 0 then (1 : ℕ) else 0) := by
    rw [wt, card_filter_univ]
  have hyw : wt y = ∑ i : Fin n, (if y i ≠ 0 then (1 : ℕ) else 0) := by
    rw [wt, card_filter_univ]
  have hiw : iwt x y = ∑ i : Fin n,
      (if x i ≠ 0 ∧ y i ≠ 0 then (1 : ℕ) else 0) := by
    rw [iwt, card_filter_univ]
  calc wt (x + y) + 2 * iwt x y
      = (∑ i : Fin n, (if (x + y) i ≠ 0 then (1 : ℕ) else 0)) +
          ∑ i : Fin n, 2 * (if x i ≠ 0 ∧ y i ≠ 0 then 1 else 0) := by
        rw [hw, hiw, Finset.mul_sum]
    _ = ∑ i : Fin n, ((if (x + y) i ≠ 0 then (1 : ℕ) else 0) +
          2 * (if x i ≠ 0 ∧ y i ≠ 0 then 1 else 0)) := by
        rw [← Finset.sum_add_distrib]
    _ = ∑ i : Fin n, ((if x i ≠ 0 then (1 : ℕ) else 0) +
          (if y i ≠ 0 then (1 : ℕ) else 0)) := by
        exact Finset.sum_congr rfl (fun i _ => hterm i)
    _ = wt x + wt y := by
        rw [hxw, hyw, Finset.sum_add_distrib]

/-- A binary code `H ≤ 𝔽₂ⁿ` is doubly even if all weights are divisible by 4. -/
def DoublyEven {n : ℕ} (H : AddSubgroup (F2 n)) : Prop :=
  ∀ x ∈ H, 4 ∣ wt x

/-- Self-orthogonality of `H` (all pairwise intersection weights even). -/
def SelfOrthogonal {n : ℕ} (H : AddSubgroup (F2 n)) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, 2 ∣ iwt x y

/-- Polarisation: every doubly-even binary code is self-orthogonal. -/
theorem doublyEven_selfOrthogonal {n : ℕ} {H : AddSubgroup (F2 n)}
    (h4 : DoublyEven H) : SelfOrthogonal H := by
  intro x hx y hy
  have hxy : x + y ∈ H := H.add_mem hx hy
  have h := wt_add x y
  obtain ⟨a, ha⟩ := h4 x hx
  obtain ⟨b, hb⟩ := h4 y hy
  obtain ⟨c, hc⟩ := h4 (x + y) hxy
  refine ⟨a + b - c, ?_⟩
  omega

/-- For a doubly-even code, "no weight-4 word" is equivalent to minimum weight
at least 8 (on nonzero words). -/
theorem no_weight4_iff_min_weight {n : ℕ} {H : AddSubgroup (F2 n)}
    (h4 : DoublyEven H) :
    (∀ x ∈ H, wt x ≠ 4) ↔ (∀ x ∈ H, x ≠ 0 → 8 ≤ wt x) := by
  constructor
  · intro hno x hx hx0
    have hx0' : wt x ≠ 0 := by
      intro h0
      exact hx0 ((wt_eq_zero_iff x).mp h0)
    obtain ⟨a, ha⟩ := h4 x hx
    have ha0 : a ≠ 0 := by
      intro ha0
      apply hx0'
      omega
    have hne4 : wt x ≠ 4 := hno x hx
    omega
  · intro hmin x hx h4x
    by_cases hx0 : x = 0
    · subst hx0
      simp [wt] at h4x
    · have := hmin x hx hx0
      omega

end A1Code

end Paper2P2H

/-! ## Axiom audit -/

#print axioms Paper2P2H.six_six
#print axioms Paper2P2H.six_six_centerless
#print axioms Paper2P2H.six_seven
#print axioms Paper2P2H.six_eight_one_lift_implies_split
#print axioms Paper2P2H.six_eight_one_split_implies_lift_of_normalized
#print axioms Paper2P2H.doublyEven_selfOrthogonal
#print axioms Paper2P2H.no_weight4_iff_min_weight
