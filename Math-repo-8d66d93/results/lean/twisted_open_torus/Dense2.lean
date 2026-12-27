import Dense

set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

def H0 (P : PellData) : ℝ := zeta6 * P.W

lemma H0_pos (P : PellData) : 0 < H0 P := by
  unfold H0
  exact mul_pos zeta6_pos P.W_pos

def Ueta (P : PellData) (η : ℝ) : Set Torus :=
  {θ | H0 P - η ≤ Filter.limsup (fun K : ℕ => B P K θ) atTop}

def Leta (P : PellData) (η : ℝ) : Set Torus :=
  {θ | Filter.liminf (fun K : ℕ => B P K θ) atTop ≤ η}

def DivSet (P : PellData) : Set Torus :=
  {θ | H0 P ≤ Filter.limsup (fun K : ℕ => B P K θ) atTop ∧
    Filter.liminf (fun K : ℕ => B P K θ) atTop ≤ 0}

lemma boundedUnder_B (P : PellData) (θ : Torus) :
    atTop.IsBoundedUnder (· ≤ ·) (fun K : ℕ => B P K θ) :=
  isBoundedUnder_of_eventually_le
    (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).2)

lemma coboundedUnder_B (P : PellData) (θ : Torus) :
    atTop.IsCoboundedUnder (· ≤ ·) (fun K : ℕ => B P K θ) :=
  isCoboundedUnder_le_of_eventually_le atTop
    (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).1)

lemma isGδ_le_limsup_B (P : PellData) (a : ℝ) :
    IsGδ {θ : Torus | a ≤ Filter.limsup (fun K : ℕ => B P K θ) atTop} := by
  classical
  have heq : {θ : Torus | a ≤ Filter.limsup (fun K : ℕ => B P K θ) atTop} =
      ⋂ n : ℕ, ⋂ N : ℕ, ⋃ K : ℕ, ⋃ (_ : N ≤ K),
        {θ : Torus | a - 1 / ((n : ℝ) + 1) < B P K θ} := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hθ n N
      by_contra hcon
      push_neg at hcon
      have hle : Filter.limsup (fun K : ℕ => B P K θ) atTop ≤
          a - 1 / ((n : ℝ) + 1) := by
        rw [Filter.limsup_le_iff (coboundedUnder_B P θ) (boundedUnder_B P θ)]
        intro y hy
        filter_upwards [Filter.eventually_ge_atTop N] with K hK
        exact lt_of_le_of_lt (hcon K hK) hy
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro h
      rw [Filter.le_limsup_iff (coboundedUnder_B P θ) (boundedUnder_B P θ)]
      intro y hy
      have hy' : 0 < a - y := by linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy'
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨K, hKN, hK⟩ := h n N
      refine ⟨K, hKN, ?_⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  refine IsGδ.iInter (fun n => ?_)
  refine IsGδ.iInter_of_isOpen (fun N => ?_)
  exact isOpen_iUnion (fun K => isOpen_iUnion (fun _ => isOpen_lt continuous_const (continuous_B P K)))

lemma isGδ_liminf_le_B (P : PellData) (b : ℝ) :
    IsGδ {θ : Torus | Filter.liminf (fun K : ℕ => B P K θ) atTop ≤ b} := by
  classical
  have heq : {θ : Torus | Filter.liminf (fun K : ℕ => B P K θ) atTop ≤ b} =
      ⋂ n : ℕ, ⋂ N : ℕ, ⋃ K : ℕ, ⋃ (_ : N ≤ K),
        {θ : Torus | B P K θ < b + 1 / ((n : ℝ) + 1)} := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hθ n N
      by_contra hcon
      push_neg at hcon
      have hbdd_ge : atTop.IsCoboundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
        isCoboundedUnder_ge_of_eventually_le atTop
          (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).2)
      have hcob_ge : atTop.IsBoundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
        isBoundedUnder_of_eventually_ge
          (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).1)
      have hle : b + 1 / ((n : ℝ) + 1) ≤
          Filter.liminf (fun K : ℕ => B P K θ) atTop := by
        rw [Filter.le_liminf_iff hbdd_ge hcob_ge]
        intro y hy
        filter_upwards [Filter.eventually_ge_atTop N] with K hK
        exact lt_of_lt_of_le hy (hcon K hK)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro h
      by_contra hcon
      push_neg at hcon
      have hδ : 0 < Filter.liminf (fun K : ℕ => B P K θ) atTop - b := by linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      let x : ℝ := b + 1 / ((n : ℝ) + 1)
      have hxlt : x < Filter.liminf (fun K : ℕ => B P K θ) atTop := by
        dsimp [x]; linarith
      obtain ⟨y, hy1, hy2⟩ := exists_between hxlt
      have hbdd_ge : atTop.IsCoboundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
        isCoboundedUnder_ge_of_eventually_le atTop
          (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).2)
      have hcob_ge : atTop.IsBoundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
        isBoundedUnder_of_eventually_ge
          (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).1)
      have hev : ∀ᶠ K : ℕ in atTop, x < B P K θ :=
        (Filter.le_liminf_iff hbdd_ge hcob_ge).mp (le_of_lt hy2) x hy1
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨K, hKN, hK⟩ := h n N
      have hKx : x < B P K θ := hN K hKN
      have hKx' : B P K θ < x := by simpa [x] using hK
      linarith
  rw [heq]
  refine IsGδ.iInter (fun n => ?_)
  refine IsGδ.iInter_of_isOpen (fun N => ?_)
  exact isOpen_iUnion (fun K => isOpen_iUnion (fun _ => isOpen_lt (continuous_B P K) continuous_const))

end T7

end
