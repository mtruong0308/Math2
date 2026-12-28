import Mathlib

open Real Filter MeasureTheory Asymptotics
open scoped Topology Real

namespace FractionalLens

noncomputable section

/-- The exponent `p = d + 1 - s` of the fractional point lens. -/
def pLens (d : ℕ) (s : ℝ) : ℝ := (d : ℝ) + 1 - s

/-- The exponent `q = p + 1 = d + 2 - s`. -/
def qLens (d : ℕ) (s : ℝ) : ℝ := pLens d s + 1

@[simp] lemma qLens_eq (d : ℕ) (s : ℝ) : qLens d s = pLens d s + 1 := rfl

/-- Unsigned magnification of the positive-parity image at radius `y > 1`. -/
def muPlus (d : ℕ) (s : ℝ) (y : ℝ) : ℝ :=
  1 / ((1 + pLens d s * y ^ (-qLens d s)) * (1 - y ^ (-qLens d s)) ^ (d - 1))

/-- Unsigned magnification of the negative-parity image at radius `0 < x < 1`. -/
def muMinus (d : ℕ) (s : ℝ) (x : ℝ) : ℝ :=
  1 / ((1 + pLens d s * x ^ (-qLens d s)) * (x ^ (-qLens d s) - 1) ^ (d - 1))

/-! ### Existence and uniqueness of the lens roots -/

lemma plus_root_unique {p y z : ℝ} (hp : 0 < p) (hy : 1 < y) (hz : 1 < z)
    (hyz : y - y ^ (-p) = z - z ^ (-p)) : y = z := by
  rcases lt_trichotomy y z with hlt | heq | hgt
  · exfalso
    have hneg : z ^ (-p) < y ^ (-p) :=
      Real.rpow_lt_rpow_of_neg (by linarith) hlt (by linarith)
    linarith
  · exact heq
  · exfalso
    have hneg : y ^ (-p) < z ^ (-p) :=
      Real.rpow_lt_rpow_of_neg (by linarith) hgt (by linarith)
    linarith

lemma minus_root_unique {p x y : ℝ} (hp : 0 < p) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (hxy : x ^ (-p) - x = y ^ (-p) - y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exfalso
    have hdec : y ^ (-p) < x ^ (-p) :=
      Real.rpow_lt_rpow_of_neg hx0 hlt (by linarith)
    linarith
  · exact heq
  · exfalso
    have hdec : x ^ (-p) < y ^ (-p) :=
      Real.rpow_lt_rpow_of_neg hy0 hgt (by linarith)
    linarith

lemma plus_root_exists {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    ∃ y : ℝ, 1 < y ∧ y - y ^ (-p) = R := by
  let f : ℝ → ℝ := fun y => y - y ^ (-p)
  have hcont : ContinuousOn f (Set.Ici (1 : ℝ)) := by
    refine continuousOn_id.sub ?_
    exact continuousOn_id.rpow_const (fun y hy => Or.inl (by
      simp only [id_eq]
      have := Set.mem_Ici.mp hy
      linarith))
  have hderiv : ∀ x ∈ Set.Ioi (1 : ℝ), deriv f x = 1 + p * x ^ (-p - 1) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      have := Set.mem_Ioi.mp hx
      linarith
    have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun y : ℝ => y ^ (-p)) (-p * x ^ (-p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0)
    have h3 : HasDerivAt f (1 - (-p * x ^ (-p - 1))) x := h1.sub h2
    have heq : (1 : ℝ) - (-p * x ^ (-p - 1)) = 1 + p * x ^ (-p - 1) := by ring
    rw [← heq]
    exact h3.deriv
  have hstrict : StrictMonoOn f (Set.Ici (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (1 : ℝ)) hcont ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [hderiv x hx]
    have hxpos : (0 : ℝ) < x := by
      have := Set.mem_Ioi.mp hx
      linarith
    have hpos : 0 < p * x ^ (-p - 1) := mul_pos hp (Real.rpow_pos_of_pos hxpos _)
    linarith
  have htop : Tendsto f atTop atTop := by
    have hle : (fun y : ℝ => y - 1) ≤ᶠ[atTop] f := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      have hypos : 0 < y := by linarith
      have hy1 : (1 : ℝ) ≤ y ^ p := by
        have h := Real.rpow_le_rpow (x := (1 : ℝ)) (y := y) (z := p) zero_le_one hy hp.le
        simpa using h
      have hneg : y ^ (-p) ≤ 1 := by
        rw [Real.rpow_neg (le_of_lt hypos)]
        exact inv_le_one_of_one_le₀ hy1
      have : f y = y - y ^ (-p) := rfl
      rw [this]
      linarith
    have hid : Tendsto (fun y : ℝ => y - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) (tendsto_id (α := ℝ))
    exact tendsto_atTop_mono' atTop hle hid
  have hf1 : f 1 = 0 := by
    simp [f]
  have himage : f '' Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := by
    have h := ContinuousOn.image_Ioi_of_strictMonoOn hcont hstrict htop
    simpa [hf1] using h
  have hRmem : R ∈ f '' Set.Ioi (1 : ℝ) := by
    rw [himage]
    exact hR
  obtain ⟨y, hy, hfy⟩ := hRmem
  exact ⟨y, hy, by simpa [f] using hfy⟩

lemma minus_root_exists {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ x ^ (-p) - x = R := by
  let g : ℝ → ℝ := fun x => x ^ (-p) - x
  have hcont0 : ContinuousOn g (Set.Ioi (0 : ℝ)) := by
    refine (continuousOn_id.rpow_const (fun x hx => Or.inl (by
      simp only [id_eq]
      exact ne_of_gt (Set.mem_Ioi.mp hx)))).sub continuousOn_id
  let δ : ℝ := (R + 1) ^ (-(1 / p))
  have hδpos : 0 < δ := Real.rpow_pos_of_pos (by linarith) _
  have hpne : p ≠ 0 := ne_of_gt hp
  have hδpow : δ ^ (-p) = R + 1 := by
    have hbase : 0 < R + 1 := by linarith
    have h1 : (-(1 / p)) * (-p) = 1 := by field_simp
    calc δ ^ (-p) = ((R + 1) ^ (-(1 / p))) ^ (-p) := rfl
      _ = (R + 1) ^ ((-(1 / p)) * (-p)) := by
          rw [Real.rpow_mul (le_of_lt hbase)]
      _ = (R + 1) ^ (1 : ℝ) := by rw [h1]
      _ = R + 1 := Real.rpow_one _
  have hδlt1 : δ < 1 := by
    have hbase : (1 : ℝ) < R + 1 := by linarith
    have hexp : (0 : ℝ) < 1 / p := one_div_pos.mpr hp
    have h1 : (1 : ℝ) ^ (1 / p) < (R + 1) ^ (1 / p) :=
      Real.rpow_lt_rpow zero_le_one hbase hexp
    have h2 : (1 : ℝ) ^ (1 / p) = 1 := Real.one_rpow _
    have h3 : δ = ((R + 1) ^ (1 / p))⁻¹ := by
      simp only [δ, Real.rpow_neg (le_of_lt (by linarith : (0:ℝ) < R+1))]
    rw [h3]
    exact inv_lt_one_of_one_lt₀ (by simpa [h2] using h1)
  have hδcont : ContinuousOn g (Set.Icc δ 1) := by
    refine hcont0.mono ?_
    intro x hx
    exact lt_of_lt_of_le hδpos hx.1
  have hg1 : g 1 = 0 := by simp [g]
  have hgδ : R < g δ := by
    have : g δ = δ ^ (-p) - δ := rfl
    rw [this, hδpow]
    linarith
  have hRmem : R ∈ Set.Ioo (g 1) (g δ) := by
    rw [hg1]
    exact ⟨hR, hgδ⟩
  have him : R ∈ g '' Set.Ioo δ 1 :=
    intermediate_value_Ioo' (by linarith : δ ≤ 1) hδcont hRmem
  obtain ⟨x, hx, hgx⟩ := him
  refine ⟨x, lt_trans hδpos hx.1, hx.2, ?_⟩
  simpa [g] using hgx

/-- The positive-parity lens root `Y(R) ∈ (1,∞)`, defined for `p > 0`, `R > 0`. -/
noncomputable def Yroot (p R : ℝ) : ℝ :=
  if h : 0 < p ∧ 0 < R then Classical.choose (plus_root_exists h.1 h.2) else 1

/-- The negative-parity lens root `X(R) ∈ (0,1)`, defined for `p > 0`, `R > 0`. -/
noncomputable def Xroot (p R : ℝ) : ℝ :=
  if h : 0 < p ∧ 0 < R then Classical.choose (minus_root_exists h.1 h.2) else 1

lemma Yroot_spec {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    1 < Yroot p R ∧ Yroot p R - (Yroot p R) ^ (-p) = R := by
  unfold Yroot
  rw [dif_pos ⟨hp, hR⟩]
  exact Classical.choose_spec (plus_root_exists hp hR)

lemma Xroot_spec {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    0 < Xroot p R ∧ Xroot p R < 1 ∧ (Xroot p R) ^ (-p) - Xroot p R = R := by
  unfold Xroot
  rw [dif_pos ⟨hp, hR⟩]
  exact Classical.choose_spec (minus_root_exists hp hR)

lemma Yroot_eq_iff {p R y : ℝ} (hp : 0 < p) (hR : 0 < R) (hy : 1 < y) :
    Yroot p R = y ↔ y - y ^ (-p) = R := by
  constructor
  · intro h
    rw [← h]
    exact (Yroot_spec hp hR).2
  · intro h
    have hY := Yroot_spec hp hR
    exact plus_root_unique hp hY.1 hy (by rw [hY.2, h])

lemma Xroot_eq_iff {p R x : ℝ} (hp : 0 < p) (hR : 0 < R) (hx0 : 0 < x) (hx1 : x < 1) :
    Xroot p R = x ↔ x ^ (-p) - x = R := by
  constructor
  · intro h
    rw [← h]
    exact (Xroot_spec hp hR).2.2
  · intro h
    have hX := Xroot_spec hp hR
    exact minus_root_unique hp hX.1 hX.2.1 hx0 hx1 (by rw [hX.2.2, h])

/-! ### Basic root bounds -/

lemma Yroot_gt_R {p R : ℝ} (hp : 0 < p) (hR : 0 < R) : R < Yroot p R := by
  have hY := Yroot_spec hp hR
  have hpos : 0 < (Yroot p R) ^ (-p) := Real.rpow_pos_of_pos (by linarith [hY.1]) _
  linarith [hY.2]

lemma Yroot_lt_R_add {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    Yroot p R < R + R ^ (-p) := by
  have hY := Yroot_spec hp hR
  have hYR : R < Yroot p R := Yroot_gt_R hp hR
  have hdec : (Yroot p R) ^ (-p) < R ^ (-p) :=
    Real.rpow_lt_rpow_of_neg hR hYR (by linarith)
  linarith [hY.2]

lemma Yroot_lt_two_R {p R : ℝ} (hp : 0 < p) (hR : 0 < R) (hp1 : 1 ≤ p) (hR1 : 1 ≤ R) :
    Yroot p R < 2 * R := by
  have h := Yroot_lt_R_add hp hR
  have hpow : R ^ (-p) ≤ 1 := by
    have hle : (1 : ℝ) ≤ R ^ p := by
      have := Real.rpow_le_rpow (x := (1 : ℝ)) (y := R) (z := p) zero_le_one hR1 (le_trans zero_le_one hp1)
      simpa using this
    rw [Real.rpow_neg (le_of_lt hR)]
    exact inv_le_one_of_one_le₀ hle
  linarith

lemma Xroot_pos {p R : ℝ} (hp : 0 < p) (hR : 0 < R) : 0 < Xroot p R :=
  (Xroot_spec hp hR).1

lemma Xroot_lt_one {p R : ℝ} (hp : 0 < p) (hR : 0 < R) : Xroot p R < 1 :=
  (Xroot_spec hp hR).2.1

lemma Xroot_lt_inv_rpow {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    Xroot p R < R ^ (-(1 / p)) := by
  have hX := Xroot_spec hp hR
  have hxpos : 0 < Xroot p R := hX.1
  have hXp : R < (Xroot p R) ^ (-p) := by
    have : (Xroot p R) ^ (-p) - Xroot p R = R := hX.2.2
    linarith [hX.1]
  have hexp : -(1 / p) < 0 := by
    have : (0:ℝ) < 1 / p := one_div_pos.mpr hp
    linarith
  have h1 : ((Xroot p R) ^ (-p)) ^ (-(1 / p)) < R ^ (-(1 / p)) :=
    Real.rpow_lt_rpow_of_neg hR hXp hexp
  have h2 : ((Xroot p R) ^ (-p)) ^ (-(1 / p)) = Xroot p R := by
    have hmul : (-p) * (-(1 / p)) = 1 := by field_simp
    rw [← Real.rpow_mul (le_of_lt hxpos)]
    rw [hmul, Real.rpow_one]
  rwa [h2] at h1

lemma Xroot_gt_inv_rpow {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    (R + 1) ^ (-(1 / p)) < Xroot p R := by
  have hX := Xroot_spec hp hR
  have hxpos : 0 < Xroot p R := hX.1
  have hXp : (Xroot p R) ^ (-p) < R + 1 := by
    have : (Xroot p R) ^ (-p) - Xroot p R = R := hX.2.2
    linarith
  have hexp : -(1 / p) < 0 := by
    have : (0:ℝ) < 1 / p := one_div_pos.mpr hp
    linarith
  have h2 : ((R + 1)) ^ (-(1 / p)) < ((Xroot p R) ^ (-p)) ^ (-(1 / p)) :=
    Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hxpos _) hXp hexp
  have h3 : ((Xroot p R) ^ (-p)) ^ (-(1 / p)) = Xroot p R := by
    have hmul : (-p) * (-(1 / p)) = 1 := by field_simp
    rw [← Real.rpow_mul (le_of_lt hxpos)]
    rw [hmul, Real.rpow_one]
  rwa [h3] at h2

lemma Xroot_gt_two_inv_rpow {p R : ℝ} (hp : 0 < p) (hR : 0 < R) (hR1 : 1 ≤ R) :
    2 ^ (-(1 / p)) * R ^ (-(1 / p)) < Xroot p R := by
  have h := Xroot_gt_inv_rpow hp hR
  have hexp : -(1 / p) < 0 := by
    have : (0:ℝ) < 1 / p := one_div_pos.mpr hp
    linarith
  have hRadd : R + 1 ≤ 2 * R := by linarith
  have hpow : (2 * R) ^ (-(1 / p)) ≤ (R + 1) ^ (-(1 / p)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith : (0:ℝ) < R + 1) hRadd (le_of_lt hexp)
  have hmul : (2 * R) ^ (-(1 / p)) = 2 ^ (-(1 / p)) * R ^ (-(1 / p)) := by
    rw [Real.mul_rpow (by norm_num) (le_of_lt hR)]
  rw [hmul] at hpow
  linarith

end
end FractionalLens

namespace FractionalLens

noncomputable section

def muPlusP (d : ℕ) (p : ℝ) (y : ℝ) : ℝ :=
  1 / ((1 + p * y ^ (-(p + 1))) * (1 - y ^ (-(p + 1))) ^ (d - 1))

def muMinusP (d : ℕ) (p : ℝ) (x : ℝ) : ℝ :=
  1 / ((1 + p * x ^ (-(p + 1))) * (x ^ (-(p + 1)) - 1) ^ (d - 1))

@[simp] lemma muPlus_eq_P (d : ℕ) (s : ℝ) (y : ℝ) :
    muPlus d s y = muPlusP d (pLens d s) y := rfl

@[simp] lemma muMinus_eq_P (d : ℕ) (s : ℝ) (x : ℝ) :
    muMinus d s x = muMinusP d (pLens d s) x := rfl

/-- Total unsigned magnification `mu_tot = mu_+ + |mu_-|` as a function of `u > 0`. -/
def muTot (d : ℕ) (s : ℝ) (u : ℝ) : ℝ :=
  muPlusP d (pLens d s) (Yroot (pLens d s) u) +
    muMinusP d (pLens d s) (Xroot (pLens d s) u)

/-! ### Elementary properties of the branch maps -/

lemma lensPlus_pos {p y : ℝ} (hp : 0 < p) (hy : 1 < y) :
    0 < y - y ^ (-p) := by
  have h1 : y ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hy (by linarith)
  linarith

lemma lensMinus_pos {p x : ℝ} (hp : 0 < p) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < x ^ (-p) - x := by
  have h1 : (1 : ℝ) < x ^ (-p) := by
    have h := Real.rpow_lt_rpow_of_neg hx0 hx1 (by linarith : -p < 0)
    simpa using h
  linarith

lemma lensPlus_factor {p y : ℝ} (hy : 0 < y) :
    y - y ^ (-p) = y * (1 - y ^ (-(p + 1))) := by
  have h := Real.rpow_add hy 1 (-(p + 1))
  have h2 : (1 : ℝ) + (-(p + 1)) = -p := by ring
  rw [h2, Real.rpow_one] at h
  rw [h]
  ring

lemma lensMinus_factor {p x : ℝ} (hx : 0 < x) :
    x ^ (-p) - x = x * (x ^ (-(p + 1)) - 1) := by
  have h := Real.rpow_add hx 1 (-(p + 1))
  have h2 : (1 : ℝ) + (-(p + 1)) = -p := by ring
  rw [h2, Real.rpow_one] at h
  rw [h]
  ring

lemma hasDerivAt_lensPlus (p : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => y - y ^ (-p)) (1 + p * y ^ (-(p + 1))) y := by
  have h1 : HasDerivAt (fun y : ℝ => y) 1 y := hasDerivAt_id y
  have h2 : HasDerivAt (fun y : ℝ => y ^ (-p)) (-p * y ^ (-p - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))
  have hexp : -p - 1 = -(p + 1) := by ring
  rw [hexp] at h2
  have h3 := h1.sub h2
  have hder : (1 : ℝ) - (-p * y ^ (-(p + 1))) = 1 + p * y ^ (-(p + 1)) := by ring
  rwa [hder] at h3

lemma hasDerivAt_lensMinus (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => x ^ (-p) - x) (-(1 + p * x ^ (-(p + 1)))) x := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-p)) (-p * x ^ (-p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have h2 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
  have hexp : -p - 1 = -(p + 1) := by ring
  rw [hexp] at h1
  have h3 := h1.sub h2
  have hder : (-p * x ^ (-(p + 1))) - 1 = -(1 + p * x ^ (-(p + 1))) := by ring
  rwa [hder] at h3

lemma lensPlus_strictMonoOn {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun y : ℝ => y - y ^ (-p)) (Set.Ioi (1 : ℝ)) := by
  have hcont : ContinuousOn (fun y : ℝ => y - y ^ (-p)) (Set.Ioi (1 : ℝ)) := by
    refine continuousOn_id.sub ?_
    exact continuousOn_id.rpow_const (fun y hy => Or.inl (by
      simp only [id_eq]
      linarith [Set.mem_Ioi.mp hy]))
  refine strictMonoOn_of_deriv_pos (convex_Ioi (1 : ℝ)) hcont ?_
  intro x hx
  rw [interior_Ioi] at hx
  have hderiv := (hasDerivAt_lensPlus p (by linarith [Set.mem_Ioi.mp hx] : (0:ℝ) < x)).deriv
  rw [hderiv]
  have hpos : 0 < p * x ^ (-(p + 1)) := mul_pos hp (Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp hx]) _)
  linarith

lemma lensMinus_strictAntiOn {p : ℝ} (hp : 0 < p) :
    StrictAntiOn (fun x : ℝ => x ^ (-p) - x) (Set.Ioo (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-p) - x) (Set.Ioo (0 : ℝ) 1) := by
    refine (continuousOn_id.rpow_const (fun x hx => Or.inl (by
      simp only [id_eq]
      exact ne_of_gt (Set.mem_Ioo.mp hx).1))).sub continuousOn_id
  refine strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) 1) hcont ?_
  intro x hx
  rw [interior_Ioo] at hx
  have hderiv := (hasDerivAt_lensMinus p (Set.mem_Ioo.mp hx).1).deriv
  rw [hderiv]
  have hpos : 0 < p * x ^ (-(p + 1)) := mul_pos hp (Real.rpow_pos_of_pos (Set.mem_Ioo.mp hx).1 _)
  linarith

lemma lensPlus_image_Ioi {p : ℝ} (hp : 0 < p) :
    (fun y : ℝ => y - y ^ (-p)) '' Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact lensPlus_pos hp (Set.mem_Ioi.mp hy)
  · intro hu
    obtain ⟨y, hy, hfy⟩ := plus_root_exists hp (Set.mem_Ioi.mp hu)
    exact ⟨y, hy, hfy⟩

lemma lensMinus_image_Ioo {p : ℝ} (hp : 0 < p) :
    (fun x : ℝ => x ^ (-p) - x) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact lensMinus_pos hp (Set.mem_Ioo.mp hx).1 (Set.mem_Ioo.mp hx).2
  · intro hu
    obtain ⟨x, hx0, hx1, hgx⟩ := minus_root_exists hp (Set.mem_Ioi.mp hu)
    exact ⟨x, Set.mem_Ioo.mpr ⟨hx0, hx1⟩, hgx⟩

lemma abs_deriv_lensPlus {p y : ℝ} (hp : 0 < p) (hy : 1 < y) :
    |1 + p * y ^ (-(p + 1))| = 1 + p * y ^ (-(p + 1)) := by
  apply abs_of_pos
  have hpos : 0 < p * y ^ (-(p + 1)) := mul_pos hp (Real.rpow_pos_of_pos (by linarith) _)
  linarith

lemma abs_deriv_lensMinus {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    |-(1 + p * x ^ (-(p + 1)))| = 1 + p * x ^ (-(p + 1)) := by
  rw [abs_neg]
  apply abs_of_pos
  have hpos : 0 < p * x ^ (-(p + 1)) := mul_pos hp (Real.rpow_pos_of_pos hx _)
  linarith

lemma lensPlus_mu_cancel (d : ℕ) {p y : ℝ} (hp : 0 < p) (hy : 1 < y) :
    (1 + p * y ^ (-(p + 1))) * muPlusP d p y *
      (y - y ^ (-p)) ^ (d - 1) = y ^ (d - 1) := by
  have hypos : 0 < y := by linarith
  have hq : 0 < p + 1 := by linarith
  have hB : 0 < 1 - y ^ (-(p + 1)) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg hy (by linarith : -(p + 1) < 0)
    linarith
  have hA : 0 < 1 + p * y ^ (-(p + 1)) := by
    have := mul_pos hp (Real.rpow_pos_of_pos hypos (-(p + 1)))
    linarith
  rw [lensPlus_factor hypos, mul_pow]
  simp only [muPlusP]
  have hBn : (1 - y ^ (-(p + 1))) ^ (d - 1) ≠ 0 := ne_of_gt (pow_pos hB _)
  have hAn : (1 + p * y ^ (-(p + 1))) ≠ 0 := ne_of_gt hA
  field_simp [hAn, hBn]

lemma lensMinus_mu_cancel (d : ℕ) {p x : ℝ} (hp : 0 < p) (hx0 : 0 < x) (hx1 : x < 1) :
    (1 + p * x ^ (-(p + 1))) * muMinusP d p x *
      (x ^ (-p) - x) ^ (d - 1) = x ^ (d - 1) := by
  have hB : 0 < x ^ (-(p + 1)) - 1 := by
    have h1 : (1 : ℝ) < x ^ (-(p + 1)) := by
      have h := Real.rpow_lt_rpow_of_neg hx0 hx1 (by linarith : -(p + 1) < 0)
      simpa using h
    linarith
  have hA : 0 < 1 + p * x ^ (-(p + 1)) := by
    have := mul_pos hp (Real.rpow_pos_of_pos hx0 (-(p + 1)))
    linarith
  rw [lensMinus_factor hx0, mul_pow]
  simp only [muMinusP]
  have hBn : (x ^ (-(p + 1)) - 1) ^ (d - 1) ≠ 0 := ne_of_gt (pow_pos hB _)
  have hAn : (1 + p * x ^ (-(p + 1))) ≠ 0 := ne_of_gt hA
  field_simp [hAn, hBn]

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma plus_integrand_eq (d : ℕ) {p : ℝ} (hp : 0 < p) (I : ℝ → ℝ) {y : ℝ} (hy : 1 < y) :
    |1 + p * y ^ (-(p + 1))| •
      (I (y - y ^ (-p)) * muPlusP d p (Yroot p (y - y ^ (-p))) * (y - y ^ (-p)) ^ (d - 1))
    = I (y - y ^ (-p)) * y ^ (d - 1) := by
  have hfypos : 0 < y - y ^ (-p) := lensPlus_pos hp hy
  have hYeq : Yroot p (y - y ^ (-p)) = y := (Yroot_eq_iff hp hfypos hy).2 rfl
  rw [abs_deriv_lensPlus hp hy, hYeq, smul_eq_mul]
  calc (1 + p * y ^ (-(p + 1))) *
        (I (y - y ^ (-p)) * muPlusP d p y * (y - y ^ (-p)) ^ (d - 1))
      = I (y - y ^ (-p)) *
          ((1 + p * y ^ (-(p + 1))) * muPlusP d p y * (y - y ^ (-p)) ^ (d - 1)) := by ring
    _ = I (y - y ^ (-p)) * y ^ (d - 1) := by rw [lensPlus_mu_cancel d hp hy]

lemma minus_integrand_eq (d : ℕ) {p : ℝ} (hp : 0 < p) (I : ℝ → ℝ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    |-(1 + p * x ^ (-(p + 1)))| •
      (I (x ^ (-p) - x) * muMinusP d p (Xroot p (x ^ (-p) - x)) * (x ^ (-p) - x) ^ (d - 1))
    = I (x ^ (-p) - x) * x ^ (d - 1) := by
  have hgxpos : 0 < x ^ (-p) - x := lensMinus_pos hp hx0 hx1
  have hXeq : Xroot p (x ^ (-p) - x) = x := (Xroot_eq_iff hp hgxpos hx0 hx1).2 rfl
  rw [abs_deriv_lensMinus hp hx0, hXeq, smul_eq_mul]
  calc (1 + p * x ^ (-(p + 1))) *
        (I (x ^ (-p) - x) * muMinusP d p x * (x ^ (-p) - x) ^ (d - 1))
      = I (x ^ (-p) - x) *
          ((1 + p * x ^ (-(p + 1))) * muMinusP d p x * (x ^ (-p) - x) ^ (d - 1)) := by ring
    _ = I (x ^ (-p) - x) * x ^ (d - 1) := by rw [lensMinus_mu_cancel d hp hx0 hx1]

lemma integral_plus_branch (d : ℕ) {p : ℝ} (hp : 0 < p) (I : ℝ → ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), I u * muPlusP d p (Yroot p u) * u ^ (d - 1)
      = ∫ y in Set.Ioi (1 : ℝ), I (y - y ^ (-p)) * y ^ (d - 1) := by
  let g : ℝ → ℝ := fun u => I u * muPlusP d p (Yroot p u) * u ^ (d - 1)
  change (∫ u in Set.Ioi (0 : ℝ), g u) = ∫ y in Set.Ioi (1 : ℝ), I (y - y ^ (-p)) * y ^ (d - 1)
  have hchange := integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioi (1 : ℝ)) (f := fun y : ℝ => y - y ^ (-p))
    (f' := fun y : ℝ => 1 + p * y ^ (-(p + 1)))
    measurableSet_Ioi
    (fun y hy => (hasDerivAt_lensPlus p
      (by linarith [Set.mem_Ioi.mp hy] : (0 : ℝ) < y)).hasDerivWithinAt)
    (by
      intro y hy z hz hyz
      exact plus_root_unique hp (Set.mem_Ioi.mp hy) (Set.mem_Ioi.mp hz) hyz)
    g
  rw [lensPlus_image_Ioi hp] at hchange
  rw [hchange]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact plus_integrand_eq d hp I (Set.mem_Ioi.mp hy)

lemma integral_minus_branch (d : ℕ) {p : ℝ} (hp : 0 < p) (I : ℝ → ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), I u * muMinusP d p (Xroot p u) * u ^ (d - 1)
      = ∫ x in Set.Ioo (0 : ℝ) 1, I (x ^ (-p) - x) * x ^ (d - 1) := by
  let g : ℝ → ℝ := fun u => I u * muMinusP d p (Xroot p u) * u ^ (d - 1)
  change (∫ u in Set.Ioi (0 : ℝ), g u) = ∫ x in Set.Ioo (0 : ℝ) 1, I (x ^ (-p) - x) * x ^ (d - 1)
  have hchange := integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) 1) (f := fun x : ℝ => x ^ (-p) - x)
    (f' := fun x : ℝ => -(1 + p * x ^ (-(p + 1))))
    isOpen_Ioo.measurableSet
    (fun x hx => (hasDerivAt_lensMinus p (Set.mem_Ioo.mp hx).1).hasDerivWithinAt)
    (by
      intro x hx y hy hxy
      exact minus_root_unique hp (Set.mem_Ioo.mp hx).1 (Set.mem_Ioo.mp hx).2
        (Set.mem_Ioo.mp hy).1 (Set.mem_Ioo.mp hy).2 hxy)
    g
  rw [lensMinus_image_Ioo hp] at hchange
  rw [hchange]
  apply setIntegral_congr_fun isOpen_Ioo.measurableSet
  intro x hx
  exact minus_integrand_eq d hp I (Set.mem_Ioo.mp hx).1 (Set.mem_Ioo.mp hx).2

lemma integrableOn_plus_branch_iff (d : ℕ) {p : ℝ} (hp : 0 < p) (I : ℝ → ℝ) :
    IntegrableOn (fun u : ℝ => I u * muPlusP d p (Yroot p u) * u ^ (d - 1))
      (Set.Ioi (0 : ℝ)) ↔
    IntegrableOn (fun y : ℝ => I (y - y ^ (-p)) * y ^ (d - 1)) (Set.Ioi (1 : ℝ)) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Set.Ioi (1 : ℝ)) (f := fun y : ℝ => y - y ^ (-p))
    (f' := fun y : ℝ => 1 + p * y ^ (-(p + 1)))
    measurableSet_Ioi
    (fun y hy => (hasDerivAt_lensPlus p
      (by linarith [Set.mem_Ioi.mp hy] : (0 : ℝ) < y)).hasDerivWithinAt)
    (by
      intro y hy z hz hyz
      exact plus_root_unique hp (Set.mem_Ioi.mp hy) (Set.mem_Ioi.mp hz) hyz)
    (fun u : ℝ => I u * muPlusP d p (Yroot p u) * u ^ (d - 1))
  rw [lensPlus_image_Ioi hp] at h
  rw [h]
  constructor
  · intro h1
    exact h1.congr_fun (fun y hy => plus_integrand_eq d hp I (Set.mem_Ioi.mp hy))
      measurableSet_Ioi
  · intro h2
    exact h2.congr_fun (fun y hy => (plus_integrand_eq d hp I (Set.mem_Ioi.mp hy)).symm)
      measurableSet_Ioi

lemma integrableOn_minus_branch_iff (d : ℕ) {p : ℝ} (hp : 0 < p) (I : ℝ → ℝ) :
    IntegrableOn (fun u : ℝ => I u * muMinusP d p (Xroot p u) * u ^ (d - 1))
      (Set.Ioi (0 : ℝ)) ↔
    IntegrableOn (fun x : ℝ => I (x ^ (-p) - x) * x ^ (d - 1)) (Set.Ioo (0 : ℝ) 1) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) 1) (f := fun x : ℝ => x ^ (-p) - x)
    (f' := fun x : ℝ => -(1 + p * x ^ (-(p + 1))))
    isOpen_Ioo.measurableSet
    (fun x hx => (hasDerivAt_lensMinus p (Set.mem_Ioo.mp hx).1).hasDerivWithinAt)
    (by
      intro x hx y hy hxy
      exact minus_root_unique hp (Set.mem_Ioo.mp hx).1 (Set.mem_Ioo.mp hx).2
        (Set.mem_Ioo.mp hy).1 (Set.mem_Ioo.mp hy).2 hxy)
    (fun u : ℝ => I u * muMinusP d p (Xroot p u) * u ^ (d - 1))
  rw [lensMinus_image_Ioo hp] at h
  rw [h]
  constructor
  · intro h1
    exact h1.congr_fun (fun x hx => minus_integrand_eq d hp I (Set.mem_Ioo.mp hx).1 (Set.mem_Ioo.mp hx).2)
      isOpen_Ioo.measurableSet
  · intro h2
    exact h2.congr_fun (fun x hx => (minus_integrand_eq d hp I (Set.mem_Ioo.mp hx).1 (Set.mem_Ioo.mp hx).2).symm)
      isOpen_Ioo.measurableSet

/-- **Theorem 2.1 (transport identity)**: change of variables for the flux integral. -/
theorem transport_identity (d : ℕ) (s : ℝ) (hp : 0 < pLens d s) {I : ℝ → ℝ}
    (hIp : IntegrableOn (fun y : ℝ => I (y - y ^ (-pLens d s)) * y ^ (d - 1)) (Set.Ioi (1 : ℝ)))
    (hIm : IntegrableOn (fun x : ℝ => I (x ^ (-pLens d s) - x) * x ^ (d - 1)) (Set.Ioo (0 : ℝ) 1)) :
    (∫ u in Set.Ioi (0 : ℝ), I u * muTot d s u * u ^ (d - 1))
      = (∫ y in Set.Ioi (1 : ℝ), I (y - y ^ (-pLens d s)) * y ^ (d - 1))
        + (∫ x in Set.Ioo (0 : ℝ) 1, I (x ^ (-pLens d s) - x) * x ^ (d - 1)) := by
  have hplus_int : IntegrableOn (fun u : ℝ => I u * muPlusP d (pLens d s) (Yroot (pLens d s) u) * u ^ (d - 1)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_plus_branch_iff d hp I).2 hIp
  have hminus_int : IntegrableOn (fun u : ℝ => I u * muMinusP d (pLens d s) (Xroot (pLens d s) u) * u ^ (d - 1)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_minus_branch_iff d hp I).2 hIm
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), I u * muTot d s u * u ^ (d - 1))
      = (∫ u in Set.Ioi (0 : ℝ), I u * muPlusP d (pLens d s) (Yroot (pLens d s) u) * u ^ (d - 1))
        + (∫ u in Set.Ioi (0 : ℝ), I u * muMinusP d (pLens d s) (Xroot (pLens d s) u) * u ^ (d - 1)) := by
    rw [← integral_add hplus_int hminus_int]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    simp only [muTot]
    ring
  rw [hsplit, integral_plus_branch d hp I, integral_minus_branch d hp I]

end
end FractionalLens

namespace FractionalLens

noncomputable section

/-- Flux numerator `∫_0^∞ I(u) mu_tot(u) u^{d-1} du`. -/
def fluxNumerator (d : ℕ) (s : ℝ) (I : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), I u * muTot d s u * u ^ (d - 1)

/-- Unlensed flux denominator `∫_0^∞ I(u) u^{d-1} du`. -/
def fluxDenominator (d : ℕ) (s : ℝ) (I : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), I u * u ^ (d - 1)

/-- Flux magnification `M[I]`. -/
def fluxMag (d : ℕ) (s : ℝ) (I : ℝ → ℝ) : ℝ :=
  fluxNumerator d s I / fluxDenominator d s I

/-- Indicator profile of the centered source ball `[0,R]`. -/
def ballProfile (R : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) R) (fun _ => (1 : ℝ))

/-- `M_{d,s}(R) = M[1_{[0,R]}]`. -/
def Mball (d : ℕ) (s : ℝ) (R : ℝ) : ℝ :=
  fluxMag d s (ballProfile R)

lemma ballProfile_of_pos {R u : ℝ} (hu : 0 < u) :
    ballProfile R u = if u ≤ R then 1 else 0 := by
  unfold ballProfile
  by_cases h : u ≤ R
  · have hmem : u ∈ Set.Icc (0 : ℝ) R := ⟨le_of_lt hu, h⟩
    simp [Set.indicator, hmem, h]
  · have hmem : u ∉ Set.Icc (0 : ℝ) R := by
      intro hm; exact h hm.2
    simp [Set.indicator, hmem, h]

lemma lensPlus_le_iff {p R y : ℝ} (hp : 0 < p) (hR : 0 < R) (hy : 1 < y) :
    y - y ^ (-p) ≤ R ↔ y ≤ Yroot p R := by
  have hY := Yroot_spec hp hR
  have hmono := lensPlus_strictMonoOn hp
  have hyY : Yroot p R ∈ Set.Ioi (1 : ℝ) := hY.1
  have hlt := hmono.lt_iff_lt hy hyY
  constructor
  · intro hle
    by_contra hnot
    have hgt : Yroot p R < y := lt_of_not_ge hnot
    have hfy : Yroot p R - (Yroot p R) ^ (-p) < y - y ^ (-p) :=
      (hmono.lt_iff_lt hyY hy).2 hgt
    rw [hY.2] at hfy
    linarith
  · intro hle
    rcases lt_or_eq_of_le hle with hltY | heqY
    · have hfy : y - y ^ (-p) < Yroot p R - (Yroot p R) ^ (-p) := hlt.mpr hltY
      rw [hY.2] at hfy
      linarith
    · rw [heqY, hY.2]

lemma lensMinus_le_iff {p R x : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hx0 : 0 < x) (hx1 : x < 1) :
    x ^ (-p) - x ≤ R ↔ Xroot p R ≤ x := by
  have hX := Xroot_spec hp hR
  have hanti := lensMinus_strictAntiOn hp
  have hxX : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hXmem : Xroot p R ∈ Set.Ioo (0 : ℝ) 1 := ⟨hX.1, hX.2.1⟩
  constructor
  · intro hle
    by_contra hnot
    have hlt : x < Xroot p R := lt_of_not_ge hnot
    have hgx : x ^ (-p) - x > Xroot p R ^ (-p) - Xroot p R :=
      hanti hxX hXmem hlt
    rw [hX.2.2] at hgx
    linarith
  · intro hle
    rcases lt_or_eq_of_le hle with hltX | heqX
    · have hgx : x ^ (-p) - x < Xroot p R ^ (-p) - Xroot p R :=
        hanti hXmem hxX hltX
      rw [hX.2.2] at hgx
      linarith
    · rw [← heqX]
      exact le_of_eq hX.2.2

lemma integrableOn_ball_plus {d : ℕ} {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    IntegrableOn (fun y : ℝ => ballProfile R (y - y ^ (-p)) * y ^ (d - 1))
      (Set.Ioi (1 : ℝ)) := by
  have hY := Yroot_spec hp hR
  have hbase : IntegrableOn (fun y : ℝ => y ^ (d - 1)) (Set.Icc (1 : ℝ) (Yroot p R)) :=
    (continuous_id.pow (d - 1)).continuousOn.integrableOn_Icc
  have hbase2 : IntegrableOn (fun y : ℝ => y ^ (d - 1)) (Set.Ioc (1 : ℝ) (Yroot p R)) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (f := fun y : ℝ => y ^ (d - 1))
      (a := (1 : ℝ)) (b := Yroot p R)).1 hbase
  have hbase3 : IntegrableOn (fun y : ℝ => y ^ (d - 1))
      (Set.Icc (1 : ℝ) (Yroot p R) ∩ Set.Ioi (1 : ℝ)) := by
    have hEq : Set.Icc (1 : ℝ) (Yroot p R) ∩ Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (Yroot p R) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨le_of_lt h1, h2⟩, h1⟩
    rwa [hEq]
  have hind2 : IntegrableOn
      ((Set.Icc (1 : ℝ) (Yroot p R)).indicator (fun y : ℝ => y ^ (d - 1)))
      (Set.Ioi (1 : ℝ)) := by
    rw [integrableOn_indicator_iff measurableSet_Icc]
    exact hbase3
  refine hind2.congr_fun ?_ measurableSet_Ioi
  intro y hy
  have hy1 : (1 : ℝ) < y := Set.mem_Ioi.mp hy
  have hfypos : 0 < y - y ^ (-p) := lensPlus_pos hp hy1
  have hle := lensPlus_le_iff hp hR hy1
  unfold ballProfile
  by_cases hmem : y ∈ Set.Icc (1 : ℝ) (Yroot p R)
  · have hyY : y ≤ Yroot p R := hmem.2
    have hfyR : y - y ^ (-p) ≤ R := hle.2 hyY
    have hmemIcc : y - y ^ (-p) ∈ Set.Icc (0 : ℝ) R := ⟨le_of_lt hfypos, hfyR⟩
    simp [Set.indicator, hmemIcc, hmem]
  · have hYlt : Yroot p R < y := by
      have : ¬ y ≤ Yroot p R := fun h => hmem ⟨le_of_lt hy1, h⟩
      exact lt_of_not_ge this
    have hfyR : ¬ y - y ^ (-p) ≤ R := fun h => by
      have hle' : y ≤ Yroot p R := hle.1 h
      linarith
    have hmemIcc : y - y ^ (-p) ∉ Set.Icc (0 : ℝ) R := by
      intro hm; exact hfyR hm.2
    simp [Set.indicator, hmemIcc, hmem]

lemma integrableOn_ball_minus {d : ℕ} {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    IntegrableOn (fun x : ℝ => ballProfile R (x ^ (-p) - x) * x ^ (d - 1))
      (Set.Ioo (0 : ℝ) 1) := by
  have hX := Xroot_spec hp hR
  have hbase : IntegrableOn (fun x : ℝ => x ^ (d - 1)) (Set.Icc (Xroot p R) 1) :=
    (continuous_id.pow (d - 1)).continuousOn.integrableOn_Icc
  have hbase3 : IntegrableOn (fun x : ℝ => x ^ (d - 1))
      (Set.Icc (Xroot p R) 1 ∩ Set.Ioo (0 : ℝ) 1) := by
    have hsub : Set.Icc (Xroot p R) (1 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 ⊆
        Set.Icc (Xroot p R) 1 := Set.inter_subset_left
    exact hbase.mono_set hsub
  have hind2 : IntegrableOn
      ((Set.Icc (Xroot p R) 1).indicator (fun x : ℝ => x ^ (d - 1)))
      (Set.Ioo (0 : ℝ) 1) := by
    rw [integrableOn_indicator_iff measurableSet_Icc]
    exact hbase3
  refine hind2.congr_fun ?_ isOpen_Ioo.measurableSet
  intro x hx
  have hx0 : 0 < x := (Set.mem_Ioo.mp hx).1
  have hx1 : x < 1 := (Set.mem_Ioo.mp hx).2
  have hgxpos : 0 < x ^ (-p) - x := lensMinus_pos hp hx0 hx1
  have hle := lensMinus_le_iff hp hR hx0 hx1
  unfold ballProfile
  by_cases hmem : x ∈ Set.Icc (Xroot p R) 1
  · have hXx : Xroot p R ≤ x := hmem.1
    have hgxR : x ^ (-p) - x ≤ R := hle.2 hXx
    have hmemIcc : x ^ (-p) - x ∈ Set.Icc (0 : ℝ) R := ⟨le_of_lt hgxpos, hgxR⟩
    simp [Set.indicator, hmemIcc, hmem]
  · have hxX : x < Xroot p R := by
      have hnot : ¬ Xroot p R ≤ x := fun h => hmem ⟨h, le_of_lt hx1⟩
      exact lt_of_not_ge hnot
    have hgxR : ¬ x ^ (-p) - x ≤ R := fun h => by
      have hle' : Xroot p R ≤ x := hle.1 h
      linarith
    have hmemIcc : x ^ (-p) - x ∉ Set.Icc (0 : ℝ) R := by
      intro hm; exact hgxR hm.2
    simp [Set.indicator, hmemIcc, hmem]

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma integral_Ioo_pow_pred (d : ℕ) (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, x ^ (d - 1) = (b ^ d - a ^ d) / (d : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le hab]
  rw [integral_pow]
  have h1 : (d - 1) + 1 = d := Nat.sub_add_cancel hd
  have h2 : (((d - 1 : ℕ)) : ℝ) + 1 = (d : ℝ) := by
    exact_mod_cast (show ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) by omega)
  rw [h1, h2]

lemma integral_ball_plus_branch {d : ℕ} (hd : 1 ≤ d) {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    ∫ y in Set.Ioi (1 : ℝ), ballProfile R (y - y ^ (-p)) * y ^ (d - 1)
      = ((Yroot p R) ^ d - 1) / (d : ℝ) := by
  have hY := Yroot_spec hp hR
  have hfun : Set.EqOn
      (fun y : ℝ => ballProfile R (y - y ^ (-p)) * y ^ (d - 1))
      ((Set.Icc (1 : ℝ) (Yroot p R)).indicator (fun y : ℝ => y ^ (d - 1)))
      (Set.Ioi (1 : ℝ)) := by
    intro y hy
    have hy1 : (1 : ℝ) < y := Set.mem_Ioi.mp hy
    have hfypos : 0 < y - y ^ (-p) := lensPlus_pos hp hy1
    have hle := lensPlus_le_iff hp hR hy1
    unfold ballProfile
    by_cases hmem : y ∈ Set.Icc (1 : ℝ) (Yroot p R)
    · have hyY : y ≤ Yroot p R := hmem.2
      have hfyR : y - y ^ (-p) ≤ R := hle.2 hyY
      have hmemIcc : y - y ^ (-p) ∈ Set.Icc (0 : ℝ) R := ⟨le_of_lt hfypos, hfyR⟩
      simp [Set.indicator, hmemIcc, hmem]
    · have hYlt : Yroot p R < y := by
        have hn : ¬ y ≤ Yroot p R := fun h => hmem ⟨le_of_lt hy1, h⟩
        exact lt_of_not_ge hn
      have hfyR : ¬ y - y ^ (-p) ≤ R := fun h => by
        have hle' : y ≤ Yroot p R := hle.1 h
        linarith
      have hmemIcc : y - y ^ (-p) ∉ Set.Icc (0 : ℝ) R := fun hm => hfyR hm.2
      simp [Set.indicator, hmemIcc, hmem]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  rw [setIntegral_indicator measurableSet_Icc]
  have hset : Set.Ioi (1 : ℝ) ∩ Set.Icc (1 : ℝ) (Yroot p R) = Set.Ioc (1 : ℝ) (Yroot p R) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, le_of_lt h1, h3⟩
  rw [hset, integral_Ioc_eq_integral_Ioo]
  rw [integral_Ioo_pow_pred d hd (le_of_lt hY.1)]
  norm_num

lemma integral_ball_minus_branch {d : ℕ} (hd : 1 ≤ d) {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    ∫ x in Set.Ioo (0 : ℝ) 1, ballProfile R (x ^ (-p) - x) * x ^ (d - 1)
      = (1 - (Xroot p R) ^ d) / (d : ℝ) := by
  have hX := Xroot_spec hp hR
  have hfun : Set.EqOn
      (fun x : ℝ => ballProfile R (x ^ (-p) - x) * x ^ (d - 1))
      ((Set.Icc (Xroot p R) 1).indicator (fun x : ℝ => x ^ (d - 1)))
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    have hx0 : 0 < x := (Set.mem_Ioo.mp hx).1
    have hx1 : x < 1 := (Set.mem_Ioo.mp hx).2
    have hgxpos : 0 < x ^ (-p) - x := lensMinus_pos hp hx0 hx1
    have hle := lensMinus_le_iff hp hR hx0 hx1
    unfold ballProfile
    by_cases hmem : x ∈ Set.Icc (Xroot p R) 1
    · have hXx : Xroot p R ≤ x := hmem.1
      have hgxR : x ^ (-p) - x ≤ R := hle.2 hXx
      have hmemIcc : x ^ (-p) - x ∈ Set.Icc (0 : ℝ) R := ⟨le_of_lt hgxpos, hgxR⟩
      simp [Set.indicator, hmemIcc, hmem]
    · have hxX : x < Xroot p R := by
        have hn : ¬ Xroot p R ≤ x := fun h => hmem ⟨h, le_of_lt hx1⟩
        exact lt_of_not_ge hn
      have hgxR : ¬ x ^ (-p) - x ≤ R := fun h => by
        have hle' : Xroot p R ≤ x := hle.1 h
        linarith
      have hmemIcc : x ^ (-p) - x ∉ Set.Icc (0 : ℝ) R := fun hm => hgxR hm.2
      simp [Set.indicator, hmemIcc, hmem]
  rw [setIntegral_congr_fun isOpen_Ioo.measurableSet hfun]
  rw [setIntegral_indicator measurableSet_Icc]
  have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Icc (Xroot p R) 1 = Set.Ico (Xroot p R) 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨⟨lt_of_lt_of_le hX.1 h3, h2⟩, ⟨h3, le_of_lt h2⟩⟩
  rw [hset, integral_Ico_eq_integral_Ioo]
  rw [integral_Ioo_pow_pred d hd (le_of_lt hX.2.1)]
  norm_num

lemma fluxDenominator_ball {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    fluxDenominator d 0 (ballProfile R) = R ^ d / (d : ℝ) := by
  unfold fluxDenominator
  have hfun : Set.EqOn
      (fun u : ℝ => ballProfile R u * u ^ (d - 1))
      ((Set.Ioc (0 : ℝ) R).indicator (fun u : ℝ => u ^ (d - 1)))
      (Set.Ioi (0 : ℝ)) := by
    intro u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    change ballProfile R u * u ^ (d - 1) = _
    rw [ballProfile_of_pos hu0]
    by_cases h : u ≤ R
    · have hmem : u ∈ Set.Ioc (0 : ℝ) R := ⟨hu0, h⟩
      simp [Set.indicator, hmem, h]
    · have hmem : u ∉ Set.Ioc (0 : ℝ) R := by
        intro hm; exact h hm.2
      simp [Set.indicator, hmem, h]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  rw [setIntegral_indicator measurableSet_Ioc]
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) R = Set.Ioc (0 : ℝ) R := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨h1, h1, h2⟩
  rw [hset, ← intervalIntegral.integral_of_le hR.le, integral_pow]
  have h1 : (d - 1) + 1 = d := Nat.sub_add_cancel hd
  have h2 : (((d - 1 : ℕ)) : ℝ) + 1 = (d : ℝ) := by
    exact_mod_cast (show ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) by omega)
  rw [h1, h2]
  have hdne : d ≠ 0 := by omega
  rw [zero_pow hdne]
  norm_num

/-- **Theorem 3.1 (exact centered-ball magnification)**, for admissible `p > 0` and `d ≥ 2`. -/
theorem Mball_eq_ball_formula (d : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (hp : 0 < pLens d s) {R : ℝ} (hR : 0 < R) :
    Mball d s R = ((Yroot (pLens d s) R) ^ d - (Xroot (pLens d s) R) ^ d) / R ^ d := by
  have hd1 : 1 ≤ d := by omega
  have hp' := hp
  have hIp := integrableOn_ball_plus (d := d) (p := pLens d s) (R := R) hp' hR
  have hIm := integrableOn_ball_minus (d := d) (p := pLens d s) (R := R) hp' hR
  have htrans := transport_identity d s hp' (I := ballProfile R) hIp hIm
  have hnum : fluxNumerator d s (ballProfile R)
      = ((Yroot (pLens d s) R) ^ d - (Xroot (pLens d s) R) ^ d) / (d : ℝ) := by
    unfold fluxNumerator
    rw [htrans]
    rw [integral_ball_plus_branch hd1 hp' hR, integral_ball_minus_branch hd1 hp' hR]
    field_simp
    ring
  have hden : fluxDenominator d s (ballProfile R) = R ^ d / (d : ℝ) := by
    exact fluxDenominator_ball hd1 hR
  unfold Mball fluxMag
  rw [hnum, hden]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hRd : R ^ d ≠ 0 := by positivity
  field_simp [hd0, hRd]

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma Yroot_of_nonpos {p R : ℝ} (hR : R ≤ 0) : Yroot p R = 1 := by
  unfold Yroot
  rw [dif_neg]
  intro h
  linarith [h.2]

lemma Xroot_of_nonpos {p R : ℝ} (hR : R ≤ 0) : Xroot p R = 1 := by
  unfold Xroot
  rw [dif_neg]
  intro h
  linarith [h.2]

lemma Yroot_mono {p R1 R2 : ℝ} (hp : 0 < p) (hR1 : 0 ≤ R1) (hR2 : 0 < R2)
    (h12 : R1 ≤ R2) : Yroot p R1 ≤ Yroot p R2 := by
  rcases eq_or_lt_of_le hR1 with heq | hR1pos
  · rw [← heq, Yroot_of_nonpos le_rfl]
    have := (Yroot_spec hp hR2).1
    linarith
  · have hY1 := Yroot_spec hp hR1pos
    have hY2 := Yroot_spec hp hR2
    by_contra hnot
    have hlt : Yroot p R2 < Yroot p R1 := lt_of_not_ge hnot
    have hmono := (lensPlus_strictMonoOn hp)
    have hfy : Yroot p R2 - (Yroot p R2) ^ (-p) <
        Yroot p R1 - (Yroot p R1) ^ (-p) :=
      (hmono.lt_iff_lt hY2.1 hY1.1).2 hlt
    rw [hY2.2, hY1.2] at hfy
    linarith

lemma Xroot_anti {p R1 R2 : ℝ} (hp : 0 < p) (hR1 : 0 ≤ R1) (hR2 : 0 < R2)
    (h12 : R1 ≤ R2) : Xroot p R2 ≤ Xroot p R1 := by
  rcases eq_or_lt_of_le hR1 with heq | hR1pos
  · rw [← heq, Xroot_of_nonpos le_rfl]
    have := (Xroot_spec hp hR2).2.1
    linarith
  · have hX1 := Xroot_spec hp hR1pos
    have hX2 := Xroot_spec hp hR2
    by_contra hnot
    have hlt : Xroot p R1 < Xroot p R2 := lt_of_not_ge hnot
    have hanti := lensMinus_strictAntiOn hp
    have h1 : Xroot p R1 ∈ Set.Ioo (0:ℝ) 1 := ⟨hX1.1, hX1.2.1⟩
    have h2 : Xroot p R2 ∈ Set.Ioo (0:ℝ) 1 := ⟨hX2.1, hX2.2.1⟩
    have hg : Xroot p R1 ^ (-p) - Xroot p R1 > Xroot p R2 ^ (-p) - Xroot p R2 :=
      hanti h1 h2 hlt
    rw [hX1.2.2, hX2.2.2] at hg
    linarith

lemma lensPlus_gt_iff {p R1 y : ℝ} (hp : 0 < p) (hR1 : 0 ≤ R1) (hy : 1 < y) :
    R1 < y - y ^ (-p) ↔ Yroot p R1 < y := by
  rcases eq_or_lt_of_le hR1 with heq | hR1pos
  · rw [← heq, Yroot_of_nonpos le_rfl]
    have hpos := lensPlus_pos hp hy
    constructor
    · intro _; exact hy
    · intro _; exact hpos
  · have hY := Yroot_spec hp hR1pos
    have hmono := lensPlus_strictMonoOn hp
    constructor
    · intro hgt
      by_contra hnot
      have hle : y ≤ Yroot p R1 := le_of_not_gt hnot
      rcases lt_or_eq_of_le hle with hlt | heqY
      · have hfy : y - y ^ (-p) < Yroot p R1 - (Yroot p R1) ^ (-p) :=
          (hmono.lt_iff_lt hy hY.1).2 hlt
        rw [hY.2] at hfy
        linarith
      · rw [heqY, hY.2] at hgt
        linarith
    · intro hlt
      have hfy : Yroot p R1 - (Yroot p R1) ^ (-p) < y - y ^ (-p) :=
        (hmono.lt_iff_lt hY.1 hy).2 hlt
      rw [hY.2] at hfy
      linarith

lemma lensMinus_gt_iff {p R1 x : ℝ} (hp : 0 < p) (hR1 : 0 ≤ R1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    R1 < x ^ (-p) - x ↔ x < Xroot p R1 := by
  rcases eq_or_lt_of_le hR1 with heq | hR1pos
  · rw [← heq, Xroot_of_nonpos le_rfl]
    have hpos := lensMinus_pos hp hx0 hx1
    constructor
    · intro _; exact hx1
    · intro _; exact hpos
  · have hX := Xroot_spec hp hR1pos
    have hanti := lensMinus_strictAntiOn hp
    have hxX : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx0, hx1⟩
    have hXmem : Xroot p R1 ∈ Set.Ioo (0:ℝ) 1 := ⟨hX.1, hX.2.1⟩
    constructor
    · intro hgt
      by_contra hnot
      have hle : Xroot p R1 ≤ x := le_of_not_gt hnot
      rcases lt_or_eq_of_le hle with hlt | heqX
      · have hgx : x ^ (-p) - x < Xroot p R1 ^ (-p) - Xroot p R1 :=
          hanti hXmem hxX hlt
        rw [hX.2.2] at hgx
        linarith
      · rw [← heqX, hX.2.2] at hgt
        linarith
    · intro hlt
      have hgx : x ^ (-p) - x > Xroot p R1 ^ (-p) - Xroot p R1 :=
        hanti hxX hXmem hlt
      rw [hX.2.2] at hgx
      linarith

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma Yroot_ge_one {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) : 1 ≤ Yroot p R := by
  rcases eq_or_lt_of_le hR with heq | hpos
  · rw [← heq, Yroot_of_nonpos le_rfl]
  · exact le_of_lt (Yroot_spec hp hpos).1

lemma Xroot_le_one {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) : Xroot p R ≤ 1 := by
  rcases eq_or_lt_of_le hR with heq | hpos
  · rw [← heq, Xroot_of_nonpos le_rfl]
  · exact le_of_lt (Xroot_spec hp hpos).2.1

/-- Indicator profile of an annulus `(R_1,R_2]` (equal to the paper's `1_{(R_1,R_2)}` up to the null endpoint). -/
def annulusProfile (R1 R2 : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ioc R1 R2) (fun _ => (1 : ℝ))

def Mannulus (d : ℕ) (s : ℝ) (R1 R2 : ℝ) : ℝ :=
  fluxMag d s (annulusProfile R1 R2)

lemma annulusProfile_eq_indicator (R1 R2 : ℝ) :
    annulusProfile R1 R2 = Set.indicator (Set.Ioc R1 R2) (fun _ => (1 : ℝ)) := rfl

lemma integral_annulus_plus_branch {d : ℕ} (hd : 1 ≤ d) {p R1 R2 : ℝ}
    (hp : 0 < p) (hR1 : 0 ≤ R1) (hR2 : 0 < R2) (h12 : R1 < R2) :
    ∫ y in Set.Ioi (1 : ℝ), annulusProfile R1 R2 (y - y ^ (-p)) * y ^ (d - 1)
      = ((Yroot p R2) ^ d - (Yroot p R1) ^ d) / (d : ℝ) := by
  have hY1ge : 1 ≤ Yroot p R1 := Yroot_ge_one hp hR1
  have hYle : Yroot p R1 ≤ Yroot p R2 := Yroot_mono hp hR1 hR2 (le_of_lt h12)
  have hfun : Set.EqOn
      (fun y : ℝ => annulusProfile R1 R2 (y - y ^ (-p)) * y ^ (d - 1))
      ((Set.Ioc (Yroot p R1) (Yroot p R2)).indicator (fun y : ℝ => y ^ (d - 1)))
      (Set.Ioi (1 : ℝ)) := by
    intro y hy
    have hy1 : (1 : ℝ) < y := Set.mem_Ioi.mp hy
    have hgt := lensPlus_gt_iff hp hR1 hy1
    have hle := lensPlus_le_iff hp hR2 hy1
    unfold annulusProfile
    by_cases hmem : y ∈ Set.Ioc (Yroot p R1) (Yroot p R2)
    · have h1 : R1 < y - y ^ (-p) := hgt.2 hmem.1
      have h2 : y - y ^ (-p) ≤ R2 := hle.2 hmem.2
      have hu : y - y ^ (-p) ∈ Set.Ioc R1 R2 := ⟨h1, h2⟩
      simp [Set.indicator, hu, hmem]
    · have hu : y - y ^ (-p) ∉ Set.Ioc R1 R2 := by
        intro hm
        apply hmem
        exact ⟨hgt.1 hm.1, hle.1 hm.2⟩
      simp [Set.indicator, hu, hmem]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  rw [setIntegral_indicator measurableSet_Ioc]
  have hset : Set.Ioi (1 : ℝ) ∩ Set.Ioc (Yroot p R1) (Yroot p R2) =
      Set.Ioc (Yroot p R1) (Yroot p R2) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_lt hY1ge h1, h1, h2⟩
  rw [hset, integral_Ioc_eq_integral_Ioo]
  rw [integral_Ioo_pow_pred d hd hYle]

lemma integral_annulus_minus_branch {d : ℕ} (hd : 1 ≤ d) {p R1 R2 : ℝ}
    (hp : 0 < p) (hR1 : 0 ≤ R1) (hR2 : 0 < R2) (h12 : R1 < R2) :
    ∫ x in Set.Ioo (0 : ℝ) 1, annulusProfile R1 R2 (x ^ (-p) - x) * x ^ (d - 1)
      = ((Xroot p R1) ^ d - (Xroot p R2) ^ d) / (d : ℝ) := by
  have hX2pos : 0 < Xroot p R2 := (Xroot_spec hp hR2).1
  have hX1le : Xroot p R1 ≤ 1 := Xroot_le_one hp hR1
  have hXle : Xroot p R2 ≤ Xroot p R1 := Xroot_anti hp hR1 hR2 (le_of_lt h12)
  have hfun : Set.EqOn
      (fun x : ℝ => annulusProfile R1 R2 (x ^ (-p) - x) * x ^ (d - 1))
      ((Set.Ico (Xroot p R2) (Xroot p R1)).indicator (fun x : ℝ => x ^ (d - 1)))
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    have hx0 : 0 < x := (Set.mem_Ioo.mp hx).1
    have hx1 : x < 1 := (Set.mem_Ioo.mp hx).2
    have hgt := lensMinus_gt_iff hp hR1 hx0 hx1
    have hle := lensMinus_le_iff hp hR2 hx0 hx1
    unfold annulusProfile
    by_cases hmem : x ∈ Set.Ico (Xroot p R2) (Xroot p R1)
    · have h1 : R1 < x ^ (-p) - x := hgt.2 hmem.2
      have h2 : x ^ (-p) - x ≤ R2 := hle.2 hmem.1
      have hu : x ^ (-p) - x ∈ Set.Ioc R1 R2 := ⟨h1, h2⟩
      simp [Set.indicator, hu, hmem]
    · have hu : x ^ (-p) - x ∉ Set.Ioc R1 R2 := by
        intro hm
        apply hmem
        exact ⟨hle.1 hm.2, hgt.1 hm.1⟩
      simp [Set.indicator, hu, hmem]
  rw [setIntegral_congr_fun isOpen_Ioo.measurableSet hfun]
  rw [setIntegral_indicator measurableSet_Ico]
  have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Ico (Xroot p R2) (Xroot p R1) =
      Set.Ico (Xroot p R2) (Xroot p R1) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩
      exact ⟨⟨lt_of_lt_of_le hX2pos h1, lt_of_lt_of_le h2 hX1le⟩, h1, h2⟩
  rw [hset, integral_Ico_eq_integral_Ioo]
  rw [integral_Ioo_pow_pred d hd hXle]

lemma integrableOn_annulus_plus {d : ℕ} {p R1 R2 : ℝ}
    (hp : 0 < p) (hR1 : 0 ≤ R1) (hR2 : 0 < R2) (h12 : R1 < R2) :
    IntegrableOn (fun y : ℝ => annulusProfile R1 R2 (y - y ^ (-p)) * y ^ (d - 1))
      (Set.Ioi (1 : ℝ)) := by
  have hY1ge : 1 ≤ Yroot p R1 := Yroot_ge_one hp hR1
  have hYle : Yroot p R1 ≤ Yroot p R2 := Yroot_mono hp hR1 hR2 (le_of_lt h12)
  have hbase : IntegrableOn (fun y : ℝ => y ^ (d - 1)) (Set.Icc (Yroot p R1) (Yroot p R2)) :=
    (continuous_id.pow (d - 1)).continuousOn.integrableOn_Icc
  have hIoc : IntegrableOn (fun y : ℝ => y ^ (d - 1)) (Set.Ioc (Yroot p R1) (Yroot p R2)) :=
    hbase.mono_set Set.Ioc_subset_Icc_self
  have hInt : IntegrableOn
      ((Set.Ioc (Yroot p R1) (Yroot p R2)).indicator (fun y : ℝ => y ^ (d - 1)))
      (Set.Ioi (1 : ℝ)) := by
    rw [integrableOn_indicator_iff measurableSet_Ioc]
    have hset : Set.Ioc (Yroot p R1) (Yroot p R2) ∩ Set.Ioi (1 : ℝ) =
        Set.Ioc (Yroot p R1) (Yroot p R2) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by linarith⟩
    rwa [hset]
  refine hInt.congr_fun ?_ measurableSet_Ioi
  intro y hy
  have hy1 : (1 : ℝ) < y := Set.mem_Ioi.mp hy
  have hgt := lensPlus_gt_iff hp hR1 hy1
  have hle := lensPlus_le_iff hp hR2 hy1
  unfold annulusProfile
  by_cases hmem : y ∈ Set.Ioc (Yroot p R1) (Yroot p R2)
  · have h1 : R1 < y - y ^ (-p) := hgt.2 hmem.1
    have h2 : y - y ^ (-p) ≤ R2 := hle.2 hmem.2
    have hu : y - y ^ (-p) ∈ Set.Ioc R1 R2 := ⟨h1, h2⟩
    simp [Set.indicator, hu, hmem]
  · have hu : y - y ^ (-p) ∉ Set.Ioc R1 R2 := by
      intro hm
      apply hmem
      exact ⟨hgt.1 hm.1, hle.1 hm.2⟩
    simp [Set.indicator, hu, hmem]

lemma integrableOn_annulus_minus {d : ℕ} {p R1 R2 : ℝ}
    (hp : 0 < p) (hR1 : 0 ≤ R1) (hR2 : 0 < R2) (h12 : R1 < R2) :
    IntegrableOn (fun x : ℝ => annulusProfile R1 R2 (x ^ (-p) - x) * x ^ (d - 1))
      (Set.Ioo (0 : ℝ) 1) := by
  have hX2pos : 0 < Xroot p R2 := (Xroot_spec hp hR2).1
  have hX1le : Xroot p R1 ≤ 1 := Xroot_le_one hp hR1
  have hXle : Xroot p R2 ≤ Xroot p R1 := Xroot_anti hp hR1 hR2 (le_of_lt h12)
  have hbase : IntegrableOn (fun x : ℝ => x ^ (d - 1)) (Set.Icc (Xroot p R2) (Xroot p R1)) :=
    (continuous_id.pow (d - 1)).continuousOn.integrableOn_Icc
  have hIco : IntegrableOn (fun x : ℝ => x ^ (d - 1)) (Set.Ico (Xroot p R2) (Xroot p R1)) :=
    hbase.mono_set Set.Ico_subset_Icc_self
  have hInt : IntegrableOn
      ((Set.Ico (Xroot p R2) (Xroot p R1)).indicator (fun x : ℝ => x ^ (d - 1)))
      (Set.Ioo (0 : ℝ) 1) := by
    rw [integrableOn_indicator_iff measurableSet_Ico]
    have hset : Set.Ico (Xroot p R2) (Xroot p R1) ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ico (Xroot p R2) (Xroot p R1) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2⟩, ⟨lt_of_lt_of_le hX2pos h1, lt_of_lt_of_le h2 hX1le⟩⟩
    rwa [hset]
  refine hInt.congr_fun ?_ isOpen_Ioo.measurableSet
  intro x hx
  have hx0 : 0 < x := (Set.mem_Ioo.mp hx).1
  have hx1 : x < 1 := (Set.mem_Ioo.mp hx).2
  have hgt := lensMinus_gt_iff hp hR1 hx0 hx1
  have hle := lensMinus_le_iff hp hR2 hx0 hx1
  unfold annulusProfile
  by_cases hmem : x ∈ Set.Ico (Xroot p R2) (Xroot p R1)
  · have h1 : R1 < x ^ (-p) - x := hgt.2 hmem.2
    have h2 : x ^ (-p) - x ≤ R2 := hle.2 hmem.1
    have hu : x ^ (-p) - x ∈ Set.Ioc R1 R2 := ⟨h1, h2⟩
    simp [Set.indicator, hu, hmem]
  · have hu : x ^ (-p) - x ∉ Set.Ioc R1 R2 := by
      intro hm
      apply hmem
      exact ⟨hle.1 hm.2, hgt.1 hm.1⟩
    simp [Set.indicator, hu, hmem]

lemma fluxDenominator_annulus {d : ℕ} (hd : 1 ≤ d) {R1 R2 : ℝ}
    (hR1 : 0 ≤ R1) (hR2 : 0 < R2) (h12 : R1 < R2) :
    fluxDenominator d 0 (annulusProfile R1 R2) = (R2 ^ d - R1 ^ d) / (d : ℝ) := by
  unfold fluxDenominator
  have hfun : Set.EqOn
      (fun u : ℝ => annulusProfile R1 R2 u * u ^ (d - 1))
      ((Set.Ioc R1 R2).indicator (fun u : ℝ => u ^ (d - 1)))
      (Set.Ioi (0 : ℝ)) := by
    intro u _
    unfold annulusProfile
    by_cases hmem : u ∈ Set.Ioc R1 R2
    · simp [Set.indicator, hmem]
    · simp [Set.indicator, hmem]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  rw [setIntegral_indicator measurableSet_Ioc]
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioc R1 R2 = Set.Ioc R1 R2 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_lt hR1 h1, h1, h2⟩
  rw [hset, integral_Ioc_eq_integral_Ioo]
  rw [integral_Ioo_pow_pred d hd (le_of_lt h12)]

/-- **Corollary 3.2 (annular sources)**: exact annular magnification formula. -/
theorem Mannulus_eq_formula (d : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (hp : 0 < pLens d s) {R1 R2 : ℝ} (hR1 : 0 ≤ R1) (hR2 : 0 < R2) (h12 : R1 < R2) :
    Mannulus d s R1 R2 =
      (((Yroot (pLens d s) R2) ^ d - (Yroot (pLens d s) R1) ^ d) +
        ((Xroot (pLens d s) R1) ^ d - (Xroot (pLens d s) R2) ^ d)) /
        (R2 ^ d - R1 ^ d) := by
  have hd1 : 1 ≤ d := by omega
  have hIp := integrableOn_annulus_plus (d := d) (p := pLens d s) hp hR1 hR2 h12
  have hIm := integrableOn_annulus_minus (d := d) (p := pLens d s) hp hR1 hR2 h12
  have htrans := transport_identity d s hp (I := annulusProfile R1 R2) hIp hIm
  have hnum : fluxNumerator d s (annulusProfile R1 R2) =
      (((Yroot (pLens d s) R2) ^ d - (Yroot (pLens d s) R1) ^ d) +
        ((Xroot (pLens d s) R1) ^ d - (Xroot (pLens d s) R2) ^ d)) / (d : ℝ) := by
    unfold fluxNumerator
    rw [htrans, integral_annulus_plus_branch hd1 hp hR1 hR2 h12,
      integral_annulus_minus_branch hd1 hp hR1 hR2 h12]
    field_simp
  have hden : fluxDenominator d s (annulusProfile R1 R2) = (R2 ^ d - R1 ^ d) / (d : ℝ) := by
    exact fluxDenominator_annulus hd1 hR1 hR2 h12
  unfold Mannulus fluxMag
  rw [hnum, hden]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hdiff : R2 ^ d - R1 ^ d ≠ 0 := by
    have hlt : R1 ^ d < R2 ^ d := by
      exact pow_lt_pow_left₀ h12 hR1 (by omega : d ≠ 0)
    linarith
  field_simp [hd0, hdiff]

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma pow_sub_pow_lt_of_lt_two_mul {d : ℕ} (hd : 2 ≤ d) {R Y : ℝ}
    (hR : 0 < R) (hRY : R < Y) (hY2 : Y < 2 * R) :
    Y ^ d - R ^ d < (d : ℝ) * (2 * R) ^ (d - 1) * (Y - R) := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ d) (Set.Icc R Y) :=
    (continuous_id.pow d).continuousOn
  have hdiff : ∀ x ∈ Set.Ioo R Y,
      HasDerivAt (fun t : ℝ => t ^ d) ((d : ℝ) * x ^ (d - 1)) x := by
    intro x _
    simpa using hasDerivAt_pow d x
  obtain ⟨c, hc, hcEq⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => t ^ d) (fun x : ℝ => (d : ℝ) * x ^ (d - 1)) hRY hcont hdiff
  have hcpos : 0 < c := lt_trans hR hc.1
  have hc2 : c < 2 * R := lt_trans hc.2 hY2
  have hderiv_lt : (d : ℝ) * c ^ (d - 1) < (d : ℝ) * (2 * R) ^ (d - 1) := by
    have hpowlt : c ^ (d - 1) < (2 * R) ^ (d - 1) :=
      pow_lt_pow_left₀ hc2 (le_of_lt hcpos) (by omega : d - 1 ≠ 0)
    exact mul_lt_mul_of_pos_left hpowlt (by positivity)
  have hsubpos : 0 < Y - R := by linarith
  have hEq : Y ^ d - R ^ d = ((d : ℝ) * c ^ (d - 1)) * (Y - R) := by
    calc Y ^ d - R ^ d = ((Y ^ d - R ^ d) / (Y - R)) * (Y - R) := by
          field_simp [ne_of_gt hsubpos]
      _ = ((d : ℝ) * c ^ (d - 1)) * (Y - R) := by rw [← hcEq]
  calc Y ^ d - R ^ d = ((d : ℝ) * c ^ (d - 1)) * (Y - R) := hEq
    _ < ((d : ℝ) * (2 * R) ^ (d - 1)) * (Y - R) :=
        mul_lt_mul_of_pos_right hderiv_lt hsubpos
    _ = (d : ℝ) * (2 * R) ^ (d - 1) * (Y - R) := by ring

lemma two_rpow_neg_inv_pow (p R : ℝ) (hR : 0 < R) (d : ℕ) :
    ((2 : ℝ) ^ (-(1 / p)) * R ^ (-(1 / p))) ^ d =
      (2 : ℝ) ^ (-(d : ℝ) / p) * R ^ (-(d : ℝ) / p) := by
  rw [mul_pow]
  have h2 : ((2 : ℝ) ^ (-(1 / p))) ^ d = (2 : ℝ) ^ (-(d : ℝ) / p) := by
    calc ((2 : ℝ) ^ (-(1 / p))) ^ d = ((2 : ℝ) ^ (-(1 / p))) ^ (d : ℝ) := by
          rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((-(1 / p)) * (d : ℝ)) := by
          rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ (-(d : ℝ) / p) := by congr 1; ring
  have hRp : (R ^ (-(1 / p))) ^ d = R ^ (-(d : ℝ) / p) := by
    calc (R ^ (-(1 / p))) ^ d = (R ^ (-(1 / p))) ^ (d : ℝ) := by
          rw [Real.rpow_natCast]
      _ = R ^ ((-(1 / p)) * (d : ℝ)) := by
          rw [Real.rpow_mul (le_of_lt hR)]
      _ = R ^ (-(d : ℝ) / p) := by congr 1; ring
  rw [h2, hRp]

/-- The demagnification radius `R_0` of Corollary 4.4. -/
def demagRadius (d : ℕ) (s : ℝ) : ℝ :=
  max 1 (((d : ℝ) * 2 ^ ((d : ℝ) - 1 + (d : ℝ) / pLens d s)) ^
    (pLens d s / ((pLens d s + 1) * (pLens d s - (d : ℝ)))))

/-- **Corollary 4.4 (explicit demagnification radius for `0 < s < 1`)**:
`M_{d,s}(R) < 1` for every `R ≥ R_0` (including `R = R_0`, with the strict root bounds). -/
theorem demagnification_radius (d : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (hs0 : 0 < s) (hs1 : s < 1) {R : ℝ} (hR : demagRadius d s ≤ R) :
    Mball d s R < 1 := by
  set p : ℝ := pLens d s with hpdef
  have hp : 0 < p := by
    rw [hpdef]; unfold pLens; linarith
  have hpd : (d : ℝ) < p := by
    rw [hpdef]; unfold pLens; linarith
  have hp1 : 1 ≤ p := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hmax := max_le_iff.mp hR
  have hR1 : (1 : ℝ) ≤ R := hmax.1
  have hRc : ((d : ℝ) * 2 ^ ((d : ℝ) - 1 + (d : ℝ) / p)) ^
      (p / ((p + 1) * (p - (d : ℝ)))) ≤ R := hmax.2
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  set C : ℝ := (d : ℝ) * 2 ^ ((d : ℝ) - 1 + (d : ℝ) / p) with hCdef
  set E : ℝ := (p + 1) * (p - (d : ℝ)) / p with hEdef
  set B : ℝ := 2 ^ (-(d : ℝ) / p) with hBdef
  have hCpos : 0 < C := by
    rw [hCdef]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
  have hBpos : 0 < B := by
    rw [hBdef]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hEpos : 0 < E := by
    rw [hEdef]
    have hpdpos : 0 < p - (d : ℝ) := by linarith
    positivity
  have hCE : C ≤ R ^ E := by
    have h0 : (0 : ℝ) ≤ C ^ (p / ((p + 1) * (p - (d : ℝ)))) :=
      le_of_lt (Real.rpow_pos_of_pos hCpos _)
    have hle := Real.rpow_le_rpow h0 hRc (le_of_lt hEpos)
    have heq : (C ^ (p / ((p + 1) * (p - (d : ℝ))))) ^ E = C := by
      rw [← Real.rpow_mul (le_of_lt hCpos)]
      have hexp : p / ((p + 1) * (p - (d : ℝ))) * E = 1 := by
        rw [hEdef]
        have h1 : p ≠ 0 := ne_of_gt hp
        have h2 : p + 1 ≠ 0 := by positivity
        have h3 : p - (d : ℝ) ≠ 0 := by linarith
        field_simp [h1, h2, h3]
      rw [hexp, Real.rpow_one]
    linarith
  have hCB : C * B = (d : ℝ) * 2 ^ ((d : ℝ) - 1) := by
    rw [hCdef, hBdef]
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : ((d : ℝ) - 1 + (d : ℝ) / p) + (-(d : ℝ) / p) = (d : ℝ) - 1 := by ring
    rw [hexp]
  have hA_le : (d : ℝ) * 2 ^ ((d : ℝ) - 1) ≤ B * R ^ E := by
    calc (d : ℝ) * 2 ^ ((d : ℝ) - 1) = C * B := hCB.symm
      _ ≤ R ^ E * B := mul_le_mul_of_nonneg_right hCE (le_of_lt hBpos)
      _ = B * R ^ E := by ring
  -- convert to the bound with natural power `(2R)^(d-1)` and exponents `-p`, `-d/p`
  have hbound_target :
      (d : ℝ) * (2 * R) ^ (d - 1) * R ^ (-p) ≤
        B * R ^ (-(d : ℝ) / p) := by
    have hmul := mul_le_mul_of_nonneg_right hA_le
      (le_of_lt (Real.rpow_pos_of_pos hRpos ((d : ℝ) - 1 - p)))
    -- hmul : A * R^(d-1-p) ≤ (B * R^E) * R^(d-1-p)
    have hleft : (d : ℝ) * 2 ^ ((d : ℝ) - 1) * R ^ ((d : ℝ) - 1 - p) =
        (d : ℝ) * (2 * R) ^ (d - 1) * R ^ (-p) := by
      have hcast : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        norm_num
      have h2p : 2 ^ ((d : ℝ) - 1) = (2 : ℝ) ^ (d - 1) := by
        rw [hcast, Real.rpow_natCast]
      have hRp : R ^ ((d : ℝ) - 1) = R ^ (d - 1) := by
        rw [hcast, Real.rpow_natCast]
      have hsum : ((d : ℝ) - 1) + (-p) = (d : ℝ) - 1 - p := by ring
      have h1 : R ^ ((d : ℝ) - 1 - p) = R ^ ((d : ℝ) - 1) * R ^ (-p) := by
        rw [← Real.rpow_add hRpos, hsum]
      rw [h1, h2p, hRp, mul_pow]
      ring
    have hright : (B * R ^ E) * R ^ ((d : ℝ) - 1 - p) = B * R ^ (-(d : ℝ) / p) := by
      rw [mul_assoc, ← Real.rpow_add hRpos]
      have hexp : E + ((d : ℝ) - 1 - p) = -(d : ℝ) / p := by
        rw [hEdef]
        field_simp [ne_of_gt hp]
        ring
      rw [hexp]
    rw [← hleft, ← hright]
    exact hmul
  -- main estimate
  have hYspec := Yroot_spec hp hRpos
  have hXspec := Xroot_spec hp hRpos
  set Y : ℝ := Yroot p R with hYdef
  set X : ℝ := Xroot p R with hXdef
  have hM := Mball_eq_ball_formula d s hd hp hRpos
  rw [← hpdef, ← hYdef, ← hXdef] at hM
  rw [hM]
  have hYgtR : R < Y := Yroot_gt_R hp hRpos
  have hYlt2 : Y < 2 * R := Yroot_lt_two_R hp hRpos hp1 hR1
  have hYdiff_lt : Y ^ d - R ^ d < (d : ℝ) * (2 * R) ^ (d - 1) * R ^ (-p) := by
    have h1 := pow_sub_pow_lt_of_lt_two_mul hd hRpos hYgtR hYlt2
    have hYsub : Y - R = Y ^ (-p) := by linarith [hYspec.2]
    have hpowlt : Y ^ (-p) < R ^ (-p) :=
      Real.rpow_lt_rpow_of_neg hRpos hYgtR (by linarith : -p < 0)
    have hcoefpos : 0 < (d : ℝ) * (2 * R) ^ (d - 1) := by positivity
    have h2 : (d : ℝ) * (2 * R) ^ (d - 1) * (Y - R) <
        (d : ℝ) * (2 * R) ^ (d - 1) * R ^ (-p) := by
      apply mul_lt_mul_of_pos_left _ hcoefpos
      rw [hYsub]
      exact hpowlt
    exact lt_trans h1 h2
  have hbasepos : 0 < 2 ^ (-(1 / p)) * R ^ (-(1 / p)) := by
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos hRpos _)
  have hXlower : 2 ^ (-(1 / p)) * R ^ (-(1 / p)) < X :=
    Xroot_gt_two_inv_rpow hp hRpos hR1
  have hXpow_gt : B * R ^ (-(d : ℝ) / p) < X ^ d := by
    have h1 := pow_lt_pow_left₀ hXlower (le_of_lt hbasepos) (by omega : d ≠ 0)
    rwa [two_rpow_neg_inv_pow p R hRpos d] at h1
  have hnum_lt : Y ^ d - X ^ d < R ^ d := by
    have hsum : Y ^ d - X ^ d = (Y ^ d - R ^ d) + (R ^ d - X ^ d) := by ring
    rw [hsum]
    linarith
  have hRdpos : 0 < R ^ d := by positivity
  rw [div_lt_iff₀ hRdpos]
  simpa using hnum_lt

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma one_add_pow_le_quadratic (d : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) ^ d ≤ 1 + (d : ℝ) * x + (4 : ℝ) ^ d * x ^ 2 := by
  induction d with
  | zero => simp; nlinarith [sq_nonneg x]
  | succ d ih =>
      have h1 : (1 + x) ^ (d + 1) = (1 + x) ^ d * (1 + x) := pow_succ _ _
      have hpos : 0 ≤ (1 + x) := by linarith
      have hx3 : x ^ 3 ≤ x ^ 2 := by
        have : x ^ 3 = x ^ 2 * x := by ring
        rw [this]
        nlinarith [sq_nonneg x]
      have hd2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      have h24 : (2 : ℝ) ^ d ≤ 2 * (4 : ℝ) ^ d := by
        have h1' : (2 : ℝ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
        have h4pos : 0 < (4 : ℝ) ^ d := by positivity
        linarith
      have hd4 : (d : ℝ) ≤ 2 * (4 : ℝ) ^ d := le_trans hd2 h24
      calc (1 + x) ^ (d + 1) = (1 + x) ^ d * (1 + x) := h1
        _ ≤ (1 + (d : ℝ) * x + (4 : ℝ) ^ d * x ^ 2) * (1 + x) :=
            mul_le_mul_of_nonneg_right ih hpos
        _ = 1 + ((d : ℝ) + 1) * x + ((d : ℝ) + (4 : ℝ) ^ d) * x ^ 2 + (4 : ℝ) ^ d * x ^ 3 := by ring
        _ ≤ 1 + ((d : ℝ) + 1) * x + ((d : ℝ) + (4 : ℝ) ^ d) * x ^ 2 + (4 : ℝ) ^ d * x ^ 2 := by
            linarith [mul_le_mul_of_nonneg_left hx3 (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) d)]
        _ = 1 + ((d : ℝ) + 1) * x + ((d : ℝ) + 2 * (4 : ℝ) ^ d) * x ^ 2 := by ring
        _ ≤ 1 + ((d : ℝ) + 1) * x + (4 : ℝ) ^ (d + 1) * x ^ 2 := by
            have h4 : (4 : ℝ) ^ (d + 1) = 4 * (4 : ℝ) ^ d := by ring
            rw [h4]
            nlinarith [sq_nonneg x, hd4]
        _ = 1 + ((d + 1 : ℕ) : ℝ) * x + (4 : ℝ) ^ (d + 1) * x ^ 2 := by norm_num

lemma lower_bound_pow (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 + (d : ℝ) * x ≤ (1 + x) ^ d := by
  have h := one_add_mul_le_pow (R := ℝ) (a := x) (by linarith : (-2:ℝ) ≤ x) d
  simpa using h

lemma rpow_neg_abs_le {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(1 + t) ^ (-r) - 1| ≤ r * t := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp
  have hcont : ContinuousOn (fun x : ℝ => (1 + x) ^ (-r)) (Set.Icc 0 t) := by
    refine (continuous_const.add continuous_id).continuousOn.rpow_const ?_
    intro x hx
    left
    simp only [Pi.add_apply, id_eq]
    linarith [hx.1]
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => (1 + x) ^ (-r)) (-r * (1 + x) ^ (-r - 1)) x := by
    intro x hx
    have hxpos : (0 : ℝ) < 1 + x := by linarith [hx.1]
    have hbase : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have hcomp := (Real.hasDerivAt_rpow_const (x := 1 + x) (p := -r) (Or.inl (ne_of_gt hxpos))).comp x hbase
    have hfun : ((fun x : ℝ => x ^ (-r)) ∘ HAdd.hAdd (1 : ℝ)) =
        (fun x : ℝ => (1 + x) ^ (-r)) := by
      funext y; rfl
    rw [hfun] at hcomp
    simpa [mul_one] using hcomp
  obtain ⟨c, hc, hcEq⟩ := exists_hasDerivAt_eq_slope
    (fun x : ℝ => (1 + x) ^ (-r)) (fun x : ℝ => -r * (1 + x) ^ (-r - 1)) htpos hcont hderiv
  have hcpos : 0 < 1 + c := by linarith [hc.1]
  have hcbase : 1 ≤ 1 + c := by linarith [hc.1]
  have hpowle : (1 + c) ^ (-r - 1) ≤ 1 := by
    have h1 : (1 + c) ^ (-r - 1) ≤ (1 : ℝ) ^ (-r - 1) := by
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hcbase (by linarith : -r - 1 ≤ 0)
    simpa using h1
  have hderiv_bound_abs : |-r * (1 + c) ^ (-r - 1)| ≤ r := by
    rw [abs_mul, abs_neg, abs_of_pos hr, abs_of_pos (Real.rpow_pos_of_pos hcpos _)]
    have hpos := Real.rpow_pos_of_pos hcpos (-r - 1)
    nlinarith
  have hcEq' : -r * (1 + c) ^ (-r - 1) = ((1 + t) ^ (-r) - 1) / t := by
    simpa using hcEq
  have h1 : (1 + t) ^ (-r) - 1 = (-r * (1 + c) ^ (-r - 1)) * t := by
    rw [hcEq']
    field_simp [ne_of_gt htpos]
  rw [h1, abs_mul, abs_of_pos htpos]
  exact mul_le_mul_of_nonneg_right hderiv_bound_abs (le_of_lt htpos)

lemma rpow_neg_le_one_of_one_le {a e : ℝ} (ha : 1 ≤ a) (he : 0 ≤ e) : a ^ (-e) ≤ 1 := by
  rw [Real.rpow_neg (by linarith : 0 ≤ a)]
  have h1 : (1 : ℝ) ≤ a ^ e := by
    have := Real.rpow_le_rpow (x := (1 : ℝ)) (y := a) (z := e) zero_le_one ha he
    simpa using this
  exact inv_le_one_of_one_le₀ h1

lemma Yroot_expansion_bound (d : ℕ) (hd : 2 ≤ d) {p R : ℝ} (hp : 0 < p) (hR : 1 ≤ R) :
    |(Yroot p R) ^ d / R ^ d - (1 + (d : ℝ) * R ^ (-(p + 1)))| ≤
      ((4 : ℝ) ^ d + (d : ℝ) * p) * R ^ (-(2 * p + 2)) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  set Y : ℝ := Yroot p R with hYdef
  have hspec : 1 < Y ∧ Y - Y ^ (-p) = R := Yroot_spec hp hRpos
  have hYR : R < Y := Yroot_gt_R hp hRpos
  set δ : ℝ := Y / R - 1 with hδdef
  have hratio : Y / R = 1 + δ := by rw [hδdef]; ring
  have hδeq : δ = (Y - R) / R := by
    rw [hδdef]
    field_simp [ne_of_gt hRpos]
  have hδpos : 0 < δ := by
    rw [hδeq]
    exact div_pos (by linarith) hRpos
  have hYsub : Y - R = Y ^ (-p) := by linarith [hspec.2]
  have hδle : δ ≤ R ^ (-(p + 1)) := by
    rw [hδeq, hYsub]
    have hpow : Y ^ (-p) ≤ R ^ (-p) := by
      exact le_of_lt (Real.rpow_lt_rpow_of_neg hRpos hYR (by linarith : -p < 0))
    have hRexp : R ^ (-(p + 1)) * R = R ^ (-p) := by
      calc R ^ (-(p + 1)) * R = R ^ (-(p + 1)) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = R ^ ((-(p + 1)) + 1) := by rw [← Real.rpow_add hRpos]
        _ = R ^ (-p) := by congr 1; ring
    rw [div_le_iff₀ hRpos, hRexp]
    exact hpow
  have hδle1 : δ ≤ 1 := by
    refine le_trans hδle (rpow_neg_le_one_of_one_le hR (by linarith : 0 ≤ p + 1))
  -- Taylor bounds for `(1+δ)^d`
  have hlow := lower_bound_pow d (le_of_lt hδpos)
  have hquad := one_add_pow_le_quadratic d (le_of_lt hδpos) hδle1
  have hquad_nonneg : 0 ≤ (1 + δ) ^ d - 1 - (d : ℝ) * δ := by linarith
  have hquad_ub : (1 + δ) ^ d - 1 - (d : ℝ) * δ ≤ (4 : ℝ) ^ d * δ ^ 2 := by linarith
  have hδsq_le : δ ^ 2 ≤ R ^ (-(2 * p + 2)) := by
    have hsq : δ ^ 2 ≤ (R ^ (-(p + 1))) ^ 2 := by
      exact pow_le_pow_left₀ (le_of_lt hδpos) hδle 2
    have hpow2 : (R ^ (-(p + 1))) ^ 2 = R ^ (-(2 * p + 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hRpos)]
      congr 1
      ring
    rwa [hpow2] at hsq
  -- expansion of `δ` around `R^{-(p+1)}`
  have hδid : δ = R ^ (-(p + 1)) * (1 + δ) ^ (-p) := by
    have hYeq : Y = R * (1 + δ) := by
      rw [← hratio]
      field_simp [ne_of_gt hRpos]
    have hδeq2 : δ = Y ^ (-p) / R := by rw [hδeq, hYsub]
    have hRinv : R⁻¹ = R ^ (-1 : ℝ) := by
      rw [Real.rpow_neg (le_of_lt hRpos), Real.rpow_one]
    have h1 : R ^ (-p) * R⁻¹ = R ^ (-(p + 1)) := by
      rw [hRinv, ← Real.rpow_add hRpos]
      congr 1
      ring
    calc δ = Y ^ (-p) / R := hδeq2
      _ = (R * (1 + δ)) ^ (-p) / R := by rw [hYeq]
      _ = (R ^ (-p) * (1 + δ) ^ (-p)) / R := by
          rw [Real.mul_rpow (le_of_lt hRpos) (le_of_lt (by linarith : 0 < 1 + δ))]
      _ = R ^ (-p) * (1 + δ) ^ (-p) * R⁻¹ := by rw [div_eq_mul_inv]
      _ = (R ^ (-p) * R⁻¹) * (1 + δ) ^ (-p) := by ring
      _ = R ^ (-(p + 1)) * (1 + δ) ^ (-p) := by rw [h1]
  have hδdiff : |δ - R ^ (-(p + 1))| ≤ p * R ^ (-(2 * p + 2)) := by
    have hsub : δ - R ^ (-(p + 1)) =
        R ^ (-(p + 1)) * ((1 + δ) ^ (-p) - 1) := by
      conv_lhs => rw [hδid]
      ring
    rw [hsub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hRpos _)]
    have h1 := rpow_neg_abs_le hp (le_of_lt hδpos) hδle1
    calc R ^ (-(p + 1)) * |(1 + δ) ^ (-p) - 1|
        ≤ R ^ (-(p + 1)) * (p * δ) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.rpow_pos_of_pos hRpos _))
      _ ≤ R ^ (-(p + 1)) * (p * R ^ (-(p + 1))) := by
          have hpδ : p * δ ≤ p * R ^ (-(p + 1)) := by
            exact mul_le_mul_of_nonneg_left hδle (le_of_lt hp)
          exact mul_le_mul_of_nonneg_left hpδ (le_of_lt (Real.rpow_pos_of_pos hRpos _))
      _ = p * (R ^ (-(p + 1)) * R ^ (-(p + 1))) := by ring
      _ = p * R ^ (-(2 * p + 2)) := by
          rw [← Real.rpow_add hRpos]
          have hexp : -(p + 1) + -(p + 1) = -(2 * p + 2) := by ring
          rw [hexp]
  -- combine
  have hratio_d : (Yroot p R) ^ d / R ^ d = (1 + δ) ^ d := by
    have hYeq : Y = R * (1 + δ) := by
      rw [← hratio]
      field_simp [ne_of_gt hRpos]
    rw [← hYdef, hYeq, mul_pow]
    have hRne : R ^ d ≠ 0 := by positivity
    field_simp [hRne]
  rw [hratio_d]
  have hdecomp : (1 + δ) ^ d - (1 + (d : ℝ) * R ^ (-(p + 1))) =
      ((1 + δ) ^ d - 1 - (d : ℝ) * δ) + (d : ℝ) * (δ - R ^ (-(p + 1))) := by ring
  rw [hdecomp]
  have htri : |((1 + δ) ^ d - 1 - (d : ℝ) * δ) + (d : ℝ) * (δ - R ^ (-(p + 1)))| ≤
      |(1 + δ) ^ d - 1 - (d : ℝ) * δ| + |(d : ℝ) * (δ - R ^ (-(p + 1)))| := abs_add_le _ _
  have hterm1 : |(1 + δ) ^ d - 1 - (d : ℝ) * δ| ≤ (4 : ℝ) ^ d * R ^ (-(2 * p + 2)) := by
    rw [abs_of_nonneg hquad_nonneg]
    exact le_trans hquad_ub (mul_le_mul_of_nonneg_left hδsq_le (by positivity))
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hterm2 : |(d : ℝ) * (δ - R ^ (-(p + 1)))| ≤ (d : ℝ) * p * R ^ (-(2 * p + 2)) := by
    rw [abs_mul, abs_of_pos hdpos]
    calc (d : ℝ) * |δ - R ^ (-(p + 1))| ≤ (d : ℝ) * (p * R ^ (-(2 * p + 2))) :=
          mul_le_mul_of_nonneg_left hδdiff (le_of_lt hdpos)
      _ = (d : ℝ) * p * R ^ (-(2 * p + 2)) := by ring
  calc |((1 + δ) ^ d - 1 - (d : ℝ) * δ) + (d : ℝ) * (δ - R ^ (-(p + 1)))|
      ≤ |(1 + δ) ^ d - 1 - (d : ℝ) * δ| + |(d : ℝ) * (δ - R ^ (-(p + 1)))| := htri
    _ ≤ (4 : ℝ) ^ d * R ^ (-(2 * p + 2)) + (d : ℝ) * p * R ^ (-(2 * p + 2)) := add_le_add hterm1 hterm2
    _ = ((4 : ℝ) ^ d + (d : ℝ) * p) * R ^ (-(2 * p + 2)) := by ring

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma rpow_mul_inv_cancel {R z : ℝ} (hR : 0 < R) : R ^ z * R ^ (-z) = 1 := by
  rw [← Real.rpow_add hR]
  have : z + -z = 0 := by ring
  rw [this, Real.rpow_zero]

lemma Xroot_expansion_bound (d : ℕ) (hd : 2 ≤ d) {p R : ℝ} (hp : 0 < p) (hR : 1 ≤ R) :
    |(Xroot p R) ^ d / R ^ d - R ^ (-((d : ℝ) * (1 + 1 / p)))| ≤
      ((d : ℝ) / p) * R ^ (-((d : ℝ) * (1 + 1 / p) + 1)) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set X : ℝ := Xroot p R with hXdef
  have hspec : 0 < X ∧ X < 1 ∧ X ^ (-p) - X = R := Xroot_spec hp hRpos
  have hXle : X ≤ R ^ (-(1 / p)) := le_of_lt (Xroot_lt_inv_rpow hp hRpos)
  -- scaled variable η = X R^{1/p}
  set η : ℝ := X * R ^ (1 / p) with hηdef
  have hηpos : 0 < η := mul_pos hspec.1 (Real.rpow_pos_of_pos hRpos _)
  have hηlt1 : η < 1 := by
    have h1 : X * R ^ (1 / p) < R ^ (-(1 / p)) * R ^ (1 / p) :=
      mul_lt_mul_of_pos_right (Xroot_lt_inv_rpow hp hRpos)
        (Real.rpow_pos_of_pos hRpos _)
    have hcancel : R ^ (-(1 / p)) * R ^ (1 / p) = 1 := by
      rw [← Real.rpow_add hRpos]
      have : -(1 / p) + 1 / p = 0 := by ring
      rw [this, Real.rpow_zero]
    linarith
  have hX_eq : X = η * R ^ (-(1 / p)) := by
    rw [hηdef]
    rw [mul_assoc, rpow_mul_inv_cancel hRpos]
    ring
  -- t = η^{-p} - 1
  set t : ℝ := η ^ (-p) - 1 with htdef
  have hηpow : η ^ (-p) = 1 + η * R ^ (-(1 + 1 / p)) := by
    have hηpow_calc : η ^ (-p) = X ^ (-p) * R ^ (-1 : ℝ) := by
      rw [hηdef, Real.mul_rpow (le_of_lt hspec.1) (le_of_lt (Real.rpow_pos_of_pos hRpos _))]
      rw [← Real.rpow_mul (le_of_lt hRpos)]
      have hexp1 : (1 / p) * (-p) = -1 := by field_simp
      rw [hexp1]
    rw [hηpow_calc]
    have hXp : X ^ (-p) = R + X := by linarith [hspec.2.2]
    rw [hXp]
    have hRinv1 : R ^ (-1 : ℝ) = R⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hRpos), Real.rpow_one]
    rw [hRinv1]
    -- (R + X) * R⁻¹ = 1 + X/R
    have hrw : (R + X) * R⁻¹ = 1 + X * R⁻¹ := by field_simp [ne_of_gt hRpos]
    rw [hrw]
    have hexp2 : X * R⁻¹ = η * R ^ (-(1 + 1 / p)) := by
      rw [hX_eq]
      rw [mul_assoc]
      have hmul : R ^ (-(1 / p)) * R⁻¹ = R ^ (-(1 + 1 / p)) := by
        have hRinv : R⁻¹ = R ^ (-1 : ℝ) := by
          rw [Real.rpow_neg (le_of_lt hRpos), Real.rpow_one]
        rw [hRinv, ← Real.rpow_add hRpos]
        congr 1
        ring
      rw [hmul]
    rw [hexp2]
  have ht_eq : t = η * R ^ (-(1 + 1 / p)) := by
    rw [htdef, hηpow]; ring
  have htpos : 0 < t := by
    rw [ht_eq]
    exact mul_pos hηpos (Real.rpow_pos_of_pos hRpos _)
  have htle : t ≤ R ^ (-(1 + 1 / p)) := by
    rw [ht_eq]
    simpa using mul_le_mul_of_nonneg_right (le_of_lt hηlt1) (le_of_lt (Real.rpow_pos_of_pos hRpos _))
  have htle1 : t ≤ 1 := by
    refine le_trans htle (rpow_neg_le_one_of_one_le hR (by positivity : 0 ≤ 1 + 1 / p))
  -- η^d = (1+t)^{-d/p}
  have hηd : η ^ d = (1 + t) ^ (-((d : ℝ) / p)) := by
    have h1t : 1 + t = η ^ (-p) := by rw [htdef]; ring
    rw [h1t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hηpos)]
    congr 1
    field_simp
  have hpow_ratio : (R ^ (-(1 / p))) ^ d = R ^ (-((d : ℝ) / p)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hRpos)]
    congr 1
    ring
  have hRd : R ^ d = R ^ (d : ℝ) := by rw [Real.rpow_natCast]
  have hratio : X ^ d / R ^ d = η ^ d * R ^ (-((d : ℝ) * (1 + 1 / p))) := by
    rw [hX_eq, mul_pow, hpow_ratio, hRd]
    have hRne : R ^ (d : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hRpos _)
    rw [div_eq_mul_inv]
    have h1 : R ^ (-((d : ℝ) / p)) * R ^ (-(d : ℝ)) = R ^ (-((d : ℝ) * (1 + 1 / p))) := by
      rw [← Real.rpow_add hRpos]
      have hexp : -((d : ℝ) / p) + -(d : ℝ) = -((d : ℝ) * (1 + 1 / p)) := by ring
      rw [hexp]
    have h2 : (R ^ (d : ℝ))⁻¹ = R ^ (-(d : ℝ)) := by
      rw [← Real.rpow_neg (le_of_lt hRpos)]
    calc η ^ d * R ^ (-((d : ℝ) / p)) * (R ^ (d : ℝ))⁻¹
        = η ^ d * (R ^ (-((d : ℝ) / p)) * R ^ (-(d : ℝ))) := by rw [h2]; ring
      _ = η ^ d * R ^ (-((d : ℝ) * (1 + 1 / p))) := by rw [h1]
  have herr : |X ^ d / R ^ d - R ^ (-((d : ℝ) * (1 + 1 / p)))| ≤
      ((d : ℝ) / p) * t * R ^ (-((d : ℝ) * (1 + 1 / p))) := by
    rw [hratio, hηd]
    have hfac : (1 + t) ^ (-((d : ℝ) / p)) * R ^ (-((d : ℝ) * (1 + 1 / p))) -
        R ^ (-((d : ℝ) * (1 + 1 / p))) =
        ((1 + t) ^ (-((d : ℝ) / p)) - 1) * R ^ (-((d : ℝ) * (1 + 1 / p))) := by ring
    rw [hfac, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hRpos _)]
    have hdp : 0 < (d : ℝ) / p := div_pos hdpos hp
    have h1 := rpow_neg_abs_le hdp (le_of_lt htpos) htle1
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hRpos _))
  -- final exponent comparison
  have hfinal : ((d : ℝ) / p) * t * R ^ (-((d : ℝ) * (1 + 1 / p))) ≤
      ((d : ℝ) / p) * R ^ (-((d : ℝ) * (1 + 1 / p) + 1)) := by
    have hdp : 0 < (d : ℝ) / p := div_pos hdpos hp
    have h1 : ((d : ℝ) / p) * t * R ^ (-((d : ℝ) * (1 + 1 / p))) ≤
        ((d : ℝ) / p) * R ^ (-(1 + 1 / p)) * R ^ (-((d : ℝ) * (1 + 1 / p))) := by
      have h1a : ((d : ℝ) / p) * (t * R ^ (-((d : ℝ) * (1 + 1 / p)))) ≤
          ((d : ℝ) / p) * (R ^ (-(1 + 1 / p)) * R ^ (-((d : ℝ) * (1 + 1 / p)))) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hdp)
        exact mul_le_mul_of_nonneg_right htle (le_of_lt (Real.rpow_pos_of_pos hRpos _))
      have := h1a
      linarith [show ((d : ℝ) / p) * t * R ^ (-((d : ℝ) * (1 + 1 / p))) =
        ((d : ℝ) / p) * (t * R ^ (-((d : ℝ) * (1 + 1 / p)))) by ring,
        show ((d : ℝ) / p) * R ^ (-(1 + 1 / p)) * R ^ (-((d : ℝ) * (1 + 1 / p))) =
        ((d : ℝ) / p) * (R ^ (-(1 + 1 / p)) * R ^ (-((d : ℝ) * (1 + 1 / p)))) by ring]
    have hpowmul : R ^ (-(1 + 1 / p)) * R ^ (-((d : ℝ) * (1 + 1 / p))) =
        R ^ (-(((d : ℝ) + 1) * (1 + 1 / p))) := by
      rw [← Real.rpow_add hRpos]
      congr 1
      ring
    have hexp_le : -(((d : ℝ) + 1) * (1 + 1 / p)) ≤ -((d : ℝ) * (1 + 1 / p) + 1) := by
      have hp1 : 0 < 1 / p := one_div_pos.mpr hp
      nlinarith
    have hmono : R ^ (-(((d : ℝ) + 1) * (1 + 1 / p))) ≤ R ^ (-((d : ℝ) * (1 + 1 / p) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hR hexp_le
    calc ((d : ℝ) / p) * t * R ^ (-((d : ℝ) * (1 + 1 / p)))
        ≤ ((d : ℝ) / p) * R ^ (-(1 + 1 / p)) * R ^ (-((d : ℝ) * (1 + 1 / p))) := h1
      _ = ((d : ℝ) / p) * (R ^ (-(1 + 1 / p)) * R ^ (-((d : ℝ) * (1 + 1 / p)))) := by ring
      _ = ((d : ℝ) / p) * R ^ (-(((d : ℝ) + 1) * (1 + 1 / p))) := by rw [hpowmul]
      _ ≤ ((d : ℝ) / p) * R ^ (-((d : ℝ) * (1 + 1 / p) + 1)) :=
          mul_le_mul_of_nonneg_left hmono (le_of_lt hdp)
  exact le_trans herr hfinal

end
end FractionalLens

namespace FractionalLens

noncomputable section

/-- **Theorem 4.3 (large-`R` master expansion)**:
`M_{d,s}(R) = 1 + d R^{-(p+1)} - R^{-d(1+1/p)}
 + O(R^{-2p-2}) + O(R^{-d(1+1/p)-1})` as `R → ∞`. -/
theorem large_R_master (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 < s) (hsd : s ≤ d) :
    (fun R : ℝ => Mball d s R -
        (1 + (d : ℝ) * R ^ (-(pLens d s + 1)) -
          R ^ (-((d : ℝ) * (1 + 1 / pLens d s))))) =O[atTop]
      (fun R : ℝ => R ^ (-(2 * pLens d s + 2)) +
        R ^ (-((d : ℝ) * (1 + 1 / pLens d s) + 1))) := by
  have hp : 0 < pLens d s := by
    unfold pLens
    linarith
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (by omega : 0 < d)
  set p : ℝ := pLens d s with hpdef
  set CY : ℝ := (4 : ℝ) ^ d + (d : ℝ) * p with hCYdef
  set CX : ℝ := (d : ℝ) / p with hCXdef
  refine Asymptotics.IsBigO.of_bound (CY + CX) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hE2pos : 0 ≤ (d : ℝ) * (1 + 1 / p) + 1 := by positivity
  have hM := Mball_eq_ball_formula d s hd hp hRpos
  have hMratio : Mball d s R = (Yroot p R / R) ^ d - (Xroot p R / R) ^ d := by
    rw [hM]
    have hY : (Yroot p R) ^ d / R ^ d = (Yroot p R / R) ^ d := by rw [div_pow]
    have hX : (Xroot p R) ^ d / R ^ d = (Xroot p R / R) ^ d := by rw [div_pow]
    have hsub : ((Yroot p R) ^ d - (Xroot p R) ^ d) / R ^ d =
        (Yroot p R) ^ d / R ^ d - (Xroot p R) ^ d / R ^ d := by
      field_simp [ne_of_gt hRpos]
    rw [hsub, hY, hX]
  have hres : Mball d s R -
      (1 + (d : ℝ) * R ^ (-(p + 1)) - R ^ (-((d : ℝ) * (1 + 1 / p)))) =
      ((Yroot p R / R) ^ d - (1 + (d : ℝ) * R ^ (-(p + 1)))) -
      ((Xroot p R / R) ^ d - R ^ (-((d : ℝ) * (1 + 1 / p)))) := by
    rw [hMratio]
    ring
  have hYerr : |(Yroot p R / R) ^ d - (1 + (d : ℝ) * R ^ (-(p + 1)))| ≤
      CY * R ^ (-(2 * p + 2)) := by
    have h1 := Yroot_expansion_bound d hd hp hR
    have hratio : (Yroot p R) ^ d / R ^ d = (Yroot p R / R) ^ d := by rw [div_pow]
    rw [hratio] at h1
    rw [hCYdef]
    exact h1
  have hXerr : |(Xroot p R / R) ^ d - R ^ (-((d : ℝ) * (1 + 1 / p)))| ≤
      CX * R ^ (-((d : ℝ) * (1 + 1 / p) + 1)) := by
    have h1 := Xroot_expansion_bound d hd hp hR
    have hratio : (Xroot p R) ^ d / R ^ d = (Xroot p R / R) ^ d := by rw [div_pow]
    rw [hratio] at h1
    rw [hCXdef]
    exact h1
  have hg1 : 0 ≤ R ^ (-(2 * p + 2)) := (Real.rpow_pos_of_pos hRpos _).le
  have hg2 : 0 ≤ R ^ (-((d : ℝ) * (1 + 1 / p) + 1)) := (Real.rpow_pos_of_pos hRpos _).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hg1 hg2)]
  rw [hres]
  calc |((Yroot p R / R) ^ d - (1 + (d : ℝ) * R ^ (-(p + 1)))) -
        ((Xroot p R / R) ^ d - R ^ (-((d : ℝ) * (1 + 1 / p))))|
      ≤ |(Yroot p R / R) ^ d - (1 + (d : ℝ) * R ^ (-(p + 1)))| +
        |(Xroot p R / R) ^ d - R ^ (-((d : ℝ) * (1 + 1 / p)))| := abs_sub _ _
    _ ≤ CY * R ^ (-(2 * p + 2)) +
        CX * R ^ (-((d : ℝ) * (1 + 1 / p) + 1)) := add_le_add hYerr hXerr
    _ ≤ (CY + CX) * (R ^ (-(2 * p + 2)) +
        R ^ (-((d : ℝ) * (1 + 1 / p) + 1))) := by
        have hCY0 : 0 ≤ CY := by rw [hCYdef]; positivity
        have hCX0 : 0 ≤ CX := by rw [hCXdef]; positivity
        nlinarith

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma isLittleO_rpow_neg_atTop {a b : ℝ} (hab : b < a) :
    (fun R : ℝ => R ^ (-a)) =o[atTop] (fun R : ℝ => R ^ (-b)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hsub : 0 < a - b := by linarith
  let T : ℝ := max 1 ((1 / c) ^ (1 / (a - b)))
  filter_upwards [eventually_ge_atTop T] with R hR
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hTle : (1 / c) ^ (1 / (a - b)) ≤ R := le_trans (le_max_right _ _) hR
  have hbasepos : 0 < 1 / c := one_div_pos.mpr hc
  have hpowge : 1 / c ≤ R ^ (a - b) := by
    have h0 : 0 ≤ (1 / c) ^ (1 / (a - b)) := le_of_lt (Real.rpow_pos_of_pos hbasepos _)
    have h1 := Real.rpow_le_rpow h0 hTle (le_of_lt hsub)
    have hident : ((1 / c) ^ (1 / (a - b))) ^ (a - b) = 1 / c := by
      rw [← Real.rpow_mul (le_of_lt hbasepos)]
      have hexp : 1 / (a - b) * (a - b) = 1 := by field_simp
      rw [hexp, Real.rpow_one]
    rwa [hident] at h1
  have hineq : 1 ≤ c * R ^ (a - b) := by
    have := mul_le_mul_of_nonneg_left hpowge (le_of_lt hc)
    have hone : c * (1 / c) = 1 := by field_simp [ne_of_gt hc]
    rwa [hone] at this
  have hineq2 : R ^ (-a) ≤ c * R ^ (-b) := by
    have h1 : R ^ (-a) ≤ c * R ^ (a - b) * R ^ (-a) := by
      have h2 := mul_le_mul_of_nonneg_right hineq (le_of_lt (Real.rpow_pos_of_pos hRpos (-a)))
      simpa using h2
    have hcmp : c * R ^ (a - b) * R ^ (-a) = c * R ^ (-b) := by
      rw [mul_assoc, ← Real.rpow_add hRpos]
      have hexp : (a - b) + -a = -b := by ring
      rw [hexp]
    rwa [hcmp] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hRpos (-a)),
    abs_of_pos (Real.rpow_pos_of_pos hRpos (-b))]
  exact hineq2

/-- First consequence of Theorem 4.3: for `0 < s < 1` (`p > d`),
`M_{d,s}(R) = 1 - R^{-d(1+1/p)} + o(R^{-d(1+1/p)})`. -/
theorem large_R_case_low (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 < s) (hs1 : s < 1) :
    (fun R : ℝ => Mball d s R - (1 - R ^ (-((d : ℝ) * (1 + 1 / pLens d s))))) =o[atTop]
      (fun R : ℝ => R ^ (-((d : ℝ) * (1 + 1 / pLens d s)))) := by
  have hsd : s ≤ (d : ℝ) := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hp : 0 < pLens d s := by unfold pLens; linarith
  set p : ℝ := pLens d s with hpdef
  have hp' : 0 < p := by simpa [hpdef] using hp
  have hpd : (d : ℝ) < p := by rw [hpdef]; unfold pLens; linarith
  set E1 : ℝ := p + 1 with hE1def
  set E2 : ℝ := (d : ℝ) * (1 + 1 / p) with hE2def
  have hH := large_R_master d s hd hs0 hsd
  rw [← hpdef, ← hE1def, ← hE2def] at hH
  have hE2_lt_E1 : E2 < E1 := by
    have hdiff : E1 - E2 = (p + 1) * (p - (d : ℝ)) / p := by
      rw [hE1def, hE2def]
      field_simp
    have hpos : 0 < (p + 1) * (p - (d : ℝ)) / p := by
      apply div_pos _ hp'
      exact mul_pos (by linarith) (by linarith)
    linarith
  have hg1 : (fun R : ℝ => R ^ (-(2 * p + 2))) =o[atTop] (fun R : ℝ => R ^ (-E2)) := by
    apply isLittleO_rpow_neg_atTop
    have hdivlt : (d : ℝ) / p < (d : ℝ) := by
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hdpos : (0 : ℝ) < d := by linarith
      rw [div_lt_iff₀ hp']
      nlinarith
    rw [hE2def]
    nlinarith
  have hg2 : (fun R : ℝ => R ^ (-(E2 + 1))) =o[atTop] (fun R : ℝ => R ^ (-E2)) :=
    isLittleO_rpow_neg_atTop (by linarith : E2 < E2 + 1)
  have hgsum : (fun R : ℝ => R ^ (-(2 * p + 2)) + R ^ (-(E2 + 1))) =o[atTop]
      (fun R : ℝ => R ^ (-E2)) := hg1.add hg2
  have hFsmall : (fun R : ℝ => Mball d s R - (1 + (d : ℝ) * R ^ (-E1) - R ^ (-E2))) =o[atTop]
      (fun R : ℝ => R ^ (-E2)) := hH.trans_isLittleO hgsum
  have hdterm : (fun R : ℝ => (d : ℝ) * R ^ (-E1)) =o[atTop]
      (fun R : ℝ => R ^ (-E2)) :=
    (isLittleO_rpow_neg_atTop hE2_lt_E1).const_mul_left (d : ℝ)
  have hsum : (fun R : ℝ => (Mball d s R - (1 + (d : ℝ) * R ^ (-E1) - R ^ (-E2))) +
      (d : ℝ) * R ^ (-E1)) =o[atTop] (fun R : ℝ => R ^ (-E2)) := hFsmall.add hdterm
  refine hsum.congr_left ?_
  intro R
  ring

end
end FractionalLens

namespace FractionalLens

noncomputable section

/-- Second consequence of Theorem 4.3: at `s = 1` (`p = d`),
`M_{d,1}(R) = 1 + (d-1) R^{-(d+1)} + o(R^{-(d+1)})`. -/
theorem large_R_case_critical (d : ℕ) (hd : 2 ≤ d) :
    (fun R : ℝ => Mball d 1 R - (1 + ((d : ℝ) - 1) * R ^ (-((d : ℝ) + 1)))) =o[atTop]
      (fun R : ℝ => R ^ (-((d : ℝ) + 1))) := by
  have hsd : (1 : ℝ) ≤ d := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hH := large_R_master d 1 hd (by norm_num) hsd
  have hpval : pLens d 1 = (d : ℝ) := by unfold pLens; norm_num
  have hE2val : (d : ℝ) * (1 + 1 / (d : ℝ)) = (d : ℝ) + 1 := by
    have hdne : (d : ℝ) ≠ 0 := by positivity
    field_simp [hdne]
  rw [hpval] at hH
  rw [hE2val] at hH
  set E : ℝ := (d : ℝ) + 1 with hEdef
  have hH' := hH
  have hg1 : (fun R : ℝ => R ^ (-(2 * (d : ℝ) + 2))) =o[atTop] (fun R : ℝ => R ^ (-E)) := by
    apply isLittleO_rpow_neg_atTop
    rw [hEdef]
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hg2 : (fun R : ℝ => R ^ (-(E + 1))) =o[atTop] (fun R : ℝ => R ^ (-E)) :=
    isLittleO_rpow_neg_atTop (by linarith : E < E + 1)
  have hgsum : (fun R : ℝ => R ^ (-(2 * (d : ℝ) + 2)) + R ^ (-(E + 1))) =o[atTop]
      (fun R : ℝ => R ^ (-E)) := hg1.add hg2
  have hFsmall : (fun R : ℝ => Mball d 1 R - (1 + (d : ℝ) * R ^ (-E) - R ^ (-E))) =o[atTop]
      (fun R : ℝ => R ^ (-E)) := hH'.trans_isLittleO hgsum
  refine hFsmall.congr_left ?_
  intro R
  ring

/-- Third consequence of Theorem 4.3: for `1 < s ≤ d` (`p < d`),
`M_{d,s}(R) = 1 + d R^{-(p+1)} + o(R^{-(p+1)})`. -/
theorem large_R_case_high (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs1 : 1 < s) (hsd : s ≤ d) :
    (fun R : ℝ => Mball d s R - (1 + (d : ℝ) * R ^ (-(pLens d s + 1)))) =o[atTop]
      (fun R : ℝ => R ^ (-(pLens d s + 1))) := by
  have hs0 : 0 < s := by linarith
  have hp : 0 < pLens d s := by unfold pLens; linarith
  set p : ℝ := pLens d s with hpdef
  have hp' : 0 < p := by simpa [hpdef] using hp
  have hpd : p < (d : ℝ) := by rw [hpdef]; unfold pLens; linarith
  set E1 : ℝ := p + 1 with hE1def
  set E2 : ℝ := (d : ℝ) * (1 + 1 / p) with hE2def
  have hH := large_R_master d s hd hs0 hsd
  rw [← hpdef, ← hE1def, ← hE2def] at hH
  have hE1_lt_E2 : E1 < E2 := by
    have hdiff : E2 - E1 = (p + 1) * ((d : ℝ) - p) / p := by
      rw [hE1def, hE2def]
      field_simp
    have hpos : 0 < (p + 1) * ((d : ℝ) - p) / p := by
      apply div_pos _ hp'
      exact mul_pos (by linarith) (by linarith)
    linarith
  have hg1 : (fun R : ℝ => R ^ (-(2 * p + 2))) =o[atTop] (fun R : ℝ => R ^ (-E1)) := by
    apply isLittleO_rpow_neg_atTop
    rw [hE1def]
    linarith
  have hg2 : (fun R : ℝ => R ^ (-(E2 + 1))) =o[atTop] (fun R : ℝ => R ^ (-E1)) := by
    apply isLittleO_rpow_neg_atTop
    linarith
  have hgsum : (fun R : ℝ => R ^ (-(2 * p + 2)) + R ^ (-(E2 + 1))) =o[atTop]
      (fun R : ℝ => R ^ (-E1)) := hg1.add hg2
  have hFsmall : (fun R : ℝ => Mball d s R - (1 + (d : ℝ) * R ^ (-E1) - R ^ (-E2))) =o[atTop]
      (fun R : ℝ => R ^ (-E1)) := hH.trans_isLittleO hgsum
  have hsub : (fun R : ℝ => -(R ^ (-E2))) =o[atTop] (fun R : ℝ => R ^ (-E1)) :=
    (isLittleO_rpow_neg_atTop hE1_lt_E2).neg_left
  have hsum : (fun R : ℝ => (Mball d s R - (1 + (d : ℝ) * R ^ (-E1) - R ^ (-E2))) +
      (-(R ^ (-E2)))) =o[atTop] (fun R : ℝ => R ^ (-E1)) := hFsmall.add hsub
  refine hsum.congr_left ?_
  intro R
  ring

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma continuousAt_Yroot {p : ℝ} (hp : 0 < p) {R0 : ℝ} (hR0 : 0 < R0) :
    ContinuousAt (Yroot p) R0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set Y0 : ℝ := Yroot p R0 with hY0def
  have hY0 : 1 < Y0 := (Yroot_spec hp hR0).1
  have hfY0 : Y0 - Y0 ^ (-p) = R0 := (Yroot_spec hp hR0).2
  -- pick y1 < Y0, y2 > Y0 within ε
  have hy1ex : ∃ y1 : ℝ, max 1 (Y0 - ε) < y1 ∧ y1 < Y0 :=
    exists_between (by
      rcases le_or_gt 1 (Y0 - ε) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left (le_of_lt h)]; linarith)
  obtain ⟨y1, hy1a, hy1b⟩ := hy1ex
  have hy2ex : ∃ y2 : ℝ, Y0 < y2 ∧ y2 < Y0 + ε :=
    exists_between (by linarith)
  obtain ⟨y2, hy2a, hy2b⟩ := hy2ex
  have hy1_one : 1 < y1 := lt_of_le_of_lt (le_max_left _ _) hy1a
  have hy2_one : 1 < y2 := by linarith
  have hmono := lensPlus_strictMonoOn (p := p) hp
  have hy1mem : y1 ∈ Set.Ioi (1 : ℝ) := hy1_one
  have hy2mem : y2 ∈ Set.Ioi (1 : ℝ) := hy2_one
  have hY0mem : Y0 ∈ Set.Ioi (1 : ℝ) := hY0
  have hf1_lt : y1 - y1 ^ (-p) < R0 := by
    have := (hmono.lt_iff_lt hy1mem hY0mem).2 hy1b
    rwa [hfY0] at this
  have hf2_gt : R0 < y2 - y2 ^ (-p) := by
    have := (hmono.lt_iff_lt hY0mem hy2mem).2 hy2a
    rwa [hfY0] at this
  set δ : ℝ := min (R0 - (y1 - y1 ^ (-p))) ((y2 - y2 ^ (-p)) - R0) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) (by linarith)
  refine ⟨δ, hδpos, ?_⟩
  intro R hR
  rw [Real.dist_eq] at hR ⊢
  have hRlt : |R - R0| < δ := hR
  have hδ1 : δ ≤ R0 - (y1 - y1 ^ (-p)) := min_le_left _ _
  have hδ2 : δ ≤ (y2 - y2 ^ (-p)) - R0 := min_le_right _ _
  have hRpos : 0 < R := by
    have hlow : R > R0 - δ := by
      have := (abs_sub_lt_iff.mp hRlt).2
      linarith
    have hge : R0 - δ ≥ y1 - y1 ^ (-p) := by linarith
    have hfpos : 0 < y1 - y1 ^ (-p) := lensPlus_pos hp hy1_one
    linarith
  have hRgt1 : y1 - y1 ^ (-p) < R := by
    have h := (abs_sub_lt_iff.mp hRlt).2
    linarith
  have hRlt2 : R < y2 - y2 ^ (-p) := by
    have h := (abs_sub_lt_iff.mp hRlt).1
    linarith
  have hYRpos : 1 < Yroot p R := (Yroot_spec hp hRpos).1
  have hYRmem : Yroot p R ∈ Set.Ioi (1 : ℝ) := hYRpos
  have hYR_eq : Yroot p R - (Yroot p R) ^ (-p) = R := (Yroot_spec hp hRpos).2
  have hy1lt : y1 < Yroot p R := by
    rcases lt_trichotomy y1 (Yroot p R) with h | h | h
    · exact h
    · exfalso; rw [← h] at hYR_eq; linarith
    · exfalso
      have := (hmono.lt_iff_lt hYRmem hy1mem).2 h
      rw [hYR_eq] at this
      linarith
  have hYlt2 : Yroot p R < y2 := by
    rcases lt_trichotomy (Yroot p R) y2 with h | h | h
    · exact h
    · exfalso; rw [h] at hYR_eq; linarith
    · exfalso
      have := (hmono.lt_iff_lt hy2mem hYRmem).2 h
      rw [hYR_eq] at this
      linarith
  rw [abs_lt]
  constructor
  · rw [hY0def]; linarith [lt_of_le_of_lt (le_max_right _ _) hy1a]
  · rw [hY0def]; linarith

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma continuousAt_Xroot {p : ℝ} (hp : 0 < p) {R0 : ℝ} (hR0 : 0 < R0) :
    ContinuousAt (Xroot p) R0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set X0 : ℝ := Xroot p R0 with hX0def
  have hX0 := Xroot_spec hp hR0
  have hgX0 : X0 ^ (-p) - X0 = R0 := hX0.2.2
  have hx1ex : ∃ x1 : ℝ, max 0 (X0 - ε) < x1 ∧ x1 < X0 :=
    exists_between (by
      rcases le_or_gt 0 (X0 - ε) with h | h
      · rw [max_eq_right h]; linarith [hX0.1]
      · rw [max_eq_left (le_of_lt h)]; linarith [hX0.1])
  obtain ⟨x1, hx1a, hx1b⟩ := hx1ex
  have hx2ex : ∃ x2 : ℝ, X0 < x2 ∧ x2 < min 1 (X0 + ε) :=
    exists_between (by
      rcases le_or_gt 1 (X0 + ε) with h | h
      · rw [min_eq_left h]; linarith [hX0.2.1]
      · rw [min_eq_right (le_of_lt h)]; linarith [hX0.2.1])
  obtain ⟨x2, hx2a, hx2b⟩ := hx2ex
  have hx1pos : 0 < x1 := lt_of_le_of_lt (le_max_left _ _) hx1a
  have hx1lt1 : x1 < 1 := by linarith [hX0.2.1]
  have hx2pos : 0 < x2 := by linarith [hX0.1]
  have hx2lt1 : x2 < 1 := lt_of_lt_of_le hx2b (min_le_left _ _)
  have hanti := lensMinus_strictAntiOn (p := p) hp
  have hx1mem : x1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx1pos, hx1lt1⟩
  have hx2mem : x2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx2pos, hx2lt1⟩
  have hX0mem : X0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hX0.1, hX0.2.1⟩
  have hg2_lt : x2 ^ (-p) - x2 < R0 := by
    have hthis := hanti hX0mem hx2mem hx2a
    change x2 ^ (-p) - x2 < X0 ^ (-p) - X0 at hthis
    rw [hgX0] at hthis
    exact hthis
  have hg1_gt : R0 < x1 ^ (-p) - x1 := by
    have hthis := hanti hx1mem hX0mem hx1b
    change X0 ^ (-p) - X0 < x1 ^ (-p) - x1 at hthis
    rw [hgX0] at hthis
    exact hthis
  set δ : ℝ := min (R0 - (x2 ^ (-p) - x2)) ((x1 ^ (-p) - x1) - R0) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) (by linarith)
  refine ⟨δ, hδpos, ?_⟩
  intro R hR
  rw [Real.dist_eq] at hR ⊢
  have hRlt : |R - R0| < δ := hR
  have hδ1 : δ ≤ R0 - (x2 ^ (-p) - x2) := min_le_left _ _
  have hδ2 : δ ≤ (x1 ^ (-p) - x1) - R0 := min_le_right _ _
  have habs := abs_sub_lt_iff.mp hRlt
  have hRgt : R > R0 - δ := by linarith [habs.2]
  have hRlt' : R < R0 + δ := by linarith [habs.1]
  have hRpos : 0 < R := by
    have hge : R0 - δ ≥ x2 ^ (-p) - x2 := by linarith
    have hgpos : 0 < x2 ^ (-p) - x2 := lensMinus_pos hp hx2pos hx2lt1
    linarith
  have hRgt2 : x2 ^ (-p) - x2 < R := by linarith
  have hRlt1 : R < x1 ^ (-p) - x1 := by linarith
  have hXR := Xroot_spec hp hRpos
  have hXRmem : Xroot p R ∈ Set.Ioo (0 : ℝ) 1 := ⟨hXR.1, hXR.2.1⟩
  have hXR_eq : (Xroot p R) ^ (-p) - Xroot p R = R := hXR.2.2
  have hx1lt : x1 < Xroot p R := by
    rcases lt_trichotomy x1 (Xroot p R) with h | h | h
    · exact h
    · exfalso; rw [← h] at hXR_eq; linarith
    · exfalso
      have hthis := hanti hXRmem hx1mem h
      change x1 ^ (-p) - x1 < (Xroot p R) ^ (-p) - Xroot p R at hthis
      rw [hXR_eq] at hthis
      linarith
  have hXRltx2 : Xroot p R < x2 := by
    rcases lt_trichotomy (Xroot p R) x2 with h | h | h
    · exact h
    · exfalso; rw [h] at hXR_eq; linarith
    · exfalso
      have hthis := hanti hx2mem hXRmem h
      change (Xroot p R) ^ (-p) - Xroot p R < x2 ^ (-p) - x2 at hthis
      rw [hXR_eq] at hthis
      linarith
  rw [abs_lt]
  constructor
  · rw [hX0def]
    have := lt_of_le_of_lt (le_max_right _ _) hx1a
    linarith
  · rw [hX0def]
    have := lt_of_lt_of_le hx2b (min_le_right _ _)
    linarith

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma hasDerivAt_Yroot {p : ℝ} (hp : 0 < p) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (Yroot p) (1 / (1 + p * (Yroot p R) ^ (-(p + 1)))) R := by
  set Y : ℝ := Yroot p R with hYdef
  have hY := Yroot_spec hp hR
  have hYpos : 0 < Y := by linarith [hY.1]
  have hf_strict : HasStrictDerivAt (fun y : ℝ => y - y ^ (-p))
      (1 + p * Y ^ (-(p + 1))) Y := by
    have h1 : HasStrictDerivAt (fun y : ℝ => y) 1 Y := hasStrictDerivAt_id Y
    have h2 : HasStrictDerivAt (fun y : ℝ => y ^ (-p)) (-p * Y ^ (-p - 1)) Y :=
      Real.hasStrictDerivAt_rpow_const_of_ne (ne_of_gt hYpos) (-p)
    have hexp : -p - 1 = -(p + 1) := by ring
    rw [hexp] at h2
    have h3 := h1.sub h2
    have hder : (1 : ℝ) - (-p * Y ^ (-(p + 1))) = 1 + p * Y ^ (-(p + 1)) := by ring
    rwa [hder] at h3
  have hf'_ne : (1 + p * Y ^ (-(p + 1))) ≠ 0 := by
    have hpos : 0 < p * Y ^ (-(p + 1)) := mul_pos hp (Real.rpow_pos_of_pos hYpos _)
    linarith
  have hcont : ContinuousAt (Yroot p) R := continuousAt_Yroot hp hR
  have hevent : ∀ᶠ y in 𝓝 R, (fun y : ℝ => y - y ^ (-p)) (Yroot p y) = y := by
    filter_upwards [Ioi_mem_nhds hR] with y hy
    exact (Yroot_spec hp hy).2
  have h := HasStrictDerivAt.of_local_left_inverse hcont hf_strict hf'_ne hevent
  have hinv : (1 + p * Y ^ (-(p + 1)))⁻¹ = 1 / (1 + p * Y ^ (-(p + 1))) := by
    rw [one_div]
  rw [← hinv]
  exact h.hasDerivAt

lemma hasDerivAt_Xroot {p : ℝ} (hp : 0 < p) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (Xroot p) (-(1 / (1 + p * (Xroot p R) ^ (-(p + 1))))) R := by
  set X : ℝ := Xroot p R with hXdef
  have hX := Xroot_spec hp hR
  have hXpos : 0 < X := hX.1
  have hf_strict : HasStrictDerivAt (fun x : ℝ => x ^ (-p) - x)
      (-(1 + p * X ^ (-(p + 1)))) X := by
    have h1 : HasStrictDerivAt (fun x : ℝ => x ^ (-p)) (-p * X ^ (-p - 1)) X :=
      Real.hasStrictDerivAt_rpow_const_of_ne (ne_of_gt hXpos) (-p)
    have h2 : HasStrictDerivAt (fun x : ℝ => x) 1 X := hasStrictDerivAt_id X
    have hexp : -p - 1 = -(p + 1) := by ring
    rw [hexp] at h1
    have h3 := h1.sub h2
    have hder : (-p * X ^ (-(p + 1))) - 1 = -(1 + p * X ^ (-(p + 1))) := by ring
    rwa [hder] at h3
  have hf'_ne : (-(1 + p * X ^ (-(p + 1)))) ≠ 0 := by
    have hpos : 0 < p * X ^ (-(p + 1)) := mul_pos hp (Real.rpow_pos_of_pos hXpos _)
    linarith
  have hcont : ContinuousAt (Xroot p) R := continuousAt_Xroot hp hR
  have hevent : ∀ᶠ y in 𝓝 R, (fun x : ℝ => x ^ (-p) - x) (Xroot p y) = y := by
    filter_upwards [Ioi_mem_nhds hR] with y hy
    exact (Xroot_spec hp hy).2.2
  have h := HasStrictDerivAt.of_local_left_inverse hcont hf_strict hf'_ne hevent
  have hinv : (-(1 + p * X ^ (-(p + 1))))⁻¹ =
      -(1 / (1 + p * X ^ (-(p + 1)))) := by
    rw [inv_neg, one_div]
  rw [← hinv]
  exact h.hasDerivAt

end
end FractionalLens

namespace FractionalLens

noncomputable section

/-- The auxiliary function `φ_p(t) = t^d/(t^{d+1}+d)` (for `p=d`). -/
def phi (d : ℕ) (t : ℝ) : ℝ := t ^ d / (t ^ (d + 1) + (d : ℝ))

lemma pow_mul_rpow_neg_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x ^ n * x ^ (-(n : ℝ)) = 1 := by
  rw [← Real.rpow_natCast x n, ← Real.rpow_add hx]
  have : (n : ℝ) + -(n : ℝ) = 0 := by ring
  rw [this, Real.rpow_zero]

lemma rpow_neg_nat_mul_pow {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x ^ (-(n : ℝ)) * x ^ n = 1 := by
  rw [mul_comm, pow_mul_rpow_neg_nat hx n]

lemma bracket_identity (d : ℕ) (hd : 2 ≤ d) {Y X R : ℝ} (hYpos : 0 < Y) (hXpos : 0 < X)
    (hYR : Y - Y ^ (-(d : ℝ)) = R) (hXR : X ^ (-(d : ℝ)) - X = R)
    (hYrel : Y ^ (-(d : ℝ)) = Y * Y ^ (-1 + -(d : ℝ)))
    (hXrel : X ^ (-(d : ℝ)) = X * X ^ (-1 + -(d : ℝ)))
    (hYpowq : Y ^ (d + 1) * Y ^ (-1 + -(d : ℝ)) = 1)
    (hXpowq : X ^ (d + 1) * X ^ (-1 + -(d : ℝ)) = 1) :
    R * (Y ^ (d - 1) * (1 + (d : ℝ) * Y ^ (-1 + -(d : ℝ)))⁻¹ +
        X ^ (d - 1) * (1 + (d : ℝ) * X ^ (-1 + -(d : ℝ)))⁻¹) - (Y ^ d - X ^ d) =
      ((d : ℝ) + 1) * (phi d X - phi d Y) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set uY : ℝ := Y ^ (-1 + -(d : ℝ)) with huY
  set uX : ℝ := X ^ (-1 + -(d : ℝ)) with huX
  have hRY : R = Y * (1 - uY) := by
    rw [← hYR, hYrel]
    ring
  have hRX : R = X * (uX - 1) := by
    rw [← hXR, hXrel]
    ring
  have huYpos : 0 < uY := by rw [huY]; exact Real.rpow_pos_of_pos hYpos _
  have huXpos : 0 < uX := by rw [huX]; exact Real.rpow_pos_of_pos hXpos _
  have hAdenY : 1 + (d : ℝ) * uY ≠ 0 := by
    have hpos : 0 < (d : ℝ) * uY := mul_pos hdpos huYpos
    linarith
  have hAdenX : 1 + (d : ℝ) * uX ≠ 0 := by
    have hpos : 0 < (d : ℝ) * uX := mul_pos hdpos huXpos
    linarith
  have hYq' : Y ^ (d + 1) * uY = 1 := by rwa [huY]
  have hXq' : X ^ (d + 1) * uX = 1 := by rwa [huX]
  have hYsplit : Y * Y ^ (d - 1) = Y ^ d := by
    calc Y * Y ^ (d - 1) = Y ^ (d - 1) * Y := by ring
      _ = Y ^ ((d - 1) + 1) := by rw [pow_succ]
      _ = Y ^ d := by rw [show (d - 1) + 1 = d by omega]
  have hXsplit : X * X ^ (d - 1) = X ^ d := by
    calc X * X ^ (d - 1) = X ^ (d - 1) * X := by ring
      _ = X ^ ((d - 1) + 1) := by rw [pow_succ]
      _ = X ^ d := by rw [show (d - 1) + 1 = d by omega]
  have hXden : X ^ (d + 1) + (d : ℝ) ≠ 0 := by positivity
  have hYden : Y ^ (d + 1) + (d : ℝ) ≠ 0 := by positivity
  have hphiX : phi d X = X ^ d * uX * (1 + (d : ℝ) * uX)⁻¹ := by
    rw [phi, div_eq_mul_inv]
    have h1 : (X ^ (d + 1) + (d : ℝ))⁻¹ = uX * (1 + (d : ℝ) * uX)⁻¹ := by
      have hmul : (X ^ (d + 1) + (d : ℝ)) * uX = 1 + (d : ℝ) * uX := by
        calc (X ^ (d + 1) + (d : ℝ)) * uX = X ^ (d + 1) * uX + (d : ℝ) * uX := by ring
          _ = 1 + (d : ℝ) * uX := by rw [hXq']
      field_simp [hXden, hAdenX]
      linarith [hmul]
    rw [h1]
    ring
  have hphiY : phi d Y = Y ^ d * uY * (1 + (d : ℝ) * uY)⁻¹ := by
    rw [phi, div_eq_mul_inv]
    have h1 : (Y ^ (d + 1) + (d : ℝ))⁻¹ = uY * (1 + (d : ℝ) * uY)⁻¹ := by
      have hmul : (Y ^ (d + 1) + (d : ℝ)) * uY = 1 + (d : ℝ) * uY := by
        calc (Y ^ (d + 1) + (d : ℝ)) * uY = Y ^ (d + 1) * uY + (d : ℝ) * uY := by ring
          _ = 1 + (d : ℝ) * uY := by rw [hYq']
      field_simp [hYden, hAdenY]
      linarith [hmul]
    rw [h1]
    ring
  rw [hphiX, hphiY]
  have hpartY : R * (Y ^ (d - 1) * (1 + (d : ℝ) * uY)⁻¹) =
      Y ^ d * (1 - uY) * (1 + (d : ℝ) * uY)⁻¹ := by
    rw [hRY]
    calc Y * (1 - uY) * (Y ^ (d - 1) * (1 + (d : ℝ) * uY)⁻¹)
        = (Y * Y ^ (d - 1)) * ((1 - uY) * (1 + (d : ℝ) * uY)⁻¹) := by ring
      _ = Y ^ d * (1 - uY) * (1 + (d : ℝ) * uY)⁻¹ := by rw [hYsplit]; ring
  have hpartX : R * (X ^ (d - 1) * (1 + (d : ℝ) * uX)⁻¹) =
      X ^ d * (uX - 1) * (1 + (d : ℝ) * uX)⁻¹ := by
    rw [hRX]
    calc X * (uX - 1) * (X ^ (d - 1) * (1 + (d : ℝ) * uX)⁻¹)
        = (X * X ^ (d - 1)) * ((uX - 1) * (1 + (d : ℝ) * uX)⁻¹) := by ring
      _ = X ^ d * (uX - 1) * (1 + (d : ℝ) * uX)⁻¹ := by rw [hXsplit]; ring
  rw [mul_add, hpartY, hpartX]
  field_simp [hAdenY, hAdenX]
  ring

lemma hasDerivAt_Mball_one (d : ℕ) (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun R : ℝ => Mball d 1 R)
      ((d : ℝ) * ((d : ℝ) + 1) / R ^ (d + 1) *
        (phi d (Xroot (d : ℝ) R) - phi d (Yroot (d : ℝ) R))) R := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp1 : pLens d 1 = (d : ℝ) := by unfold pLens; norm_num
  set Y : ℝ := Yroot (d : ℝ) R with hYdef
  set X : ℝ := Xroot (d : ℝ) R with hXdef
  have hYspec := Yroot_spec hdpos hR
  have hXspec := Xroot_spec hdpos hR
  have hYpos : 0 < Y := by linarith [hYspec.1]
  have hXpos : 0 < X := hXspec.1
  have hY' : HasDerivAt (Yroot (d : ℝ)) (1 / (1 + (d : ℝ) * Y ^ (-((d : ℝ) + 1)))) R := by
    simpa [hYdef] using hasDerivAt_Yroot (p := (d : ℝ)) hdpos hR
  have hX' : HasDerivAt (Xroot (d : ℝ)) (-(1 / (1 + (d : ℝ) * X ^ (-((d : ℝ) + 1))))) R := by
    simpa [hXdef] using hasDerivAt_Xroot (p := (d : ℝ)) hdpos hR
  have hYpow : HasDerivAt (fun R : ℝ => (Yroot (d : ℝ) R) ^ d)
      ((d : ℝ) * Y ^ (d - 1) *
        (1 / (1 + (d : ℝ) * Y ^ (-((d : ℝ) + 1))))) R := by
    have hcomp := hY'.pow d
    have hfun : ((Yroot (d : ℝ)) ^ d : ℝ → ℝ) = (fun r : ℝ => (Yroot (d : ℝ) r) ^ d) := by
      funext r
      simp [Pi.pow_apply]
    rw [hfun] at hcomp
    simpa [hYdef] using hcomp
  have hXpow : HasDerivAt (fun R : ℝ => (Xroot (d : ℝ) R) ^ d)
      ((d : ℝ) * X ^ (d - 1) *
        (-(1 / (1 + (d : ℝ) * X ^ (-((d : ℝ) + 1)))))) R := by
    have hcomp := hX'.pow d
    have hfun : ((Xroot (d : ℝ)) ^ d : ℝ → ℝ) = (fun r : ℝ => (Xroot (d : ℝ) r) ^ d) := by
      funext r
      simp [Pi.pow_apply]
    rw [hfun] at hcomp
    simpa [hXdef] using hcomp
  have hA : HasDerivAt (fun R : ℝ => (Yroot (d : ℝ) R) ^ d - (Xroot (d : ℝ) R) ^ d)
      ((d : ℝ) * Y ^ (d - 1) * (1 / (1 + (d : ℝ) * Y ^ (-((d : ℝ) + 1)))) -
        (d : ℝ) * X ^ (d - 1) * (-(1 / (1 + (d : ℝ) * X ^ (-((d : ℝ) + 1)))))) R :=
    hYpow.sub hXpow
  have hden : HasDerivAt (fun R : ℝ => R ^ d) ((d : ℝ) * R ^ (d - 1)) R := by
    simpa using hasDerivAt_pow d R
  have hq := hA.div hden (by positivity : R ^ d ≠ 0)
  have heq : (fun r : ℝ => ((Yroot (d : ℝ) r) ^ d - (Xroot (d : ℝ) r) ^ d) / r ^ d) =ᶠ[𝓝 R]
      (fun r : ℝ => Mball d 1 r) := by
    filter_upwards [Ioi_mem_nhds hR] with r hr
    have hm := Mball_eq_ball_formula d 1 hd (by rw [hp1]; exact hdpos) hr
    rw [hm, hp1]
  let Aval : ℝ := (Yroot (d : ℝ) R) ^ d - (Xroot (d : ℝ) R) ^ d
  let Aprime : ℝ :=
      (d : ℝ) * Y ^ (d - 1) * (1 + (d : ℝ) * Y ^ (-1 + -(d : ℝ)))⁻¹ +
        (d : ℝ) * X ^ (d - 1) * (1 + (d : ℝ) * X ^ (-1 + -(d : ℝ)))⁻¹
  have hq' : HasDerivAt
      (fun r : ℝ => ((Yroot (d : ℝ) r) ^ d - (Xroot (d : ℝ) r) ^ d) / r ^ d)
      ((Aprime * R ^ d - Aval * ((d : ℝ) * R ^ (d - 1))) / (R ^ d) ^ 2) R := by
    have hfun : ((fun R : ℝ => (Yroot (d : ℝ) R) ^ d - (Xroot (d : ℝ) R) ^ d) /
        (fun R : ℝ => R ^ d)) =
        (fun r : ℝ => ((Yroot (d : ℝ) r) ^ d - (Xroot (d : ℝ) r) ^ d) / r ^ d) := by
      funext r; rfl
    rw [hfun] at hq
    simpa [Aval, Aprime, hYdef, hXdef] using hq
  have hMderiv := hq'.congr_of_eventuallyEq heq.symm
  refine hMderiv.congr_deriv ?_
  -- algebraic identity for the derivative value
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  have hRne : R ≠ 0 := ne_of_gt hR
  have hYR : Y - Y ^ (-(d : ℝ)) = R := by simpa [hYdef] using hYspec.2
  have hXR : X ^ (-(d : ℝ)) - X = R := by simpa [hXdef] using hXspec.2.2
  have hqexp : (-1 + -(d : ℝ)) = -((d : ℝ) + 1) := by ring
  have hAdenY : 1 + (d : ℝ) * Y ^ (-1 + -(d : ℝ)) ≠ 0 := by
    have hpos : 0 < (d : ℝ) * Y ^ (-1 + -(d : ℝ)) :=
      mul_pos hdpos (Real.rpow_pos_of_pos hYpos _)
    linarith
  have hAdenX : 1 + (d : ℝ) * X ^ (-1 + -(d : ℝ)) ≠ 0 := by
    have hpos : 0 < (d : ℝ) * X ^ (-1 + -(d : ℝ)) :=
      mul_pos hdpos (Real.rpow_pos_of_pos hXpos _)
    linarith
  have hYpowq : Y ^ (d + 1) * Y ^ (-1 + -(d : ℝ)) = 1 := by
    have := pow_mul_rpow_neg_nat hYpos (d + 1)
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by norm_num
    rw [hcast, ← hqexp] at this
    exact this
  have hXpowq : X ^ (d + 1) * X ^ (-1 + -(d : ℝ)) = 1 := by
    have := pow_mul_rpow_neg_nat hXpos (d + 1)
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by norm_num
    rw [hcast, ← hqexp] at this
    exact this
  have hYpowd : Y ^ d * Y ^ (-(d : ℝ)) = 1 := by
    simpa using pow_mul_rpow_neg_nat hYpos d
  have hXpowd : X ^ d * X ^ (-(d : ℝ)) = 1 := by
    simpa using pow_mul_rpow_neg_nat hXpos d
  have hYrel : Y ^ (-(d : ℝ)) = Y * Y ^ (-1 + -(d : ℝ)) := by
    calc Y ^ (-(d : ℝ)) = Y ^ (1 + (-1 + -(d : ℝ))) := by congr 1; ring
      _ = Y ^ (1 : ℝ) * Y ^ (-1 + -(d : ℝ)) := by rw [Real.rpow_add hYpos]
      _ = Y * Y ^ (-1 + -(d : ℝ)) := by rw [Real.rpow_one]
  have hXrel : X ^ (-(d : ℝ)) = X * X ^ (-1 + -(d : ℝ)) := by
    calc X ^ (-(d : ℝ)) = X ^ (1 + (-1 + -(d : ℝ))) := by congr 1; ring
      _ = X ^ (1 : ℝ) * X ^ (-1 + -(d : ℝ)) := by rw [Real.rpow_add hXpos]
      _ = X * X ^ (-1 + -(d : ℝ)) := by rw [Real.rpow_one]
  have hZ := bracket_identity d hd hYpos hXpos hYR hXR hYrel hXrel hYpowq hXpowq
  let Z : ℝ := Y ^ (d - 1) * (1 + (d : ℝ) * Y ^ (-1 + -(d : ℝ)))⁻¹ +
        X ^ (d - 1) * (1 + (d : ℝ) * X ^ (-1 + -(d : ℝ)))⁻¹
  have hZ' : R * Z - (Y ^ d - X ^ d) = ((d : ℝ) + 1) * (phi d X - phi d Y) := by
    simpa [Z] using hZ
  have hAval_eq : Aval = Y ^ d - X ^ d := by simp [Aval, hYdef, hXdef]
  have hAprime_eq : Aprime = (d : ℝ) * Z := by
    simp only [Aprime, Z]
    ring
  rw [hAprime_eq, hAval_eq]
  have hRdm : R ^ d = R ^ (d - 1) * R := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
  have hpow2 : (R ^ d) ^ 2 = R ^ (d + 1) * R ^ (d - 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hRdpos : 0 < R ^ d := by positivity
  have hRd1pos : 0 < R ^ (d + 1) := by positivity
  have hRdm1pos : 0 < R ^ (d - 1) := by positivity
  rw [hpow2]
  have hnum : (d : ℝ) * Z * R ^ d - (Y ^ d - X ^ d) * ((d : ℝ) * R ^ (d - 1)) =
      (d : ℝ) * R ^ (d - 1) * (R * Z - (Y ^ d - X ^ d)) := by
    rw [hRdm]
    ring
  rw [hnum]
  have hgoal : ((d : ℝ) * R ^ (d - 1) * (R * Z - (Y ^ d - X ^ d))) /
        (R ^ (d + 1) * R ^ (d - 1)) =
      (d : ℝ) * ((d : ℝ) + 1) / R ^ (d + 1) * (phi d X - phi d Y) := by
    rw [hZ']
    field_simp [hRne, hRd1pos.ne', hRdm1pos.ne']
  exact hgoal

end
end FractionalLens

namespace FractionalLens

noncomputable section

def phiCritical (d : ℕ) : ℝ := (d : ℝ) ^ (2 / ((d : ℝ) + 1))

lemma phiCritical_gt_one (d : ℕ) (hd : 2 ≤ d) : 1 < phiCritical d := by
  unfold phiCritical
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hpos : 0 < 2 / ((d : ℝ) + 1) := by positivity
  have h := Real.rpow_lt_rpow (x := (1 : ℝ)) (y := (d : ℝ)) (z := 2 / ((d : ℝ) + 1))
    zero_le_one hd1 hpos
  simpa using h

lemma phiCritical_pow (d : ℕ) (hd : 2 ≤ d) : (phiCritical d) ^ (d + 1) = (d : ℝ) ^ 2 := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [← Real.rpow_natCast (phiCritical d) (d + 1)]
  unfold phiCritical
  rw [← Real.rpow_mul (le_of_lt hdpos)]
  have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by norm_num
  rw [hcast]
  have hne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hexp : 2 / ((d : ℝ) + 1) * ((d : ℝ) + 1) = 2 := by field_simp
  rw [hexp]
  norm_num [Real.rpow_natCast]

lemma hasDerivAt_phi (d : ℕ) (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phi d) (t ^ (d - 1) * ((d : ℝ) ^ 2 - t ^ (d + 1)) /
      (t ^ (d + 1) + (d : ℝ)) ^ 2) t := by
  have hd1 : 1 ≤ d := by omega
  have hden_ne : t ^ (d + 1) + (d : ℝ) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ => t ^ d) ((d : ℝ) * t ^ (d - 1)) t := by
    simpa using hasDerivAt_pow d t
  have hden : HasDerivAt (fun t : ℝ => t ^ (d + 1) + (d : ℝ))
      (((d + 1 : ℕ) : ℝ) * t ^ d) t := by
    have h := (hasDerivAt_pow (d + 1) t).add_const (d : ℝ)
    simpa using h
  have hq := hnum.div hden hden_ne
  have hfun : ((fun t : ℝ => t ^ d) / (fun t : ℝ => t ^ (d + 1) + (d : ℝ))) = phi d := by
    funext s
    rfl
  rw [hfun] at hq
  refine hq.congr_deriv ?_
  have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by norm_num
  rw [hcast]
  have hsplit : t ^ d = t ^ (d - 1) * t := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
  have hmul : t ^ d * t ^ d = t ^ (d - 1) * t ^ (d + 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  field_simp [hden_ne]
  have hsq : (t ^ d) ^ 2 = t ^ (d - 1) * t ^ (d + 1) := by
    rw [sq, hmul]
  rw [hsq]
  ring

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma phi_strictMonoOn_Icc (d : ℕ) (hd : 2 ≤ d) :
    StrictMonoOn (phi d) (Set.Icc (0 : ℝ) (phiCritical d)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have htstar1 : 1 < phiCritical d := phiCritical_gt_one d hd
  have htstar0 : 0 < phiCritical d := by linarith
  have hcont : ContinuousOn (phi d) (Set.Icc (0 : ℝ) (phiCritical d)) := by
    unfold phi
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuous_id.pow d).continuousOn
    · exact ((continuous_id.pow (d + 1)).add continuous_const).continuousOn
    · intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hpow : 0 ≤ t ^ (d + 1) := pow_nonneg ht0 _
      positivity
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) (phiCritical d)) hcont ?_
  intro t ht
  rw [interior_Icc] at ht
  have htpos : 0 < t := ht.1
  have htlt : t < phiCritical d := ht.2
  have hderiv := (hasDerivAt_phi d hd htpos).deriv
  rw [hderiv]
  have hpowlt : t ^ (d + 1) < (phiCritical d) ^ (d + 1) := by
    apply pow_lt_pow_left₀ htlt (le_of_lt htpos)
    omega
  rw [phiCritical_pow d hd] at hpowlt
  have hdiff : 0 < (d : ℝ) ^ 2 - t ^ (d + 1) := by linarith
  have hnumpos : 0 < t ^ (d - 1) * ((d : ℝ) ^ 2 - t ^ (d + 1)) := by
    have : 0 < t ^ (d - 1) := by positivity
    positivity
  have hdenpos : 0 < (t ^ (d + 1) + (d : ℝ)) ^ 2 := by
    have : 0 < t ^ (d + 1) + (d : ℝ) := by positivity
    positivity
  exact div_pos hnumpos hdenpos

lemma phi_X_lt_phi_Y (d : ℕ) (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    phi d (Xroot (d : ℝ) R) < phi d (Yroot (d : ℝ) R) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set X : ℝ := Xroot (d : ℝ) R with hXdef
  set Y : ℝ := Yroot (d : ℝ) R with hYdef
  have hX := Xroot_spec hdpos hR
  have hY := Yroot_spec hdpos hR
  have htstar1 : 1 < phiCritical d := phiCritical_gt_one d hd
  have htstar0 : 0 < phiCritical d := by linarith
  have hXpos : 0 < X := hX.1
  have hX1 : X < 1 := hX.2.1
  have hY1 : 1 < Y := hY.1
  have hYpos : 0 < Y := by linarith
  have hXY : X < Y := by linarith
  by_cases hYle : Y ≤ phiCritical d
  · have hXmem : X ∈ Set.Icc (0 : ℝ) (phiCritical d) := ⟨le_of_lt hXpos, by linarith⟩
    have hYmem : Y ∈ Set.Icc (0 : ℝ) (phiCritical d) := ⟨le_of_lt hYpos, hYle⟩
    exact ((phi_strictMonoOn_Icc d hd).lt_iff_lt hXmem hYmem).2 hXY
  · push_neg at hYle
    -- Case Y > t*: show phi(X) < 1/(dR) < phi(Y)
    have hXlt : X < R ^ (-(1 / (d : ℝ))) := by
      have := Xroot_lt_inv_rpow (p := (d : ℝ)) hdpos hR
      simpa [hXdef] using this
    have hXpow_lt : X ^ d < R ^ (-1 : ℝ) := by
      have hbasepos : 0 < R ^ (-(1 / (d : ℝ))) := Real.rpow_pos_of_pos hR _
      have h1 : X ^ d < (R ^ (-(1 / (d : ℝ)))) ^ d :=
        pow_lt_pow_left₀ hXlt (le_of_lt hXpos) (by omega : d ≠ 0)
      have h2 : (R ^ (-(1 / (d : ℝ)))) ^ d = R ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hR)]
        congr 1
        field_simp
      rwa [h2] at h1
    have hXterm : phi d X < 1 / ((d : ℝ) * R) := by
      unfold phi
      have hdenX : 0 < X ^ (d + 1) + (d : ℝ) := by positivity
      have hden_gt : (d : ℝ) < X ^ (d + 1) + (d : ℝ) := by
        have : 0 < X ^ (d + 1) := by positivity
        linarith
      have h1 : X ^ d / (X ^ (d + 1) + (d : ℝ)) ≤ X ^ d / (d : ℝ) := by
        apply div_le_div_of_nonneg_left (le_of_lt (by positivity : 0 < X ^ d)) hdpos hden_gt.le
      have h2 : X ^ d / (d : ℝ) < R ^ (-1 : ℝ) / (d : ℝ) := by
        exact div_lt_div_of_pos_right hXpow_lt hdpos
      have h3 : R ^ (-1 : ℝ) / (d : ℝ) = 1 / ((d : ℝ) * R) := by
        rw [Real.rpow_neg (le_of_lt hR), Real.rpow_one]
        field_simp
      linarith
    have hYterm : 1 / ((d : ℝ) * R) < phi d Y := by
      -- cross multiply
      have hYpow_gt : (d : ℝ) ^ 2 < Y ^ (d + 1) := by
        have h1 : (phiCritical d) ^ (d + 1) < Y ^ (d + 1) := by
          apply pow_lt_pow_left₀ hYle (le_of_lt htstar0)
          omega
        rw [phiCritical_pow d hd] at h1
        exact h1
      have hkey : 2 * (d : ℝ) < ((d : ℝ) - 1) * Y ^ (d + 1) := by
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        have hdm1 : 0 < (d : ℝ) - 1 := by linarith
        have hbase : ((d : ℝ) - 1) * (d : ℝ) ^ 2 ≥ 2 * (d : ℝ) := by nlinarith [sq_nonneg ((d : ℝ) - 2)]
        nlinarith [mul_lt_mul_of_pos_left hYpow_gt hdm1]
      have hYpowd : Y ^ d * Y ^ (-(d : ℝ)) = 1 := by
        simpa using pow_mul_rpow_neg_nat hYpos d
      have hRY : (d : ℝ) * R * Y ^ d = (d : ℝ) * Y ^ (d + 1) - (d : ℝ) := by
        have hRval : R = Y - Y ^ (-(d : ℝ)) := by linarith [hY.2]
        rw [hRval]
        have hsplit : Y * Y ^ d = Y ^ (d + 1) := by
          rw [pow_succ]
          ring
        calc (d : ℝ) * (Y - Y ^ (-(d : ℝ))) * Y ^ d
            = (d : ℝ) * (Y * Y ^ d - Y ^ (-(d : ℝ)) * Y ^ d) := by ring
          _ = (d : ℝ) * (Y * Y ^ d - 1) := by
              have : Y ^ (-(d : ℝ)) * Y ^ d = 1 := by rwa [mul_comm] at hYpowd
              rw [this]
          _ = (d : ℝ) * (Y ^ (d + 1) - 1) := by rw [hsplit]
          _ = (d : ℝ) * Y ^ (d + 1) - (d : ℝ) := by ring
      have hcross : Y ^ (d + 1) + (d : ℝ) < (d : ℝ) * R * Y ^ d := by
        rw [hRY]; linarith
      have hdenY : 0 < Y ^ (d + 1) + (d : ℝ) := by positivity
      have hdRpos : 0 < (d : ℝ) * R := mul_pos hdpos hR
      have hYdpos : 0 < Y ^ d := by positivity
      unfold phi
      rw [div_lt_div_iff₀ hdRpos hdenY]
      -- goal: 1 * (Y^(d+1)+d) < Y^d * (d*R)
      rw [one_mul, mul_comm (Y ^ d)]
      exact hcross
    exact lt_trans hXterm hYterm

end
end FractionalLens

namespace FractionalLens

noncomputable section

lemma isLittleO_tendsto_zero {f h : ℝ → ℝ} (hf : f =o[atTop] h)
    (hh : Tendsto h atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hh ⊢
  intro ε hε
  have hfo := (Asymptotics.isLittleO_iff.mp hf) (c := 1) zero_lt_one
  have hhe := hh ε hε
  filter_upwards [hfo, hhe] with R hfR hhR
  rw [Real.dist_eq] at hhR ⊢
  simp only [sub_zero] at hhR ⊢
  have h1 : ‖f R‖ ≤ 1 * ‖h R‖ := hfR
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  linarith

lemma deriv_Mball_one_neg (d : ℕ) (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    deriv (fun R : ℝ => Mball d 1 R) R < 0 := by
  have hder := hasDerivAt_Mball_one d hd hR
  rw [hder.deriv]
  have hphi := phi_X_lt_phi_Y d hd hR
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpref : 0 < (d : ℝ) * ((d : ℝ) + 1) / R ^ (d + 1) := by positivity
  have hdiff : phi d (Xroot (d : ℝ) R) - phi d (Yroot (d : ℝ) R) < 0 := by linarith
  exact mul_neg_of_pos_of_neg hpref hdiff

lemma Mball_one_strictAntiOn (d : ℕ) (hd : 2 ≤ d) :
    StrictAntiOn (fun R : ℝ => Mball d 1 R) (Set.Ioi (0 : ℝ)) := by
  have hdiff : DifferentiableOn ℝ (fun R : ℝ => Mball d 1 R) (Set.Ioi (0 : ℝ)) := by
    intro R hR
    exact (hasDerivAt_Mball_one d hd hR).differentiableAt.differentiableWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) hdiff.continuousOn ?_
  intro R hR
  rw [interior_Ioi] at hR
  exact deriv_Mball_one_neg d hd hR

lemma Mball_one_tendsto_one (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun R : ℝ => Mball d 1 R) atTop (𝓝 1) := by
  have hH := large_R_case_critical d hd
  have hlimh : Tendsto (fun R : ℝ => R ^ (-((d : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity : 0 < (d : ℝ) + 1)
  have hres_zero : Tendsto
      (fun R : ℝ => Mball d 1 R - (1 + ((d : ℝ) - 1) * R ^ (-((d : ℝ) + 1))))
      atTop (𝓝 0) := isLittleO_tendsto_zero hH hlimh
  have hcm : Tendsto (fun R : ℝ => ((d : ℝ) - 1) * R ^ (-((d : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using hlimh.const_mul ((d : ℝ) - 1)
  have hg : Tendsto (fun R : ℝ => 1 + ((d : ℝ) - 1) * R ^ (-((d : ℝ) + 1)))
      atTop (𝓝 1) := by
    simpa using hcm.const_add 1
  have hsum := hres_zero.add hg
  simpa using hsum

/-- **Proposition 5.2 (strict decay at `p=d`, i.e. `s=1`)**:
`M_{d,1}` is strictly decreasing on `(0,∞)` and `M_{d,1}(R) > 1` for every `R > 0`. -/
theorem proposition_5_2 (d : ℕ) (hd : 2 ≤ d) :
    StrictAntiOn (fun R : ℝ => Mball d 1 R) (Set.Ioi (0 : ℝ)) ∧
      ∀ R : ℝ, 0 < R → 1 < Mball d 1 R := by
  refine ⟨Mball_one_strictAntiOn d hd, ?_⟩
  intro R0 hR0
  have hanti := Mball_one_strictAntiOn d hd
  have htend := Mball_one_tendsto_one d hd
  have hle : 1 ≤ Mball d 1 R0 := by
    by_contra hlt
    push_neg at hlt
    set ε : ℝ := (1 - Mball d 1 R0) / 2 with hεdef
    have hεpos : 0 < ε := by rw [hεdef]; linarith
    have hev : ∀ᶠ R in atTop, |Mball d 1 R - 1| < ε := by
      have hmetric := (Metric.tendsto_nhds.mp htend) ε hεpos
      filter_upwards [hmetric] with R hR
      rwa [Real.dist_eq] at hR
    obtain ⟨R, hdist, hRgt⟩ := (hev.and (eventually_gt_atTop R0)).exists
    have hMR_gt : 1 - ε < Mball d 1 R := by
      have := (abs_lt.mp hdist).1
      linarith
    have hRmem : R ∈ Set.Ioi (0 : ℝ) := show (0 : ℝ) < R from by linarith
    have hMlt : Mball d 1 R < Mball d 1 R0 :=
      hanti (show R0 ∈ Set.Ioi (0 : ℝ) from hR0) hRmem hRgt
    rw [hεdef] at hMR_gt
    linarith
  have hne : Mball d 1 R0 ≠ 1 := by
    intro heq
    set R1 : ℝ := R0 + 1 with hR1def
    have hR1pos : 0 < R1 := by rw [hR1def]; linarith
    have hR1gt : R0 < R1 := by rw [hR1def]; linarith
    have hMR1_lt : Mball d 1 R1 < 1 := by
      have h := hanti (show R0 ∈ Set.Ioi (0 : ℝ) from hR0)
        (show R1 ∈ Set.Ioi (0 : ℝ) from hR1pos) hR1gt
      change Mball d 1 R1 < Mball d 1 R0 at h
      rw [heq] at h
      exact h
    set δ : ℝ := 1 - Mball d 1 R1 with hδdef
    have hδpos : 0 < δ := by rw [hδdef]; linarith
    have hev : ∀ᶠ R in atTop, |Mball d 1 R - 1| < δ / 2 := by
      have hmetric := (Metric.tendsto_nhds.mp htend) (δ / 2) (by linarith)
      filter_upwards [hmetric] with R hR
      rwa [Real.dist_eq] at hR
    obtain ⟨R, hdist, hRgt⟩ := (hev.and (eventually_gt_atTop R1)).exists
    have hMR_gt : 1 - δ / 2 < Mball d 1 R := by
      have := (abs_lt.mp hdist).1
      linarith
    have hRmem : R ∈ Set.Ioi (0 : ℝ) := show (0 : ℝ) < R from by linarith
    have hMR_lt : Mball d 1 R < Mball d 1 R1 :=
      hanti (show R1 ∈ Set.Ioi (0 : ℝ) from hR1pos) hRmem hRgt
    rw [hδdef] at hMR_gt
    linarith
  exact lt_of_le_of_ne hle (Ne.symm hne)

end
end FractionalLens

namespace FractionalLens

noncomputable section

/-- **Theorem 2.1 (transport identity)** with the paper's hypotheses
`d ≥ 2`, `0 < s ≤ d` (covering `0 < s < d` and the endpoint `s=d`). -/
theorem theorem_2_1 (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 < s) (hsd : s ≤ d)
    {I : ℝ → ℝ} (hI : ∀ u : ℝ, 0 ≤ I u)
    (hIp : IntegrableOn (fun y : ℝ => I (y - y ^ (-(pLens d s))) * y ^ (d - 1))
      (Set.Ioi (1 : ℝ)))
    (hIm : IntegrableOn (fun x : ℝ => I (x ^ (-(pLens d s)) - x) * x ^ (d - 1))
      (Set.Ioo (0 : ℝ) 1)) :
    (∫ u in Set.Ioi (0 : ℝ), I u * muTot d s u * u ^ (d - 1))
      = (∫ y in Set.Ioi (1 : ℝ), I (y - y ^ (-(pLens d s))) * y ^ (d - 1))
        + (∫ x in Set.Ioo (0 : ℝ) 1, I (x ^ (-(pLens d s)) - x) * x ^ (d - 1)) := by
  have hp : 0 < pLens d s := by unfold pLens; linarith
  exact transport_identity d s hp hIp hIm

/-- **Theorem 3.1 (exact centered-ball magnification)** with the paper's hypotheses
`d ≥ 2`, `0 < s ≤ d`. -/
theorem theorem_3_1 (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 < s) (hsd : s ≤ d)
    {R : ℝ} (hR : 0 < R) :
    Mball d s R =
      ((Yroot (pLens d s) R) ^ d - (Xroot (pLens d s) R) ^ d) / R ^ d := by
  have hp : 0 < pLens d s := by unfold pLens; linarith
  exact Mball_eq_ball_formula d s hd hp hR

/-- **Corollary 3.2 (annular sources)** with the paper's hypotheses. -/
theorem corollary_3_2 (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 < s) (hsd : s ≤ d)
    {R1 R2 : ℝ} (hR1 : 0 ≤ R1) (hR2 : 0 < R2) (h12 : R1 < R2) :
    Mannulus d s R1 R2 =
      (((Yroot (pLens d s) R2) ^ d - (Yroot (pLens d s) R1) ^ d) +
        ((Xroot (pLens d s) R1) ^ d - (Xroot (pLens d s) R2) ^ d)) /
        (R2 ^ d - R1 ^ d) := by
  have hp : 0 < pLens d s := by unfold pLens; linarith
  exact Mannulus_eq_formula d s hd hp hR1 hR2 h12

end
end FractionalLens

namespace FractionalLens

noncomputable section

/-- Algebraic core of the small-`R` expansion (Theorem 4.1): the inverse-function Taylor
coefficients `a_1,a_2,a_3` and the resulting coefficients `A = 2d a_1`,
`B = 2d a_3 + 2d(d-1)a_1 a_2 + d(d-1)(d-2)/3 a_1^3`, and `B/A`. -/
theorem small_R_coefficients (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : 0 < p) :
    let a1 : ℝ := 1 / (p + 1)
    let a2 : ℝ := p / (2 * (p + 1) ^ 2)
    let a3 : ℝ := p * (p - 1) / (3 * (p + 1) ^ 3)
    (p + 1) * a1 = 1 ∧
      a2 = p * a1 ^ 2 / 2 ∧
      a3 = p * (p - 1) * a1 ^ 3 / 3 ∧
      2 * (d : ℝ) * a1 = 2 * (d : ℝ) / (p + 1) ∧
      (2 * (d : ℝ) * a3 + 2 * (d : ℝ) * ((d : ℝ) - 1) * a1 * a2 +
          (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 3 * a1 ^ 3 =
        (d : ℝ) * ((d : ℝ) + p - 2) * ((d : ℝ) + 2 * p - 1) /
          (3 * (p + 1) ^ 3)) ∧
      ((2 * (d : ℝ) * a3 + 2 * (d : ℝ) * ((d : ℝ) - 1) * a1 * a2 +
          (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 3 * a1 ^ 3) /
          (2 * (d : ℝ) * a1) =
        (((d : ℝ) + p - 2) * ((d : ℝ) + 2 * p - 1)) / (6 * (p + 1) ^ 2)) := by
  intro a1 a2 a3
  have hp1 : p + 1 ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  dsimp only [a1, a2, a3]
  constructor
  · field_simp
  constructor
  · field_simp
  constructor
  · field_simp
  constructor
  · field_simp
  constructor
  · field_simp
    ring
  · field_simp [hd0]
    ring

/-- The partial derivative in `p` of the root pair `(Y_p,X_p)` at fixed `R` has the
signs used in the proof of Theorem 5.3 (`Y_p < 0`, `X_p > 0`, hence
`∂_p(Y^d - X^d) < 0`). -/
theorem dM_dp_partial_sign (d : ℕ) (hd : 2 ≤ d) {p Y X : ℝ} (hp : 0 < p)
    (hY : 1 < Y) (hX0 : 0 < X) (hX1 : X < 1) :
    let Yp : ℝ := -(Y ^ (-p) * Real.log Y) / (1 + p * Y ^ (-(p + 1)))
    let Xp : ℝ := -(X ^ (-p) * Real.log X) / (1 + p * X ^ (-(p + 1)))
    Yp < 0 ∧ 0 < Xp ∧
      (d : ℝ) * (Y ^ (d - 1) * Yp - X ^ (d - 1) * Xp) < 0 := by
  intro Yp Xp
  have hY0 : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hlogX : Real.log X < 0 := Real.log_neg hX0 hX1
  have hdenY : 0 < 1 + p * Y ^ (-(p + 1)) := by
    have : 0 < p * Y ^ (-(p + 1)) := mul_pos hp (Real.rpow_pos_of_pos hY0 _)
    linarith
  have hdenX : 0 < 1 + p * X ^ (-(p + 1)) := by
    have : 0 < p * X ^ (-(p + 1)) := mul_pos hp (Real.rpow_pos_of_pos hX0 _)
    linarith
  have hYneg : Yp < 0 := by
    dsimp only [Yp]
    have hnum : 0 < Y ^ (-p) * Real.log Y :=
      mul_pos (Real.rpow_pos_of_pos hY0 _) hlogY
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hdenY
  have hXpos : 0 < Xp := by
    dsimp only [Xp]
    have hnum : 0 < -(X ^ (-p) * Real.log X) := by
      have hprod : X ^ (-p) * Real.log X < 0 :=
        mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hX0 _) hlogX
      linarith
    exact div_pos hnum hdenX
  refine ⟨hYneg, hXpos, ?_⟩
  have hYterm : Y ^ (d - 1) * Yp < 0 := by
    have hpY : 0 < Y ^ (d - 1) := by positivity
    exact mul_neg_of_pos_of_neg hpY hYneg
  have hXterm : 0 < X ^ (d - 1) * Xp := by
    have hpX : 0 < X ^ (d - 1) := by positivity
    exact mul_pos hpX hXpos
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdiff : Y ^ (d - 1) * Yp - X ^ (d - 1) * Xp < 0 := by linarith
  exact mul_neg_of_pos_of_neg hdpos hdiff

/-- Abstract monotonicity reduction used in Theorem 5.3: if a magnification curve is
strictly decreasing in `p` and exceeds `1` at `p=d`, then it exceeds `1` for all
`0 < p ≤ d`. -/
theorem global_magnification_abstract (d : ℕ) (hd : 2 ≤ d) (M : ℝ → ℝ)
    (hanti : StrictAntiOn M (Set.Ioc (0 : ℝ) d))
    (hbase : 1 < M d) {p : ℝ} (hp0 : 0 < p) (hpd : p ≤ d) : 1 < M p := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpIoc : p ∈ Set.Ioc (0 : ℝ) d := ⟨hp0, hpd⟩
  have hdIoc : (d : ℝ) ∈ Set.Ioc (0 : ℝ) d := ⟨hdpos, le_rfl⟩
  rcases lt_or_eq_of_le hpd with hlt | heq
  · have hltM : M d < M p := hanti hpIoc hdIoc hlt
    linarith
  · rwa [heq]

end
end FractionalLens

/-! ### Axiom checks -/

#print axioms FractionalLens.transport_identity
#print axioms FractionalLens.theorem_2_1
#print axioms FractionalLens.Mball_eq_ball_formula
#print axioms FractionalLens.theorem_3_1
#print axioms FractionalLens.Mannulus_eq_formula
#print axioms FractionalLens.corollary_3_2
#print axioms FractionalLens.demagnification_radius
#print axioms FractionalLens.large_R_master
#print axioms FractionalLens.large_R_case_low
#print axioms FractionalLens.large_R_case_critical
#print axioms FractionalLens.large_R_case_high
#print axioms FractionalLens.proposition_5_2
#print axioms FractionalLens.small_R_coefficients
#print axioms FractionalLens.dM_dp_partial_sign
#print axioms FractionalLens.global_magnification_abstract
