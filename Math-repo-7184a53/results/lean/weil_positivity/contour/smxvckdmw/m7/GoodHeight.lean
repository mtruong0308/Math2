import CondAssembly
import BoundaryFromM8
import FourierDecay

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-! ## Good heights -/

/-- A height `T` is *good* if it stays at distance at least `1/T^2` from every zero
ordinate `|Im ρ|` of a nontrivial zero of `ζ`. -/
def GoodHeight (T : ℝ) : Prop :=
  ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → 1 / T ^ 2 ≤ |T - (|ρ.im|)|

lemma goodHeight_imp_not_exceptional {T : ℝ} (hT : 2 ≤ T) (h : GoodHeight T) :
    ¬ WeilHeight.ExceptionalHeight T := by
  rintro ⟨ρ, hρ, him⟩
  have h1 := h ρ hρ
  rw [him, sub_self, abs_zero] at h1
  have h2 : (0 : ℝ) < 1 / T ^ 2 := by positivity
  linarith

/-- Polynomial growth bound for `ζ'/ζ` on the strip `1/2 ≤ Re s ≤ c` at *good* heights. -/
def GoodHeightGrowthBound : Prop :=
  ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ,
    ∀ T : ℝ, 3 ≤ T → GoodHeight T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ C * T ^ A

/-! ## Good heights are dense at every fixed scale -/

lemma log_le_two_sqrt {T : ℝ} (hT : 1 ≤ T) : Real.log T ≤ 2 * Real.sqrt T := by
  have hsqrtpos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hT_eq : T = Real.sqrt T ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have h5 : Real.log T = 2 * Real.log (Real.sqrt T) := by
    rw [hT_eq, Real.log_pow]; norm_num
  have h6 : Real.log (Real.sqrt T) ≤ Real.sqrt T - 1 :=
    Real.log_le_sub_one_of_pos hsqrtpos
  rw [h5]; linarith

/-- For every `δ ∈ (0,1]` and every sufficiently large `T`, the interval `(T-δ, T+δ)`
contains a good height. -/
lemma exists_goodHeight_near (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N : ℝ, ∀ T : ℝ, N ≤ T →
      ∃ T' : ℝ, |T' - T| < δ ∧ 3 ≤ T' ∧ GoodHeight T' := by
  obtain ⟨Cz, hCzpos, hCz⟩ := TargetA.zeroCountingBound
  have hCznn : 0 ≤ Cz := hCzpos.le
  refine ⟨max 4 (max (2 * δ + 2) ((64 * Cz / δ) ^ 2 + 4)), fun T hT => ?_⟩
  have hT4 : 4 ≤ T := by
    have := hT; rw [max_le_iff] at this; exact this.1
  have hT2δ : 2 * δ + 2 ≤ T := by
    have h := hT; rw [max_le_iff] at h
    have h2 := h.2; rw [max_le_iff] at h2; exact h2.1
  have hTsq : (64 * Cz / δ) ^ 2 + 4 ≤ T := by
    have h := hT; rw [max_le_iff] at h
    have h2 := h.2; rw [max_le_iff] at h2; exact h2.2
  set S := WeilEF.zeroSet (T + δ + 2) with hSdef
  set B : Set ℝ := ⋃ ρ ∈ S, Set.Ioo (|ρ.im| - 4 / T ^ 2) (|ρ.im| + 4 / T ^ 2) with hBdef
  -- cardinality bound on S
  have hScard : (S.card : ℝ) ≤ Cz * (T + δ + 2) * Real.log (T + δ + 2) :=
    hCz (T + δ + 2) (by linarith)
  -- estimate |S| * 8/T^2 < 2 δ
  have hkey : (S.card : ℝ) * (8 / T ^ 2) < 2 * δ := by
    have hTpos : 0 < T := by linarith
    have h1 : T + δ + 2 ≤ 2 * T := by linarith
    have h2 : Real.log (T + δ + 2) ≤ 4 * Real.sqrt T := by
      have h2a : Real.log (T + δ + 2) ≤ Real.log (2 * T) :=
        Real.log_le_log (by linarith) h1
      have h2b : Real.log (2 * T) = Real.log 2 + Real.log T :=
        Real.log_mul (by norm_num) (by positivity)
      have h2c : Real.log 2 ≤ 2 * Real.sqrt T := by
        have := log_le_two_sqrt (T := 2) (by norm_num)
        have hsqrt2 : Real.sqrt 2 ≤ Real.sqrt T := Real.sqrt_le_sqrt (by linarith)
        nlinarith [Real.log_two_lt_d9]
      have h2d : Real.log T ≤ 2 * Real.sqrt T := log_le_two_sqrt (by linarith)
      linarith
    have hlogpos : 0 ≤ Real.log (T + δ + 2) := Real.log_nonneg (by linarith)
    have hSpos : 0 ≤ (T + δ + 2) * Real.log (T + δ + 2) := by positivity
    have hprod : (T + δ + 2) * Real.log (T + δ + 2) ≤ (2 * T) * (4 * Real.sqrt T) :=
      mul_le_mul h1 h2 hlogpos (by positivity)
    have hsqrtpos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
    have hTeq : T = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt (by linarith)).symm
    have hsqge : (64 * Cz / δ) ≤ Real.sqrt T := by
      have h7 : (64 * Cz / δ) ^ 2 ≤ T := by linarith
      have h8 : 0 ≤ 64 * Cz / δ := by positivity
      calc (64 * Cz / δ) = Real.sqrt ((64 * Cz / δ) ^ 2) := (Real.sqrt_sq h8).symm
        _ ≤ Real.sqrt T := Real.sqrt_le_sqrt h7
    have hstep1 : Cz * ((T + δ + 2) * Real.log (T + δ + 2)) ≤ Cz * ((2 * T) * (4 * Real.sqrt T)) :=
      mul_le_mul_of_nonneg_left hprod hCznn
    have hstep2 : Cz * ((2 * T) * (4 * Real.sqrt T)) * (8 / T ^ 2) = 64 * Cz / Real.sqrt T := by
      have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (by linarith)
      rw [eq_div_iff hsqrtpos.ne']
      have hTne : T ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt (by linarith)]
      ring
    have hstep3 : 64 * Cz / Real.sqrt T ≤ δ := by
      rw [div_le_iff₀ hsqrtpos]
      have := mul_le_mul_of_nonneg_left hsqge hδ0.le
      field_simp at this
      linarith
    have hstep4 : (S.card : ℝ) * (8 / T ^ 2) ≤
        Cz * ((T + δ + 2) * Real.log (T + δ + 2)) * (8 / T ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa [mul_assoc] using hScard
    have hstep5 : Cz * ((T + δ + 2) * Real.log (T + δ + 2)) * (8 / T ^ 2) ≤
        Cz * ((2 * T) * (4 * Real.sqrt T)) * (8 / T ^ 2) :=
      mul_le_mul_of_nonneg_right hstep1 (by positivity)
    rw [hstep2] at hstep5
    linarith
  -- every non-good T' in the window lies in B
  have hcover : ∀ T' ∈ Set.Ioo (T - δ) (T + δ), ¬ GoodHeight T' → T' ∈ B := by
    intro T' hT' hng
    have hT'lo : T - δ < T' := hT'.1
    have hT'hi : T' < T + δ := hT'.2
    have hT'3 : 3 ≤ T' := by linarith
    have hT'pos : 0 < T' := by linarith
    simp only [GoodHeight, not_forall, not_le] at hng
    obtain ⟨ρ, hρ, hlt⟩ := hng
    -- ρ lies in S
    have hρS : ρ ∈ S := by
      rw [hSdef, WeilEF.mem_zeroSet]
      refine ⟨?_, hρ⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre1 : |ρ.re| ≤ 1 := by
        have h1 := WeilZeroConv.nontrivialZero_re_lt_one hρ
        have h0 := WeilZeroConv.nontrivialZero_re_pos hρ
        rw [abs_le]; constructor <;> linarith
      have h2 : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
        calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ρ.re| + |ρ.im| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
      have him : |ρ.im| ≤ T + δ + 1 := by
        have h1 : |T' - (|ρ.im|)| < 1 / T' ^ 2 := hlt
        have h2 : 1 / T' ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        have h3 := abs_sub_le_iff.mp (le_of_lt h1)
        have h4 : |ρ.im| ≤ T' + 1 := by linarith [h3.2]
        linarith
      linarith
    -- and then T' ∈ B
    refine Set.mem_iUnion₂.mpr ⟨ρ, hρS, ?_⟩
    have h1 : |T' - (|ρ.im|)| < 1 / T' ^ 2 := hlt
    have hT'ge : T / 2 ≤ T' := by linarith
    have h2 : 1 / T' ^ 2 ≤ 4 / T ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg T']
    have h3 : |T' - (|ρ.im|)| < 4 / T ^ 2 := lt_of_lt_of_le h1 h2
    have h4 := abs_sub_lt_iff.mp h3
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  -- measure contradiction
  by_contra hno
  push Not at hno
  have hsub : Set.Ioo (T - δ) (T + δ) ⊆ B := by
    intro T' hT'
    have habs : |T' - T| < δ := by
      rw [abs_lt]
      exact ⟨by linarith [hT'.1], by linarith [hT'.2]⟩
    have h2 : 3 ≤ T' := by linarith [hT'.1]
    exact hcover T' hT' (hno T' habs h2)
  have hvolW : volume (Set.Ioo (T - δ) (T + δ)) = ENNReal.ofReal (2 * δ) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hvolB : volume B ≤ ENNReal.ofReal ((S.card : ℝ) * (8 / T ^ 2)) := by
    rw [hBdef]
    calc volume (⋃ ρ ∈ S, Set.Ioo (|ρ.im| - 4 / T ^ 2) (|ρ.im| + 4 / T ^ 2))
        ≤ ∑ ρ ∈ S, volume (Set.Ioo (|ρ.im| - 4 / T ^ 2) (|ρ.im| + 4 / T ^ 2)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ ρ ∈ S, ENNReal.ofReal (8 / T ^ 2) := by
          refine Finset.sum_congr rfl (fun ρ _ => ?_)
          rw [Real.volume_Ioo]; congr 1; ring
      _ = ENNReal.ofReal ((S.card : ℝ) * (8 / T ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : 0 ≤ (8 : ℝ) / T ^ 2 := by positivity
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hle : ENNReal.ofReal (2 * δ) ≤ ENNReal.ofReal ((S.card : ℝ) * (8 / T ^ 2)) := by
    calc ENNReal.ofReal (2 * δ) = volume (Set.Ioo (T - δ) (T + δ)) := hvolW.symm
      _ ≤ volume B := measure_mono hsub
      _ ≤ _ := hvolB
  have hfin : (S.card : ℝ) * (8 / T ^ 2) < 2 * δ := hkey
  have hle' : 2 * δ ≤ (S.card : ℝ) * (8 / T ^ 2) := by
    have := ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp hle
    linarith
  linarith

/-- For every `δ > 0` and every sufficiently large `T`, the interval `(T-δ, T+δ)`
contains a good height. -/
lemma exists_goodHeight_near' (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℝ, ∀ T : ℝ, N ≤ T →
      ∃ T' : ℝ, |T' - T| < δ ∧ 3 ≤ T' ∧ GoodHeight T' := by
  by_cases h : δ ≤ 1
  · exact exists_goodHeight_near δ hδ h
  · push Not at h
    obtain ⟨N, hN⟩ := exists_goodHeight_near 1 one_pos le_rfl
    refine ⟨N, fun T hT => ?_⟩
    obtain ⟨T', h1, h2, h3⟩ := hN T hT
    exact ⟨T', lt_trans h1 h, h2, h3⟩



/-! ## Bound on the horizontal correction at good heights -/

/-- Norm bound for a horizontal edge integral with arbitrary polynomial decay of `Φ`. -/
lemma norm_horizontal_integral_le_pow {g : ℝ → ℝ} (hg : EvenRealTest g)
    {a b D Y Cg : ℝ} (hab : a ≤ b) (hD : 0 ≤ D) (hCg : 0 ≤ Cg) (n : ℕ)
    (hPhi : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Phi g s‖ ≤ Cg / (1 + |s.im|) ^ n)
    (hlog : ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖logDeriv riemannZeta ((σ : ℂ) + (Y : ℂ) * I)‖ ≤ D) :
    ‖∫ x in a..b,
      (-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) *
        Phi g ((x : ℂ) + (Y : ℂ) * I)‖
      ≤ (b - a) * D * (Cg / (1 + |Y|) ^ n) := by
  have hbound : ∀ x ∈ Set.uIoc a b,
      ‖(-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) *
        Phi g ((x : ℂ) + (Y : ℂ) * I)‖ ≤ D * (Cg / (1 + |Y|) ^ n) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hxI : a ≤ x ∧ x ≤ b := ⟨le_of_lt hx.1, hx.2⟩
    have him : (((x : ℂ) + (Y : ℂ) * I).im) = Y := by simp
    have hre : (((x : ℂ) + (Y : ℂ) * I).re) = x := by simp
    calc ‖(-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) *
          Phi g ((x : ℂ) + (Y : ℂ) * I)‖
        = ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖ *
            ‖Phi g ((x : ℂ) + (Y : ℂ) * I)‖ := by rw [norm_mul, norm_neg]
      _ ≤ D * (Cg / (1 + |Y|) ^ n) := by
          apply mul_le_mul (hlog x hxI.1 hxI.2) _ (norm_nonneg _) hD
          have := hPhi ((x : ℂ) + (Y : ℂ) * I) (by simpa [hre] using hxI.1)
            (by simpa [hre] using hxI.2)
          simpa [him] using this
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |b - a| = b - a := abs_of_nonneg (by linarith)
  rw [hlen] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- From the good-height growth bound one gets `‖hcorrHalf g c T‖ ≤ M * T^(-e)` at good
heights, for some `M ≥ 0`, `e > 0`. -/
lemma exists_hcorrHalf_bound_goodheight {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (hG : GoodHeightGrowthBound) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ e : ℝ, 0 < e ∧ ∀ T : ℝ, 3 ≤ T → GoodHeight T →
      ‖hcorrHalf g c T‖ ≤ M * T ^ (-e) := by
  obtain ⟨C, hC, A, hbound⟩ := hG c hc
  obtain ⟨n, hn⟩ := exists_nat_gt (max A 0)
  have hAn : A < n := lt_of_le_of_lt (le_max_left A 0) hn
  have hn0 : 0 < n := by
    have h : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right A 0) hn
    exact_mod_cast h
  obtain ⟨Cg, hCg, hPhi⟩ := WeilFourier.exists_Phi_decay_strip_pow (g := g) hg (1 / 2) c n
  have hc' : (0 : ℝ) < c - 1 / 2 := by linarith
  refine ⟨2 * (c - 1 / 2) * C * Cg + 1, by positivity, (n : ℝ) - A, by linarith, fun T hT hgood => ?_⟩
  have hT0 : 0 ≤ T := by linarith
  have hTA : 0 ≤ T ^ A := Real.rpow_nonneg hT0 A
  have hbound_plus := norm_horizontal_integral_le_pow (g := g) hg (a := 1 / 2) (b := c)
    (D := C * T ^ A) (Y := T) (Cg := Cg) (by linarith) (mul_nonneg hC hTA) hCg n
    (fun s hs1 hs2 => hPhi s hs1 hs2)
    (fun σ hσ1 hσ2 => (hbound T hT hgood σ hσ1 hσ2).1)
  have hbound_minus := norm_horizontal_integral_le_pow (g := g) hg (a := 1 / 2) (b := c)
    (D := C * T ^ A) (Y := -T) (Cg := Cg) (by linarith) (mul_nonneg hC hTA) hCg n
    (fun s hs1 hs2 => hPhi s hs1 hs2)
    (fun σ hσ1 hσ2 => by
      have := (hbound T hT hgood σ hσ1 hσ2).2
      simpa using this)
  have hsum : ‖(∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I))‖
      ≤ 2 * ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + |T|) ^ n) := by
    have h2 : |(-T : ℝ)| = |T| := by rw [abs_neg]
    have h3 : (c - 1 / 2) * (C * T ^ A) * (Cg / (1 + |-T|) ^ n) +
          (c - 1 / 2) * (C * T ^ A) * (Cg / (1 + |T|) ^ n)
        = 2 * ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + |T|) ^ n) := by
      rw [h2]; ring
    refine le_trans (norm_sub_le _ _) ?_
    refine le_trans (add_le_add hbound_minus hbound_plus) ?_
    exact le_of_eq h3
  have hcoef : ‖(1 / (2 * (Real.pi : ℂ) * I))‖ ≤ 1 := by
    have hnorm : ‖(1 / (2 * (Real.pi : ℂ) * I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_pos Real.pi_pos]
    rw [hnorm, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hcalc : ‖hcorrHalf g c T‖ ≤
      2 * ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + |T|) ^ n) := by
    calc ‖hcorrHalf g c T‖
        = ‖(1 / (2 * (Real.pi : ℂ) * I))‖ *
            ‖(∫ x in (1 / 2)..c,
                (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
                  Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
              (∫ x in (1 / 2)..c,
                (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
                  Phi g ((x : ℂ) + (T : ℂ) * I))‖ := by
            simp only [hcorrHalf, hcorrAt, norm_mul]
        _ ≤ 1 * (2 * ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + |T|) ^ n)) :=
            mul_le_mul hcoef hsum (norm_nonneg _) zero_le_one
        _ = 2 * ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + |T|) ^ n) := by rw [one_mul]
  have hTpos : 0 < T := by linarith
  have hTabs : |T| = T := abs_of_pos hTpos
  have hpow : (1 + |T|) ^ n ≥ T ^ n := by
    rw [hTabs]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have hdecay : 2 * ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + |T|) ^ n)
      ≤ 2 * (c - 1 / 2) * C * Cg * T ^ (-((n : ℝ) - A)) := by
    have h1 : 2 * ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + |T|) ^ n)
        ≤ 2 * ((c - 1 / 2) * (C * T ^ A) * Cg / T ^ n) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    have h2 : T ^ n = T ^ (n : ℝ) := by rw [Real.rpow_natCast]
    have h3 : T ^ A / T ^ (n : ℝ) = T ^ (-((n : ℝ) - A)) := by
      rw [← Real.rpow_sub hTpos, show A - (n : ℝ) = -((n : ℝ) - A) by ring]
    have h4 : 2 * ((c - 1 / 2) * (C * T ^ A) * Cg / T ^ n)
        = 2 * (c - 1 / 2) * C * Cg * (T ^ A / T ^ (n : ℝ)) := by
      rw [h2]; ring
    rw [h4] at h1
    rw [h3] at h1
    linarith
  refine le_trans hcalc (le_trans hdecay ?_)
  have hnn : 0 ≤ T ^ (-((n : ℝ) - A)) := Real.rpow_nonneg hT0 _
  calc 2 * (c - 1 / 2) * C * Cg * T ^ (-((n : ℝ) - A))
      ≤ (2 * (c - 1 / 2) * C * Cg + 1) * T ^ (-((n : ℝ) - A)) := by
        apply mul_le_mul_of_nonneg_right (by linarith) hnn

/-! ## Asymptotic Lipschitz bound for the contour-shift error -/

/-- The multiplicity-corrected contour-shift error is asymptotically Lipschitz in the height
variable, with a vanishing error term. -/
lemma contourErrMult_asymptotic_lipschitz {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ J : ℝ → ℝ, (∀ s, 0 ≤ J s) ∧ Tendsto J atTop (𝓝 0) ∧
      ∀ T T' : ℝ, 3 ≤ T → 3 ≤ T' → |T - T'| ≤ 1 →
        ‖WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c T'‖ ≤
          K * |T - T'| + J T + J T' := by
  obtain ⟨KF, hKFnn, hKF⟩ := WeilHeight.exists_lineIntegralTrunc_lipschitz hg hc
  obtain ⟨KC, hKCnn, hKC⟩ := WeilHeight.exists_critLineRePartial_lipschitz hg
  obtain ⟨KZ, hKZnn, hKZ⟩ := WeilHeight.norm_strip_mult_sub_le hg
  set J : ℝ → ℝ := fun s => KZ * (|s| + 3) * Real.log (|s| + 3) / (1 + (s - 2) ^ 2) with hJdef
  have hJnn : ∀ s : ℝ, 0 ≤ J s := by
    intro s
    have h1 : 0 ≤ |s| + 3 := by positivity
    have h2 : 0 ≤ Real.log (|s| + 3) := Real.log_nonneg (by linarith [abs_nonneg s])
    have h3 : 0 ≤ 1 + (s - 2) ^ 2 := by positivity
    simp only [hJdef]
    exact div_nonneg (mul_nonneg (mul_nonneg hKZnn h1) h2) h3
  refine ⟨KF + KC + 1, by positivity, J, hJnn, ?_, ?_⟩
  · have hbase := WeilHeight.tendsto_poly_log_div_quad
    have hcomp : Tendsto (fun s : ℝ => KZ * (|s| + 3) * Real.log (|s| + 3) / (1 + (s - 2) ^ 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => KZ * ((s + 3) * Real.log (s + 3) / (1 + (s - 2) ^ 2)))
          atTop (𝓝 0) := by
        simpa using hbase.const_mul KZ
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      rw [abs_of_nonneg hs]
      ring
    simpa [hJdef] using hcomp
  · have hmain : ∀ T T' : ℝ, 3 ≤ T → 3 ≤ T' → T ≤ T' → |T - T'| ≤ 1 →
        ‖WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c T'‖ ≤
          (KF + KC + 1) * |T - T'| + J T + J T' := by
      intro T T' hT hT' hle hd
      have hTpos : 0 ≤ T := by linarith
      have hEeq : WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c T' =
          (lineIntegralTrunc g c T - lineIntegralTrunc g c T')
            + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
                (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
            - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)) := by
        simp only [WeilHeight.contourErrMult]; ring
      have hbF : ‖lineIntegralTrunc g c T - lineIntegralTrunc g c T'‖ ≤ KF * |T - T'| := hKF T T'
      have hbC : ‖(critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)‖ ≤ KC * |T - T'| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hKC T T'
      have hbZ : ‖(∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
          (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)‖ ≤
          KZ * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) :=
        hKZ T T' (by linarith) (by linarith) hd
      have hbZ' : KZ * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) ≤ J T := by
        simp only [hJdef]
        rw [abs_of_nonneg hTpos]
        have hnum : 0 ≤ KZ * (T + 3) * Real.log (T + 3) :=
          mul_nonneg (mul_nonneg hKZnn (by linarith)) (Real.log_nonneg (by linarith))
        have hden : 1 + (T - 2) ^ 2 ≤ 1 + (T - 1) ^ 2 := by nlinarith [sq_nonneg (T - 2)]
        exact div_le_div_of_nonneg_left hnum (by positivity) hden
      have hnorm : ‖WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c T'‖ ≤
          KF * |T - T'| + KZ * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) +
            KC * |T - T'| := by
        rw [hEeq]
        refine le_trans (norm_sub_le _ _) ?_
        have h1 : ‖(lineIntegralTrunc g c T - lineIntegralTrunc g c T')
              + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
                  (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))‖ ≤
            KF * |T - T'| + KZ * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) := by
          exact le_trans (norm_add_le _ _) (add_le_add hbF hbZ)
        linarith
      have hK1 : KF * |T - T'| + KC * |T - T'| ≤ (KF + KC + 1) * |T - T'| := by
        nlinarith [abs_nonneg (T - T')]
      have hJ' : 0 ≤ J T' := hJnn T'
      linarith
    intro T T' hT hT' hd
    rcases le_total T T' with hle | hle
    · exact hmain T T' hT hT' hle hd
    · have hd' : |T' - T| ≤ 1 := by rwa [abs_sub_comm]
      have h := hmain T' T hT' hT hle hd'
      rw [norm_sub_rev]
      have h' : (KF + KC + 1) * |T' - T| + J T' + J T = (KF + KC + 1) * |T - T'| + J T + J T' := by
        rw [abs_sub_comm T' T]; ring
      rw [h'] at h
      exact h

/-! ## Gluing: a bound at dense good heights gives decay at all heights -/

/-- If an error function is bounded at good heights by a vanishing error, and is
asymptotically Lipschitz up to a vanishing error, then it tends to `0`. -/
lemma tendsto_zero_of_good_bound {E : ℝ → ℂ} {err J : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (herr : Tendsto err atTop (𝓝 0)) (hJ : Tendsto J atTop (𝓝 0))
    (hgood : ∀ᶠ T in atTop, GoodHeight T → ‖E T‖ ≤ err T)
    (hlip : ∀ᶠ T in atTop, ∀ T' : ℝ, 3 ≤ T' → |T' - T| ≤ 1 →
      ‖E T - E T'‖ ≤ K * |T' - T| + J T + J T')
    (hdense : ∀ δ > 0, ∀ᶠ T in atTop, ∃ T' : ℝ, |T' - T| < δ ∧ 3 ≤ T' ∧ GoodHeight T') :
    Tendsto E atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / (4 * (K + 1))) 1 with hδdef
  have hδpos : 0 < δ := lt_min (by positivity) one_pos
  have hδle1 : δ ≤ 1 := min_le_right _ _
  have hδle : δ ≤ ε / (4 * (K + 1)) := min_le_left _ _
  rw [Metric.tendsto_atTop] at herr hJ
  obtain ⟨N₁, hN₁⟩ := herr (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hJ (ε / 4) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hdense δ hδpos)
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp hgood
  obtain ⟨N₅, hN₅⟩ := Filter.eventually_atTop.mp hlip
  set M : ℝ := max (max (max (max N₁ N₂) N₃) N₄) N₅ with hMdef
  refine ⟨M + 1, fun T hT => ?_⟩
  have hMle : M ≤ T := by linarith
  have hN1M : N₁ ≤ M := by
    rw [hMdef]
    exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hN2M : N₂ ≤ M := by
    rw [hMdef]
    exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hN3M : N₃ ≤ M := by
    rw [hMdef]
    exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hN4M : N₄ ≤ M := by
    rw [hMdef]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hN5M : N₅ ≤ M := by
    rw [hMdef]
    exact le_max_right _ _
  have hT1 : N₁ ≤ T := le_trans hN1M hMle
  have hT2 : N₂ ≤ T := le_trans hN2M hMle
  have hT3 : N₃ ≤ T := le_trans hN3M hMle
  have hT4 : N₄ ≤ T := le_trans hN4M hMle
  have hT5 : N₅ ≤ T := le_trans hN5M hMle
  obtain ⟨T', hT'dist, hT'3, hT'good⟩ := hN₃ T hT3
  have hdist1 : |T' - T| ≤ 1 := le_of_lt (lt_of_lt_of_le hT'dist hδle1)
  have hT'ge : N₂ ≤ T' := by
    have h := abs_lt.mp (lt_of_lt_of_le hT'dist hδle1)
    linarith [h.1]
  have hT'large : T - 1 ≤ T' := by
    have h := abs_le.mp hdist1
    linarith [h.1]
  have herrT' : |err T'| < ε / 4 := by
    have := hN₁ T' (by linarith)
    simpa [Real.dist_eq] using this
  have hJT : |J T| < ε / 4 := by
    have := hN₂ T hT2
    simpa [Real.dist_eq] using this
  have hJT' : |J T'| < ε / 4 := by
    have := hN₂ T' hT'ge
    simpa [Real.dist_eq] using this
  have hT'ge4 : N₄ ≤ T' := by linarith
  have hgoodT' : ‖E T'‖ ≤ err T' := hN₄ T' hT'ge4 hT'good
  have hlipT : ‖E T - E T'‖ ≤ K * |T' - T| + J T + J T' := hN₅ T hT5 T' hT'3 hdist1
  have htri : ‖E T‖ ≤ ‖E T'‖ + ‖E T - E T'‖ := by
    have := norm_add_le (E T') (E T - E T')
    have hsum : E T' + (E T - E T') = E T := by ring
    rwa [hsum] at this
  have hKδ : K * |T' - T| ≤ ε / 4 := by
    have h1 : K * |T' - T| ≤ K * δ := mul_le_mul_of_nonneg_left (le_of_lt hT'dist) hK
    have h2 : K * δ ≤ K * (ε / (4 * (K + 1))) := mul_le_mul_of_nonneg_left hδle hK
    have h3 : K * (ε / (4 * (K + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  rw [dist_zero_right]
  have herrT'le : err T' ≤ |err T'| := le_abs_self _
  have hJTle : J T ≤ |J T| := le_abs_self _
  have hJT'le : J T' ≤ |J T'| := le_abs_self _
  calc ‖E T‖ ≤ ‖E T'‖ + ‖E T - E T'‖ := htri
    _ ≤ err T' + (K * |T' - T| + J T + J T') := add_le_add hgoodT' hlipT
    _ ≤ |err T'| + (ε / 4 + |J T| + |J T'|) := by linarith
    _ < ε / 4 + (ε / 4 + ε / 4 + ε / 4) := by linarith
    _ = ε := by ring

/-! ## Reduction: good-height growth bound implies the contour shift -/

theorem tendsto_contourErrMult_of_goodHeightGrowthBound
    (hG : GoodHeightGrowthBound) {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ => WeilHeight.contourErrMult g c T) atTop (𝓝 0) := by
  obtain ⟨M, hM, e, he, hbound⟩ := exists_hcorrHalf_bound_goodheight hg hc hG
  obtain ⟨K, hK, J, hJnn, hJlim, hlip⟩ := contourErrMult_asymptotic_lipschitz hg hc
  have herr : Tendsto (fun T : ℝ => M * T ^ (-e)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop he).const_mul M
    simpa using h
  have hgood : ∀ᶠ T : ℝ in atTop, GoodHeight T → ‖WeilHeight.contourErrMult g c T‖ ≤ M * T ^ (-e) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT hgoodT
    have hTpos : 0 < T := by linarith
    have hre := contourErrMult_re_eq_neg_hcorr (g := g) criticalLineBoundaryLimit_proved hg hc hTpos
      (goodHeight_imp_not_exceptional (by linarith) hgoodT)
    have him := contourErrMult_im_zero (g := g) hg hc T
    have hnorm : ‖WeilHeight.contourErrMult g c T‖ = |(WeilHeight.contourErrMult g c T).re| :=
      norm_eq_abs_re_of_im_zero him
    rw [hnorm, hre, abs_neg]
    exact le_trans (Complex.abs_re_le_norm _) (hbound T hT hgoodT)
  have hlip' : ∀ᶠ T : ℝ in atTop, ∀ T' : ℝ, 3 ≤ T' → |T' - T| ≤ 1 →
      ‖WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c T'‖ ≤
        K * |T' - T| + J T + J T' := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT T' hT' hd
    have h := hlip T T' hT hT' (by rwa [abs_sub_comm])
    simpa [abs_sub_comm] using h
  have hdense : ∀ δ > 0, ∀ᶠ T : ℝ in atTop,
      ∃ T' : ℝ, |T' - T| < δ ∧ 3 ≤ T' ∧ GoodHeight T' := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_goodHeight_near' δ hδ
    filter_upwards [eventually_ge_atTop N] with T hT
    exact hN T hT
  exact tendsto_zero_of_good_bound hK herr hJlim hgood hlip' hdense

/-- **Good-height contour shift**: the polynomial growth bound for `ζ'/ζ` at good heights
implies the multiplicity-corrected contour shift `ContourShiftMult`. -/
theorem contourShiftMult_of_goodHeightGrowthBound (hG : GoodHeightGrowthBound) : ContourShiftMult := by
  intro g hg c hc
  have h := tendsto_contourErrMult_of_goodHeightGrowthBound hG hg hc
  simpa [WeilHeight.contourErrMult] using h

/-- The multiplicity-weighted explicit formula from the good-height growth bound. -/
theorem explicitFormula31Mult_of_goodHeightGrowthBound (hG : GoodHeightGrowthBound) :
    ExplicitFormula31Mult :=
  contourShiftMult_iff_explicitFormula31Mult.mp (contourShiftMult_of_goodHeightGrowthBound hG)

/-- The literal contour shift from the good-height growth bound and simplicity of zeros. -/
theorem contourShiftReal_of_goodHeightGrowthBound_and_simple (hG : GoodHeightGrowthBound)
    (hS : SimpleNontrivialZeros) : ContourShiftReal :=
  contourShiftReal_of_mult hS (contourShiftMult_of_goodHeightGrowthBound hG)

/-- Weil's explicit formula (3.1) from the good-height growth bound and simplicity of zeros. -/
theorem explicitFormula31_of_goodHeightGrowthBound_simple (hG : GoodHeightGrowthBound)
    (hS : SimpleNontrivialZeros) : WeilEF.ExplicitFormula31 :=
  explicitFormula31_of_contourMult_simple hS (contourShiftMult_of_goodHeightGrowthBound hG)

end WeilCritLineRe
