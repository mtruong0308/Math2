import Orbit

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma Mfun_neg (P : PellData) (n : Fin 2 → ℤ) : Mfun P (-n) = - Mfun P n := by
  funext i
  fin_cases i <;> simp [Mfun, pairToFun, funToPair, Mmul] <;> ring

lemma mFourierCoeff_toLp_eq {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 νU) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (MemLp.toLp f hf) n =
      UnitAddTorus.mFourierCoeff f n := by
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  have hcoef : (fun x => (MemLp.toLp f hf : UnitAddTorus (Fin 2) → ℂ) x) =ᵐ[νU] f :=
    MemLp.coeFn_toLp hf
  filter_upwards [hcoef] with x hx
  rw [hx]

lemma hasSum_sq_mFourierCoeff_fun {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 νU) :
    HasSum (fun n : Fin 2 → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2)
      (∫ x, ‖f x‖ ^ 2 ∂νU) := by
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (MemLp.toLp f hf)
  have hint : ∫ x, ‖(MemLp.toLp f hf : UnitAddTorus (Fin 2) → ℂ) x‖ ^ 2 ∂νU =
      ∫ x, ‖f x‖ ^ 2 ∂νU := by
    apply integral_congr_ae
    have hcoef : (fun x => (MemLp.toLp f hf : UnitAddTorus (Fin 2) → ℂ) x) =ᵐ[νU] f :=
      MemLp.coeFn_toLp hf
    filter_upwards [hcoef] with x hx
    rw [hx]
  rw [← hint]
  refine h.congr_fun (fun n => ?_)
  rw [← mFourierCoeff_toLp_eq hf n]
  rfl

lemma mFourierCoeff_invariant (P : PellData) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 νU)
    (hinv : (fun x => f (U2 P x)) =ᵐ[νU] f) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff f n =
      UnitAddTorus.mFourierCoeff f (Mfun P n) := by
  have hmp : MeasurePreserving (U2Equiv P) νU νU := mp_U2 P
  have hchange := hmp.integral_comp'
    (g := fun x : UnitAddTorus (Fin 2) => UnitAddTorus.mFourier (-n) x • f x)
  unfold UnitAddTorus.mFourierCoeff
  calc ∫ x, UnitAddTorus.mFourier (-n) x • f x
      = ∫ x, UnitAddTorus.mFourier (-n) (U2 P x) • f (U2 P x) := hchange.symm
    _ = ∫ x, UnitAddTorus.mFourier (-Mfun P n) x • f x := by
        apply integral_congr_ae
        filter_upwards [hinv] with x hx
        have hchar := mFourier_U2 P x (-n)
        rw [Mfun_neg] at hchar
        rw [hchar, hx]
    _ = ∫ x, UnitAddTorus.mFourier (-(Mfun P n)) x • f x := rfl

lemma preErgodic_U2 (P : PellData) : PreErgodic (U2 P) νU := by
  classical
  have hvolU : νU = Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle) := rfl
  haveI : IsProbabilityMeasure νU := by
    rw [hvolU]
    infer_instance
  refine ⟨fun s hs hpre => ?_⟩
  let g : UnitAddTorus (Fin 2) → ℂ := s.indicator (fun _ => (1 : ℂ))
  have hg_meas : Measurable g := by
    exact measurable_const.indicator hs
  have hg_bound : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ s <;> simp [g, Set.indicator, hx]
  have hg_mem : MemLp g 2 νU :=
    MemLp.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bound)
  have hiff : ∀ x, U2 P x ∈ s ↔ x ∈ s := by
    intro x
    have := Set.ext_iff.mp hpre x
    simpa using this
  have hinv : (fun x => g (U2 P x)) =ᵐ[νU] g := by
    filter_upwards with x
    by_cases hx : x ∈ s
    · have hx' : U2 P x ∈ s := (hiff x).mpr hx
      simp [g, Set.indicator, hx, hx']
    · have hx' : U2 P x ∉ s := fun h => hx ((hiff x).mp h)
      simp [g, Set.indicator, hx, hx']
  have hcoeff_zero : ∀ n : Fin 2 → ℤ, n ≠ 0 →
      UnitAddTorus.mFourierCoeff g n = 0 := by
    intro n hn
    by_contra hcn
    have hiter : ∀ k : ℕ, UnitAddTorus.mFourierCoeff g ((Mfun P)^[k] n) =
        UnitAddTorus.mFourierCoeff g n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          have hstep := mFourierCoeff_invariant P hg_mem hinv ((Mfun P)^[k] n)
          rw [← hstep, ih]
    have hsum := (hasSum_sq_mFourierCoeff_fun hg_mem).summable
    have hinj := Mfun_iter_injective_of_ne_zero P hn
    have hsumOrbit := hsum.comp_injective hinj
    simp only [Function.comp_def] at hsumOrbit
    have hconst : (fun k : ℕ => ‖UnitAddTorus.mFourierCoeff g ((Mfun P)^[k] n)‖ ^ 2) =
        fun _ => ‖UnitAddTorus.mFourierCoeff g n‖ ^ 2 := by
      funext k
      rw [hiter k]
    rw [hconst] at hsumOrbit
    have hzero := hsumOrbit.tendsto_atTop_zero
    have hval0 : ‖UnitAddTorus.mFourierCoeff g n‖ ^ 2 = 0 := by
      have hlim := tendsto_nhds_unique hzero tendsto_const_nhds
      simpa using hlim.symm
    have hnorm0 : ‖UnitAddTorus.mFourierCoeff g n‖ = 0 := by
      nlinarith [norm_nonneg (UnitAddTorus.mFourierCoeff g n)]
    exact hcn (norm_eq_zero.mp hnorm0)
  -- show g is a.e. constant
  let G : Lp ℂ 2 νU := MemLp.toLp g hg_mem
  let c0 : ℂ := UnitAddTorus.mFourierCoeff g 0
  have hcoeffG : ∀ n : Fin 2 → ℤ, UnitAddTorus.mFourierCoeff G n =
      UnitAddTorus.mFourierCoeff g n := fun n => mFourierCoeff_toLp_eq hg_mem n
  have hseries := UnitAddTorus.hasSum_mFourier_series_L2 G
  have hterm : ∀ n : Fin 2 → ℤ,
      UnitAddTorus.mFourierCoeff G n • UnitAddTorus.mFourierLp (d := Fin 2) 2 n =
        if n = 0 then c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 else 0 := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp only [if_true]
      dsimp only [c0]
      rw [hcoeffG 0]
    · have hz : UnitAddTorus.mFourierCoeff G n = 0 := by
        rw [hcoeffG n]
        exact hcoeff_zero n hn
      rw [if_neg hn, hz, zero_smul]
  have hseries' : HasSum (fun n : Fin 2 → ℤ =>
      if n = 0 then c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 else 0) G :=
    hseries.congr_fun (fun n => (hterm n).symm)
  have hsingle : HasSum (fun n : Fin 2 → ℤ =>
      if n = 0 then c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 else 0)
      (c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0) :=
    hasSum_ite_eq (β := Fin 2 → ℤ) (b := (0 : Fin 2 → ℤ)) (a := c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0)
  have hG_eq : G = c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 := hseries'.unique hsingle
  -- translate to g =ᵐ const c0
  have hGg : (fun x => G x) =ᵐ[νU] g := MemLp.coeFn_toLp hg_mem
  have hsmul_ae : (fun x => (c0 • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 : Lp ℂ 2 νU) x) =ᵐ[νU]
      (fun x => c0 • (UnitAddTorus.mFourierLp (d := Fin 2) 2 0 x)) := Lp.coeFn_smul c0 _
  have hmlp_ae : UnitAddTorus.mFourierLp (d := Fin 2) 2 0 =ᵐ[νU] UnitAddTorus.mFourier (d := Fin 2) 0 :=
    UnitAddTorus.coeFn_mFourierLp (d := Fin 2) 2 0
  have hg_const : g =ᵐ[νU] fun _ => c0 := by
    have h1 : g =ᵐ[νU] fun x => G x := hGg.symm
    have h2 : (fun x => G x) =ᵐ[νU] fun x => c0 • (UnitAddTorus.mFourierLp (d := Fin 2) 2 0 x) := by
      rw [hG_eq]
      exact hsmul_ae
    refine h1.trans (h2.trans ?_)
    filter_upwards [hmlp_ae] with x hx
    rw [hx]
    simp [UnitAddTorus.mFourier_zero]
  -- c0 is 0 or 1
  have hc0_mem : c0 = 0 ∨ c0 = 1 := by
    have hne : νU ≠ 0 := by
      intro h0
      have h1 : νU Set.univ = 1 := by
        rw [hvolU]
        simp
      rw [h0] at h1
      simp at h1
    haveI : (ae νU).NeBot := ae_neBot.mpr hne
    have hEv : ∀ᵐ x ∂νU, g x = c0 := hg_const
    obtain ⟨x, hx⟩ := hEv.exists
    have hgx : g x = 1 ∨ g x = 0 := by
      by_cases hxs : x ∈ s
      · left; simp [g, Set.indicator, hxs]
      · right; simp [g, Set.indicator, hxs]
    rcases hgx with hg1 | hg0
    · right; exact hx.symm.trans hg1
    · left; exact hx.symm.trans hg0
  rw [Filter.eventuallyConst_set]
  rcases hc0_mem with h0 | h1
  · right
    filter_upwards [hg_const] with x hx
    intro hxs
    have : g x = 1 := by simp [g, Set.indicator, hxs]
    rw [this] at hx
    exact one_ne_zero (hx.trans h0)
  · left
    filter_upwards [hg_const] with x hx
    by_contra hxs
    have : g x = 0 := by simp [g, Set.indicator, hxs]
    rw [this] at hx
    exact zero_ne_one (hx.trans h1)

lemma ergodic_U2 (P : PellData) : Ergodic (U2 P) νU :=
  ⟨mp_U2 P, preErgodic_U2 P⟩

lemma ergodic_U (P : PellData) : Ergodic (U P) μT2 := by
  have hleft : Ergodic (eT ∘ U P ∘ eT.symm) νU := by
    convert ergodic_U2 P using 1
    funext v
    simp [Function.comp_apply, U2_apply]
  exact (MeasurePreserving.ergodic_conjugate_iff (e := eT) (f := U P)
    measurePreserving_eT).mp hleft

end T7

end
