import BoundaryMain

open MeasureTheory Complex Real Filter
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilCSM
open WeilEF WeilContour WeilCritLineRe

/-- **Boundary limit at the critical line**: as `a ↓ 1/2`, the truncated vertical integral
`(1/2π) ∫_{-T}^T (-ζ'/ζ)(a+it) Φ(a+it) dt` converges to the real-part critical-line
truncation minus the half-residues of the critical-line zeros. -/
theorem tendsto_lineIntegralTrunc_half {g : ℝ → ℝ} (hg : EvenRealTest g) {T : ℝ} (hT : 0 < T)
    (hgood : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T) :
    Tendsto (fun a : ℝ => lineIntegralTrunc g a T) (𝓝[>] (1 / 2))
      (𝓝 (critLineRePartial g T -
        (1 / 2) * ∑ ρ ∈ critZeros T, zeroMult ρ * Phi g ρ)) := by
  obtain ⟨η, hη0, hη1, hηgap⟩ :=
    exists_gap_re ((zeroSet (T + 3)).filter (fun ρ => |ρ.im| ≤ T + 1))
  obtain ⟨δ, hδ0, hδ1, hδgap⟩ :=
    exists_gap_im ((zeroSet (T + 3)).filter (fun ρ => T ≤ |ρ.im| ∧ |ρ.im| ≤ T + 1))
      (by
        intro ρ hρ
        exact hgood ρ (mem_zeroSet.mp (Finset.mem_filter.mp hρ).1).2)
  have hδgap' : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => T ≤ |ρ.im| ∧ |ρ.im| ≤ T + 1),
      T + δ ≤ |ρ.im| := fun ρ hρ => hδgap ρ hρ (Finset.mem_filter.mp hρ).2.1
  obtain ⟨M, hMnn, hM⟩ := exists_bound_Glit hg hT hη0 hη1 hδ0 hδ1 hηgap hδgap' hgood
  have hIoo : Set.Ioo (1 / 2 : ℝ) (1 / 2 + η / 4) ∈ 𝓝[>] (1 / 2 : ℝ) :=
    Ioo_mem_nhdsGT (by linarith)
  -- limit of the Glit integral
  have hlim_Glit : Tendsto (fun a : ℝ => ∫ t in (-T)..T, Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (1 / 2)) (𝓝 ((2 * Real.pi * critLineRePartial g T : ℝ) : ℂ)) := by
    have h := tendsto_integral_Glit hg hT hη0 hη1 hδ0 hδ1 hηgap hδgap' hgood
    rw [integral_Glim_eq hg hT hη0 hη1 hδ0 hδ1 hηgap hδgap' hgood] at h
    exact h
  -- individual kernel limits
  have hker : ∀ ρ ∈ critZeros T, Tendsto (fun a : ℝ =>
      ∫ t in (-T)..T, (zeroMult ρ * Phi g ρ) / (((a : ℂ) + Complex.I * (t : ℂ)) - ρ))
      (𝓝[>] (1 / 2))
      (𝓝 ((zeroMult ρ * Phi g ρ) * ((Real.pi : ℂ) -
        Complex.I * (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ)))) := by
    intro ρ hρ
    have hγ : |ρ.im| < T := critZeros_im_lt hρ hgood
    have hbase := tendsto_integral_inv_affine ρ.im T hγ
    have hρre : ρ.re = 1 / 2 := (mem_critZeros.mp hρ).2
    have hρeq : ρ = (1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ) := by
      apply Complex.ext
      · simp [hρre]
      · simp
    have hpoint : ∀ (a : ℝ) (t : ℝ),
        (zeroMult ρ * Phi g ρ) / (((a : ℂ) + Complex.I * (t : ℂ)) - ρ)
          = (zeroMult ρ * Phi g ρ) * ((1 : ℂ) /
            (((a - 1 / 2 : ℝ) : ℂ) + Complex.I * ((t - ρ.im : ℝ) : ℂ))) := by
      intro a t
      have harg : ((a : ℂ) + Complex.I * (t : ℂ)) - ρ =
          (((a - 1 / 2 : ℝ) : ℂ) + Complex.I * ((t - ρ.im : ℝ) : ℂ)) := by
        rw [hρeq]
        apply Complex.ext <;> simp <;> ring
      rw [div_eq_mul_inv, harg]; simp [one_div]
    have hint_eq : (fun a : ℝ => ∫ t in (-T)..T,
        (zeroMult ρ * Phi g ρ) / (((a : ℂ) + Complex.I * (t : ℂ)) - ρ))
        = fun a : ℝ => (zeroMult ρ * Phi g ρ) * ∫ t in (-T)..T, (1 : ℂ) /
            (((a - 1 / 2 : ℝ) : ℂ) + Complex.I * ((t - ρ.im : ℝ) : ℂ)) := by
      funext a
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun t _ => hpoint a t)
    rw [hint_eq]
    have hε : Tendsto (fun a : ℝ => a - 1 / 2) (𝓝[>] (1 / 2)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun a : ℝ => a - 1 / 2) := by fun_prop
        have h : Tendsto (fun a : ℝ => a - 1 / 2) (𝓝 (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
          have h0 := (hcont.continuousAt (x := (1 / 2 : ℝ))).tendsto
          simpa using h0
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact Set.mem_Ioi.mpr (sub_pos.mpr (by simpa using ha))
    exact (hbase.comp hε).const_mul (zeroMult ρ * Phi g ρ)
  -- limit of the finite sum of kernel integrals
  have hsum_lim : Tendsto (fun a : ℝ => ∑ ρ ∈ critZeros T,
      ∫ t in (-T)..T, (zeroMult ρ * Phi g ρ) / (((a : ℂ) + Complex.I * (t : ℂ)) - ρ))
      (𝓝[>] (1 / 2))
      (𝓝 (∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) * ((Real.pi : ℂ) -
        Complex.I * (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ)))) :=
    tendsto_finsetSum (critZeros T) (fun ρ hρ => hker ρ hρ)
  -- pointwise integral identity for `a` just to the right of `1/2`
  have hEqIoo : ∀ᶠ a : ℝ in 𝓝[>] (1 / 2),
      ∫ t in (-T)..T, Flit g ((a : ℂ) + Complex.I * (t : ℂ))
        = (∫ t in (-T)..T, Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
          - ∑ ρ ∈ critZeros T, ∫ t in (-T)..T,
              (zeroMult ρ * Phi g ρ) / (((a : ℂ) + Complex.I * (t : ℂ)) - ρ) := by
    filter_upwards [hIoo] with a ha
    have ha1 : (1 / 2 : ℝ) < a := ha.1
    have ha2 : a < 1 / 2 + η / 4 := ha.2
    have hcontG : ContinuousOn (fun t : ℝ => Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
        (Set.uIcc (-T) T) := by
      intro t ht
      have ht' : |t| ≤ T := by
        rw [Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T)] at ht
        exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hzC : ((a : ℂ) + Complex.I * (t : ℂ)) ∉ critZeros T := by
        intro hmem
        have h := (mem_critZeros.mp hmem).2
        simp at h
        linarith
      have hζ : riemannZeta ((a : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
        intro h0
        exact hzC (zero_mem_critZeros hT hη0 hη1 hδ0 hδ1 hηgap hδgap'
          (by simp; linarith) (by simp; linarith) (by simpa using ht') h0)
      have hz1 : ((a : ℂ) + Complex.I * (t : ℂ)) ≠ 1 := by
        intro h
        have h1 := congrArg Complex.re h
        simp at h1
        linarith
      have hca : ContinuousAt (fun t : ℝ => (a : ℂ) + Complex.I * (t : ℂ)) t := by fun_prop
      have hcomp : ContinuousAt (fun t : ℝ => Glit g T ((a : ℂ) + Complex.I * (t : ℂ))) t :=
        ContinuousAt.comp (g := Glit g T)
          (f := fun t : ℝ => (a : ℂ) + Complex.I * (t : ℂ))
          (continuousAt_Glit_off hg hzC hζ hz1) hca
      exact hcomp.continuousWithinAt
    have hcontT : ∀ ρ ∈ critZeros T, ContinuousOn (fun t : ℝ =>
        (zeroMult ρ * Phi g ρ) / (((a : ℂ) + Complex.I * (t : ℂ)) - ρ)) (Set.uIcc (-T) T) := by
      intro ρ hρ
      intro t _
      have hre : (((a : ℂ) + Complex.I * (t : ℂ)) - ρ).re = a - 1 / 2 := by
        simp [(mem_critZeros.mp hρ).2]
      have hne : ((a : ℂ) + Complex.I * (t : ℂ)) - ρ ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        rw [hre] at this
        simp at this
        linarith
      have hca : ContinuousAt (fun t : ℝ => ((a : ℂ) + Complex.I * (t : ℂ)) - ρ) t := by
        fun_prop
      exact (ContinuousAt.div continuousAt_const hca hne).continuousWithinAt
    have hsum_int : IntervalIntegrable (fun t : ℝ => ∑ ρ ∈ critZeros T,
        (zeroMult ρ * Phi g ρ) / (((a : ℂ) + Complex.I * (t : ℂ)) - ρ)) volume (-T) T := by
      have : ∀ ρ ∈ critZeros T, IntervalIntegrable (fun t : ℝ =>
          (zeroMult ρ * Phi g ρ) / (((a : ℂ) + Complex.I * (t : ℂ)) - ρ)) volume (-T) T :=
        fun ρ hρ => (hcontT ρ hρ).intervalIntegrable
      have h := IntervalIntegrable.sum (critZeros T) this
      have heq : (∑ i ∈ critZeros T,
          (fun t : ℝ => zeroMult i * Phi g i / (((a : ℂ) + Complex.I * (t : ℂ)) - i)))
          = fun t : ℝ => ∑ i ∈ critZeros T,
              zeroMult i * Phi g i / (((a : ℂ) + Complex.I * (t : ℂ)) - i) := by
        funext t
        simp
      rwa [heq] at h
    have hGint : IntervalIntegrable (fun t : ℝ => Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
        volume (-T) T := hcontG.intervalIntegrable
    have hcongr : ∫ t in (-T)..T, Flit g ((a : ℂ) + Complex.I * (t : ℂ))
        = ∫ t in (-T)..T, (Glit g T ((a : ℂ) + Complex.I * (t : ℂ))
          - ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) /
              (((a : ℂ) + Complex.I * (t : ℂ)) - ρ)) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [Glit]
      ring
    rw [hcongr, intervalIntegral.integral_sub hGint hsum_int]
    congr 1
    exact intervalIntegral.integral_finsetSum (fun ρ hρ => (hcontT ρ hρ).intervalIntegrable)
  -- combine
  have hlim1 : Tendsto (fun a : ℝ =>
      (∫ t in (-T)..T, Glit g T ((a : ℂ) + Complex.I * (t : ℂ)))
        - ∑ ρ ∈ critZeros T, ∫ t in (-T)..T,
            (zeroMult ρ * Phi g ρ) / (((a : ℂ) + Complex.I * (t : ℂ)) - ρ))
      (𝓝[>] (1 / 2))
      (𝓝 (((2 * Real.pi * critLineRePartial g T : ℝ) : ℂ) -
        ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) * ((Real.pi : ℂ) -
          Complex.I * (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ)))) :=
    hlim_Glit.sub hsum_lim
  have hlimF : Tendsto (fun a : ℝ => ∫ t in (-T)..T, Flit g ((a : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (1 / 2))
      (𝓝 (((2 * Real.pi * critLineRePartial g T : ℝ) : ℂ) -
        ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) * ((Real.pi : ℂ) -
          Complex.I * (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ)))) :=
    hlim1.congr' (hEqIoo.mono (fun a ha => ha.symm))
  -- the log-sum vanishes by conjugation symmetry
  have hsumL : ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) *
      (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ) = 0 := by
    have hsymm : ∀ ρ ∈ critZeros T,
        (zeroMult (starRingEnd ℂ ρ) * Phi g (starRingEnd ℂ ρ)) *
          (((Real.log (T - (starRingEnd ℂ ρ).im) - Real.log (T + (starRingEnd ℂ ρ).im)) : ℝ) : ℂ)
        = -((zeroMult ρ * Phi g ρ) *
          (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ)) := by
      intro ρ hρ
      rw [critZeros_conj_coeff hg hρ]
      simp only [Complex.conj_im]
      push_cast
      ring
    have hneg : ∑ ρ ∈ critZeros T, (zeroMult (starRingEnd ℂ ρ) * Phi g (starRingEnd ℂ ρ)) *
        (((Real.log (T - (starRingEnd ℂ ρ).im) - Real.log (T + (starRingEnd ℂ ρ).im)) : ℝ) : ℂ)
        = -∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) *
          (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun ρ hρ => hsymm ρ hρ)
    have hreindex : ∑ ρ ∈ critZeros T, (zeroMult (starRingEnd ℂ ρ) * Phi g (starRingEnd ℂ ρ)) *
        (((Real.log (T - (starRingEnd ℂ ρ).im) - Real.log (T + (starRingEnd ℂ ρ).im)) : ℝ) : ℂ)
        = ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) *
          (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ) := by
      refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
      · intro ρ hρ; exact critZeros_conj hρ
      · intro a _ b _ hab
        have := congrArg (starRingEnd ℂ) hab
        simpa using this
      · intro b hb
        exact ⟨starRingEnd ℂ b, critZeros_conj hb, by simp⟩
      · intro ρ _; rfl
    have hSneg : (∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) *
        (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ)) =
        -(∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) *
          (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ)) := by
      conv_lhs => rw [← hreindex]
      exact hneg
    have h2 : (∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) *
        (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ)) +
        (∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) *
          (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ)) = 0 := by
      nth_rewrite 1 [hSneg]
      exact neg_add_cancel _
    have h4 : (2 : ℂ) * (∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) *
        (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ)) = 0 := by
      rw [two_mul]; exact h2
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  -- simplify the limit value
  have hsimp : (1 / (2 * (Real.pi : ℂ))) *
      (((2 * Real.pi * critLineRePartial g T : ℝ) : ℂ) -
        ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) * ((Real.pi : ℂ) -
          Complex.I * (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ)))
      = critLineRePartial g T - (1 / 2) * ∑ ρ ∈ critZeros T, zeroMult ρ * Phi g ρ := by
    have hsplit : ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) * ((Real.pi : ℂ) -
          Complex.I * (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ))
        = (Real.pi : ℂ) * ∑ ρ ∈ critZeros T, zeroMult ρ * Phi g ρ
          - Complex.I * ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) *
              (((Real.log (T - ρ.im) - Real.log (T + ρ.im)) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ρ hρ
      ring
    rw [hsplit, hsumL, mul_zero, sub_zero]
    push_cast
    field_simp
  -- pass to lineIntegralTrunc
  have hEqfun : ∀ a : ℝ, lineIntegralTrunc g a T =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, Flit g ((a : ℂ) + Complex.I * (t : ℂ)) := by
    intro a
    rw [lineIntegralTrunc]
    rfl
  have hlim2 := hlimF.const_mul (1 / (2 * (Real.pi : ℂ)))
  rw [hsimp] at hlim2
  exact hlim2.congr' (Filter.Eventually.of_forall (fun a => (hEqfun a).symm))

end WeilCSM
