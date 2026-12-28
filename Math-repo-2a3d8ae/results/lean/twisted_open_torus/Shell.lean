import Base

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma shell_cut_summable (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    Summable (fun n : ℤ × ℤ => S.cutTerm ε T n) := by
  have h := S.summable_cut_w hT hε
  refine h.congr (fun n => ?_)
  unfold TwistedOpen3.Setup.cutTerm
  by_cases hn : S.chamber n ∧ |S.rap n| < T
  · simp only [if_pos hn]
  · simp [hn]

lemma shell_tsum_eq (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    S.Phi T ε - TwistedOpen3.Setup.axis ε -
        ∑ k ∈ Finset.range (S.Nshell T), S.G ε k
      = ∑' n : ℤ × ℤ, (S.cutTerm ε T n - S.axisTerm ε n -
          ∑ k ∈ Finset.range (S.Nshell T), S.shellTerm ε k n) := by
  let N := S.Nshell T
  let diff : ℤ × ℤ → ℝ := fun n =>
    S.cutTerm ε T n - S.axisTerm ε n -
      ∑ k ∈ Finset.range N, S.shellTerm ε k n
  have hsumShell : Summable (fun n : ℤ × ℤ =>
      ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    summable_sum (fun k _ => S.summable_shellTerm hε k)
  have hcut_sum : Summable (fun n : ℤ × ℤ => S.cutTerm ε T n) :=
    shell_cut_summable S hε hT
  have hax_sum : Summable (fun n : ℤ × ℤ => S.axisTerm ε n) :=
    S.summable_axisTerm hε
  have hG : (∑ k ∈ Finset.range N, S.G ε k)
      = ∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n := by
    rw [Summable.tsum_finsetSum (fun k _ => S.summable_shellTerm hε k)]
    exact Finset.sum_congr rfl (fun k _ => (S.tsum_shellTerm hε k).symm)
  rw [S.Phi_eq_tsum_cut T ε, ← S.axis_eq_tsum_axisTerm hε, hG]
  have h1 : (∑' n : ℤ × ℤ, S.cutTerm ε T n) -
        (∑' n : ℤ × ℤ, S.axisTerm ε n) -
        (∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n)
      = (∑' n : ℤ × ℤ, S.cutTerm ε T n) -
        ((∑' n : ℤ × ℤ, S.axisTerm ε n) +
         (∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n)) := by ring
  rw [h1]
  rw [← Summable.tsum_add hax_sum hsumShell]
  rw [← Summable.tsum_sub hcut_sum (hax_sum.add hsumShell)]
  refine tsum_congr (fun n => ?_)
  dsimp only [diff, N]
  ring

end T7

namespace T7
open TwistedTorus TwistedOpen3

lemma shell_bound (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    |S.Phi T ε - TwistedOpen3.Setup.axis ε -
        ∑ k ∈ Finset.range (S.Nshell T), S.G ε k|
      ≤ normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
  classical
  let N := S.Nshell T
  obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
  let F : ℤ × ℤ → ℝ := fun n =>
    S.cutTerm ε T n - S.axisTerm ε n -
      ∑ k ∈ Finset.range N, S.shellTerm ε k n
  have hsumShell : Summable (fun n : ℤ × ℤ =>
      ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    summable_sum (fun k _ => S.summable_shellTerm hε k)
  have hcut_sum : Summable (fun n : ℤ × ℤ => S.cutTerm ε T n) :=
    shell_cut_summable S hε hT
  have hax_sum : Summable (fun n : ℤ × ℤ => S.axisTerm ε n) :=
    S.summable_axisTerm hε
  have hF_sum : Summable F := by
    have h := (hcut_sum.sub hax_sum).sub hsumShell
    exact h.congr (fun n => by simp only [F])
  have hEq : S.Phi T ε - TwistedOpen3.Setup.axis ε -
        ∑ k ∈ Finset.range N, S.G ε k = ∑' n : ℤ × ℤ, F n := by
    have h := shell_tsum_eq S hε hT
    dsimp only [N]
    exact h
  rw [hEq]
  have hnorm : |∑' n : ℤ × ℤ, F n| ≤ ∑' n : ℤ × ℤ, |F n| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm (f := F) (by simpa only [Real.norm_eq_abs] using hF_sum.abs)
  have hmain : (∑' n : ℤ × ℤ, |F n|) ≤ normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
    by_cases hTeq : T = (N : ℝ) * S.Delta
    · have hNpos : 1 ≤ N := by
        by_contra h
        have hN0 : N = 0 := by omega
        rw [hN0] at hTeq
        simp at hTeq
        linarith
      have hpoint : ∀ n : ℤ × ℤ, |F n| ≤
          normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
        intro n
        have hb := S.shell_diff_pointwise_eq hε hNpos hTeq n
        simpa only [F] using hb
      have hbound_sum : Summable (fun n : ℤ × ℤ =>
          normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0)) :=
        (S.summable_shellW (N - 1)).mul_left (normInf ε)
      calc (∑' n, |F n|)
          ≤ ∑' n, normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) :=
            Summable.tsum_le_tsum hpoint hF_sum.abs hbound_sum
        _ = normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
            rw [tsum_mul_left, S.tsum_shellW, S.shellMass_eq]
    · have hlt : (N : ℝ) * S.Delta < T := lt_of_le_of_ne hlo (Ne.symm hTeq)
      have hpoint : ∀ n : ℤ × ℤ, |F n| ≤
          normInf ε * (if n ∈ S.Ek N then S.w n else 0) := by
        intro n
        have hb := S.shell_diff_pointwise_lt hε hT hlt hhi n
        simpa only [F] using hb
      have hbound_sum : Summable (fun n : ℤ × ℤ =>
          normInf ε * (if n ∈ S.Ek N then S.w n else 0)) :=
        (S.summable_shellW N).mul_left (normInf ε)
      calc (∑' n, |F n|)
          ≤ ∑' n, normInf ε * (if n ∈ S.Ek N then S.w n else 0) :=
            Summable.tsum_le_tsum hpoint hF_sum.abs hbound_sum
        _ = normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
            rw [tsum_mul_left, S.tsum_shellW, S.shellMass_eq]
  exact le_trans hnorm hmain

end T7
