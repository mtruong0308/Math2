import Mathlib

open Filter Topology
open scoped Topology BigOperators

namespace TwistedOpen.Toolbox
/-- The set of subsequential limit points (cluster points) of a real sequence. -/
def SeqCluster (u : ℕ → ℝ) : Set ℝ :=
  {x | MapClusterPt x atTop u}

/-- A point is a cluster point of `u` iff `u` visits every `ε`-neighbourhood of it
arbitrarily late. -/
lemma mem_seqCluster_iff {u : ℕ → ℝ} {x : ℝ} :
    x ∈ SeqCluster u ↔ ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, |u n - x| < ε := by
  change MapClusterPt x atTop u ↔ _
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε N
    have hmem : Metric.ball x ε ∈ 𝓝 x := Metric.ball_mem_nhds x hε
    have hfreq := h _ hmem
    rw [frequently_atTop] at hfreq
    obtain ⟨n, hN, hn⟩ := hfreq N
    exact ⟨n, hN, by simpa [Metric.mem_ball, Real.dist_eq] using hn⟩
  · intro h s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hN, hn⟩ := h ε hε N
    refine ⟨n, hN, ?_⟩
    exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using hn)

/-- The cluster set of a sequence is closed. -/
lemma seqCluster_isClosed (u : ℕ → ℝ) : IsClosed (SeqCluster u) := by
  have h : SeqCluster u = ⋂ N : ℕ, closure (u '' Set.Ici N) := by
    ext x
    simpa [SeqCluster] using
      (mapClusterPt_atTop_iff_forall_mem_closure (x := u) (a := x))
  rw [h]
  exact isClosed_iInter fun N => isClosed_closure

/-- A uniformly bounded sequence has its cluster points in the same interval. -/
lemma seqCluster_subset_Icc_of_abs_le {u : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, |u n| ≤ C) : SeqCluster u ⊆ Set.Icc (-C) C := by
  intro x hx
  change MapClusterPt x atTop u at hx
  rw [mapClusterPt_atTop_iff_forall_mem_closure] at hx
  have hset : u '' Set.Ici 0 ⊆ Set.Icc (-C) C := by
    rintro _ ⟨n, _, rfl⟩
    constructor
    · linarith [neg_abs_le (u n), hb n]
    · linarith [le_abs_self (u n), hb n]
  exact isClosed_Icc.closure_subset_iff.mpr hset (hx 0)

/-- Bolzano--Weierstrass: a uniformly bounded sequence has a cluster point. -/
lemma seqCluster_nonempty_of_bounded {u : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, |u n| ≤ C) : (SeqCluster u).Nonempty := by
  have hmem : ∀ n, u n ∈ Set.Icc (-C) C := by
    intro n
    constructor <;> linarith [neg_abs_le (u n), le_abs_self (u n), hb n]
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded (s := Set.Icc (-C) C) (Metric.isBounded_Icc (-C) C) hmem
  have ha' : a ∈ Set.Icc (-C) C := by simpa [isClosed_Icc.closure_eq] using ha
  refine ⟨a, ?_⟩
  change MapClusterPt a atTop u
  have hsub : MapClusterPt a atTop (u ∘ φ) := hlim.mapClusterPt
  exact hsub.of_comp hφ.tendsto_atTop

/-- Discrete intermediate crossing: if a sequence starts at or below `z`, ends at or
above `z`, and all its steps on `[p,q]` are at most `ε`, then it comes within `ε`
of `z` somewhere on `[p,q]`. -/
lemma exists_close_crossing {u : ℕ → ℝ} {p q : ℕ} (hpq : p ≤ q)
    {z ε : ℝ} (hε : 0 ≤ ε) (hp : u p ≤ z) (hq : z ≤ u q)
    (hstep : ∀ n, p ≤ n → n < q → |u (n + 1) - u n| ≤ ε) :
    ∃ n, p ≤ n ∧ n ≤ q ∧ |u n - z| ≤ ε := by
  by_cases hzp : z ≤ u p
  · exact ⟨p, le_rfl, hpq, by
      rw [abs_le]
      constructor <;> linarith⟩
  · have hup : u p < z := lt_of_not_ge hzp
    let P : ℕ → Prop := fun d => z ≤ u (p + d)
    have hP : ∃ d, P d := by
      refine ⟨q - p, ?_⟩
      have hpadd : p + (q - p) = q := Nat.add_sub_of_le hpq
      simpa [P, hpadd] using hq
    let d := Nat.find hP
    have hdP : P d := Nat.find_spec hP
    have hdpos : 0 < d := by
      by_contra hnot
      have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
      have hzp' : z ≤ u p := by simpa [P, hd0] using hdP
      exact hup.not_ge hzp'
    have hdm : d - 1 < d := by omega
    have hprev : ¬ P (d - 1) := Nat.find_min hP hdm
    have hPq : P (q - p) := by
      have hpadd : p + (q - p) = q := Nat.add_sub_of_le hpq
      simpa [P, hpadd] using hq
    have hle : d ≤ q - p := Nat.find_min' hP hPq
    have hltprev : u (p + (d - 1)) < z := lt_of_not_ge hprev
    have hstepd : |u (p + d) - u (p + (d - 1))| ≤ ε := by
      have hadd : p + (d - 1) + 1 = p + d := by omega
      have hbound : p ≤ p + (d - 1) ∧ p + (d - 1) < q := by
        constructor <;> omega
      simpa [hadd] using hstep (p + (d - 1)) hbound.1 hbound.2
    have hdP' : z ≤ u (p + d) := hdP
    have hdiff : u (p + d) - u (p + (d - 1)) ≤ ε := (abs_le.mp hstepd).2
    refine ⟨p + d, by omega, by omega, ?_⟩
    rw [abs_le]
    constructor <;> linarith

/-- If a sequence has vanishing increments, then its cluster set is order-convex. -/
lemma seqCluster_ordConvex {u : ℕ → ℝ}
    (hstep : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 0)) :
    ∀ x ∈ SeqCluster u, ∀ y ∈ SeqCluster u, ∀ z, x ≤ z → z ≤ y → z ∈ SeqCluster u := by
  intro x hx y hy z hxz hzy
  rcases eq_or_lt_of_le hxz with rfl | hxzlt
  · exact hx
  rcases eq_or_lt_of_le hzy with rfl | hzylt
  · exact hy
  rw [mem_seqCluster_iff] at hx hy ⊢
  intro ε hε N
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hstep_abs : Tendsto (fun n => |u (n + 1) - u n|) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using hstep.norm
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hstep_abs δ hδ
  let ηx : ℝ := min δ ((z - x) / 2)
  let ηy : ℝ := min δ ((y - z) / 2)
  have hηx : 0 < ηx := lt_min hδ (by linarith)
  have hηy : 0 < ηy := lt_min hδ (by linarith)
  obtain ⟨p, hpN, hpx⟩ := hx ηx hηx (max N N1)
  obtain ⟨q, hqN, hqy⟩ := hy ηy hηy (max p N1)
  have hpq' : p ≤ q := by
    have h1 : p ≤ max p N1 := le_max_left p N1
    exact le_trans h1 hqN
  have hpz : u p ≤ z := by
    have hlt : |u p - x| < ηx := hpx
    have hmid : u p < x + ηx := by
      have := (abs_lt.mp hlt).2
      linarith
    have hηle : ηx ≤ (z - x) / 2 := min_le_right _ _
    linarith
  have hqz : z ≤ u q := by
    have hlt : |u q - y| < ηy := hqy
    have hmid : y - ηy < u q := by
      have := (abs_lt.mp hlt).1
      linarith
    have hηle : ηy ≤ (y - z) / 2 := min_le_right _ _
    linarith
  have hstep_le : ∀ n, p ≤ n → n < q → |u (n + 1) - u n| ≤ δ := by
    intro n hpn hnq
    have hpN1 : N1 ≤ p := le_trans (le_max_right N N1) hpN
    have hnN1 : N1 ≤ n := le_trans hpN1 hpn
    have h := hN1 n hnN1
    have hlt : |u (n + 1) - u n| < δ := by
      simpa [Real.dist_eq] using h
    exact le_of_lt hlt
  obtain ⟨n, hpn, hnq, hnz⟩ := exists_close_crossing hpq' (le_of_lt hδ) hpz hqz hstep_le
  refine ⟨n, ?_, ?_⟩
  · exact le_trans (le_max_left N N1) (le_trans hpN hpn)
  · have hnz' : |u n - z| < ε := by
      dsimp [δ] at hnz
      linarith
    exact hnz'

/-- Under vanishing increments and boundedness, the cluster set is the closed interval
between the liminf and the limsup. -/
theorem seqCluster_eq_Icc_liminf_limsup {u : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, |u n| ≤ C)
    (hstep : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 0)) :
    SeqCluster u = Set.Icc (liminf u atTop) (limsup u atTop) := by
  have hlow : atTop.IsBoundedUnder (· ≥ ·) u :=
    isBoundedUnder_of_eventually_ge (a := -C)
      (Eventually.of_forall fun n => by linarith [neg_abs_le (u n), hb n])
  have hupp : atTop.IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of_eventually_le (a := C)
      (Eventually.of_forall fun n => by linarith [le_abs_self (u n), hb n])
  have hli_cluster : liminf u atTop ∈ SeqCluster u :=
    MapClusterPt.liminf (u := u) (f := atTop) hupp.isCoboundedUnder_ge hlow
  have hls_cluster : limsup u atTop ∈ SeqCluster u :=
    MapClusterPt.limsup (u := u) (f := atTop) hlow.isCoboundedUnder_le hupp
  have hconv := seqCluster_ordConvex hstep
  ext z
  constructor
  · intro hz
    constructor
    · exact MapClusterPt.liminf_le (u := u) (f := atTop) hz hlow
    · exact MapClusterPt.le_limsup (u := u) (f := atTop) hz hupp
  · intro hz
    exact hconv (liminf u atTop) hli_cluster (limsup u atTop) hls_cluster z hz.1 hz.2

/-- If two sequences differ by an infinitesimal, their cluster sets agree. -/
lemma seqCluster_eq_of_tendsto_sub_zero {f g : ℕ → ℝ}
    (hfg : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    SeqCluster f = SeqCluster g := by
  have hmono : ∀ {a b : ℕ → ℝ},
      Tendsto (fun n => a n - b n) atTop (𝓝 0) →
      SeqCluster a ⊆ SeqCluster b := by
    intro a b hab x hx
    rw [mem_seqCluster_iff] at hx ⊢
    intro ε hε N
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hab (ε / 2) (half_pos hε)
    obtain ⟨n, hnN, hnx⟩ := hx (ε / 2) (half_pos hε) (max N N0)
    have hnN0 : N0 ≤ n := le_trans (le_max_right N N0) hnN
    have hdist : |a n - b n| < ε / 2 := by
      have := hN0 n hnN0
      simpa [Real.dist_eq] using this
    refine ⟨n, le_trans (le_max_left N N0) hnN, ?_⟩
    calc
      |b n - x| = |(b n - a n) + (a n - x)| := by ring_nf
      _ ≤ |b n - a n| + |a n - x| := abs_add_le _ _
      _ = |a n - b n| + |a n - x| := by rw [abs_sub_comm]
      _ < ε := by linarith
  apply Set.Subset.antisymm
  · exact hmono hfg
  · have hgf : Tendsto (fun n => g n - f n) atTop (𝓝 0) := by
      simpa [neg_sub] using hfg.neg
    exact hmono hgf

/-- If a sequence differs from a bounded sequence by an infinitesimal, it is bounded. -/
lemma exists_abs_bound_of_tendsto_sub_zero {f g : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, |f n| ≤ C)
    (hfg : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    ∃ C' : ℝ, ∀ n, |g n| ≤ C' := by
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hfg 1 zero_lt_one
  let A : ℝ := ∑ n ∈ Finset.range N0, |g n|
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (f 0)) (hf 0)
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact Finset.sum_nonneg fun i hi => abs_nonneg (g i)
  refine ⟨A + C + 2, fun n => ?_⟩
  by_cases hn : n < N0
  · have hleA : |g n| ≤ A := by
      have := Finset.single_le_sum (f := fun i => |g i|)
        (fun i hi => abs_nonneg (g i)) (Finset.mem_range.mpr hn)
      simpa [A] using this
    linarith
  · have hnN0 : N0 ≤ n := le_of_not_gt hn
    have hdist : |f n - g n| < 1 := by
      have := hN0 n hnN0
      simpa [Real.dist_eq] using this
    have hgabs : |g n| ≤ C + 1 := by
      calc
        |g n| = |f n + (-(f n - g n))| := by
          congr 1
          ring
        _ ≤ |f n| + |-(f n - g n)| := abs_add_le _ _
        _ = |f n| + |f n - g n| := by rw [abs_neg]
        _ ≤ C + 1 := by linarith [hf n]
    linarith

/-- A bounded sequence differing infinitesimally from another sequence has the same
liminf and limsup. -/
lemma liminf_limsup_eq_of_tendsto_sub_zero {f g : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, |f n| ≤ C)
    (hfg : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    liminf f atTop = liminf g atTop ∧ limsup f atTop = limsup g atTop := by
  have h_cluster := seqCluster_eq_of_tendsto_sub_zero hfg
  rcases exists_abs_bound_of_tendsto_sub_zero hf hfg with ⟨C', hC'⟩
  have hgl : atTop.IsBoundedUnder (· ≥ ·) g :=
    isBoundedUnder_of_eventually_ge (a := -C')
      (Eventually.of_forall fun n => by linarith [neg_abs_le (g n), hC' n])
  have hgu : atTop.IsBoundedUnder (· ≤ ·) g :=
    isBoundedUnder_of_eventually_le (a := C')
      (Eventually.of_forall fun n => by linarith [le_abs_self (g n), hC' n])
  have hfl : atTop.IsBoundedUnder (· ≥ ·) f :=
    isBoundedUnder_of_eventually_ge (a := -C)
      (Eventually.of_forall fun n => by linarith [neg_abs_le (f n), hf n])
  have hfu : atTop.IsBoundedUnder (· ≤ ·) f :=
    isBoundedUnder_of_eventually_le (a := C)
      (Eventually.of_forall fun n => by linarith [le_abs_self (f n), hf n])
  have hlf : IsLeast (SeqCluster f) (liminf f atTop) :=
    isLeast_mapClusterPt_liminf (u := f) (f := atTop) hfu.isCoboundedUnder_ge hfl
  have hlg : IsLeast (SeqCluster g) (liminf g atTop) :=
    isLeast_mapClusterPt_liminf (u := g) (f := atTop) hgu.isCoboundedUnder_ge hgl
  have hlf' : IsGreatest (SeqCluster f) (limsup f atTop) :=
    isGreatest_mapClusterPt_limsup (u := f) (f := atTop) hfl.isCoboundedUnder_le hfu
  have hlg' : IsGreatest (SeqCluster g) (limsup g atTop) :=
    isGreatest_mapClusterPt_limsup (u := g) (f := atTop) hgl.isCoboundedUnder_le hgu
  have hlgi : IsLeast (SeqCluster f) (liminf g atTop) := by
    simpa [h_cluster] using hlg
  have hlgi' : IsGreatest (SeqCluster f) (limsup g atTop) := by
    simpa [h_cluster] using hlg'
  exact ⟨hlf.unique hlgi, hlf'.unique hlgi'⟩

/-- If a bounded sequence differs infinitesimally from a sequence with vanishing
increments, then its cluster set is the closed interval between its liminf and limsup. -/
theorem seqCluster_eq_Icc_of_close_to_vanishing_increments {f g : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, |f n| ≤ C)
    (hclose : Tendsto (fun n => f n - g n) atTop (𝓝 0))
    (hstepg : Tendsto (fun n => g (n + 1) - g n) atTop (𝓝 0)) :
    SeqCluster f = Set.Icc (liminf f atTop) (limsup f atTop) := by
  have hfg := seqCluster_eq_of_tendsto_sub_zero hclose
  have ⟨hli, hls⟩ := liminf_limsup_eq_of_tendsto_sub_zero hf hclose
  rcases exists_abs_bound_of_tendsto_sub_zero hf hclose with ⟨C', hC'⟩
  have hgcluster := seqCluster_eq_Icc_liminf_limsup hC' hstepg
  rw [hfg, hli, hls]
  exact hgcluster


/-- Two sequences differing by an infinitesimal converge to the same point, for any
prescribed limit. -/
lemma tendsto_iff_of_tendsto_sub_zero {f g : ℕ → ℝ} {a : ℝ}
    (hfg : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 a) ↔ Tendsto g atTop (𝓝 a) := by
  constructor
  · intro hf
    have hsub := hf.sub hfg
    have heq : (fun n => f n - (f n - g n)) = g := by
      funext n
      ring
    simpa [heq] using hsub
  · intro hg
    have hadd := hg.add hfg
    have heq : (fun n => g n + (f n - g n)) = f := by
      funext n
      ring
    simpa [heq] using hadd

/-- Existence of a limit is preserved by an infinitesimal perturbation. -/
lemma exists_tendsto_iff_of_tendsto_sub_zero {f g : ℕ → ℝ}
    (hfg : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    (∃ a : ℝ, Tendsto f atTop (𝓝 a)) ↔ (∃ a : ℝ, Tendsto g atTop (𝓝 a)) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (tendsto_iff_of_tendsto_sub_zero hfg).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (tendsto_iff_of_tendsto_sub_zero hfg).mpr ha⟩

/-- A bounded real sequence converges iff its liminf equals its limsup. -/
lemma exists_tendsto_iff_liminf_eq_limsup {u : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, |u n| ≤ C) :
    (∃ a : ℝ, Tendsto u atTop (𝓝 a)) ↔
      liminf u atTop = limsup u atTop := by
  have hlow : atTop.IsBoundedUnder (· ≥ ·) u :=
    isBoundedUnder_of_eventually_ge (a := -C)
      (Eventually.of_forall fun n => by linarith [neg_abs_le (u n), hb n])
  have hupp : atTop.IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of_eventually_le (a := C)
      (Eventually.of_forall fun n => by linarith [le_abs_self (u n), hb n])
  constructor
  · rintro ⟨a, ha⟩
    exact ha.liminf_eq.trans ha.limsup_eq.symm
  · intro hEq
    exact ⟨liminf u atTop, tendsto_of_liminf_eq_limsup rfl hEq.symm hupp hlow⟩

/-- Partial sums of a real sequence. -/
noncomputable def runSum (a : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ n ∈ Finset.range K, a n

/-- The running (Cesàro) mean of a real sequence.  The value at `K = 0` is `0`. -/
noncomputable def runMean (a : ℕ → ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * runSum a K

lemma runMean_abs_le {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n, |a n| ≤ M) (K : ℕ) : |runMean a K| ≤ M := by
  by_cases hK : K = 0
  · subst K
    simpa [runMean, runSum] using hM
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
  have hsum : |runSum a K| ≤ M * K := by
    calc
      |runSum a K| ≤ ∑ n ∈ Finset.range K, |a n| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range K, M := by
        exact Finset.sum_le_sum fun n _ => ha n
      _ = M * K := by
        simp [mul_comm]
  rw [runMean, abs_mul, abs_inv, abs_of_nonneg (le_of_lt hKpos)]
  calc
    (K : ℝ)⁻¹ * |runSum a K| ≤ (K : ℝ)⁻¹ * (M * K) := by
      exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hKpos))
    _ = M := by
      field_simp [hKpos.ne']

/-- One-step formula for the running mean. -/
lemma runMean_succ_sub (a : ℕ → ℝ) (K : ℕ) :
    runMean a (K + 1) - runMean a K = (a K - runMean a K) / ((K : ℝ) + 1) := by
  by_cases hK : K = 0
  · subst K
    simp [runMean, runSum]
  · have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    have hK1 : ((K : ℝ) + 1) ≠ 0 := by positivity
    simp only [runMean, runSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hKne, hK1]
    ring

/-- For any sequence bounded by `1`, the increments of its running mean tend to `0`. -/
theorem runMean_step_tendsto_zero {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) :
    Tendsto (fun K => runMean a (K + 1) - runMean a K) atTop (𝓝 0) := by
  have hmean : ∀ K, |runMean a K| ≤ 1 :=
    runMean_abs_le zero_le_one ha
  have hbound : ∀ K : ℕ, ‖runMean a (K + 1) - runMean a K‖ ≤
      2 * (1 / ((K : ℝ) + 1)) := by
    intro K
    rw [Real.norm_eq_abs]
    rw [runMean_succ_sub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
    have hnum : |a K - runMean a K| ≤ 2 := by
      calc
        |a K - runMean a K| ≤ |a K| + |runMean a K| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (ha K) (hmean K)
        _ = 2 := by norm_num
    calc
      |a K - runMean a K| / ((K : ℝ) + 1) ≤ 2 / ((K : ℝ) + 1) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * (1 / ((K : ℝ) + 1)) := by ring
  have hlim : Tendsto (fun K : ℕ => 2 * (1 / ((K : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact squeeze_zero_norm hbound hlim

/-- Weighted average of the running means of a family of sequences. -/
noncomputable def weightedMean {ι : Type*} (w : ι → ℝ) (g : ι → ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑' i, w i * runMean (g i) K

lemma summable_weighted_runMean {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ} {M : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) (hM : 0 ≤ M)
    (hg : ∀ i k, |g i k| ≤ M) (K : ℕ) :
    Summable (fun i => w i * runMean (g i) K) := by
  refine Summable.of_norm_bounded (g := fun i => w i * M) (hw.mul_right M) ?_
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
  exact mul_le_mul_of_nonneg_left (runMean_abs_le hM (hg i) K) (hw0 i)

/-- The increment of a weighted average is the weighted average of increments. -/
lemma weightedMean_succ_sub {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ} {M : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) (hM : 0 ≤ M)
    (hg : ∀ i k, |g i k| ≤ M) (K : ℕ) :
    weightedMean w g (K + 1) - weightedMean w g K =
      ∑' i, w i * (runMean (g i) (K + 1) - runMean (g i) K) := by
  have hA := summable_weighted_runMean hw0 hw hM hg (K + 1)
  have hB := summable_weighted_runMean hw0 hw hM hg K
  rw [weightedMean, weightedMean, ← Summable.tsum_sub hA hB]
  exact tsum_congr fun i => by ring

/-- Explicit bound for one increment of a weighted average. -/
lemma weightedMean_step_bound {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ} {M : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) (hM : 0 ≤ M)
    (hg : ∀ i k, |g i k| ≤ M) (K : ℕ) :
    |weightedMean w g (K + 1) - weightedMean w g K| ≤
      (2 * M * (∑' i, w i)) / ((K : ℝ) + 1) := by
  let W : ℝ := ∑' i, w i
  have hW0 : 0 ≤ W := tsum_nonneg hw0
  let Δ : ι → ℝ := fun i => runMean (g i) (K + 1) - runMean (g i) K
  have hΔ : ∀ i, |Δ i| ≤ 2 * M / ((K : ℝ) + 1) := by
    intro i
    dsimp [Δ]
    rw [runMean_succ_sub, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
    have hmeani : |runMean (g i) K| ≤ M := runMean_abs_le hM (hg i) K
    have hnum : |g i K - runMean (g i) K| ≤ 2 * M := by
      calc
        |g i K - runMean (g i) K| ≤ |g i K| + |runMean (g i) K| := abs_sub _ _
        _ ≤ M + M := add_le_add (hg i K) hmeani
        _ = 2 * M := by ring
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hnorm_summable : Summable (fun i => ‖w i * Δ i‖) := by
    refine Summable.of_norm_bounded (g := fun i => w i * (2 * M / ((K : ℝ) + 1)))
      (hw.mul_right (2 * M / ((K : ℝ) + 1))) ?_
    intro i
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)] using
      mul_le_mul_of_nonneg_left (hΔ i) (hw0 i)
  have hsum_le : ∑' i, ‖w i * Δ i‖ ≤ ∑' i, w i * (2 * M / ((K : ℝ) + 1)) := by
    refine Summable.tsum_le_tsum (fun i => ?_) hnorm_summable
      (hw.mul_right (2 * M / ((K : ℝ) + 1)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
    exact mul_le_mul_of_nonneg_left (hΔ i) (hw0 i)
  have htsum_eq : (∑' i, w i * (2 * M / ((K : ℝ) + 1))) =
      W * (2 * M / ((K : ℝ) + 1)) := by
    dsimp [W]
    rw [tsum_mul_right]
  calc
    |weightedMean w g (K + 1) - weightedMean w g K|
        = ‖∑' i, w i * Δ i‖ := by
          rw [weightedMean_succ_sub hw0 hw hM hg K, Real.norm_eq_abs]
    _ ≤ ∑' i, ‖w i * Δ i‖ := norm_tsum_le_tsum_norm hnorm_summable
    _ ≤ W * (2 * M / ((K : ℝ) + 1)) := by simpa [htsum_eq] using hsum_le
    _ = (2 * M * W) / ((K : ℝ) + 1) := by ring

/-- Increments of a weighted running average of uniformly bounded sequences tend to `0`. -/
theorem weightedMean_step_tendsto_zero {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ} {M : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) (hM : 0 ≤ M)
    (hg : ∀ i k, |g i k| ≤ M) :
    Tendsto (fun K => weightedMean w g (K + 1) - weightedMean w g K) atTop (𝓝 0) := by
  have hbound : ∀ K : ℕ, ‖weightedMean w g (K + 1) - weightedMean w g K‖ ≤
      (2 * M * (∑' i, w i)) * (1 / ((K : ℝ) + 1)) := by
    intro K
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using
      (weightedMean_step_bound (w := w) (g := g) (M := M) hw0 hw hM hg K)
  have hlim : Tendsto (fun K : ℕ => (2 * M * (∑' i, w i)) * (1 / ((K : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (2 * M * (∑' i, w i))
  exact squeeze_zero_norm hbound hlim

/-- Abstract form of the reduction in Theorem A: a sequence differing infinitesimally
from a weighted running average has cluster set the closed interval between liminf and limsup. -/
theorem weightedMean_approx_cluster_eq_Icc {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ} {M C : ℝ}
    {f : ℕ → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) (hM : 0 ≤ M)
    (hg : ∀ i k, |g i k| ≤ M) (hf : ∀ n, |f n| ≤ C)
    (hclose : Tendsto (fun K => f K - weightedMean w g K) atTop (𝓝 0)) :
    SeqCluster f = Set.Icc (liminf f atTop) (limsup f atTop) :=
  seqCluster_eq_Icc_of_close_to_vanishing_increments hf hclose
    (weightedMean_step_tendsto_zero hw0 hw hM hg)

/-- Realisation lemma behind the sharpness assertion of Remark 3.4: with summable
non-negative weights of total mass `W`, every number in `[-M W, M W]` is an absolutely
convergent signed weighted sum with coefficients in `[-M, M]`. -/
theorem weighted_hasSum_range_eq_Icc {ι : Type*} {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) {M : ℝ} (hM : 0 ≤ M) :
    {y : ℝ | ∃ x : ι → ℝ, (∀ i, |x i| ≤ M) ∧ HasSum (fun i => w i * x i) y} =
      Set.Icc (-(M * (∑' i, w i))) (M * (∑' i, w i)) := by
  let W : ℝ := ∑' i, w i
  have hW0 : 0 ≤ W := tsum_nonneg hw0
  let S : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (-M) M
  let Φ : (ι → ℝ) → ℝ := fun x => ∑' i, w i * x i
  have hcont : ContinuousOn Φ S := by
    refine continuousOn_tsum (u := fun i => w i * M) ?_ (hw.mul_right M) ?_
    · intro i
      exact (continuous_const.mul (continuous_apply i)).continuousOn
    · intro i x hx
      have hxi : |x i| ≤ M := by
        have := hx i (Set.mem_univ i)
        exact abs_le.mpr (by simpa [S] using this)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
      exact mul_le_mul_of_nonneg_left hxi (hw0 i)
  have hSconn : IsPreconnected S := by
    simpa [S] using
      (isPreconnected_univ_pi (s := fun _ : ι => Set.Icc (-M) M)
        (fun _ => isPreconnected_Icc))
  have himg : IsPreconnected (Φ '' S) := hSconn.image Φ hcont
  have hxplus : (fun _ : ι => M) ∈ S := by
    intro i hi
    constructor <;> linarith
  have hxminus : (fun _ : ι => -M) ∈ S := by
    intro i hi
    constructor <;> linarith
  have hΦplus : Φ (fun _ : ι => M) = M * W := by
    dsimp [Φ, W]
    rw [tsum_mul_right]
    ring
  have hΦminus : Φ (fun _ : ι => -M) = -(M * W) := by
    dsimp [Φ, W]
    rw [tsum_mul_right]
    ring
  have hmem_plus : M * W ∈ Φ '' S := ⟨fun _ : ι => M, hxplus, hΦplus⟩
  have hmem_minus : -(M * W) ∈ Φ '' S := ⟨fun _ : ι => -M, hxminus, hΦminus⟩
  have hIcc_subset : Set.Icc (-(M * W)) (M * W) ⊆ Φ '' S :=
    himg.Icc_subset hmem_minus hmem_plus
  ext y
  constructor
  · rintro ⟨x, hxr, hsum⟩
    have hsummable_wx : Summable (fun i => w i * x i) :=
      hsum.summable
    have hnorm_sum : Summable (fun i => ‖w i * x i‖) := by
      simpa [Real.norm_eq_abs] using hsummable_wx.abs
    have hpoint : ∀ i, ‖w i * x i‖ ≤ w i * M := by
      intro i
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
      exact mul_le_mul_of_nonneg_left (hxr i) (hw0 i)
    have hle : |y| ≤ M * W := by
      rw [← hsum.tsum_eq]
      calc
        |∑' i, w i * x i| = ‖∑' i, w i * x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' i, ‖w i * x i‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' i, w i * M :=
          Summable.tsum_le_tsum hpoint hnorm_sum (hw.mul_right M)
        _ = M * W := by
          rw [tsum_mul_right]
          dsimp [W]
          ring
    rw [Set.mem_Icc]
    have hMW : 0 ≤ M * W := mul_nonneg hM hW0
    constructor <;> linarith [abs_le.mp hle |>.1, abs_le.mp hle |>.2]
  · intro hy
    obtain ⟨x, hxS, hxΦ⟩ := hIcc_subset hy
    have hxr : ∀ i, |x i| ≤ M := by
      intro i
      have := hxS i (Set.mem_univ i)
      exact abs_le.mpr (by simpa [S] using this)
    have hsummable_wx : Summable (fun i => w i * x i) := by
      refine Summable.of_norm_bounded (g := fun i => w i * M) (hw.mul_right M) ?_
      intro i
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
      exact mul_le_mul_of_nonneg_left (hxr i) (hw0 i)
    refine ⟨x, hxr, ?_⟩
    rw [← hxΦ]
    exact hsummable_wx.hasSum


/-- Weighted-average form of the liminf/limsup clause of Theorem A. -/
theorem weightedMean_approx_liminf_limsup_eq {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ}
    {C : ℝ} {f : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ C)
    (hclose : Tendsto (fun K => f K - weightedMean w g K) atTop (𝓝 0)) :
    liminf f atTop = liminf (weightedMean w g) atTop ∧
      limsup f atTop = limsup (weightedMean w g) atTop :=
  liminf_limsup_eq_of_tendsto_sub_zero hf hclose

/-- Convergence criterion in weighted-average form: `f` converges iff its weighted
running averages converge, with the same limit. -/
theorem weightedMean_approx_exists_tendsto_iff {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ}
    {f : ℕ → ℝ} (hclose : Tendsto (fun K => f K - weightedMean w g K) atTop (𝓝 0)) :
    (∃ a : ℝ, Tendsto f atTop (𝓝 a)) ↔
      (∃ a : ℝ, Tendsto (weightedMean w g) atTop (𝓝 a)) :=
  exists_tendsto_iff_of_tendsto_sub_zero hclose

/-- The compact box of all real sequences uniformly bounded by `M`. -/
def boundedBox (M : ℝ) : Set (ℕ → ℝ) :=
  Set.univ.pi fun _ : ℕ => Set.Icc (-M) M

lemma isCompact_boundedBox (M : ℝ) : IsCompact (boundedBox M) := by
  simpa [boundedBox] using
    (isCompact_univ_pi (s := fun _ : ℕ => Set.Icc (-M) M)
      (fun _ : ℕ => isCompact_Icc))

/-- Diagonal compactness/Helly selection: a uniformly bounded sequence of functions
`f_i : ℕ → ℝ` has a subsequence converging pointwise at every coordinate. -/
theorem exists_pointwise_convergent_subseq_of_uniform_bound
    {f : ℕ → ℕ → ℝ} {M : ℝ}
    (hf : ∀ i k, |f i k| ≤ M) :
    ∃ (φ : ℕ → ℕ) (a : ℕ → ℝ), StrictMono φ ∧
      ∀ k : ℕ, Tendsto (fun i => f (φ i) k) atTop (𝓝 (a k)) := by
  have hmem : ∀ i : ℕ, f i ∈ boundedBox M := by
    intro i k _
    constructor <;> linarith [neg_abs_le (f i k), le_abs_self (f i k), hf i k]
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    (isCompact_boundedBox M).tendsto_subseq hmem
  refine ⟨φ, a, hφ, ?_⟩
  intro k
  have hcoord : Tendsto (fun i => (f (φ i)) k) atTop (𝓝 (a k)) :=
    ((continuous_apply k).tendsto a).comp hlim
  simpa [Function.comp_def] using hcoord

/-- Block lengths growing fast enough: `L_{j+1} = (j+3) L_j`, `L_0 = 1`. -/
def blockLen : ℕ → ℕ
  | 0 => 1
  | j + 1 => (j + 3) * blockLen j

/-- Endpoint of the `j`-th block, i.e. the total length of blocks `0,...,j-1`. -/
noncomputable def blockEnd (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, blockLen i

lemma blockLen_pos : ∀ j : ℕ, 0 < blockLen j := by
  intro j
  induction j with
  | zero => simp [blockLen]
  | succ j ih =>
    simp only [blockLen]
    positivity

lemma blockEnd_zero : blockEnd 0 = 0 := by
  simp [blockEnd]

lemma blockEnd_succ (j : ℕ) : blockEnd (j + 1) = blockEnd j + blockLen j := by
  simp [blockEnd, Finset.sum_range_succ]

lemma blockEnd_lt_succ (j : ℕ) : blockEnd j < blockEnd (j + 1) := by
  rw [blockEnd_succ]
  exact Nat.lt_add_of_pos_right (blockLen_pos j)

lemma blockEnd_strictMono : StrictMono blockEnd :=
  strictMono_nat_of_lt_succ blockEnd_lt_succ

lemma blockEnd_monotone : Monotone blockEnd := blockEnd_strictMono.monotone

lemma blockEnd_pos (j : ℕ) (hj : 1 ≤ j) : 0 < blockEnd j := by
  have h0lt : 0 < j := by omega
  simpa [blockEnd_zero] using blockEnd_strictMono h0lt

lemma blockEnd_ge (j : ℕ) : j ≤ blockEnd j := by
  induction j with
  | zero => simp [blockEnd]
  | succ j ih =>
    rw [blockEnd_succ]
    have := blockLen_pos j
    omega

lemma blockEnd_exists_gt (n : ℕ) : ∃ j, n < blockEnd (j + 1) := by
  refine ⟨n, ?_⟩
  have := blockEnd_ge (n + 1)
  omega

/-- The index of the block containing `n`. -/
noncomputable def blockIndex (n : ℕ) : ℕ :=
  Nat.find (blockEnd_exists_gt n)

lemma blockIndex_spec (n : ℕ) : n < blockEnd (blockIndex n + 1) :=
  Nat.find_spec (blockEnd_exists_gt n)

/-- The sign of block `j`: `+1` for even `j`, `-1` for odd `j`. -/
def blockSign (j : ℕ) : ℝ :=
  if j % 2 = 0 then 1 else -1

lemma blockSign_abs (j : ℕ) : |blockSign j| = 1 := by
  unfold blockSign
  split_ifs <;> norm_num

/-- The ±1 block profile. -/
noncomputable def blockProfile (n : ℕ) : ℝ :=
  blockSign (blockIndex n)

lemma blockIndex_eq_of_mem_block {j n : ℕ}
    (hj : blockEnd j ≤ n) (hn : n < blockEnd (j + 1)) : blockIndex n = j := by
  apply le_antisymm
  · exact Nat.find_min' (blockEnd_exists_gt n) hn
  · by_contra hnot
    have hlt : blockIndex n < j := lt_of_not_ge hnot
    have hspec : n < blockEnd (blockIndex n + 1) := blockIndex_spec n
    have hle : blockEnd (blockIndex n + 1) ≤ blockEnd j :=
      blockEnd_monotone (by omega)
    exact not_lt_of_ge (le_trans hle hj) hspec

lemma blockProfile_eq_of_mem_block {j n : ℕ}
    (hj : blockEnd j ≤ n) (hn : n < blockEnd (j + 1)) :
    blockProfile n = blockSign j := by
  simp [blockProfile, blockIndex_eq_of_mem_block hj hn]

lemma blockProfile_abs_le_one (n : ℕ) : |blockProfile n| ≤ 1 := by
  rw [blockProfile, blockSign_abs]

lemma blockEnd_le_two_mul_blockLen (j : ℕ) :
    blockEnd (j + 1) ≤ 2 * blockLen j := by
  induction j with
  | zero => simp [blockEnd, blockLen]
  | succ j ih =>
    rw [blockEnd_succ]
    have h2 : 2 * blockLen j ≤ blockLen (j + 1) := by
      rw [show blockLen (j + 1) = (j + 3) * blockLen j from rfl]
      have hmul := Nat.mul_le_mul_right (blockLen j) (by omega : 2 ≤ j + 3)
      simpa [mul_comm] using hmul
    omega

/-- Sum of `blockProfile` over a complete initial union of blocks. -/
lemma sum_blockProfile_range_blockEnd (j : ℕ) :
    (∑ n ∈ Finset.range (blockEnd j), blockProfile n) =
      ∑ i ∈ Finset.range j, blockSign i * (blockLen i : ℝ) := by
  induction j with
  | zero => simp [blockEnd]
  | succ j ih =>
    rw [blockEnd_succ]
    rw [Finset.sum_range_add]
    rw [ih]
    have htail :
        (∑ x ∈ Finset.range (blockLen j), blockProfile (blockEnd j + x)) =
          blockSign j * (blockLen j : ℝ) := by
      calc
        (∑ x ∈ Finset.range (blockLen j), blockProfile (blockEnd j + x))
            = ∑ _x ∈ Finset.range (blockLen j), blockSign j := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              have hxlt : x < blockLen j := Finset.mem_range.mp hx
              exact blockProfile_eq_of_mem_block (by omega) (by rw [blockEnd_succ]; omega)
        _ = blockSign j * (blockLen j : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
    rw [htail]
    rw [Finset.sum_range_succ]

lemma abs_sum_blockProfile_range_blockEnd_le (j : ℕ) :
    |∑ n ∈ Finset.range (blockEnd j), blockProfile n| ≤ (blockEnd j : ℝ) := by
  calc
    |∑ n ∈ Finset.range (blockEnd j), blockProfile n|
        ≤ ∑ n ∈ Finset.range (blockEnd j), |blockProfile n| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range (blockEnd j), (1 : ℝ) := by
          exact Finset.sum_le_sum fun n _ => blockProfile_abs_le_one n
    _ = (blockEnd j : ℝ) := by
          simp

/-- A bound for `blockEnd j / blockEnd (j+1)` showing that the new block dominates
all previous blocks. -/
lemma blockEnd_div_blockEnd_succ_le (j : ℕ) :
    (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) ≤ 2 / ((j : ℝ) + 2) := by
  by_cases hj : j = 0
  · subst j
    simp [blockEnd_zero, blockEnd_succ, blockLen]
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    have hBnat : blockEnd j ≤ 2 * blockLen (j - 1) := by
      have h := blockEnd_le_two_mul_blockLen (j - 1)
      have hsub : j - 1 + 1 = j := by omega
      simpa [hsub] using h
    have hLnat : blockLen j = (j + 2) * blockLen (j - 1) := by
      have hj' : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj']
      rw [show blockLen ((j - 1) + 1) = ((j + 2)) * blockLen (j - 1) by
        dsimp [blockLen]
        congr 1
        omega]
    have hBcast : (blockEnd j : ℝ) ≤ 2 * (blockLen (j - 1) : ℝ) := by
      exact_mod_cast hBnat
    have hLcast : (blockLen j : ℝ) = ((j : ℝ) + 2) * (blockLen (j - 1) : ℝ) := by
      rw [hLnat]
      push_cast
      ring
    have hLprev : (0 : ℝ) < blockLen (j - 1) := by
      exact_mod_cast blockLen_pos (j - 1)
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hsucc : blockEnd (j + 1) = blockEnd j + blockLen j := blockEnd_succ j
    rw [hsucc]
    push_cast
    rw [hLcast]
    rw [div_le_div_iff₀ (by positivity) hj2]
    have hj2' : 0 ≤ (j : ℝ) + 2 := le_of_lt hj2
    nlinarith [hBcast, hLprev, hj2']

lemma boundary_ratio_tendsto_zero :
    Tendsto (fun j : ℕ => 2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ))
      atTop (𝓝 0) := by
  have hnonneg : ∀ j : ℕ, 0 ≤ 2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) := by
    intro j
    positivity
  have hle : ∀ j : ℕ, 2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) ≤
      4 / ((j : ℝ) + 2) := by
    intro j
    have h := blockEnd_div_blockEnd_succ_le j
    calc
      2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ)
          = 2 * ((blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ)) := by ring
      _ ≤ 2 * (2 / ((j : ℝ) + 2)) := by
          exact mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 4 / ((j : ℝ) + 2) := by ring
  have hnat : Tendsto (fun j : ℕ => ((j : ℝ) + 2)) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa [Function.comp_def, Nat.cast_add] using h
  have hinv : Tendsto (fun j : ℕ => (((j : ℝ) + 2)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hlim : Tendsto (fun j : ℕ => 4 / ((j : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul 4
  exact squeeze_zero hnonneg hle hlim

/-- At the end of block `j`, the running mean of the block profile is within
`2 blockEnd j / blockEnd (j+1)` of the block sign. -/
lemma runMean_blockProfile_blockEnd_sub_le (j : ℕ) :
    |runMean blockProfile (blockEnd (j + 1)) - blockSign j| ≤
      2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) := by
  let S : ℝ := ∑ n ∈ Finset.range (blockEnd j), blockProfile n
  have hsum_decomp : runSum blockProfile (blockEnd (j + 1)) =
      S + blockSign j * (blockLen j : ℝ) := by
    dsimp [S, runSum]
    rw [blockEnd_succ, Finset.sum_range_add]
    congr 1
    calc
      (∑ x ∈ Finset.range (blockLen j), blockProfile (blockEnd j + x))
          = ∑ _x ∈ Finset.range (blockLen j), blockSign j := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hxlt : x < blockLen j := Finset.mem_range.mp hx
            exact blockProfile_eq_of_mem_block (by omega) (by rw [blockEnd_succ]; omega)
      _ = blockSign j * (blockLen j : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  have hbj : (blockEnd (j + 1) : ℕ) = blockEnd j + blockLen j := blockEnd_succ j
  have hden_nat : 0 < blockEnd (j + 1) := by
    have := blockLen_pos j
    rw [hbj]
    omega
  have hden : (0 : ℝ) < (blockEnd (j + 1) : ℝ) := by exact_mod_cast hden_nat
  have hD : ((blockEnd (j + 1) : ℕ) : ℝ) =
      (blockEnd j : ℝ) + (blockLen j : ℝ) := by
    rw [hbj]; push_cast; ring
  have hLpos : (0 : ℝ) < blockLen j := by exact_mod_cast blockLen_pos j
  have hDne : ((blockEnd j : ℝ) + (blockLen j : ℝ)) ≠ 0 := by positivity
  have hdiff : runMean blockProfile (blockEnd (j + 1)) - blockSign j =
      (S - blockSign j * (blockEnd j : ℝ)) / (blockEnd (j + 1) : ℝ) := by
    rw [runMean, hsum_decomp, hD]
    field_simp [hDne]
    ring
  have hSbound : |S| ≤ (blockEnd j : ℝ) := by
    simpa [S] using abs_sum_blockProfile_range_blockEnd_le j
  have hnum : |S - blockSign j * (blockEnd j : ℝ)| ≤ 2 * (blockEnd j : ℝ) := by
    calc
      |S - blockSign j * (blockEnd j : ℝ)| ≤ |S| + |blockSign j * (blockEnd j : ℝ)| :=
        abs_sub _ _
      _ = |S| + |blockSign j| * |(blockEnd j : ℝ)| := by rw [abs_mul]
      _ = |S| + (blockEnd j : ℝ) := by
        have hBabs : |(blockEnd j : ℝ)| = (blockEnd j : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg (blockEnd j))
        rw [blockSign_abs, one_mul, hBabs]
      _ ≤ (blockEnd j : ℝ) + (blockEnd j : ℝ) := by linarith
      _ = 2 * (blockEnd j : ℝ) := by ring
  rw [hdiff, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right hnum (le_of_lt hden)

/-- The block profile has `+1` and `-1` as cluster points of its running means. -/
lemma blockProfile_cluster_one : (1 : ℝ) ∈ SeqCluster (runMean blockProfile) := by
  rw [mem_seqCluster_iff]
  intro ε hε N
  have hratio := boundary_ratio_tendsto_zero
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hratio (ε / 2) (half_pos hε)
  -- choose an even block index `j ≥ max J N` and `j ≥ 1`.
  let j : ℕ := 2 * (max (max J N) 1)
  have hj_ge : max (max J N) 1 ≤ j := by
    dsimp [j]; omega
  have hjJ : J ≤ j := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj_ge)
  have hjN : N ≤ j := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj_ge)
  have hj_pos : 1 ≤ j := le_trans (le_max_right _ _) hj_ge
  have hj_even : j % 2 = 0 := by
    dsimp [j]; omega
  have hsign : blockSign j = 1 := by
    simp [blockSign, hj_even]
  have hdist : dist (2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ)) 0 < ε / 2 := hJ j hjJ
  have hratio_lt : 2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) < ε / 2 := by
    simpa [Real.dist_eq] using hdist
  refine ⟨blockEnd (j + 1), ?_, ?_⟩
  · have := blockEnd_ge (j + 1)
    omega
  · have hbound := runMean_blockProfile_blockEnd_sub_le j
    rw [hsign] at hbound
    calc
      |runMean blockProfile (blockEnd (j + 1)) - 1| ≤
          2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) := hbound
      _ < ε := by linarith

lemma blockProfile_cluster_neg_one : (-1 : ℝ) ∈ SeqCluster (runMean blockProfile) := by
  rw [mem_seqCluster_iff]
  intro ε hε N
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp boundary_ratio_tendsto_zero (ε / 2) (half_pos hε)
  let j : ℕ := 2 * (max (max J N) 1) + 1
  have hj_ge : max (max J N) 1 ≤ j := by
    dsimp [j]; omega
  have hjJ : J ≤ j := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj_ge)
  have hsign : blockSign j = -1 := by
    unfold blockSign
    have : j % 2 = 1 := by dsimp [j]; omega
    simp [this]
  have hdist : dist (2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ)) 0 < ε / 2 := hJ j hjJ
  have hratio_lt : 2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) < ε / 2 := by
    simpa [Real.dist_eq] using hdist
  refine ⟨blockEnd (j + 1), ?_, ?_⟩
  · have hjN : N ≤ j := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj_ge)
    have := blockEnd_ge (j + 1)
    omega
  · have hbound := runMean_blockProfile_blockEnd_sub_le j
    rw [hsign] at hbound
    calc
      |runMean blockProfile (blockEnd (j + 1)) - (-1)| ≤
          2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) := hbound
      _ < ε := by linarith

/-- Exact cluster set of the running means of the block profile. -/
theorem blockProfile_runMean_clusterSet :
    SeqCluster (runMean blockProfile) = Set.Icc (-1 : ℝ) 1 := by
  have hb : ∀ n, |runMean blockProfile n| ≤ (1 : ℝ) :=
    fun n => runMean_abs_le zero_le_one blockProfile_abs_le_one n
  have hstep : Tendsto (fun K => runMean blockProfile (K + 1) - runMean blockProfile K)
      atTop (𝓝 0) :=
    runMean_step_tendsto_zero blockProfile_abs_le_one
  have hIcc := seqCluster_eq_Icc_liminf_limsup (u := runMean blockProfile) (C := 1) hb hstep
  have hsub := seqCluster_subset_Icc_of_abs_le (u := runMean blockProfile) (C := 1) hb
  have hpos : (1 : ℝ) ∈ SeqCluster (runMean blockProfile) := blockProfile_cluster_one
  have hneg : (-1 : ℝ) ∈ SeqCluster (runMean blockProfile) := blockProfile_cluster_neg_one
  have hlow : atTop.IsBoundedUnder (· ≥ ·) (runMean blockProfile) :=
    isBoundedUnder_of_eventually_ge (a := -1)
      (Eventually.of_forall fun n => by linarith [neg_abs_le (runMean blockProfile n), hb n])
  have hupp : atTop.IsBoundedUnder (· ≤ ·) (runMean blockProfile) :=
    isBoundedUnder_of_eventually_le (a := 1)
      (Eventually.of_forall fun n => by linarith [le_abs_self (runMean blockProfile n), hb n])
  have hli_cluster : liminf (runMean blockProfile) atTop ∈ SeqCluster (runMean blockProfile) :=
    MapClusterPt.liminf (u := runMean blockProfile) (f := atTop) hupp.isCoboundedUnder_ge hlow
  have hls_cluster : limsup (runMean blockProfile) atTop ∈ SeqCluster (runMean blockProfile) :=
    MapClusterPt.limsup (u := runMean blockProfile) (f := atTop) hlow.isCoboundedUnder_le hupp
  have hli_mem := hsub hli_cluster
  have hls_mem := hsub hls_cluster
  have hli_bounds := Set.mem_Icc.mp hli_mem
  have hls_bounds := Set.mem_Icc.mp hls_mem
  have hnegI : liminf (runMean blockProfile) atTop ≤ -1 :=
    (Set.mem_Icc.mp (hIcc ▸ hneg)).1
  have hposI : (1 : ℝ) ≤ limsup (runMean blockProfile) atTop :=
    (Set.mem_Icc.mp (hIcc ▸ hpos)).2
  have hliminf_eq : liminf (runMean blockProfile) atTop = -1 :=
    le_antisymm hnegI hli_bounds.1
  have hlimsup_eq : limsup (runMean blockProfile) atTop = 1 :=
    le_antisymm hls_bounds.2 hposI
  rw [hIcc, hliminf_eq, hlimsup_eq]

/-- There is a `{±1}`-valued profile whose running means have cluster set `[-1,1]`. -/
theorem exists_pm1_profile_runMean_cluster_Icc_symmetric :
    ∃ p : ℕ → ℝ, (∀ n, p n = 1 ∨ p n = -1) ∧
      SeqCluster (runMean p) = Set.Icc (-1 : ℝ) 1 := by
  refine ⟨blockProfile, ?_, blockProfile_runMean_clusterSet⟩
  intro n
  unfold blockProfile blockSign
  split_ifs <;> simp

/-- Average after appending `r` copies of `+1`. -/
noncomputable def avgPlus (K S : ℝ) (r : ℕ) : ℝ :=
  (S + (r : ℝ)) / (K + (r : ℝ))

/-- Average after appending `r` copies of `-1`. -/
noncomputable def avgMinus (K S : ℝ) (r : ℕ) : ℝ :=
  (S - (r : ℝ)) / (K + (r : ℝ))

lemma avgPlus_zero (K S : ℝ) : avgPlus K S 0 = S / K := by
  simp [avgPlus]

lemma avgMinus_zero (K S : ℝ) : avgMinus K S 0 = S / K := by
  simp [avgMinus]

lemma avgPlus_step (K S : ℝ) (hK : 0 < K) (d : ℕ) :
    avgPlus K S (d + 1) - avgPlus K S d =
      (K - S) / ((K + (d + 1 : ℕ)) * (K + d)) := by
  have h1 : K + (d : ℝ) ≠ 0 := by positivity
  have h2 : K + (d + 1 : ℕ) ≠ 0 := by positivity
  unfold avgPlus
  push_cast
  field_simp [h1, h2]
  ring

lemma avgMinus_step (K S : ℝ) (hK : 0 < K) (d : ℕ) :
    avgMinus K S d - avgMinus K S (d + 1) =
      (K + S) / ((K + (d + 1 : ℕ)) * (K + d)) := by
  have h1 : K + (d : ℝ) ≠ 0 := by positivity
  have h2 : K + (d + 1 : ℕ) ≠ 0 := by positivity
  unfold avgMinus
  push_cast
  field_simp [h1, h2]
  ring

lemma avgPlus_step_nonneg {K S : ℝ} (hK : 0 < K) (hS : S ≤ K) (d : ℕ) :
    0 ≤ avgPlus K S (d + 1) - avgPlus K S d := by
  rw [avgPlus_step K S hK d]
  exact div_nonneg (by linarith) (by positivity)

lemma avgPlus_step_le {K S : ℝ} (hK : 0 < K) (hS : S ≤ K) (hSge : -K ≤ S) (d : ℕ) :
    avgPlus K S (d + 1) - avgPlus K S d ≤ 2 / (K + 1) := by
  rw [avgPlus_step K S hK d]
  have hnum : K - S ≤ 2 * K := by linarith
  have hnum0 : 0 ≤ K - S := by linarith
  have hden_ge : K * (K + 1) ≤ (K + (d + 1 : ℕ)) * (K + d) := by
    have hd1 : K ≤ K + (d : ℝ) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have hd2 : K + 1 ≤ K + (d + 1 : ℕ) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast
      linarith
    have hmul := mul_le_mul hd1 hd2 (by positivity) (by positivity)
    simpa [mul_comm] using hmul
  have hden_pos : 0 < (K + (d + 1 : ℕ)) * (K + d) := by positivity
  calc
    (K - S) / ((K + (d + 1 : ℕ)) * (K + d))
        ≤ (2 * K) / ((K + (d + 1 : ℕ)) * (K + d)) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (2 * K) / (K * (K + 1)) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 2 / (K + 1) := by
          field_simp [ne_of_gt hK, ne_of_gt (by positivity : K + 1 > 0)]

lemma avgPlus_monotone {K S : ℝ} (hK : 0 < K) (hS : S ≤ K) :
    Monotone (avgPlus K S) := by
  intro a b hab
  induction b with
  | zero => simp at hab; subst a; exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
      have h := ih hle
      have hstep := avgPlus_step_nonneg (K := K) (S := S) hK hS b
      linarith
    · exact le_rfl

lemma avgMinus_step_nonpos {K S : ℝ} (hK : 0 < K) (hS : -K ≤ S) (d : ℕ) :
    avgMinus K S (d + 1) - avgMinus K S d ≤ 0 := by
  have hstep := avgMinus_step K S hK d
  have hnum : 0 ≤ K + S := by linarith
  have hdiv : 0 ≤ (K + S) / ((K + (d + 1 : ℕ)) * (K + d)) := by positivity
  linarith

lemma avgMinus_step_abs_le {K S : ℝ} (hK : 0 < K) (hS : S ≤ K) (d : ℕ) :
    avgMinus K S d - avgMinus K S (d + 1) ≤ 2 / (K + 1) := by
  rw [avgMinus_step K S hK d]
  have hnum : K + S ≤ 2 * K := by linarith
  have hden_ge : K * (K + 1) ≤ (K + (d + 1 : ℕ)) * (K + d) := by
    have hd1 : K ≤ K + (d : ℝ) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have hd2 : K + 1 ≤ K + (d + 1 : ℕ) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast
      linarith
    have hmul := mul_le_mul hd1 hd2 (by positivity) (by positivity)
    simpa [mul_comm] using hmul
  calc
    (K + S) / ((K + (d + 1 : ℕ)) * (K + d))
        ≤ (2 * K) / ((K + (d + 1 : ℕ)) * (K + d)) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (2 * K) / (K * (K + 1)) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 2 / (K + 1) := by
          field_simp [ne_of_gt hK, ne_of_gt (by positivity : K + 1 > 0)]

lemma avgMinus_antitone {K S : ℝ} (hK : 0 < K) (hS : -K ≤ S) :
    Antitone (avgMinus K S) := by
  intro a b hab
  induction b with
  | zero => simp at hab; subst a; exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
      have h := ih hle
      have hstep := avgMinus_step_nonpos (K := K) (S := S) hK hS b
      linarith
    · exact le_rfl


lemma one_sub_avgPlus (K S : ℝ) (r : ℕ) (hK : 0 < K) :
    1 - avgPlus K S r = (K - S) / (K + (r : ℝ)) := by
  unfold avgPlus
  have hden : K + (r : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

lemma avgMinus_add_one (K S : ℝ) (r : ℕ) (hK : 0 < K) :
    avgMinus K S r + 1 = (S + K) / (K + (r : ℝ)) := by
  unfold avgMinus
  have hden : K + (r : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

lemma exists_blockLen_endpoint {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ 2 * K / (K + (L : ℝ)) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * K / ε)
  refine ⟨N + 1, by omega, ?_⟩
  have hden : 0 < K + ((N + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  have hN' : 2 * K / ε ≤ (N : ℝ) := hN
  have hmul : 2 * K ≤ (N : ℝ) * ε := by
    have := (div_le_iff₀ hε).mp hN'
    linarith
  have hNL : (N : ℝ) ≤ K + ((N + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ K + 1 := by positivity
    push_cast
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hNL (le_of_lt hε)]

/-- One block extension step: from any average in `[-1,1]`, appending copies of
`+1` or `-1` reaches within `ε` of any target in `[-1,1]`, provided `2/(K+1) ≤ ε`,
and the averaging trajectory stays between the old and new averages. -/
lemma blockStep_exists {K S t ε : ℝ} (hK : 0 < K)
    (hm : |S / K| ≤ 1) (ht : |t| ≤ 1) (hε : 0 < ε)
    (hsmall : 2 / (K + 1) ≤ ε) :
    ∃ L : ℕ, 1 ≤ L ∧
      ((|avgPlus K S L - t| ≤ ε ∧
          ∀ r : ℕ, r ≤ L → S / K ≤ avgPlus K S r ∧
            avgPlus K S r ≤ avgPlus K S L) ∨
       (|avgMinus K S L - t| ≤ ε ∧
          ∀ r : ℕ, r ≤ L → avgMinus K S L ≤ avgMinus K S r ∧
            avgMinus K S r ≤ S / K)) := by
  classical
  have hm_bounds := abs_le.mp hm
  have ht_bounds := abs_le.mp ht
  have hSle : S ≤ K := by
    have := (div_le_iff₀ hK).mp hm_bounds.2
    simpa using this
  have hSge : -K ≤ S := by
    have := (le_div_iff₀ hK).mp hm_bounds.1
    simpa using this
  have hmonoP : Monotone (avgPlus K S) := avgPlus_monotone hK hSle
  have hantiM : Antitone (avgMinus K S) := avgMinus_antitone hK hSge
  by_cases hmt : S / K ≤ t
  · by_cases ht1 : t = 1
    · subst t
      obtain ⟨L, hL1, hLbound⟩ := exists_blockLen_endpoint (K := K) (ε := ε) hK hε
      have hS0 : 0 ≤ K - S := by linarith
      have hbound : 1 - avgPlus K S L ≤ ε := by
        rw [one_sub_avgPlus K S L hK]
        have hnum : K - S ≤ 2 * K := by linarith
        calc
          (K - S) / (K + (L : ℝ)) ≤ (2 * K) / (K + (L : ℝ)) := by
            exact div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ ε := hLbound
      have hle_one : avgPlus K S L ≤ 1 := by
        unfold avgPlus
        rw [div_le_iff₀ (by positivity : 0 < K + (L : ℝ))]
        linarith [hSle]
      have habs : |avgPlus K S L - 1| ≤ ε := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      refine ⟨L, hL1, Or.inl ⟨by simpa using habs, ?_⟩⟩
      intro r hr
      constructor
      · have := hmonoP (Nat.zero_le r)
        simpa [avgPlus_zero] using this
      · exact hmonoP hr
    · have ht_lt_one : t < 1 := lt_of_le_of_ne ht_bounds.2 ht1
      have hposcoef : 0 < 1 - t := by linarith
      obtain ⟨N, hN⟩ := exists_nat_ge (max ((t * K - S) / (1 - t)) 1)
      have hN1_real : (1 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
      have hN1 : 1 ≤ N := by exact_mod_cast hN1_real
      have hNcross : t ≤ avgPlus K S N := by
        unfold avgPlus
        rw [le_div_iff₀ (by positivity : 0 < K + (N : ℝ))]
        have hNge : (t * K - S) / (1 - t) ≤ (N : ℝ) :=
          le_trans (le_max_left _ _) hN
        have hmul := (div_le_iff₀ hposcoef).mp hNge
        nlinarith
      have hex : ∃ r : ℕ, 1 ≤ r ∧ t ≤ avgPlus K S r := ⟨N, hN1, hNcross⟩
      let L := Nat.find hex
      have hLspec : 1 ≤ L ∧ t ≤ avgPlus K S L := Nat.find_spec hex
      have hL1 : 1 ≤ L := hLspec.1
      have hLcross : t ≤ avgPlus K S L := hLspec.2
      let d := L - 1
      have hLd : L = d + 1 := by omega
      have hprev_le_t : avgPlus K S d ≤ t := by
        by_cases hd0 : d = 0
        · rw [hd0]
          simpa [avgPlus_zero] using hmt
        · have hd1 : 1 ≤ d := by omega
          have hnot : ¬ (1 ≤ d ∧ t ≤ avgPlus K S d) :=
            Nat.find_min hex (by omega)
          exact le_of_lt (lt_of_not_ge fun hle => hnot ⟨hd1, hle⟩)
      have hstepd : avgPlus K S (d + 1) - avgPlus K S d ≤ 2 / (K + 1) :=
        avgPlus_step_le hK hSle hSge d
      have hdiff : avgPlus K S L - t ≤ ε := by
        calc
          avgPlus K S L - t
              = (avgPlus K S (d + 1) - avgPlus K S d) + (avgPlus K S d - t) := by
                rw [hLd]; ring
          _ ≤ 2 / (K + 1) + 0 := by linarith
          _ ≤ ε := by linarith
      have habs : |avgPlus K S L - t| ≤ ε := by
        rw [abs_le]
        constructor
        · linarith
        · exact hdiff
      refine ⟨L, hL1, Or.inl ⟨habs, ?_⟩⟩
      intro r hr
      constructor
      · have := hmonoP (Nat.zero_le r)
        simpa [avgPlus_zero] using this
      · exact hmonoP hr
  · have htm : t < S / K := lt_of_not_ge hmt
    by_cases htneg1 : t = -1
    · subst t
      obtain ⟨L, hL1, hLbound⟩ := exists_blockLen_endpoint (K := K) (ε := ε) hK hε
      have hSplus : 0 ≤ S + K := by linarith
      have hbound : avgMinus K S L + 1 ≤ ε := by
        rw [avgMinus_add_one K S L hK]
        have hnum : S + K ≤ 2 * K := by linarith
        calc
          (S + K) / (K + (L : ℝ)) ≤ (2 * K) / (K + (L : ℝ)) := by
            exact div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ ε := hLbound
      have hnn : 0 ≤ avgMinus K S L + 1 := by
        rw [avgMinus_add_one K S L hK]
        exact div_nonneg hSplus (by positivity)
      have habs : |avgMinus K S L - (-1)| ≤ ε := by
        rw [show avgMinus K S L - (-1) = avgMinus K S L + 1 by ring]
        rw [abs_of_nonneg hnn]
        exact hbound
      refine ⟨L, hL1, Or.inr ⟨by simpa using habs, ?_⟩⟩
      intro r hr
      constructor
      · exact hantiM hr
      · have := hantiM (Nat.zero_le r)
        simpa [avgMinus_zero] using this
    · have ht_gt_neg1 : -1 < t := lt_of_le_of_ne ht_bounds.1 (Ne.symm htneg1)
      have hposcoef : 0 < 1 + t := by linarith
      obtain ⟨N, hN⟩ := exists_nat_ge (max ((S - t * K) / (1 + t)) 1)
      have hN1_real : (1 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
      have hN1 : 1 ≤ N := by exact_mod_cast hN1_real
      have hNcross : avgMinus K S N ≤ t := by
        unfold avgMinus
        rw [div_le_iff₀ (by positivity : 0 < K + (N : ℝ))]
        have hNge : (S - t * K) / (1 + t) ≤ (N : ℝ) :=
          le_trans (le_max_left _ _) hN
        have hmul := (div_le_iff₀ hposcoef).mp hNge
        nlinarith
      have hex : ∃ r : ℕ, 1 ≤ r ∧ avgMinus K S r ≤ t := ⟨N, hN1, hNcross⟩
      let L := Nat.find hex
      have hLspec : 1 ≤ L ∧ avgMinus K S L ≤ t := Nat.find_spec hex
      have hL1 : 1 ≤ L := hLspec.1
      have hLcross : avgMinus K S L ≤ t := hLspec.2
      let d := L - 1
      have hLd : L = d + 1 := by omega
      have hprev_gt_t : t < avgMinus K S d := by
        by_cases hd0 : d = 0
        · rw [hd0]
          simpa [avgMinus_zero] using htm
        · have hd1 : 1 ≤ d := by omega
          have hnot : ¬ (1 ≤ d ∧ avgMinus K S d ≤ t) :=
            Nat.find_min hex (by omega)
          exact lt_of_not_ge fun hle => hnot ⟨hd1, hle⟩
      have hstepd : avgMinus K S d - avgMinus K S (d + 1) ≤ 2 / (K + 1) :=
        avgMinus_step_abs_le hK hSle d
      have hdiff : t - avgMinus K S L ≤ ε := by
        calc
          t - avgMinus K S L
              ≤ avgMinus K S d - avgMinus K S L := by linarith
          _ = avgMinus K S d - avgMinus K S (d + 1) := by rw [hLd]
          _ ≤ 2 / (K + 1) := hstepd
          _ ≤ ε := hsmall
      have habs : |avgMinus K S L - t| ≤ ε := by
        rw [abs_le]
        constructor
        · linarith
        · linarith
      refine ⟨L, hL1, Or.inr ⟨habs, ?_⟩⟩
      intro r hr
      constructor
      · exact hantiM hr
      · have := hantiM (Nat.zero_le r)
        simpa [avgMinus_zero] using this


/-- The averaging trajectory of a block stays between its initial and final averages. -/
def SegBetween (K S : ℝ) (L : ℕ) (s : ℝ) : Prop :=
  (s = 1 ∧ ∀ r : ℕ, r ≤ L → S / K ≤ avgPlus K S r ∧
      avgPlus K S r ≤ avgPlus K S L) ∨
    (s = -1 ∧ ∀ r : ℕ, r ≤ L → avgMinus K S L ≤ avgMinus K S r ∧
      avgMinus K S r ≤ S / K)

lemma blockStep_exists_with_sign {K S t ε : ℝ} (hK : 0 < K)
    (hm : |S / K| ≤ 1) (ht : |t| ≤ 1) (hε : 0 < ε)
    (hsmall : 2 / (K + 1) ≤ ε) :
    ∃ (L : ℕ) (s : ℝ), 1 ≤ L ∧ (s = 1 ∨ s = -1) ∧
      |(S + s * (L : ℝ)) / (K + (L : ℝ)) - t| ≤ ε ∧
      SegBetween K S L s := by
  rcases blockStep_exists (K := K) (S := S) (t := t) (ε := ε) hK hm ht hε hsmall with
    ⟨L, hL, hp | hm'⟩
  · refine ⟨L, 1, hL, Or.inl rfl, ?_, Or.inl ⟨rfl, hp.2⟩⟩
    simpa [avgPlus] using hp.1
  · refine ⟨L, -1, hL, Or.inr rfl, ?_, Or.inr ⟨rfl, hm'.2⟩⟩
    simpa [avgMinus, sub_eq_add_neg] using hm'.1

/-- State after `j` blocks: total prefix length `K`, signed prefix sum `S`. -/
structure StageState (j : ℕ) where
  K : ℕ
  S : ℝ
  hK : 0 < K
  hlarge : j + 1 ≤ K
  hm : |S / (K : ℝ)| ≤ 1

/-- The choice of the `j`-th block. -/
structure BlockChoice (t : ℕ → ℝ) (j : ℕ) (st : StageState j) where
  L : ℕ
  s : ℝ
  hL : 1 ≤ L
  hs : s = 1 ∨ s = -1
  approx : |(st.S + s * (L : ℝ)) / ((st.K : ℝ) + (L : ℝ)) - t j| ≤
    4 / ((j : ℝ) + 2)
  between : SegBetween (st.K : ℝ) st.S L s

/-- The initial state: prefix of length `1` containing only `+1`. -/
def initialState : StageState 0 where
  K := 1
  S := 1
  hK := by norm_num
  hlarge := by norm_num
  hm := by norm_num

/-- Choose a block from a state using the extension lemma. -/
noncomputable def stepChoice (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ)
    (st : StageState j) : BlockChoice t j st := by
  classical
  have hKreal : (0 : ℝ) < (st.K : ℝ) := by exact_mod_cast st.hK
  have hjge : (j : ℝ) + 2 ≤ (st.K : ℝ) + 1 := by
    have := st.hlarge
    have : (j : ℝ) + 1 ≤ (st.K : ℝ) := by exact_mod_cast this
    linarith
  have hjpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hp1 : (0 : ℝ) < (st.K : ℝ) + 1 := by positivity
  have hinv : 1 / ((st.K : ℝ) + 1) ≤ 1 / ((j : ℝ) + 2) :=
    one_div_le_one_div_of_le hjpos hjge
  have hsmall : 2 / ((st.K : ℝ) + 1) ≤ 4 / ((j : ℝ) + 2) := by
    calc
      2 / ((st.K : ℝ) + 1) = 2 * (1 / ((st.K : ℝ) + 1)) := by ring
      _ ≤ 2 * (1 / ((j : ℝ) + 2)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 2 / ((j : ℝ) + 2) := by ring
      _ ≤ 4 / ((j : ℝ) + 2) := by
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hjpos)
  have hε : 0 < 4 / ((j : ℝ) + 2) := by positivity
  have hex :=
    blockStep_exists_with_sign (K := (st.K : ℝ)) (S := st.S) (t := t j)
      (ε := 4 / ((j : ℝ) + 2)) hKreal st.hm (ht j) hε hsmall
  let L := Classical.choose hex
  have hL_ex := Classical.choose_spec hex
  let s := Classical.choose hL_ex
  have hsprop := Classical.choose_spec hL_ex
  exact { L := L, s := s, hL := hsprop.1, hs := hsprop.2.1, approx := hsprop.2.2.1, between := hsprop.2.2.2 }

/-- Advance a state by one chosen block. -/
noncomputable def nextState (t : ℕ → ℝ) {j : ℕ} (st : StageState j)
    (c : BlockChoice t j st) : StageState (j + 1) where
  K := st.K + c.L
  S := st.S + c.s * (c.L : ℝ)
  hK := by
    have := st.hK
    omega
  hlarge := by
    have := st.hlarge
    have := c.hL
    omega
  hm := by
    have hKpos : (0 : ℝ) < (st.K : ℝ) := by exact_mod_cast st.hK
    have hKnew_nat : 0 < st.K + c.L := by
      have := st.hK
      omega
    have hKnew : (0 : ℝ) < ((st.K + c.L : ℕ) : ℝ) := by exact_mod_cast hKnew_nat
    have hSabs : |st.S| ≤ (st.K : ℝ) := by
      have h := abs_le.mp st.hm
      have h1 : -1 ≤ st.S / (st.K : ℝ) := h.1
      have h2 : st.S / (st.K : ℝ) ≤ 1 := h.2
      exact abs_le.mpr ⟨by
        have := (le_div_iff₀ hKpos).mp h1
        simpa using this, by
        have := (div_le_iff₀ hKpos).mp h2
        simpa using this⟩
    have hsabs : |c.s| = 1 := by
      rcases c.hs with h | h <;> simp [h]
    have hSabs' : |st.S + c.s * (c.L : ℝ)| ≤ (st.K : ℝ) + (c.L : ℝ) := by
      calc
        |st.S + c.s * (c.L : ℝ)| ≤ |st.S| + |c.s * (c.L : ℝ)| := abs_add_le _ _
        _ = |st.S| + |c.s| * |(c.L : ℝ)| := by rw [abs_mul]
        _ = |st.S| + (c.L : ℝ) := by
          have hLabs : |(c.L : ℝ)| = (c.L : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg (c.L))
          rw [hsabs, one_mul, hLabs]
        _ ≤ (st.K : ℝ) + (c.L : ℝ) := by linarith
    rw [abs_div, abs_of_pos hKnew]
    have hcast : ((st.K + c.L : ℕ) : ℝ) = (st.K : ℝ) + (c.L : ℝ) := by push_cast; ring
    rw [hcast]
    calc
      |st.S + c.s * (c.L : ℝ)| / ((st.K : ℝ) + (c.L : ℝ))
          ≤ ((st.K : ℝ) + (c.L : ℝ)) / ((st.K : ℝ) + (c.L : ℝ)) := by
            exact div_le_div_of_nonneg_right hSabs' (by positivity)
      _ = 1 := by
        have hden : (st.K : ℝ) + (c.L : ℝ) ≠ 0 := by positivity
        field_simp [hden]

/-- State sequence generated by the greedy block choices. -/
noncomputable def states (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    (j : ℕ) → StageState j
  | 0 => initialState
  | j + 1 =>
      let st := states t ht j
      let c := stepChoice t ht j st
      nextState t st c

/-- The block chosen at stage `j`. -/
noncomputable def blockChoiceAt (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    BlockChoice t j (states t ht j) :=
  stepChoice t ht j (states t ht j)

@[simp] lemma states_succ (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    states t ht (j + 1) =
      nextState t (states t ht j) (blockChoiceAt t ht j) := by
  rfl

@[simp] lemma states_succ_K (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    (states t ht (j + 1)).K =
      (states t ht j).K + (blockChoiceAt t ht j).L := by
  rw [states_succ]
  rfl

@[simp] lemma states_succ_S (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    (states t ht (j + 1)).S =
      (states t ht j).S + (blockChoiceAt t ht j).s * ((blockChoiceAt t ht j).L : ℝ) := by
  rw [states_succ]
  rfl

lemma states_K_lt_succ (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    (states t ht j).K < (states t ht (j + 1)).K := by
  rw [states_succ_K]
  have := (blockChoiceAt t ht j).hL
  omega

lemma states_K_strictMono (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    StrictMono (fun j => (states t ht j).K) :=
  strictMono_nat_of_lt_succ (states_K_lt_succ t ht)

lemma states_K_ge (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    j + 1 ≤ (states t ht j).K :=
  (states t ht j).hlarge


/-- Existence of a block boundary beyond any given index. -/
lemma exists_stateK_gt (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (n : ℕ) :
    ∃ j : ℕ, n < (states t ht (j + 1)).K := by
  refine ⟨n, ?_⟩
  have hge := states_K_ge t ht (n + 1)
  omega

/-- The ±1 profile produced by the greedy block construction. -/
noncomputable def intervalProfile (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (n : ℕ) : ℝ :=
  if n < (states t ht 0).K then 1
  else
    let j := Nat.find (exists_stateK_gt t ht n)
    (blockChoiceAt t ht j).s

lemma stateK_zero (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    (states t ht 0).K = 1 := by
  simp [states, initialState]

lemma intervalProfile_eq_block (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) {j n : ℕ}
    (hlo : (states t ht j).K ≤ n)
    (hhi : n < (states t ht (j + 1)).K) :
    intervalProfile t ht n = (blockChoiceAt t ht j).s := by
  have hnlt : ¬ n < (states t ht 0).K := by
    rw [stateK_zero]
    have hle : 1 ≤ (states t ht j).K := by
      have := states_K_ge t ht j
      omega
    omega
  have hfind : Nat.find (exists_stateK_gt t ht n) = j := by
    apply le_antisymm
    · exact Nat.find_min' (exists_stateK_gt t ht n) hhi
    · by_contra hnot
      have hlt : Nat.find (exists_stateK_gt t ht n) < j := lt_of_not_ge hnot
      have hspec := Nat.find_spec (exists_stateK_gt t ht n)
      have hmono : (states t ht (Nat.find (exists_stateK_gt t ht n) + 1)).K ≤
          (states t ht j).K :=
        (states_K_strictMono t ht).monotone (by omega)
      exact not_lt_of_ge (le_trans hmono hlo) hspec
  unfold intervalProfile
  rw [if_neg hnlt]
  change (blockChoiceAt t ht (Nat.find (exists_stateK_gt t ht n))).s =
    (blockChoiceAt t ht j).s
  rw [hfind]

lemma intervalProfile_pm1 (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (n : ℕ) :
    intervalProfile t ht n = 1 ∨ intervalProfile t ht n = -1 := by
  unfold intervalProfile
  by_cases hn : n < (states t ht 0).K
  · simp [hn]
  · simp only [hn, if_false]
    exact (blockChoiceAt t ht (Nat.find (exists_stateK_gt t ht n))).hs

/-- Summing the profile over the first `K_j` terms recovers the state sum `S_j`. -/
lemma sum_intervalProfile_range_stateK (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    (∑ n ∈ Finset.range (states t ht j).K, intervalProfile t ht n) =
      (states t ht j).S := by
  induction j with
  | zero =>
    have hK0 : (states t ht 0).K = 1 := stateK_zero t ht
    rw [hK0]
    simp [states, initialState, intervalProfile]
  | succ j ih =>
    rw [states_succ_K, Finset.sum_range_add, ih]
    let c := blockChoiceAt t ht j
    have htail : (∑ x ∈ Finset.range c.L,
        intervalProfile t ht ((states t ht j).K + x)) = c.s * (c.L : ℝ) := by
      calc
        (∑ x ∈ Finset.range c.L,
            intervalProfile t ht ((states t ht j).K + x))
            = ∑ _x ∈ Finset.range c.L, c.s := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              have hxlt : x < c.L := Finset.mem_range.mp hx
              apply intervalProfile_eq_block
              · omega
              · rw [states_succ_K]
                have hxlt' : x < (blockChoiceAt t ht j).L := hxlt
                omega
        _ = c.s * (c.L : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
    rw [htail]
    rw [states_succ_S]


/-- Partial sums of the profile between two consecutive block boundaries. -/
lemma sum_intervalProfile_range_of_le_stateSucc (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1)
    {j K : ℕ} (hlo : (states t ht j).K ≤ K)
    (hhi : K ≤ (states t ht (j + 1)).K) :
    (∑ n ∈ Finset.range K, intervalProfile t ht n) =
      (states t ht j).S +
        (blockChoiceAt t ht j).s * ((K - (states t ht j).K : ℕ) : ℝ) := by
  let r := K - (states t ht j).K
  have hK_eq : K = (states t ht j).K + r := by omega
  have hsplit := Finset.sum_range_add (f := intervalProfile t ht)
    (n := (states t ht j).K) (m := r)
  rw [← hK_eq] at hsplit
  rw [hsplit, sum_intervalProfile_range_stateK]
  have htail : (∑ x ∈ Finset.range r,
      intervalProfile t ht ((states t ht j).K + x)) =
      (blockChoiceAt t ht j).s * (r : ℝ) := by
    have hsuccK := states_succ_K t ht j
    have hr_le : r ≤ (blockChoiceAt t ht j).L := by
      dsimp [r]
      omega
    calc
      (∑ x ∈ Finset.range r,
          intervalProfile t ht ((states t ht j).K + x))
          = ∑ _x ∈ Finset.range r, (blockChoiceAt t ht j).s := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hxlt : x < r := Finset.mem_range.mp hx
            apply intervalProfile_eq_block
            · omega
            · rw [hsuccK]
              omega
      _ = (blockChoiceAt t ht j).s * (r : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  rw [htail]

/-- The mean `S_j / K_j` at a block boundary. -/
noncomputable def stateMean (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) : ℝ :=
  (states t ht j).S / ((states t ht j).K : ℝ)

lemma stateMean_eq_avgPlus (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1)
    (hs : (blockChoiceAt t ht j).s = 1) :
    stateMean t ht (j + 1) =
      avgPlus ((states t ht j).K : ℝ) (states t ht j).S (blockChoiceAt t ht j).L := by
  unfold stateMean avgPlus
  rw [states_succ_S, states_succ_K, hs]
  push_cast
  ring

lemma stateMean_eq_avgMinus (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1)
    (hs : (blockChoiceAt t ht j).s = -1) :
    stateMean t ht (j + 1) =
      avgMinus ((states t ht j).K : ℝ) (states t ht j).S (blockChoiceAt t ht j).L := by
  unfold stateMean avgMinus
  rw [states_succ_S, states_succ_K, hs]
  push_cast
  ring

/-- Between consecutive block boundaries, the running mean stays between the two
boundary means. -/
lemma runMean_intervalProfile_between (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1)
    {j K : ℕ} (hlo : (states t ht j).K ≤ K)
    (hhi : K ≤ (states t ht (j + 1)).K) :
    (stateMean t ht j ≤ runMean (intervalProfile t ht) K ∧
        runMean (intervalProfile t ht) K ≤ stateMean t ht (j + 1)) ∨
      (stateMean t ht (j + 1) ≤ runMean (intervalProfile t ht) K ∧
        runMean (intervalProfile t ht) K ≤ stateMean t ht j) := by
  let r := K - (states t ht j).K
  have hsuccK := states_succ_K t ht j
  have hr_le : r ≤ (blockChoiceAt t ht j).L := by
    dsimp [r]
    omega
  have hsum := sum_intervalProfile_range_of_le_stateSucc t ht hlo hhi
  have hrun_eq : runMean (intervalProfile t ht) K =
      ((states t ht j).S + (blockChoiceAt t ht j).s * (r : ℝ)) /
        (((states t ht j).K : ℝ) + (r : ℝ)) := by
    rw [runMean, runSum, hsum]
    have hKcast : (K : ℝ) = ((states t ht j).K : ℝ) + (r : ℝ) := by
      have hK : K = (states t ht j).K + r := by omega
      rw [hK]
      push_cast
      ring
    rw [hKcast, div_eq_mul_inv, mul_comm]
  rcases (blockChoiceAt t ht j).between with ⟨hs1, hbetween⟩ | ⟨hsm1, hbetween⟩
  · have havg : runMean (intervalProfile t ht) K =
        avgPlus ((states t ht j).K : ℝ) (states t ht j).S r := by
      simpa [avgPlus, hs1] using hrun_eq
    have hbounds := hbetween r hr_le
    have hsucc : avgPlus ((states t ht j).K : ℝ) (states t ht j).S
        (blockChoiceAt t ht j).L = stateMean t ht (j + 1) :=
      (stateMean_eq_avgPlus t ht hs1).symm
    refine Or.inl ⟨?_, ?_⟩
    · rw [havg]
      simpa [stateMean] using hbounds.1
    · rw [havg]
      simpa [hsucc] using hbounds.2
  · have havg : runMean (intervalProfile t ht) K =
        avgMinus ((states t ht j).K : ℝ) (states t ht j).S r := by
      simpa [avgMinus, hsm1, sub_eq_add_neg] using hrun_eq
    have hbounds := hbetween r hr_le
    have hsucc : avgMinus ((states t ht j).K : ℝ) (states t ht j).S
        (blockChoiceAt t ht j).L = stateMean t ht (j + 1) :=
      (stateMean_eq_avgMinus t ht hsm1).symm
    refine Or.inr ⟨?_, ?_⟩
    · rw [havg, ← hsucc]
      exact hbounds.1
    · rw [havg]
      simpa [stateMean] using hbounds.2


lemma stateMean_succ_sub_t_le (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    |stateMean t ht (j + 1) - t j| ≤ 4 / ((j : ℝ) + 2) := by
  have heq : stateMean t ht (j + 1) =
      ((states t ht j).S + (blockChoiceAt t ht j).s * ((blockChoiceAt t ht j).L : ℝ)) /
        (((states t ht j).K : ℝ) + ((blockChoiceAt t ht j).L : ℝ)) := by
    unfold stateMean
    rw [states_succ_S, states_succ_K]
    push_cast
    ring
  rw [heq]
  exact (blockChoiceAt t ht j).approx

lemma runMean_intervalProfile_stateK (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    runMean (intervalProfile t ht) (states t ht j).K = stateMean t ht j := by
  unfold runMean runSum stateMean
  rw [sum_intervalProfile_range_stateK]
  ring

/-- For `K` in the `j`-th block with `j ≥ 1`, the running mean is within
`4/(j+1)` of the target interval `[α,β]` (assuming all targets lie there). -/
lemma runMean_intervalProfile_mem_expanded {t : ℕ → ℝ} {ht : ∀ j, |t j| ≤ 1}
    {α β : ℝ} (ht_mem : ∀ j, t j ∈ Set.Icc α β) {j K : ℕ} (hj : 1 ≤ j)
    (hlo : (states t ht j).K ≤ K) (hhi : K ≤ (states t ht (j + 1)).K) :
    α - 4 / ((j : ℝ) + 1) ≤ runMean (intervalProfile t ht) K ∧
      runMean (intervalProfile t ht) K ≤ β + 4 / ((j : ℝ) + 1) := by
  have hj_eq : j = (j - 1) + 1 := by omega
  have happrox_j : |stateMean t ht j - t (j - 1)| ≤ 4 / ((j : ℝ) + 1) := by
    have h := stateMean_succ_sub_t_le t ht (j - 1)
    have hjn : j - 1 + 1 = j := by omega
    rw [hjn] at h
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hj_eq
      push_cast at this
      linarith
    have hden : (((j - 1 : ℕ) : ℝ) + 2) = (j : ℝ) + 1 := by linarith
    simpa [hden] using h
  have happrox_succ : |stateMean t ht (j + 1) - t j| ≤ 4 / ((j : ℝ) + 1) := by
    have h := stateMean_succ_sub_t_le t ht j
    have hle : 4 / ((j : ℝ) + 2) ≤ 4 / ((j : ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith
    exact le_trans h hle
  have hm_j_bounds := abs_le.mp happrox_j
  have hm_succ_bounds := abs_le.mp happrox_succ
  have ht_prev := Set.mem_Icc.mp (ht_mem (j - 1))
  have ht_j := Set.mem_Icc.mp (ht_mem j)
  have hm_low : α - 4 / ((j : ℝ) + 1) ≤ stateMean t ht j ∧
      stateMean t ht j ≤ β + 4 / ((j : ℝ) + 1) := by
    constructor <;> linarith [hm_j_bounds.1, hm_j_bounds.2, ht_prev.1, ht_prev.2]
  have hm_succ_low : α - 4 / ((j : ℝ) + 1) ≤ stateMean t ht (j + 1) ∧
      stateMean t ht (j + 1) ≤ β + 4 / ((j : ℝ) + 1) := by
    constructor <;> linarith [hm_succ_bounds.1, hm_succ_bounds.2, ht_j.1, ht_j.2]
  rcases runMean_intervalProfile_between t ht hlo hhi with h | h
  · constructor
    · linarith [h.1, hm_low.1]
    · linarith [h.2, hm_succ_low.2]
  · constructor
    · linarith [h.1, hm_succ_low.1]
    · linarith [h.2, hm_low.2]

lemma exists_four_div_add_one_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, 1 ≤ J ∧ 4 / ((J : ℝ) + 1) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  have hNJ : (4 / δ) < (max N 1 : ℕ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
  have hJpos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hJpos]
  have hmul : 4 < ((max N 1 : ℕ) : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).mp hNJ
    linarith
  nlinarith


/-- Main theorem: for every closed interval `[α,β] ⊆ [-1,1]` there is a `{±1}`-valued
profile whose running means have exactly `[α,β]` as their cluster set. -/
theorem exists_pm1_profile_runMean_cluster_Icc {α β : ℝ}
    (hα : -1 ≤ α) (hβ : β ≤ 1) (hαβ : α ≤ β) :
    ∃ p : ℕ → ℝ, (∀ n, p n = 1 ∨ p n = -1) ∧
      SeqCluster (runMean p) = Set.Icc α β := by
  classical
  haveI : Nonempty (Set.Icc α β) := ⟨⟨α, le_rfl, hαβ⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Set.Icc α β)
  let t : ℕ → ℝ := fun n => ((u (Nat.unpair n).1 : Set.Icc α β) : ℝ)
  have ht_mem : ∀ n, t n ∈ Set.Icc α β := fun n => (u (Nat.unpair n).1).2
  have ht_abs : ∀ n, |t n| ≤ 1 := by
    intro n
    have hb := Set.mem_Icc.mp (ht_mem n)
    rw [abs_le]
    constructor <;> linarith [hα, hβ, hb.1, hb.2]
  have ht_tail_dense : ∀ (J : ℕ) (y : ℝ), y ∈ Set.Icc α β → ∀ ε > 0,
      ∃ j ≥ J, |t j - y| < ε := by
    intro J y hy ε hε
    let ys : Set.Icc α β := ⟨y, hy⟩
    have hcl : ys ∈ closure (Set.range u) := by
      rw [hu.closure_eq]
      trivial
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨z, hz, hdist⟩ := hcl ε hε
    rcases hz with ⟨k, rfl⟩
    refine ⟨Nat.pair k J, ?_, ?_⟩
    · simpa using Nat.unpair_right_le (Nat.pair k J)
    · have hd : dist y ((u k : Set.Icc α β) : ℝ) < ε := by
        simpa [ys, Subtype.dist_eq] using hdist
      have hd' : |y - ((u k : Set.Icc α β) : ℝ)| < ε := by
        simpa [Real.dist_eq] using hd
      have hd'' : |((u k : Set.Icc α β) : ℝ) - y| < ε := by
        simpa [abs_sub_comm] using hd'
      simpa [t, Nat.unpair_pair] using hd''
  let p : ℕ → ℝ := intervalProfile t ht_abs
  have hpm1 : ∀ n, p n = 1 ∨ p n = -1 := intervalProfile_pm1 t ht_abs
  have hsubset : SeqCluster (runMean p) ⊆ Set.Icc α β := by
    intro x hx
    rw [Set.mem_Icc]
    constructor
    · by_contra hnot
      have hxlt : x < α := lt_of_not_ge hnot
      let δ : ℝ := (α - x) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨J, hJ1, hJsmall⟩ := exists_four_div_add_one_lt hδ
      rw [mem_seqCluster_iff] at hx
      obtain ⟨K, hKge, hKclose⟩ := hx δ hδ (states t ht_abs J).K
      let j := Nat.find (exists_stateK_gt t ht_abs K)
      have hjhi : K < (states t ht_abs (j + 1)).K :=
        Nat.find_spec (exists_stateK_gt t ht_abs K)
      have hKge2 : 2 ≤ K := by
        have hKJ : (states t ht_abs J).K ≤ K := hKge
        have hJle : 1 ≤ J := hJ1
        have h1leJ : (states t ht_abs 1).K ≤ (states t ht_abs J).K :=
          (states_K_strictMono t ht_abs).monotone hJle
        have h2 : 2 ≤ (states t ht_abs 1).K := states_K_ge t ht_abs 1
        omega
      have hjlo : (states t ht_abs j).K ≤ K := by
        by_contra hle
        have hlt : K < (states t ht_abs j).K := lt_of_not_ge hle
        by_cases hj0 : j = 0
        · have hKj1 : (states t ht_abs j).K = 1 := by
            rw [hj0]
            exact stateK_zero t ht_abs
          rw [hKj1] at hlt
          omega
        · have hjm : j - 1 < j := by omega
          have hpred : j = (j - 1) + 1 := by omega
          have hcontra := Nat.find_min (exists_stateK_gt t ht_abs K) hjm
          apply hcontra
          rw [← hpred]
          exact hlt
      have hJj : J ≤ j := by
        by_contra hltJ
        have hle : j + 1 ≤ J := by omega
        have hmono : (states t ht_abs (j + 1)).K ≤ (states t ht_abs J).K :=
          (states_K_strictMono t ht_abs).monotone hle
        omega
      have hj1 : 1 ≤ j := le_trans hJ1 hJj
      have hexp := runMean_intervalProfile_mem_expanded ht_mem hj1 hjlo (le_of_lt hjhi)
      have hratio_le : 4 / ((j : ℝ) + 1) ≤ 4 / ((J : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hJj
        linarith
      have hratio_small : 4 / ((j : ℝ) + 1) < δ :=
        lt_of_le_of_lt hratio_le hJsmall
      have hclose_lt : runMean p K < x + δ := by
        have := (abs_lt.mp hKclose).2
        linarith
      have halpha : x + δ = α - δ := by dsimp [δ]; ring
      have hlow := hexp.1
      linarith
    · by_contra hnot
      have hxgt : β < x := lt_of_not_ge hnot
      let δ : ℝ := (x - β) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨J, hJ1, hJsmall⟩ := exists_four_div_add_one_lt hδ
      rw [mem_seqCluster_iff] at hx
      obtain ⟨K, hKge, hKclose⟩ := hx δ hδ (states t ht_abs J).K
      let j := Nat.find (exists_stateK_gt t ht_abs K)
      have hjhi : K < (states t ht_abs (j + 1)).K :=
        Nat.find_spec (exists_stateK_gt t ht_abs K)
      have hKge2 : 2 ≤ K := by
        have hKJ : (states t ht_abs J).K ≤ K := hKge
        have h1leJ : (states t ht_abs 1).K ≤ (states t ht_abs J).K :=
          (states_K_strictMono t ht_abs).monotone hJ1
        have h2 : 2 ≤ (states t ht_abs 1).K := states_K_ge t ht_abs 1
        omega
      have hjlo : (states t ht_abs j).K ≤ K := by
        by_contra hle
        have hlt : K < (states t ht_abs j).K := lt_of_not_ge hle
        by_cases hj0 : j = 0
        · have hKj1 : (states t ht_abs j).K = 1 := by
            rw [hj0]
            exact stateK_zero t ht_abs
          rw [hKj1] at hlt
          omega
        · have hjm : j - 1 < j := by omega
          have hpred : j = (j - 1) + 1 := by omega
          have hcontra := Nat.find_min (exists_stateK_gt t ht_abs K) hjm
          apply hcontra
          rw [← hpred]
          exact hlt
      have hJj : J ≤ j := by
        by_contra hltJ
        have hle : j + 1 ≤ J := by omega
        have hmono : (states t ht_abs (j + 1)).K ≤ (states t ht_abs J).K :=
          (states_K_strictMono t ht_abs).monotone hle
        omega
      have hj1 : 1 ≤ j := le_trans hJ1 hJj
      have hexp := runMean_intervalProfile_mem_expanded ht_mem hj1 hjlo (le_of_lt hjhi)
      have hratio_le : 4 / ((j : ℝ) + 1) ≤ 4 / ((J : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hJj
        linarith
      have hratio_small : 4 / ((j : ℝ) + 1) < δ :=
        lt_of_le_of_lt hratio_le hJsmall
      have hclose_gt : x - δ < runMean p K := by
        have := (abs_lt.mp hKclose).1
        linarith
      have hbeta : x - δ = β + δ := by dsimp [δ]; ring
      have hhigh := hexp.2
      linarith
  have hsupset : Set.Icc α β ⊆ SeqCluster (runMean p) := by
    intro x hx
    rw [mem_seqCluster_iff]
    intro ε hε N
    obtain ⟨J0, hJ01, hJ0small⟩ := exists_four_div_add_one_lt (by positivity : (0 : ℝ) < ε / 2)
    let J := max J0 N
    have hJ0leJ : J0 ≤ J := le_max_left _ _
    have hNleJ : N ≤ J := le_max_right _ _
    obtain ⟨j, hjJ, htj_close⟩ := ht_tail_dense J x hx (ε / 2) (half_pos hε)
    refine ⟨(states t ht_abs (j + 1)).K, ?_, ?_⟩
    · have hge := states_K_ge t ht_abs (j + 1)
      omega
    · rw [runMean_intervalProfile_stateK]
      have happrox := stateMean_succ_sub_t_le t ht_abs j
      have hratio_le : 4 / ((j : ℝ) + 2) ≤ 4 / ((J0 : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hjJ0 : (J0 : ℝ) ≤ (j : ℝ) := by
          exact_mod_cast (le_trans hJ0leJ hjJ)
        linarith
      have happrox_small : 4 / ((j : ℝ) + 2) < ε / 2 :=
        lt_of_le_of_lt hratio_le hJ0small
      have hclose : |stateMean t ht_abs (j + 1) - x| < ε := by
        calc
          |stateMean t ht_abs (j + 1) - x|
              = |(stateMean t ht_abs (j + 1) - t j) + (t j - x)| := by ring_nf
          _ ≤ |stateMean t ht_abs (j + 1) - t j| + |t j - x| := abs_add_le _ _
          _ < ε / 2 + ε / 2 := by linarith [happrox_small, htj_close]
          _ = ε := by ring
      simpa [Real.dist_eq] using hclose
  have hEq : SeqCluster (runMean p) = Set.Icc α β :=
    Set.Subset.antisymm hsubset hsupset
  exact ⟨p, hpm1, hEq⟩

/-- Real cluster points of a function `g : ℝ → ℝ` along `T → +∞`. -/
def RealCluster (g : ℝ → ℝ) : Set ℝ :=
  {x | MapClusterPt x atTop g}

lemma mem_realCluster_iff {g : ℝ → ℝ} {x : ℝ} :
    x ∈ RealCluster g ↔ ∀ ε > 0, ∀ R : ℝ, ∃ T ≥ R, |g T - x| < ε := by
  change MapClusterPt x atTop g ↔ _
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε R
    have hmem : Metric.ball x ε ∈ 𝓝 x := Metric.ball_mem_nhds x hε
    have hfreq := h _ hmem
    rw [frequently_atTop] at hfreq
    obtain ⟨T, hRT, hT⟩ := hfreq R
    exact ⟨T, hRT, by simpa [Metric.mem_ball, Real.dist_eq] using hT⟩
  · intro h s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    rw [frequently_atTop]
    intro R
    obtain ⟨T, hRT, hT⟩ := h ε hε R
    refine ⟨T, hRT, ?_⟩
    exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using hT)

/-- Transfer along `T ↦ ⌊T/Δ⌋`: a real function infinitesimally close to
`h ⌊T/Δ⌋` has the same cluster points as the sequence `h`. -/
theorem realCluster_eq_seqCluster_floor {Δ : ℝ} (hΔ : 0 < Δ)
    {g : ℝ → ℝ} {h : ℕ → ℝ}
    (hclose : Tendsto (fun T : ℝ => g T - h (Nat.floor (T / Δ))) atTop (𝓝 0)) :
    RealCluster g = SeqCluster h := by
  apply Set.Subset.antisymm
  · -- real cluster point of `g` gives a cluster point of `h`
    intro x hx
    rw [mem_seqCluster_iff]
    intro ε hε N
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose δ hδ
    rw [mem_realCluster_iff] at hx
    let R : ℝ := max ((N : ℝ) * Δ) T0
    obtain ⟨T, hTR, hTnear⟩ := hx δ hδ R
    let n : ℕ := Nat.floor (T / Δ)
    have hTN : (N : ℝ) ≤ T / Δ := by
      have h1 : (N : ℝ) * Δ ≤ T := le_trans (le_max_left _ _) hTR
      rw [le_div_iff₀ hΔ]
      linarith
    have hnN : N ≤ n := by
      apply (Nat.le_floor_iff ?_).mpr hTN
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      exact le_trans this hTN
    have hnT : |g T - h n| < δ := by
      have hT0le : T0 ≤ T := le_trans (le_max_right _ _) hTR
      have := hT0 T hT0le
      simpa [Real.dist_eq, n] using this
    refine ⟨n, hnN, ?_⟩
    calc
      |h n - x| = |(h n - g T) + (g T - x)| := by ring_nf
      _ ≤ |h n - g T| + |g T - x| := abs_add_le _ _
      _ = |g T - h n| + |g T - x| := by rw [abs_sub_comm]
      _ < δ + δ := by linarith
      _ = ε := by dsimp [δ]; ring
  · -- sequence cluster point of `h` gives a real cluster point of `g`
    intro x hx
    rw [mem_realCluster_iff]
    intro ε hε R
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose δ hδ
    let N : ℕ := Nat.ceil (max R T0 / Δ) + 1
    have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [mem_seqCluster_iff] at hx
    obtain ⟨n, hnN, hnx⟩ := hx δ hδ N
    let T : ℝ := (n : ℝ) * Δ
    have hfloor : Nat.floor (T / Δ) = n := by
      dsimp [T]
      rw [mul_div_cancel_right₀ _ (ne_of_gt hΔ)]
      simp
    have hTn : T ≥ R ∧ T ≥ T0 := by
      have hNle : (N : ℝ) ≤ n := by exact_mod_cast hnN
      have hceil : max R T0 / Δ < (N : ℝ) := by
        dsimp [N]
        have hle : max R T0 / Δ ≤ (Nat.ceil (max R T0 / Δ) : ℝ) := Nat.le_ceil _
        have : (Nat.ceil (max R T0 / Δ) : ℝ) < (Nat.ceil (max R T0 / Δ) + 1 : ℕ) := by
          push_cast
          linarith
        linarith
      have hmaxlt : max R T0 < (N : ℝ) * Δ := by
        have := (div_lt_iff₀ hΔ).mp hceil
        simpa using this
      have hmaxle : max R T0 < (n : ℝ) * Δ :=
        lt_of_lt_of_le hmaxlt (mul_le_mul_of_nonneg_right hNle (le_of_lt hΔ))
      constructor
      · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hmaxle)
      · exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) hmaxle)
    have hcloseT : |g T - h n| < δ := by
      have := hT0 T hTn.2
      simpa [Real.dist_eq, hfloor] using this
    refine ⟨T, hTn.1, ?_⟩
    calc
      |g T - x| = |(g T - h n) + (h n - x)| := by ring_nf
      _ ≤ |g T - h n| + |h n - x| := abs_add_le _ _
      _ < δ + δ := by linarith
      _ = ε := by dsimp [δ]; ring

/-- Liminf/limsup transfer under an infinitesimal error along `⌊T/Δ⌋`. -/
theorem liminf_limsup_eq_floor {Δ : ℝ} (hΔ : 0 < Δ)
    {g : ℝ → ℝ} {h : ℕ → ℝ} {C : ℝ} (hh : ∀ n, |h n| ≤ C)
    (hclose : Tendsto (fun T : ℝ => g T - h (Nat.floor (T / Δ))) atTop (𝓝 0)) :
    liminf g atTop = liminf h atTop ∧ limsup g atTop = limsup h atTop := by
  have hclusters := realCluster_eq_seqCluster_floor hΔ hclose
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (h 0)) (hh 0)
  -- eventual bounds for `g`
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose 1 zero_lt_one
  have hg_event_low : ∀ᶠ T : ℝ in atTop, -(C + 1) ≤ g T := by
    filter_upwards [Filter.eventually_ge_atTop T0] with T hT
    have hd : |g T - h (Nat.floor (T / Δ))| < 1 := by
      have := hT0 T hT
      simpa [Real.dist_eq] using this
    have hb := hh (Nat.floor (T / Δ))
    linarith [(abs_le.mp (le_of_lt hd)).1, neg_abs_le (h (Nat.floor (T / Δ))), neg_abs_le (g T)]
  have hg_event_high : ∀ᶠ T : ℝ in atTop, g T ≤ C + 1 := by
    filter_upwards [Filter.eventually_ge_atTop T0] with T hT
    have hd : |g T - h (Nat.floor (T / Δ))| < 1 := by
      have := hT0 T hT
      simpa [Real.dist_eq] using this
    have hb := hh (Nat.floor (T / Δ))
    linarith [(abs_le.mp (le_of_lt hd)).2, le_abs_self (h (Nat.floor (T / Δ))), le_abs_self (g T)]
  have hg_low : atTop.IsBoundedUnder (· ≥ ·) g :=
    isBoundedUnder_of_eventually_ge hg_event_low
  have hg_high : atTop.IsBoundedUnder (· ≤ ·) g :=
    isBoundedUnder_of_eventually_le hg_event_high
  have hh_low : atTop.IsBoundedUnder (· ≥ ·) h :=
    isBoundedUnder_of_eventually_ge (a := -C)
      (Eventually.of_forall fun n => by linarith [neg_abs_le (h n), hh n])
  have hh_high : atTop.IsBoundedUnder (· ≤ ·) h :=
    isBoundedUnder_of_eventually_le (a := C)
      (Eventually.of_forall fun n => by linarith [le_abs_self (h n), hh n])
  have hlf_real : IsLeast (RealCluster g) (liminf g atTop) :=
    isLeast_mapClusterPt_liminf (u := g) (f := atTop)
      hg_high.isCoboundedUnder_ge hg_low
  have hlf_seq : IsLeast (SeqCluster h) (liminf h atTop) :=
    isLeast_mapClusterPt_liminf (u := h) (f := atTop)
      hh_high.isCoboundedUnder_ge hh_low
  have hlf_seq' : IsLeast (RealCluster g) (liminf h atTop) := by
    simpa [hclusters] using hlf_seq
  have hls_real : IsGreatest (RealCluster g) (limsup g atTop) :=
    isGreatest_mapClusterPt_limsup (u := g) (f := atTop)
      hg_low.isCoboundedUnder_le hg_high
  have hls_seq : IsGreatest (SeqCluster h) (limsup h atTop) :=
    isGreatest_mapClusterPt_limsup (u := h) (f := atTop)
      hh_low.isCoboundedUnder_le hh_high
  have hls_seq' : IsGreatest (RealCluster g) (limsup h atTop) := by
    simpa [hclusters] using hls_seq
  exact ⟨hlf_real.unique hlf_seq', hls_real.unique hls_seq'⟩


/-- Convergence to a prescribed limit transfers under an infinitesimal error along
`⌊T/Δ⌋`. -/
theorem tendsto_iff_floor {Δ : ℝ} (hΔ : 0 < Δ)
    {g : ℝ → ℝ} {h : ℕ → ℝ}
    (hclose : Tendsto (fun T : ℝ => g T - h (Nat.floor (T / Δ))) atTop (𝓝 0)) {a : ℝ} :
    Tendsto g atTop (𝓝 a) ↔ Tendsto h atTop (𝓝 a) := by
  constructor
  · intro hg
    refine Metric.tendsto_atTop.mpr ?_
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose δ hδ
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hg δ hδ
    let N : ℕ := Nat.ceil (max T0 R / Δ) + 1
    refine ⟨N, ?_⟩
    intro n hn
    let T : ℝ := (n : ℝ) * Δ
    have hfloor : Nat.floor (T / Δ) = n := by
      dsimp [T]
      rw [mul_div_cancel_right₀ _ (ne_of_gt hΔ)]
      simp
    have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hceil : max T0 R / Δ < (N : ℝ) := by
      dsimp [N]
      have hle : max T0 R / Δ ≤ (Nat.ceil (max T0 R / Δ) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (max T0 R / Δ) : ℝ) <
          ((Nat.ceil (max T0 R / Δ) + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      linarith
    have hmaxlt : max T0 R < (N : ℝ) * Δ := by
      have := (div_lt_iff₀ hΔ).mp hceil
      simpa using this
    have hmaxle : max T0 R < (n : ℝ) * Δ :=
      lt_of_lt_of_le hmaxlt (mul_le_mul_of_nonneg_right hNle (le_of_lt hΔ))
    have hT0le : T0 ≤ T := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hmaxle)
    have hRle : R ≤ T := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hmaxle)
    have hd1 : |g T - h n| < δ := by
      have := hT0 T hT0le
      simpa [Real.dist_eq, hfloor] using this
    have hd2 : |g T - a| < δ := by
      have := hR T hRle
      simpa [Real.dist_eq] using this
    rw [Real.dist_eq]
    calc
      |h n - a| = |(h n - g T) + (g T - a)| := by ring_nf
      _ ≤ |h n - g T| + |g T - a| := abs_add_le _ _
      _ = |g T - h n| + |g T - a| := by rw [abs_sub_comm]
      _ < δ + δ := by linarith
      _ = ε := by dsimp [δ]; ring
  · intro hh
    refine Metric.tendsto_atTop.mpr ?_
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh δ hδ
    let R : ℝ := max T0 ((N : ℝ) * Δ)
    refine ⟨R, ?_⟩
    intro T hRT
    have hT0le : T0 ≤ T := le_trans (le_max_left _ _) hRT
    have hTN : (N : ℝ) ≤ T / Δ := by
      have h1 : (N : ℝ) * Δ ≤ T := le_trans (le_max_right _ _) hRT
      rw [le_div_iff₀ hΔ]
      linarith
    have hfloorN : N ≤ Nat.floor (T / Δ) := by
      apply (Nat.le_floor_iff ?_).mpr hTN
      exact le_trans (Nat.cast_nonneg N) hTN
    have hd1 : |g T - h (Nat.floor (T / Δ))| < δ := by
      have := hT0 T hT0le
      simpa [Real.dist_eq] using this
    have hd2 : |h (Nat.floor (T / Δ)) - a| < δ := by
      have := hN _ hfloorN
      simpa [Real.dist_eq] using this
    rw [Real.dist_eq]
    calc
      |g T - a| = |(g T - h (Nat.floor (T / Δ))) +
          (h (Nat.floor (T / Δ)) - a)| := by ring_nf
      _ ≤ |g T - h (Nat.floor (T / Δ))| +
          |h (Nat.floor (T / Δ)) - a| := abs_add_le _ _
      _ < δ + δ := by linarith
      _ = ε := by dsimp [δ]; ring

/-- Existence of a limit transfers under an infinitesimal error along `⌊T/Δ⌋`. -/
theorem exists_tendsto_iff_floor {Δ : ℝ} (hΔ : 0 < Δ)
    {g : ℝ → ℝ} {h : ℕ → ℝ}
    (hclose : Tendsto (fun T : ℝ => g T - h (Nat.floor (T / Δ))) atTop (𝓝 0)) :
    (∃ a : ℝ, Tendsto g atTop (𝓝 a)) ↔ (∃ a : ℝ, Tendsto h atTop (𝓝 a)) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (tendsto_iff_floor hΔ hclose).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (tendsto_iff_floor hΔ hclose).mpr ha⟩

end TwistedOpen.Toolbox
