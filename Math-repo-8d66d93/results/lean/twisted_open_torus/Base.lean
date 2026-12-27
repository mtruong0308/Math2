import TorusCore
import TW3

set_option maxHeartbeats 3000000

open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

/-- A `PellData` (the `ℕ`-indexed setup of `TorusCore`) viewed as a `TwistedOpen3.Setup`. -/
def setupOfPell (P : PellData) : TwistedOpen3.Setup where
  D := (P.D : ℤ)
  hD := by exact_mod_cast P.D_gt_one
  hnsq := by
    intro h
    rcases h with ⟨z, hz⟩
    apply P.D_nonsquare
    refine ⟨z.natAbs, ?_⟩
    have h' := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul] using h'
  u := P.u
  v := P.v
  hu := P.u_pos
  hv := P.v_pos
  hpell := P.norm

lemma setup_r (P : PellData) : (setupOfPell P).r = P.r := by
  simp [setupOfPell, TwistedOpen3.Setup.r, PellData.r]

lemma setup_Delta (P : PellData) : (setupOfPell P).Delta = P.Delta := by
  have hr : (setupOfPell P).r = P.r := setup_r P
  simp only [TwistedOpen3.Setup.Delta, TwistedOpen3.Setup.epsr, PellData.Delta]
  change Real.log ((P.u : ℝ) + (setupOfPell P).r * (P.v : ℝ)) =
    Real.log ((P.u : ℝ) + (P.v : ℝ) * P.r)
  rw [hr]
  ring_nf

lemma setup_Qr (P : PellData) (n : ℤ × ℤ) :
    (setupOfPell P).Qr n = (n.1 : ℝ) ^ 2 - (P.D : ℝ) * (n.2 : ℝ) ^ 2 := by
  simp [TwistedOpen3.Setup.Qr, setup_r, P.r_sq]

lemma setup_chamber (P : PellData) (n : ℤ × ℤ) :
    (setupOfPell P).chamber n ↔ P.r * |(n.2 : ℝ)| < (n.1 : ℝ) := by
  simp [TwistedOpen3.Setup.chamber, setup_r]

lemma setup_rap (P : PellData) (n : ℤ × ℤ) :
    (setupOfPell P).rap n = Real.artanh (P.r * (n.2 : ℝ) / (n.1 : ℝ)) := by
  simp [TwistedOpen3.Setup.rap, setup_r]

end T7

namespace T7
open TwistedTorus TwistedOpen3

lemma int_gcd_nat_eq (a b : ℕ) : Int.gcd (a : ℤ) (b : ℤ) = Nat.gcd a b := by
  rw [Int.gcd_eq_natAbs]
  simp

lemma setup_chamber_of_uv (P : PellData) {d : ℤ × ℤ}
    (hb : 1 ≤ d.2) (huv : P.u * d.2 ≤ P.v * d.1) :
    (setupOfPell P).chamber d := by
  have hbR : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have huvR : (P.u : ℝ) * (d.2 : ℝ) ≤ (P.v : ℝ) * (d.1 : ℝ) := by exact_mod_cast huv
  have hrv : P.r * (P.v : ℝ) < (P.u : ℝ) := by
    have h := P.r_lt_c
    rw [PellData.c, lt_div_iff₀ P.v_real_pos] at h
    exact h
  have hv := P.v_real_pos
  have hu := P.u_real_pos
  have hstep : P.r * (P.v : ℝ) * (d.2 : ℝ) < (P.v : ℝ) * (d.1 : ℝ) := by
    calc P.r * (P.v : ℝ) * (d.2 : ℝ) < (P.u : ℝ) * (d.2 : ℝ) := by
          exact mul_lt_mul_of_pos_right hrv hbR
      _ ≤ (P.v : ℝ) * (d.1 : ℝ) := huvR
  have hd1 : 0 < (d.1 : ℝ) := by nlinarith
  have hlt : P.r * (d.2 : ℝ) < (d.1 : ℝ) := by nlinarith
  rw [setup_chamber]
  rw [abs_of_pos hbR]
  exact hlt

lemma setup_Reduced_natToInt_iff (P : PellData) (d : ℕ × ℕ) :
    (setupOfPell P).Reduced (natToInt d) ↔ P.Reduced d := by
  constructor
  · intro h
    have hp := h.1
    unfold primitive at hp
    have hg := int_gcd_nat_eq d.1 d.2
    simp only [natToInt] at hp
    rw [hg] at hp
    have hb_int : (1 : ℤ) ≤ (d.2 : ℤ) := (setupOfPell P).reduced_n0_ge_one h
    have hb : 1 ≤ d.2 := by exact_mod_cast hb_int
    have huv := (setupOfPell P).reduced_u_mul_le_v_mul h
    simp only [setupOfPell, natToInt] at huv
    exact ⟨hp, hb, huv⟩
  · intro h
    have hprim : primitive (natToInt d) := by
      unfold primitive
      simp only [natToInt]
      rw [int_gcd_nat_eq]
      exact h.1
    have hb : 1 ≤ (natToInt d).2 := by
      simp only [natToInt]
      exact_mod_cast h.2.1
    have huv : (setupOfPell P).u * (natToInt d).2 ≤ (setupOfPell P).v * (natToInt d).1 := by
      simp only [setupOfPell, natToInt]
      exact h.2.2
    have hrap := (setupOfPell P).lem_f2 (natToInt d) hprim hb huv
    refine ⟨hprim, ?_, hrap⟩
    exact setup_chamber_of_uv P hb huv

end T7

namespace T7
open TwistedTorus TwistedOpen3

lemma setup_w_eq (P : PellData) (d : ℕ × ℕ) :
    P.w d = (setupOfPell P).w (natToInt d) := by
  have hQ : P.Q d = (setupOfPell P).Qr (natToInt d) := by
    simp [PellData.Q, TwistedOpen3.Setup.Qr, natToInt, setup_r, P.r_sq]
  unfold PellData.w TwistedOpen3.Setup.w
  rw [hQ]
  simp [inv_pow]

lemma mmul_eq_Mact (P : PellData) (n : ℤ × ℤ) :
    Mmul P n = (setupOfPell P).Mact n := by
  simp only [TwistedTorus.Mmul, TwistedOpen3.Setup.Mact, setupOfPell]

lemma mmul_iter_eq (P : PellData) (k : ℕ) (n : ℤ × ℤ) :
    (Mmul P)^[k] n = (setupOfPell P).Mpow k n := by
  have hfun : Mmul P = (setupOfPell P).Mact := funext (mmul_eq_Mact P)
  unfold TwistedOpen3.Setup.Mpow
  rw [hfun]

lemma gReal_eq (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (k : ℕ) :
    gReal P ε d k = (setupOfPell P).g ε (natToInt d) k := by
  unfold TwistedTorus.gReal TwistedTorus.gTerm TwistedOpen3.Setup.g
  refine tsum_congr (fun m => ?_)
  simp only [TwistedTorus.fcoef, smulInt, scale, sigInt, sig,
    mmul_iter_eq P k (natToInt d)]

lemma cReal_eq (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (K : ℕ) :
    cReal P ε d K = (setupOfPell P).c ε (natToInt d) K := by
  unfold TwistedTorus.cReal TwistedOpen3.Setup.c
  congr 1

lemma natToInt_toNat {d : ℤ × ℤ} (h1 : 0 < d.1) (h2 : 0 < d.2) :
    natToInt (d.1.toNat, d.2.toNat) = d := by
  ext <;> simp [natToInt, Int.toNat_of_nonneg (le_of_lt h1), Int.toNat_of_nonneg (le_of_lt h2)]

def redEquiv (P : PellData) :
    {d : ℕ × ℕ // P.Reduced d} ≃ {d : ℤ × ℤ // (setupOfPell P).Reduced d} where
  toFun d := ⟨natToInt d.1, (setup_Reduced_natToInt_iff P d.1).mpr d.2⟩
  invFun d := by
    have h := d.2
    have h1 : 0 < d.1.1 := by
      have := (setupOfPell P).chamber_n4_pos ((setupOfPell P).reduced_chamber h)
      exact_mod_cast this
    have h2 : 0 < d.1.2 := by
      have := (setupOfPell P).reduced_n0_pos h
      exact_mod_cast this
    have heq : natToInt (d.1.1.toNat, d.1.2.toNat) = d.1 := natToInt_toNat h1 h2
    have hS : (setupOfPell P).Reduced (natToInt (d.1.1.toNat, d.1.2.toNat)) := by
      rw [heq]; exact h
    exact ⟨(d.1.1.toNat, d.1.2.toNat), (setup_Reduced_natToInt_iff P _).mp hS⟩
  left_inv d := by
    apply Subtype.ext
    ext <;> simp [natToInt]
  right_inv d := by
    apply Subtype.ext
    have h := d.2
    have h1 : 0 < d.1.1 := by
      have := (setupOfPell P).chamber_n4_pos ((setupOfPell P).reduced_chamber h)
      exact_mod_cast this
    have h2 : 0 < d.1.2 := by
      have := (setupOfPell P).reduced_n0_pos h
      exact_mod_cast this
    exact natToInt_toNat h1 h2

lemma Sigma_eq_SigmaEps (P : PellData) (ε : ℤ × ℤ → ℝ) (K : ℕ) :
    Sigma P ε K = (setupOfPell P).SigmaEps ε K := by
  unfold TwistedTorus.Sigma TwistedOpen3.Setup.SigmaEps
  rw [setup_Delta]
  congr 1
  have hL : (∑' d : ℕ × ℕ, if P.Reduced d then P.w d * cReal P ε d K else 0)
      = ∑' d : {d : ℕ × ℕ // P.Reduced d}, P.w d.1 * cReal P ε d.1 K := by
    have hsub : (∑' d : {d : ℕ × ℕ // P.Reduced d}, P.w d.1 * cReal P ε d.1 K)
        = ∑' d : ({d : ℕ × ℕ | P.Reduced d} : Set (ℕ × ℕ)),
            P.w d.1 * cReal P ε d.1 K := rfl
    rw [hsub, tsum_subtype {d : ℕ × ℕ | P.Reduced d}
      (fun d => P.w d * cReal P ε d K)]
    congr 1
    funext d
    by_cases hd : P.Reduced d <;> simp [Set.indicator, hd]
  rw [hL]
  rw [← Equiv.tsum_eq (redEquiv P)
    (fun d : {d : ℤ × ℤ // (setupOfPell P).Reduced d} =>
      (setupOfPell P).w d.1 * (setupOfPell P).c ε d.1 K)]
  refine tsum_congr (fun d => ?_)
  simp only [redEquiv, Equiv.coe_fn_mk]
  rw [setup_w_eq P, cReal_eq P]

end T7

namespace T7
open TwistedTorus TwistedOpen3

