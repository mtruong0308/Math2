import Mathlib
open Complex Real MeasureTheory
open scoped Topology

lemma hasDerivAt_affine_I (c z0 : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => c + (x : ℂ) * I + z0) I x := by
  have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) * I) I x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const I
  exact (h2.const_add c).add_const z0

lemma hasDerivAt_affine_re (c : ℂ) (x0 d : ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => c + ((x0 + y * d : ℝ) : ℂ) * I) ((d : ℂ) * I) x := by
  have h0 : HasDerivAt (fun y : ℝ => y * d) d x := by
    simpa using (hasDerivAt_id x).mul_const d
  have h1 : HasDerivAt (fun y : ℝ => x0 + y * d) d x := h0.const_add x0
  have h2 : HasDerivAt (fun y : ℝ => ((x0 + y * d : ℝ) : ℂ)) (d : ℂ) x := h1.ofReal_comp
  have h3 : HasDerivAt (fun y : ℝ => ((x0 + y * d : ℝ) : ℂ) * I) ((d : ℂ) * I) x := h2.mul_const I
  exact h3.const_add c
