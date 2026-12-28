import Mathlib
import weil_explicit_formula
import ZeroCounting
import MultBasic
import MultZeroCounting

open Real Filter MeasureTheory Complex
open scoped Topology

namespace ZC

/-- The multiplicity-weighted Riemann–von Mangoldt bound in the exact form used by the
multiplicity-corrected Weil explicit-formula reduction (`WeilCritLineRe.MultZeroCountingBound`). -/
theorem multZeroCountingBound_WeilCritLineRe : WeilCritLineRe.MultZeroCountingBound := by
  obtain ⟨C, hCpos, hC⟩ := ZC.multZeroCountingBound
  exact ⟨C, hCpos, hC⟩

end ZC
