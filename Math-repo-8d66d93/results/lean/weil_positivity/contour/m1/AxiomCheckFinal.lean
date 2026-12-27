import FinalAssembly
#print axioms ZC.zeroCountingBound_literal
#print axioms ZC.multZeroCountingBound_literal
#print axioms ZC.weilConvergence_unconditional
#print axioms ZC.ballStripAgreement_unconditional
#print axioms ZC.explicitFormula31_of_hypotheses
#print axioms ZC.explicitFormula_of_hypotheses
#check (ZC.zeroCountingBound_literal : WeilZeroConv.ZeroCountingBound)
#check (ZC.explicitFormula31_of_hypotheses : WeilContour.MellinPerron → WeilContour.ContourShiftStrip → WeilContour.CritLineIntegrable → WeilEF.ExplicitFormula31)
