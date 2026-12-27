import BochnerSchwartz

open Real Filter MeasureTheory Complex
open scoped Topology Convolution ContDiff
open Classical

namespace WeilCV

#print axioms test_add
#print axioms Phi_add
#print axioms Qtrunc_polarized
#print axioms WeilQ_neg
#print axioms WeilQ_const_mul
#print axioms B
#print axioms B_eq_tendsto
#print axioms B_self
#print axioms B_symm
#print axioms B_add_left
#print axioms B_add_right
#print axioms B_smul_left
#print axioms B_smul_right
#print axioms B_quadratic
#print axioms B_nonneg
#print axioms B_cauchy_schwarz
#print axioms B_eq_zero_of_self_eq_zero
#print axioms sqrt_B_triangle
#print axioms sqrt_B_const_mul
#print axioms B_convSelf_nonneg
#print axioms WeilQ_convSelf_nonneg
#print axioms Lambda
#print axioms Lambda_eq_tendsto_mult
#print axioms Lambda_convSelf_geometric
#print axioms Lambda_convSelf_eq_WeilQ_of_simple
#print axioms Phi_convSelf_half_line_nonneg
#print axioms HBS
#print axioms weilConverse_of_HBS
#print axioms separation_of_negative_convSelf
#print axioms weilPositivity_of_HBS

#check @B
#check @B_self
#check @B_cauchy_schwarz
#check @B_eq_tendsto
#check @B_nonneg
#check @B_eq_zero_of_self_eq_zero
#check @sqrt_B_triangle
#check @sqrt_B_const_mul
#check @B_convSelf_nonneg
#check @WeilQ_convSelf_nonneg
#check @Lambda
#check @Lambda_eq_tendsto_mult
#check @Lambda_convSelf_geometric
#check @Lambda_convSelf_eq_WeilQ_of_simple
#check @HBS
#check @weilConverse_of_HBS
#check @separation_of_negative_convSelf
#check @weilPositivity_of_HBS

end WeilCV
