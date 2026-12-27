/-
  §3 of the KK deep-dive paper: the prime zeta function `P(s) = ∑_p p^{-s}`.

  This master file imports the modules of the formalisation and prints
  the axiom sets of the main theorems.
-/
import PrimeZeta.Defs
import PrimeZeta.MobiusLog
import PrimeZeta.ZeroFree
import PrimeZeta.RealForm

#print axioms PrimeZeta.P_ofReal
#print axioms PrimeZeta.Preal_strictAntiOn
#print axioms PrimeZeta.logZeta_eq_tsum_P
#print axioms PrimeZeta.P_eq_tsum_moebius_mul_logZeta
#print axioms PrimeZeta.log_riemannZeta_real_eq_tsum_Preal
#print axioms PrimeZeta.Preal_eq_tsum_moebius_mul_log_zeta
#print axioms PrimeZeta.Preal_sigmaStar
#print axioms PrimeZeta.sigmaStar_unique
#print axioms PrimeZeta.abs_P_sub_two_cpow_le
#print axioms PrimeZeta.primeZeta_ne_zero_of_sigmaStar_le
