# References and separation of prior results from results derived here

## A. Classical black-hole thermodynamics, geometry, and KMS periodicity (prior)

1. J. D. Bekenstein, *Black holes and entropy*, Phys. Rev. D **7**, 2333 (1973). Bekenstein entropy \(S\propto A\).
2. S. W. Hawking, *Particle creation by black holes*, Commun. Math. Phys. **43**, 199 (1975). Hawking temperature \(T_H=\hbar c\,\kappa/(2\pi k_B)\).
3. P. C. W. Davies, *The thermodynamic theory of black holes*, Proc. R. Soc. Lond. A **353**, 499 (1977); and *Thermodynamics of black holes*, Rep. Prog. Phys. **41**, 1313 (1978). Divergence of heat capacity at what are now called Davies points.
4. G. W. Gibbons and S. W. Hawking, *Action integrals and partition functions in quantum gravity*, Phys. Rev. D **15**, 2752 (1977). Euclidean section and smoothness/periodicity at the horizon.
5. R. M. Wald, *General Relativity* (University of Chicago Press, 1984); *Quantum Field Theory in Curved Spacetime and Black Hole Thermodynamics* (University of Chicago Press, 1994). Static spherical metrics, surface gravity, first law, and KMS/Hartle--Hawking thermal circle.
6. NIST Digital Library of Mathematical Functions, §7.2 (Fresnel integrals). Used only for the standard definition \(S_{\rm F}(z)=\int_0^z\sin(\pi t^2/2)\,dt\).

## B. Fractional calculus definitions and prior fractional black-hole thermodynamics (prior)

7. M. Caputo, *Linear models of dissipation whose Q is almost frequency independent---II*, Geophys. J. R. Astr. Soc. **13**, 529--539 (1967). Caputo derivative used in Section 1.2.
8. S. G. Samko, A. A. Kilbas, and O. I. Marichev, *Fractional Integrals and Derivatives: Theory and Applications* (Gordon and Breach, 1993); A. A. Kilbas, H. M. Srivastava, and J. J. Trujillo, *Theory and Applications of Fractional Differential Equations* (Elsevier, 2006). Standard RL/Caputo definitions and power formulas.
9. R. Hilfer, *Multiscaling and classification of continuous phase transitions*, Phys. Rev. Lett. **68**, 190 (1992); R. Hilfer (ed.), *Applications of Fractional Calculus in Physics* (World Scientific, 2000). Generalized Ehrenfest classification using fractional derivatives.
10. M.-S. Ma, *Fractional-order phase transition of charged AdS black holes*, Phys. Lett. B **795**, 490--495 (2019).
11. L.-H. Wang, Y. He, and M.-S. Ma, *Fractional phase transitions of RN-AdS black hole at Davies points*, arXiv:2212.02994 [hep-th], DOI 10.1088/1674-1137/aca957. Reports fractional orders \(3/2\) at simple temperature extrema and \(4/3\) at the RN--AdS critical point, using a Caputo derivative anchored at the transition point. The present report gives a general \(m\)-multiplicity proof, exact amplitudes, Kerr/Schwarzschild--AdS extensions, and a careful analysis of anchor dependence and KMS obstruction; no priority is claimed for the \(3/2\) and \(4/3\) values themselves.
12. S. Jalalzadeh, F. Rodrigues da Silva, and P. V. Moniz, *Prospecting black hole thermodynamics with fractional quantum mechanics*, Eur. Phys. J. C **81**, 632 (2021), arXiv:2107.04789. Uses a space-fractional modification of the Wheeler--DeWitt equation to obtain fractional entropy--area relations; not used as a premise here, except as context for why entropy-area deformations require consistency checks.

## C. Results derived in this report (not taken from the prior literature)

The following are proved or constructed in `report.md` under the stated hypotheses:

- **Theorem 2.1:** For the static spherical Einstein--Maxwell--\(\Lambda\) family at fixed charge, an area-only entropy compatible with the Hawking temperature and ordinary first law must be \(S=A/(4G)+\text{const}\) on every nondegenerate horizon branch.
- **Corollary 2.2, Remark 2.3, Counterexample 2.4:** Exact fractional Riemann--Liouville cumulation of \(A/4\), its implied temperature ratio \(T_{\rm imp}/T_H=\Gamma(\beta+1)(\ell_*^2/A)^\beta\), and the explicit one-mass matching counterexample.
- **Lemma 3.1 and Theorem 3.2:** The universal Puiseux singularities at a Davies point of temperature multiplicity \(m\): entropy exponent \(1/m\), free-energy exponent \(\gamma=1+1/m\), amplitude \(B=\frac{m}{m+1}S'(r_D)(m!/|T^{(m)}(r_D)|)^{1/m}\), and sharp Caputo threshold \(0,\ \text{finite},\ \text{divergent}\) at \(\alpha\lessgtr\gamma\).
- **Corollaries 4.1--4.2 and Proposition 4.3:** Exact Davies radii, temperatures, multiplicities, amplitudes, and threshold \(Q=L/6\) for Schwarzschild--(A)dS, Reissner--Nordstr\"om, Reissner--Nordstr\"om--AdS, Kerr, and Kerr--Newman.
- **Proposition 5.1 and Theorem 5.2:** History/anchor dependence of Caputo derivatives of thermodynamic potentials, including the explicit contrast between critical-anchored finite value and fixed-anchor logarithmic divergence at \(\alpha=\gamma\).
- **Proposition 6.1, Counterexample 6.2, Proposition 6.3, Corollary 6.4:** Euclidean horizon periodicity \(\beta=1/T_H\), the exact seam defect \(\Delta_\beta^\alpha[f]\), the explicit Fresnel evaluation \(\Delta_1^{1/2}[\cos(2\pi\tau)]=2\sqrt\pi S_{\rm F}(2)\neq0\), and the classification of translation-invariant fractional circle operators.
- **Section 7:** Summary of what fractional calculus can and cannot contribute in this restricted arena.

## D. Computational tools (not mathematical premises)

- SymPy and mpmath were used in `verify.py`; the saved run is `verify_output.txt`. All identities used in the proofs are analytic formulas checked symbolically; numerical values are corroboration at 60-digit precision, not proofs.
