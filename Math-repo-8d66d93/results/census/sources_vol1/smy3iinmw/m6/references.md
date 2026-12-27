# References and Provenance

This file separates (A) classical and prior sources from (B) results derived in this report. No statement of priority is claimed.

## A. Classical background and prior fractional/nonlocal literature

### General relativity, minisuperspace, Noether identities

- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. Standard reference for the Einstein–Hilbert action, Bianchi identity, lapse/shift decomposition, and FLRW minisuperspace.
- R. Arnowitt, S. Deser, C. W. Misner, “The Dynamics of General Relativity,” in *Gravitation: An Introduction to Current Research*, Wiley, 1962. Standard ADM Hamiltonian background.

### Fractional calculus and fractional variational principles

- S. G. Samko, A. A. Kilbas, O. I. Marichev, *Fractional Integrals and Derivatives: Theory and Applications*, Gordon and Breach, 1993. Definitions and basic properties of Riemann–Liouville and Caputo operators.
- I. Podlubny, *Fractional Differential Equations*, Academic Press, 1999. Standard account of Caputo derivatives, Mittag-Leffler functions, and fractional initial-value problems.
- A. A. Kilbas, H. M. Srivastava, J. J. Trujillo, *Theory and Applications of Fractional Differential Equations*, Elsevier, 2006. Fractional integration by parts and boundary-value theory.
- O. P. Agrawal, “Formulation of Euler–Lagrange equations for fractional variational problems,” *J. Math. Anal. Appl.* **272** (2002), 368–379. Foundational fractional variational calculus; prior to the present derivations.
- G. S. F. Frederico and D. F. M. Torres, “Fractional Noether’s theorem in the Riesz–Caputo sense,” *Appl. Math. Comput.* **217** (2010), 1023–1033; arXiv:1001.4507. Also their earlier works on Noether-type theorems for Caputo fractional variational problems, e.g. arXiv:0712.1844. Background on fractional Noether identities and boundary terms.

### Nonlocal and fractional-action cosmology

- S. Deser and R. P. Woodard, “Nonlocal Cosmology,” *Phys. Rev. Lett.* **99** (2007), 111301; arXiv:0706.2151. Covariant nonlocal inverse-wave-operator gravity; context for the distinction between covariant nonlocality and coordinate-time fractionalization.
- S. Deser and R. P. Woodard, “Observational Viability and Stability of Nonlocal Cosmology,” *JCAP* **11** (2013), 036; arXiv:1307.6639. Discussion of stability and initial-value constraints in covariant nonlocal cosmology.
- V. K. Shchigolev, “Cosmological Models with Fractional Derivatives and Fractional Action Functional,” *Commun. Theor. Phys.* **56** (2011), 389–396; arXiv:1011.3304. Representative fractional-action/Friedmann cosmology constructions. The no-go of Theorem 2 concerns the specific lapse-plus-scale variation of the standard minisuperspace action with a nonconstant weight; it is not a claim about every gauge-fixed or modified equation used in this literature.
- M. Jamil, M. A. Rashid, D. Momeni, O. Razina, K. Esmakhanova, “Fractional Action Cosmology with Power Law Weight Function,” *J. Phys. Conf. Ser.* **354** (2012), 012008; arXiv:1106.2974. Representative power-law-weight fractional-action model; same qualification.

### Existing project volume (must not be duplicated)

- M. Truong and D. Smittle, *Relativistic Mechanics with Fractional Calculus: Verified Findings*, project file `results/relativistic_mechanics_findings.tex`, especially Part III (proper-time fractional variational principles) and Part VIII (preferred frames and identifiability).
  - Part III already proves the flat-spacetime Caputo quadratic weak-extremal facts for unconstrained $C^1$ curves and notes the singular terminal mode $p(t)\propto(T-t)^{\alpha-1}$.
  - The present report uses the same quadratic Caputo form only as the starting functional, then imposes a **fixed nonzero terminal scale factor** and derives the Hilbert-space trace threshold $\alpha>\tfrac12$, the unique minimizer, and the exact FLRW geometry. The lapse/weight no-go (Theorem 2) and the action-level FLRW terminal singularity (Theorem 6) are not in that volume.

## B. Results derived in this report

The following are derived and proved here, with computational checks in `verify.py`:

1. **Theorem 1:** second Noether/Bianchi identity for natural covariant nonlocal actions (formal compact-support proof). This is standard Noether logic included to separate covariance from coordinate-time fractionalization.
2. **Theorem 2:** exact weighted-action lapse–scale no-go. After eliminating the lapse constraint and its derivative, the scale Euler–Lagrange equation leaves exactly $2A\,a\,\dot a\,w'=0$ (up to the positive weight). To our knowledge this direct consistency obstruction for the dust+$\Lambda$ (and general $U(a)$) weighted minisuperspace action is derived here; no literature-priority claim is made.
3. **Theorem 3:** compact-support obstruction to pure-density Caputo time-reparametrization covariance. The moment/convexity argument on $h'$ is given in full above.
4. **Proposition 4:** dimensional necessity of the scale $\mu^{2-2\alpha}$ and its preferred-time interpretation.
5. **Theorem 5:** sharp $\alpha=\tfrac12$ fixed-endpoint threshold. For $\alpha>\tfrac12$, the exact minimizer is $f_*=Q g_T/\|g_T\|^2$ with $J_{\min}=Q^2(2\alpha-1)\Gamma(\alpha)^2T^{1-2\alpha}$; for $\alpha\le\tfrac12$, the infimum is $0$ and is not attained. This Dirichlet formulation and threshold are the report's own derivation.
6. **Theorem 6:** exact hypergeometric profile $\Phi_\alpha$, exact FLRW scale factor $a_*=Q^{2/3}\Phi_\alpha^{2/3}$, small-time exponent $2\alpha/3$, endpoint connection coefficient $K_\alpha<0$, terminal derivative divergence $q_*'\sim(T-t)^{2\alpha-2}$, failure of the GR dust constraint, and dependence on future boundary data.

## C. Provenance of bibliographic checks

The arXiv identifiers and journal metadata for Deser–Woodard (0706.2151, 1307.6639), Shchigolev (1011.3304), Jamil et al. (1106.2974), and Frederico–Torres (1001.4507, 0712.1844) were checked against `export.arxiv.org` during this run. Textbook and journal citations not carrying an arXiv identifier are standard background references; no external result from them is relied on for the proofs above beyond definitions and standard calculus of variations.

## D. What is not claimed

- No claim that fractional calculus replaces Einstein gravity or resolves cosmological problems.
- No claim of priority in the fractional-calculus, fractional-action-cosmology, or nonlocal-gravity literature.
- No claim that Theorems 2–3 exhaust all possible covariant fractional operators; they concern the Caputo/Riemann–Liouville time constructions and weighted actions defined explicitly above.
