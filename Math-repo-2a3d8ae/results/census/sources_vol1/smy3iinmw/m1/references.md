# References and provenance

This file separates classical/standard ingredients from results derived in this member report. No priority claim is made. arXiv API title/abstract queries for combinations of “fractional Laplacian”, “fractional”, and “gravitational lensing” were run during this work; they returned no paper titled on this exact Fourier fractional-Poisson thin-lens construction, but the search was not exhaustive and absence of a hit is not evidence of novelty.

---

## A. Classical gravitational lensing and 2D Poisson theory used as background

1. **R. Narayan and M. Bartelmann**, *Lectures on Gravitational Lensing*, arXiv:astro-ph/9606001 (1996; revised 1997).  
   Standard thin-lens variables \(\boldsymbol{\theta},\boldsymbol{\beta},\psi,\kappa,\boldsymbol{\alpha}\), the lens equation, convergence \(\kappa=\tfrac12\nabla^2\psi\), critical curves, point lenses, and singular isothermal profiles. Used for the classical normalization and the \(s=2\) endpoint.

2. **P. Schneider, J. Ehlers, and E. E. Falco**, *Gravitational Lenses*, Springer-Verlag (1992).  
   Standard reference for the thin-lens approximation, angular diameter distances, image magnification, and weak-lensing shear/convergence decomposition.

3. **R. Narayan and M. Bartelmann**, *Lectures on Gravitational Lensing*, eqs. for point-mass Einstein radius and magnification. In the normalization of §1–3 of the report, the fractional equations reduce at \(s=2\) to
   \[
   \alpha(\theta)=\frac{m}{\pi\theta},\qquad
   \theta_E=\sqrt{\frac m\pi}
   =\left(\frac{4GMD_{ds}}{c^2D_dD_s}\right)^{1/2},
   \]
   and total unsigned magnification
   \[
   \mu_{\rm tot}(u)=\frac{u^2+2}{u\sqrt{u^2+4}}.
   \]

---

## B. Fractional Laplacian and Riesz potential theory

4. **E. Di Nezza, G. Palatucci, and E. Valdinoci**, *Hitchhiker’s guide to the fractional Sobolev spaces*, Bull. Sci. Math. **136** (2012) 521–672; arXiv:1104.4345.  
   Standard definitions of the Fourier multiplier \((-\Delta)^{s/2}\), the principal-value integral representation, and normalization conventions in \(\mathbb R^n\).

5. **N. S. Landkof**, *Foundations of Modern Potential Theory*, Grundlehren der mathematischen Wissenschaften 180, Springer (1972).  
   Classical Riesz kernels, Green potentials, and the fundamental solution
   \[
   c_{n,s}|x|^{s-n},\qquad c_{n,s}=\frac{\Gamma((n-s)/2)}{2^s\pi^{n/2}\Gamma(s/2)}
   \]
   for \(0<s<n\).

6. **E. M. Stein**, *Singular Integrals and Differentiability Properties of Functions*, Princeton University Press (1970).  
   Riesz potentials and fractional differentiation in Euclidean space; background for the homogeneous power formula (Lemma 1).

---

## C. Project context (not used as prior derivations)

7. Existing project volume `results/relativistic_mechanics_findings.tex` (outside this member directory).  
   It treats flat-spacetime fractional wave/Klein–Gordon multipliers, Riesz distributions, proper-time friction, variational principles, oscillators, kinetic theory and hydrodynamics. The present report does not duplicate those flat-spacetime operator results; it works in the separate thin-lens/optics reduction on the 2D lens plane. The existing non-fractional Kerr/black-hole volumes were not needed beyond ordinary classical lensing background.

---

## D. Results derived in this report (no external attribution)

The following are proved from first principles in [`report.md`](report.md):

- Lemma 1: explicit \(c_{2,s}\), Green sign, and gamma-coefficient power identity in \(\mathbb R^2\).
- Theorem 2: order barrier \(0<s<2\), logarithmic \(s=2\) limit, and nonexistence of a positive decaying point-source potential for \(s>2\).
- Propositions 3–4: exact fractional point-lens deflection, Einstein radius, two-image theorem, exact magnifications, and near/far asymptotics.
- Proposition 5: far-source demagnification sign transition at \(s=1\), and its failure at the GR endpoint \(s=2\).
- Proposition 6: exact homogeneous cusp lens, radial critical circle, circular caustic radius, and sharp threshold \(s>1+\gamma\) for three-image regions.
- Theorem 7: local observable Hessian trace identity \(\kappa_{\rm obs}=(-\Delta)^{1-s/2}\kappa\) and strict negative exterior convergence for a positive compact source.
- Theorem 8: exterior second-moment dependence and failure of the 2D shell theorem, with exact cancellation only at \(s=2\).
- All numerical and symbolic checks in [`verification.py`](verification.py) / [`verification_output.txt`](verification_output.txt).
