# References

## A. Classical and prior background used

1. **E. Di Nezza, G. Palatucci and E. Valdinoci**, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. **136** (2012), 521–573.  
   Used for the Gagliardo–Slobodeckij seminorm on an interval, its scaling, and the standard fractional Sobolev/Morrey embedding when $sp>1$. Our self-contained averaging proof of Lemma 5 specializes the classical one-dimensional Morrey estimate to the regional seminorm on $[0,1]$.

2. **R. A. Adams and J. J. F. Fournier**, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics **140**, Academic Press, Amsterdam, 2003.  
   General Sobolev embedding and Hölder-continuity background.

3. **D. Burago, Y. Burago and S. Ivanov**, *A Course in Metric Geometry*, Graduate Studies in Mathematics **33**, American Mathematical Society, Providence, 2001.  
   Used for geodesic metric spaces, geodesic segments, isometric interval parametrizations, and the standard chain/path-metric construction. Proposition 2 and the exact concentration formula (10) are specialized to the fractional energy.

4. **K. Bogdan, K. Burdzy and Z.-Q. Chen**, *Censored stable processes*, Probab. Theory Related Fields **127** (2003), no. 1, 89–152.  
   Background for censored/regional fractional operators on a domain with only the boundary trace imposed, relevant to the operator (31).

5. **Q.-Y. Guan and Z.-M. Ma**, *Reflected symmetric $\alpha$-stable processes and regional fractional Laplacian*, Probab. Theory Related Fields **134** (2006), no. 4, 649–694.  
   Background for the regional fractional Laplacian on an interval and its principal-value normalization.

6. **Project background volumes** (context only; none of their results is re-proved or duplicated here):
   - `results/fractional_calculus_survey.tex` (definitions of fractional Sobolev spaces, regional/restricted operators, open problems);
   - `results/fractional_general_relativity_findings.tex` (Caputo proper-time fractional geodesic and congruence equations; different object);
   - `results/fractional_pde_findings.tex` and `results/relativistic_mechanics_findings.tex` (Euclidean/interval fractional PDE and proper-time mechanics).
   The present report concerns an intrinsic Gagliardo energy on the parameter interval of curves and its induced path metric; it uses neither proper time nor spacetime signature.

## B. Results derived in this report

The following are derived and proved in `report.md`; no priority claim is made.

- **Proposition 1:** isometry/reversal/homothety invariance and the affine time-dilation law
  $\mathcal E_{\alpha,p}^{T}(\gamma_T)=T^{1-\alpha p}\mathcal E_{\alpha,p}(\gamma)$.

- **Proposition 2:** exact energy of any constant-speed geodesic segment,
  \[
  \mathcal E_{\alpha,p}(\sigma)=
  \frac{2L^p}{p(1-\alpha)\,[p(1-\alpha)+1]}.
  \]

- **Proposition 3:** exact endpoint-concentration formula
  \[
  \mathcal E_{\alpha,p}(\gamma_\delta)
  =L^p\left[
  \frac{2}{\alpha p(1-\alpha)(p(1-\alpha)+1)}
  \delta^{1-\alpha p}
  -\frac{2\delta}{\alpha p}K_\delta\right],
  \quad
  K_\delta=\int_0^1\frac{u^p}{(1-\delta+\delta u)^{\alpha p}}du,
  \]
  and its $O(\delta)$ expansion.

- **Corollary 1:** collapse $\rho_{\alpha,p}(x,y)=0$ for $\alpha p<1$.

- **Proposition 4:** multiscale critical construction proving
  $\rho_{\alpha,p}(x,y)=0$ also at $\alpha p=1$ for every $p>1$, via continuous
  monotone reparametrizations of a geodesic segment.

- **Lemma 5:** self-contained averaging proof of the one-dimensional fractional
  Morrey inequality
  $|u(x)-u(y)|\le C_{\alpha,p}[u]_{\alpha,p}|x-y|^{\alpha-1/p}$
  for $\alpha p>1$.

- **Theorem 6:** sharp threshold $\alpha p=1$; positive bi-Lipschitz path metric
  $D_{\alpha,p}$ for $\alpha p>1$; existence of fractional minimizers on compact
  geodesic spaces.

- **Proposition 7:** uniqueness in normed/Euclidean spaces and non-uniqueness
  between antipodal points on a round circle.

- **Corollary 8:** no parameterization-free nonzero fractional length for any
  $(\alpha,p)$; sharp distinction between fixed unit clock and arbitrary clock.

- **Theorem 9:** regional fractional Euler–Lagrange first variation and the
  explicit principal-value calculation showing that an affine constant-speed
  straight segment in Euclidean space is not stationary for $p=2$,
  $\alpha\in(1/2,1)$.

- **Numerical checks:** `verify_fractional_length.py`, whose saved output is
  `verification_output.txt`. These are corroborative computations, not
  substitutes for the analytic proofs.
