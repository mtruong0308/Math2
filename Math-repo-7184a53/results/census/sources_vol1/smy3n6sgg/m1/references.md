# References and provenance

This file separates (A) classical or prior material used as input, (B) results derived in this report, and (C) project background that was not duplicated.

## A. Classical/prior ingredients used (not claimed as new here)

1. **Spectral graph theory and the combinatorial Laplacian.**
   - F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92, American Mathematical Society, 1997. (Positivity of the graph Laplacian, spectrum, connectedness and kernel constants.)
   - N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993. (Incidence/Laplacian basics and the matrix–tree theorem.)

2. **Matrix–tree theorem.**
   - G. Kirchhoff, "Über die Auflösung der Gleichungen, auf welche man bei der Untersuchung der linearen Vertheilung galvanischer Ströme geführt wird", *Annalen der Physik und Chemie* 72 (1847), 497–508. (Classical spanning-tree theorem; for the unnormalized Laplacian, the product of nonzero eigenvalues equals $n\tau(G)$.)
   - The weighted version used for arbitrary conductances is the standard extension; only the algebraic cofactor identity is used for $s>1$.

3. **$M$-matrices and inverse positivity.**
   - A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM Classics in Applied Mathematics 9, 1994. (Nonsingular irreducible $M$-matrices have strictly positive inverses; equivalently, the discrete maximum principle used in Lemma 2.1.)
   - R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013. (Spectral functional calculus and positive semidefinite matrices.)

4. **Subordination and the scalar Beta integral.**
   - R. L. Schilling, R. Song and Z. Vondraček, *Bernstein Functions: Theory and Applications*, 2nd ed., De Gruyter, 2012. (Standard subordination formula $x^s=\frac{\sin\pi s}{\pi}\int_0^\infty \frac{x}{x+t}t^{s-1}\,dt$ for $0<s<1$; here applied to a finite matrix.)
   - The matrix version follows directly from the continuous functional calculus for symmetric matrices and is written out in Lemma 2.2.

5. **Fractional graph Laplacian.**
   - A. P. Riascos and J. L. Mateos, "Fractional dynamics on networks: Emergence of anomalous diffusion and Lévy flights", *Physical Review E* 90 (2014), 032809; arXiv:1506.06167. (Definition of the spectral fractional graph Laplacian as a fractional power of the Laplacian matrix, motivated by fractional diffusion on networks. The present report uses the same finite-dimensional spectral definition and studies its positivity/maximum-principle thresholds, matrix–tree and resistance geometry.)

6. **Effective resistance / resistance distance.**
   - D. J. Klein and M. Randić, "Resistance distance", *Journal of Mathematical Chemistry* 12 (1993), 81–95. (Effective resistance as a graph metric; the $s=1$ case of Theorem 3.8.)
   - P. G. Doyle and J. L. Snell, *Random Walks and Electric Networks*, Carus Mathematical Monographs 22, Mathematical Association of America, 1984. (Electrical-network interpretation and cycle effective resistance formula $d(N-d)/N$.)

7. **Classical cycle spectra and analytic constants.**
   - The eigenvalues $4\sin^2(\pi j/N)$ of the cycle Laplacian and the identity $\sum_{j=1}^{N-1}\csc^2(\pi j/N)=(N^2-1)/3$ are standard; see e.g. Gradshteyn–Ryzhik-type trigonometric identities or Chung's spectral graph theory. The constants in the $s=\frac32$ asymptotic use the classical expansion $H_m=\log m+\gamma+o(1)$ and $\int_0^{\pi/2}(\csc x-1/x)\,dx=\log(4/\pi)$.

8. **Operator-theoretic terminology.**
   - Our "weighted graph Laplacian" is a symmetric singular $Z$-matrix with row sums zero; the negative matrix is the generator of a continuous-time Markov chain. The equivalence with (MP) and (SP) in Lemma 2.1 is proved directly in the report.

## B. Results derived in this report (no priority claim)

The following are proved in `report.md` and checked numerically in `verify.py`:

- **Theorem 3.1.** For connected $G$ and $0<s<1$, $L^s$ is a complete strictly positive weighted graph Laplacian; equivalence of off-diagonal nonpositivity, maximum principle and positivity of $e^{-tL^s}$ acting on these matrices.
- **Lemma 3.2.** For non-adjacent $u,v$, $(L\log L)_{uv}=\int_0^\infty t(L+tI)^{-1}_{uv}\,dt>0$. This derivative-at-order-one identity is the key quantitative input for the sharp threshold.
- **Theorem 3.3.** Sharp failure of the weighted-Laplacian property just above $s=1$ and at $s=2$ for every connected non-complete graph; $L^s=n^{s-1}L$ for complete graphs and the semigroup formula; complete graphs are the only connected graphs with the property for all $s>0$.
- **Example 3.4.** Exact fractional entries of $P_3$; exact threshold $0<s\le1$; explicit maximum-principle counterexample $f=(1,1,0)$ for $s>1$.
- **Proposition 3.5.** Locality/bandwidth dichotomy: dense for $0<s<1$, nearest-neighbour at $s=1$, finite propagation radius $k$ for integer powers $L^k$.
- **Theorem 3.6 and Remark 3.7.** Fractional matrix–tree cofactor $n^{s-1}\tau(G)^s$, weighted interpretation for $0<s\le1$, fractional zeta derivative, and exact examples for $K_n,C_N,P_3$.
- **Theorem 3.8.** Fractional resistance $R_s$ is a Euclidean metric on $V$ for every $s>0$; explicit formulas for $K_n$ and $C_N$, limit $s\downarrow0$, and loss of electrical interpretation for $s>1$.
- **Theorem 3.9.** Sharp continuum-size threshold at $s=\frac32$ for cycle fractional resistance: finite limit (Beta formula) below, logarithmic divergence with exact constant at, and power law $N^{2s-3}$ above; exact $s=2$ formula.
- **Theorem 3.10.** Exact cycle-to-circle spectral ratio for scaled fractional powers, fixed-mode $O(N^{-2})$ consistency, and persistent high-frequency mismatch $(8/\pi^2)^s$.
- **Corollary 3.11.** Exact fractional heat kernels on $K_n$ and $C_N$.
- All computational checks and plots-free numerical confirmations in `verify.py` / `verification_output.txt`.

## C. Project background (used only as background; not duplicated)

- `results/fractional_calculus_survey.tex`
- `results/relativistic_mechanics_findings.tex`
- `results/fractional_general_relativity_findings.tex`
- `results/fractional_pde_findings.tex`

The present report does not study fractional Laplacians on round spheres or constant-curvature spaces, fractional conformal scalar curvature initial data, fractional geodesic/Jacobi flow, fractional wave/Klein–Gordon operators, or standard fractional Dirichlet/Neumann boundary-value problems on Euclidean domains/intervals. It works on finite graphs and metric cycle discretizations, where the sharp order thresholds $s=1$ (Markov/maximum-principle) and $s=\frac32$ (cycle fractional resistance) are genuinely discrete-geometric phenomena.

## D. Computational tools

The verification script uses Python 3 with NumPy, SciPy (`integrate.quad`, `special.gamma`, `linalg.expm`), and mpmath (Riemann zeta values). The output is saved in `verification_output.txt`.
