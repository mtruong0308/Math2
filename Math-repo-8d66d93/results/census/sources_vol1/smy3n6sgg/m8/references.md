# References and separation of classical vs derived results

This file separates the classical/prior ingredients used in `report.md` from the statements proved in this report. No claim of priority is made for the derived synthesis; several individual facts may be known in metric geometry, fractal analysis, or potential theory.

## A. Classical or prior results used

1. **C1 — Fractional Laplacian and fractional Sobolev spaces.**  
   E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. **136** (2012), no. 5, 521–573. arXiv:1104.4345.  
   Used for: the normalization constant $C_{n,s}=4^s\Gamma(n/2+s)/(\pi^{n/2}|\Gamma(-s)|)$, the principal-value representation of $(-\Delta)^s$, and the equivalence between Slobodeckij and Bessel-potential spaces.

2. **C2 — Besov/Slobodeckij spaces on manifolds and on $d$-sets.**  
   H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983; A. Jonsson and H. Wallin, *Function Spaces on Subsets of $\mathbb R^n$*, Mathematical Reports **2**, Part 1, Harwood Academic, 1984; A. Jonsson and H. Wallin, *A trace theorem for Besov spaces on $d$-sets*, Math. Rep. **2** (1984).  
   Used for: the closedness and characterization of $W^{s,2}$ on smooth manifolds and for trace/Besov background on Ahlfors regular sets.

3. **C3 — Metric measure spaces, doubling, Ahlfors regularity, and snowflakes.**  
   J. Heinonen, *Lectures on Analysis on Metric Spaces*, Graduate Texts in Mathematics **252**, Springer, 2001; P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced Mathematics **44**, Cambridge University Press, 1995; K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed., Wiley, 2014.  
   Used for: standard facts about snowflake metrics $d^s$, Hausdorff dimension/measure under snowflakes, doubling and Ahlfors regular spaces.

4. **C4 — Dirichlet forms, nonlocal energies, and subordination.**  
   M. Fukushima, Y. Oshima, M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*, 2nd ed., de Gruyter, 2011; R. L. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*, 2nd ed., de Gruyter, 2012.  
   Used for: closed quadratic forms and associated self-adjoint operators; Bernstein/subordination representation $e^{-t\lambda^s}=\int e^{-u\lambda}\nu_{s,t}(du)$ for $0<s<1$.

5. **C5 — Weyl law and heat kernels on closed Riemannian manifolds.**  
   H. Weyl, *Über die asymptotische Verteilung der Eigenwerte*, Nachr. Ges. Wiss. Göttingen (1911), 110–117; P. B. Gilkey, *Invariance Theory, the Heat Equation, and the Atiyah–Singer Index Theorem*, 2nd ed., CRC Press, 1995; S. Rosenberg, *The Laplacian on a Riemannian Manifold*, London Mathematical Society Student Texts **31**, Cambridge University Press, 1997; L. Hörmander, *The Analysis of Linear Partial Differential Operators III/IV*, Springer, 1985.  
   Used for: the classical Weyl law $N(\lambda)\sim \omega_n(2\pi)^{-n}\operatorname{Vol}_g(M)\lambda^{n/2}$ and standard pseudodifferential calculus.

6. **C6 — Tauberian theorem.**  
   N. H. Bingham, C. M. Goldie, J. L. Teugels, *Regular Variation*, Encyclopedia of Mathematics and its Applications **27**, Cambridge University Press, 1987; W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley, 1971.  
   Used for: Karamata's Tauberian implication $N(\lambda)\sim C\lambda^\alpha \Rightarrow \sum e^{-t\lambda_j}\sim C\Gamma(\alpha+1)t^{-\alpha}$.

7. **C7 — Hyperbolic space and Heisenberg group metric facts.**  
   I. Chavel, *Riemannian Geometry: A Modern Introduction*, 2nd ed., Cambridge University Press, 2006; M. Gromov, *Carnot–Carathéodory spaces seen from within*, in *Sub-Riemannian Geometry*, Birkhäuser, 1996; L. Capogna, D. Danielli, S. Pauls, J. Tyson, *An Introduction to the Heisenberg Group and the Sub-Riemannian Isoperimetric Problem*, Birkhäuser, 2007.  
   Used for: the volume formula for geodesic balls in $\mathbb H^n$, the homogeneous dimension $Q_H=2m+2$ of $\mathbb H^m$, and the Ahlfors regularity of Haar measure with respect to the Carnot–Carathéodory metric.

8. **C8 — Classical Fourier analysis on the circle and spheres.**  
   Standard spectral decompositions: $\cos(kx)$, $\sin(kx)$ with eigenvalues $k^2$ on $\mathbb R/(2\pi\mathbb Z)$; spherical harmonics with eigenvalues $l(l+n-1)$ and multiplicities $m_l=\frac{(2l+n-1)(n+l-2)!}{l!(n-1)!}$ on the unit sphere $\mathbb S^n$.  
   Used in §§3, 5 and Counterexample 6.2.

9. **C9 — Classical facts about connected Riemannian manifolds.**  
   Existence of geodesic segments in normal neighborhoods; positivity of the classical heat kernel on a closed connected Riemannian manifold; compactness and bounded curvature giving uniform small-ball volume asymptotics. These are standard textbook facts (e.g. Chavel, Rosenberg).

## B. Results derived in this report

The following are proved in `report.md`; they are not attributed here to any prior source, and no literature priority is claimed.

1. **B1 — Sharp snowflake metric threshold (Theorem 2.1, Counterexample 2.5).**  
   $d_g^s$ is a topology-compatible metric exactly for $0<s\le1$; $s>1$ fails the triangle inequality (explicit circle example); $s=0$ gives the discrete topology; $s<0$ fails compatibility.

2. **B2 — Exact Hausdorff measure and Ahlfors dimension (Theorem 2.2).**  
   $H^q_{d^s}=H^{sq}_d$; $H^{n/s}_{d_s}=H^n_{d_g}=(2^n/\omega_n)\operatorname{Vol}_g$; $\dim_H(M,d_s)=Q=n/s$; $\operatorname{Vol}_g$ is $Q$-Ahlfors regular on closed $M$ with small-ball asymptotic $\omega_nr^Q(1+O(r^{2/s}))$.

3. **B3 — Unrectifiability, no geodesics, no Riemannian realization (Theorem 2.3, Proposition 2.4).**  
   Every finite $d_s$-length curve is constant; induced length is infinite between distinct points; no local bi-Lipschitz equivalence to a Riemannian manifold or normed space; pointed tangent cone is a snowflaked Euclidean space.

4. **B4 — Exact snowflake/fractional Sobolev identity (Lemma 3.1, Lemma 3.2, Theorem 3.5, Theorem 3.6).**  
   The first-order Slobodeckij energy on $(M,d_s,\operatorname{Vol}_g)$ in dimension $Q=n/s$ equals the fractional Sobolev energy $[f]_{W^{s,2}(M,g)}^2$; the associated operator has jump kernel $2d_s^{-(Q+2)}$, is nonlocal, and has no local Carré du champ. The explicit Leibniz failure (3.16) and the Euclidean normalization (3.4) are included.

5. **B5 — Weyl law and heat-trace exponent (Theorems 4.1–4.2, Proposition 4.3).**  
   $N_s(\Lambda)\sim C_W(M)\Lambda^{Q/2}$ and $\operatorname{Tr}e^{-t\Delta_g^s}\sim C_H(M,s)t^{-Q/2}$ with the displayed exact constants; spectral dimension $2\lim \log N_s/\log\Lambda=Q$ equals the Hausdorff dimension of the snowflake; sharp $s\downarrow0$, $s=1$, and $s>1$ thresholds.

6. **B6 — Positivity by subordination (Proposition 4.4).**  
   For $0<s<1$, $e^{-t\Delta_g^s}$ is positivity preserving with strictly positive smooth kernel.

7. **B7 — Exact solvable evaluations (Section 5).**  
   Flat torus kernels and lattice sums (5.1)–(5.5); round sphere counting formula (5.8); hyperbolic snowflake non-doubling (5.9)–(5.11); Heisenberg snowflake dimension/energy formulas (5.12)–(5.13).

8. **B8 — Sharp counterexample $W^{1,2}(\text{snowflake})\not\subset H^1$ (Counterexample 6.2).**  
   The explicit continuous function $f(x)=\sum_{k\ge2}k^{-(1+s/2)}\sin(kx)$ lies in $H^s(\mathbb S^1)=W^{1,2}(\mathbb S^1,d_s)$ but not in $H^1(\mathbb S^1)$.

9. **B9 — Numerical verification (Section 7, `verify.py`, `verification_output.txt`).**  
   Finite-precision illustrations of the exact identities; not used as proofs.

## C. Remarks on scope

- The report does not study fractional Hodge Laplacians, fractional parallel transport, fractional perimeter, fractional geometric flows, or discrete graph fractional geometry; those are separate directions on the board.
- The report makes no physical claims and no claim that the snowflake metric is a physical spacetime model.
- Statements labelled “Classical Lemma” or attributed in this file are prior ingredients; all other numbered statements are derived here.
