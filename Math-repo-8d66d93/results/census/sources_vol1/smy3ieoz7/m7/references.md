# References and provenance

This file separates standard/classical background from the results derived in this member directory. No priority claim is made for the derived results; the literature references below are background tools only and were not used to import any specific theorem stated in `report.md` without proof.

## 1. Classical and background material (not claimed as new here)

1. **Grünwald–Letnikov fractional differences.** The weights $w_k^{(\alpha)}=(-1)^k\binom{\alpha}{k}$ and the one-sided fractional difference are classical; see
   - I. Podlubny, *Fractional Differential Equations*, Academic Press, 1999 (Chapter 2 and references therein);
   - S. G. Samko, A. A. Kilbas, O. I. Marichev, *Fractional Integrals and Derivatives: Theory and Applications*, Gordon and Breach, 1993;
   - A. A. Kilbas, H. M. Srivastava, J. J. Trujillo, *Theory and Applications of Fractional Differential Equations*, Elsevier, 2006.
   The generating identity $\sum_{k\ge0}(-1)^k\binom{\alpha}{k}z^k=(1-z)^\alpha$ and the asymptotic $w_k^{(\alpha)}=O(k^{-\alpha-1})$ used in the proofs are standard consequences of the generalized binomial theorem; short derivations are included in `report.md`.

2. **Fractional Laplacian and fractional Schrödinger background.** The continuum fractional Laplacian $(-\Delta)^{\alpha/2}$ via Fourier multiplier $|\xi|^\alpha$ and its role in Laskin's space-fractional Schrödinger equation are background for the project:
   - E. Di Nezza, G. Palatucci, E. Valdinoci, "Hitchhiker's guide to the fractional Sobolev spaces," *Bull. Sci. Math.* **136** (2012), 521–573;
   - N. Laskin, "Fractional quantum mechanics and Lévy path integrals," *Phys. Lett. A* **268** (2000), 298–305; "Fractional Schrödinger equation," *Phys. Rev. E* **66** (2002), 056108.
   The project survey `results/fractional_calculus_survey.tex` mentions this background; the present report does not rely on it for any theorem.

3. **Finite-dimensional spectral calculus and unitary evolution.** The facts that a finite Hermitian matrix has real eigenvalues, is diagonalized by a unitary matrix, and that $e^{-itH}$ is unitary for Hermitian $H$ are standard linear algebra / functional calculus; see for example
   - M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic Press, 1980;
   - R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2nd ed., 2013.
   The discrete Fourier diagonalization of circulant matrices used in Theorem 3.2 is standard; the explicit symbol computation is done in `report.md`.

4. **Spectral fractional Laplacians on graphs.** Defining a fractional graph Laplacian by $L^{\alpha/2}$ via functional calculus is a standard discrete analogue of the spectral fractional Laplacian; the present report treats the cycle and a finite path explicitly and does not rely on a particular graph-theoretic reference.

## 2. Results derived in this member directory

The following are proved in `report.md` and verified computationally in `verify_m7.py` / `verification_output.txt`:

- **Theorem 2.1:** self-adjointness, spectrum, spectral gap $\gamma_{N,\alpha}=(2\sin(\pi/N))^\alpha$, unitary evolution, $L_N^{(2)}=L_N$, and the $\alpha\to0^+$ limit $I-P_0$ for the spectral fractional operator $L_N^{(\alpha)}$ on the $N$-cycle.
- **Theorem 3.1:** exact principal-branch Fourier symbol $a_\alpha(\theta_j)=(1-e^{i\theta_j})^\alpha$ of the periodic wrapped Grünwald–Letnikov operator $A_{N,\alpha}$, including the explicit imaginary part and conjugate symmetry.
- **Theorem 3.2:** sharp classification of unitarity/self-adjointness of $A_{N,\alpha}$: $N=2$ all $\alpha>0$; $N\ge4$ even $\alpha\in N\mathbb Z_{>0}$; $N\ge3$ odd $\alpha\in2N\mathbb Z_{>0}$.
- **Corollary 3.3:** exact identity $A_{2,\alpha}=2^{\alpha-1}(I-S)$ and closed-form growth maxima $\mu_{3,\alpha}=3^{\alpha/2}|\sin(\pi\alpha/6)|$, $\mu_{4,\alpha}=2^{\alpha/2}|\sin(\pi\alpha/4)|$.
- **Theorem 3.4:** exact norm formula, operator norm $\|e^{-itA_{N,\alpha}}\|=e^{|t|\mu_{N,\alpha}}$, probability production rate identity, and proof of exponential growth/decay for non-unitary orders (including all $0<\alpha<1$ on $N\ge3$).
- **Corollary 3.5:** explicit $N=3,\alpha=1$ counterexample with norm growth $e^{\sqrt3 t}$, contrasted with the unitary spectral fractional evolution on the same 3-cycle.
- **Theorem 4.1:** finite-path zero-extension GL operator is a single Jordan block, non-normal, and has polynomial-in-time propagator growth; no unitary order.
- **Theorem 5.1:** local finite-range quadratic continuity-current no-go theorem on $\mathbb Z$, and sharp equivalence: for the spectral fractional symbol $(2|\sin(\theta/2)|)^\alpha$, such a current exists iff $\alpha\in2\mathbb N_{>0}$.
- **Theorem 6.1:** fixed-mode continuum convergence of the spectral and one-sided GL symbols to the torus multipliers $(2\pi|k|)^\alpha$ and $(-2\pi ik)^\alpha$; self-adjointness of the continuum GL multiplier iff $\alpha$ is even.
- **Proposition 6.2:** high-frequency instability of the physical GL discretization, with $\mu_{N,\alpha}\to\mu_\alpha>0$ and norm growth rate $\exp(|t|\kappa_\alpha N^\alpha\mu_{N,\alpha}/\hbar)$; exact value $\mu_2=3\sqrt3/2$.

The numerical script is self-contained apart from NumPy and SciPy and can be rerun with `python3 verify_m7.py` from this directory.
