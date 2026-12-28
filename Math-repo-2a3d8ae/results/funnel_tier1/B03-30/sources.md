# Sources and imported facts

The report is self-contained for the fractional-calculus, Mellin, contour and residue arguments. The following standard facts are imported; each is classical and is cited rather than reproved.

1. **Euler gamma, digamma, and the first Stieltjes constant.**
   - \(\psi(1)=-\gamma\), \(\psi(\tfrac12)=-\gamma-2\log 2\), \(\psi(n+1)=H_n-\gamma\).
   - \(\zeta(1+w)=w^{-1}+\gamma-\gamma_1 w+O(w^2)\) with \(\gamma_1=-0.0728158454836767\ldots\).
   - References: NIST Digital Library of Mathematical Functions (DLMF), §§5.2, 5.4, 5.15, 25.2 (https://dlmf.nist.gov/5.2, https://dlmf.nist.gov/5.4, https://dlmf.nist.gov/5.15, https://dlmf.nist.gov/25.2); E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University Press, 1927 (chapters on Gamma and zeta functions).

2. **Riemann zeta function: special values, functional equation, and Dirichlet series identity.**
   - \(\zeta(0)=-\tfrac12\), \(\zeta(-1)=-\tfrac1{12}\), \(\zeta(-2)=0\), \(\zeta(-k)=0\) for even \(k\ge2\);
   - \(\zeta(1-2k)=-\dfrac{B_{2k}}{2k}\) and \(\zeta(2k)=\dfrac{(-1)^{k+1}(2\pi)^{2k}B_{2k}}{2(2k)!}\), hence
     \(\Gamma(2k)\zeta(2k)=\dfrac{(-1)^{k+1}(2\pi)^{2k}B_{2k}}{4k}\);
   - \(\sum_{n\ge1}\sigma_r(n)n^{-w}=\zeta(w)\zeta(w-r)\) for \(\Re w>\max(1,1+r)\).
   - References: DLMF §§25.2, 25.5, 25.6 (https://dlmf.nist.gov/25.2, https://dlmf.nist.gov/25.5, https://dlmf.nist.gov/25.6); T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976, Chapters 11–12.

3. **Hurwitz zeta Laurent expansion at \(w=1\).**
   - \(\zeta(w,a)=w^{-1}-\psi(a)+O(w)\) for \(a>0\), and in particular \(\zeta(w,1)=\zeta(w)\).
   - References: DLMF §25.11 (https://dlmf.nist.gov/25.11); Apostol, *Introduction to Analytic Number Theory*, Chapter 12.

4. **Modular and quasimodular transformations of Eisenstein series.**
   - For \(k\ge2\), \(E_{2k}(-1/\tau)=\tau^{2k}E_{2k}(\tau)\), where \(E_{2k}(\tau)=1-\frac{4k}{B_{2k}}\sum_{n\ge1}\sigma_{2k-1}(n)e^{2\pi i n\tau}\).
   - \(E_2(-1/\tau)=\tau^2E_2(\tau)+\frac{6\tau}{\pi i}\), with \(E_2(\tau)=1-24\sum\sigma_1(n)e^{2\pi i n\tau}\).
   - Ramanujan's derivative identity \(q\frac{d}{dq}E_4=(E_2E_4-E_6)/3\).
   - References: T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, 2nd ed., Springer GTM 41, 1990, Chapter 4; D. Zagier, "Elliptic modular forms and their applications", in *The 1-2-3 of Modular Forms*, Springer, 2008, §§2–3; DLMF §27.2 (https://dlmf.nist.gov/27.2).

5. **Mellin inversion and asymptotics by contour shifting.**
   - Standard Mellin inversion for functions of at most polynomial growth at \(0\) and exponential decay at \(\infty\); Stirling's formula and convexity bounds for \(\zeta\) in vertical strips justify the residue expansions and error terms.
   - References: P. Flajolet, X. Gourdon, and P. Sedgewick, "Mellin transforms and asymptotics: Harmonic sums", *Theoretical Computer Science* 144 (1995), 3–58; DLMF §5.11 (Stirling's formula, https://dlmf.nist.gov/5.11) and §25.12 (bounds for zeta, https://dlmf.nist.gov/25.12).

6. **Weyl fractional calculus.**
   - Right-sided Weyl fractional integral \(I^s f(t)=\Gamma(s)^{-1}\int_t^\infty (u-t)^{s-1}f(u)\,du\), fractional derivative powers, and eigenfunction calculus on exponentials.
   - References: A. A. Kilbas, H. M. Srivastava, and J. J. Trujillo, *Theory and Applications of Fractional Differential Equations*, Elsevier, 2006, Chapter 2; I. Podlubny, *Fractional Differential Equations*, Academic Press, 1999, Chapter 1. The specific operator \(I^s\) with eigenfunctions \(e^{-nt}\) and the entire continuation in \(s\) are also proved directly in Theorem 1.1 of the report.

7. **Background q-series/asymptotic context (not used as a black box).**
   - G. E. Andrews, *The Theory of Partitions*, Addison-Wesley, 1976; G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Cambridge University Press, 2004.
   - K. Bringmann, A. Folsom, K. Ono, and L. Rolen, "Harmonic Maass forms and quantum modular forms", *Forum of Mathematics, Pi* 5 (2017), e6, for the general quantum-modular context mentioned in the introduction to Section 5. No theorem from this paper is used in the proofs.

**Separation of status.** Theorems 1.1, 2.1, 3.1, 3.2, 3.4, 4.1, 4.2, 5.1, 5.2; Corollaries 4.3 and 5.3; and Proposition 4.4 are proved in the report from the listed standard inputs. Numerical evaluations in `verify.py` check the stated identities and constants at high precision; they are not used as substitutes for proofs.
