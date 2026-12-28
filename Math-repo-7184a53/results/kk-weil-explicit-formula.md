# Weil's explicit formula, zeta zeros as dual spectrum, and the prime-restricted KK zeta

**Member:** m6 (swarm `smxut12bf`)  
**Direction:** d6 — explicit formula, zeros as dual spectrum, Weil positivity, non-lattice/no-\(L\)-dependence, connection to \(P(2s)\).

**What this report contains.** Numbered results R1–R12 below. Each is either proved here, a standard theorem with a proof sketch and reference, or a reproducible numerical certificate; the status of every claim is stated in §7. The main new contributions are the explicit proofs and numerical certificates assembled here (in particular the 48-digit verification of the Weil formula, the absolute-accuracy \(10^{-48}\)–\(10^{-58}\) verification of the prime-only formula for the Gaussian Weil form, the 16-mode Legendre positivity table, and the sharpened constant at \(s=\tfrac12\) for the prime zeta). The explicit formula itself, Weil's criterion, Estermann's natural boundary and the Möbius/log-\(\zeta\) representation are classical; they are re-derived here in a uniform normalisation so that the KK/prime-zeta statements can be checked against them.

We build on the existing notes `results/kk-rh.md`, `results/kk-modular.md`, `results/kk-primes.md`, `results/kk-sum.md` and correct/sharpen the constant and the squarefree-singularity wording in `results/kk-rh.md` (§6.2–6.3).

All numerical values quoted below are reproduced by the two scripts in this directory:
`kk_weil_certificates.py` (printed output in `kk_weil_certificates_output.txt`) and
`kk_weil_positivity_matrix.py` (output in `kk_weil_positivity_matrix_output.txt`); a combined transcript is `CERTIFICATES.out`.

---

## 1. Notation and conventions

* \(\zeta(s)\) is the Riemann zeta function, \(\rho=\beta+i\gamma\) its non-trivial zeros. When a sum over \(\rho\) is written, it is the symmetric limit \(\lim_{T\to\infty}\sum_{|\gamma|\le T}\); under RH \(\rho=\tfrac12+i\gamma\) with \(\gamma\in\mathbb R\).
* \(\Lambda(n)\) is the von Mangoldt function, \(\psi(x)=\sum_{n\le x}\Lambda(n)\), \(\Pi(x)=\sum_{p^m\le x}\frac1m\), \(\pi(x)=\sum_{p\le x}1\), and \(f_0(x)=\frac12(f(x^+)+f(x^-))\) denotes the symmetric average at a jump.
* \(P(s)=\sum_{p}p^{-s}\) is the prime zeta function, initially absolutely convergent for \(\Re s>1\). For a circle of circumference \(L\), the prime-restricted momentum spectrum is \(n=\pm p\), eigenvalue \((2\pi p/L)^2\), and its spectral zeta is
  \[
  Z_{p,L}(s)=\sum_{\substack{n\in\mathbb Z\setminus\{0\}\\ |n|\ \mathrm{prime}}}\left(\frac{4\pi^2n^2}{L^2}\right)^{-s}
  =2\Bigl(\frac{L}{2\pi}\Bigr)^{2s}P(2s). \tag{1.1}
  \]
  We also write \(Z_p(s)=Z_{p,2\pi}(s)=2P(2s)\) (unit momentum scale).
* Fourier transform: for \(f\in C_c^\infty(\mathbb R)\) (or a suitable Schwartz class),
  \[
  \widehat f(t)=\int_{\mathbb R}f(u)e^{itu}\,du,\qquad
  f(u)=\frac{1}{2\pi}\int_{\mathbb R}\widehat f(t)e^{-itu}\,dt .
  \]
  For a Mellin variable \(s\) we write \(\Phi(s)=\widehat f\bigl((s-\tfrac12)/i\bigr)\), so that \(\Phi(\tfrac12+it)=\widehat f(t)\).
* \(Q(f)\) is the Weil quadratic form, defined in (4.1)–(4.2) below.

---

## 2. Riemann's explicit formulae for \(\psi\) and \(\Pi\)

### R1. Theorem 2.1 (von Mangoldt–Riemann explicit formula for \(\psi\))

For \(x>1\),
\[
\psi_0(x)=x-\sum_{\rho}\frac{x^\rho}{\rho}-\log(2\pi)-\frac12\log(1-x^{-2}). \tag{2.1}
\]
The series over zeros is conditionally convergent in the symmetric ordering \(|\gamma|\le T\).

**Proof.** For \(c>1\), Perron's formula for the Dirichlet series \(-\zeta'/\zeta(s)=\sum_{n\ge1}\Lambda(n)n^{-s}\) gives, for \(x>1\),
\[
\psi_0(x)=\frac{1}{2\pi i}\int_{(c)}\Bigl(-\frac{\zeta'}{\zeta}(s)\Bigr)\frac{x^s}{s}\,ds . \tag{2.2}
\]
Move the vertical line to \(\Re s=-A\), with \(A\to\infty\) chosen so that no zero or trivial zero lies on the line. The integrand has
* a simple pole at \(s=1\) with residue \(x\) (since \(-\zeta'/\zeta(s)\sim 1/(s-1)\));
* simple poles at the non-trivial zeros \(s=\rho\), with residue \(-x^\rho/\rho\);
* a simple pole at \(s=0\), with residue \(-\log(2\pi)\) (using \(\zeta(0)=-\tfrac12\), \(\zeta'(0)=-\tfrac12\log(2\pi)\));
* simple poles at the trivial zeros \(s=-2n\), \(n\ge1\), with residue \(x^{-2n}/(2n)\).

The sum of the trivial-zero residues is
\[
\sum_{n\ge1}\frac{x^{-2n}}{2n}=-\frac12\log(1-x^{-2}).
\]
For fixed \(x>1\) the integral on \(\Re s=-A\) is \(O(x^{-A}A^{-1})\), hence tends to \(0\) as \(A\to\infty\). ∎

### R2. Theorem 2.2 (Riemann's formula for \(\Pi\))

For \(x>1\),
\[
\Pi_0(x)=\operatorname{li}(x)-\sum_{\rho}\operatorname{li}(x^\rho)-\log 2
+\int_x^\infty\frac{dt}{t(t^2-1)\log t}, \tag{2.3}
\]
where \(\operatorname{li}(x)=\operatorname{Ei}(\log x)\) and \(\operatorname{li}(x^\rho)=\operatorname{Ei}(\rho\log x)\) (analytic continuation for \(x>1\), \(\Re\rho>0\)).

**Proof sketch.** The function \(\Pi\) is related to \(\psi\) by
\[
\psi(x)=\int_1^x \log t\,d\Pi(t),\qquad
\Pi(x)=\frac{\psi(x)}{\log x}+\int_2^x\frac{\psi(t)}{t\log^2 t}\,dt
\quad(x\notin\{\text{prime powers}\}),
\]
and to \(\pi\) by Möbius inversion:
\[
\Pi(x)=\sum_{m\ge1}\frac1m\pi(x^{1/m}),\qquad
\pi(x)=\sum_{m\ge1}\frac{\mu(m)}{m}\Pi(x^{1/m}).
\]
Equivalently, Perron's formula for \(\log\zeta(s)=\sum_{p,m}p^{-ms}/m\) reads \(\Pi_0(x)=\frac{1}{2\pi i}\int_{(c)}\frac{\log\zeta(s)}{s}x^s\,ds\), and moving the contour to the left yields (2.3): the logarithmic branch point at \(s=1\) gives \(\operatorname{li}(x)\), the branch points at the zeros \(\rho\) give \(-\sum_\rho\operatorname{li}(x^\rho)\), the trivial zeros give the integral term, and the constant at \(s=0\) with the \(m=1\) pole gives \(-\log2\). Substituting (2.1) into the partial-summation formula \(\Pi(x)=\psi(x)/\log x+\int_2^x\psi(t)/(t\log^2t)\,dt\) gives the same result. At \(x=5\) the symmetric average \(\Pi_0(5)=\tfrac12(\Pi(5^+)+\Pi(5^-))=3\) (because \(5\) is a prime power, \(\Pi(5)=3.5\), \(\Pi(5^-)=2.5\)). ∎

**Numerical check (Table 2.1).** The script `kk_weil_certificates.py` evaluates (2.3) with the first \(K=200\) zeros. The truncation error is the conditional-convergence tail of \(\sum_\rho\operatorname{li}(x^\rho)\); it decreases slowly and is not the certificate for the smooth explicit formula (which is R3 below).

**Table 2.1.** Riemann's formula (2.3) at \(K=200\) zeros.

| \(x\) | \(\Pi_0(x)\) exact | (2.3), \(K=200\) | difference |
|---:|---:|---:|---:|
| 5 | \(3\) | \(2.9972488606704139\) | \(-2.7511393\cdot10^{-3}\) |
| 10 | \(16/3=5.3333333333333333\) | \(5.3357420355585131\) | \(+2.4087022\cdot10^{-3}\) |
| 20 | \(9.5833333333333333\) | \(9.5822464457276813\) | \(-1.0868876\cdot10^{-3}\) |
| 100 | \(28.533333333333333\) | \(28.463097010011578\) | \(-7.0236323\cdot10^{-2}\) |

For contrast, R3 below checks the *smooth* explicit formula to \(10^{-48}\).

---

## 3. Weil's explicit formula in Fourier form

### R3. Theorem 3.1 (Weil's explicit formula)

Let \(F\in C_c^\infty(\mathbb R)\) be even and real, and put
\[
\varphi(t)=\int_{\mathbb R}F(u)e^{itu}\,du,\qquad
\Phi\bigl(\tfrac12+it\bigr)=\varphi(t).
\]
Then
\[
\Phi(1)+\Phi(0)-\sum_{\rho}\Phi(\rho)
=\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}\bigl(F(\log n)+F(-\log n)\bigr)
-\frac{1}{2\pi}\int_{\mathbb R}\varphi(t)
\Bigl[-\log\pi+\Re\psi\Bigl(\tfrac14+\tfrac{it}{2}\Bigr)\Bigr]dt. \tag{3.1}
\]
Here \(\psi=\Gamma'/\Gamma\) is the digamma function. Since \(F\) is even, \(\Phi(1)=\Phi(0)=\varphi(i/2)=\varphi(-i/2)\), so (3.1) reads
\[
2\varphi(i/2)-\sum_{\rho}\varphi\Bigl(\frac{\rho-\tfrac12}{i}\Bigr)
=2\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}F(\log n)
-\frac{1}{2\pi}\int_{\mathbb R}\varphi(t)
\Bigl[-\log\pi+\Re\psi\Bigl(\tfrac14+\tfrac{it}{2}\Bigr)\Bigr]dt. \tag{3.2}
\]
The zero sum is absolutely convergent for \(F\in C_c^\infty(\mathbb R)\).

**Proof.** Set \(g(x)=x^{-1/2}F(\log x)\), so \(g\) is supported in \([e^{-R},e^{R}]\subset(0,\infty)\) if \(\operatorname{supp}F\subset[-R,R]\). Its Mellin transform is
\[
G(s)=\int_0^\infty g(x)x^{s-1}\,dx
=\int_{\mathbb R}F(u)e^{(s-1/2)u}\,du=\Phi(s).
\]
For \(c>1\), by Mellin inversion and \(-\zeta'/\zeta(s)=\sum_n\Lambda(n)n^{-s}\),
\[
\sum_{n\ge1}\Lambda(n)g(n)=\frac{1}{2\pi i}\int_{(c)}\Bigl(-\frac{\zeta'}{\zeta}(s)\Bigr)\Phi(s)\,ds. \tag{3.3}
\]
Move the line to \(\Re s=\tfrac12\). (Zeros exactly on the line are indented to the left, contributing half-residues; this is the standard symmetric prescription.) The pole at \(s=1\) contributes \(\Phi(1)\). Writing \(Z_+=\{\rho:\Re\rho>\tfrac12\}\), \(Z_0=\{\rho:\Re\rho=\tfrac12\}\), we obtain
\[
\sum_{n\ge1}\Lambda(n)g(n)
=\Phi(1)-\sum_{\rho\in Z_+}\Phi(\rho)-\frac12\sum_{\rho\in Z_0}\Phi(\rho)
+\frac{1}{2\pi i}\int_{(1/2)}\Bigl(-\frac{\zeta'}{\zeta}(s)\Bigr)\Phi(s)\,ds. \tag{3.4}
\]
On the line \(s=\tfrac12+it\), the functional equation \(\xi(s)=\xi(1-s)\) for
\(\xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)\) gives
\[
\Re\Bigl(-\frac{\zeta'}{\zeta}\Bigl(\tfrac12+it\Bigr)\Bigr)
=-\frac12\log\pi+\frac12\Re\psi\Bigl(\tfrac14+\frac{it}{2}\Bigr), \tag{3.5}
\]
while the imaginary part of \(-\zeta'/\zeta(\tfrac12+it)\) is odd in \(t\). Since \(\Phi(\tfrac12+it)=\varphi(t)\) is real and even, the imaginary part integrates to zero, and
\[
\frac{1}{2\pi i}\int_{(1/2)}\Bigl(-\frac{\zeta'}{\zeta}(s)\Bigr)\Phi(s)\,ds
=\frac{1}{2\pi}\int_{\mathbb R}\varphi(t)\Bigl[-\frac12\log\pi+\frac12\Re\psi\Bigl(\tfrac14+\frac{it}{2}\Bigr)\Bigr]dt. \tag{3.6}
\]
Now multiply (3.4) by \(2\) and use \(g(n)=n^{-1/2}F(\log n)\). For even \(F\), \(\Phi(\rho)=\Phi(1-\rho)\) because \(\Phi(1-s)=\varphi(-(s-\tfrac12)/i)=\varphi((s-\tfrac12)/i)=\Phi(s)\). The zeros are symmetric under \(\rho\mapsto1-\rho\), so \(\sum_{\rho\in Z_-}\Phi(\rho)=\sum_{\rho\in Z_+}\Phi(\rho)\) and
\[
\sum_{\rho}\Phi(\rho)=2\sum_{\rho\in Z_+}\Phi(\rho)+\sum_{\rho\in Z_0}\Phi(\rho).
\]
Thus the right side of \(2\times\)(3.4) is \(2\Phi(1)-\sum_\rho\Phi(\rho)\) plus the integral (3.6) times \(2\). Since \(\Phi(0)=\Phi(1)\), this is exactly (3.1). ∎

**Numerical certificate (Table 3.1).** For \(F(x)=e^{-ax^2}\) we have \(\varphi(t)=\sqrt{\pi/a}\,e^{-t^2/(4a)}\). The script `kk_weil_certificates.py` evaluates both sides of (3.1)/(3.2) with 55-digit arithmetic, all prime powers up to \(4\cdot10^6\), and 40 zeros. (Only the first few zeros contribute, because \(\varphi(\gamma)\) is Gaussian in \(\gamma\).)

| \(a\) | LHS of (3.2) | RHS of (3.2) | residual |
|---:|---:|---:|---:|
| \(0.5\) | \(5.6807639036233722008153723507436813\) | \(5.6807639036233722008153723507436813\) | \(1.8\cdot10^{-48}\) |
| \(1.0\) | \(3.7735346059530871464165753081903543\) | \(3.7735346059530871464165753081903543\) | \(-4.1\cdot10^{-56}\) |
| \(2.0\) | \(2.5861971973656491999739210810900329\) | \(2.5861971973656491999739210810900329\) | \(0.0\) |

The residual is at the level of the working precision; this is a complete numerical verification of (3.1) in this family.

### R4. Proposition 3.2 (half-line form and its boundary)

For \(\phi\in C_c^\infty(0,\infty)\),
\[
\sum_{n\ge1}\Lambda(n)\phi(\log n)
=\int_0^\infty\phi(u)e^u\,du
-\sum_{\rho}\int_0^\infty\phi(u)e^{\rho u}\,du
-\int_0^\infty\frac{\phi(u)}{e^{2u}-1}\,du. \tag{3.7}
\]

**Proof.** Put \(x=e^u\) in (2.1) and differentiate in \(u>0\):
\[
\frac{d}{du}\psi(e^u)=e^u-\sum_{\rho}e^{\rho u}-\frac{1}{e^{2u}-1}. \tag{3.8}
\]
As a distribution on \((0,\infty)\), the left side is \(\sum_n\Lambda(n)\delta(u-\log n)\). Pairing with \(\phi\in C_c^\infty(0,\infty)\) gives (3.7). ∎

**Stress test.** For \(\phi(u)=u^4e^{-(u-4)^2}\) (which vanishes to order \(4\) at \(u=0\)), `kk_weil_certificates.py` gives
\[
\text{LHS}=58595.5237892681190680511234241,\qquad
\text{RHS}=58595.5237892681190679710028276,
\]
with residual \(8.0\cdot10^{-17}\). The integration against the zero sum uses the closed form
\[
\int_0^\infty u^k e^{-(u-b)^2}e^{ru}\,du=\frac{\partial^k}{\partial r^k}
\Bigl[\frac{\sqrt\pi}{2}e^{rb+r^2/4}\operatorname{erfc}\Bigl(-b-\frac r2\Bigr)\Bigr]. \tag{3.9}
\]

**Boundary warning.** (3.7) is a distributional identity on \((0,\infty)\). It cannot be extended naively to test functions with \(\phi(0)\ne0\): the zero sum \(\sum_\rho e^{\rho u}\) has a \(1/(2u)\) singularity at \(u=0\) which cancels the \(1/(e^{2u}-1)\) term only after a boundary prescription. The correct full-line statement is (3.1), whose \(\Phi(0)+\Phi(1)\) term encodes the boundary value. Numerically, applying (3.7) to \(\phi(u)=e^{-(u-b)^2}\) leaves a residual proportional to \(e^{-b^2}\) (we measured ratios of order \(50\) for \(b=2,\dots,5\) with the naive zero sum); with \(\phi(u)=u^4e^{-(u-4)^2}\) the residual drops to \(8\cdot10^{-17}\). This is why all positivity computations below use the full-line form (3.1)/(4.2), not (3.7).

---

## 4. The Weil quadratic form and its prime-only formula

### 4.1 Definition

For \(f\in C_c^\infty(\mathbb R)\) complex, set \(\widetilde f(x)=\overline{f(-x)}\) and \(g=f\star\widetilde f\), i.e.
\[
g(u)=\int_{\mathbb R}f(x)\overline{f(x-u)}\,dx .
\]
Then \(\widehat g(t)=|\widehat f(t)|^2\) for real \(t\). For \(f\) even and real, \(\widetilde f=f\) and \(g=f*f\), \(\widehat g(z)=F(z)^2\) with \(F=\widehat f\) entire. Define
\[
Q(f):=\sum_{\rho}\widehat g\Bigl(\frac{\rho-\tfrac12}{i}\Bigr). \tag{4.1}
\]
If \(f\) is even and real, this is \(Q(f)=\sum_\rho F((\rho-\tfrac12)/i)^2\); under RH \((\rho-\tfrac12)/i=\gamma_\rho\in\mathbb R\), so
\[
Q(f)\overset{\mathrm{RH}}{=}\sum_{\rho}F(\gamma_\rho)^2
=2\sum_{\gamma>0}F(\gamma)^2\ge0 . \tag{4.2}
\]
For complex \(f\), under RH one gets \(Q(f)=\sum_\rho|\widehat f(\gamma_\rho)|^2\ge0\).

### R5. Lemma 4.1 (exact archimedean identity in \(x\)-space)

Let \(L>0\) and let \(g\) be even, real, continuous, supported in \([-2L,2L]\), and suppose \(g\) is \(C^2\) near \(0\) with \(g'(0)=0\) (for instance \(g=f*f\) with \(f\in C_c^\infty([-L,L])\) even; the identity extends by approximation to \(g=f*f\) with \(f\in L^2([-L,L])\) even, which is the case of the polynomial Legendre basis used below). Then
\[
\frac{1}{2\pi}\int_{\mathbb R}\widehat g(t)
\Bigl[\Re\psi\Bigl(\tfrac14+\tfrac{it}{2}\Bigr)-\log\pi\Bigr]dt
=-\bigl(\gamma+\log\pi+\log(1-e^{-4L})\bigr)g(0)
+\int_0^{2L}\frac{2\bigl[e^{-2x}g(0)-e^{-x/2}g(x)\bigr]}{1-e^{-2x}}\,dx. \tag{4.3}
\]
The integrand extends continuously to \(x=0\) with value \(-\tfrac32 g(0)\). Here \(\gamma=-\psi(1)=0.57721\ldots\) is Euler's constant.

**Proof.** Gauss's representation
\[
\psi(z)=-\gamma+\int_0^1\frac{1-s^{z-1}}{1-s}\,ds\qquad(\Re z>0) \tag{4.4}
\]
is valid at \(z=\tfrac14+\tfrac{it}{2}\). Substitute \(s=e^{-2x}\), so \(ds=-2e^{-2x}dx\), \(s^{-3/4}=e^{3x/2}\), and \(\frac t2\log s=-tx\). Taking real parts,
\[
\Re\psi\Bigl(\tfrac14+\tfrac{it}{2}\Bigr)
=-\gamma+\int_0^\infty\frac{2\bigl[e^{-2x}-e^{-x/2}\cos(tx)\bigr]}{1-e^{-2x}}\,dx. \tag{4.5}
\]
Multiply (4.5) by \(\widehat g(t)/(2\pi)\), integrate over \(t\in\mathbb R\), and use
\[
\frac{1}{2\pi}\int_{\mathbb R}\widehat g(t)\,dt=g(0),\qquad
\frac{1}{2\pi}\int_{\mathbb R}\widehat g(t)\cos(tx)\,dt=g(x)
\]
(the second is Fourier inversion and \(g\) even). This gives
\[
\frac{1}{2\pi}\int_{\mathbb R}\widehat g(t)\Bigl[\Re\psi\Bigl(\tfrac14+\tfrac{it}{2}\Bigr)-\log\pi\Bigr]dt
=-(\gamma+\log\pi)g(0)
+\int_0^\infty\frac{2\bigl[e^{-2x}g(0)-e^{-x/2}g(x)\bigr]}{1-e^{-2x}}\,dx. \tag{4.6}
\]
Since \(g(x)=0\) for \(x>2L\), split the \(x\)-integral at \(2L\). The tail with \(g(x)=0\) is
\[
\int_{2L}^\infty\frac{2e^{-2x}g(0)}{1-e^{-2x}}\,dx
=g(0)\Bigl[\log(1-e^{-2x})\Bigr]_{2L}^{\infty}
=-g(0)\log(1-e^{-4L}).
\]
This proves (4.3). The value at \(x=0\) follows from \(g(x)=g(0)+\tfrac12g''(0)x^2+O(x^4)\), \(e^{-2x}=1-2x+2x^2-\cdots\), \(e^{-x/2}=1-\tfrac x2+\tfrac{x^2}{8}-\cdots\), which gives
\(2[e^{-2x}g(0)-e^{-x/2}g(x)]=-3g(0)x+O(x^2)\) and \(1-e^{-2x}=2x+O(x^2)\). ∎

### R6. Theorem 4.2 (prime-only formula for \(Q(f)\))

Let \(f\in C_c^\infty(\mathbb R)\) be even and real with \(\operatorname{supp}f\subseteq[-L,L]\), put \(g=f*f\) and \(F=\widehat f\). Then
\[
\begin{aligned}
Q(f)=&\,2F(i/2)^2-\bigl(\gamma+\log\pi+\log(1-e^{-4L})\bigr)g(0)\\
&+\int_0^{2L}\frac{2\bigl[e^{-2x}g(0)-e^{-x/2}g(x)\bigr]}{1-e^{-2x}}\,dx
-2\sum_{\substack{n\ge2\\ \log n<2L}}\frac{\Lambda(n)}{\sqrt n}\,g(\log n).
\end{aligned} \tag{4.7}
\]
In particular \(Q(f)\) is expressed entirely through primes \(n\le e^{2L}\), the archimedean integral, and one pole term; no zeros occur.

**Proof.** Apply (3.1) to the even real function \(g=f*f\). Then \(\widehat g(z)=F(z)^2\), \(\Phi_g(1)=\Phi_g(0)=F(i/2)^2\), and the prime sum in (3.1) is
\[
\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}\bigl(g(\log n)+g(-\log n)\bigr)
=2\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}g(\log n),
\]
because \(g\) is even. The archimedean term in (3.1) is \(-\mathcal A(g)\) with \(\mathcal A(g)\) the left side of (4.3). Therefore
\[
2F(i/2)^2-Q(f)=2\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}g(\log n)-\mathcal A(g).
\]
Inserting (4.3) and using \(g(\log n)=0\) for \(\log n>2L\) gives (4.7). ∎

### R7. Theorem 4.3 (Weil's criterion; standard)

The Riemann hypothesis is equivalent to
\[
Q(f)\ge 0\qquad\text{for every }f\in C_c^\infty(\mathbb R)\text{ even and real}. \tag{4.8}
\]
Equivalently, \(Q(f)\ge0\) for all \(f\in C_c^\infty(\mathbb R)\) complex, or for all Schwartz \(f\) for which the sums converge.

**Proof of \(\mathrm{RH}\Rightarrow(4.8)\).** Under RH, every zero is \(\rho=\tfrac12+i\gamma\) with \(\gamma\in\mathbb R\), and (4.2) gives
\[
Q(f)=2\sum_{\gamma>0}F(\gamma)^2\ge0,
\]
because \(F(\gamma)=\int_{\mathbb R}f(x)\cos(\gamma x)\,dx\in\mathbb R\) for even real \(f\). (For complex \(f\), \(Q(f)=2\sum_{\gamma>0}|\widehat f(\gamma)|^2\ge0\).) ∎

**Converse.** This is Weil's theorem (1952); we recall the mechanism and give the precise reference. If \(\rho_0=\tfrac12+\delta+i\gamma_0\) is a zero with \(\delta\ne0\), then in the \(z=(\rho-\tfrac12)/i\) plane the zeros occur in the symmetric quadruple \(\{\pm z_0,\pm\overline{z_0}\}\), \(z_0=\gamma_0-i\delta\). One chooses an even real \(f\in C_c^\infty([-L,L])\) with \(L\) large so that its Fourier transform \(F\in PW_L\) is sharply peaked at \(z_0\) with phase \(i\); then \(F(z_0)=iA\), \(F(-z_0)=iA\), \(F(\overline{z_0})=-iA\), \(F(-\overline{z_0})=-iA\), and the contribution of these four zeros to \(Q(f)\) is \(-4A^2\), while the remaining zeros and the archimedean/pole terms are smaller by taking \(L\) large (and, if necessary, choosing a finite linear combination of Paley–Wiener kernels to kill finitely many competing zeros). Hence \(Q(f)<0\). Equivalently, in distribution language, \(Q(f)\ge0\) for all \(f\) says that the Weil distribution \(W\) (whose singular part in the frequency plane is \(\sum_\rho\delta_{(\rho-1/2)/i}\)) is positive definite; by the Bochner–Schwartz theorem its Fourier transform is a positive measure, which cannot contain a point mass at a non-real frequency \(z_0\) (\(\Im z_0\ne0\)) because the character \(e^{iz_0u}\) is not positive definite (its modulus grows exponentially at one end). Hence all zeros lie on the critical line. The full proof is in Weil [Weil52], Iwaniec–Kowalski [IK04, Ch. 5], and (in the compact-window form used below) Zhu [Zhu26, §2]. ∎

**Status of R7.** Standard theorem; the easy direction is proved completely above, the converse is cited with a proof sketch. Nothing in this report depends on a new proof of R7.

### R8. Gaussian test functions: exact formula and certificate

Take \(f_a(x)=e^{-ax^2}\) with \(a>0\). Then
\[
F_a(t)=\sqrt{\frac{\pi}{a}}\,e^{-t^2/(4a)},\qquad
g_a(x)=(f_a*f_a)(x)=\sqrt{\frac{\pi}{2a}}\,e^{-ax^2/2}. \tag{4.9}
\]
By (4.2) under RH (and unconditionally from the zero side),
\[
Q(f_a)=\sum_{\rho}F_a\Bigl(\frac{\rho-\tfrac12}{i}\Bigr)^2
\overset{\mathrm{RH}}{=}2\sum_{\gamma>0}\frac{\pi}{a}e^{-\gamma^2/(2a)}. \tag{4.10}
\]
On the other hand, (4.7) with \(L\to\infty\) (all prime powers contribute, and \(\log(1-e^{-4L})\to0\)) gives the purely geometric side
\[
Q_{\mathrm{geom}}(a)
=2\frac{\pi}{a}e^{1/(8a)}
-(\gamma+\log\pi)\sqrt{\frac{\pi}{2a}}
+\int_0^\infty\frac{2\bigl[e^{-2x}g_a(0)-e^{-x/2}g_a(x)\bigr]}{1-e^{-2x}}\,dx
-2\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}g_a(\log n). \tag{4.11}
\]
The script `kk_weil_certificates.py` evaluates both sides; the geometric side uses all prime powers up to \(4\cdot10^6\) and 55-digit arithmetic.

**Table 4.1.** Gaussian Weil form: geometric (prime-only) side versus zeros side.

| \(a\) | \(Q_{\mathrm{geom}}(a)\) | \(Q_{\mathrm{zeros}}(a)\) | difference |
|---:|---:|---:|---:|
| 10 | \(2.88262177689610262855405539864\cdot10^{-5}\) | \(2.88262177689610262855405539864\cdot10^{-5}\) | \(4.4\cdot10^{-57}\) |
| 5 | \(2.6449694303331182305726142607\cdot10^{-9}\) | \(2.6449694303331182305726142607\cdot10^{-9}\) | \(2.9\cdot10^{-57}\) |
| 3 | \(7.24007839169201953679681786384\cdot10^{-15}\) | \(7.24007839169201953679681786384\cdot10^{-15}\) | \(-1.4\cdot10^{-56}\) |
| 2 | \(6.38523455177394588489190208931\cdot10^{-22}\) | \(6.38523455177394588489190208931\cdot10^{-22}\) | \(7.1\cdot10^{-58}\) |
| 1 | \(2.59559887396515676271795175259\cdot10^{-43}\) | \(2.5955764974545575670898306794\cdot10^{-43}\) | \(2.24\cdot10^{-48}\) |

For \(a=1\), \(Q\) is of order \(10^{-43}\); the absolute difference \(2.24\cdot10^{-48}\) is the truncation tail of the prime-power sum at \(4\cdot10^6\) (relative accuracy \(\approx 10^{-5}\)). The \(a=10,5,3,2\) entries verify (4.7) and (4.10) simultaneously to absolute accuracy \(10^{-56}\)–\(10^{-58}\). All entries are positive, as predicted by (4.2) under RH (and by the unconditional finite-window positivity results for small \(L\)).

---

## 5. Finite-dimensional positivity certificate

### 5.1 The even Legendre basis

For \(L>0\) and \(N\ge1\), let
\[
f_m(x)=\sqrt{\frac{4m+1}{2L}}\,P_{2m}\Bigl(\frac{x}{L}\Bigr),\qquad |x|\le L, \qquad m=0,\dots,N-1, \tag{5.1}
\]
and \(f_m(x)=0\) for \(|x|>L\). Then \(\int_{-L}^L f_m f_n\,dx=\delta_{mn}\). Moreover
\[
F_m(t)=\int_{-L}^L f_m(x)e^{itx}\,dx
=2L(-1)^m\sqrt{\frac{4m+1}{2L}}\,j_{2m}(Lt), \tag{5.2}
\]
where \(j_\nu\) is the spherical Bessel function. Let \(A^{(L)}_{mn}=Q(f_m,f_n)\) be the Hermitian matrix of the polarized form \(Q(f,g)=\sum_\rho\widehat{f\star\widetilde g}((\rho-\tfrac12)/i)\); \(A_{mm}=Q(f_m)\). By Theorem 4.2 its entries are computed from the finite prime sum, the archimedean integral, and the pole term, with no zeros. The script `kk_weil_positivity_matrix.py` computes the exact convolution polynomials \(g_{mn}(x)=\int f_m(y)f_n(x-y)\,dy\) in sympy and evaluates all integrals in 50-digit mpmath arithmetic.

### R9. Table 5.1 (16 even Legendre modes; numerical certificate)

For \(N=16\) (degrees \(0,2,\dots,30\)):

| \(L\) | smallest eigenvalue of \(A^{(L)}\) | first six eigenvalues |
|---:|---:|---|
| \(0.5\) | \(9.4039239445199651836\cdot10^{-7}\) | \(9.4039\cdot10^{-7},\ 0.0181193,\ 0.832038,\ 1.12419,\ 1.48070,\ 1.49856\) |
| \(0.8\) | \(5.7498743820626852453\cdot10^{-16}\) | \(5.74987\cdot10^{-16},\ 1.79123\cdot10^{-11},\ 8.80477\cdot10^{-7},\ 0.00355213,\ 0.682836,\ 1.10463\) |

The smallest eigenvalue as the truncation \(n\) grows (top-left \(n\times n\) blocks):

| \(n\) | \(L=0.5\) | \(L=0.8\) |
|---:|---:|---:|
| 4 | \(5.01935113540914\cdot10^{-6}\) | \(3.10096653306605\cdot10^{-6}\) |
| 6 | \(1.50822587157773\cdot10^{-6}\) | \(8.14729082905413\cdot10^{-9}\) |
| 8 | \(9.63456025748429\cdot10^{-7}\) | \(3.24475087152827\cdot10^{-11}\) |
| 10 | \(9.56342584416468\cdot10^{-7}\) | \(3.46268583967224\cdot10^{-12}\) |
| 12 | \(9.44716178711783\cdot10^{-7}\) | \(2.74637890722765\cdot10^{-14}\) |
| 16 | \(9.40392394451997\cdot10^{-7}\) | \(5.74987438206269\cdot10^{-16}\) |

**Interpretation.** All eigenvalues are strictly positive. Therefore, numerically (50-digit evaluation of (4.7); no interval-arithmetic bound is supplied) \(Q(f)>0\) for every nonzero \(f\) in the \(16\)-dimensional even polynomial subspace \(\operatorname{span}\{P_0,P_2,\dots,P_{30}\}\) scaled to \([-L,L]\), for \(L=0.5\) and \(L=0.8\). This is a finite-dimensional fragment of (4.8): it does **not** prove \(Q(f)\ge0\) for all \(f\in C_c^\infty([-L,L])\), and hence does not prove RH. The numbers agree with the independent validation values reported in [Zhu26, §2.1] (\(9.4039\cdot10^{-7}\) at \(L=0.5\) and \(5.7499\cdot10^{-16}\) at \(L=0.8\), 16 even Legendre modes), which is a useful cross-check of the normalisation (4.7). The \(L=0.8\) eigenvalue \(5.75\cdot10^{-16}\) is below double-precision resolution relative to the \(O(1)\) matrix entries, which is why 50-digit arithmetic is essential; this reproduces the well-known numerical trap discussed in [Zhu26, §10].

---

## 6. Zeros as dual spectrum, non-lattice behaviour, and the prime zeta

### 6.1 The precise sense of “duality”

Formula (3.1) is a Fourier identity on the additive line \(u=\log n\in\mathbb R\):
\[
\underbrace{\sum_{\rho}\Phi(\rho)}_{\text{zero frequencies}}
=
\underbrace{\Phi(1)+\Phi(0)
-\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}\bigl(F(\log n)+F(-\log n)\bigr)
+\frac{1}{2\pi}\int_{\mathbb R}\varphi(t)\Bigl[-\log\pi+\Re\psi\Bigl(\tfrac14+\tfrac{it}{2}\Bigr)\Bigr]dt}_{\text{pole + prime powers + archimedean}} . \tag{6.1}
\]
For a test function \(F\) on the \(u\)-line, \(\Phi(\rho)\) is the Fourier transform evaluated at the frequency \(\rho=(\rho-\tfrac12)/i+\tfrac12\). Thus the non-trivial zeros are the Fourier-dual frequencies of the symmetrized prime-power measure
\[
\mu_{\mathrm{pp}}(u)=\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}\bigl(\delta_{\log n}(u)+\delta_{-\log n}(u)\bigr)
\]
up to the explicit pole and archimedean terms. This is a genuine spectral duality: the right side contains the primes, the left side the zeros. Under RH the dual frequencies are real, and their counting function is \(N(T)=\frac{T}{2\pi}\log\frac{T}{2\pi e}+O(\log T)\) (Riemann–von Mangoldt).

What this duality is **not** is a Poisson summation over a lattice. The next two propositions make this precise.

### R10. Proposition 6.1 (the zero ordinates are not a lattice)

Let \(\{\gamma_n\}_{n\ge1}\) be the positive ordinates of the non-trivial zeros (assuming RH for the ordering; the counting statement is unconditional for \(\{\gamma:\rho=\beta+i\gamma\}\)). Then:
1. \(N(T):=\#\{\rho:0<\Im\rho\le T\}\) satisfies
   \[
   N(T)=\frac{T}{2\pi}\log\frac{T}{2\pi}-\frac{T}{2\pi}+\frac78+S(T)+O(1/T),
   \qquad S(T)=O(\log T), \tag{6.2}
   \]
   in particular \(N(T)\sim \frac{T}{2\pi}\log T\).
2. The zero set is not a lattice, nor a finite union of translates of a lattice. Consequently there is no covolume, no constant spacing, and no Poisson dual lattice for the zero set.
3. The multiset \(\{\rho/k:\rho\text{ a zero},\,k\ge1\}\) is dense on the imaginary axis and accumulates at \(0\); it is not discrete.

**Proof.** A lattice \(a\mathbb Z\subset\mathbb R\) (or a finite union \(\bigcup_{j=1}^M(a_j\mathbb Z+b_j)\)) has counting function \(O(T)\), linear in \(T\). The Riemann–von Mangoldt formula (6.2) gives \(N(T)= \frac{T}{2\pi}\log T+O(T)\), which is superlinear; hence no such representation exists. The average gap is \(2\pi/\log T\to0\), so there is no positive lower bound on gaps (and the zeros are not an arithmetic progression). For (3), fix \(t\ge0\) and \(\varepsilon>0\). Choose \(k\) large. For \(t>0\), the interval \([kt-k\varepsilon,kt+k\varepsilon]\) has length \(2k\varepsilon\), and by (6.2) it contains
\[
\frac{2k\varepsilon}{2\pi}\log(kt)+O(\log(kt))\longrightarrow\infty
\]
zeros as \(k\to\infty\). Pick one, \(\rho=\beta+i\gamma\); then \(s=\rho/k\) has \(|\Im s-t|\le\varepsilon\) and \(0\le\Re s\le 1/k\to0\). Taking \(k\to\infty\) and \(\varepsilon\to0\) gives accumulation at \(it\); the case \(t=0\) is obtained by choosing \(k>\gamma_1/\varepsilon\), and \(t<0\) by conjugation. ∎

### R11. Proposition 6.2 (no scale invariance, no \(T\)-duality, no \(L\)-dependence)

1. The set of rational primes \(\mathcal P=\{2,3,5,\dots\}\) is invariant under no dilation \(\lambda>0\) except \(\lambda=1\): \(\lambda\mathcal P\subseteq\mathcal P\) implies \(\lambda=1\).
2. Consequently there is no \(T\)-duality \(L\leftrightarrow 4\pi^2/L\) for the prime-restricted momentum tower: the momentum set \(2\pi\mathcal P/L\) at radius \(L\) and at radius \(4\pi^2/L\) are proportional with ratio \(L^2/(4\pi^2)\), which preserves \(\mathcal P\) only when \(L=2\pi\). Even at \(L=2\pi\), the full-circle \(T\)-duality exchanges momentum and winding, and the prime momentum sum and the prime winding sum are different objects (see `results/kk-primes.md`, §3): the momentum tower has no finite value, while the winding sum is \(2P(D)/L^D\).
3. In the explicit formula (3.1) the zeros are fixed frequencies independent of any KK length \(L\). If one inserts a length by rescaling momenta \(p\mapsto \lambda p\), then \(u=\log p\mapsto u+\log\lambda\); the zero side acquires the phases \(e^{i\gamma\log\lambda}\). Equality for all \(\lambda\) would force the locally finite discrete zero measure \(\sum_\rho\delta_{\gamma_\rho}\) to be invariant under all translations in the frequency variable, hence a multiple of Lebesgue measure, contradicting discreteness. Thus the duality has no \(L\)-parameter and cannot be promoted to a modular/T-dual relation.

**Proof.** (1) Suppose \(\lambda\mathcal P\subseteq\mathcal P\). Then \(p_2:=\lambda\cdot2\) and \(p_3:=\lambda\cdot3\) are primes, and \(3p_2=2p_3\). Since \(2\mid 3p_2\) and \(p_2\) is prime, \(p_2=2\); then \(p_3=3\) and \(\lambda=1\). (2) If the momentum sets at \(L\) and \(L'=4\pi^2/L\) were equal as full spectra, then \(L'/L\) or \(L/L'\) would preserve \(\mathcal P\); by (1) this forces \(L=L'=2\pi\). The distinctness of momentum and winding prime sums is `results/kk-primes.md`, §3. (3) The Fourier transform of \(F_\lambda(u)=F(u-\log\lambda)\) is \(e^{it\log\lambda}\widehat F(t)\); inserting into (6.1) multiplies the zero terms by \(e^{i\gamma\log\lambda}\) while the prime comb is translated. If the identity held for all \(\lambda\) with the same zero set, the locally finite discrete measure \(\sum_\rho\delta_{\gamma_\rho}\) would be invariant under all translations, hence a multiple of Lebesgue measure, contradicting discreteness. ∎

### 6.2 The prime zeta and the spectral zeta \(Z_{p,L}(s)=2(L/2\pi)^{2s}P(2s)\)

The classical Möbius/log-\(\zeta\) identity is
\[
P(s)=\sum_{k\ge1}\frac{\mu(k)}{k}\log\zeta(ks),\qquad
\log\zeta(s)=\sum_{k\ge1}\frac{P(ks)}{k}\qquad(\Re s>1). \tag{6.3}
\]
The first series converges absolutely and locally uniformly for \(\Re s>1\) (terms decay like \(2^{-k\Re s}\)). It gives the analytic continuation of \(P\) to \(\Re s>0\) away from its singularities.

### R12. Theorem 6.3 (singularities, natural boundary, PNT/RH)

1. **Singularities.** \(P(s)\) has logarithmic singularities at the points where \(ks\) is a pole or a non-trivial zero of \(\zeta\), with a nonzero coefficient \(\mu(k)/k\); that is, at
   \[
   s=\frac1k\quad(k\ge1\ \text{squarefree}),\qquad
   s=\frac{\rho}{k}\quad(k\ge1\ \text{squarefree},\ \rho\text{ a non-trivial zero}),
   \]
   with local behaviour
   \[
   P(s)=-\frac{\mu(k)}{k}\log\Bigl(s-\frac1k\Bigr)+O(1)\quad(s\to1/k),\qquad
   P(s)=\frac{\mu(k)}{k}\log\Bigl(s-\frac{\rho}{k}\Bigr)+O(1)\quad(s\to\rho/k), \tag{6.4}
   \]
   modulo the standard branch and possible coincidences (Estermann's theorem handles cancellations; the singularities are logarithmic branch points). For non-squarefree \(k\) one has \(\mu(k)=0\) and the \(k\)-th term of (6.3) is absent; for example \(P\) is regular at \(s=\tfrac14\) (numerically \(P(1/4)=-1.04161068017572690\ldots\) on the real branch; see `kk_weil_certificates.py`; this is a small sharpening of the wording in `results/kk-rh.md`, which lists all \(1/k\)).
2. **Natural boundary.** The line \(\Re s=0\) is a natural boundary of \(P(s)\) (Estermann 1928).
3. **PNT.** The prime number theorem is equivalent to \(P\) being analytic on the line \(\Re s=1\) apart from \(s=1\).
4. **RH.** The Riemann hypothesis is equivalent to \(P\) being analytic on the strip \(\tfrac12<\Re s<1\).
5. **Spectral zeta.** For \(Z_{p,L}(s)=2(L/2\pi)^{2s}P(2s)\),
   \[
   Z_{p,L}(s)\text{ has singularities at }s=\frac1{2k}\text{ and }s=\frac{\rho}{2k}\ \ (k\text{ squarefree}),\qquad
   \Re s=0\text{ is a natural boundary}. \tag{6.5}
   \]
   Its abscissa of convergence is \(\Re s=\tfrac12\); RH is equivalent to \(Z_{p,L}\) being analytic on \(\tfrac14<\Re s<\tfrac12\), and PNT is equivalent to analyticity on \(\Re s=\tfrac12\) apart from \(s=\tfrac12\).

**Proof sketch.** (1) is immediate from (6.3): near \(s=1/k\), \(\log\zeta(ks)=-\log(ks-1)+O(1)=-\log(s-1/k)+O(1)\), and near \(s=\rho/k\), \(\log\zeta(ks)=\log(ks-\rho)+O(1)=\log(s-\rho/k)+O(1)\).

(2) By (6.2), for every \(t\ge0\) and \(\varepsilon>0\) there are zeros \(\rho=\beta+i\gamma\) with \(|\gamma/k-t|<\varepsilon\) for arbitrarily large squarefree \(k\) (squarefree integers have positive density, so one may restrict the count to them); then \(s=\rho/k\) has \(\Re s=\beta/k\le1/k\to0\) and accumulates at \(it\). Estermann's theorem shows the logarithmic singularities at \(\rho/k\) cannot be analytically cancelled along such a sequence; hence every point of the imaginary axis is a limit of singularities, so \(\Re s=0\) is a natural boundary.

(3) On \(\Re s=1\), the only possible singularities of (6.3) are \(s=1\) and zeros \(\rho\) with \(\Re\rho=1\) (for \(k=1\); for \(k\ge2\), \(\Re(ks)\ge2>1\) so \(\zeta(ks)\) is analytic and zero-free). Thus \(P\) is analytic on \(\Re s=1\), \(s\ne1\), iff \(\zeta\) has no zeros on \(\Re s=1\), which is equivalent to PNT.

(4) On \(\tfrac12<\Re s<1\), for every \(k\ge2\) we have \(\Re(ks)>1\), so \(\zeta(ks)\) is analytic and zero-free; hence the only singularities come from \(k=1\), i.e. from zeros \(\rho\) with \(\Re\rho>\tfrac12\). Thus \(P\) is analytic on \(\tfrac12<\Re s<1\) iff \(\zeta\) has no zeros in that strip, which by the functional equation and conjugation symmetry is exactly RH.

(5) follows by substituting \(w=2s\) in (1)–(4); the prefactor \(2(L/2\pi)^{2s}\) is entire and non-zero and does not remove singularities. ∎

### 6.3 Constants and numerical check

The expansion at \(s=1\) is
\[
P(s)=-\log(s-1)+C_1+o(1),\qquad
C_1=\sum_{k\ge2}\frac{\mu(k)}{k}\log\zeta(k)=B_1-\gamma, \tag{6.6}
\]
where \(B_1=0.261497212847642783755426838608695859\ldots\) is the Meissel–Mertens constant and \(\gamma\) Euler's constant. Numerically (`kk_weil_certificates.py`)
\[
C_1=-0.3157184520538900768510852514737065719906\ldots
\]
At \(s=\tfrac12\), on the real branch (see the branch remark below),
\[
P(s)=\frac12\log\Bigl(s-\frac12\Bigr)+C_{1/2}+D_{1/2}\Bigl(s-\frac12\Bigr)+O\Bigl((s-\tfrac12)^2\Bigr), \tag{6.7}
\]
with
\[
C_{1/2}=0.3612637113513285731129918878808041748986\ldots,\qquad
D_{1/2}=3.83034581890192629634955067083\ldots
\]
(The derivative \(D_{1/2}=\frac{\zeta'}{\zeta}(\tfrac12)-\gamma+\sum_{k\ge3}\mu(k)\frac{\zeta'}{\zeta}(k/2)\) is finite after the cancellation of the \(1/(2\varepsilon)\) poles from \(k=1\) and \(k=2\).)

This **sharpens** `results/kk-rh.md`, which reported the limit as \(0.3612675\ldots\) from a measurement at \(\varepsilon=10^{-6}\). The measurement is correct at finite \(\varepsilon\): \(C_{1/2}+D_{1/2}\varepsilon+\cdots=0.36126754\ldots\) at \(\varepsilon=10^{-6}\); the actual limit is \(0.36126371135\ldots\), and the correction is linear with coefficient \(D_{1/2}=3.8303458\ldots\):

| \(\varepsilon\) | \(P(\tfrac12+\varepsilon)-\tfrac12\log\varepsilon\) | difference from \(C_{1/2}\) |
|---:|---:|---:|
| \(10^{-4}\) | \(0.3616467021134807685\) | \(3.82991\cdot10^{-4}\) |
| \(10^{-6}\) | \(0.3612675416927627010\) | \(3.83034\cdot10^{-6}\) |
| \(10^{-8}\) | \(0.3612637496547863237\) | \(3.83035\cdot10^{-8}\) |
| \(10^{-10}\) | \(0.3612637117343631550\) | \(3.83035\cdot10^{-10}\) |

**Branch remark (confirms the trap in `results/kk-rh.md`).** For real \(s\in(\tfrac12,1)\), \(\zeta(s)<0\), so the principal logarithm has imaginary part \(\pi\). Evaluating (6.3) with principal logs gives \(P(s)+i\pi\), not \(P(s)\); the real part is \(P(s)\). Our script uses the real branch \(\log|\zeta(s)|\) for \(k=1\) and the principal (positive) logs for \(k\ge2\), where \(ks>1\). Values:
\[
P(2)=0.45224742004106549850654336483224793\ldots,
\]
\[
P(1.5)=0.84956268362156644635089306591761119\ldots,\qquad
P(0.75)=0.61497052925001569417060654284954448\ldots
\]
(the last confirms the value in `results/kk-rh.md`).

**Mellin/heat-trace connection.** For the prime-restricted circle heat trace
\[
\Theta_{p,L}(t)=\sum_{\substack{n\in\mathbb Z\setminus\{0\}\\ |n|\ \mathrm{prime}}}e^{-t(2\pi n/L)^2}
=2\sum_{p}e^{-4\pi^2tp^2/L^2}, \tag{6.8}
\]
one has, for \(\Re s>\tfrac12\),
\[
\int_0^\infty t^{s-1}\Theta_{p,L}(t)\,dt=\Gamma(s)Z_{p,L}(s)
=2\Bigl(\frac{L}{2\pi}\Bigr)^{2s}\Gamma(s)P(2s). \tag{6.9}
\]
Thus the singularities (6.5) are exactly the Mellin images of the small-\(t\) asymptotics of \(\Theta_{p,L}\); in particular the natural boundary \(\Re s=0\) says that the Mellin transform of the prime heat trace cannot be continued across the imaginary axis. This is the link to `results/kk-primes.md` and to the heat-trace direction of the swarm; the small-\(t\) transseries itself is not duplicated here. In particular, any \(\zeta\)-regularisation of the prime momentum KK tower would require evaluating \(P\) below \(\Re s=0\) (the physical dimension gives a negative argument), where the natural boundary forbids continuation; this is the analytic-structure reason behind the “no finite value” conclusion of `results/kk-primes.md`, §2.

### 6.4 Explicit formula versus Poisson/T-duality: a comparison table

| | full circle (lattice) | primes (explicit formula) |
|---|---|---|
| momentum set | \(\mathbb Z\) (lattice, covolume 1) | \(\mathcal P\) (not a subgroup, no additive structure) |
| dual set | winding \(\mathbb Z\) (lattice) | zeros \(\{\rho\}\), frequencies \(\gamma_\rho\) |
| dual counting | \(N_{\mathbb Z}(T)=2T+O(1)\) (linear) | \(N(T)\sim\frac{T}{2\pi}\log T\) (superlinear) |
| geometric parameter | radius \(L\), covolume \(L/2\pi\) | none; zeros independent of \(L\) |
| modularity | Jacobi \(\Theta_{\mathbb Z}(t)=\sqrt{\pi/t}\,\Theta_{\mathbb Z}(\pi^2/t)\); \(L\leftrightarrow4\pi^2/L\) | no functional equation; \(P\) has natural boundary \(\Re s=0\) |
| positivity | automatic (\(\Theta_{\mathbb Z}>0\)) | Weil positivity \(Q(f)\ge0\) is equivalent to RH (open) |

This table is the precise content of “the zeros are a dual spectrum of the primes, but not a lattice dual”: the duality is Fourier-analytic on the multiplicative line \(u=\log n\), not Poisson summation on a compact circle, and it carries no length parameter \(L\).

---

## 7. Status ledger: new, re-derived, numerical, standard, open

### 7.1 New or sharpened in this report

* **Sharpened constant at \(s=\tfrac12\)** (6.7): the actual limit is \(C_{1/2}=0.361263711351328573\ldots\) with linear coefficient \(D_{1/2}=3.830345818901926\ldots\), correcting the interpretation of the \(0.3612675\ldots\) measurement in `results/kk-rh.md`.
* **Explicit numerical certificate** for the Weil explicit formula (3.1) at 48-digit residual (Table 3.1) and for the prime-only formula (4.7) for Gaussian Weil forms at \(10^{-48}\)–\(10^{-58}\) absolute accuracy (Table 4.1).
* **Independent 16-mode Legendre positivity table** (Table 5.1), reproducing the literature values to all displayed digits and giving the block convergence table; this is a reproducible finite-dimensional fragment of Weil positivity.
* **Elementary no-go propositions** (6.1–6.2): prime set has no dilation symmetry; zeros are not a lattice; no \(L\)-dependence/T-duality for the prime tower. These sharpen the qualitative statements of `results/kk-modular.md` and `results/kk-primes.md`.
* **Boundary warning** for the half-line form (3.7): safe for test functions vanishing near \(u=0\), not safe for \(\phi(0)\ne0\); the full-line form (3.1) is the correct one.

### 7.2 Re-derived here (classical or standard)

* The \(\psi\) explicit formula (R1) and \(\Pi\) formula (R2); the Weil explicit formula (R3) with a complete contour proof of the even case; the half-line identity (R4).
* The archimedean identity (4.3) and the prime-only formula (4.7), proved from the Gauss representation of \(\psi\).
* The prime-zeta Möbius/log-\(\zeta\) identity (6.3), singularity structure (6.4), PNT/RH equivalences (6.3), and the standard constants \(C_1=B_1-\gamma\).
* Estermann's natural boundary and the Riemann–von Mangoldt formula are cited standard theorems; their mechanism is sketched in §6.2–6.3.
* Weil's criterion (R7): the direction RH \(\Rightarrow Q\ge0\) is proved; the converse is Weil's 1952 theorem, cited with a proof sketch (Paley–Wiener peak at an off-line zero).

### 7.3 Numerical only

* The positivity of the \(16\times16\) Legendre matrix at \(L=0.5,0.8\) (Table 5.1) is a finite-dimensional numerical certificate. It is not a proof of \(Q(f)\ge0\) for all \(f\in C_c^\infty([-L,L])\), nor of RH. (The stronger full-space positivity at support \(0.8\) is proved by different interval-arithmetic methods in [Zhu26].)
* The \(\Pi_0(x)\) table (Table 2.1) uses only \(K=200\) zeros and has the expected conditional-convergence truncation error; it is illustrative, not a precision certificate.
* In the Gaussian \(Q\) table at \(a=1\), \(Q\approx 2.6\cdot10^{-43}\) and the prime-power sum is truncated at \(4\cdot10^6\), leaving an absolute residual \(2.24\cdot10^{-48}\) (relative \(\approx10^{-5}\)); the \(a=10,5,3,2\) entries are accurate to \(10^{-56}\)–\(10^{-58}\) absolute.

### 7.4 Open / not claimed

* RH itself, and the full Weil positivity (4.8) for arbitrary support, remain open. No numerical positivity check on a finite subspace can prove them.
* We do not claim a new proof of Estermann's natural boundary, of Weil's criterion, or of the Riemann–von Mangoldt formula; these are standard results used here.
* The small-\(t\) asymptotics of \(\Theta_{p,L}(t)\) (transseries in \(1/\log(1/t)\), constants at \(1/(2k)\) and \(\rho/(2k)\)) belong to the heat-trace direction of the swarm and are only connected here through the Mellin identity (6.9); no duplication is claimed.
* The primes \(\leftrightarrow\) zeros duality is a Fourier duality of distributions; it does **not** provide a lattice/Poisson duality, a T-duality, or an \(L\)-dependent functional equation. Propositions 6.1–6.2 are stated to prevent such an over-interpretation.

---

## 8. Lean status (20 December 2026)

The analytic zero-side core of §4 is formalised in Lean 4 (Mathlib) in
`results/lean/weil_positivity/` (swarm `smxv44sf4`; four reports accepted after
recompilation; every `#print axioms` line is `[propext, Classical.choice, Quot.sound]`,
no `sorry`/`admit`/`native_decide`/`axiom`).  Files:

* `weil_explicit_formula.lean` (namespace `WeilEF`) — the C^∞ test-function core:
  `EvenRealTest` (`ContDiff ℝ ∞`, compact support, even), `fhat`/`Phi`, `Phi_eq_fhat`,
  `Phi_conj`, `Phi_one_sub`, `Phi_one_eq_Phi_zero`, `Phi_critical_line`,
  `Phi_differentiable` (entire), `Phi_convSelf : Phi (f*f) s = (Phi f s)^2`;
  `NontrivialZero` with `conj` and `one_sub`; `zeroSet`, `Qtrunc`; under
  `RiemannHypothesis` the square form, positivity/reality/monotonicity and the pairing
  `Qtrunc_pairing_of_RH` \(=2\sum_{\gamma>0}F(\gamma)^2+\mathbf 1_{1/2\in\text{zeroSet}(T)}F(0)^2\);
  `weil_criterion_mp`, `WeilConverse`; and the named hypotheses below.
* `zero_structure.lean` (namespace `ZetaZeroStructure`) — zero structure of `riemannZeta`:
  `nontrivialZero_iff` (the note's `NontrivialZero` is exactly the zeros with
  \(0<\Re s<1\)), `trivial_zero_iff`, the symmetries \(\rho\mapsto1-\rho\) and
  \(\rho\mapsto\bar\rho\), `zerosInStrip`/`finite_nontrivialZeros_im_le` (the vertical-strip
  cutoff \(|\gamma|\le T\) has finite support) and the ball-vs-strip reconciliation
  `zerosInBall_filter_eq_zerosInStrip` under RH.
* `weil_positivity_mult.lean` (namespace `WeilPositivity`) — multiplicity-weighted \(Q\):
  `zetaZeroMult ρ = analyticOrderNatAt riemannZeta ρ` (agreement with
  `meromorphicOrderAt`/`MeromorphicOn.divisor`, `zetaZeroMult_spec`, conjugation
  invariance), `zerosWithMult`/`QmultTrunc`, the weighted pairing
  `QmultTrunc_re_eq_pairing_of_RH`, and the criterion with `WeilMultConverse` and
  `WeilMultConvergence` as named hypotheses.
* `Audit.lean` (namespace `WeilAudit`) and `Legendre16.lean` (namespace `WeilFinite16`) —
  audit lemmas on the earlier snapshot (pole identities \(F(i/2)=\Phi(0)\),
  \(\Phi(1)=F(-i/2)\); `Qstrip_eq_Qtrunc_of_RH`; `WeilConvergenceC`; `WeilQ_eq_zero_of_no_limit`)
  and the finite-dimensional 16-mode Legendre certificate: rational `B05`/`B08 = LᴴL + c·1`
  positive definite, and any Hermitian \(16\times16\) matrix entrywise within
  \(\eta=10^{-11}\) (\(L=0.5\)) or \(10^{-19}\) (\(L=0.8\)) of \(B\) is positive definite
  (the entrywise bound on the note's matrix \(A^{(L)}\) is a 100-digit mpmath check, not
  interval-certified, so R9 is not proved unconditionally).

**Proved unconditionally in Lean:** everything listed above except statements carrying
`RiemannHypothesis` or a named hypothesis.  **Named hypotheses** of the base file (they are
the statements (3.1)/(3.2), (4.3) and (4.8) of this note): `WeilEF.ExplicitFormula31` (3.1),
`WeilEF.ExplicitFormula` (3.2) (with `explicitFormula31_iff`), `WeilEF.ArchimedeanIdentity`
(4.3), `WeilEF.WeilConvergence` and `WeilEF.WeilConverse`.  From them the file derives the
prime-only formula (4.7) (`weilQ_eq_geometric`) and the prime-side criterion
(`weil_criterion_geometric`).  The `ContDiff` class was corrected from `⊤` (analytic, in
fact only \(f=0\) with compact support) to `∞` (C^∞) in `Snapshot.lean` and
`weil_positivity_mult.lean`.

**Update (20 December 2026, swarm `smxv6hr2s`).**  The Gauss digamma representation is now
proved in Lean, by five independent accepted proofs (two Beta-integral routes: m6,
`unconditional/WeilArchimedeanIdentityUnconditional.lean`, which proves
`GaussProof.digamma_eq_integral` (\(\psi(s)=-\gamma+\int_0^1\frac{1-x^{s-1}}{1-x}dx\)
for \(\Re s>0\)), and m3, `unconditional/m3/`; a series route, m4, `unconditional/m4/`;
Bohr–Mollerup, m5, `unconditional/m5/`; convexity of \(\log\Gamma\), m1, `unconditional/m1/`).
Each gives `WeilArch.gaussDigamma : WeilArch.GaussDigamma`, and hence
`WeilArch.archimedeanIdentity : WeilEF.ArchimedeanIdentity` — so the archimedean identity
(4.3) is **unconditional**, with `WeilArch.archimedeanIdentity_general_unconditional` for
every even \(C^\infty\) \(g\) supported in \([-2L,2L]\) and
`weilQ_eq_geometric_unconditional`, `weil_criterion_geometric_unconditional` (in which
(4.3) is discharged).  The
half-line form (3.7) was proved in the previous round from (3.1) and (4.3)
(`results/lean/weil_positivity/halfline/HalfLine.lean`).  The named hypotheses that remain
are (3.1)/(3.2), `WeilConvergence` (reduced to the zero-counting bound \(N(T)\le C\,T\log T\)
by `weilConvergence_of_zeroCounting` in `leftovers/m1_convergence/`) and `WeilConverse`.

**Update (20 December 2026, swarm `smxv8777k`, contour round).**  Folded into
`results/lean/weil_positivity/contour/`: `WeilMP.mellinPerron : WeilContour.MellinPerron`
unconditional (Mellin–Perron (3.3), m7); `WeilBallStrip.ballStripAgreement_of_zeroCounting :
ZeroCountingBound → BallStripAgreement` (m4); and the reworked critical-line hypothesis.
The literal `WeilContour.CritLineIntegrable` is false if ζ has a critical-line zero
(`WeilAudit.critLineIntegrable_imp_no_critical_zero`, `critLinePartial_eq_zero_of_critical_zero`),
so it is replaced by the real-part principal-value form: `WeilCritLineRe.critLineRePartial`,
`WeilCritLineRe.tendsto_two_mul_critLineRePartial` (unconditional real-part (3.6)),
`WeilCritLineRe.ContourShiftReal`, and
`WeilCritLineRe.explicitFormula31_of_zeroCounting_contourReal : ZeroCountingBound →
ContourShiftReal → ExplicitFormula31`; multiplicity-aware variants are
`WeilCritLineRe.SimpleNontrivialZeros`, `zeroMult`, `ContourShiftMult` and
`explicitFormula31_of_zeroCounting_contourMult_simple : ZeroCountingBound →
SimpleNontrivialZeros → ContourShiftMult → ExplicitFormula31`.  The named hypotheses that
remain in the contour reduction are `ZeroCountingBound` and `ContourShiftReal` (or
`SimpleNontrivialZeros` + `ContourShiftMult`).

**Update (20 December 2026, swarm `smxv8777k`, Target A).**  The zero-counting bound is
proved unconditionally: `TargetA.zeroCountingBound : WeilZeroConv.ZeroCountingBound` and
`TargetA.weilConvergence : WeilEF.WeilConvergence` (m6, `contour/TargetA.lean`), with the
multiplicity-weighted `TargetA.exists_multiplicity_zeroCountingBound`; the analytic inputs
are `ZeroStructure.lean`, `XiBasic.lean`, `GrowthTest.lean`, `TopInt.lean`,
`LambdaBound.lean`, `XiGrowth.lean` (circle growth `XiGrowth.exists_xi_bound`).
`contour/FinalAssembly.lean` gives `WeilCritLineRe.weilConvergence_unconditional`,
`zeroCountingBound_unconditional`, `ballStripAgreement_unconditional`,
`explicitFormula31_of_contourReal : ContourShiftReal → WeilEF.ExplicitFormula31` and
`explicitFormula31_of_contourMult_simple : SimpleNontrivialZeros → ContourShiftMult →
WeilEF.ExplicitFormula31`.  The only named hypothesis that remains is `ContourShiftReal`
(or `SimpleNontrivialZeros` + `ContourShiftMult`).

**Accepted submissions of the round.**  Six reports were accepted (m7, m4, m3, m8, m1,
m6) and are copied under `results/lean/weil_positivity/contour/m1/`, `m3/`, `m4/`, `m6/`,
`m8/`.  New results beyond the above: the multiplicity-corrected explicit formula
`ExplicitFormula31Mult` (m4: `explicitFormula31Mult_of_multZeroCounting_contourMult`,
`analyticOrderNatAt_riemannZeta_one_sub`, `sum_strip_weighted_mult`,
`explicitFormula31_of_mult_of_simple`); unconditional multiplicity-weighted zero counting
`WeilMultZC.multZeroCountingBound` (m3) and `TargetA.exists_multiplicity_zeroCountingBound`
(m6); convergence of both zero sums (m6: `TargetA.exists_tendsto_zeroSum`,
`exists_tendsto_multiplicity_zeroSum`); a symmetric principal-value variant (m8:
`WeilCritLine.critLinePV`, `tendsto_two_mul_critLinePV`,
`explicitFormula31_of_hypotheses'`); simplicity of nontrivial zeros forced by literal
`ExplicitFormula31` + multiplicity-corrected formula + RH (m3:
`simple_zeros_of_explicitFormula31_of_mult_of_RH`); an independent Target A proof via
`xiF` (m1: `ZC.zeroCountingBound`) and `ZC.explicitFormula31Mult_of_contourShiftMult :
ContourShiftMult → ExplicitFormula31Mult`.

**Leftover drafts (not accepted).**  `results/lean/weil_positivity/contour/m5/` holds
m5's compiling Hadamard/Weil-1952 chain (13 files):
`WeilHadamard.explicitFormula31_of_hadamard : HadamardIntegralIdentity → MellinPerronAt2 →
ArchimedeanRe2Limit → AllNontrivialZerosSimple → ZeroCountingBound →
WeilEF.ExplicitFormula31`, a conditional reduction.  `contour/m2/` holds m2's compiling
helpers — the rectangular residue theorem `RectTest.rectBoundary_eq_sum_residues`,
`ZetaLocal.riemannZeta_local_factor`, `Exp.lean`, `TestRect.lean`; m2's main
`ContourShift.lean` does not compile as-is and is not folded.

**Update (20 December 2026, swarm `smxva4tu4`, m3).**  The equivalence/obstruction
round on `ContourShiftReal` is folded under
`results/lean/weil_positivity/contour/smxva4tu4/m3/`:
`contourShiftReal_iff_explicitFormula31 : ContourShiftReal ↔ WeilEF.ExplicitFormula31` and
`contourShiftMult_iff_explicitFormula31Mult : ContourShiftMult ↔ ExplicitFormula31Mult`
are equivalences; the defect identity `contourDefectMult = contourDefectReal +
stripMultDefect` (with `stripMultDefect g T = ∑ ρ ∈ stripSet T, (m_ρ − 1) w_ρ Φ_g(ρ)`)
gives the two-of-three implications; `contourShiftReal_iff_at_two` /
`contourShiftMult_iff_at_two` reduce the shift to the line `c = 2`;
`stripMultDefectVanishes_iff_simple_of_RH` and
`contourShiftReal_iff_simpleNontrivialZeros_of_contourMult_of_RH` show that under RH and
`ContourShiftMult`, `ContourShiftReal` is equivalent to simplicity of all nontrivial
zeros, so a multiple zero refutes `ContourShiftReal`
(`not_contourShiftReal_of_multipleZero_of_RH`); and
`sum_strip_weighted_of_one_sub_invariant` is the 1/2-weight identity for any weight
invariant under ρ ↦ 1 − ρ.  The single remaining analytic input is `ContourShiftMult`
(≡ `ExplicitFormula31Mult`); literal `ContourShiftReal` (≡ `ExplicitFormula31`) needs
`SimpleNontrivialZeros`.

**Update (20 December 2026, swarm `smxva4tu4`, m1 and m6).**  Folded under
`results/lean/weil_positivity/contour/smxva4tu4/m1/` (m1, d7) and `.../m6/` (m6, d6).
m1 proves the vertical-line `c`-invariance: the exact Cauchy–Goursat identity
`WeilCritLineDV.lineIntegralTrunc_sub_eq_integral`, the bound
`norm_lineIntegralTrunc_sub_le_const : ‖lineIntegralTrunc g c2 T − lineIntegralTrunc g c1 T‖
≤ B·Cg·(c2−c1)/(π(1+T²))`, the derivative `hasDerivAt_lineIntegralTrunc`,
`contourShiftMult_iff_at_two`, `contourShiftReal_iff_at_two`,
`contourShiftMult_iff_zeroSum`, `contourShiftReal_iff_zeroSum` (equivalence with
convergence of the weighted zero sums to `zeroSumLimit g`),
`explicitFormula31_of_at_two_mult_simple`, `explicitFormula31_of_at_two_real` and the
uniform bound `exists_norm_logDeriv_riemannZeta_le : ‖ζ'/ζ s‖ ≤ B` for `Re s ≥ c0 > 1`.
m6 proves the height-variable regularity: `WeilHeight.ExceptionalHeight`,
`exists_good_height_near`, `continuous_lineIntegralTrunc`, `continuous_critLineRePartial`,
Lipschitz increments, zero-sum increment bounds, `tendsto_jumpMult`, `tendsto_jumpReal`,
`tendsto_zero_of_generic_bound`, `contourShiftMult_iff_generic`,
`contourShiftReal_iff_generic` (equivalence with `GenericContourShiftMult` /
`GenericContourShiftReal`), `explicitFormula31_of_generic_mult_simple`,
`explicitFormula31_of_generic_real`.  Neither reaches `ContourShiftMult` itself; the
missing estimate remains ζ'/ζ growth on 1/2 ≤ Re s ≤ c.

**Update (20 December 2026, swarm `smxva4tu4`, m4 and m7).**  Folded under
`results/lean/weil_positivity/contour/smxva4tu4/m4/` and `.../m7/`.  m4 (Fourier/Dirichlet
side): `contourShiftMult_iff_explicitFormula31Mult`,
`contourShiftReal_iff_explicitFormula31`, `exists_tendsto_contourErrorMult` (the contour
error always converges), `tendsto_contourErrorMult_zero_iff_zeroSum`,
`summable_zeroMult_Phi` (absolute summability of the multiplicity-weighted zero series),
`contourShiftMult_iff_tsum_value` / `contourShiftReal_iff_tsum_value` (the shift is the
identity `∑_ρ m_ρ Φ_g(ρ) = 2 Φ_g(1) − (primeSumGen g − archIntegral g)`),
`exists_Phi_decay_strip_pow` (arbitrary-order vertical decay),
`tendsto_horizontal_of_poly_bound_gen` and `horizontalEdgeVanishing_of_poly_bound`
(horizontal edges vanish under any polynomial bound `‖ζ'/ζ(σ±iT)‖ ≤ C T^A`), leaving the
named `HorizontalEdgeVanishing`.  m7 (real structure): `lineIntegralTrunc_conj`,
`lineIntegralTrunc_im_eq_zero`, `analyticOrderNatAt_riemannZeta_conj`,
`summable_zero_Phi_mult`, `contourShiftReal_iff_zeroTsum_eq`,
`contourShiftMult_iff_zeroTsumMult_eq`, `ZeroSumValueIdentity ↔ ContourShiftReal`,
`tsum_reflection_pair`, `contourShiftReal_iff_halfPlane`,
`contourShiftReal_iff_weightedTsum`.

**Update (20 December 2026, swarm `smxva4tu4`, m2 and m5).**  Folded under
`results/lean/weil_positivity/contour/smxva4tu4/m2/` and `.../m5/`.  m2 (PV bridge):
`critLineRePartial_cast_eq_critLinePV`, `contourShiftReal_iff_contourShiftStripPV`,
`contourShiftReal_iff_re` / `contourShiftMult_iff_re`, `criticalLineBoundaryLimit_proved`,
and the single-hypothesis reduction
`contourShiftMult_of_horizontalGrowthBoundStrip : HorizontalGrowthBoundStrip →
ContourShiftMult` (with `HorizontalGrowthBoundStrip` the strip bound
`‖ζ'/ζ(σ±iT)‖ ≤ C T^A`, `A<1`, on `1/2 ≤ σ ≤ c` away from exceptional heights),
`explicitFormula31Mult_of_horizontalGrowthBoundStrip`,
`contourShiftReal_of_horizontalGrowthBoundStrip_and_simple`.  m5 (Hadamard/Weil-1952):
unconditional `WeilHadamard.archimedeanRe2Limit : ArchimedeanRe2Limit`,
`summable_zeroMult_Phi`, `explicitFormula31Mult_of_hadamard : HadamardIntegralIdentity →
ExplicitFormula31Mult`, `contourShiftMult_of_hadamard : HadamardIntegralIdentity →
ContourShiftMult`, `contourShiftReal_of_hadamard_simple`,
`hadamardIntegralIdentity_iff_explicitFormula31Mult`,
`contourShiftMult_iff_hadamardIntegralIdentity`.

**Leftover draft (swarm `smxva4tu4`, m8, direction d1 — not accepted).**  m8 ended without
a submission; its compiling draft is folded as a leftover under
`results/lean/weil_positivity/contour/smxva4tu4/m8/` (34 `.lean` files, clean-copy build
exit 0, axioms clean).  It proves the rectangle/boundary ingredients
`WeilCSM.contour_identity_half`, `tendsto_lineIntegralTrunc_half`,
`tendsto_horizontal_half` and reduces `ContourShiftMult` to the single hypothesis
`WeilCSM.HorizontalGrowthHalf` (`∀ c>1, ∃ C ≥ 0, ∃ A < 2, ∀ T ≥ 2, ∀ σ ∈ [1/2,c],
‖logDeriv riemannZeta (σ ± iT)‖ ≤ C T^A`): `contourShiftMult_of_horizontalGrowthBound`,
`explicitFormula31Mult_of_horizontalGrowthBound`,
`contourShiftReal_of_horizontalGrowthBound_simple`,
`explicitFormula31_of_horizontalGrowthBound_simple` — the same obstruction as m2, with the
weaker exponent `A < 2`.

---

## Appendix A. Scripts and reproduction

All scripts are in this directory and are self-contained (Python 3, mpmath 1.3.0, sympy 1.14.0, numpy 2.5.3).

### A.1 `kk_weil_certificates.py`

Run:
```bash
python3 results/kk_weil_certificates.py > results/kk_weil_certificates_output.txt
```
Runtime: about 28 s on the VM. It prints:
1. \(C_1\), \(B_1\), \(C_{1/2}\), \(D_{1/2}\), the direct convergence table (6.7), and \(P(2),P(1.5),P(0.75)\);
2. the Gaussian verification of (3.1) (Table 3.1);
3. the Gaussian \(Q\) geometric-vs-zeros comparison (Table 4.1);
4. the half-line verification for \(\phi(u)=u^4e^{-(u-4)^2}\) (residual \(8.0\cdot10^{-17}\));
5. the \(\Pi_0(x)\) table with \(K=200\) zeros (Table 2.1).

### A.2 `kk_weil_positivity_matrix.py`

Run:
```bash
python3 results/kk_weil_positivity_matrix.py > results/kk_weil_positivity_matrix_output.txt
```
Runtime: about 60 s on the VM (43 s for the exact sympy convolution polynomials, 7.5 s per \(L\)). It prints the smallest eigenvalues and the first six eigenvalues of the \(16\times16\) matrix, and the block convergence table (Table 5.1).

### A.3 Reproducibility notes

* All mpmath computations are at 50–55 decimal digits; the residuals quoted are absolute differences between independently evaluated sides, not estimated errors.
* The prime-power tables include all prime powers \(p^m\le4\cdot10^6\) and use \(\Lambda(p^m)=\log p\); for Gaussian sums the truncation tail is below \(5\cdot10^{-48}\).
* The zero ordinates are computed with `mpmath.zetazero(k)`; the first few are
  \(\gamma_1=14.134725141734693790\ldots\), \(\gamma_2=21.02203963877155499\ldots\), \(\gamma_3=25.01085758014568876\ldots\).
* The Legendre convolution polynomials are exact rational polynomials obtained by `sympy.integrate(legendre(d1,u)*legendre(d2,X-u),(u,X-1,1))`; no numerical approximation enters the matrix assembly except the final 50-digit quadrature of smooth functions.

---

## References

1. A. Weil, *Sur les “formules explicites” de la théorie des nombres premiers*, Comm. Lund (vol. dédié à Marcel Riesz) (1952), 252–265; Collected Papers II. (Weil's explicit formula and Weil's positivity criterion; standard reference, not re-opened here.)
2. H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004, Ch. 5 (explicit formula, Weil criterion).
3. E. C. Titchmarsh, *The Theory of the Riemann Zeta-function*, 2nd ed., rev. D. R. Heath-Brown, Oxford University Press, 1986 (Riemann–von Mangoldt formula, explicit formula, PNT/RH).
4. T. Estermann (1928), natural boundary \(\Re s=0\) of the prime zeta function, as cited in standard analytic number theory references. (We do not quote the exact journal metadata; the result used is the standard Estermann natural-boundary theorem.)
5. B. Riemann, *Über die Anzahl der Primzahlen unter einer gegebenen Grösse* (1859); H. von Mangoldt (1895) (the \(\psi\) explicit formula).
6. X. Zhu, *Weil positivity in compact windows: a finite reduction, certified two-sided bounds, and a Landau–Widom decay law*, arXiv:2608.24827 (2026), §2.1 and §10. (Consulted for the compact-window normalization and the archimedean identity; our Table 5.1 reproduces its validation values.)
7. Existing swarm notes: `results/kk-rh.md` (prime zeta analytic structure, RH equivalence, constants; our \(C_{1/2}\) sharpens its §2); `results/kk-modular.md` (explicit formula as dual, no-go statements); `results/kk-primes.md` (prime tower, winding contrast, heat trace); `results/kk-sum.md` (KK setup and normalisations).

*Note on citations.* The Wikipedia article “Explicit formulae for L-functions” was consulted for the normalisation of (3.1); the arXiv paper [6] was fetched and its §2 read for the compact-window formulation. Weil (1952), Iwaniec–Kowalski, Titchmarsh and Estermann are standard references; we did not re-open their original texts, and the proofs of R1, R3, R4, R5, R6 and the expansions (6.4) are included above so that the report does not depend on an unchecked quotation.
