# Fractional Weyl calculus on Lambert and Eisenstein series: Mellin--Barnes asymptotics, modular reciprocities, and root-of-unity boundary expansions

**Member:** m6 (direction d6, packet P1).
**Conventions.** Put \(q=e^{-t}\), \(t>0\), so \(t=-\log q\) measures the distance to the cusp \(q=1\) (\(t\to0^+\)) and to \(q=0\) (\(t\to\infty\)). Let \(q\frac d{dq}=-\frac d{dt}=:D\). All series and integrals below are taken for \(t>0\) unless stated otherwise. Euler's constant is \(\gamma\), \(\psi=\Gamma'/\Gamma\), \(H_r=\sum_{j=1}^r j^{-1}\), \(H_r^{(2)}=\sum_{j=1}^r j^{-2}\), and \(\gamma_1\) is the first Stieltjes constant in the standard convention
\[
\zeta(1+w)=\frac1w+\gamma-\gamma_1 w+O(w^2).
\]

## 0. Results in brief

For \(r\ge0\), set
\[
L_r(t):=\sum_{n\ge1}\frac{n^r}{e^{nt}-1}=\sum_{N\ge1}\sigma_r(N)e^{-Nt},
\qquad
\sigma_r(N):=\sum_{d\mid N}d^r,
\]
so \(L_0(t)=\sum_{N\ge1}d(N)e^{-Nt}\) is the Lambert divisor series. We study the right-sided Weyl fractional integral
\[
(I^s f)(t)=\frac1{\Gamma(s)}\int_t^\infty (u-t)^{s-1}f(u)\,du,\qquad \Re s>0,
\]
and its analytic continuation \(I^sf=\sum a_n n^{-s}e^{-nt}\) for \(f=\sum a_ne^{-nt}\). The operator \(I^s\) is the fractional inverse of \(D=q\,d/dq\), and \(I^{-m}=D^m\) for integers \(m\ge0\).

The main results are:

1. **Exact Mellin transform** (Theorem 2.1):
   \[
   \int_0^\infty t^{z-1}(I^sL_r)(t)\,dt
   =\Gamma(z)\zeta(z+s)\zeta(z+s-r)
   \]
   in the initial strip \(\Re z> \max(0,1+r-\Re s)\), with the Mellin--Barnes inversion formula.
2. **Complete cusp asymptotic expansions** as \(t\to0^+\) for \(I^sL_r\), uniformly for \(s\notin\{1,2,\dots\}\), with every residue and error \(O(t^N)\) (Theorems 3.1--3.4). For \(r=0\):
   \[
   I^sL_0(t)=\Gamma(1-s)t^{s-1}\Bigl(\log\frac1t+2\gamma+\psi(1-s)\Bigr)
   +\sum_{k=0}^{N-1}\frac{(-1)^k}{k!}\zeta(s-k)^2t^k+O(t^N),
   \]
   and at the resonant positive integers \(s=m\ge1\) a triple pole gives an explicit \(\frac12(\log t)^2\) term (Theorem 3.2).
3. **Special exact values**, e.g. at \(s=\frac12\):
   \[
   I^{1/2}L_0(t)=\sqrt{\pi}\,t^{-1/2}\Bigl(\log\frac1t+\gamma-2\log2\Bigr)
   +\sum_{k\ge0}\frac{(-1)^k}{k!}\zeta\Bigl(\frac12-k\Bigr)^2t^k+O(t^N).
   \]
4. **Sharp contrast with modularity.** For \(k\ge2\) and \(r=2k-1\), \(L_{2k-1}\) is the normalized holomorphic Eisenstein series \(E_{2k}\), and it satisfies the exact reciprocal law
   \[
   L_{2k-1}(t)=\frac{(-1)^{k+1}(2\pi)^{2k}B_{2k}}{4k\,t^{2k}}
   +\frac{B_{2k}}{4k}
   +\frac{(-1)^k(2\pi)^{2k}}{t^{2k}}L_{2k-1}\!\left(\frac{4\pi^2}{t}\right)
   \qquad (k\ge2)
   \]
   (Theorem 4.1), while \(L_1\) satisfies the quasimodular \(E_2\) analogue (Theorem 4.3). At \(s=0\) the Mellin series truncates exactly to these finite terms plus an exponentially small dual series. For noninteger \(s\), e.g. \(r=3,s=\frac12\), a genuine nonintegral power \(t^{s-1-r}=t^{-7/2}\) with nonzero coefficient \(\Gamma(7/2)\zeta(4)\) appears, together with an infinite power series; hence the finite modular termination is destroyed by fractional integration (Proposition 4.5).
5. **Root-of-unity radial boundary expansions.** For \(\omega\) a root of unity of order \(m\), the twisted divisor series has the finite Hurwitz-zeta representation
   \[
   D(w,\omega):=\sum_{n\ge1}d(n)\omega^n n^{-w}
   =m^{-2w}\sum_{a,b=1}^{m}\omega^{ab}\zeta\!\left(w,\frac am\right)\zeta\!\left(w,\frac bm\right),
   \qquad \Re w>1,
   \]
   and the twisted fractional Lambert function \(I^sL(t;\omega)=\sum d(n)\omega^n n^{-s}e^{-nt}\) has an explicit small-\(t\) expansion (Theorem 5.2). For \(\omega=-1\),
   \[
   D(w,-1)=\bigl(-1+4\cdot2^{-w}-2\cdot2^{-2w}\bigr)\zeta(w)^2,
   \]
   and the leading radial singularity at \(s=\frac12\) has exact constants \(\gamma/2-2\log2-\frac12\log t\).

All asymptotic statements are unconditional; the error terms are ordinary \(O(t^N)\) terms resulting from Mellin contour shifts, not formal series manipulations. The only imported deep facts are the standard functional equations of the Riemann and Hurwitz zeta functions, the standard Mellin inversion theorem, and the classical modular transformation laws of \(E_2,E_{2k}\) (identified in `sources.md`).

---

## 1. The Weyl calculus on Dirichlet-type \(t\)-series

Let \(\mathcal A\) be the space of functions
\[
f(t)=\sum_{n\ge1}a_ne^{-nt},\qquad t>0,
\]
which converge absolutely for every \(t>0\) and satisfy \(|a_n|\le C n^A\) for some constants \(C,A\ge0\). Schur's bound \(d(n)=n^{o(1)}\) gives \(\sigma_r(n)\le n^r d(n)=O_\varepsilon(n^{r+\varepsilon})\), so \(L_r\in\mathcal A\) for every real \(r\ge0\).

### Theorem 1.1 (Weyl eigenfunctions, semigroup, fractional derivative)

Let \(f(t)=\sum_{n\ge1}a_ne^{-nt}\in\mathcal A\). For \(\Re s>0\) define \(I^sf\) by the integral above. Then:
1. For every \(n\ge1\) and \(\Re s>0\),
   \[
   I^s(e^{-nt})=n^{-s}e^{-nt}.
   \]
2. \(I^sf(t)=\sum_{n\ge1}a_nn^{-s}e^{-nt}\) for \(\Re s>0\); the right-hand side converges absolutely for all \(s\in\mathbb C\) and \(t>0\), and defines the unique entire-in-\(s\) continuation of \(I^sf\).
3. \(I^sI^{s'}=I^{s+s'}\) for all \(s,s'\in\mathbb C\).
4. With \(D=-\frac d{dt}=q\frac d{dq}\), one has \(D^mI^s=I^{s-m}\) for integers \(m\ge0\), and we set \(D^\alpha:=I^{-\alpha}\). For integer \(m\ge0\), \(I^{-m}\) agrees with the ordinary \(m\)-fold derivative \((-d/dt)^m=(q\,d/dq)^m\).

**Proof.** In the integral for \(e^{-nt}\), put \(u=t+v\):
\[
\frac1{\Gamma(s)}\int_0^\infty v^{s-1}e^{-n(t+v)}\,dv
=\frac{e^{-nt}}{\Gamma(s)}\int_0^\infty v^{s-1}e^{-nv}\,dv
=n^{-s}e^{-nt}.
\]
For \(f\in\mathcal A\) and \(\sigma=\Re s>0\),
\[
\int_t^\infty (u-t)^{\sigma-1}|f(u)|\,du
\le \sum_n|a_n|e^{-nt}\int_0^\infty v^{\sigma-1}e^{-nv}\,dv
=\Gamma(\sigma)\sum_n|a_n|n^{-\sigma}e^{-nt}<\infty,
\]
because \(n^{-\sigma}\) is bounded on \(n\ge1\). Thus termwise integration is justified by Fubini, proving (1)--(2) for \(\Re s>0\). For fixed \(t>0\), the series \(\sum a_nn^{-s}e^{-nt}\) converges uniformly on compact subsets of \(\mathbb C\), since \(|a_nn^{-s}e^{-nt}|\le C n^{A-|s|}e^{-nt}\) and the exponential beats every power. Hence it is entire and agrees with the holomorphic function \(I^sf\) on the half-plane \(\Re s>0\); by the identity theorem it is its unique continuation. Composition and derivative assertions follow by multiplying eigenvalues: \(n^{-s}n^{-s'}=n^{-(s+s')}\), and \((-\frac d{dt})^me^{-nt}=n^me^{-nt}\). \(\square\)

### Remark 1.2 (Relation with Weyl fractional derivatives)

The standard right-sided Weyl fractional derivative is the operator with eigenfunctions \(e^{-nt}\) and eigenvalues \(n^\alpha\); in the present normalization it is \(D^\alpha=I^{-\alpha}\). For \(\alpha=m\in\mathbb Z_{\ge0}\), \(D^m=(q\,d/dq)^m\). Thus the family \(I^sL_r\) interpolates between ordinary \(q\)-integrations (\(s>0\) integer), \(L_r\) itself (\(s=0\)), and \(q\)-derivatives (\(s<0\)).

---

## 2. Mellin transform and Mellin--Barnes representation

### Theorem 2.1 (Mellin transform)

Fix \(r\ge0\) and \(s\in\mathbb C\). Let
\[
F_{r,s}(t):=(I^sL_r)(t)=\sum_{N\ge1}\sigma_r(N)N^{-s}e^{-Nt}.
\]
Then the Mellin transform
\[
\mathcal M F_{r,s}(z):=\int_0^\infty t^{z-1}F_{r,s}(t)\,dt
\]
exists in the strip \(\Re z>\max(0,1+r-\Re s)\) and equals
\[
\mathcal M F_{r,s}(z)=\Gamma(z)\zeta(z+s)\zeta(z+s-r).
\]
In that strip,
\[
F_{r,s}(t)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
\Gamma(z)\zeta(z+s)\zeta(z+s-r)t^{-z}\,dz,
\qquad c>\max(0,1+r-\Re s).
\]
For \(r=0\) the same formulas hold with \(\zeta(z+s)^2\).

**Proof.** For \(\Re z>0\),
\[
\int_0^\infty t^{z-1}e^{-Nt}\,dt=\Gamma(z)N^{-z}.
\]
Since \(|F_{r,s}(t)|\le \sum \sigma_r(N)N^{-\Re s}e^{-Nt}\) and \(\sigma_r(N)=O_\varepsilon(N^{r+\varepsilon})\), the sum and integral may be interchanged whenever \(\Re(z+s)>1+r\) (or \(>1\) for \(r=0\)):
\[
\mathcal M F_{r,s}(z)
=\Gamma(z)\sum_{N\ge1}\sigma_r(N)N^{-(z+s)}
=\Gamma(z)\zeta(z+s)\zeta(z+s-r).
\]
The last equality is the standard Dirichlet-series identity
\(\sum_{N\ge1}\sigma_r(N)N^{-w}=\zeta(w)\zeta(w-r)\) for \(\Re w>\max(1,1+r)\), checked by expanding \(\sigma_r(N)=\sum_{d\mid N}d^r\). The inverse Mellin formula is the standard Mellin inversion theorem under the vertical-integrability provided by the exponential decay of \(\Gamma\) and the polynomial growth of \(\zeta\) in vertical strips. \(\square\)

---

## 3. Complete cusp asymptotics (small \(t\))

The poles of the Mellin integrand
\[
\mathcal K_{r,s}(z):=\Gamma(z)\zeta(z+s)\zeta(z+s-r)t^{-z}
\]
determine the expansion as \(t\to0^+\). We use repeatedly:
\[
\Gamma(-k+w)=\frac{(-1)^k}{k!}\left(\frac1w+\psi(k+1)+O(w)\right),\quad k\in\mathbb Z_{\ge0},
\qquad \psi(k+1)=H_k-\gamma,
\]
and \(\zeta(1+w)=w^{-1}+\gamma-\gamma_1w+O(w^2)\).

### Theorem 3.1 (Lambert divisor series, generic order)

Let \(L=L_0=\sum_{n\ge1}(e^{nt}-1)^{-1}\). For \(s\in\mathbb C\setminus\mathbb Z_{\ge1}\) and every integer \(N\ge1\),
\[
I^sL(t)=
\Gamma(1-s)t^{s-1}\Bigl(\log\frac1t+2\gamma+\psi(1-s)\Bigr)
+\sum_{k=0}^{N-1}\frac{(-1)^k}{k!}\zeta(s-k)^2\,t^k+O(t^N),\qquad t\to0^+.
\]
If \(\Re(1-s)\) is so negative that the first term is itself \(O(t^N)\), it is absorbed in the remainder; the formula remains valid.

**Proof.** The integrand is \(\Gamma(z)\zeta(z+s)^2t^{-z}\). Initial contour \(c>\max(0,1-\Re s)\). Since \(s\notin\mathbb Z_{\ge1}\), \(z_0=1-s\) is not a nonpositive integer, so \(\Gamma\) is regular at \(z_0\), while \(\zeta(z+s)^2\) has a double pole there. Also, \(\Gamma\) has simple poles at \(z=-k\), \(k\ge0\); the zeros of \(\zeta(z+s)\) (trivial zeros \(z+s=-2m\), i.e. \(z=-s-2m\)) are zeros, not poles, and cannot coincide with a nonpositive integer \(-k\) unless \(s\) is an integer, which is excluded in the generic case. Shifting the contour left to \(\Re z=-N-\frac12\) crosses precisely \(z_0\) and \(-k\) for \(0\le k<N\) (and possibly further zeros, which contribute nothing).

At \(z=z_0+w\), with \(L_t:=\log t\),
\[
\zeta(1+w)^2=\frac1{w^2}+\frac{2\gamma}{w}+(\gamma^2-2\gamma_1)+O(w),
\]
\[
\Gamma(z_0+w)=\Gamma(z_0)(1+\psi(z_0)w+O(w^2)),\qquad
t^{-z}=t^{s-1}e^{-wL_t}.
\]
The coefficient of \(w^{-1}\) in \(\Gamma(z_0+w)\zeta(1+w)^2t^{-z}\) is
\(\Gamma(1-s)t^{s-1}(\psi(1-s)+2\gamma-L_t)\), giving the displayed double-pole residue. At \(z=-k+w\),
\[
\Gamma(-k+w)=\frac{(-1)^k}{k!}w^{-1}+O(1),\qquad
\zeta(-k+w+s)^2=\zeta(s-k)^2+O(w),
\]
and \(t^{-(-k)}=t^k\), giving \((-1)^k/k!\,\zeta(s-k)^2t^k\). On the final vertical line, Stirling's formula for \(\Gamma\) and the polynomial growth of \(\zeta\) in vertical strips make the integral \(O(t^{N+1/2})\), hence \(O(t^N)\). \(\square\)

### Theorem 3.2 (Resonance \(s=m\in\mathbb Z_{\ge1}\))

Let \(m\ge1\), \(r_0:=m-1\), \(c_{r_0}:=(-1)^{r_0}/r_0!\). Then, as \(t\to0^+\), for every integer \(N>r_0\),
\[
I^mL(t)=c_{r_0}t^{r_0}
\left[
\frac{(\log t)^2}{2}-(H_{r_0}+\gamma)\log t
+\frac{H_{r_0}^2}{2}+\gamma H_{r_0}
-\frac{\gamma^2}{2}+\frac{H_{r_0}^{(2)}}2+\frac{\pi^2}{12}-2\gamma_1
\right]
+\sum_{\substack{0\le k<N\\ k\ne r_0}}\frac{(-1)^k}{k!}\zeta(m-k)^2t^k+O(t^N).
\]
In particular, for \(m=1\) (\(r_0=0\)):
\[
I^1L(t)=
\frac{(\log t)^2}{2}-\gamma\log t-\frac{\gamma^2}{2}+\frac{\pi^2}{12}-2\gamma_1
+\sum_{k=1}^{N-1}\frac{(-1)^k}{k!}\zeta(1-k)^2t^k+O(t^N).
\]

**Proof.** Now \(z_0=1-m=-r_0\) is simultaneously a simple pole of \(\Gamma\) and a double pole of \(\zeta(z+m)^2\), hence a triple pole. Write \(z=-r_0+w\), \(L_t=\log t\). Using
\[
\Gamma(-r_0+w)=\frac{(-1)^{r_0}}{r_0!}
\left[\frac1w+(H_{r_0}-\gamma)
+\left(\frac{(H_{r_0}-\gamma)^2}{2}+\frac{H_{r_0}^{(2)}}2+\frac{\pi^2}{12}\right)w+O(w^2)\right],
\]
which follows by expanding \(\Gamma(w-r_0)=\Gamma(w)/\prod_{j=1}^{r_0}(w-j)\) and \(\prod_{j=1}^{r_0}(1-w/j)^{-1}\), together with
\(\zeta(1+w)^2=w^{-2}+2\gamma w^{-1}+(\gamma^2-2\gamma_1)+O(w)\) and \(t^{-z}=t^{r_0}(1-L_tw+\frac12L_t^2w^2+O(w^3))\), the coefficient of \(w^{-1}\) in the product is
\[
c_{r_0}t^{r_0}\Bigl[
\tfrac12L_t^2-(H_{r_0}+\gamma)L_t
+\tfrac12H_{r_0}^2+\gamma H_{r_0}-\tfrac12\gamma^2
+\tfrac12H_{r_0}^{(2)}+\tfrac{\pi^2}{12}-2\gamma_1
\Bigr].
\]
The remaining simple poles give the displayed series (terms with \(k=r_0\) are removed). Trivial zeros cancel exactly the coefficients \(\zeta(m-k)^2\) whenever \(-m+k=-2\ell\); these coefficients are already zero. The same contour estimate gives \(O(t^N)\). \(\square\)

### Remark 3.3 (Direct checks of special cases)

For \(s=0\), Theorem 3.1 gives the classical Lambert expansion
\[
L(t)=\frac1t\Bigl(\log\frac1t+\gamma\Bigr)+\frac14-\frac{t}{144}-\frac{t^3}{86400}+O(t^5)
\]
because \(\zeta(0)^2=\frac14\), \(-\zeta(-1)^2=-\frac1{144}\), \(\frac12\zeta(-2)^2=0\), \(-\frac16\zeta(-3)^2=-\frac1{86400}\), and the \(k=2,4\) coefficients vanish. At \(s=\frac12\), using \(\psi(\frac12)=-\gamma-2\log2\), one obtains
\[
I^{1/2}L(t)=\sqrt{\pi}\,t^{-1/2}\Bigl(\log\frac1t+\gamma-2\log2\Bigr)
+\sum_{k=0}^{N-1}\frac{(-1)^k}{k!}\zeta\Bigl(\frac12-k\Bigr)^2t^k+O(t^N).
\]
Every coefficient here is an exact zeta value; for example the \(t^0\) term is \(\zeta(\frac12)^2\).

### Theorem 3.4 (Generalized Lambert/Eisenstein series \(L_r\), integer \(r\ge1\))

Let \(r\in\mathbb Z_{\ge1}\) and \(s\in\mathbb C\setminus\mathbb Z_{\ge1}\). Then, for every \(N\ge1\),
\[
I^sL_r(t)=
\Gamma(1-s)\zeta(1-r)\,t^{s-1}
+\Gamma(1+r-s)\zeta(1+r)\,t^{s-1-r}
+\sum_{k=0}^{N-1}\frac{(-1)^k}{k!}\zeta(s-k)\zeta(s-k-r)\,t^k
+O(t^N).
\]
The same absorption convention as in Theorem 3.1 applies if \(\Re(s-1)\) or \(\Re(s-1-r)\) is below \(-N\). For \(r=1\), \(\zeta(1-r)=\zeta(0)=-\frac12\), so the first term is \(-\frac12\Gamma(1-s)t^{s-1}\). For odd \(r\ge3\), \(\zeta(1-r)=0\) (a trivial zero), so the \(t^{s-1}\) term vanishes. (All applications in this report have integer \(r\); the noninteger-resonance issue is recorded in Remark 3.5(iii).)

**Proof.** The integrand is \(\Gamma(z)\zeta(z+s)\zeta(z+s-r)t^{-z}\). The two zeta factors have simple poles at \(z_1=1-s\) and \(z_2=1+r-s\), with residues \(1\) and \(1\), respectively. Because \(r\) is an integer and \(s\notin\mathbb Z_{\ge1}\), \(z_1\) is not a nonpositive integer (otherwise \(s\in\mathbb Z_{\ge1}\)), and \(z_2=1+r-s\) is not a nonpositive integer either (otherwise \(s=1+r+m\in\mathbb Z_{\ge1}\) for some \(m\ge0\)); hence \(\Gamma\) is regular at both \(z_1\) and \(z_2\). At \(z_1\), the residue is \(\Gamma(1-s)\zeta(1-r)t^{s-1}\); at \(z_2\), it is \(\Gamma(1+r-s)\zeta(1+r)t^{s-1-r}\). The remaining poles are the simple \(\Gamma\)-poles at \(z=-k\), with residues \((-1)^k/k!\,\zeta(s-k)\zeta(s-k-r)t^k\). The vertical estimate is the same as before. \(\square\)

### Remark 3.5 (Convergence domains and singularities in \(s\))

(i) For fixed \(t>0\), \(F_{r,s}(t)\) is entire in \(s\), since \(\sigma_r(N)N^{-s}e^{-Nt}\) decays exponentially in \(N\).
(ii) At the boundary \(t=0\), the series \(\sum\sigma_r(N)N^{-s}\) converges absolutely exactly when \(\Re s>\max(1,1+r)\); its value there is \(\zeta(s)\zeta(s-r)\). The asymptotic theorems give the meromorphic continuation of the small-\(t\) boundary data beyond this region.
(iii) As a function of \(s\), the coefficients in Theorem 3.4 have poles at \(s=1,2,\dots\) from \(\Gamma(1-s)\) and at \(s=1+r,2+r,\dots\) from \(\Gamma(1+r-s)\). These are resonances where a zeta pole collides with a \(\Gamma\)-pole, and the simple residue formula must be replaced by a residue computation. For \(r=0\), the collision at \(s=m\ge1\) is a triple pole and is computed explicitly in Theorem 3.2. For noninteger \(r\ge1\) there is an additional family of collisions at \(z_2=1+r-s=-m\), i.e. \(s=1+r+m\) with \(m\ge0\); there the integrand has a double pole at \(z=-m\) and produces a \(t^m\log t\) term, which is why Theorem 3.4 is stated for integer \(r\).
(iv) The power series in Theorems 3.1 and 3.4 is an asymptotic series, not generally convergent: for \(s=0\), its coefficients involve \(\zeta(-k)^2\sim \Gamma(k+1)^2/(2\pi)^{2k}\), so dividing by \(k!\) still leaves a divergent series. The exact modular cases in Section 4 are exceptional because all but finitely many coefficients vanish.

---

## 4. Modular and quasimodular reciprocities; what fractional integration destroys

### 4.1 Exact transformations of \(L_1\), \(L_3\), \(L_5\)

Recall the normalized Eisenstein series (for \(k\ge1\)),
\[
E_{2k}(\tau)=1-\frac{4k}{B_{2k}}\sum_{N\ge1}\sigma_{2k-1}(N)e^{2\pi iN\tau},
\]
with the convention \(E_2(\tau)=1-24\sum\sigma_1(N)q^N\) (this is the standard quasimodular \(E_2\)). Thus with \(q=e^{-t}=e^{2\pi i\tau}\), i.e. \(\tau=\frac{it}{2\pi}\),
\[
E_{2k}\!\left(\frac{it}{2\pi}\right)=1-\frac{4k}{B_{2k}}L_{2k-1}(t).
\]

### Theorem 4.1 (Modular Eisenstein reciprocity)

For every integer \(k\ge2\), and every \(t>0\),
\[
L_{2k-1}(t)=
\frac{(-1)^{k+1}(2\pi)^{2k}B_{2k}}{4k\,t^{2k}}
+\frac{B_{2k}}{4k}
+\frac{(-1)^k(2\pi)^{2k}}{t^{2k}}L_{2k-1}\!\left(\frac{4\pi^2}{t}\right).
\]
Equivalently, the right side is an exact finite polynomial in \(t^{-1}\) plus an exponentially small dual series as \(t\to0^+\).

**Proof.** Use the classical modular transformation \(E_{2k}(-1/\tau)=\tau^{2k}E_{2k}(\tau)\) for \(k\ge2\). Put \(\tau=it/(2\pi)\), so
\[
-\frac1\tau=\frac{2\pi i}{t},\qquad
e^{2\pi i(-1/\tau)}=e^{-4\pi^2/t}=e^{-t'},\quad t':=\frac{4\pi^2}{t}.
\]
Therefore \(E_{2k}(-1/\tau)=1-\frac{4k}{B_{2k}}L_{2k-1}(t')\), while \(\tau^{2k}E_{2k}(\tau)=\tau^{2k}\bigl(1-\frac{4k}{B_{2k}}L_{2k-1}(t)\bigr)\). Equating,
\[
1-\frac{4k}{B_{2k}}L_{2k-1}(t')
=\tau^{2k}-\frac{4k}{B_{2k}}\tau^{2k}L_{2k-1}(t),
\]
hence
\[
L_{2k-1}(t)=\tau^{-2k}L_{2k-1}(t')
+\frac{B_{2k}}{4k}\bigl(1-\tau^{-2k}\bigr).
\]
Now \(\tau=it/(2\pi)\), so \(\tau^{2k}=(-1)^k t^{2k}/(2\pi)^{2k}\) and \(\tau^{-2k}=(-1)^k(2\pi)^{2k}/t^{2k}\). Substitution gives the formula. \(\square\)

### Theorem 4.2 (Quasimodular \(E_2\) reciprocity)

For \(t>0\),
\[
L_1(t)=\frac{\pi^2}{6t^2}-\frac1{2t}+\frac1{24}-\frac{4\pi^2}{t^2}L_1\!\left(\frac{4\pi^2}{t}\right).
\]

**Proof.** The standard quasimodular transformation is
\[
E_2(-1/\tau)=\tau^2E_2(\tau)+\frac{6\tau}{\pi i}.
\]
With \(\tau=it/(2\pi)\), \(t'=4\pi^2/t\), and \(E_2=1-24L_1\), this reads
\[
1-24L_1(t')=\tau^2\bigl(1-24L_1(t)\bigr)+\frac{6\tau}{\pi i}.
\]
Solving for \(L_1(t)\) and using \(\tau=it/(2\pi)\) gives
\[
L_1(t)=\tau^{-2}L_1(t')+\frac1{24}-\frac{\tau^{-2}}{24}+\frac{\tau^{-1}}{4\pi i}.
\]
Since \(\tau^{-2}=-4\pi^2/t^2\) and \(\tau^{-1}=2\pi/(it)=-2\pi i/t\),
\[
\frac1{24}-\frac{\tau^{-2}}{24}+\frac{\tau^{-1}}{4\pi i}
=\frac1{24}+\frac{\pi^2}{6t^2}-\frac1{2t},
\]
which is the claimed formula. \(\square\)

### Corollary 4.3 (Mellin expansions terminate exactly at \(s=0\) for modular cases)

For \(k\ge2\), applying Theorem 3.4 with \(r=2k-1,s=0\) gives
\[
L_{2k-1}(t)=
\Gamma(1)\zeta(1-(2k-1))t^{-1}
+\Gamma(2k)\zeta(2k)t^{-2k}
+\sum_{j=0}^{N-1}\frac{(-1)^j}{j!}\zeta(-j)\zeta(-j-(2k-1))t^j+O(t^N)
\]
for every \(N\). Here:
* \(\zeta(1-(2k-1))=\zeta(2-2k)=0\) because \(2-2k\le -2\) is even;
* for every \(j\ge1\), either \(j\) is even and \(\zeta(-j)=0\), or \(j\) is odd and \(-j-(2k-1)\) is an even negative integer (indeed \(-j-2k+1=-2m\) for \(m=(j+2k-1)/2\)), so \(\zeta(-j-(2k-1))=0\);
* \(j=0\) gives \(\zeta(0)\zeta(1-2k)=\frac{B_{2k}}{4k}\), using \(\zeta(0)=-\frac12\) and \(\zeta(1-2k)=-\frac{B_{2k}}{2k}\);
* \(\Gamma(2k)\zeta(2k)=\frac{(-1)^{k+1}(2\pi)^{2k}B_{2k}}{4k}\), the standard even zeta formula.

Thus the asymptotic series truncates after the constant term, and the exact remainder in Theorem 4.1 is precisely the exponentially small dual series \(\frac{(-1)^k(2\pi)^{2k}}{t^{2k}}L_{2k-1}(4\pi^2/t)\). The \(r=1,s=0\) case similarly truncates to
\[
L_1(t)=\frac{\pi^2}{6t^2}-\frac1{2t}+\frac1{24}+O(e^{-c/t}),
\]
matching Theorem 4.2. This exact cancellation is special to the modular integer weights and to \(s=0\).

### Proposition 4.4 (Failure of finite modular termination under fractional integration)

Take \(r=3\), so \(L_3(t)=\sum\sigma_3(N)e^{-Nt}=(E_4(it/(2\pi))-1)/240\). For every \(s\notin\mathbb Z_{\ge1}\), Theorem 3.4 gives
\[
I^sL_3(t)=\Gamma(1-s)\zeta(-2)t^{s-1}
+\Gamma(4-s)\zeta(4)t^{s-4}
+\sum_{k=0}^{N-1}\frac{(-1)^k}{k!}\zeta(s-k)\zeta(s-k-3)t^k+O(t^N).
\]
Since \(\zeta(-2)=0\), the first term vanishes. For example at \(s=\frac12\),
\[
I^{1/2}L_3(t)=\Gamma\!\left(\frac72\right)\zeta(4)t^{-7/2}
+\sum_{k=0}^{N-1}\frac{(-1)^k}{k!}\zeta\!\left(\frac12-k\right)\zeta\!\left(-\frac52-k\right)t^k+O(t^N),
\]
with \(\Gamma(7/2)\zeta(4)=\frac{15\sqrt{\pi}}{8}\cdot\frac{\pi^4}{90}=\frac{\pi^{9/2}}{48}\neq0\). The half-integer exponent \(t^{-7/2}\) cannot occur in a finite polynomial in \(t^{-1}\) plus an exponentially small dual series, and the power series does not terminate: the \(k=0,1,2\) coefficients are
\(\zeta(\frac12)\zeta(-\frac52)\approx-0.0124377353\),
\(-\zeta(-\frac12)\zeta(-\frac72)\approx0.0009232251\),
and \(\frac12\zeta(-\frac32)\zeta(-\frac92)\approx0.0000393959\), all nonzero
(see `verify_output.txt`). Thus the exact modular finite termination of Theorem 4.1 does not survive fractional integration. This is a precise obstruction, not merely a failure of an attempted proof.

### 4.5 Fractional derivatives and quasimodularity

For integer \(m\ge0\), \(I^{-m}=D^m=(q\,d/dq)^m\), so \(D^mL_r\) multiplies the \(N\)-th coefficient of \(L_r\) by \(N^m\). In particular, with \(E_2,E_4,E_6\) normalized as above,
\[
D L_3(t)=\frac{E_2(\tau)E_4(\tau)-E_6(\tau)}{720},\qquad \tau=\frac{it}{2\pi}.
\]
Indeed \(L_3=(E_4-1)/240\) and Ramanujan's identity \(q\frac d{dq}E_4=(E_2E_4-E_6)/3\) give this immediately. Thus the \(s=-1\) member of the fractional family is quasimodular. For noninteger \(s\) the finite modular reciprocal law of Theorem 4.1 is replaced by the fractional-power expansions of Theorem 3.4; at \(s=\frac12\) the half-integer exponent \(t^{-7/2}\) is an explicit obstruction to a finite polynomial-plus-exponential reciprocal law. More generally, differentiating \(L_{2k-1}\) lands in quasimodular forms, and fractional integration produces the asymptotic expansions of Section 3 rather than a finite modular expression.

---

## 5. Root-of-unity radial boundary expansions

We now twist the Lambert series by a root of unity \(\omega\) and describe the radial boundary at \(q=\omega e^{-t}\) as \(t\to0^+\). This is the natural boundary-value regime of quantum modularity. We prove exact expansions, but do not assert a quantum-modular transformation law that is not proved here.

Let \(m\ge1\), and let \(\omega\) be a primitive \(m\)-th root of unity. Define
\[
L(t;\omega):=\sum_{n\ge1}\frac{\omega^ne^{-nt}}{1-\omega^ne^{-nt}}
=\sum_{N\ge1}d(N)\omega^N e^{-Nt},
\]
where \(d(N)=\sigma_0(N)\), and set
\[
F_s^{(\omega)}(t):=I^sL(t;\omega)=\sum_{N\ge1}d(N)\omega^N N^{-s}e^{-Nt}.
\]

### Theorem 5.1 (Finite Hurwitz-zeta representation of twisted divisor series)

For \(\Re w>1\),
\[
D(w,\omega):=\sum_{n\ge1}d(n)\omega^n n^{-w}
=m^{-2w}\sum_{a,b=1}^{m}\omega^{ab}\,
\zeta\!\left(w,\frac am\right)\zeta\!\left(w,\frac bm\right).
\]
Equivalently, for \(t>0\),
\[
\int_0^\infty t^{z-1}F_s^{(\omega)}(t)\,dt
=\Gamma(z)D(z+s,\omega)
\]
in the strip \(\Re(z+s)>1\).

**Proof.** Write \(d(n)=\sum_{ab=n}1\):
\[
D(w,\omega)=\sum_{a,b\ge1}a^{-w}b^{-w}\omega^{ab}.
\]
Split \(a\equiv r\pmod m\), \(b\equiv \ell\pmod m\) with \(1\le r,\ell\le m\). Since \(\omega^{ab}\) depends only on \(a,b\bmod m\),
\[
\sum_{\substack{a\ge1\\a\equiv r\ (m)}}a^{-w}=m^{-w}\zeta\!\left(w,\frac rm\right),\qquad
\sum_{\substack{b\ge1\\b\equiv \ell\ (m)}}b^{-w}=m^{-w}\zeta\!\left(w,\frac \ell m\right),
\]
so summing over \(r,\ell\) gives the claimed finite expression. The absolute convergence for \(\Re w>1\) justifies all rearrangements. The Mellin formula follows as in Theorem 2.1. \(\square\)

### Theorem 5.2 (Radial asymptotics at roots of unity)

Assume \(s\in\mathbb C\setminus\mathbb Z_{\ge1}\). Define
\[
C_0:=\frac1{m^2}\sum_{a,b=1}^{m}\omega^{ab},\qquad
C_1:=-\frac1{m^2}\sum_{a,b=1}^{m}\omega^{ab}
\left[\psi\!\left(\frac am\right)+\psi\!\left(\frac bm\right)+2\log m\right].
\]
Then \(C_0=1/m\), and for every \(N\ge1\),
\[
F_s^{(\omega)}(t)
=\Gamma(1-s)t^{s-1}\Bigl[C_1+C_0\bigl(\psi(1-s)-\log t\bigr)\Bigr]
+\sum_{k=0}^{N-1}\frac{(-1)^k}{k!}D(s-k,\omega)\,t^k+O(t^N)
\]
as \(t\to0^+\).

**Proof.** By Theorem 5.1, the Mellin integrand is \(\Gamma(z)D(z+s,\omega)t^{-z}\). The function \(D(w,\omega)\) has a double pole at \(w=1\) from each of the products
\(\zeta(w,a/m)\zeta(w,b/m)\). Its Laurent expansion there follows from
\[
\zeta\!\left(w,\frac am\right)=\frac1{w-1}-\psi\!\left(\frac am\right)+O(w-1),
\]
valid for \(a>0\); this is the standard Laurent expansion of the Hurwitz zeta function at \(w=1\) (compare \(\zeta(w,1)=1/(w-1)+\gamma+O(w)\) with \(-\psi(1)=\gamma\)). Also \(m^{-2w}=m^{-2}(1-2(w-1)\log m+O((w-1)^2))\). Hence, with \(\varepsilon=w-1\),
\[
D(w,\omega)=\frac{C_0}{\varepsilon^2}+\frac{C_1}{\varepsilon}+O(1),
\]
where \(C_0,C_1\) are as displayed. The residue of \(\Gamma(z)D(z+s,\omega)t^{-z}\) at \(z_0=1-s\) is obtained exactly as in the proof of Theorem 3.1: setting \(w=z-z_0\), \(z+s=1+w\),
\[
\Gamma(z_0+w)=\Gamma(z_0)(1+\psi(z_0)w+O(w^2)),\qquad
t^{-z}=t^{s-1}(1-w\log t+O(w^2)),
\]
and the coefficient of \(w^{-1}\) in the product with \(C_0w^{-2}+C_1w^{-1}+\cdots\) is
\(\Gamma(1-s)t^{s-1}[C_1+C_0(\psi(1-s)-\log t)]\). The poles at \(z=-k\) give \((-1)^k/k!D(s-k,\omega)t^k\), and the contour estimate yields \(O(t^N)\). Finally, with \(\omega^m=1\) and \(\omega\) primitive, \(\sum_{a=1}^{m}\omega^{ab}=0\) for \(1\le b<m\) and equals \(m\) for \(b=m\); hence \(\sum_{a,b}\omega^{ab}=m\), and \(C_0=m^{-2}\cdot m=1/m\). \(\square\)

### Corollary 5.3 (The case \(\omega=-1\))

Take \(m=2\), \(\omega=-1\). Then
\[
D(w,-1)=\bigl(-1+4\cdot2^{-w}-2\cdot2^{-2w}\bigr)\zeta(w)^2,
\]
and
\[
C_0=\frac12,\qquad C_1=\gamma-\log2.
\]
Consequently, for \(s\notin\mathbb Z_{\ge1}\),
\[
F_s^{(-1)}(t)
=\Gamma(1-s)t^{s-1}\left[\gamma-\log2+\frac12\bigl(\psi(1-s)-\log t\bigr)\right]
+\sum_{k=0}^{N-1}\frac{(-1)^k}{k!}D(s-k,-1)t^k+O(t^N).
\]
At \(s=\frac12\), using \(\psi(\frac12)=-\gamma-2\log2\),
\[
F_{1/2}^{(-1)}(t)
=\sqrt{\pi}\,t^{-1/2}\left(\frac{\gamma}{2}-2\log2-\frac12\log t\right)
+\sum_{k=0}^{N-1}\frac{(-1)^k}{k!}D\!\left(\frac12-k,-1\right)t^k+O(t^N).
\]

**Proof.** In Theorem 5.1 with \(m=2\), \(\omega=-1\), use \(\zeta(w,1)=\zeta(w)\) and \(\zeta(w,\frac12)=(2^w-1)\zeta(w)\). The double sum becomes
\[
-\zeta(w,\tfrac12)^2+2\zeta(w,\tfrac12)\zeta(w)+\zeta(w)^2
=\zeta(w)^2\Bigl[-(2^w-1)^2+2(2^w-1)+1\Bigr].
\]
The bracket is \(-2^{2w}+4\cdot2^w-2\), and multiplying by \(m^{-2w}=2^{-2w}\) gives \((-1+4\cdot2^{-w}-2\cdot2^{-2w})\zeta(w)^2\). Expanding at \(w=1\): the factor is \(\frac12-(\log2)(w-1)+O((w-1)^2)\); multiplying by \(\zeta(w)^2=(w-1)^{-2}+2\gamma(w-1)^{-1}+O(1)\) gives \(C_0=\frac12\), \(C_1=\frac12\cdot2\gamma-\log2=\gamma-\log2\). The final formula follows from Theorem 5.2 and \(\psi(\frac12)=-\gamma-2\log2\). \(\square\)

---

## 6. Proof-status and scope

* **Unconditional:** The eigenfunction identities (Theorem 1.1), Mellin transform (Theorem 2.1), all asymptotic expansions with residue constants (Theorems 3.1, 3.2, 3.4, 5.2), exact modular/quasimodular reciprocity identities (Theorems 4.1, 4.2), the finite Hurwitz representation (Theorem 5.1), and the special \(-1\) twisted formula (Corollary 5.3) are all proved in the text.
* **Imported classical inputs:** Mellin inversion and contour estimates; functional equation/Laurent expansions of \(\zeta(s)\) and \(\zeta(s,a)\); modular transformations for \(E_2,E_{2k}\) and Ramanujan's identity for \(q\,dE_4/dq\). These are standard (see `sources.md`).
* **Not claimed:** We do not claim that the twisted root-of-unity expansions imply quantum modularity of a completed function; they are proved radial boundary asymptotics only. We do not claim convergence of the asymptotic power series in Theorems 3.1/3.4 for nonmodular fractional \(s\); they are rigorously asymptotic with \(O(t^N)\) remainder.
* **Verification:** `verify.py` contains deterministic symbolic (sympy) and high-precision numerical (mpmath) checks of every displayed coefficient/constant, the reciprocity formulas, the twisted Hurwitz identity, and representative asymptotic errors; `verify_output.txt` ends with `ALL CHECKS PASSED`.
