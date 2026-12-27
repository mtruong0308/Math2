# Exact small-time asymptotics of the antipodal fractional heat kernel on $\mathbb S^1$ for $1<s<2$: negative leading coefficient and strict negativity

**Member** m5 (swarm `smy52eqrp`, direction `d10`).
**Files of this directory:** `report.md` (this file), `sources.md`, `verify.py`, `verify_output.txt`.

---

## 0. What is settled

Let \(\mathbb S^1=\mathbb R/2\pi\mathbb Z\). For \(s>0\), \(t>0\) and \(z\in\mathbb R\), let
\[
k_s(t,z):=\frac{1}{2\pi}\sum_{m\in\mathbb Z}e^{-t|m|^{2s}}e^{imz}
\tag{0.1}
\]
be the integral kernel of the spectral fractional heat semigroup \(e^{-t\Delta_0^s}\) on \(\mathbb S^1\), where \(\Delta_0^s e^{imx}=|m|^{2s}e^{imx}\) (Part XVII of the collected volume, eq. (1.1)).

Part XVII proves: \(k_s(t,\cdot)\ge0\) for \(0<s\le1\); for every \(s>1\) there exists \(t>0\) with \(k_s(t,\cdot)\) negative somewhere; and it explicitly records as **not proved** the antipodal statement \(k_s(t,\pi)<0\) for \(s\in(1,2)\) (Part XVII, paragraph "What is and is not proved about the kernel at the antipodal point"). The present note settles that point in a sharp quantitative form.

For \(1<s<2\) put \(p:=2s\in(2,4)\) and
\[
K(s):=\frac{2\Gamma(2s+1)\bigl(-\sin(\pi s)\bigr)}{\pi^{\,2s+2}}
\left(1-2^{-2s-1}\right)\zeta(2s+1)>0.
\tag{0.2}
\]

**Theorem 1 (main theorem).** For every \(s\in(1,2)\), as \(t\downarrow0\),
\[
\boxed{\quad k_s(t,\pi)=-K(s)\,t+o(t).\quad}
\tag{0.3}
\]
Since \(\Gamma(2s+1)>0\), \(-\sin(\pi s)=|\sin(\pi s)|>0\) on \(1<s<2\), \(1-2^{-2s-1}>0\) and \(\zeta(2s+1)>0\), the coefficient \(K(s)\) is strictly positive. Consequently, for every \(s\in(1,2)\) there exists \(t_s>0\) such that
\[
k_s(t,\pi)<0\qquad\text{for all }\,0<t<t_s.
\tag{0.4}
\]

For example, at \(s=\frac32\) (where \(p=3\), \(\Gamma(4)=6\), \(\zeta(4)=\pi^4/90\)),
\[
K\!\left(\tfrac32\right)=\frac{2\cdot6\cdot1}{\pi^{5}}\cdot\frac{15}{16}\cdot\frac{\pi^4}{90}=\frac{1}{8\pi},
\qquad
k_{3/2}(t,\pi)=-\frac{t}{8\pi}+o(t).
\tag{0.5}
\]

The proof occupies Sections 1--4: an exact Poisson-sum representation of \(k_s(t,\pi)\) reduces the question to the large-argument Fourier transform \(\Phi_p\) of \(e^{-|\eta|^p}\) at \(p=2s\in(2,4)\); the leading term is the homogeneous \(|z|^{-p-1}\) singularity with an explicitly computed coefficient (Lemma 1), and dominated convergence over the image lattice yields Theorem 1. All constants and signs are explicit. Numerical checks corroborating (0.3), (0.5) and the signs are recorded in Section 6 (`verify.py`, `verify_output.txt`).

---

## 1. Setting, archived context and notation

The operator and kernel are exactly those of Part XVII:

* \(S^1=\mathbb R/2\pi\mathbb Z\) with its flat measure \(dx\);
* \(\Delta_0 e^{imx}=m^2e^{imx}\), \(\Delta_0^s e^{imx}=|m|^{2s}e^{imx}\) (\(m\in\mathbb Z\), \(\Delta_0^s1:=0\));
* \(P_s(t)=e^{-t\Delta_0^s}\) has for \(t>0\) the smooth kernel (0.1).

Part XVII proves that \(P_s(t)\) is positivity preserving for all \(t>0\) iff \(0<s\le1\), and settles the failure for all \(s>1\) by testing the nonnegative function \(\varphi(x)=(1+\cos x)^2\) at \(x=\pi\); the value is \(g_a(t)=\frac32-2e^{-t}+\frac12e^{-at}\) with \(a=2^{2s}>4\), negative for \(0<t<2(a-4)/(a^2-4)\) (Part XVII, Theorem 2.1 and Lemma 3.3). That argument proves that \(k_s(t,\cdot)\) takes a negative value *somewhere*, not at the antipodal point \(z=\pi\); Part XVII says explicitly that it "does not claim the specific value \(k_s(t,\pi)<0\) for every \(s\in(1,2)\)". Theorem 1 supplies the antipodal result with the exact leading asymptotic (0.3).

At \(z=\pi\), (0.1) reads
\[
k_s(t,\pi)=\frac{1}{2\pi}\left(1+2\sum_{m=1}^{\infty}(-1)^m e^{-t m^{2s}}\right).
\tag{1.1}
\]
For \(s>1/2\) the series is absolutely convergent and smooth in \(t>0\).

No result of Parts I--XXII other than the definitions (0.1), the results recalled above and the open statement recalled above is used. All new statements are proved below.

---

## 2. Imported classical facts

The following standard facts are the only external inputs (recorded again in `sources.md`).

* **(F1) Fourier conventions and Poisson summation.** For \(f\in L^1(\mathbb R)\) put
  \[
  \widehat f(y):=\frac{1}{2\pi}\int_{\mathbb R}f(\xi)e^{-iy\xi}\,d\xi,\qquad y\in\mathbb R.
  \]
  If \(h\in L^1(\mathbb R)\) and \(\widehat h\in L^1(\mathbb R)\), then
  \[
  \sum_{m\in\mathbb Z}h(m)=2\pi\sum_{n\in\mathbb Z}\widehat h(2\pi n).
  \tag{2.1}
  \]
  (Equivalently, for \(f\in L^1\) with \(\widehat f\in L^1\), \(\sum_m f(m)e^{imx}=2\pi\sum_n\widehat f(2\pi n-x)\).) This is the classical Poisson summation formula; see e.g. Grafakos, *Classical Fourier Analysis*, or Stein--Shakarchi, *Functional Analysis*, Ch. 4.

* **(F2) Exponential Laplace identity.** For \(\operatorname{Re}\lambda>0\) and \(\alpha>-1\),
  \[
  \int_0^\infty \eta^\alpha e^{-\lambda\eta}\,d\eta=\Gamma(\alpha+1)\lambda^{-\alpha-1}.
  \tag{2.2}
  \]
  This follows from the definition of the Gamma function by the change of variables \(u=\lambda\eta\) (for complex \(\lambda\), deform the ray or use analytic continuation in \(\lambda\) on the right half-plane). It is used in the Fourier--Watson lemma (F5) with \(\lambda=iz\) by analytic continuation.

* **(F3) Elementary Fourier decay and integration by parts.** If \(g\in C_c^\infty(\mathbb R)\) (or \(g\) is compactly supported, smooth away from \(0\), with \(g^{(k)}\in L^1_{\mathrm{loc}}\) for \(k\le m\) and boundary terms vanishing at \(0\)), then \(m\) integrations by parts in \(\int g(\eta)e^{-iz\eta}d\eta\) give \(O(|z|^{-m})\); if \(g\) is Schwartz, the Fourier transform is \(O(|z|^{-N})\) for every \(N\). Standard; used in Lemma 1.

* **(F4) Elementary special-function facts.** \(\Gamma>0\) on \((0,\infty)\); \(\zeta(\sigma)>0\) for \(\sigma>1\); \(\sin(\pi s)<0\) for \(1<s<2\). The identity \(\sum_{n=1}^\infty (2n-1)^{-q}=(1-2^{-q})\zeta(q)\) for \(q>1\). Standard.

* **(F5) Fourier--Watson endpoint lemma.** If \(q>-1\) and \(\omega\in C_c^\infty([0,\infty))\) with \(\omega(0)=1\), then
  \[
  \int_0^\infty \eta^q\omega(\eta)e^{-iz\eta}\,d\eta
  =\Gamma(q+1)(iz)^{-q-1}+o\bigl(|z|^{-q-1}\bigr)\qquad(z\to+\infty).
  \]
  This is the standard endpoint asymptotic for oscillatory integrals (Watson's lemma for Fourier integrals); references: A. Erdelyi, *Asymptotic Expansions*, Dover (1956), Ch. 2; N. Bleistein and R. A. Handelsman, *Asymptotic Expansions of Integrals*, Dover (1986), Ch. 6. A proof sketch adapted to our compactly supported \(\omega\) is included in the proof of Lemma 1.

No numerical statement is used in the proof.

---

## 3. Lemma 1: large-argument Fourier transform of \(e^{-|\eta|^p}\)

Let \(2<p<4\) and define
\[
\Phi_p(z):=\frac{1}{2\pi}\int_{\mathbb R}e^{-|\eta|^p}e^{-iz\eta}\,d\eta,\qquad z\in\mathbb R.
\tag{3.1}
\]
(The integral is absolutely convergent since \(e^{-|\eta|^p}\in L^1\).) Then \(\Phi_p\) is continuous, real and even.

### Lemma 1

Let \(2<p<4\). Put
\[
C_p:=\frac{\Gamma(p+1)\bigl(-\sin(\pi p/2)\bigr)}{\pi}>0.
\tag{3.2}
\]
Then there are constants \(\delta_p>0\) and \(A_p<\infty\) such that, as \(|z|\to\infty\),
\[
\Phi_p(z)=-C_p\,|z|^{-(p+1)}+O\bigl(|z|^{-(p+1+\delta_p)}\bigr),
\tag{3.3}
\]
and, for every \(z\in\mathbb R\),
\[
|\Phi_p(z)|\le A_p(1+|z|)^{-(p+1)}.
\tag{3.4}
\]

### Proof of Lemma 1

Choose an even cutoff \(\chi\in C_c^\infty(\mathbb R)\) with \(0\le\chi\le1\), \(\chi=1\) on \([-1,1]\), \(\chi=0\) on \(\{\,|\eta|\ge2\,\}\). Decompose
\[
e^{-|\eta|^p}=\chi(\eta)e^{-|\eta|^p}+\bigl(1-\chi(\eta)\bigr)e^{-|\eta|^p}.
\tag{3.5}
\]
Because \(1-\chi=0\) on \([-1,1]\), the function \(\eta\mapsto(1-\chi(\eta))e^{-|\eta|^p}\) is \(C^\infty\) on all of \(\mathbb R\) (the only singularity of \(e^{-|\eta|^p}\) is at \(\eta=0\), where the factor vanishes identically) and decays faster than any inverse power at infinity; hence it is a Schwartz function and its Fourier transform is \(O(|z|^{-N})\) for every \(N\ge1\). Thus, for every \(N\),
\[
2\pi\Phi_p(z)=\int_{\mathbb R}\chi(\eta)e^{-|\eta|^p}e^{-iz\eta}\,d\eta+O(|z|^{-N}).
\tag{3.6}
\]

On \(\operatorname{supp}\chi\subset[-2,2]\), write
\[
e^{-|\eta|^p}=1-|\eta|^p+R_p(\eta),\qquad
R_p(\eta):=e^{-|\eta|^p}-1+|\eta|^p.
\tag{3.7}
\]
Then
\[
\int_{\mathbb R}\chi(\eta)e^{-|\eta|^p}e^{-iz\eta}\,d\eta
=2\pi\widehat\chi(z)-\int_{\mathbb R}\chi(\eta)|\eta|^p e^{-iz\eta}\,d\eta
+\int_{\mathbb R}\chi(\eta)R_p(\eta)e^{-iz\eta}\,d\eta,
\tag{3.8}
\]
where \(\widehat\chi(z)=\frac{1}{2\pi}\int\chi e^{-iz\eta}d\eta\) is Schwartz (so \(O(|z|^{-N})\) for all \(N\)).

**Term \(\chi R_p\).** Near \(\eta=0\), \(R_p(\eta)=\frac12|\eta|^{2p}+O(|\eta|^{3p})=O(|\eta|^{2p})\). Let \(m\) be any integer with
\[
p+1<m<2p+1
\tag{3.9}
\]
(such \(m\) exists because \(p>2\); for instance \(m=\lfloor p+2\rfloor\)). Since \(m<2p+1\), the derivative \(R_p^{(m)}(\eta)\) is \(O(|\eta|^{2p-m})\) near \(0\), which is \(L^1_{\mathrm{loc}}\); all derivatives \(R_p^{(j)}\) for \(j\le m\) are smooth away from \(0\). Since \(\chi R_p\) is compactly supported, \(m\) integrations by parts (on \(\{\eta\ne0\}\), then letting the excluded neighborhood of \(0\) shrink; the boundary terms at \(0\) involve \(R_p^{(j)}(\eta)\) with \(j\le m-1<2p\), hence tend to \(0\)) give
\[
\left|\int_{\mathbb R}\chi(\eta)R_p(\eta)e^{-iz\eta}\,d\eta\right|\le C|z|^{-m}.
\tag{3.10}
\]
Since \(m>p+1\), this is \(O(|z|^{-(p+1+\delta_1)})\) for \(\delta_1:=m-p-1>0\).

**Term \(\chi|\eta|^p\).** We use the classical Fourier--Watson endpoint lemma: if \(q>-1\) and \(\omega\in C_c^\infty([0,\infty))\) with \(\omega(0)=1\), then
\[
\int_0^\infty \eta^q\omega(\eta)e^{-iz\eta}\,d\eta
=\Gamma(q+1)(iz)^{-q-1}+o\bigl(|z|^{-q-1}\bigr)\qquad(z\to+\infty),
\tag{3.11}
\]
where \((iz)^{-q-1}=e^{-i\pi(q+1)/2}z^{-q-1}\). This is the standard oscillatory endpoint expansion (Watson's lemma for Fourier integrals; see Erdelyi, *Asymptotic Expansions*, Ch. 2, and Bleistein--Handelsman, *Asymptotic Expansions of Integrals*, Ch. 6). A short proof for the present case: write \(\omega\) as its Taylor polynomial at \(0\) of order \(N\) plus a remainder \(\eta^{N+1}\omega_N(\eta)\) supported in \([0,R]\); the moment integrals \(\int_0^\infty\eta^{q+k}e^{-iz\eta}d\eta\) are evaluated by analytic continuation of the Gamma integral (F2) as \(\Gamma(q+k+1)(iz)^{-q-k-1}\), and the remainder is integrated by parts more than \(q+N+1\) times (its derivatives are locally integrable because \(q+N+1\) exceeds the order of the zero), giving \(o(|z|^{-q-1})\) for \(N=0\) or \(N=1\); since our even \(\chi\) has \(\chi'(0)=0\), the \(k=1\) Taylor term vanishes and the leading term is already the full first-order asymptotic up to \(o(|z|^{-q-1})\).

Apply (3.11) to \(\omega=\chi|_{[0,\infty)}\) (which belongs to \(C_c^\infty([0,\infty))\) and satisfies \(\omega(0)=1\)) and \(q=p\). Together with the evenness identity
\[
\int_{\mathbb R}\chi(\eta)|\eta|^p e^{-iz\eta}\,d\eta
=2\operatorname{Re}\int_0^\infty \eta^p\chi(\eta)e^{-iz\eta}\,d\eta
\quad(z>0),
\tag{3.12}
\]
this gives, for \(z>0\),
\[
\int_{\mathbb R}\chi(\eta)|\eta|^p e^{-iz\eta}\,d\eta
=2\Gamma(p+1)\cos\!\Bigl(\frac{\pi(p+1)}{2}\Bigr)z^{-p-1}+o\bigl(z^{-p-1}\bigr).
\tag{3.13}
\]
For \(z<0\), evenness of \(z\mapsto\int\chi|\eta|^p e^{-iz\eta}\) gives the same formula with \(z^{-p-1}\) replaced by \(|z|^{-p-1}\). Since \(\cos(\pi(p+1)/2)=-\sin(\pi p/2)\),
\[
\int_{\mathbb R}\chi(\eta)|\eta|^p e^{-iz\eta}\,d\eta
=2\Gamma(p+1)\bigl(-\sin(\pi p/2)\bigr)|z|^{-p-1}+o\bigl(|z|^{-p-1}\bigr)
\quad(|z|\to\infty).
\tag{3.14}
\]
For \(p\in(2,4)\) we have \(\pi p/2\in(\pi,2\pi)\), hence \(\sin(\pi p/2)<0\), so \(-\sin(\pi p/2)>0\); the coefficient in (3.14) is positive.

**Combination.** Inserting (3.10) and (3.14) into (3.8), and (3.8) into (3.6), gives
\[
2\pi\Phi_p(z)=-2\Gamma(p+1)\bigl(-\sin(\pi p/2)\bigr)|z|^{-p-1}
+O\bigl(|z|^{-(p+1+\delta_2)}\bigr),
\tag{3.16}
\]
where \(\delta_2:=\min(\delta_1,1)>0\) (and the Schwartz terms are absorbed). Dividing by \(2\pi\) gives (3.3) with \(C_p\) as in (3.2) and \(\delta_p=\min(\delta_2,1)\).

Finally, \(\Phi_p\) is continuous on \(\mathbb R\) (dominated convergence in (3.1)). Together with (3.3), this gives a global bound (3.4) (for \(|z|\ge1\) use (3.3); for \(|z|\le1\) use continuity). This proves Lemma 1. \(\square\)

---

## 4. Proof of Theorem 1

Fix \(s\in(1,2)\) and set \(p:=2s\in(2,4)\). For \(t>0\) put
\[
g_t(\xi):=e^{-t|\xi|^{p}},\qquad
\widehat g_t(y):=\frac{1}{2\pi}\int_{\mathbb R}e^{-t|\xi|^p}e^{-iy\xi}\,d\xi,\quad y\in\mathbb R.
\tag{4.1}
\]
The change of variables \(\xi=t^{-1/p}\eta\) gives
\[
\widehat g_t(y)=t^{-1/p}\Phi_p\bigl(y\,t^{-1/p}\bigr),
\tag{4.2}
\]
with \(\Phi_p\) as in (3.1). By Lemma 1, \(\widehat g_t\in L^1(\mathbb R)\) (indeed \(|\widehat g_t(y)|\le A_p t^{-1/p}(1+|y|t^{-1/p})^{-(p+1)}\)). Also \(g_t\in L^1(\mathbb R)\) and \(\sum_{m\in\mathbb Z}g_t(m)<\infty\) (super-exponential decay since \(p>2>1\)).

Apply Poisson summation (F1) to \(h_x(\xi):=g_t(\xi)e^{ix\xi}\). Since \(\widehat{h_x}(y)=\widehat g_t(y-x)\), we get, for every \(x\in\mathbb R\),
\[
\sum_{m\in\mathbb Z}e^{-t|m|^{p}}e^{imx}
=2\pi\sum_{n\in\mathbb Z}\widehat g_t(2\pi n-x).
\tag{4.3}
\]
At \(x=\pi\), (4.3) and evenness of \(\widehat g_t\) give
\[
k_s(t,\pi)=\frac1{2\pi}\sum_{m\in\mathbb Z}e^{-t|m|^p}e^{im\pi}
=\sum_{n\in\mathbb Z}\widehat g_t\bigl((2n-1)\pi\bigr)
=2\sum_{n=1}^{\infty}\widehat g_t\bigl((2n-1)\pi\bigr).
\tag{4.4}
\]
Using (4.2) and dividing by \(t\),
\[
\frac{k_s(t,\pi)}{t}
=2\,t^{-1-1/p}\sum_{n=1}^{\infty}\Phi_p\bigl((2n-1)\pi\,t^{-1/p}\bigr).
\tag{4.5}
\]

We take \(t\downarrow0\) in (4.5) by dominated convergence on \(n\ge1\). Fix \(n\ge1\) and put \(z_{n,t}:=(2n-1)\pi t^{-1/p}\). As \(t\downarrow0\), \(z_{n,t}\to+\infty\), so Lemma 1 yields
\[
t^{-1-1/p}\Phi_p(z_{n,t})
=-C_p\,t^{-1-1/p}\,z_{n,t}^{-(p+1)}+o(1)
=-C_p\,\bigl[(2n-1)\pi\bigr]^{-(p+1)}+o(1),
\tag{4.6}
\]
because \(t^{-1-1/p}(t^{1/p})^{p+1}=1\). For domination, note that for \(0<t\le1\) and \(n\ge1\), \(z_{n,t}\ge\pi>0\), so (3.4) gives
\[
\bigl|t^{-1-1/p}\Phi_p(z_{n,t})\bigr|
\le A_p\,t^{-1-1/p}\bigl(1+z_{n,t}\bigr)^{-(p+1)}
\le A'_p\,\bigl[(2n-1)\pi\bigr]^{-(p+1)},
\tag{4.7}
\]
and this is summable in \(n\ge1\) because \(p+1>1\). Hence dominated convergence is legitimate and gives
\[
\lim_{t\downarrow0}\frac{k_s(t,\pi)}{t}
=-2C_p\,\pi^{-(p+1)}\sum_{n=1}^{\infty}(2n-1)^{-(p+1)}
=-2C_p\,\pi^{-(p+1)}\bigl(1-2^{-(p+1)}\bigr)\zeta(p+1).
\tag{4.8}
\]
Substituting \(C_p=\Gamma(p+1)(-\sin(\pi p/2))/\pi\) and \(p=2s\) yields
\[
\lim_{t\downarrow0}\frac{k_s(t,\pi)}{t}
=-\frac{2\Gamma(2s+1)(-\sin(\pi s))}{\pi^{\,2s+2}}
\bigl(1-2^{-2s-1}\bigr)\zeta(2s+1)=-K(s),
\tag{4.9}
\]
which is (0.3). Since \(K(s)>0\), (0.4) follows immediately by choosing \(t_s>0\) so small that \(|k_s(t,\pi)/t+K(s)|<K(s)/2\) for \(0<t<t_s\) (then \(k_s(t,\pi)<-(K(s)/2)t<0\)). This proves Theorem 1. \(\square\)

---

## 5. Consequences, special values and relation to Part XVII

1. **Antipodal negativity for every \(1<s<2\) (open edge of Part XVII).** Before this note, Part XVII proved only that \(k_s(t,\cdot)\) is negative somewhere for \(s>1\); it explicitly did not claim negativity at \(z=\pi\) for all \(1<s<2\). Theorem 1 proves the stronger local statement \(k_s(t,\pi)<0\) for all sufficiently small \(t>0\), for every \(s\in(1,2)\), with the exact slope \(-K(s)\).

2. **Explicit values.** 
   * \(s=\frac32\): \(K(\frac32)=\frac{1}{8\pi}\) (formula (0.5)).
   * More generally, if \(s=\frac{p}{2}\) with \(p\in(2,4)\):
     \[
     K(s)=\frac{2\Gamma(p+1)(-\sin(\pi p/2))}{\pi^{p+2}}(1-2^{-p-1})\zeta(p+1).
     \]
   * Near the endpoint \(s\downarrow1\), \(K(s)\to0\) (consistent with \(k_1(t,\pi)>0\) for the positive heat kernel at \(s=1\)); near \(s\uparrow2\), \(K(s)\to0\) (consistent with the archived \(s\ge2\) regime, where the leading algebraic tail vanishes at the even integer \(p=4\) and the sign is not governed by the \(|z|^{-p-1}\) singularity). The theorem makes no statement at the endpoints \(s=1,2\).

3. **Consistency with positivity for \(0<s\le1\).** At \(s=1\), \(k_1(t,\pi)=(2\pi)^{-1}\vartheta_4(0,e^{-t})>0\) by Poisson summation (Gaussian); for \(s<1\), subordination gives a positive mixture of the heat kernels; no contradiction with (0.3) since \(K(s)\) is defined for \(s\in(1,2)\) and degenerates as \(s\downarrow1\).

4. **No claim of literature priority** is made, and no statement is made about complex zeros, about \(k_s(t,\pi)\) for \(s>2\), or about the sign at \(z\ne\pi\). Part XVII's result that \(k_s(t,\cdot)\) is negative somewhere for every \(s>1\) is not reproved or used here.

---

## 6. Numerical verification (`verify.py`, `verify_output.txt`)

All checks are deterministic (fixed parameters and grids, no randomness); they corroborate but do not replace the proof. `verify.py` performs 71 checks, in five groups:

1. **Coefficient algebra, positivity and special value.** Symbolic identity \(\cos(\pi(p+1)/2)=-\sin(\pi p/2)\); \(-\sin(\pi s)>0\), \(C_{2s}>0\) and \(K(s)>0\) on an \(s\)-grid in \((1,2)\); and \(K(3/2)=1/(8\pi)\) to 40-digit precision, both from (0.2) and from \(\Gamma(4),\zeta(4)=\pi^4/90\).
2. **Dirichlet-series collapse.** Check \(\sum_{n=1}^{N}(2n-1)^{-q}=(1-2^{-q})\zeta(q)+O(\text{tail})\) for \(q=3.25,3.5,4,4.5\) with explicit elementary tail bounds \(<10^{-10}\), confirming (4.8).
3. **Lemma 1 leading term by quadrature.** Compute \(\Phi_p(z)=\pi^{-1}\int_0^\infty e^{-\eta^p}\cos(z\eta)\,d\eta\) by adaptive quadrature for \(p=5/2,3,7/2\) at \(z=40,80\); check that \(\Phi_p(z)<0\), that \(\Phi_p(z)/(-C_p z^{-(p+1)})\to1\) (within \(1\%\) at \(z=80\) and improving from \(z=40\) to \(80\)), and \(\Phi_p(0)>0\).
4. **Theorem 1 asymptotics from the Fourier series.** For \(s\in\{1.05,1.25,1.5,1.75,1.95\}\) and \(t\in\{10^{-4},10^{-5},10^{-6}\}\), evaluate \(k_s(t,\pi)\) from (1.1) by direct summation (truncated where \(tm^{2s}>120\), tail \(<e^{-120}\)); check \(k_s(t,\pi)<0\) and \(k_s(t,\pi)/(-K(s)t)\to1\) as \(t\to0\) (within \(0.5\%\) at \(t=10^{-6}\)). For \(s=3/2\), check \(k_{3/2}(t,\pi)/(-t/(8\pi))\to1\) (within \(10^{-6}\) at \(t=10^{-6}\)).
5. **Endpoint \(s=1\) and large-\(t\) sanity.** \(k_1(t,\pi)>0\) on a \(t\)-grid via the positive theta/Poisson sum; \(k_s(t,\pi)\to1/(2\pi)>0\) as \(t\to\infty\) for \(s=1.25,1.5,1.75\) (checked at \(t=30\)); and a sign change between \(t=10^{-5}\) (negative) and \(t=30\) (positive) for \(s=1.1,1.5,1.9\).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 7. Minimality, hypotheses, limitations

* **Hypotheses used:** \(1<s<2\) (so \(p=2s\in(2,4)\)); smooth compactly supported cutoff; Poisson summation for \(L^1\) functions with \(L^1\) Fourier transform; elementary Gamma identity. No regularity of initial data, no equation beyond the definition (0.1) of the spectral fractional heat kernel, and no result of the collected volume except definitions and the open question cited in Section 1.
* **What is not proved / not claimed:** the sign of \(k_s(t,\pi)\) at large \(t\) or for \(s\notin(1,2)\); the exact second term of the expansion; the sign of \(\partial_t k_s(t,\pi)\); any statement for non-antipodal \(z\); any nonlinear or probabilistic interpretation. No literature-priority claim is made.
