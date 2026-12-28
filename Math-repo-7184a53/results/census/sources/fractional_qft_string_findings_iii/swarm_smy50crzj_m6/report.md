# N6 — One-loop obstruction between the spectral fractional scalar and an entire-kinetic (p-adic/nonlocal-string) scalar on the flat two-torus

**Swarm `smy50crzj`, member `m6`, direction `d6`.**

**Status.** Complete proof of the results below, with deterministic verification in
`verify.py` (saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`).
Imported classical and archival inputs are listed explicitly in §1 and in `sources.md`.

---

## 0. Summary

Let \(T^2=\mathbb R^2/(2\pi\mathbb Z)^2\), \(\tau\in\mathbb H\), \(y=\operatorname{Im}\tau>0\),
\(A>0\), with the flat metric
\[
g_{\tau,A}=\frac{A}{4\pi^2 y}\,|d\sigma^1+\tau\,d\sigma^2|^2
\]
of area \(A\). Let \(A_g=-\Delta_g\ge 0\) be the positive flat Laplacian and prime the
nonzero spectrum. We compare at one loop:

* the **spectral fractional scalar** with action
  \(S_s=\frac12\int_{T^2}\phi\,A_g^s\phi\,d\mu_g\), \(0<s<1\);
* the **entire-kinetic nonlocal/p-adic string scalar** with Euclidean action
  \(S_c=\frac12\int_{T^2}\phi\,e^{cA_g}\phi\,d\mu_g\), \(c>0\) (and its
  two-derivative partner \(A_g e^{cA_g}\)); the p-adic form factor
  \(p^{-\Box/2}=e^{-(\ln p/2)\Box}\) is of this entire type after a choice of
  Euclidean sign convention (see §1, (I6)).

The main conclusions are:

1. **Fractional side (imported exact determinant, restated for comparison).**
   For every \(s>0\),
   \[
   \det{}'\!\left(A_g^s\right)=\left(A\,y\,|\eta(\tau)|^4\right)^s ,
   \qquad
   Z_s^{(D)}(\tau,A)=\left(A\,y\,|\eta(\tau)|^4\right)^{-sD/2}\quad (D\text{ scalars}).
   \]
   The zeta function \(\zeta_{A_g^s}(w)=\zeta_{A_g}(sw)\) is regular at \(w=0\), with
   \(\zeta_{A_g^s}(0)=-1\) and
   \(\zeta_{A_g^s}'(0)=-s\log(Ay|\eta(\tau)|^4)\).
   The determinant is nonconstant in \(\tau\) and carries Weyl weight \(sD\).

2. **Entire kinetic: exact zeta obstruction.** For \(c>0\),
   \[
   \zeta_{e^{cA_g}}(w):=\sum_{(m,n)\ne(0,0)}e^{-wc\,\lambda_{m,n}}
   =\frac{A}{4\pi c\,w}
    \left(1+\sum_{(p,q)\ne(0,0)}
      e^{-\frac{A}{4ycw}|p-q\tau|^2}\right)-1 ,
   \qquad \operatorname{Re}w>0 ,
   \]
   where \(\lambda_{m,n}=\frac{4\pi^2}{A}\frac{|m\tau+n|^2}{y}\).
   Consequently, as \(w\to0^+\),
   \[
   \zeta_{e^{cA_g}}(w)=\frac{A}{4\pi c\,w}-1+O\!\left(e^{-\delta_\tau/(cw)}\right),
   \qquad \delta_\tau=\frac{A}{4y}\min_{(p,q)\ne(0,0)}|p-q\tau|^2>0 .
   \]
   Hence \(\zeta_{e^{cA_g}}\) is unbounded at \(w=0\) (a boundary pole; it has no
   regular value there), so the standard spectral zeta determinant
   \(\exp(-\zeta'(0))\) **does not exist**. Multiplying by a renormalization scale
   \(M^2\) does not cancel the pole. The Hadamard finite part is
   \(-\operatorname{FP}_{w=0}\zeta_{e^{cA_g}}'(w)=0\), giving the trivial
   modulus-independent value \(1\).

3. **Trace-log regularization makes the entire kinetic invisible.** On the flat
   torus all negative-integer spectral zeta values vanish:
   \[
   \zeta_{A_g}(-m)=0\qquad\text{for every integer }m\ge1 .
   \]
   Therefore, if one bypasses the above pole by the natural zeta-regularized
   trace-log prescription, then
   \[
   \log\det\nolimits_{\rm TL}(e^{cA_g})=c\,\zeta_{A_g}(-1)=0 ,
   \qquad
   \log\det\nolimits_{\rm TL}(A_g e^{cA_g})=-\zeta_{A_g}'(0)+c\,\zeta_{A_g}(-1)
   =\log\det{}' A_g .
   \]
   Thus the entire kinetic parameter \(c\) drops out completely; the pure entire
   kinetic gives \(1\), and the \(A_g e^{cA_g}\) kinetic gives the local \(s=1\)
   determinant \(\det'A_g\), never \((\det'A_g)^s\) for \(0<s<1\).

4. **Modular properties are incompatible.** At fixed area \(A\), the metrics
   \(g_{\gamma\tau,A}\) and \(g_{\tau,A}\) are isometric, so the fractional
   determinant is exactly modular invariant and the entire-kinetic formal mode sum
   is also invariant when defined. On the raw metric \(g_\tau:=g_{\tau,4\pi^2 y}\)
   (area \(4\pi^2y\), changing under modular transformations), the fractional
   determinant transforms multiplicatively with weight \(|c\tau+d|^{-2s}\), while
   the entire kinetic obeys the non-multiplicative relation
   \(\zeta_{e^{cA_g}}^{\rm raw}(\gamma\tau;w)
     =\zeta_{e^{cA_g}}^{\rm raw}(\tau;w|c\tau+d|^2)\).
   In particular the fractional Weyl/modular weight \(s\) cannot be reproduced by
   an entire kinetic operator, whose \(c\)-dependence is erased by
   \(\zeta_{A_g}(-m)=0\).

5. **Källén–Lehmann obstruction on flat space.** In Euclidean momentum
   \(z=p^2>0\), the fractional propagator has the exact positive Stieltjes
   representation
   \[
   z^{-s}=\frac{\sin\pi s}{\pi}\int_0^\infty\frac{u^{-s}}{z+u}\,du ,
   \qquad 0<s<1,
   \]
   i.e. positive Källén–Lehmann density \(\rho_s(u)=\frac{\sin\pi s}{\pi}u^{-s}\)
   and a branch cut on \(z\in(-\infty,0)\). The entire kinetic propagators
   \(G_c(z)=e^{-cz}\) and \(\widetilde G_c(z)=e^{-cz}/z\) admit **no** positive
   Stieltjes/Källén–Lehmann representation at all (even allowing a massless pole
   in the second case).

**Conclusion.** There is no exact one-loop map, at the level of either the
zeta-regularized torus partition function or the flat-space Källén–Lehmann
spectral representation, between the spectral fractional scalar with \(0<s<1\)
and an entire-kinetic nonlocal/p-adic scalar. The obstruction is explicit and
quantitative: a pole at \(w=0\) with residue \(A/(4\pi c)\), vanishing
negative-integer torus zeta values, and the impossibility of a positive
Stieltjes measure for an entire propagator. The only common point is the local
\(s=1\) case (with the two-derivative prefactor \(A_g e^{cA_g}\) under
trace-log regularization), which is not fractional.

Scope: this is a no-go for the free Gaussian flat-torus one-loop comparison
defined above. It does not rule out interacting models or non-Archimedean
(Bruhat–Tits tree) p-adic worldsheet constructions; see §7.

---

## 1. Definitions and imported inputs

### 1.1 Torus and spectral zeta

Write \(\tau=x+iy\) (\(y>0\)), \(\sigma=(\sigma^1,\sigma^2)\in[0,2\pi)^2\), and use the
metric \(g_{\tau,A}\) of §0. Its area is \(A\). The nonnegative Laplacian
\(A_g=-\Delta_g\) has eigenvalues
\[
\lambda_{m,n}=\lambda_{m,n}^{(\tau,A)}
=\frac{4\pi^2}{A}\,\frac{|m\tau+n|^2}{y},
\qquad (m,n)\in\mathbb Z^2\setminus\{(0,0)\},
\tag{1.1}
\]
and primed spectral zeta function
\[
\zeta_{A_g}(w)=\sideset{}{'}\sum_{m,n\in\mathbb Z}\lambda_{m,n}^{-w},
\qquad
\zeta_{A_g^s}(w)=\zeta_{A_g}(sw).
\tag{1.2}
\]
For \(\operatorname{Re}w>1\),
\[
\zeta_{A_g}(w)=\left(\frac{A}{4\pi^2}\right)^w E(\tau,w),
\qquad
E(\tau,w):=\sideset{}{'}\sum_{m,n\in\mathbb Z}\frac{y^w}{|m\tau+n|^{2w}} .
\tag{1.3}
\]
The Dedekind eta function is \(\eta(\tau)=e^{\pi i\tau/12}\prod_{n\ge1}(1-e^{2\pi i n\tau})\).

### 1.2 Imported facts (identified as such)

The following facts are used as black boxes; exact statements and sources are
collected in `sources.md`.

**(I1) Torus fractional determinant and Epstein–Eisenstein data** [archive II,
`smy4zfn80_m5`, eqs. (0.1), (2.1), (3.1), (1.3), (1.8); classical
Kronecker limit formula]. The series \(E(\tau,w)\) continues meromorphically with
\[
E(\tau,0)=-1,\qquad
\left.\partial_wE(\tau,w)\right|_{w=0}
=-\log\!\left(4\pi^2y\,|\eta(\tau)|^4\right),
\tag{1.4}
\]
\[
\pi^{-w}\Gamma(w)E(\tau,w)=\pi^{-(1-w)}\Gamma(1-w)E(\tau,1-w)
\tag{1.5}
\]
and \(E(\gamma\tau,w)=E(\tau,w)\) for \(\gamma\in\mathrm{SL}_2(\mathbb Z)\). Hence
\[
\det{}'\!\left(A_g^s\right)=\left(A\,y\,|\eta(\tau)|^4\right)^s
\qquad\text{for all }s>0,
\tag{1.6}
\]
and the raw/fixed-area modular transformations recorded in §2.3.

**(I2) Zeta determinant and spectral powers** [classical; archive II]. For a
positive operator with eigenvalues \(\lambda_n>0\),
\(\det_\zeta A=\exp(-\zeta_A'(0))\), and for the spectral power
\(\zeta_{A^s}(w)=\zeta_A(sw)\). We use the primed determinant on the nonconstant
modes.

**(I3) Poisson summation / Gaussian theta transformation** [classical].
For the lattice \(\Lambda=\mathbb Z+\tau\mathbb Z\) of covolume \(y\),
\[
\sum_{(m,n)\in\mathbb Z^2}e^{-\alpha|m\tau+n|^2}
=\frac{\pi}{\alpha y}
 \sum_{(p,q)\in\mathbb Z^2}e^{-\frac{\pi^2}{\alpha y^2}|p-q\tau|^2},
\qquad \alpha>0.
\tag{1.7}
\]
This is the standard two-dimensional Poisson formula; it will give the exact
heat-trace identity (3.2).

**(I4) Dedekind eta modular laws** [classical]:
\[
\eta(\tau+1)=e^{\pi i/12}\eta(\tau),\qquad
\eta(-1/\tau)=(-i\tau)^{1/2}\eta(\tau),
\]
and hence for \(\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\),
\(j(\gamma,\tau)=c\tau+d\),
\[
|\eta(\gamma\tau)|=|c\tau+d|^{1/2}|\eta(\tau)|,\qquad
\operatorname{Im}(\gamma\tau)=\frac{y}{|c\tau+d|^2}.
\tag{1.8}
\]

**(I5) Källén–Lehmann/Stieltjes representation** [classical Wightman/QFT].
A Euclidean propagator \(G(z)\), \(z=p^2>0\), has a positive Källén–Lehmann
representation if
\[
G(z)=\int_{[0,\infty)}\frac{d\rho(u)}{z+u}
\tag{1.9}
\]
for a positive Borel measure \(\rho\) with
\(\int(1+u)^{-1}d\rho(u)<\infty\). For a measure with density \(\rho(u)\) on
\((0,\infty)\), the density is recovered from the branch-cut discontinuity
\[
\rho(u)=-\frac{1}{\pi}\operatorname{Im}G(-u+i0).
\tag{1.10}
\]
The spectral fractional density for \(0<s<1\) is the classical fractional
Stieltjes representation already used in the archive [S2]; we reproduce its
one-line Beta-function proof in §4.1.

**(I6) Terminology: p-adic/nonlocal entire form factor** [archive I, `m8`
terminology map; p-adic string literature, e.g. Brekke–Freund–Olson–Witten].
The p-adic string effective kinetic form factor is
\(p^{-\Box/2}=\exp(-(\ln p/2)\Box)\), an entire function of \(\Box\). On a
Euclidean torus, with \(\Box\) represented by \(-A_g\), this is the entire
kinetic operator \(e^{cA_g}\) with \(c=\frac12\ln p>0\) (or its inverse for the
opposite sign convention; both signs are covered in §3.1). We import only this
terminology, not any dynamical p-adic string result.

All other statements in this report are proved below.

---

## 2. Fractional scalar: determinant, zeta values, modular and Weyl laws

### 2.1 Zeta values and determinant

From (1.3), (1.4) and (I2),
\[
\zeta_{A_g}(0)=E(\tau,0)=-1,
\tag{2.1}
\]
\[
\zeta_{A_g}'(0)
=\log\!\left(\frac{A}{4\pi^2}\right)E(\tau,0)
 +\left.\partial_wE(\tau,w)\right|_{w=0}
=-\log\!\left(A\,y\,|\eta(\tau)|^4\right).
\tag{2.2}
\]
Therefore \(\det'(A_g)=\exp(-\zeta_{A_g}'(0))=Ay|\eta(\tau)|^4\), and by (I2),
\[
\det{}'\!\left(A_g^s\right)=\exp\!\bigl(-s\zeta_{A_g}'(0)\bigr)
=\left(A\,y\,|\eta(\tau)|^4\right)^s .
\tag{2.3}
\]
For \(D\) real scalar components the oscillator partition function is
\[
Z_s^{(D)}(\tau,A)=\left[\det{}'\!\left(A_g^s\right)\right]^{-D/2}
=\left(A\,y\,|\eta(\tau)|^4\right)^{-sD/2}.
\tag{2.4}
\]
This is a restatement of the imported identity (I1); no re-proof of the
Kronecker limit formula is attempted.

### 2.2 Trivial zeros of the torus spectral zeta

**Proposition 2.1.** For every \(\tau\in\mathbb H\), \(A>0\) and every integer
\(m\ge1\),
\[
\zeta_{A_g}(-m)=0 .
\tag{2.5}
\]

**Proof.** Use (1.3) and the functional equation (1.5) rewritten as
\[
E(\tau,w)=\pi^{2w-1}\frac{\Gamma(1-w)}{\Gamma(w)}E(\tau,1-w).
\tag{2.6}
\]
At \(w=-m\) with \(m\ge1\), \(\Gamma(w)=\Gamma(-m)\) has a pole, so
\(1/\Gamma(-m)=0\), while \(E(\tau,m+1)\) is absolutely convergent
(\(\operatorname{Re}(m+1)=m+1\ge2>1\)) and finite. Hence \(E(\tau,-m)=0\), and
\(\zeta_{A_g}(-m)=(A/4\pi^2)^{-m}E(\tau,-m)=0\). ∎

Equivalently, the heat trace of \(A_g\) is
\(K_{A_g}(t)=\sum'e^{-t\lambda_{m,n}}=\frac{A}{4\pi t}-1+O(e^{-\delta/t})\),
which has only the \(t^{-1}\) and \(t^0\) terms; Mellin transformation then gives
poles of \(\zeta_{A_g}\) only at \(w=1\) and \(w=0\), hence trivial zeros at all
negative integers. This is consistent with (2.5) and will be used again in §3.

### 2.3 Modular and Weyl transformations

Let \(\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\),
\(j=c\tau+d\).

**(a) Raw metric.** The raw metric \(g_\tau:=g_{\tau,4\pi^2y}\) has area
\(4\pi^2y\). Under \(\gamma\), put \(y_\gamma:=\operatorname{Im}(\gamma\tau)
=y/|j|^2\); the raw metric at \(\gamma\tau\) is the metric
\(g_{\gamma\tau}:=g_{\gamma\tau,4\pi^2y_\gamma}\) of area \(4\pi^2y_\gamma\).
From (1.1) the spectra satisfy the exact mode map
\[
\lambda_{m,n}^{(\gamma\tau,\,4\pi^2y_\gamma)}
=|j|^2\,\lambda_{m',n'}^{(\tau,\,4\pi^2y)},\qquad
(m',n')=(ma+nc,\;mb+nd),
\tag{2.7}
\]
where the integer matrix has determinant \(ad-bc=1\), hence \((m,n)\mapsto(m',n')\)
is a bijection of \(\mathbb Z^2\). Therefore the fractional zeta function obeys
\[
\zeta_{A_{g_{\gamma\tau}}^s}(w)=|j|^{-2sw}\zeta_{A_{g_\tau}^s}(w)
\quad(\operatorname{Re}w\ \text{large}),
\tag{2.8}
\]
and by analytic continuation at \(w=0\),
\[
\det{}'\!\left(A_{g_{\gamma\tau}}^s\right)
=|j|^{-2s}\det{}'\!\left(A_{g_\tau}^s\right),
\qquad
Z_s^{{\rm raw},(D)}(\gamma\tau)=|c\tau+d|^{sD}Z_s^{{\rm raw},(D)}(\tau).
\tag{2.9}
\]
This reproduces the archived raw-metric anomaly with \(D\) components.

**(b) Fixed area.** For fixed \(A\), (1.1) and the same bijection give
\[
\lambda_{m,n}^{(\gamma\tau,A)}=\lambda_{m',n'}^{(\tau,A)},
\tag{2.10}
\]
so the fixed-area fractional determinant and partition function are exactly
modular invariant:
\[
\det{}'\!\left(A_{g_{\gamma\tau,A}}^s\right)
=\det{}'\!\left(A_{g_{\tau,A}}^s\right),
\qquad
Z_s^{(D)}(\gamma\tau,A)=Z_s^{(D)}(\tau,A).
\tag{2.11}
\]
This also follows from (2.3) and (1.8) because \(y_\gamma|\eta(\gamma\tau)|^4
=y|\eta(\tau)|^4\).

**(c) Constant Weyl scaling.** For \(g\mapsto\lambda^2g\) at fixed modulus
(\(A\mapsto\lambda^2A\)), each eigenvalue scales by \(\lambda^{-2}\). From
(2.3),
\[
\det{}'\!\left(A_{\lambda^2g}^s\right)=\lambda^{2s}\det{}'\!\left(A_g^s\right),
\qquad
Z_s^{(D)}(\lambda^2g)=\lambda^{-sD}Z_s^{(D)}(g).
\tag{2.12}
\]
Including the archived zero-mode Jacobian \(A^{D/2}\) (I1/[S1]) gives
\[
Z_{s,\rm full}^{(D)}=A^{D/2}\left(Ay|\eta(\tau)|^4\right)^{-sD/2},
\qquad
Z_{s,\rm full}^{(D)}(\lambda^2g)=\lambda^{D(1-s)}Z_{s,\rm full}^{(D)}(g),
\tag{2.13}
\]
i.e. the constant Weyl weight \(D(1-s)\) in the scale factor \(\lambda\)
(\(D(1-s)/2\) for \(\lambda^2=c\)), matching [S1] eq. (0.6).

---

## 3. Entire kinetic operator \(e^{cA_g}\): exact zeta obstruction

### 3.1 The exact zeta identity

Let \(c>0\), and define the primed spectral zeta function of the positive
entire-kinetic operator \(e^{cA_g}\) by
\[
\zeta_c(w):=\sideset{}{'}\sum_{m,n\in\mathbb Z}
\left(e^{c\lambda_{m,n}}\right)^{-w}
=\sideset{}{'}\sum_{m,n\in\mathbb Z}e^{-wc\,\lambda_{m,n}},
\qquad \operatorname{Re}w>0.
\tag{3.1}
\]
The series converges absolutely and defines a holomorphic function on
\(\operatorname{Re}w>0\). (Adding the constant zero mode gives \(+1\); this does
not affect the pole below.)

**Proposition 3.1 (exact Poisson/zeta identity).** For all \(c>0\) and
\(\operatorname{Re}w>0\),
\[
\boxed{\;
\zeta_c(w)
=\frac{A}{4\pi c\,w}
 \left(1+\sum_{(p,q)\in\mathbb Z^2\setminus\{(0,0)\}}
 e^{-\frac{A}{4ycw}\,|p-q\tau|^2}\right)-1 .
\;}
\tag{3.2}
\]

**Proof.** Put \(t=cw\) (so \(\operatorname{Re}t>0\)) and
\(\alpha=\frac{4\pi^2t}{Ay}>0\). Then
\(t\lambda_{m,n}=\alpha|m\tau+n|^2\). Poisson summation (1.7) gives the full
heat trace
\[
\sum_{(m,n)\in\mathbb Z^2}e^{-t\lambda_{m,n}}
=\sum_{m,n}e^{-\alpha|m\tau+n|^2}
=\frac{\pi}{\alpha y}\sum_{p,q}e^{-\frac{\pi^2}{\alpha y^2}|p-q\tau|^2}.
\]
Since \(\pi/(\alpha y)=A/(4\pi t)\) and
\(\pi^2/(\alpha y^2)=A/(4ty)\), subtracting the zero mode \(1\) yields
\[
\sum_{(m,n)\ne(0,0)}e^{-t\lambda_{m,n}}
=\frac{A}{4\pi t}
 \sum_{p,q}e^{-\frac{A}{4ty}|p-q\tau|^2}-1 .
\]
Setting \(t=cw\) and separating \((p,q)=(0,0)\) gives (3.2). ∎

### 3.2 Pole, non-existence of the zeta determinant, and finite part

**Corollary 3.2 (boundary pole and no spectral zeta determinant).**
Let \(0<A<\infty\), \(c>0\), \(\tau\in\mathbb H\). As \(w\to0^+\),
\[
\zeta_c(w)=\frac{A}{4\pi c\,w}-1+O\!\left(e^{-\delta_\tau/(cw)}\right),
\qquad
\delta_\tau:=\frac{A}{4y}\min_{(p,q)\ne(0,0)}|p-q\tau|^2>0.
\tag{3.3}
\]
Consequently:

1. \(\lim_{w\to0^+}\zeta_c(w)=+\infty\); \(\zeta_c\) has no finite value at
   \(w=0\). In particular the standard zeta determinant
   \(\det_\zeta(e^{cA_g})=\exp(-\zeta_c'(0))\) is undefined because
   \(\zeta_c\) is not regular (not even finite) at \(w=0\).
2. If a renormalization scale \(M>0\) is introduced, the operator
   \(M^2e^{cA_g}\) has zeta function \(M^{-2w}\zeta_c(w)\), which still has the
   boundary pole \(A/(4\pi cw)\) and is not regular at \(0\); multiplying by a
   constant cannot remove the obstruction.
3. Along \(w\to0^+\), the finite part of \(\zeta_c(w)\) is \(-1\), and every
   derivative of the remainder \(O(e^{-\delta_\tau/(cw)})\) tends to zero faster
   than any power of \(w\). Hence the Hadamard finite part of \(-\zeta_c'(w)\)
   is \(0\), so the finite-part prescription assigns the modulus- and
   \(c\)-independent value
   \[
   \det\nolimits^{\rm FP}(e^{cA_g})=1 .
   \tag{3.4}
   \]
4. For \(c<0\) (write \(c=-\gamma\), \(\gamma>0\)) the operator \(e^{-\gamma A_g}\)
   has eigenvalues in \((0,1)\), and for every \(w>0\) the zeta series is
   \(\sum'e^{w\gamma\lambda_{m,n}}\), whose terms tend to \(+\infty\); it
   diverges for every \(w>0\). Thus no zeta function exists at all.

**Proof.** From (3.2) and positivity of the dual terms, for \(w>0\) the dual
sum is a convergent Gaussian theta sum. As \(w\to0^+\), the quadratic form
\(a_{pq}:=\frac{A}{4y}|p-q\tau|^2\ge\delta_\tau\) grows at infinity, so the
dual sum is \(O(e^{-\delta_\tau/(cw)})\): split the finitely many modes with
\(a_{pq}\le2\delta_\tau\) (each term \(\le e^{-\delta_\tau/(cw)}\)) from the
rest, whose terms are bounded by integrating \(e^{-a/(cw)}\) against the
lattice counting function \(O(a)\) in two dimensions, giving
\(O((cw)^2e^{-2\delta_\tau/(cw)})\). Multiplying the dual sum by
\(A/(4\pi cw)\) gives (3.3). Statements 1–3 follow immediately; for statement 3,
differentiating the dual exponential term gives a factor
\(O(w^{-2})e^{-\delta_\tau/(cw)}\), which still vanishes faster than any power
as \(w\to0^+\). Statement 4 is immediate. ∎

**Remark 3.3 (spectral zeta of \(A_ge^{cA_g}\)).** For the common nonlocal-string
kinetic \(A_g e^{cA_g}\) the same phenomenon occurs: for \(\operatorname{Re}w>0\),
\[
\zeta_{A_ge^{cA_g}}(w)
=\sideset{}{'}\sum_{m,n}\lambda_{m,n}^{-w}e^{-wc\lambda_{m,n}}
\]
is holomorphic in \(\operatorname{Re}w>0\), but as \(w\to0^+\) the modes with
\(\lambda\lesssim (wc)^{-1}\) give a divergent integral
\(\frac{A}{4\pi}\int_0^{(wc)^{-1}}\lambda^{-w}e^{-wc\lambda}d\lambda
\sim \frac{A}{4\pi c w}\), so it is again unbounded at \(w=0\) and has no
standard zeta determinant. We do not need a sharper expansion of this zeta
function; the trace-log prescription below covers this kinetic.

### 3.3 Trace-log regularization: the entire kinetic is invisible

Even if one refuses the spectral zeta of the entire-kinetic operator and uses the
standard zeta-regularized trace-log prescription, the flat-torus trivial zeros
(2.5) make the entire kinetic trivial.

**Definition 3.4 (trace-log prescription).** For a positive spectral family
\(f_\alpha(A_g)\) with \(\log f_\alpha(A_g)=\log f_0(A_g)+\alpha\,h(A_g)\),
where \(h\) is a polynomial with \(h(0)=0\), define
\[
\log\det\nolimits_{\rm TL} f_\alpha(A_g)
:=\log\det f_0(A_g)
 +\alpha\,\mathrm{Tr}_{\rm reg}\,h(A_g),
\qquad
\mathrm{Tr}_{\rm reg}A_g^m:=\zeta_{A_g}(-m)\quad(m\ge1).
\tag{3.5}
\]
This is the usual analytic continuation of \(\sum'\log f_\alpha(\lambda_n)\)
using the spectral zeta of \(A_g\).

**Proposition 3.5.** For every \(c>0\),
\[
\det\nolimits_{\rm TL}(e^{cA_g})=1,
\qquad
\det\nolimits_{\rm TL}(A_g e^{cA_g})=\det{}'A_g=Ay|\eta(\tau)|^4 .
\tag{3.6}
\]
More generally, for every polynomial \(h\) with \(h(0)=0\),
\[
\det\nolimits_{\rm TL}\bigl(A_g e^{h(A_g)}\bigr)=\det{}'A_g,
\qquad
\det\nolimits_{\rm TL}\bigl(e^{h(A_g)}\bigr)=1 .
\tag{3.7}
\]

**Proof.** By Proposition 2.1, \(\mathrm{Tr}_{\rm reg}A_g^m=\zeta_{A_g}(-m)=0\)
for every \(m\ge1\). Thus the entire \(h(A_g)\) term contributes zero in (3.5).
For \(e^{cA_g}\), take \(f_0=1\) and \(h(A)=cA\); for \(A_ge^{cA_g}\), take
\(f_0=A_g\) and \(h(A)=cA\). ∎

**Consequence.** Under trace-log regularization the entire kinetic parameter
\(c\) is completely invisible at one loop: the pure p-adic entire kinetic gives
the constant \(1\), and \(A_ge^{cA_g}\) gives the local \(s=1\) determinant
\((\det'A_g)\), independent of \(c\). Neither can equal the fractional
determinant \((\det'A_g)^s\) with \(0<s<1\), since \(\det'A_g>1\) (for example,
at \(\tau=i,A=4\pi^2\), \(\det'A_g=4\pi^2|\eta(i)|^4=13.75037\ldots\)).

### 3.4 Modular behaviour of the entire kinetic

**Proposition 3.6 (raw modular scaling is not multiplicative).**
With the raw metric \(g_\tau=g_{\tau,4\pi^2y}\), for every \(\gamma\in\mathrm{SL}_2(\mathbb Z)\),
\[
\zeta_c^{\rm raw}(\gamma\tau;w)
=\zeta_c^{\rm raw}(\tau;\,w\,|c\tau+d|^2),
\qquad \operatorname{Re}w>0 .
\tag{3.8}
\]
At fixed area \(A\), the spectra of \(A_{g_{\tau,A}}\) and
\(A_{g_{\gamma\tau,A}}\) coincide (2.10), hence the entire-kinetic mode sum
\(\zeta_c(w)\) is also invariant under \(\gamma\) wherever it converges.
In particular the entire kinetic has no multiplicative modular weight at the
raw metric and, at fixed area, has no modulus-dependent zeta determinant at all
(absent by §3.2, and trivial under (3.6)).

**Proof.** Raw metric eigenvalues satisfy (2.7):
\(\lambda_{m,n}^{(\gamma\tau,\,4\pi^2y_\gamma)}
=|j|^2\lambda_{m',n'}^{(\tau,\,4\pi^2y)}\). Therefore
\[
\zeta_c^{\rm raw}(\gamma\tau;w)
=\sum' e^{-wc|j|^2\lambda_{m',n'}}
=\zeta_c^{\rm raw}(\tau;w|j|^2),
\]
which is (3.8). The fixed-area statement is (2.10). ∎

Compare (3.8) with the fractional multiplicative law (2.8):
\(\zeta_{A^s}^{\rm raw}(\gamma\tau;w)=|j|^{-2sw}\zeta_{A^s}^{\rm raw}(\tau;w)\).
The fractional operator has a homogeneous modular weight; the entire kinetic
operator has no such weight, and its spectral zeta is not even regular at
\(w=0\).

---

## 4. Källén–Lehmann branch cut versus entire propagator

We work on flat Euclidean space with momentum squared \(z=p^2>0\).

### 4.1 Fractional scalar: positive branch-cut continuum

**Proposition 4.1.** For \(0<s<1\),
\[
G_s(z):=z^{-s}=\frac{\sin\pi s}{\pi}\int_0^\infty\frac{u^{-s}}{z+u}\,du ,
\qquad z>0.
\tag{4.1}
\]
Thus \(G_s\) has the positive Källén–Lehmann density
\(\rho_s(u)=\frac{\sin\pi s}{\pi}u^{-s}\) on \(u\in(0,\infty)\), and the
branch-cut discontinuity is
\[
\rho_s(u)=-\frac{1}{\pi}\operatorname{Im}G_s(-u+i0)
=\frac{\sin\pi s}{\pi}u^{-s}>0.
\tag{4.2}
\]

**Proof.** Substitute \(u=zt/(1-t)\):
\[
\int_0^\infty\frac{u^{-s}}{z+u}du
=z^{-s}\int_0^1 t^{-s}(1-t)^{s-1}dt
=z^{-s}B(1-s,s)
=z^{-s}\frac{\pi}{\sin\pi s},
\]
using \(B(1-s,s)=\Gamma(1-s)\Gamma(s)=\pi/\sin(\pi s)\). For the branch cut,
\((-u+i0)^{-s}=u^{-s}e^{-i\pi s}=u^{-s}(\cos\pi s-i\sin\pi s)\). ∎

This is the flat-space Källén–Lehmann branch-cut continuum already used in the
archive [S2]; it is included to make the comparison explicit.

### 4.2 Entire kinetic: no positive Källén–Lehmann representation

**Lemma 4.2 (Stieltjes endpoint limits).** Let \(\rho\) be a positive Borel
measure on \([0,\infty)\) with
\(\int_{[0,\infty)}(1+u)^{-1}d\rho(u)<\infty\), and let
\[
G(z)=\int_{[0,\infty)}\frac{d\rho(u)}{z+u},\qquad z>0.
\]
Then
\[
\lim_{z\to0^+}z\,G(z)=\rho(\{0\}),
\qquad
\lim_{z\to\infty}z\,G(z)=\rho([0,\infty))
\tag{4.3}
\]
(the second limit may be \(+\infty\)).

**Proof.** For every \(u\ge0\), \(0\le z/(z+u)\le1\). As \(z\to0^+\), \(z/(z+u)\to0\)
for \(u>0\) and \(z/(z+0)=1\). Since
\(zG(z)=\int_{[0,\infty)}\frac{z}{z+u}d\rho(u)\), for \(0<z<z_0\) the integrand
is bounded by \(z_0/(z_0+u)\), which is \(\rho\)-integrable because
\(\int(1+u)^{-1}d\rho<\infty\); dominated convergence therefore gives the first
limit. Monotone convergence gives the second because \(z/(z+u)\uparrow1\) as
\(z\to\infty\) for every \(u\ge0\). ∎

**Proposition 4.3 (entire kinetic has no positive KL representation).**
Let \(c>0\).

(i) \(G_c(z)=e^{-cz}\) admits no representation (1.9) with a positive measure
\(\rho\) satisfying \(\int(1+u)^{-1}d\rho<\infty\).

(ii) \(\widetilde G_c(z)=e^{-cz}/z\) admits no representation
\[
\frac{e^{-cz}}{z}=\frac{a_0}{z}+\int_{(0,\infty)}\frac{d\rho(u)}{z+u},
\qquad a_0\ge0,
\tag{4.4}
\]
with a positive measure \(\rho\) satisfying \(\int(1+u)^{-1}d\rho<\infty\).
(Thus even allowing a massless pole does not help.)

**Proof.** (i) If \(G_c(z)=\int d\rho(u)/(z+u)\), then
\(zG_c(z)=ze^{-cz}\to0\) as \(z\to0^+\) and as \(z\to\infty\). By (4.3),
\(\rho(\{0\})=0\) and \(\rho([0,\infty))=0\), hence \(\rho=0\), contradicting
\(G_c(z)>0\).

(ii) If (4.4) holds, then \(z\widetilde G_c(z)=e^{-cz}
=a_0+\int_{(0,\infty)}\frac{z}{z+u}d\rho(u)\). As \(z\to0^+\), the integral
tends to \(0\) because \(\rho\) lives on \((0,\infty)\) and
\(\int(1+u)^{-1}d\rho<\infty\) (dominated convergence), while \(e^{-cz}\to1\);
hence \(a_0=1\). As \(z\to\infty\), monotone convergence gives
\(\int_{(0,\infty)}\frac{z}{z+u}d\rho\to\rho((0,\infty))\), so the right-hand
side tends to \(1+\rho((0,\infty))\ge1\), contradicting \(e^{-cz}\to0\).
∎

**Corollary 4.4.** Under the residue identity (1.10), the entire propagators
\(e^{-cz}\) and \(e^{-cz}/z\) have zero discontinuity across the negative real
axis away from \(z=0\), in contrast to the positive density (4.2). On the
Lorentzian side, the entire kinetic cannot possess a positive
Källén–Lehmann spectral representation (with or without a massless pole): the
growth of \(e^{-cz}\) at infinity (\(e^{+c|z|}\) for \(z=-|z|\)) is incompatible
with any positive spectral measure. This is a second, independent obstruction
from the torus zeta pole.

---

## 5. Main no-go theorem

**Theorem 5.1 (one-loop no-go).** Fix \(0<s<1\), \(c>0\), \(D\ge1\), \(\tau\in\mathbb H\),
\(A>0\). Compare:

* the spectral fractional scalar partition function
  \(Z_s^{(D)}(\tau,A)=\left(Ay|\eta(\tau)|^4\right)^{-sD/2}\) (finite, exact
  zeta determinant (2.3));
* an entire-kinetic nonlocal/p-adic scalar with kinetic \(e^{cA_g}\) or
  \(A_ge^{cA_g}\).

Then the following obstructions hold simultaneously:

1. **Spectral zeta regularization.** For \(e^{cA_g}\), the primed spectral zeta
   function obeys (3.3) and is unbounded at \(w=0\) with boundary pole residue
   \(A/(4\pi c)\) (or \(DA/(4\pi c)\) for \(D\) components). Hence no standard
   zeta-regularized one-loop partition function exists. The \(A_ge^{cA_g}\)
   kinetic has the same pole behaviour (Remark 3.3).
2. **Finite-part regularization.** For \(e^{cA_g}\), the finite-part determinant
   is \(1\), independent of \(c\) and \(\tau\). For any polynomial
   \(h\) with \(h(0)=0\), the trace-log prescription gives
   \(\det_{\rm TL}(A_ge^{h(A_g)})=\det'A_g\) and
   \(\det_{\rm TL}(e^{h(A_g)})=1\), independent of \(c\); these coincide with
   the fractional determinant \((Ay|\eta(\tau)|^4)^s\) only at \(s=1\) (and only
   for the \(A_g e^{h}\) prefactor, whose \(s=1\) value is \(\det'A_g\)); they
   never reproduce the \(s\)-power or the \(s\)-dependent Weyl weight.
3. **Modular/Weyl weights.** At fixed area, the fractional determinant is
   modular invariant with exact \(s\)-dependent constant Weyl weight; on the raw
   metric it has multiplicative weight \(|c\tau+d|^{-2s}\). The entire kinetic
   has the non-multiplicative raw relation (3.8), no regular zeta determinant,
   and at fixed area its trace-log value is \(c\)-independent and equals either
   \(1\) or the local \(s=1\) determinant. Thus no modular or Weyl covariant
   identification with the fractional partition function exists for \(0<s<1\).
4. **Källén–Lehmann/unitarity.** On flat space, the fractional propagator has
   the positive branch-cut density (4.2), while the entire propagators
   \(e^{-cz}\) and \(e^{-cz}/z\) admit no positive Källén–Lehmann
   representation (Proposition 4.3).

Therefore there is **no exact one-loop map** between the spectral fractional
worldsheet scalar with \(0<s<1\) and an entire-kinetic nonlocal/p-adic string
scalar on a flat torus: the fractional theory has a canonical finite
determinant and a positive branch-cut spectral density, while the entire
kinetic fails zeta regularity, has trivial \(c\)-independent trace-log data,
and violates the Källén–Lehmann positivity bound. The only overlap is the local
point \(s=1\) with the two-derivative prefactor under the trace-log
prescription, which is outside the fractional range.

**Remark 5.2 (no accidental cancellation with \(D\)).** For \(D\) components the
fractional determinant is \((\det'A_g)^{sD}\); the entire kinetic pole residue is
\(DA/(4\pi c)\). No choice of integer \(D\ge1\) or \(c>0\) changes the
exponent \(s\) in the fractional determinant or creates a \(c\)-dependent
regular determinant on the entire side.

---

## 6. Numerical verification (summary of `verify.py`)

All checks are deterministic (`mpmath` at 50 decimal digits, fixed loops) and
are reproduced in `verify_output.txt`, ending in `ALL CHECKS PASSED` (55 checks,
0 failed). The script verifies:

* the Ewald representation of \(E(\tau,w)\) against direct summation, the
  Kronecker derivative \(\partial_wE(\tau,0)=-\log(4\pi^2y|\eta|^4)\), and the
  trivial-zero limits \(E(\tau,-m+\varepsilon)\to0\) for \(m=1,2,3\) at
  \(\tau=i\) and \(\tau=0.3+1.1i\);
* the fractional Stieltjes identity (4.1), the Beta identity
  \(B(1-s,s)=\pi/\sin\pi s\), and the branch-cut density (4.2);
* the Stieltjes limits for \(e^{-cz}\) and \(e^{-cz}/z\) and the vanishing
  negative-axis discontinuity;
* the exact Poisson heat-trace identity (3.2) on non-self-dual and self-dual
  tori, e.g. at \(\tau=0.3+1.1i,A=7.5,c=0.4\) the residue
  \(A/(4\pi c)=1.4920775914865\ldots\) and the finite-part constant \(-1\) are
  reproduced with flat remainders \(2.7\times10^{-22}\),
  \(4.0\times10^{-45}\), \(9.2\times10^{-40}\) for \(w=0.08,0.04,0.02\)
  (residue error \(<10^{-20}\) throughout);
* the exact unit-torus spectral zeta \(\zeta_{A}(z)=4\zeta(z)\beta(z)\) at
  \(\tau=i,A=4\pi^2\), its trivial zeros at \(-1,-2,-3\), the determinant
  \(\det'A=4\pi^2|\eta(i)|^4=13.7503716360\ldots\), the fractional power law
  \((A^s)\) determinant, and nonconstancy of \(\det'A\) with \(\tau\) at fixed
  area;
* the modular laws for \(S,T,ST\): eta/Im\(\,\tau\) laws, the exact eigenvalue
  map (2.7), the fractional raw weight \(|c\tau+d|^{-2s}\), fixed-area
  invariance, the entire formal relation (3.8) for \(S\), and the constant Weyl
  scaling \(\lambda^{2s}\) of the fractional determinant.

---

## 7. Scope, hypotheses, and open edges

* The entire-kinetic statements concern the explicit Euclidean flat-torus
  operator \(e^{cA_g}\) (and \(A_ge^{cA_g}\)) with \(c>0\), the flat-space shadow
  of \(p^{-\Box/2}\). They do not assert anything about interacting p-adic
  string amplitudes or about the Bruhat–Tits tree worldsheet model of
  Huang–Jepsen (arXiv:2604.00970), which is a different construction.
* The fractional determinant identity (1.6), the Epstein–Eisenstein data (1.4),
  and the raw/fixed-area modular laws are imported from the archived report
  `smy4zfn80_m5`; only the entire-kinetic zeta analysis, the trivial-zero
  consequences, the KL no-go, and the comparison are new here.
* For \(c<0\) the operator \(e^{cA_g}\) has no zeta function at any \(w>0\)
  (Corollary 3.2(4)); for \(c>0\) the zeta has the boundary pole (3.3). Thus no
  sign convention for the Euclidean entire kinetic rescues the one-loop
  determinant.
* Zero modes: throughout, primed determinants exclude the constant mode. The
  fractional zero-mode Jacobian and its Weyl weight are recalled in (2.13) from
  the archive; the entire kinetic zero mode has eigenvalue \(1\) and cannot cure
  the nonzero-mode pole.
* The KL obstruction is at the level of free two-point functions; it is a
  necessary condition, not a claim about interacting entire-kinetic models.

---

## References / sources

See `sources.md` for exact statements and bibliographic data. Key inputs:

* [S1] Archive `results/fractional_qft_string_findings_ii/swarm_smy4zfn80_m5/report.md`:
  flat-torus determinant, Epstein–Eisenstein Kronecker limit, modular anomaly.
* [S2] Archive `results/fractional_qft_string_findings/` (m2, m4, m8): fractional
  Källén–Lehmann density, reflection positivity threshold, p-adic/entire kinetic
  terminology.
* [C1]–[C4] Classical: Poisson summation; Epstein zeta functional equation;
  Kronecker limit; Dedekind eta laws; spectral zeta determinant.
* [C5] Classical: Källén–Lehmann/Stieltjes representation.
* [C6] Classical p-adic string references for the entire form factor
  \(p^{-\Box/2}\) (Brekke–Freund–Olson–Witten; Freund–Olson–Witten); used only
  for terminology. Full bibliographic data are in `sources.md`.
