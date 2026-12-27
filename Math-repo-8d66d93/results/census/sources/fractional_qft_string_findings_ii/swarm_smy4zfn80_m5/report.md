# Exact torus determinant and modular anomaly of the spectral fractional bosonic worldsheet

**Swarm `smy4zfn80`, member `m5`, direction `d1`.**

**Status.** Complete proofs of the results below, with deterministic numerical verification in `verify.py` (output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). Imported classical inputs are listed in §2 and detailed in `sources.md`.

---

## 0. Summary of results

Let \(T^2=\mathbb R^2/(2\pi\mathbb Z)^2\), let \(\tau\in\mathbb H\) (\(\tau=x+iy\), \(y=\operatorname{Im}\tau>0\)), and let \(g_{\tau,A}\) be the flat metric of area \(A>0\) in the conformal class of the lattice \(\mathbb Z+\tau\mathbb Z\). Let \(A_g=-\Delta_g\ge 0\) be the positive Laplacian and \(A_g^s\) its spectral fractional power on the non-constant modes. Then, for every \(s>0\),
\[
\boxed{\ \det{}'\!\left(A_{g_{\tau,A}}^s\right)
   =\left(A\,\tau_2\,|\eta(\tau)|^4\right)^s\ }
\tag{0.1}
\]
with \(\tau_2=y\) and Dedekind eta \(\eta(\tau)=e^{\pi i\tau/12}\prod_{n\ge1}(1-e^{2\pi i n\tau})\). This single exact identity resolves several distinct normalizations at once.

1. **Raw flat metric.**  For the metric written in the archived conventions, \(ds^2=|d\sigma^1+\tau\,d\sigma^2|^2\), the area is \(A=4\pi^2 y\). Hence
   \[
   \det{}'\!\left(A_{g_\tau}^s\right)=\left(4\pi^2 y^2|\eta(\tau)|^4\right)^s,
   \tag{0.2}
   \]
   not \((4\pi^2 y|\eta|^4)^s\). The latter is the determinant for a *fixed-area* representative of area \(4\pi^2\).

2. **Fixed-area partition.**  For \(A\) held fixed under the modular action, the one-loop oscillator partition of \(D\) scalar components,
   \[
   Z^{\rm osc}_{s,D}(\tau;A)=\det{}'\!\left(A_{g_{\tau,A}}^s\right)^{-D/2}
   =\left(A\,\tau_2\,|\eta(\tau)|^4\right)^{-sD/2},
   \tag{0.3}
   \]
   is exactly invariant under \(\mathrm{SL}_2(\mathbb Z)\).

3. **Raw-metric oscillator modular anomaly.**  Evaluating (0.3) on \(A=4\pi^2\tau_2\) (which changes under modular transformations) gives
   \[
   Z^{\rm raw}_{s,D}(\gamma\tau)
   =|c\tau+d|^{sD}\,Z^{\rm raw}_{s,D}(\tau),
   \qquad
   \gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z),
   \tag{0.4}
   \]
   while \(\tau\mapsto\tau+1\) has no anomaly.

4. **Zero-mode measure and relation to the Weyl anomaly.**  Including the standard ultralocal Gaussian measure on the noncompact target supplies the constant-mode Jacobian \(A^{D/2}\). The full (volume-normalized) partition is
   \[
   Z^{\rm full}_{s,D}(g_{\tau,A})
   =A^{D/2}\left(A\,\tau_2\,|\eta(\tau)|^4\right)^{-sD/2}.
   \tag{0.5}
   \]
   Under a constant Weyl rescaling \(g\mapsto c\,g\) (\(c>0\)),
   \[
   Z^{\rm full}_{s,D}(c\,g)
   =c^{\,D(1-s)/2}\,Z^{\rm full}_{s,D}(g),
   \tag{0.6}
   \]
   so the fractional scalar has constant Weyl weight \(D(1-s)/2\). On the raw metric,
   \[
   Z^{\rm full}_{s,D}(\gamma\cdot g_\tau)
   =|c\tau+d|^{\,D(s-1)}\,Z^{\rm full}_{s,D}(g_\tau).
   \tag{0.7}
   \]
   For \(D>0\), this is \(\mathrm{SL}_2(\mathbb Z)\)-invariant for every generated modular transformation if and only if \(s=1\). At fixed area \(A\), it is invariant for every \(s>0\), but its constant Weyl weight is nonzero unless \(s=1\).

5. **Source of the anomaly.**  The modular anomaly factor in (0.4), (0.7) is exactly the constant-Weyl anomaly evaluated on the conformal factor relating \(g_{\gamma\tau,A}\) and the fixed-area metric. Algebraically, the anomaly comes from the value \(E(\tau,0)=-1\) of the full Epstein–Eisenstein series.

6. **Twisted sectors are anomaly-free.**  For quasi-periodic boundary conditions with holonomy \(\alpha=(a,b)\notin\mathbb Z^2\), the shifted Epstein series \(E_\alpha\) satisfies \(E_\alpha(\tau,0)=0\). Consequently the twisted fractional determinant is independent of the area scale and is exactly modular covariant under the affine action \(\alpha\mapsto\alpha\Gamma^{-1}\pmod{\mathbb Z^2}\), with no modulus factor, for every \(s>0\).

7. **Compatibility with reflection positivity.**  Using the archived reflection-positivity theorem (imported, not re-proved), the fractional \(X\) covariance is reflection positive for \(0<s\le1\). Thus reflection positivity and fixed-area modular invariance coexist for \(0<s<1\). What fails for \(s\ne1\) is either the unnormalized raw-metric modular invariance, constant Weyl invariance (when the zero mode is included), or reflection positivity (for \(s>1\)).

---

## 1. Definitions and conventions

Write \(\tau=x+iy\), \(y>0\), and \(\sigma=(\sigma^1,\sigma^2)\in[0,2\pi)^2\). Define the flat metric
\[
g_{\tau,A}
 :=\frac{A}{4\pi^2 y}\,\bigl|d\sigma^1+\tau\,d\sigma^2\bigr|^2,
 \qquad A>0.
\tag{1.1}
\]
Its area is
\[
\operatorname{Area}(g_{\tau,A})
 =\frac{A}{4\pi^2 y}\cdot(2\pi)^2y=A,
\tag{1.2}
\]
and its complex modulus is \(\tau\). In particular,
\[
g_\tau:=g_{\tau,\,4\pi^2y}
\]
is the "raw" metric \(ds^2=|d\sigma^1+\tau d\sigma^2|^2\), whose area \(4\pi^2y\) depends on \(\tau\).

Let \(A_{g}:=-\Delta_g\) be the nonnegative Laplacian on real functions on the torus. Its eigenvalues are
\[
\lambda_{m,n}^{(\tau,A)}
 =\frac{4\pi^2}{A}\,\frac{|m\tau+n|^2}{y},
 \qquad (m,n)\in\mathbb Z^2\setminus\{(0,0)\}.
\tag{1.3}
\]
The spectral fractional operator \(A_g^s\) acts on the same eigenfunctions with eigenvalues \(\bigl(\lambda_{m,n}^{(\tau,A)}\bigr)^s\). We denote zeta-regularized primed determinants by \(\det'\).

For \(\operatorname{Re}w>1\), define the full nonholomorphic Epstein–Eisenstein series
\[
E(\tau,w):=\sideset{}{'}\sum_{m,n\in\mathbb Z}
 \frac{y^w}{|m\tau+n|^{2w}}.
\tag{1.4}
\]
For \(\alpha=(a,b)\in\mathbb R^2\setminus\mathbb Z^2\), define the shifted Epstein series
\[
E_\alpha(\tau,w):=\sum_{m,n\in\mathbb Z}
 \frac{y^w}{|(m+a)\tau+(n+b)|^{2w}}.
\tag{1.5}
\]
Both are continued meromorphically in \(w\) by the Mellin transform of their heat kernels; see §2 and §5.

We write
\[
\eta(\tau):=e^{\pi i\tau/12}\prod_{n\ge1}\left(1-e^{2\pi i n\tau}\right),
\tag{1.6}
\]
so that
\[
\eta(\tau+1)=e^{\pi i/12}\eta(\tau),\qquad
\eta(-1/\tau)=(-i\tau)^{1/2}\eta(\tau),
\tag{1.7}
\]
and hence, with \(j(\gamma,\tau)=c\tau+d\),
\[
|\eta(\gamma\tau)|=|c\tau+d|^{1/2}|\eta(\tau)|,
\qquad
\operatorname{Im}(\gamma\tau)=\frac{y}{|c\tau+d|^2}.
\tag{1.8}
\]

---

## 2. Imported classical facts

The proof uses the following standard facts. Exact statements and references are collected in `sources.md`.

**(K1) Analytic continuation of \(E\) and Kronecker's second limit formula.**  The series \(E(\tau,w)\) of (1.4) extends meromorphically to \(w\in\mathbb C\), with a simple pole at \(w=1\) of residue \(\pi\), and
\[
E(\tau,0)=-1,\qquad
\left.\frac{\partial E}{\partial w}(\tau,w)\right|_{w=0}
 =-\log\!\left(4\pi^2 y\,|\eta(\tau)|^4\right).
\tag{2.1}
\]
Equivalently, by the functional equation \(\pi^{-w}\Gamma(w)E(\tau,w)=\pi^{-(1-w)}\Gamma(1-w)E(\tau,1-w)\), (2.1) is the derivative at \(0\) form of Kronecker's limit formula. These are classical formulas for the flat two-torus; see `sources.md`.

**(K2) Modular invariance of \(E\).**  For every \(\gamma\in\mathrm{SL}_2(\mathbb Z)\),
\[
E(\gamma\tau,w)=E(\tau,w)
\tag{2.2}
\]
where both sides are understood by analytic continuation.

**(K3) Poisson summation.**  For a positive-definite \(2\times2\) matrix \(H\), a shift \(v\in\mathbb R^2\setminus\mathbb Z^2\), and \(t>0\),
\[
\sum_{n\in\mathbb Z^2}e^{-t(n+v)H(n+v)^T}
 =\frac{\pi}{t\sqrt{\det H}}
 \sum_{k\in\mathbb Z^2}e^{2\pi i k\cdot v}\,
 e^{-\frac{\pi^2}{t}kH^{-1}k^T}.
\tag{2.3}
\]
This is the standard Gaussian Poisson formula.

**(K4) Dedekind eta laws (1.7).**

**(K5) Zeta determinants.**  For a positive operator \(A\) with eigenvalues \(\lambda_n>0\) and zeta function \(\zeta_A(w)=\sum\lambda_n^{-w}\), \(\det_\zeta A=\exp(-\zeta_A'(0))\); if \(A^s\) is the spectral power, then
\[
\zeta_{A^s}(w)=\zeta_A(sw),\qquad
\det_\zeta(A^s)=\bigl(\det_\zeta A\bigr)^s.
\tag{2.4}
\]
For an operator with finite-dimensional zero mode, the primed determinant uses the nonzero spectrum.

**(K6) Gaussian zero-mode Jacobian.**  For \(D\) real scalar fields on a compact surface of area \(A\), decomposed as \(X=x_0+\widetilde X\) with \(\widetilde X\perp 1\) in \(L^2(g)\), the normalized Euclidean measure splits as
\[
\mathcal D X = A^{D/2}\,d^D x_0\,\mathcal D\widetilde X.
\tag{2.5}
\]
This is the standard \(L^2\)-orthonormal-basis Jacobian; it accounts for the factor \(\sqrt A\) per scalar component.

---

## 3. Exact determinant of the fractional Laplacian on the torus

### Proposition 3.1 (zeta function in terms of Epstein–Eisenstein)
For \(\tau\in\mathbb H\), \(A>0\), \(s>0\), and \(\operatorname{Re}z\) sufficiently large so that the sum converges,
\[
\zeta^{[s]}_{\tau,A}(z)
 :=\sideset{}{'}\sum_{m,n\in\mathbb Z}
   \left(\lambda_{m,n}^{(\tau,A)}\right)^{-sz}
 =\left(\frac{A}{4\pi^2}\right)^{sz}E(\tau,sz).
\tag{3.1}
\]
The right-hand side gives the meromorphic continuation in \(z\).

**Proof.**  From (1.3),
\[
\left(\lambda_{m,n}^{(\tau,A)}\right)^{-sz}
 =\left(\frac{4\pi^2}{A}\right)^{-sz}
  \left(\frac{|m\tau+n|^2}{y}\right)^{-sz}
 =\left(\frac{A}{4\pi^2}\right)^{sz}
  y^{sz}|m\tau+n|^{-2sz}.
\]
Summing over \((m,n)\ne(0,0)\) and using (1.4) with \(w=sz\) yields (3.1). ∎

### Theorem 3.2 (exact torus determinant)
For every \(\tau\in\mathbb H\), \(A>0\), and \(s>0\),
\[
\boxed{\ \det{}'\!\left(A_{g_{\tau,A}}^s\right)
 =\left(A\,y\,|\eta(\tau)|^4\right)^s\ }.
\tag{3.2}
\]
In particular,
\[
\det{}'\!\left(A_{g_{\tau,A}}\right)=A\,y\,|\eta(\tau)|^4,
\qquad
\det{}'\!\left(A_{g_\tau}^s\right)
 =\left(4\pi^2y^2|\eta(\tau)|^4\right)^s.
\tag{3.3}
\]
Setting \(A=1\) in (3.2) gives the standard unit-area Ray–Singer determinant \(y|\eta(\tau)|^4\); the archived value \(4\pi^2y|\eta(\tau)|^4\) is the \(A=4\pi^2\) case.

**Proof.**  By (2.4) and (3.1),
\[
\begin{aligned}
\zeta^{[s]\,\prime}_{\tau,A}(0)
 &=\left.\frac{\partial}{\partial z}
   \left[\left(\frac{A}{4\pi^2}\right)^{sz}E(\tau,sz)\right]\right|_{z=0} \\
 &=s\log\!\left(\frac{A}{4\pi^2}\right)E(\tau,0)
   +s\left.\frac{\partial E}{\partial w}(\tau,w)\right|_{w=0} \\
 &= -s\log\!\left(\frac{A}{4\pi^2}\right)
    -s\log\!\left(4\pi^2y|\eta(\tau)|^4\right)
  =-s\log\!\left(Ay|\eta(\tau)|^4\right),
\end{aligned}
\]
using (2.1). Therefore
\[
\det{}'\!\left(A_{g_{\tau,A}}^s\right)
 =\exp\!\left(-\zeta^{[s]\,\prime}_{\tau,A}(0)\right)
 =\left(Ay|\eta(\tau)|^4\right)^s.
\]
Taking \(A=4\pi^2y\) gives the second formula in (3.3). ∎

### Remark 3.3 (fixed-area versus raw metric)
The formula quoted in the archived report,
\[
\det{}'(- \Delta_\tau)=4\pi^2 y|\eta(\tau)|^4,
\tag{3.4}
\]
is precisely (3.2) with \(A=4\pi^2\), i.e. for the fixed-area metric
\[
g_{\tau,4\pi^2}=\frac{1}{y}\,|d\sigma^1+\tau\,d\sigma^2|^2,
\qquad \operatorname{Area}=4\pi^2.
\tag{3.5}
\]
For the unnormalized metric \(g_\tau=|d\sigma^1+\tau d\sigma^2|^2\) of area \(4\pi^2y\), (3.2) gives an extra factor \(y^s\). At \(\tau=i\) one has \(y=1\), so the two expressions coincide; at \(\tau=2i\), \(y=2\), and
\[
\det{}'\!\left(A_{g_{2i}}\right)
 =19.445962055359146\ldots,
\qquad
4\pi^2(2)|\eta(2i)|^4
 =9.722981027679573\ldots ,
\tag{3.6}
\]
a ratio of exactly \(2\). Both values are checked numerically in `verify.py`.

---

## 4. Modular transformations, the zero-mode measure, and the modular/Weyl anomaly

Let \(\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\) and \(j(\gamma,\tau)=c\tau+d\).

### Theorem 4.1 (fixed-area partition is exactly modular invariant)
Fix \(A>0\). Then for all \(s>0\) and \(D\in\mathbb N\),
\[
Z^{\rm osc}_{s,D}(\tau;A)
 :=\det{}'\!\left(A_{g_{\tau,A}}^s\right)^{-D/2}
 =\left(A\,\tau_2\,|\eta(\tau)|^4\right)^{-sD/2}
\tag{4.1}
\]
satisfies
\[
Z^{\rm osc}_{s,D}(\gamma\tau;A)=Z^{\rm osc}_{s,D}(\tau;A).
\tag{4.2}
\]
Equivalently, the fixed-area partition is a modular-invariant nonholomorphic function of \(\tau\) for every real \(s>0\) and every positive \(D\).

**Proof.**  First, (4.1) is Theorem 3.2. The modular invariance follows from (1.8):
\[
\operatorname{Im}(\gamma\tau)\,|\eta(\gamma\tau)|^4
 =\frac{y}{|c\tau+d|^2}\cdot |c\tau+d|^2|\eta(\tau)|^4
 =y|\eta(\tau)|^4.
\]
Alternatively, from (1.3) and the change of indices \((m',n')=(m,n)\Gamma^{-1}\) one finds
\[
\frac{|m(\gamma\tau)+n|^2}{\operatorname{Im}(\gamma\tau)}
 =\frac{|m'\tau+n'|^2}{y},
\tag{4.3}
\]
so the multisets of eigenvalues for fixed \(A\) are identical. ∎

### Theorem 4.2 (raw-metric oscillator anomaly)
Let \(g_\tau:=g_{\tau,4\pi^2\tau_2}\) be the unnormalized metric. Then
\[
Z^{\rm raw}_{s,D}(\tau)
 :=\det{}'\!\left(A_{g_\tau}^s\right)^{-D/2}
 =\left(4\pi^2\tau_2^2|\eta(\tau)|^4\right)^{-sD/2}
\tag{4.4}
\]
satisfies
\[
Z^{\rm raw}_{s,D}(\gamma\tau)
 =|c\tau+d|^{sD}\,Z^{\rm raw}_{s,D}(\tau).
\tag{4.5}
\]
In particular,
\[
Z^{\rm raw}_{s,D}(-1/\tau)=|\tau|^{sD}Z^{\rm raw}_{s,D}(\tau),
\qquad
Z^{\rm raw}_{s,D}(\tau+1)=Z^{\rm raw}_{s,D}(\tau).
\tag{4.6}
\]
The factor \(a_s(\gamma,\tau):=|c\tau+d|^{sD}\) is a positive 1-cocycle:
\[
a_s(\gamma_1\gamma_2,\tau)
 =a_s(\gamma_1,\gamma_2\tau)\,a_s(\gamma_2,\tau).
\tag{4.7}
\]

**Proof.**  Equation (4.4) is (4.1) at \(A=4\pi^2\tau_2\). Under \(\gamma\),
\[
\tau_2(\gamma\tau)=\frac{\tau_2}{|c\tau+d|^2},
\qquad
|\eta(\gamma\tau)|^4=|c\tau+d|^2|\eta(\tau)|^4.
\]
Substitution into (4.4) gives (4.5). The transformation law of \(j(\gamma,\tau)\) under composition gives (4.7). ∎

### Theorem 4.3 (zero-mode factor, Weyl weight, and full modular anomaly)
Include the standard constant-mode measure (2.5). Define the volume-normalized full scalar partition by
\[
Z^{\rm full}_{s,D}(g_{\tau,A})
 :=A^{D/2}\,Z^{\rm osc}_{s,D}(\tau;A)
 =A^{D/2}\left(A\,\tau_2\,|\eta(\tau)|^4\right)^{-sD/2}.
\tag{4.8}
\]
Then:

**(i) Constant Weyl scaling.**  For \(c>0\),
\[
Z^{\rm full}_{s,D}(c\,g_{\tau,A})
 =c^{\,D(1-s)/2}\,Z^{\rm full}_{s,D}(g_{\tau,A}).
\tag{4.9}
\]
Thus the constant Weyl weight of the \(D\)-component scalar sector is \(D(1-s)/2\); it vanishes for \(D>0\) iff \(s=1\).

**(ii) Raw-metric modular anomaly.**  With \(g_\tau=g_{\tau,4\pi^2\tau_2}\),
\[
\boxed{\ Z^{\rm full}_{s,D}(\gamma\cdot g_\tau)
 =|c\tau+d|^{\,D(s-1)}\,Z^{\rm full}_{s,D}(g_\tau)\ }.
\tag{4.10}
\]
For \(D>0\) and all \(\gamma\in\mathrm{SL}_2(\mathbb Z)\), the raw zero-mode-included partition is modular invariant iff \(s=1\).

**(iii) Equivalence of modular and Weyl anomalies.**  The conformal factor between the raw metric at \(\gamma\tau\) and the raw metric at \(\tau\) is
\[
g_{\gamma\tau}
 \ \text{is isometric to}\ 
 |c\tau+d|^{-2}\,g_\tau .
\tag{4.11}
\]
Hence (4.10) is exactly (4.9) evaluated at \(c=|c\tau+d|^{-2}\):
\[
c^{D(1-s)/2}\big|_{c=|c\tau+d|^{-2}}
 =|c\tau+d|^{-D(1-s)}
 =|c\tau+d|^{D(s-1)}.
\tag{4.12}
\]

**Proof.**  Part (i) follows directly because \(g\mapsto cg\) changes \(A\mapsto cA\) and leaves the complex modulus \(\tau\) (hence \(y\) and \(\eta(\tau)\)) unchanged. For (ii), use (4.8) with \(A=4\pi^2\tau_2\); under \(\gamma\), \(A\mapsto A/|c\tau+d|^2\), while the fixed-area modular factor is unchanged by Theorem 4.1. This gives (4.10). For (iii), from (1.3) and (4.3),
\[
\lambda_{m,n}^{(\gamma\tau,\,4\pi^2\tau_2(\gamma\tau))}
 =|c\tau+d|^2\,\lambda_{m',n'}^{(\tau,\,4\pi^2\tau_2)}
\tag{4.13}
\]
with \((m',n')=(m,n)\Gamma^{-1}\); because eigenvalues of \(c_0 g\) are \(c_0^{-1}\) times those of \(g\), (4.11) follows. ∎

### Corollary 4.4 (exact modular anomaly for the \(X\)-sector)
For the \(D\)-component spectral fractional worldsheet scalar on the raw torus, the modular anomaly is the exact positive cocycle
\[
a_{s,D}(\gamma,\tau)=|c\tau+d|^{D(s-1)}
\tag{4.14}
\]
once the zero mode is included, and \(a^{\rm osc}_{s,D}(\gamma,\tau)=|c\tau+d|^{sD}\) if only nonzero modes are included. Both are coboundaries in the space of nonholomorphic positive factors:
\[
a_{s,D}(\gamma,\tau)
 =\left(\frac{\tau_2(\gamma\tau)}{\tau_2(\tau)}\right)^{-D(s-1)/2},
\qquad
a^{\rm osc}_{s,D}(\gamma,\tau)
 =\left(\frac{\tau_2(\gamma\tau)}{\tau_2(\tau)}\right)^{-sD/2}.
\tag{4.15}
\]
Indeed \(\tau_2(\gamma\tau)/\tau_2(\tau)=|c\tau+d|^{-2}\). Thus multiplying the raw partition by \(\tau_2^{D(s-1)/2}\) (resp. \(\tau_2^{sD/2}\)) yields the fixed-area modular-invariant partition. This is the precise sense in which the modular anomaly is a normalization/Weyl factor, not an absolute prohibition on a modular-invariant function.

### Remark 4.5 (the archived function \(F\))
Let
\[
\mathcal F_{s,D}(\tau):=\bigl(\tau_2|\eta(\tau)|^4\bigr)^{-sD/2}.
\tag{4.16}
\]
Then (4.1) gives
\[
Z^{\rm osc}_{s,D}(\tau;A)
 =A^{-sD/2}\mathcal F_{s,D}(\tau),
\tag{4.17}
\]
which is modular invariant. This is exactly the archived modular-covariant function \(F(\tau)=\tau_2^{-sD/2}|\eta(\tau)|^{-2sD}\), up to the constant \(A^{-sD/2}\). Relative to \(\mathcal F\),
\[
Z^{\rm raw}_{s,D}(\tau)
 =(4\pi^2)^{-sD/2}\,\tau_2^{-sD/2}\,\mathcal F_{s,D}(\tau),
\qquad
Z^{\rm full,\,raw}_{s,D}(\tau)
 \propto \tau_2^{\,D(1-s)/2}\,\mathcal F_{s,D}(\tau).
\tag{4.18}
\]
At \(s=1\), the power of \(\tau_2\) in the full partition (4.18) is \(0\), so
\[
Z^{\rm full,\,raw}_{1,D}(\tau)\propto\mathcal F_{1,D}(\tau)
\tag{4.19}
\]
coincides with the archived function. For \(s\ne1\), the archived function is the fixed-area partition (4.17), not the unnormalized raw-metric partition with zero modes.

### Remark 4.6 (zero-mode nature of the anomaly)
The anomaly disappears if one removes the zero mode from the sum, or more generally in any shifted (twisted) sector where the Epstein value at \(0\) vanishes; this is Theorem 5.2 below. In this precise sense, the modular anomaly of the untwisted fractional scalar is a zero-mode/area-normalization effect, not a failure of the modular transformation of the oscillator modes themselves on a fixed-area torus.

---

## 5. Shifted (twisted) sectors: theta–Poisson identity and absence of anomaly

Let \(\alpha=(a,b)\in\mathbb R^2\setminus\mathbb Z^2\). Let \(\mathcal H_\alpha\) be the space of smooth functions on \(T^2\) with quasi-periodicity \(f(\sigma^1+2\pi,\sigma^2)=e^{2\pi i a}f\) and \(f(\sigma^1,\sigma^2+2\pi)=e^{-2\pi i b}f\). Equivalently, expand in \(e^{i[(m+a)\sigma^1-(n+b)\sigma^2]}\), \(m,n\in\mathbb Z\). Let \(\Delta_{\tau,A;\alpha}\) be the corresponding Laplacian on the flat metric \(g_{\tau,A}\); its eigenvalues are
\[
\lambda^{\tau,A}_{m,n;\alpha}
 =\frac{4\pi^2}{A}\frac{|(m+a)\tau+(n+b)|^2}{y}>0.
\tag{5.1}
\]
For \(\alpha\notin\mathbb Z^2\), all eigenvalues are strictly positive. Define the zeta function
\[
\zeta^{[s]}_{\tau,A,\alpha}(z)
 :=\sum_{m,n\in\mathbb Z}\left(\lambda^{\tau,A}_{m,n;\alpha}\right)^{-sz}
 =\left(\frac{A}{4\pi^2}\right)^{sz}E_\alpha(\tau,sz),
\tag{5.2}
\]
where \(E_\alpha\) is (1.5). The equality is the same calculation as in Proposition 3.1.

### Lemma 5.1 (Poisson theta identity and \(\zeta_\alpha(0)=0\))
For the raw metric \(g_\tau\) (area \(4\pi^2y\)), the full heat trace of the twisted operator is
\[
\begin{aligned}
K^{\rm raw}_\alpha(t)
 &:=\sum_{m,n\in\mathbb Z}
   \exp\!\left(-t\,\frac{|(m+a)\tau+(n+b)|^2}{y^2}\right)\\
 &=\frac{\pi y}{t}\sum_{k,l\in\mathbb Z}
   e^{2\pi i(ka+lb)}
   \exp\!\left[-\frac{\pi^2}{t}
     \left(k^2-2xkl+|\tau|^2l^2\right)\right].
\end{aligned}
\tag{5.3}
\]
For general area \(A\), \(K_{\tau,A,\alpha}(t)=K^{\rm raw}_\alpha(4\pi^2 y t/A)\), so as \(t\downarrow0\),
\[
K_{\tau,A,\alpha}(t)
 =\frac{A}{4\pi^2t}+O\!\left(e^{-\gamma_A/t}\right)
\tag{5.4}
\]
for some \(\gamma_A>0\). Hence
\[
E_\alpha(\tau,0)=0,
\qquad
\zeta^{[s]}_{\tau,A,\alpha}(0)=0.
\tag{5.5}
\]

**Proof.**  Write \(p=m+a\), \(q=n+b\) and
\[
\frac{|p\tau+q|^2}{y^2}
 =(p,q)\,H\,(p,q)^T,\qquad
 H=\frac1{y^2}\begin{pmatrix}|\tau|^2&x\\ x&1\end{pmatrix}.
\]
Then \(\det H=1/y^2\) and
\[
H^{-1}=\begin{pmatrix}1&-x\\ -x&|\tau|^2\end{pmatrix}.
\]
Applying (2.3) with shift \((a,b)\) gives (5.3). The \(k=l=0\) term is exactly \(\pi y/t\). Every other term is exponentially small as \(t\downarrow0\), because \(H^{-1}\) is positive definite and the phases are unit modulus. For general \(A\), scaling the eigenvalue by \(4\pi^2y/A\) gives \(K_{\tau,A,\alpha}(t)=K^{\rm raw}_\alpha(4\pi^2y t/A)\), hence (5.4). The Mellin representation
\[
\zeta(z)=\frac1{\Gamma(z)}\int_0^\infty t^{z-1}K(t)\,dt
\tag{5.6}
\]
continued across \(z=0\) shows that \(\zeta(0)\) is the constant term in the small-\(t\) expansion of \(K(t)\). Since (5.4) has no constant term, \(\zeta(0)=0\), and (5.2) gives \(E_\alpha(\tau,0)=0\). ∎

### Theorem 5.2 (modular covariance of twisted sectors; no anomaly)
Let \(\gamma=\begin{pmatrix}u&v\\ r&s\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\) (using lowercase matrix entries to avoid the area symbol \(A\)), and define the transformed holonomy by
\[
\alpha'=(a',b'):=(a,b)
 \begin{pmatrix}u&v\\ r&s\end{pmatrix}^{-1}\pmod{\mathbb Z^2}.
\tag{5.7}
\]
Explicitly, for \(S:\tau\mapsto-1/\tau\), \(\alpha'=(-b,a)\); for \(T:\tau\mapsto\tau+1\), \(\alpha'=(a,b-a)\). Then:
\[
E_{\alpha'}(\gamma\tau,w)=E_\alpha(\tau,w).
\tag{5.8}
\]
Consequently, for fixed area \(A\),
\[
\zeta^{[s]}_{\gamma\tau,A,\alpha'}(z)
 =\zeta^{[s]}_{\tau,A,\alpha}(z),
\tag{5.9}
\]
and for the raw metric,
\[
\zeta^{[s]}_{\gamma\tau,A(\gamma\tau),\alpha'}(z)
 =|r\tau+s|^{-2sz}\,
  \zeta^{[s]}_{\tau,A(\tau),\alpha}(z),
\qquad A(\tau):=4\pi^2\tau_2.
\tag{5.10}
\]
The twisted fractional determinant and partition are independent of \(A\) and modular covariant with no anomaly:
\[
\det{}'\!\left(A_{g_{\gamma\tau},A;\alpha'}^s\right)
 =\det{}'\!\left(A_{g_{\tau,A};\alpha}^s\right),
\tag{5.11}
\]
\[
Z^{\rm tw}_{s,D}(\gamma\tau,\alpha')
 =\det{}'\!\left(A_{g_{\gamma\tau},A;\alpha'}^s\right)^{-D/2}
 =Z^{\rm tw}_{s,D}(\tau,\alpha).
\tag{5.12}
\]
In particular, for the raw metric the same invariance (5.12) holds despite the area change, because the derivative of the prefactor in (5.10) multiplies \(\zeta(0)=0\).

**Proof.**  For \(p=m+a\), \(q=n+b\), let \((p',q'):=(p,q)\Gamma^{-1}\in\mathbb Z^2+(a',b')\). Then
\[
p'(\gamma\tau)+q'=\frac{p\tau+q}{r\tau+s}.
\]
Also \(\operatorname{Im}(\gamma\tau)=y/|r\tau+s|^2\). Therefore
\[
\frac{y'}{|p'(\gamma\tau)+q'|^{2w}}
 =\frac{y/|r\tau+s|^2}{|p\tau+q|^{2w}/|r\tau+s|^{2w}}
 =\frac{y}{|p\tau+q|^{2w}},
\]
which proves (5.8) by summing over \(\mathbb Z^2\). Equations (5.9)–(5.10) follow from (5.2), and (5.11)–(5.12) follow by evaluating at \(z=0\) using \(E_\alpha(\tau,0)=0\) from Lemma 5.1. ∎

### Remark 5.3 (twisted versus untwisted)
For \(\alpha=0\), (5.8) still holds, but \(\zeta(0)=E(\tau,0)=-1\) rather than \(0\). In (5.10) the derivative at \(z=0\) then produces the extra factor \(s\log|c\tau+d|^2\) in \(\log\det\), which is exactly the modular anomaly (4.5). This isolates the untwisted zero mode as the source of the anomaly.

---

## 6. Relation to the archived report and correction of the normalization

The archived report (`results/fractional_qft_string_findings/swarm_smy45encj_m4/`) stated, for the metric \(ds^2=|d\sigma^1+\tau d\sigma^2|^2\),
\[
\det{}'(-\Delta_\tau)=4\pi^2\tau_2|\eta(\tau)|^4,
\qquad
Z_s(\tau)=\mathrm{Vol}_D(4\pi^2\tau_2)^{-sD/2}|\eta(\tau)|^{-2sD},
\tag{6.1}
\]
and checked modular covariance of \(F(\tau)=\tau_2^{-sD/2}|\eta|^{-2sD}\). The exact computation here shows:

- (6.1) is the determinant for area \(A=4\pi^2\), i.e. for \(g_{\tau,4\pi^2}=y^{-1}|d\sigma^1+\tau d\sigma^2|^2\), not for the raw metric area \(4\pi^2y\).
- For the raw metric, the determinant is \(4\pi^2\tau_2^2|\eta|^4\), and the raw partition differs from the archived \(Z_s\) by \(\tau_2^{-sD/2}\), producing the modular anomaly (4.5).
- The archived modular covariance of \(F\) is correct: it is the fixed-area modular covariance of Theorem 4.1.
- The archived verification script evaluated the determinant only at \(\tau=i\), where \(\tau_2=1\), so the factor \(\tau_2\) could not be seen. At \(\tau=2i\), the two determinations differ by a factor \(2\) (verified in `verify.py`).
- At \(s=1\), including the standard target zero-mode factor \(A^{D/2}=(4\pi^2\tau_2)^{D/2}\) cancels the extra \(\tau_2^{-D/2}\) of the raw oscillator, giving \(Z^{\rm full}_{1,D}\propto\tau_2^{-D/2}|\eta|^{-2D}=\mathcal F_{1,D}\), exactly the archived \(F\). For \(s\ne1\), the archived \(F\) remains the fixed-area partition, not the unnormalized full one.

Thus there is no contradiction with the archived numerical output; the issue is the distinction between a fixed-area conformal representative and the unnormalized metric with variable area.

---

## 7. Compatibility with reflection positivity and unitarity

The archived results (imported; not re-proved here) show that the spectral fractional covariance \((-\Delta)^{-s}\) is reflection positive iff \(0<s\le1\) (and fails for \(s>1\)); for \(0<s<1\) it reconstructs a nonlocal generalized free field of scaling weight \(1-s\), with no local stress tensor. Combining those facts with Theorems 4.1–4.3 gives the following precise compatibility statement.

- For \(0<s\le1\), reflection positivity holds.
- For every \(s>0\), the fixed-area oscillator partition \(Z^{\rm osc}_{s,D}(\tau;A)\) is exactly modular invariant.
- Therefore reflection positivity and modular invariance are compatible in the fixed-area formulation for all \(0<s\le1\); in particular, modularity alone does not force \(s=1\).
- If one instead requires the unnormalized raw-metric partition including the standard zero-mode measure to be modular invariant, then (4.10) forces \(s=1\) for \(D>0\). Equivalently, requiring constant Weyl invariance forces \(s=1\).
- For \(s>1\), reflection positivity fails independently; fixed-area modular invariance cannot repair this.
- Tuning the nonzero-mode determinant power to the ghost value \(sD=26\) does not remove the raw zero-mode anomaly: (4.10) gives the residual factor \(|c\tau+d|^{D(s-1)}=|c\tau+d|^{\,26-26/s}\), which equals \(1\) for all \(\gamma\) only when \(s=1\). (This statement concerns the \(D\)-component scalar path integral with its zero mode; it does not include a ghost path-integral measure.)

These statements are exact within the specified Gaussian worldsheet model and make no claim about interacting fractional worldsheets.

---

## 8. Verification

`verify.py` uses only `mpmath`, at fixed precision (`mp.dps = 26`) and with fixed summation grids and quadrature subdivisions. It checks:

1. Dedekind eta \(S,T\) laws at three moduli.
2. For \(\tau=i,i(1.7),2i\), the exact raw torus determinant from the heat-kernel integral against \(4\pi^2\tau_2^2|\eta|^4\); at \(\tau=2i\) it also records the exact ratio \(2\) to the unaveraged fixed-area expression \(4\pi^2\tau_2|\eta|^4\).
3. For the nonrectangular modulus \(\tau=0.3+1.1i\), an independent Poisson/heat-kernel evaluation of the raw determinant and of Kronecker's second limit formula \(E_w(\tau,0)=-\log(4\pi^2\tau_2|\eta|^4)\).
4. The general area formula \((A\tau_2|\eta|^4)^s\) for two areas and two fractional powers.
5. Exact modular invariance of the fixed-area partition for several \(\tau\) and \(sD\in\{\frac12,1,\frac{13}{2},26\}\).
6. The raw-metric oscillator anomaly \(Z^{\rm raw}_{s,D}(S\tau)/Z^{\rm raw}_{s,D}(\tau)=|\tau|^{sD}\) and \(T\)-invariance.
7. The full zero-mode anomaly \(Z^{\rm full}_{s,D}(S\tau)/Z^{\rm full}_{s,D}(\tau)=|\tau|^{D(s-1)}\) and the constant-Weyl law \(Z(cg)/Z(g)=c^{D(1-s)/2}\), including the \(s=1\) invariant case.
8. The 1-cocycle identity for \(|j(\gamma,\tau)|\).
9. The shifted Poisson theta identity, the absence of a constant term in the twisted heat trace, and \(E_\alpha(\tau,0)=0\).
10. The untwisted and twisted zeta \(S,T\) covariance laws at a convergent finite argument \(s z=6\).
11. Numerical invariance of the twisted determinant under both \(S\) and \(T\) via the heat-kernel representation.

The saved output is in `verify_output.txt`; it ends with `ALL CHECKS PASSED`.

---

## 9. What is proved, what is imported, and what remains open

**New here.**  (i) The exact torus determinant (3.2) with the correct area normalization for arbitrary area and complex modulus, correcting the raw/fixed-area identification in the archived formula. (ii) The exact modular anomalies (4.5), (4.10), their relation to the constant Weyl anomaly (4.9), the cocycle identity, and the sharp criterion \(s=1\) for raw/full modular invariance. (iii) The twisted-sector theta–Poisson theorem: \(E_\alpha(\tau,0)=0\), anomaly-free modular covariance for every \(s\), and the explanation of the untwisted anomaly as a zero-mode effect. (iv) The explicit numerical correction at \(\tau=2i\) and the fixed-area/raw comparison.

**Imported.**  Kronecker's second limit formula and Epstein continuation (K1)–(K2), Gaussian Poisson summation (K3), eta laws (K4), standard zeta determinants (K5), standard Gaussian zero-mode Jacobian (K6), and (only in the discussion §7) the archived reflection-positivity theorem. Exact references are in `sources.md`.

**Open.**  Higher-genus modular/Quillen metric anomalies, interacting fractional worldsheets, a local stress tensor/Virasoro structure for \(0<s<1\), and a genuinely non-Gaussian fractional worldsheet measure remain open. Nothing here constructs a physical fractional string; the result is a sharp statement about the exact one-loop Gaussian object on a flat torus.
