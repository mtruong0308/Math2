# Spectral fractional Hodge theory on an interval with absolute boundary conditions

**Member:** `m7` — **swarm:** `smy52qsdd` — **direction:** `d5` (DG1, fractional spectral geometry).

**Status.** Complete, self-contained proof of one narrow boundary result: an exact spectral fractional Hodge theorem on the flat interval with absolute boundary conditions, the exact fractional boundary Stokes defect, and the exact heat-trace, zeta-residue, zeta-determinant and eta data. The result addresses the boundary/APS open point and the fractional zeta/eta open point of Part I of `results/fractional_differential_geometry_findings.tex` in the tractable one-dimensional model. No literature-priority claim is made. All classical inputs and all new statements are separated in `sources.md`.

---

## 1. Model, boundary conditions and fractional operators

Let \(I=[0,L]\) with \(L>0\) and the flat metric \(g=dx^2\). Write
\[
\Omega^0(I)=C^\infty(I),\qquad
\Omega^1(I)=\{g(x)\,dx:\ g\in C^\infty(I)\}.
\]
The outward unit normal at \(0\) is \(-d/dx\) and at \(L\) is \(+d/dx\); signs do not affect the homogeneous conditions below.

### 1.1 Absolute boundary conditions

On a one-dimensional manifold with boundary, the absolute boundary conditions
\(\iota_n\alpha=0\) and \(\iota_n d\alpha=0\) become
\[
\begin{cases}
\text{\(0\)-forms: } f'(0)=f'(L)=0 & \text{(Neumann)},\\[2mm]
\text{\(1\)-forms: } g(0)=g(L)=0 & \text{(Dirichlet)}.
\end{cases}
\tag{1.1}
\]
Indeed, for \(f\in\Omega^0(I)\), \(\iota_n df=\partial_n f=0\); for \(\alpha=g\,dx\), \(\iota_n\alpha=g\) and \(d\alpha=0\) because \(\dim I=1\).

The classical Hodge Laplacians compatible with (1.1) are
\[
\Delta_{0}^{N}f=-f'',\qquad
D(\Delta_{0}^{N})=\{f\in H^2(I):f'(0)=f'(L)=0\},
\tag{1.2}
\]
\[
\Delta_{1}^{D}(g\,dx)=-g''\,dx,\qquad
D(\Delta_{1}^{D})=\{g\in H^2(I):g(0)=g(L)=0\}.
\tag{1.3}
\]
Put
\[
\kappa_n:=\frac{n\pi}{L}\qquad(n\ge 0).
\]
The orthonormal bases of \(L^2(I)\) and \(L^2(I,dx)\) are
\[
\phi_0(x)=\frac1{\sqrt L},\qquad
\phi_n(x)=\sqrt{\frac2L}\cos(\kappa_n x)\quad(n\ge1),
\tag{1.4}
\]
\[
\psi_n(x)=\sqrt{\frac2L}\sin(\kappa_n x)\quad(n\ge1).
\tag{1.5}
\]
They satisfy
\[
\Delta_{0}^{N}\phi_n=\kappa_n^2\phi_n\quad(n\ge0,\ \kappa_0=0),\qquad
\Delta_{1}^{D}(\psi_n\,dx)=\kappa_n^2\psi_n\,dx\quad(n\ge1).
\tag{1.6}
\]
Thus the nonzero Neumann and Dirichlet spectra coincide:
\[
\operatorname{spec}'(\Delta_{0}^{N})
=\{\kappa_n^2:n\ge1\}
=\operatorname{spec}(\Delta_{1}^{D}).
\tag{1.7}
\]
This exact spectral coincidence is the reason the spectral fractional factor preserves the absolute boundary condition in this model.

For \(s>0\), define the spectral fractional Laplacians by Borel functional calculus:
\[
\Delta_{0}^{s}\phi_0=0,\qquad
\Delta_{0}^{s}\phi_n=\kappa_n^{2s}\phi_n\quad(n\ge1),
\tag{1.8}
\]
\[
\Delta_{1}^{s}(\psi_n\,dx)=\kappa_n^{2s}\psi_n\,dx\quad(n\ge1).
\tag{1.9}
\]
They are nonnegative self-adjoint operators with compact resolvent.

### 1.2 Spectral scales

For \(r\in\mathbb R\), let
\[
\mathcal H_0^r:=
\Bigl\{f=\sum_{n=0}^{\infty}a_n\phi_n:\ 
\|f\|_{r,0}^2:=|a_0|^2+\sum_{n\ge1}\kappa_n^{2r}|a_n|^2<\infty\Bigr\},
\tag{1.10}
\]
\[
\mathcal H_1^r:=
\Bigl\{\alpha=\sum_{n\ge1}b_n\psi_n\,dx:\ 
\|\alpha\|_{r,1}^2:=\sum_{n\ge1}\kappa_n^{2r}|b_n|^2<\infty\Bigr\}.
\tag{1.11}
\]
Then \(\mathcal H_0^0=L^2(I)\) and \(\mathcal H_1^0=L^2(I,dx)\). For \(r=2\), these are the standard \(H^2\) domains (1.2)–(1.3); for general \(r\) they are the spectral Sobolev scales adapted to the absolute boundary condition. In one dimension \(\mathcal H_0^1\hookrightarrow C^{0,1/2}(I)\), so endpoint traces are continuous on \(\mathcal H_0^1\).

Define the degree-preserving spectral multipliers
\[
A_{s,0}\phi_0=0,\qquad
A_{s,0}\phi_n=\kappa_n^{s-1}\phi_n\quad(n\ge1),
\tag{1.12}
\]
\[
A_{s,1}(\psi_n\,dx)=\kappa_n^{s-1}\psi_n\,dx\quad(n\ge1).
\tag{1.13}
\]
Then \(A_{s,0}:\mathcal H_0^r\to\mathcal H_0^{r-s+1}\) and
\(A_{s,1}:\mathcal H_1^r\to\mathcal H_1^{r-s+1}\) are bounded for every \(r\in\mathbb R\).

Using the convention of Part I, define
\[
d^{(s)}:=d\,A_{s,0},\qquad
\delta^{(s)}:=A_{s,0}\,\delta_1,
\tag{1.14}
\]
where \(\delta_1(g\,dx)=-g'(x)\) is the formal adjoint of \(d\) on functions (on \(\mathcal H_1^1\)). In coefficients, for \(f=\sum_{n\ge0}a_n\phi_n\) and \(\alpha=\sum_{n\ge1}b_n\psi_n\,dx\),
\[
d^{(s)}f=-\sum_{n\ge1}a_n\kappa_n^{s}\psi_n\,dx,
\tag{1.15}
\]
\[
\delta^{(s)}\alpha=-\sum_{n\ge1}b_n\kappa_n^{s}\phi_n.
\tag{1.16}
\]
On the natural \(L^2\) domains,
\[
D(d^{(s)})=\mathcal H_0^s,\qquad D(\delta^{(s)})=\mathcal H_1^s.
\tag{1.17}
\]

Finally set
\[
D_s:=d^{(s)}+\delta^{(s)}
\tag{1.18}
\]
on \(L^2(I)\oplus L^2(I,dx)\).

---

## 2. Main results

### Theorem A (fractional de Rham–Hodge theorem with absolute boundary conditions)

Let \(L>0\), \(s>0\). Then:

1. **(Boundary preservation and scales.)** For every \(r\in\mathbb R\),
   \[
   d^{(s)}:\mathcal H_0^r\to\mathcal H_1^{r-s},
   \qquad
   \delta^{(s)}:\mathcal H_1^r\to\mathcal H_0^{r-s}
   \tag{2.1}
   \]
   are bounded. In particular \(d^{(s)}\) maps the Neumann spectral scale into the Dirichlet spectral scale and \(\delta^{(s)}\) does the reverse; the absolute boundary condition (1.1) is preserved by the spectral fractional construction.
2. **(Nilpotence, adjunction, Hodge identity.)**
   \[
   (d^{(s)})^2=0,\qquad (\delta^{(s)})^2=0,
   \tag{2.2}
   \]
   \[
   \langle d^{(s)}f,\alpha\rangle_{L^2}
   =\langle f,\delta^{(s)}\alpha\rangle_{L^2}
   \quad(f\in\mathcal H_0^s,\ \alpha\in\mathcal H_1^s),
   \qquad
   (d^{(s)})^*=\delta^{(s)},
   \tag{2.3}
   \]
   and
   \[
   d^{(s)}\delta^{(s)}+\delta^{(s)}d^{(s)}
   =\operatorname{diag}(\Delta_{0}^{s},\Delta_{1}^{s})
   \tag{2.4}
   \]
   on \(\mathcal H_0^{2s}\oplus\mathcal H_1^{2s}\).
3. **(Kernels, images and fractional Hodge decomposition.)**
   \[
   \ker d^{(s)}=\mathbb C\phi_0,\qquad
   \operatorname{im}d^{(s)}=L^2(I,dx),
   \tag{2.5}
   \]
   \[
   \ker\delta^{(s)}=\{0\},\qquad
   \operatorname{im}\delta^{(s)}=\phi_0^\perp
   \quad\text{(orthogonal complement in \(L^2(I)\))},
   \tag{2.6}
   \]
   and
   \[
   L^2(I)=\mathbb C\phi_0\oplus\operatorname{im}\delta^{(s)},
   \qquad
   L^2(I,dx)=\overline{\operatorname{im}d^{(s)}}=\operatorname{im}d^{(s)}.
   \tag{2.7}
   \]
   The cohomology of the complex
   \(0\to\mathcal H_0^s\xrightarrow{d^{(s)}}L^2(I,dx)\to0\)
   is
   \[
   H^0=\mathbb C,\qquad H^1=0,
   \tag{2.8}
   \]
   exactly the absolute de Rham cohomology of the interval. The only harmonic form is the constant function.
4. **(Fractional Hodge–de Rham operator.)** The operator \(D_s\) of (1.18) is self-adjoint on \(\mathcal H_0^s\oplus\mathcal H_1^s\),
   \[
   D_s^2=\operatorname{diag}(\Delta_{0}^{s},\Delta_{1}^{s})
   \tag{2.9}
   \]
   on \(\mathcal H_0^{2s}\oplus\mathcal H_1^{2s}\), and
   \[
   \operatorname{spec}(D_s)=\{0\}\cup\{\pm\kappa_n^{s}:n\ge1\}.
   \tag{2.10}
   \]
   The kernel is one-dimensional (the constants), the spectrum is symmetric, and
   \[
   \operatorname{Ind}(D_s^+)=1=\chi(I),\qquad
   \eta_{D_s}(z)\equiv0.
   \tag{2.11}
   \]

### Theorem B (fractional boundary Stokes formula and exact defect)

Let \(s>0\).

1. For every \(f\in\mathcal H_0^s\), one has \(A_{s,0}f\in\mathcal H_0^1\subset C(I)\), and
   \[
   \int_0^L d^{(s)}f
   =(A_{s,0}f)(L)-(A_{s,0}f)(0).
   \tag{2.12}
   \]
2. If moreover \(f\in\mathcal H_0^s\cap\mathcal H^1(I)\) and \(0\le a<b\le L\), then the pathwise defect is
   \[
   \int_a^b d^{(s)}f-\bigl(f(b)-f(a)\bigr)
   =(A_{s,0}f-f)(b)-(A_{s,0}f-f)(a).
   \tag{2.13}
   \]
3. Let \(C_n(x):=\cos(\kappa_nx)\) (\(n\ge1\)). Then
   \[
   d^{(s)}C_n=-\kappa_n^{s}\sin(\kappa_nx)\,dx,
   \tag{2.14}
   \]
   and
   \[
   \int_a^b d^{(s)}C_n-\bigl(C_n(b)-C_n(a)\bigr)
   =(\kappa_n^{s-1}-1)\bigl(C_n(b)-C_n(a)\bigr).
   \tag{2.15}
   \]
   In particular, on the full interval,
   \[
   \int_0^L d^{(s)}C_n-\bigl(C_n(L)-C_n(0)\bigr)
   =\bigl(1-(-1)^n\bigr)\bigl(1-\kappa_n^{s-1}\bigr).
   \tag{2.16}
   \]
4. The defect (2.13) vanishes for every \(f\in\mathcal H_0^s\cap\mathcal H^1(I)\) and every \(0\le a<b\le L\) if and only if \(s=1\). At \(s=1\), \(d^{(1)}=d\) and (2.13) is the classical fundamental theorem of calculus.

### Theorem C (heat trace, boundary coefficient, fractional zeta and determinant)

Let \(s>0\) and \(t>0\).

1. **(Exact heat traces and supertrace.)**
   \[
   K_{0,s}(t):=\operatorname{Tr}_{L^2(I)}e^{-t\Delta_{0}^{s}}
   =1+\sum_{n=1}^{\infty}e^{-t\kappa_n^{2s}},
   \tag{2.17}
   \]
   \[
   K_{1,s}(t):=\operatorname{Tr}_{L^2(I,dx)}e^{-t\Delta_{1}^{s}}
   =\sum_{n=1}^{\infty}e^{-t\kappa_n^{2s}},
   \tag{2.18}
   \]
   and
   \[
   K_{0,s}(t)-K_{1,s}(t)=1=\chi(I).
   \tag{2.19}
   \]
2. **(Sharp boundary term.)** For every \(0<\delta<1\), as \(t\downarrow0\),
   \[
   K_{0,s}(t)
   =\frac{L}{2\pi s}\Gamma\!\left(\frac1{2s}\right)t^{-1/(2s)}
   +\frac12+O(t^\delta),
   \tag{2.20}
   \]
   \[
   K_{1,s}(t)
   =\frac{L}{2\pi s}\Gamma\!\left(\frac1{2s}\right)t^{-1/(2s)}
   -\frac12+O(t^\delta).
   \tag{2.21}
   \]
   The boundary coefficients are \(\pm\tfrac12\), independent of \(s\) and \(L\), and cancel in the supertrace (2.19).
3. **(Fractional zeta residues and values.)** For \(\Re z>1/(2s)\),
   \[
   \zeta_{0,s}(z):=\operatorname{Tr}'(\Delta_{0}^{s})^{-z}
   =\zeta_{1,s}(z):=\operatorname{Tr}'(\Delta_{1}^{s})^{-z}
   =\left(\frac{L}{\pi}\right)^{2sz}\zeta_R(2sz).
   \tag{2.22}
   \]
   This continues meromorphically to \(\mathbb C\) with a single simple pole at \(z=1/(2s)\), of residue
   \[
   \operatorname*{Res}_{z=1/(2s)}\zeta_{j,s}(z)
   =\frac{L}{2\pi s}\qquad(j=0,1),
   \tag{2.23}
   \]
   and is holomorphic elsewhere. Moreover
   \[
   \zeta_{j,s}(0)=-\frac12,\qquad
   \zeta'_{j,s}(0)=-s\log(2L),
   \tag{2.24}
   \]
   and the zeta-regularized determinants satisfy
   \[
   \det\nolimits_{\zeta}(\Delta_{0}^{s})
   =\det\nolimits_{\zeta}(\Delta_{1}^{s})
   =(2L)^s.
   \tag{2.25}
   \]
   Here the zero mode of \(\Delta_{0}^{s}\) is excluded from the zeta functions (primed determinant).
4. **(Eta-type vanishing.)** The eta function of \(D_s\),
   \[
   \eta_{D_s}(z):=\operatorname{Tr}'\bigl(\operatorname{sgn}(D_s)|D_s|^{-z}\bigr),
   \tag{2.26}
   \]
   is identically zero for all \(z\in\mathbb C\), and its reduced value is
   \((\eta_{D_s}(0)+\dim\ker D_s)/2=1/2\).

---

## 3. Proofs

### 3.1 Spectral basis and scaling identities

The eigenfunction formulas (1.4)–(1.6) follow by solving \(-u''=\lambda u\) with \(u'(0)=u'(L)=0\) and \(u(0)=u(L)=0\), respectively; the sets \(\{\phi_n\}_{n\ge0}\) and \(\{\psi_n\}_{n\ge1}\) are complete orthonormal bases of \(L^2(I)\) by the standard Fourier cosine and sine expansions. The spectral coincidence (1.7) is immediate from \(\kappa_n=n\pi/L\).

By definitions (1.8)–(1.13), for \(n\ge1\),
\[
\Delta_{0}^{s}\phi_n=\kappa_n^{2s}\phi_n,\qquad
\Delta_{1}^{s}(\psi_n\,dx)=\kappa_n^{2s}\psi_n\,dx,
\tag{3.1a}
\]
\[
A_{s,0}\phi_n=\kappa_n^{s-1}\phi_n,\qquad
A_{s,1}(\psi_n\,dx)=\kappa_n^{s-1}\psi_n\,dx,
\tag{3.1b}
\]
and \(A_{s,0}\phi_0=\Delta_{0}^{s}\phi_0=0\).

Also
\[
d\phi_n=-\kappa_n\psi_n\,dx,\qquad
\delta_1(\psi_n\,dx)=-\kappa_n\phi_n.
\tag{3.2}
\]
Combining (3.1a)–(3.1b) and (3.2) gives
\[
d^{(s)}\phi_n=dA_{s,0}\phi_n
=-\kappa_n^{s}\psi_n\,dx
=A_{s,1}d\phi_n
\quad(n\ge1),
\tag{3.3}
\]
\[
\delta^{(s)}(\psi_n\,dx)
=A_{s,0}\delta_1(\psi_n\,dx)
=-\kappa_n^{s}\phi_n
\quad(n\ge1),
\tag{3.4}
\]
and \(d^{(s)}\phi_0=\delta^{(s)}\phi_0=0\).

### 3.2 Proof of Theorem A

The boundedness (2.1) follows directly from (3.3)–(3.4): if
\(f=\sum a_n\phi_n\in\mathcal H_0^r\), then
\(d^{(s)}f=-\sum a_n\kappa_n^s\psi_n\,dx\), and
\[
\|d^{(s)}f\|_{r-s,1}^2
=\sum_{n\ge1}|a_n|^2\kappa_n^{2(r-s)}\kappa_n^{2s}
=\sum_{n\ge1}|a_n|^2\kappa_n^{2r}
\le \|f\|_{r,0}^2.
\tag{3.5}
\]
The same calculation gives the \(\delta^{(s)}\) bound. Formula (2.1) for all real \(r\) implies the distributional and Sobolev-scale assertions; in particular \(A_{s,0}\) maps cosine series to cosine series (Neumann scale) and \(A_{s,1}\) maps sine series to sine series (Dirichlet scale), proving boundary preservation.

Because \(I\) is one-dimensional, \(\Omega^2(I)=0\); hence the extensions of \(d^{(s)}\) and \(\delta^{(s)}\) by zero in the missing degrees satisfy \((d^{(s)})^2=(\delta^{(s)})^2=0\), proving (2.2).

For (2.3), let \(f=\sum a_n\phi_n\in\mathcal H_0^s\) and
\(\alpha=\sum b_n\psi_n\,dx\in\mathcal H_1^s\). By (3.3)–(3.4),
\[
\langle d^{(s)}f,\alpha\rangle
=-\sum_{n\ge1}a_n\overline{b_n}\kappa_n^s
=\langle f,\delta^{(s)}\alpha\rangle .
\]
The \(L^2\) adjoint of \(d^{(s)}\) is therefore \(\delta^{(s)}\) with domain \(\mathcal H_1^s\); closure follows from the bounded scale maps.

For (2.4), applying (3.3)–(3.4) twice gives, for \(n\ge1\),
\[
\delta^{(s)}d^{(s)}\phi_n
=\delta^{(s)}(-\kappa_n^s\psi_n\,dx)
=\kappa_n^{2s}\phi_n
=\Delta_{0}^{s}\phi_n,
\]
\[
d^{(s)}\delta^{(s)}(\psi_n\,dx)
=d^{(s)}(-\kappa_n^s\phi_n)
=\kappa_n^{2s}\psi_n\,dx
=\Delta_{1}^{s}(\psi_n\,dx),
\]
while the other two compositions vanish on the respective basis vectors and \(\phi_0\) is killed. Hence (2.4) holds on the dense finite spectral core and extends to \(\mathcal H_0^{2s}\oplus\mathcal H_1^{2s}\).

For kernels and images:
\[
d^{(s)}f=0
\iff a_n\kappa_n^s=0\ \text{for all \(n\ge1\)}
\iff a_n=0\ \text{for all \(n\ge1\)},
\]
so \(\ker d^{(s)}=\mathbb C\phi_0\). If \(\alpha=\sum b_n\psi_n\,dx\in L^2(I,dx)\) is arbitrary, set
\[
a_n=-\kappa_n^{-s}b_n.
\]
Then
\[
\sum_{n\ge1}\kappa_n^{2s}|a_n|^2=\sum_{n\ge1}|b_n|^2<\infty,
\]
so \(f=\sum a_n\phi_n\in\mathcal H_0^s\) and \(d^{(s)}f=\alpha\). Thus \(d^{(s)}\) is surjective onto \(L^2(I,dx)\). Similarly, if \(f=\sum_{n\ge1}a_n\phi_n\in\phi_0^\perp\), set \(b_n=-\kappa_n^{-s}a_n\); then \(\alpha=\sum b_n\psi_n\,dx\in\mathcal H_1^s\) and \(\delta^{(s)}\alpha=f\). Thus \(\operatorname{im}\delta^{(s)}=\phi_0^\perp\). If \(\delta^{(s)}\alpha=0\), then \(b_n\kappa_n^s=0\) for all \(n\), hence \(b_n=0\), so \(\ker\delta^{(s)}=\{0\}\). The decomposition (2.7) and the cohomology (2.8) follow at once.

For \(D_s\), the adjunction (2.3) gives self-adjointness. Formula (2.4) gives \(D_s^2=\operatorname{diag}(\Delta_0^s,\Delta_1^s)\). On the two-dimensional real/complex span of \(\phi_n,\psi_n\,dx\),
\[
D_s\phi_n=-\kappa_n^s\psi_n\,dx,\qquad
D_s(\psi_n\,dx)=-\kappa_n^s\phi_n.
\tag{3.6}
\]
Hence
\[
D_s(\phi_n+\psi_n\,dx)=-\kappa_n^s(\phi_n+\psi_n\,dx),\qquad
D_s(\phi_n-\psi_n\,dx)=+\kappa_n^s(\phi_n-\psi_n\,dx),
\tag{3.7}
\]
which gives (2.10). The kernel is \(\mathbb C\phi_0\). The even-to-odd part \(D_s^{+}=d^{(s)}\) has kernel \(\mathbb C\phi_0\) (dimension \(1\)) and cokernel \(\ker\delta^{(s)}=\{0\}\), so \(\operatorname{Ind}D_s^+=1\). Symmetry of the spectrum makes the eta function cancel in pairs; this proves (2.11).

### 3.3 Proof of Theorem B

If \(f\in\mathcal H_0^s\), then by definition \(A_{s,0}\) sends the coefficient sequence \((a_n)\) to \((\kappa_n^{s-1}a_n)\) for \(n\ge1\) and kills the constant mode. Therefore
\[
\|A_{s,0}f\|_{1,0}^2
=\sum_{n\ge1}\kappa_n^2\kappa_n^{2(s-1)}|a_n|^2
=\sum_{n\ge1}\kappa_n^{2s}|a_n|^2
\le \|f\|_{s,0}^2.
\tag{3.8}
\]
Thus \(A_{s,0}f\in\mathcal H_0^1\). In one dimension \(\mathcal H_0^1\subset H^1(I)\hookrightarrow C(I)\), so the endpoint values in (2.12) are defined. Since \(d^{(s)}f=(A_{s,0}f)'(x)\,dx\) in the weak (and, here, continuous) sense, the ordinary fundamental theorem for \(H^1\) functions gives (2.12). Subtracting \(f(b)-f(a)=\int_a^b f'\) gives (2.13) whenever \(f\) has a trace / is in \(H^1(I)\).

For \(C_n(x)=\cos(\kappa_nx)=\sqrt{L/2}\,\phi_n(x)\),
\[
A_{s,0}C_n=\kappa_n^{s-1}C_n,\qquad
d^{(s)}C_n=(A_{s,0}C_n)'=\kappa_n^{s-1}(-\kappa_n\sin(\kappa_nx))\,dx,
\]
which is (2.14). Integrating,
\[
\int_a^b d^{(s)}C_n
=\kappa_n^{s-1}\bigl(\cos(\kappa_nb)-\cos(\kappa_na)\bigr)
=\kappa_n^{s-1}\bigl(C_n(b)-C_n(a)\bigr),
\]
so (2.15) follows. Taking \(a=0,b=L\) gives
\(C_n(L)-C_n(0)=(-1)^n-1=-(1-(-1)^n)\), hence (2.16).

At \(s=1\), \(A_{1,0}\) is the identity on the orthogonal complement of \(\phi_0\) and kills \(\phi_0\); hence \(d^{(1)}f=(A_{1,0}f)'=f'\) for every smooth (or \(H^1\)) \(f\) in the cosine expansion, because the derivative of the constant mode is zero. Thus (2.13) vanishes identically at \(s=1\).

Conversely, suppose the defect (2.13) is zero for all \(f\in\mathcal H_0^s\cap\mathcal H^1(I)\) and all \(0\le a<b\le L\). Test on \(C_n\) for an odd \(n\) with \(\kappa_n\ne1\) (infinitely many such \(n\) exist for every \(L>0\), and \(C_n\in\mathcal H_0^s\cap\mathcal H^1(I)\) for every \(s>0\)). Taking \(a=0,b=\pi/\kappa_n\) gives \(C_n(b)-C_n(a)=-2\ne0\), so (2.15) forces \(\kappa_n^{s-1}-1=0\). Since \(\kappa_n>0\) and \(\kappa_n\ne1\), this implies \(s=1\). This proves the iff assertion.

### 3.4 Proof of Theorem C

Since \(\kappa_n^{2s}\to\infty\), the heat traces (2.17)–(2.18) converge and \(e^{-t\Delta_j^s}\) is trace class for every \(t>0\), \(s>0\). Subtraction gives (2.19) term by term.

We prove the asymptotic lemma used for (2.20)–(2.21).

**Lemma 3.1 (Mellin boundary asymptotic).** Let \(\alpha>0\), \(c>0\). Then for every \(0<\delta<1\),
\[
S_{\alpha,c}(t):=\sum_{n=1}^{\infty}e^{-tcn^\alpha}
=\frac{\Gamma(1/\alpha)}{\alpha c^{1/\alpha}}t^{-1/\alpha}
-\frac12+O(t^\delta)\qquad(t\downarrow0).
\tag{3.9}
\]

**Proof.** For \(\Re z>0\), use the Mellin identity
\(e^{-x}=\frac{1}{2\pi i}\int_{\Re z=c_0}\Gamma(z)x^{-z}\,dz\) with
\(c_0>\max(0,1/\alpha)\). Absolute convergence of
\(\sum_{n\ge1}n^{-\alpha c_0}\) permits interchanging the sum and integral:
\[
S_{\alpha,c}(t)
=\frac{1}{2\pi i}\int_{\Re z=c_0}
\Gamma(z)(tc)^{-z}\zeta_R(\alpha z)\,dz.
\tag{3.10}
\]
Splitting the integral at imaginary parts and shifting the vertical contour to
\(\Re z=-\delta\), with \(0<\delta<1\), is justified by the exponential
decay of \(|\Gamma(\sigma+iy)|\) and the standard polynomial bounds for
\(\zeta_R(\sigma+iy)\) on fixed vertical lines. The poles crossed are:
- \(z=1/\alpha\), a simple pole of \(\zeta_R(\alpha z)\) with residue \(1/\alpha\), contributing
  \[
  \frac{\Gamma(1/\alpha)}{\alpha c^{1/\alpha}}t^{-1/\alpha};
  \]
- \(z=0\), a simple pole of \(\Gamma\) with residue \(1\), with
  \(\zeta_R(0)=-\tfrac12\) and \((tc)^{-0}=1\), contributing \(-\tfrac12\).
No other pole lies in \(-\delta<\Re z\le c_0\) because the other poles of
\(\Gamma\) are at \(-1,-2,\dots\) and \(\zeta_R(\alpha z)\) has only the pole
\(z=1/\alpha\). The shifted integral is \(O(t^\delta)\), since its modulus is
bounded by
\[
\frac{t^\delta c^\delta}{2\pi}\int_{-\infty}^{\infty}
|\Gamma(-\delta+iy)\,\zeta_R(-\alpha\delta+i\alpha y)|\,dy<\infty .
\]
This proves (3.9). \(\square\)

Apply Lemma 3.1 with
\[
\alpha=2s,\qquad c=\left(\frac{\pi}{L}\right)^{2s}.
\]
Then \(c^{-1/\alpha}=L/\pi\), and
\[
\frac{\Gamma(1/(2s))}{2s}\frac{L}{\pi}
=\frac{L}{2\pi s}\Gamma\!\left(\frac1{2s}\right).
\]
Thus
\[
\sum_{n\ge1}e^{-t\kappa_n^{2s}}
=\frac{L}{2\pi s}\Gamma\!\left(\frac1{2s}\right)t^{-1/(2s)}
-\frac12+O(t^\delta).
\]
Adding \(1\) gives (2.20); this is (2.21). This proves parts 1 and 2 of Theorem C.

For the zeta functions, for \(\Re z>1/(2s)\),
\[
\zeta_{0,s}(z)
=\sum_{n\ge1}(\kappa_n^{2s})^{-z}
=\left(\frac{L}{\pi}\right)^{2sz}\sum_{n\ge1}n^{-2sz}
=\left(\frac{L}{\pi}\right)^{2sz}\zeta_R(2sz),
\]
and the same formula holds for \(\zeta_{1,s}\) because the nonzero spectra coincide. The right-hand side has a unique simple pole at \(2sz=1\), i.e. \(z=1/(2s)\), with residue
\[
\left(\frac{L}{\pi}\right)^{1}\cdot
\frac{1}{2s}=\frac{L}{2\pi s}.
\]
It is holomorphic everywhere else. The classical values
\(\zeta_R(0)=-\tfrac12\) and \(\zeta_R'(0)=-\tfrac12\log(2\pi)\) give
\[
\zeta_{j,s}(0)=-\frac12,
\]
and
\[
\zeta'_{j,s}(0)
=2s\left[\log\!\left(\frac{L}{\pi}\right)\zeta_R(0)+\zeta_R'(0)\right]
=2s\left[-\frac12\log\!\left(\frac{L}{\pi}\right)
-\frac12\log(2\pi)\right]
=-s\log(2L).
\]
Therefore
\[
\det\nolimits_{\zeta}(\Delta_{j}^{s})
:=\exp\bigl(-\zeta'_{j,s}(0)\bigr)
=\exp\bigl(s\log(2L)\bigr)=(2L)^s.
\]
This proves (2.22)–(2.25).

Finally, the spectrum (2.10) is invariant under \(\lambda\mapsto-\lambda\). For \(\Re z>1/s\),
\[
\eta_{D_s}(z)
=\sum_{n\ge1}\left(\kappa_n^{-sz}-(\kappa_n^s)^{-z}\right)=0
\]
term by term, with analytic continuation zero for all \(z\in\mathbb C\). The kernel is one-dimensional, so the reduced value is \(1/2\). This proves (2.26).

---

## 4. What is new here, and scope

Part I proved the spectral fractional Hodge theorem on **closed** manifolds and listed boundary/APS and fractional zeta/eta invariants as open points. The present report proves a complete boundary model:

1. the absolute boundary condition is preserved by the spectral fractional exterior derivative for **every** \(s>0\), because in one dimension the nonzero Neumann and Dirichlet spectra coincide exactly;
2. the fractional Hodge decomposition, cohomology, Hodge–de Rham spectrum and index hold exactly with boundary;
3. the fractional fundamental theorem of calculus fails for every \(s\ne1\) even though the complex and its cohomology are exact; the defect is given by the explicit formula (2.15);
4. the fractional heat trace has an exact boundary constant \(\pm\frac12\) for all \(s>0\), which cancels in the supertrace \(1\);
5. the fractional zeta function, residue, special values and determinant are computed exactly, and the eta function of the self-adjoint fractional Hodge–de Rham operator vanishes identically.

**Limitations.** The argument is specific to the one-dimensional flat interval and to absolute boundary conditions. It does not treat non-flat manifolds with boundary, higher-dimensional absolute/relative complexes, or nonlocal APS boundary conditions; those remain outside the scope of this report. It also does not treat twisted/nonflat bundles (Part I open point 4) or non-spectral fractional Laplacians (Part I open point 6). No claim of literature priority is made.

---

## 5. Deterministic verification

The script `verify.py` (run with Python 3; output saved in `verify_output.txt`) performs deterministic symbolic and numerical checks:

- symbolic verification of the mode formulas (3.1)–(3.4), the adjunction and Hodge identities for generic \(L,s\);
- finite-mode matrix checks of \(D_s\) spectrum symmetry, kernel dimension, index and eta cancellation;
- numerical verification of the boundary Stokes defect (2.15)–(2.16) for several \(L,s,n,a,b\);
- exact geometric-sum check at \(s=1/2\) for the heat traces, and numerical asymptotic checks of (2.20)–(2.21) confirming the boundary coefficient \(\pm\tfrac12\) for several values of \(s\);
- numerical and symbolic checks of the zeta residue (2.23), values (2.24) and determinant (2.25) using high-precision Hurwitz/Riemann zeta evaluation;
- check of the closed-circle identity \(K_{0,s}+K_{1,s}=1+2\sum_{n\ge1}e^{-t n^{2s}}\) at \(L=\pi\) as a consistency check with the archived closed-manifold formula.

All checks must pass; the output ends with `ALL CHECKS PASSED`.
