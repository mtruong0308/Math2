# Time-fractional Schrödinger dynamics: unitary no-go theorems, Mittag–Leffler propagators, probability sources, and positivity thresholds

**Member:** m1 (swarm `smy3ieoz7`)  
**Scope/status:** rigorous model-level results for autonomous equations with Caputo, Riemann–Liouville, and (zero-extended) Marchaud time derivatives. No claim of physical replacement for standard quantum mechanics and no literature-priority claim is made. Space-fractional operators, fractional path integrals, and fractional Fourier transforms are outside this direction.

---

## 0. Summary

Let \(0<\alpha\le 2\), and let \(\tau>0\) be a fixed time scale with dimension \(T\). The dimensionally consistent time-fractional Schrödinger equation studied here is

\[
 i\,\frac{\hbar}{\tau^{\,1-\alpha}}\;{}^{C}D_{0+}^{\alpha}\psi(t)=H\psi(t),
 \qquad
 H=-\frac{\hbar^{2}}{2m}\Delta+V,
\tag{0.1}
\]

with self-adjoint \(H\) on \(L^{2}(\mathbb R^{d})\). At \(\alpha=1\), (0.1) is the ordinary Schrödinger equation. In spectral form, writing \(A=-i\tau^{1-\alpha}H/\hbar\), equation (0.1) is \({}^{C}D_{0+}^{\alpha}\psi=A\psi\).

The principal exact results are:

1. The unique scalar Caputo mode is the Mittag–Leffler function \(E_{\alpha}(At^{\alpha})\); it is not additive-semigroup and cannot be unitary for \(\alpha\ne1\) (Theorem 2.4).
2. For smooth spectral data, the norm has the exact small-time expansion
   \[
   \|\psi(t)\|^{2}=\|\psi(0)\|^{2}
   +\kappa(\alpha)\,\|A\psi(0)\|^{2}\,t^{2\alpha}+O(t^{3\alpha}),
   \qquad
   \kappa(\alpha)=\frac{1}{\Gamma(\alpha+1)^{2}}-\frac{2}{\Gamma(2\alpha+1)} .
   \tag{0.2}
   \]
   The sharp sign theorem is \(\kappa(\alpha)<0\) for \(0<\alpha<1\), \(\kappa(1)=0\), and \(\kappa(\alpha)>0\) for \(1<\alpha\le2\) (Lemma 2.2, Theorem 2.3). Thus probability is lost to second order for \(\alpha<1\), and gained for the zero-first-derivative Caputo branch with \(\alpha>1\).
3. For every nonzero eigenstate \(H\phi=E\phi\), the mode ratio is \(|E_{\alpha}(-iy)|^{2}\) with \(y=\tau^{1-\alpha}Et^{\alpha}/\hbar\). For \(0<\alpha<1\) it decreases initially and tends to \(0\) as \(y\to\infty\); for \(1<\alpha\le2\) it increases initially and grows exponentially for large \(y\); only \(\alpha=1\) gives constant modulus (Corollary 2.6).
4. Riemann–Liouville and zero-extended Marchaud derivatives have a different natural initial datum and a singular propagator \(t^{\alpha-1}E_{\alpha,\alpha}(At^{\alpha})\). For nonzero datum it diverges as \(t\downarrow0\); its squared norm is time-integrable near \(0\) exactly when \(\alpha>1/2\) (Propositions 2.7 and 2.8).
5. The natural fractional flux gives an exact local continuity equation with a generally nonzero source \(S_{f}\) (Theorem 3.1). For a periodic free plane wave the source is explicit and nonzero (Proposition 3.2).
6. The fractional Liouville–von Neumann equation in an energy eigenbasis has a trace-preserving Schur-multiplier solution. For \(0<\alpha\le1\) this map is completely positive, whereas for \(\alpha=3/2\) (with zero first derivative) it is not even positive: an explicit three-level determinant calculation gives a negative determinant (Theorems 4.1, 4.2 and Counterexample 4.4).
7. Fractional Caputo derivatives fail the product rule; consequently the fractional Schrödinger state map and the fractional Liouville map disagree even for pure states (Proposition 4.3). The \(0<\alpha\le1\) complete-positivity result is therefore not a unitary pure-state dynamics.

All numerical checks quoted below are reproduced by `source_verify.py` and saved in `source_verify_output.txt`.

---

## 1. Operators, conventions, and dimensions

### 1.1 Fractional operators

Let \(f\in AC([0,T];\mathcal H)\) for \(0<\alpha<1\), and let \(f'\in AC\) for \(1<\alpha\le2\), where \(\mathcal H\) is a complex Hilbert space. The Riemann–Liouville integral is

\[
 I_{0+}^{\beta}f(t)=\frac{1}{\Gamma(\beta)}
 \int_{0}^{t}(t-s)^{\beta-1}f(s)\,ds,\qquad \beta>0.
\tag{1.1}
\]

**Definition 1.1** (Caputo, Riemann–Liouville, Marchaud). For \(0<\alpha<1\),

\[
 {}^{C}D_{0+}^{\alpha}f:=I_{0+}^{1-\alpha}f',
 \qquad
 D_{0+}^{\alpha}f:=\frac{d}{dt}I_{0+}^{1-\alpha}f.
\tag{1.2}
\]

For \(1<\alpha<2\),

\[
 {}^{C}D_{0+}^{\alpha}f:=I_{0+}^{2-\alpha}f'',
 \qquad
 D_{0+}^{\alpha}f:=\left(\frac{d}{dt}\right)^{2}I_{0+}^{2-\alpha}f.
\tag{1.3}
\]

At the endpoint \(\alpha=2\) we set \({}^{C}D_{0+}^{2}f:=f''\) and \(D_{0+}^{2}f:=f''\) (the zero-first-derivative endpoint of (1.3)).

For \(0<\alpha<1\), the zero-extended left Marchaud derivative is

\[
 D_{M,0+}^{\alpha}f(t):=
 \frac{\alpha}{\Gamma(1-\alpha)}
 \int_{0}^{\infty}\frac{f(t)-f(t-s)}{s^{1+\alpha}}\,ds,
\tag{1.4}
\]

where \(f(u):=0\) for \(u\le0\).

For sufficiently smooth \(f\),

\[
 D_{0+}^{\alpha}f(t)
 ={}^{C}D_{0+}^{\alpha}f(t)+\frac{f(0)}{\Gamma(1-\alpha)}\,t^{-\alpha}
\quad(0<\alpha<1),
\tag{1.5}
\]

and, for \(1<\alpha\le2\),

\[
 D_{0+}^{\alpha}f(t)
 ={}^{C}D_{0+}^{\alpha}f(t)
 +\frac{f(0)}{\Gamma(1-\alpha)}t^{-\alpha}
 +\frac{f'(0)}{\Gamma(2-\alpha)}t^{1-\alpha}.
\tag{1.6}
\]

The right sides are understood on \(t>0\) pointwise for the stated smooth classes. The Laplace transform with real \(s>0\) gives, when the transforms exist,

\[
 \mathcal L[D_{0+}^{\alpha}f](s)
 =s^{\alpha}\widehat f(s)-\lim_{t\downarrow0}(I_{0+}^{1-\alpha}f)(t)
\]

for \(0<\alpha<1\), and

\[
 \mathcal L[{}^{C}D_{0+}^{\alpha}f](s)
 =\begin{cases}
 s^{\alpha}\widehat f(s)-s^{\alpha-1}f(0),&0<\alpha<1,\\[2mm]
 s^{\alpha}\widehat f(s)-s^{\alpha-1}f(0)-s^{\alpha-2}f'(0),&1<\alpha\le2.
 \end{cases}
\tag{1.7}
\]

### 1.2 Mittag–Leffler functions

For \(\alpha>0\), \(\beta\in\mathbb C\),

\[
 E_{\alpha,\beta}(z)=\sum_{k=0}^{\infty}\frac{z^{k}}{\Gamma(\alpha k+\beta)},
 \qquad E_{\alpha}(z):=E_{\alpha,1}(z).
\tag{1.8}
\]

The series is entire in \(z\). Termwise differentiation gives

\[
 \frac{d}{dt}E_{\alpha}(\lambda t^{\alpha})
 =\lambda t^{\alpha-1}E_{\alpha,\alpha}(\lambda t^{\alpha}),
\qquad
 \frac{d}{dt}\bigl[t^{\alpha-1}E_{\alpha,\alpha}(\lambda t^{\alpha})\bigr]
 =t^{\alpha-2}E_{\alpha,\alpha-1}(\lambda t^{\alpha}).
\tag{1.9}
\]

Also, for \(\Re s>|\lambda|^{1/\alpha}\) and \(\beta>0\),

\[
 \int_{0}^{\infty}e^{-st}t^{\beta-1}
 E_{\alpha,\beta}(\lambda t^{\alpha})\,dt
 =\frac{s^{\alpha-\beta}}{s^{\alpha}-\lambda}.
\tag{1.10}
\]

### 1.3 The time-fractional Schrödinger model and dimensional consistency

Let \([\hbar]=ET\), \([H]=E\), and \([D_{0+}^{\alpha}]=T^{-\alpha}\). Since \(\tau\) is a time scale,

\[
 \left[\frac{\hbar}{\tau^{1-\alpha}}\,{}^{C}D_{0+}^{\alpha}\right]
 =\frac{ET}{T^{1-\alpha}}\,T^{-\alpha}=E.
\tag{1.11}
\]

Thus (0.1) is dimensionally consistent. The parameter

\[
 A=-\frac{i\tau^{1-\alpha}}{\hbar}H
\tag{1.12}
\]

has dimension \(T^{-\alpha}\), so \(At^{\alpha}\) and \(E_{\alpha}(At^{\alpha})\) are dimensionless. If \(H\phi=E\phi\), define

\[
 \Omega_E:=\frac{\tau^{1-\alpha}E}{\hbar},
 \qquad [\Omega_E]=T^{-\alpha},
 \qquad y:=\Omega_E t^{\alpha}.
\tag{1.13}
\]

*Remark* (why a time scale is unavoidable in (0.1)). Writing \(i\hbar{}^{C}D_t^{\alpha}\psi=H\psi\) has left side of dimension \(ET^{1-\alpha}\) and right side \(E\); writing \(i^{\alpha}\hbar^{\alpha}{}^{C}D_t^{\alpha}\psi=H\psi\) has left side \(E^{\alpha}\). Unless \(\alpha=1\), a scale \(\tau\) or a fractional spectral power of \(H\) is required for dimensional homogeneity.

For the spatial part, when used,
\[
 H=-\frac{\hbar^{2}}{2m}\Delta+V(x),\qquad
 c:=\frac{\hbar^{2}}{2m},\quad [c]=EL^{2},
\tag{1.14}
\]
with \(V\) real-valued and \(H\) self-adjoint on its standard domain in \(L^{2}(\mathbb R^{d})\). Wavefunctions have \([\psi]=L^{-d/2}\), \(\rho=|\psi|^{2}\) has dimension \(L^{-d}\), and probability currents have dimension \(L^{-d}L/T\).

---

## 2. Autonomous Caputo dynamics

### 2.1 Scalar modes and bounded-operator propagator

**Proposition 2.1** (Caputo Mittag–Leffler mode). Let \(\lambda\in\mathbb C\).

1. For \(0<\alpha<1\), the unique solution in \(AC([0,T])\) of
   \[
   {}^{C}D_{0+}^{\alpha}f=\lambda f,\qquad f(0)=1
   \]
   is \(f(t)=E_{\alpha}(\lambda t^{\alpha})\).
2. For \(1<\alpha\le2\), the unique solution of
   \[
   {}^{C}D_{0+}^{\alpha}f=\lambda f,\qquad f(0)=1,\quad f'(0)=0
   \]
   is again \(f(t)=E_{\alpha}(\lambda t^{\alpha})\).
3. If \(A\) is a bounded operator on \(\mathcal H\) and \(\psi_0\in\mathcal H\), then the unique solution of
   \[
   {}^{C}D_{0+}^{\alpha}\psi=A\psi,\qquad
   \psi(0)=\psi_0,\quad(\psi'(0)=0\text{ if }1<\alpha\le2)
   \]
   is
   \[
   \psi(t)=E_{\alpha}(At^{\alpha})\psi_0
   =\sum_{k=0}^{\infty}\frac{A^{k}\psi_0}{\Gamma(\alpha k+1)}\,t^{\alpha k}.
   \tag{2.1}
   \]

*Proof.* For \(k\ge1\), termwise Caputo differentiation of \(t^{\alpha k}\) gives
\[
{}^{C}D_{0+}^{\alpha}(t^{\alpha k})
=\frac{\Gamma(\alpha k+1)}{\Gamma(\alpha k+1-\alpha)}t^{\alpha(k-1)}
=\frac{\Gamma(\alpha k+1)}{\Gamma(\alpha(k-1)+1)}t^{\alpha(k-1)}.
\]
The \(k=0\) term is constant and has Caputo derivative \(0\). Summing yields \({}^{C}D_{0+}^{\alpha}E_{\alpha}(\lambda t^{\alpha})=\lambda E_{\alpha}(\lambda t^{\alpha})\). The Laplace transform (1.7) gives \(\widehat f(s)=s^{\alpha-1}/(s^{\alpha}-\lambda)\) for \(0<\alpha<1\), and the same with \(f'(0)=0\) for \(1<\alpha\le2\); uniqueness follows from the equivalent Volterra equation \(I_{0+}^{\alpha}({}^{C}D_{0+}^{\alpha}f)=f-f(0)\) (equal to \(f-f(0)-tf'(0)\) when \(1<\alpha\le2\)). The bounded-operator statement follows by norm convergence of the series on compact time intervals and uniqueness of the equivalent Volterra equation \(I_{0+}^{\alpha}({}^{C}D^\alpha\psi)=\psi-\psi_0\) (plus the linear term, which vanishes here for \(1<\alpha\le2\)). ∎

*Remark.* For unbounded self-adjoint \(H\), (0.1) may be interpreted by spectral calculus as
\[
\psi(t)=E_{\alpha}\!\left(-i\frac{\tau^{1-\alpha}H}{\hbar}t^{\alpha}\right)\psi_0
\tag{2.2}
\]
whenever the multiplier is bounded on the spectral measure (it is bounded on the imaginary axis for \(0<\alpha<1\)); on eigenvectors it reduces to the scalar formula. The expansion theorems below are stated for bounded/finite-dimensional \(A\) or smooth spectral vectors so all remainders are controlled.

### 2.2 The exact second-order coefficient

**Lemma 2.2** (sign of the coefficient). Define
\[
 \kappa(\alpha):=\frac{1}{\Gamma(\alpha+1)^{2}}
 -\frac{2}{\Gamma(2\alpha+1)},\qquad \alpha>0.
\tag{2.3}
\]
Then
\[
 \kappa(\alpha)<0\ (0<\alpha<1),\qquad
 \kappa(1)=0,\qquad
 \kappa(\alpha)>0\ (\alpha>1).
\tag{2.4}
\]

*Proof.* Let \(g(\alpha)=\log\Gamma(2\alpha+1)-2\log\Gamma(\alpha+1)\). Using \(\psi_{\mathrm{dig}}:=\Gamma'/\Gamma\),
\[
g'(\alpha)=2\psi_{\mathrm{dig}}(2\alpha+1)-2\psi_{\mathrm{dig}}(\alpha+1).
\]
The digamma function is strictly increasing on \((0,\infty)\), since
\(\psi_{\mathrm{dig}}'(x)=\sum_{n=0}^{\infty}(n+x)^{-2}>0\). Hence \(g'(\alpha)>0\), so \(g\) is strictly increasing. Moreover
\[
g(1)=\log\Gamma(3)-2\log\Gamma(2)=\log 2.
\]
Therefore \(g(\alpha)<\log 2\) for \(0<\alpha<1\) and \(g(\alpha)>\log 2\) for \(\alpha>1\). Exponentiating gives
\[
\Gamma(2\alpha+1)\mathrel{\substack{<\\[-2mm]>}}2\Gamma(\alpha+1)^{2}
\quad\Longleftrightarrow\quad
\alpha\mathrel{\substack{<\\[-2mm]>}}1,
\]
with equality only at \(\alpha=1\). Substitution in
\[
\kappa(\alpha)=
\frac{\Gamma(2\alpha+1)-2\Gamma(\alpha+1)^{2}}
{\Gamma(\alpha+1)^{2}\Gamma(2\alpha+1)}
\]
gives the stated sign of \(\kappa(\alpha)\). ∎

### 2.3 Probability norm: sharp small-time threshold

**Theorem 2.3** (small-time probability law). Let \(A\) be bounded and skew-adjoint on a complex Hilbert space \(\mathcal H\) (so \(A^{*}=-A\)), and let \(\psi(t)=E_{\alpha}(At^{\alpha})\psi_0\) be the Caputo solution of Proposition 2.1. Then, for every \(\alpha\in(0,2]\),
\[
 \|\psi(t)\|^{2}
 =\|\psi_0\|^{2}
 +\kappa(\alpha)\,\|A\psi_0\|^{2}\,t^{2\alpha}
 +O(t^{3\alpha})\qquad(t\downarrow0).
\tag{2.5}
\]
In particular:

- if \(0<\alpha<1\) and \(A\psi_0\ne0\), then \(\|\psi(t)\|<\|\psi_0\|\) for all sufficiently small \(t>0\);
- if \(1<\alpha\le2\), with the zero-first-derivative Caputo branch, and \(A\psi_0\ne0\), then \(\|\psi(t)\|>\|\psi_0\|\) for all sufficiently small \(t>0\);
- if \(\alpha=1\), the norm is constant, as follows also from skew-adjointness.

For the Schrödinger equation (0.1), \(A=-i\tau^{1-\alpha}H/\hbar\), so
\[
\|A\psi_0\|^{2}=\frac{\tau^{2(1-\alpha)}}{\hbar^{2}}\|H\psi_0\|^{2}.
\tag{2.6}
\]

*Proof.* The Mittag–Leffler series gives
\[
\psi(t)=\psi_0+\frac{t^{\alpha}}{\Gamma(\alpha+1)}A\psi_0
+\frac{t^{2\alpha}}{\Gamma(2\alpha+1)}A^{2}\psi_0+O(t^{3\alpha}).
\]
Taking norms, the cross term of order \(t^{\alpha}\) is
\[
\frac{2t^{\alpha}}{\Gamma(\alpha+1)}\Re\langle\psi_0,A\psi_0\rangle=0
\]
because \(A\) is skew-adjoint. At order \(t^{2\alpha}\),
\[
\|\psi(t)\|^{2}
=\|\psi_0\|^{2}
+t^{2\alpha}\left[
\frac{\|A\psi_0\|^{2}}{\Gamma(\alpha+1)^{2}}
+\frac{2}{\Gamma(2\alpha+1)}
\Re\langle\psi_0,A^{2}\psi_0\rangle
\right]+O(t^{3\alpha}).
\]
Since \(A^{*}=-A\), we have \(A^{2}=-A^{*}A\), hence
\(\langle\psi_0,A^{2}\psi_0\rangle=-\|A\psi_0\|^{2}\) is real. The bracket is exactly \(\kappa(\alpha)\|A\psi_0\|^{2}\). Apply Lemma 2.2. ∎

*Remark.* For unbounded self-adjoint \(H\), the same expansion holds for \(\psi_0\) in a suitable spectral domain by applying the scalar expansion under the spectral measure; for finite-dimensional Hamiltonians the theorem is complete as stated.

### 2.4 Unitary and semigroup no-go theorems

**Theorem 2.4** (no norm-preserving fractional propagator and no additive semigroup). Let \(A\) be bounded on a nonzero complex Hilbert space and let \(U_{\alpha}(t)=E_{\alpha}(At^{\alpha})\).

1. **Norm no-go.** If \(\|U_{\alpha}(t)x\|=\|x\|\) for every \(x\in\mathcal H\) and all sufficiently small \(t>0\), then either \(\alpha=1\), or \(A=0\). Equivalently, for \(\alpha\ne1\), no nontrivial Caputo evolution \(U_{\alpha}\) preserves the Hilbert norm. (When \(\alpha=1\), norm preservation additionally forces \(A\) to be skew-adjoint.)
2. **Semigroup obstruction.** If \(A\ne0\) and \(0<\alpha\le2\), \(\alpha\ne1\), then there exist \(t,s>0\) and \(x\) such that
   \[
   U_{\alpha}(t+s)x\ne U_{\alpha}(t)U_{\alpha}(s)x.
   \tag{2.7}
   \]
   More precisely, for \(A\ne0\), equality \(U_{\alpha}(t+s)=U_{\alpha}(t)U_{\alpha}(s)\) for all small \(t,s\) forces \(\alpha=1\) (in general the conclusion is \(\alpha=1\) or \(A=0\)).

*Proof.* (1) The order-\(t^{\alpha}\) term in
\(\|U_\alpha(t)x\|^2=\|x\|^2+\frac{2t^\alpha}{\Gamma(\alpha+1)}\Re\langle x,Ax\rangle+O(t^{2\alpha})\)
vanishes for every \(x\). For bounded \(A\) this implies
\(\Re\langle x,Ax\rangle=0\) for all \(x\), hence the bounded self-adjoint operator \((A+A^*)/2\) is zero and \(A^*=-A\). Once \(A\) is skew-adjoint, Theorem 2.3 gives
\(\kappa(\alpha)\|Ax\|^{2}=0\) for all \(x\). If \(\alpha\ne1\), Lemma 2.2 gives \(\kappa(\alpha)\ne0\), hence \(A=0\).  
(2) Suppose \(U_{\alpha}(t+s)=U_{\alpha}(t)U_{\alpha}(s)\). Choose \(x\) with \(Ax\ne0\) and set \(t=s=h\downarrow0\). The coefficient of \(h^{\alpha}\) in the expansion of \(U_{\alpha}(2h)x\) is
\[
\frac{2^{\alpha}}{\Gamma(\alpha+1)}Ax,
\]
whereas the same coefficient in \(U_{\alpha}(h)U_{\alpha}(h)x\) is
\[
\frac{2}{\Gamma(\alpha+1)}Ax.
\]
Since \(Ax\ne0\), equality requires \(2^{\alpha}=2\), i.e. \(\alpha=1\). ∎

*Consequence.* In particular, a strongly continuous unitary propagator \(U(t+s)=U(t)U(s)\) solving the autonomous Caputo equation with \(\alpha\ne1\) cannot exist in any nontrivial finite-dimensional or bounded-generator sector. The lower endpoint \(0\) in \(D_{0+}^{\alpha}\) also breaks time-translation invariance and prevents an inverse group law in general.

### 2.5 Scalar eigenstates: global behavior on the imaginary axis

We use the standard asymptotic behavior of the Mittag–Leffler function along the negative imaginary axis (a classical contour-integral result; see references).

**Lemma 2.5** (imaginary-axis asymptotics). Let \(y>0\).

- If \(0<\alpha<1\),
  \[
  E_{\alpha}(-iy)=-\frac{1}{(-iy)\Gamma(1-\alpha)}+O(y^{-2})
  =\frac{-i}{y\Gamma(1-\alpha)}+O(y^{-2}),
  \qquad y\to\infty,
  \tag{2.8}
  \]
  so \(|E_{\alpha}(-iy)|\sim \dfrac{1}{y\Gamma(1-\alpha)}\to0\).
- At \(\alpha=1\), \(E_{1}(-iy)=e^{-iy}\), so \(|E_{1}(-iy)|=1\).
- If \(1<\alpha\le2\),
  \[
  E_{\alpha}(-iy)\sim \frac{1}{\alpha}
  \exp\!\left(y^{1/\alpha}e^{-i\pi/(2\alpha)}\right),
  \qquad y\to\infty,
  \tag{2.9}
  \]
  and hence
  \[
  |E_{\alpha}(-iy)|\sim \frac{1}{\alpha}
  \exp\!\left(y^{1/\alpha}\cos\frac{\pi}{2\alpha}\right)\to\infty,
  \tag{2.10}
  \]
  because \(0<\pi/(2\alpha)<\pi/2\) for \(\alpha>1\).

**Corollary 2.6** (fractional energy eigenstates). Let \(H\phi_E=E\phi_E\), \(E\ne0\), and set
\(\Omega_E=\tau^{1-\alpha}E/\hbar\). The scalar Caputo solution with \(\psi_E(0)=\phi_E\) (and zero first derivative if \(1<\alpha\le2\)) is
\[
 \psi_E(t)=f_{\alpha}(t)\phi_E,\qquad
 f_{\alpha}(t)=E_{\alpha}(-i\Omega_E t^{\alpha}).
\tag{2.11}
\]
Its Born mass ratio is
\[
 \frac{\|\psi_E(t)\|^{2}}{\|\phi_E\|^{2}}
 =|E_{\alpha}(-i\Omega_E t^{\alpha})|^{2}.
\tag{2.12}
\]
Consequently, writing \(y_E:=|\Omega_E|t^{\alpha}\ge0\):

- \(0<\alpha<1\): ratio \(=1+\kappa(\alpha)\Omega_E^{2}t^{2\alpha}+O(t^{3\alpha})<1\) for small \(t>0\), and ratio \(\to0\) as \(t\to\infty\);
- \(\alpha=1\): ratio \(=1\) for all \(t\);
- \(1<\alpha\le2\): ratio \(=1+\kappa(\alpha)\Omega_E^{2}t^{2\alpha}+O(t^{3\alpha})>1\) for small \(t>0\), and grows exponentially as
  \[
  |f_\alpha(t)|^{2}\sim \alpha^{-2}
  \exp\!\left(2y_E^{1/\alpha}
  \cos\frac{\pi}{2\alpha}\right).
  \tag{2.13}
  \]
  If \(\Omega_E=0\), i.e. \(E=0\), the mode is constant.

More explicitly, for \(E>0\) one has \(\Omega_E t^\alpha=+y_E\) and the argument of \(E_\alpha\) is \(-iy_E\); for \(E<0\) one has \(\Omega_E t^\alpha=-y_E\) and the argument is \(+iy_E=\overline{-iy_E}\). In both branches the modulus is the same, because \(E_\alpha(\bar z)=\overline{E_\alpha(z)}\), and the exponential rate (2.13) applies without change. ∎

Numerical check (`source_verify_output.txt`, Sections 2 and 4): for \(\alpha=0.5\) and \(0.8\), \(|E_\alpha(-iy)|^2\) decreases from \(1\) (at \(y=0\)) toward \(0\), while for \(\alpha=1.2,1.5,2\) it increases without bound; for example at \(y=10\), the values are \(0.003216\) (\(\alpha=0.5\)), \(46.385\) (\(\alpha=1.5\)), and \(21.770\) (\(\alpha=2\)).

### 2.6 Riemann–Liouville and Marchaud derivatives

**Proposition 2.7** (RL propagator and singular initial behavior). Let \(A\) be bounded and \(0<\alpha<1\). The solution of
\[
 D_{0+}^{\alpha}\psi=A\psi,\qquad
 \lim_{t\downarrow0}(I_{0+}^{1-\alpha}\psi)(t)=q
\tag{2.14}
\]
is
\[
 \psi(t)=t^{\alpha-1}E_{\alpha,\alpha}(At^{\alpha})q
 =\sum_{k=0}^{\infty}\frac{A^{k}q}{\Gamma(\alpha(k+1))}\,t^{\alpha(k+1)-1}.
\tag{2.15}
\]
If \(q\ne0\), then as \(t\downarrow0\),
\[
 \|\psi(t)\|\sim \frac{\|q\|}{\Gamma(\alpha)}\,t^{\alpha-1}\longrightarrow\infty,
\tag{2.16}
\]
so the Born norm is infinite at the initial time. Moreover,
\[
 \int_0^\varepsilon\|\psi(t)\|^{2}\,dt<\infty
 \quad\Longleftrightarrow\quad \alpha>\frac12
\tag{2.17}
\]
for sufficiently small \(\varepsilon>0\) and \(q\ne0\).

*Proof.* Apply the Laplace transform (1.7): \((s^{\alpha}-A)\widehat\psi(s)=q\), so by (1.10) with \(\beta=\alpha\) and \(\lambda\) spectral, (2.15) follows. The expansion starts with \(t^{\alpha-1}/\Gamma(\alpha)q\), giving (2.16); since \(t^{2\alpha-2}\in L^{1}(0,\varepsilon)\) iff \(2\alpha-2>-1\), (2.17) follows. ∎

**Proposition 2.8** (imposing ordinary initial data on RL; Marchaud). Let \(0<\alpha<1\), \(A\) bounded, and suppose \(\psi\in C^{1}([0,T];\mathcal H)\) solves \(D_{0+}^{\alpha}\psi=A\psi\) on \((0,T]\) with \(\psi(0)=\psi_0\). If \(\psi_0\ne0\), no such solution can exist. Moreover, for every sufficiently smooth zero-extended \(f\),
\[
 D_{M,0+}^{\alpha}f(t)=D_{0+}^{\alpha}f(t)\qquad(t>0),
\tag{2.18}
\]
so the Marchaud derivative inherits the RL conclusions of Propositions 2.7 and the impossibility just stated.

*Proof.* By (1.5), \(D_{0+}^{\alpha}\psi(t)={}^{C}D_{0+}^{\alpha}\psi(t)+\psi_0t^{-\alpha}/\Gamma(1-\alpha)\). If \(\psi\in C^{1}\), then \(\|I_{0+}^{1-\alpha}\psi'(t)\|\le C t^{1-\alpha}/(1-\alpha)\to0\) as \(t\downarrow0\); thus \({}^{C}D_{0+}^{\alpha}\psi(t)\to0\). The singular term \(\psi_0t^{-\alpha}/\Gamma(1-\alpha)\) is unbounded, whereas \(A\psi(t)\to A\psi_0\) is bounded. Contradiction if \(\psi_0\ne0\).

For (2.18), write (1.4) as
\[
\int_0^\infty \frac{f(t)-f(t-s)}{s^{1+\alpha}}ds
=\int_0^t\frac{f(t)-f(t-s)}{s^{1+\alpha}}ds
+\frac{f(t)}{\alpha}t^{-\alpha}.
\]
Set \(g(s)=f(t)-f(t-s)\). Integration by parts with \(v=-s^{-\alpha}/\alpha\) gives
\[
\alpha\int_0^t\frac{g(s)}{s^{1+\alpha}}ds
=-\frac{f(t)-f(0)}{t^\alpha}
+\int_0^t\frac{f'(t-s)}{s^\alpha}ds.
\]
After the change of variable \(u=t-s\) and multiplying by \(1/\Gamma(1-\alpha)\),
\[
D_{M,0+}^{\alpha}f(t)
=\frac{f(0)}{\Gamma(1-\alpha)}t^{-\alpha}
+\frac{1}{\Gamma(1-\alpha)}\int_0^t\frac{f'(u)}{(t-u)^\alpha}du
=D_{0+}^{\alpha}f(t).
\]
∎

Numerical check (`source_verify_output.txt`, Section 5): for \(\alpha=0.5\), the modulus of the RL mode at \(t=10^{-7}\) is \(1784.1240\), versus the leading singularity \(t^{\alpha-1}/\Gamma(\alpha)=1784.1241\); ratios approach \(1\).

---

## 3. Local continuity equation and source term

Let \(0<\alpha<1\) and consider (0.1) with \(H=-c\Delta+V\), \(c=\hbar^{2}/(2m)\), in a smooth classical regime. Put
\[
 \beta:=\frac{\tau^{1-\alpha}}{\hbar},\quad [\beta]=E^{-1}T^{-\alpha},
 \qquad
 \eta(t,x):=D_{0+}^{1-\alpha}\psi(t,x)
 =\partial_t I_{0+}^{\alpha}\psi(t,x).
\tag{3.1}
\]
Notice \([\eta]=T^{\alpha-1}[\psi]\).

Because \(I_{0+}^{\alpha}({}^{C}D_{0+}^{\alpha}\psi)=\psi-\psi(0)\) and
\({}^{C}D_{0+}^{\alpha}\psi=-i\beta H\psi\), differentiating in \(t\) yields
\[
 \psi_t(t)=-i\beta\,H\eta(t),
\tag{3.2}
\]
where time independence of \(H\) was used to commute \(H\) with \(\partial_tI_{0+}^{\alpha}\). The conjugate equation is
\[
 \overline{\psi}_t(t)=i\beta\,H\overline{\eta}(t)
\tag{3.3}
\]
because \(H\) has real coefficients.

Define the pair flux
\[
 j_f(t,x):=-i\beta c\Bigl(\overline\psi\,\nabla\eta
 -\psi\,\nabla\overline{\eta}\Bigr).
\tag{3.4}
\]
At \(\alpha=1\), \(\beta=1/\hbar\), \(\eta=\psi\), and (3.4) is the standard quantum current
\[
 j=i\frac{\hbar}{2m}\bigl(\psi\nabla\overline\psi
 -\overline\psi\nabla\psi\bigr)
 =\frac{\hbar}{2mi}\bigl(\overline\psi\nabla\psi
 -\psi\nabla\overline\psi\bigr).
\tag{3.5}
\]

**Theorem 3.1** (exact continuity equation with source). In the smooth regime just stated, with \(\rho=|\psi|^{2}\), \(j_f\) as in (3.4), and \(\eta\) as in (3.1),
\[
 \boxed{\;
 \partial_t\rho+\nabla\cdot j_f=S_f,
 \;}
\tag{3.6}
\]
where
\[
 S_f(t,x)
 =2\beta\left[
 c\,\operatorname{Im}\bigl(\nabla\overline\psi\cdot\nabla\eta\bigr)
 -V\,\operatorname{Im}\bigl(\psi\,\overline{\eta}\bigr)
 \right].
\tag{3.7}
\]
Equivalently,
\[
 S_f=\tau^{1-\alpha}\left[
 \frac{\hbar}{m}\operatorname{Im}(\nabla\overline\psi\cdot\nabla\eta)
 -\frac{2V}{\hbar}\operatorname{Im}(\psi\overline{\eta})
 \right].
\tag{3.8}
\]
At \(\alpha=1\), \(S_f\equiv0\) and (3.6) is the usual source-free continuity equation. For \(\alpha\ne1\), \(S_f\) need not vanish and is not determined by the density alone.

*Proof.* From (3.2)–(3.3),
\[
\partial_t|\psi|^{2}
=\overline\psi\psi_t+\psi\overline\psi_t
=i\beta\bigl[\psi H\overline\eta-\overline\psi H\eta\bigr].
\]
Substituting \(H=-c\Delta+V\),
\[
\partial_t|\psi|^{2}
=i\beta c\bigl(\overline\psi\Delta\eta-\psi\Delta\overline\eta\bigr)
+i\beta V\bigl(\psi\overline\eta-\overline\psi\eta\bigr).
\tag{3.9}
\]
With \(j_f\) in (3.4),
\[
\nabla\cdot j_f
=-i\beta c\Bigl(
\nabla\overline\psi\cdot\nabla\eta
+\overline\psi\Delta\eta
-\nabla\psi\cdot\nabla\overline\eta
-\psi\Delta\overline\eta\Bigr).
\tag{3.10}
\]
Adding (3.9) and (3.10), the terms containing second derivatives cancel, leaving
\[
\partial_t|\psi|^{2}+\nabla\cdot j_f
=-i\beta c\bigl(\nabla\overline\psi\cdot\nabla\eta
-\nabla\psi\cdot\nabla\overline\eta\bigr)
+i\beta V(\psi\overline\eta-\overline\psi\eta).
\]
Now
\[
\nabla\overline\psi\cdot\nabla\eta
-\nabla\psi\cdot\nabla\overline\eta
=2i\,\operatorname{Im}(\nabla\overline\psi\cdot\nabla\eta),
\]
and
\[
\psi\overline\eta-\overline\psi\eta
=2i\,\operatorname{Im}(\psi\overline\eta).
\]
Thus
\[
\partial_t|\psi|^{2}+\nabla\cdot j_f
=2\beta c\,\operatorname{Im}(\nabla\overline\psi\cdot\nabla\eta)
-2\beta V\,\operatorname{Im}(\psi\overline\eta),
\]
which is (3.7). At \(\alpha=1\), \(\eta=\psi\), and both imaginary parts vanish: \(\nabla\overline\psi\cdot\nabla\psi=|\nabla\psi|^{2}\in\mathbb R\), and \(\psi\overline\psi=|\psi|^{2}\in\mathbb R\). ∎

*Remark.* The flux (3.4) uses the pair \((\psi,\eta)\), not \(\psi\) alone, because the inverse of a Caputo derivative is nonlocal in time. One may add to \(j_f\) any divergence-free vector field without changing (3.6), and one may transfer a divergence part between a modified flux and \(S_f\); the nonzero total source is invariant under decay-at-infinity boundary conditions. The next proposition produces a case where the local source is explicitly nonzero.

**Proposition 3.2** (nonzero source for a periodic free plane wave). Let the spatial domain be a circle of length \(L\), let \(k=2\pi n/L\), and take
\[
\phi_k(x)=L^{-1/2}e^{ikx},\quad E_k=\frac{\hbar^{2}k^{2}}{2m},\quad
\Omega_k=\frac{\tau^{1-\alpha}E_k}{\hbar}.
\]
Then
\[
\psi_k(x,t)=f(t)\phi_k(x),\quad
f(t)=E_{\alpha}(-i\Omega_k t^{\alpha}),
\tag{3.11}
\]
\[
\eta_k(x,t)=g(t)\phi_k(x),\quad
g(t)=\frac{f'(t)}{-i\Omega_k}
=t^{\alpha-1}E_{\alpha,\alpha}(-i\Omega_k t^{\alpha}),
\tag{3.12}
\]
and \(j_f\) is spatially constant, so \(\nabla\cdot j_f=0\). The source (3.7) is
\[
 S_f(x,t)=2\Omega_k|\phi_k(x)|^{2}
 \operatorname{Im}\bigl(\overline{f(t)}\,g(t)\bigr)
 =\frac{1}{L}\frac{d}{dt}|f(t)|^{2}
 =\frac{\partial}{\partial t}|\psi_k(x,t)|^{2}.
\tag{3.13}
\]
For \(\alpha<1\), \(k\ne0\), and sufficiently small \(t>0\), this is nonzero and negative:
\[
 S_f(x,t)\sim \frac{2\alpha\kappa(\alpha)\Omega_k^{2}}{L}\,
 t^{2\alpha-1}\ne0.
\tag{3.14}
\]
In particular, no source-free local continuity equation with a decaying spatial current can hold for this mode, since its total mass actually decreases.

*Proof.* Equation (3.11) is Corollary 2.6. Equation (3.12) follows from (1.9) and the scalar Caputo equation. With \(\psi=f\phi\), \(\eta=g\phi\), and \(\phi=L^{-1/2}e^{ikx}\),
\[
\nabla\overline\psi\cdot\nabla\eta
=\overline f g\,(\overline{\nabla\phi}\cdot\nabla\phi)
=k^{2}L^{-1}\overline f g.
\]
Thus (3.7) with \(V=0\), \(\beta c k^{2}=\tau^{1-\alpha}c k^{2}/\hbar=\Omega_k\) gives
\(S_f=2\beta c k^{2}L^{-1}\operatorname{Im}(\overline f g)
=2\Omega_kL^{-1}\operatorname{Im}(\overline f g)\).
On the other hand \(f'=-i\Omega_k g\), so
\[
\frac{d}{dt}|f|^{2}=2\Re(\overline f f')
=2\Re(-i\Omega_k\overline f g)
=2\Omega_k\operatorname{Im}(\overline f g).
\]
Hence (3.13). Finally, from \(|f|^{2}=1+\kappa(\alpha)\Omega_k^{2}t^{2\alpha}+O(t^{3\alpha})\), its derivative is \(2\alpha\kappa(\alpha)\Omega_k^{2}t^{2\alpha-1}+O(t^{3\alpha-1})\), giving (3.14). Also the spatial flux (3.4) is proportional to \(ik\overline f g-(-ik)f\overline g=2ik\Re(\overline f g)\), independent of \(x\), so its divergence vanishes. ∎

Numerical check (`source_verify_output.txt`, Section 6): at \(\alpha=0.5\), \(\Omega=0.5\), \(t=0.5\), the source divided by \(|\phi|^{2}\), the analytic derivative \(d|f|^{2}/dt\), and a numerical finite difference agree to \(2.2\times10^{-65}\).

---

## 4. Density operators, complete positivity, and incompatibility with pure-state evolution

### 4.1 Fractional Liouville–von Neumann equation in an energy eigenbasis

Let \(\dim\mathcal H=d<\infty\) and let \(H\) be diagonal in an orthonormal basis \(|0\rangle,\dots,|d-1\rangle\):
\[
 H|n\rangle=E_n|n\rangle.
\]
Consider the fractional Liouville–von Neumann equation
\[
 i\,\frac{\hbar}{\tau^{1-\alpha}}\,
 {}^{C}D_{0+}^{\alpha}\rho(t)=[H,\rho(t)],
 \qquad \rho(0)=\rho_0,
\tag{4.1}
\]
with ordinary derivative datum \(\rho'(0)=0\) added when \(1<\alpha\le2\). Since the Caputo derivative acts entrywise,
\[
 {}^{C}D_{0+}^{\alpha}\rho_{mn}
 =-i\Omega_{mn}\rho_{mn},
\qquad
 \Omega_{mn}:=\frac{\tau^{1-\alpha}(E_m-E_n)}{\hbar}.
\tag{4.2}
\]
By Proposition 2.1,
\[
 \boxed{\;
 \rho_{mn}(t)=\rho_{mn}(0)\,
 E_{\alpha}\!\left(-i\frac{\tau^{1-\alpha}(E_m-E_n)}{\hbar}t^{\alpha}\right).
 \;}
\tag{4.3}
\]

**Theorem 4.1** (trace preservation and Schur multiplier). For \(0<\alpha<1\), any initial density operator (\(\rho_0=\rho_0^{*}\ge0\), \(\operatorname{Tr}\rho_0=1\)) evolves by (4.3) to a trace-one Hermitian matrix. The map \(\Phi_t:M_d(\mathbb C)\to M_d(\mathbb C)\) is a diagonal Schur multiplier:
\[
 \Phi_t(X)_{mn}=c_{mn}(t)X_{mn},\qquad
 c_{mn}(t)=E_{\alpha}(-i(x_m(t)-x_n(t))),
\tag{4.4}
\]
where
\[
 x_m(t):=\frac{\tau^{1-\alpha}E_m}{\hbar}t^{\alpha}\in\mathbb R.
\tag{4.5}
\]
In particular \(c_{nn}=1\), so \(\operatorname{Tr}\Phi_t(X)=\operatorname{Tr}X\).

*Proof.* Diagonal entries satisfy \({}^{C}D_{0+}^{\alpha}\rho_{nn}=0\), hence by \(I_{0+}^{\alpha}0=\rho_{nn}(t)-\rho_{nn}(0)\), \(\rho_{nn}(t)=\rho_{nn}(0)\); trace is unchanged. Hermiticity follows because \(c_{nm}=\overline{c_{mn}}\) (the series has real coefficients and \(E_\alpha(\bar z)=\overline{E_\alpha(z)}\)). Formula (4.4) is (4.3) with \(x_m-x_n=\Omega_{mn}t^{\alpha}\) up to sign. ∎

### 4.2 A complete-positivity theorem below or at order one

We use the classical Pollard–Bernstein result: for \(0<\alpha\le1\), the function \(s\mapsto E_{\alpha}(-s)\) is completely monotone on \(s\ge0\). Hence there is a probability measure \(\mu_{\alpha}\) on \([0,\infty)\) such that
\[
 E_{\alpha}(-s)=\int_0^\infty e^{-s\lambda}\,\mu_{\alpha}(d\lambda),
 \qquad s\ge0.
\tag{4.6}
\]
Analytic continuation to the imaginary axis (justified by dominated convergence: \(F(s):=\int e^{-s\lambda}d\mu_\alpha(\lambda)\) and \(E_\alpha(-s)\) are analytic on \(\operatorname{Re}s>0\) and agree on \((0,\infty)\), hence on \(\operatorname{Re}s>0\); putting \(s=\varepsilon+iu\), \(\varepsilon\downarrow0\), gives \(E_\alpha(-(\varepsilon+iu))\to E_\alpha(-iu)\) and \(\int e^{-(\varepsilon+iu)\lambda}d\mu_\alpha\to\int e^{-iu\lambda}d\mu_\alpha\)) gives the characteristic function
\[
 \varphi_{\alpha}(u):=E_{\alpha}(-iu)
 =\int_0^\infty e^{-iu\lambda}\,\mu_{\alpha}(d\lambda),
 \qquad u\in\mathbb R.
\tag{4.7}
\]
This representation includes \(\alpha=1\), where \(\mu_1=\delta_1\) and \(\varphi_1(u)=e^{-iu}\).

**Theorem 4.2** (CPTP threshold \(0<\alpha\le1\)). For every \(0<\alpha\le1\) and every \(t\ge0\), the Schur-multiplier map \(\Phi_t\) in (4.4) is completely positive and trace preserving (CPTP) on \(M_d(\mathbb C)\).

*Proof.* A diagonal Schur multiplier \(X\mapsto C\circ X\), where \(C=(c_{mn})\), has Choi matrix
\[
 J(\Phi_t)=\sum_{m,n=0}^{d-1}|m\rangle\langle n|
   \otimes \Phi_t(|m\rangle\langle n|)
 =\sum_{m,n}c_{mn}\,|m,m\rangle\langle n,n|.
\tag{4.8}
\]
Its only nonzero block is the compression to \(\operatorname{span}\{|m,m\rangle\}\), which is the matrix \(C\). Hence \(\Phi_t\) is completely positive iff \(C\ge0\) (Choi's criterion; for this elementary case the observation is immediate). Now by (4.4) and (4.7),
\[
 c_{mn}=\varphi_{\alpha}(x_m-x_n).
\]
For arbitrary \(z\in\mathbb C^{d}\),
\[
\begin{aligned}
\sum_{m,n=0}^{d-1}\overline{z_m}\,z_n\,c_{mn}
&=\int_0^\infty\sum_{m,n}\overline{z_m}z_n
   e^{-i(x_m-x_n)\lambda}\,\mu_{\alpha}(d\lambda)\\
&=\int_0^\infty
 \left|\sum_{n=0}^{d-1}z_n e^{ix_n\lambda}\right|^{2}\mu_{\alpha}(d\lambda)\ge0.
\end{aligned}
\tag{4.9}
\]
Thus \(C\ge0\), and \(\Phi_t\) is completely positive. Trace preservation was proved in Theorem 4.1. ∎

*Remarks.*

1. For \(\alpha=1\), \(c_{mn}=e^{-i(x_m-x_n)}=u_m\overline{u_n}\) with \(u_m=e^{-ix_m}\), so \(C\) has rank one and \(\Phi_t(X)=U_tXU_t^{*}\) is unitary conjugation, as expected.
2. Even though \(\Phi_t\) is CPTP for \(0<\alpha<1\), it is not a quantum dynamical semigroup: a scalar entry with \(E_m\ne E_n\) obeys
   \[
   E_{\alpha}(-i\omega(t+s)^{\alpha})
   \ne E_{\alpha}(-i\omega t^{\alpha})E_{\alpha}(-i\omega s^{\alpha})
   \tag{4.10}
   \]
   for small \(t,s>0\), by the same order-\(h^\alpha\) coefficient argument as in Theorem 2.4. It is a non-Markovian one-parameter family without a linear semigroup generator.

### 4.3 Product-rule defect and pure-state/density inconsistency

The Caputo operator is not a derivation. For \(f,g\in C^{1}[0,T]\), direct splitting of the defining integral gives the exact identity
\[
 {}^{C}D_{0+}^{\alpha}(fg)(t)
 =g(0)\,{}^{C}D_{0+}^{\alpha}f(t)
 +f(t)\,{}^{C}D_{0+}^{\alpha}g(t)
 +R_{f,g}(t),
\tag{4.11}
\]
where
\[
 R_{f,g}(t)=\frac{1}{\Gamma(1-\alpha)}
 \int_0^t\left[
 f'(s)\bigl(g(s)-g(0)\bigr)
 +\bigl(f(s)-f(t)\bigr)g'(s)
 \right](t-s)^{-\alpha}\,ds.
\tag{4.12}
\]
Indeed, this follows by writing \(g(s)=g(0)+\int_0^s g'(u)\,du\) and \(f(s)=f(t)+\int_t^s f'(u)\,du\) in
\({}^{C}D_{0+}^{\alpha}(fg)=\Gamma(1-\alpha)^{-1}\int_0^t(f'g+fg')(t-s)^{-\alpha}ds\). The remainder vanishes termwise only in special cases (or in the \(\alpha\to1\) limit).

**Proposition 4.3** (the two fractional formalisms disagree). Consider a two-level system with \(H|0\rangle=0\), \(H|1\rangle=\hbar\omega|1\rangle\) with \(\omega\ne0\), \(0<\alpha<1\), and the pure initial state
\[
 \psi_0=\frac{|0\rangle+|1\rangle}{\sqrt2},
 \qquad
 \rho_0=|\psi_0\rangle\langle\psi_0|
 =\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
\]
Put \(y=\tau^{1-\alpha}\omega t^{\alpha}\), \(f(t)=E_{\alpha}(-iy)\). Then:

1. The fractional Schrödinger equation (0.1) yields the pure vector
   \[
   \psi(t)=\frac{1}{\sqrt2}
   \begin{pmatrix}1\\ f(t)\end{pmatrix},
   \qquad
   \|\psi(t)\|^{2}=\frac{1+|f(t)|^{2}}2<1
   \quad(t>0\text{ small}),
   \tag{4.13}
   \]
   so the unnormalized Born density \(|\psi(t)\rangle\langle\psi(t)|\) has trace \((1+|f|^2)/2\).
2. The fractional Liouville equation (4.1) with initial condition \(\rho(0)=\rho_0\) yields
   \[
   \rho(t)=\frac12
   \begin{pmatrix}1&\overline{f(t)}\\ f(t)&1\end{pmatrix},
   \qquad
   \operatorname{Tr}\rho(t)=1,
   \quad
   \operatorname{Tr}\rho(t)^{2}=\frac{1+|f(t)|^{2}}2<1.
   \tag{4.14}
   \]
3. The two matrices are unequal for every \(t>0\) with \(|f(t)|\ne1\) (in fact \(|f(t)|<1\) for all \(t>0\), see the proof). After normalizing (4.13), its diagonal weights are \(1/(1+|f|^{2})\) and \(|f|^{2}/(1+|f|^{2})\), whereas (4.14) has diagonal weights \(1/2,1/2\). Also the normalized state density is pure while (4.14) is mixed for \(0<|f|<1\).

*Proof.* Componentwise scalar solutions of Proposition 2.1 give (4.13). For (4.14), the diagonal entries are constant by Theorem 4.1; the off-diagonal entries solve \({}^{C}D^{\alpha}\rho_{01}=+i\tau^{1-\alpha}\omega\rho_{01}=+i\omega_{\alpha}\rho_{01}\), giving \(\rho_{01}=\overline{f}/2\). The trace and purity statements follow from the eigenvalues \((1\pm|f|)/2\). For \(0<\alpha<1\), Theorem 2.3 (or Lemma 2.5 plus \(|f|\to0\)) gives \(|f|\ne1\) near \(t>0\): indeed \(|f|^{2}=1+\kappa(\alpha)y^{2}+O(y^{3})\) with \(\kappa(\alpha)<0\). In fact \(|f(t)|<1\) for every \(t>0\): by (4.7), \(\varphi_\alpha(u)=E_\alpha(-iu)=\int_0^\infty e^{-iu\lambda}\,\mu_\alpha(d\lambda)\); if \(|\varphi_\alpha(u_0)|=1\) for some \(u_0\ne0\), then \(e^{-iu_0\lambda}\) is constant \(\mu_\alpha\)-a.e., so \(|\varphi_\alpha(nu_0)|=1\) for every \(n\ge1\) (if \(u_0<0\) use \(|\varphi_\alpha(-y)|=|\varphi_\alpha(y)|\)), contradicting \(\varphi_\alpha(y)=E_\alpha(-iy)\to0\) as \(y\to+\infty\) (Lemma 2.5, (2.8)). ∎

Hence the failure of the product rule (4.11) is not cosmetic: the natural fractional Schrödinger state equation and the natural fractional Liouville equation generate different dynamics already for a qubit. The CPTP property in Theorem 4.2 therefore belongs to the density-matrix equation, not to a unitary pure-state reduction of (0.1).

### 4.4 Failure of positivity above order one

The complete-positivity result of Theorem 4.2 does not extend to order \(3/2\).

**Counterexample 4.4** (negative determinant and positivity failure at \(\alpha=3/2\)). Let \(d=3\), \(H|n\rangle=n\hbar\omega|n\rangle\) for \(n=0,1,2\), and let
\[
 y:=\tau^{1-3/2}\omega t^{3/2}
   =\tau^{-1/2}\omega t^{3/2}>0.
\tag{4.15}
\]
Let \(\Phi_t\) be the Caputo solution (4.3) of order \(\alpha=3/2\) with initial derivative \(\rho'(0)=0\). Then the multiplier matrix is the Hermitian Toeplitz matrix
\[
 C_3(y)=
 \begin{pmatrix}
 1&\overline{f_1}&\overline{f_2}\\
 f_1&1&\overline{f_1}\\
 f_2&f_1&1
 \end{pmatrix},
 \qquad
 f_k:=E_{3/2}(-iky),\quad k=1,2.
\tag{4.16}
\]
As \(y\downarrow0\),
\[
 \det C_3(y)
 =-\frac{1715\pi-5296}{66150\pi}\,y^{6}+O(y^{8}),
\tag{4.17}
\]
whose coefficient is strictly negative because \(1715\pi>5296\). Hence, for all sufficiently small \(y>0\), \(\det C_3(y)<0\): \(C_3(y)\) is not positive semidefinite and \(\Phi_t\) is not completely positive. Moreover, it is not even positive: take the valid pure density matrix
\[
 \rho_0=\frac13
 \begin{pmatrix}1&1&1\\1&1&1\\1&1&1\end{pmatrix}
 =\left|\frac{|0\rangle+|1\rangle+|2\rangle}{\sqrt3}\right\rangle
 \left\langle\frac{|0\rangle+|1\rangle+|2\rangle}{\sqrt3}\right|.
\tag{4.18}
\]
Because every entry of \(\rho_0\) equals \(1/3\), the evolved matrix is
\(\rho(t)=C_3(y)/3\), whose determinant is also negative. Thus \(\rho(t)\) has a negative eigenvalue and is not a density operator.

*Proof.* Put \(u=-iy\), so \(u^{2}=-y^{2}\) and \(u^{6}=-y^{6}\). Write
\[
 f_k=\sum_{r=0}^{4}\frac{(ku)^r}{\Gamma(\frac32r+1)}+O(u^{5})
 =1+a k u+b k^{2}u^{2}+c k^{3}u^{3}+d k^{4}u^{4}+O(u^{5}),
\]
with
\[
 a=\frac{1}{\Gamma(5/2)}=\frac{4}{3\sqrt\pi},\quad
 b=\frac1{\Gamma(4)}=\frac16,\quad
 c=\frac1{\Gamma(11/2)}=\frac{32}{945\sqrt\pi},\quad
 d=\frac1{\Gamma(7)}=\frac1{720}.
\]
For a Toeplitz matrix with entries \(c_{mn}=f_{m-n}\), symbolic expansion of the \(3\times3\) determinant gives
\[
\det C_3
=4\bigl(6a^{2}d-6abc+2b^{3}-12bd+9c^{2}\bigr)u^{6}+O(u^{8}).
\tag{4.19}
\]
A direct rational calculation gives
\[
6a^{2}d-6abc+2b^{3}-12bd+9c^{2}
=\frac{1715\pi-5296}{264600\pi}>0.
\tag{4.20}
\]
Since \(u^{6}=-y^{6}\), (4.17) follows. Because \(\det(C_3/3)=\det C_3/27<0\), \(\rho(t)\) has at least one negative eigenvalue for small \(y>0\). ∎

Numerical check (`source_verify_output.txt`, Section 8): at \(\alpha=3/2\), \(y=0.05\), the smallest eigenvalue of \(C_3\) is approximately \(-1.1624\times10^{-3}\) and its determinant is \(-6.90466\times10^{-12}\), agreeing with the leading term \(-4(1715\pi-5296)/(264600\pi)y^{6}=-6.90449\times10^{-12}\). For comparison, at \(\alpha=0.5, y=0.5\) the eigenvalues are \(0.009516,0.295250,2.695234\), all positive, and at \(\alpha=0.99,y=1\) all are positive, consistent with Theorem 4.2.

---

## 5. Conclusions: what fractional time evolution can and cannot supply

Within the precise model class above:

**What is possible.**

- Fractional time derivatives define well-posed scalar/operator modes through Mittag–Leffler functions and can serve as non-Markovian attenuation kernels. For \(0<\alpha<1\), the eigenmode modulus decreases from one to zero, giving algebraic long-time memory decay rather than oscillation.
- The fractional Liouville equation in a fixed energy eigenbasis yields a trace-preserving Schur multiplier; for \(0<\alpha\le1\) it is completely positive (Theorem 4.2) and can thus describe an effective dephasing family at the density-matrix level, albeit without a semigroup generator.

**What is obstructed.**

- No nontrivial autonomous Caputo equation \({}^{C}D_{0+}^{\alpha}\psi=A\psi\) for \(\alpha\ne1\) can preserve the Hilbert norm for all states or form an additive semigroup (Theorem 2.4). In particular it cannot be the generator of unitary quantum evolution in the usual sense.
- For \(0<\alpha<1\), every nonzero energy eigenstate loses Born mass to second order and ultimately decays to zero; for \(1<\alpha\le2\) with the zero-first-derivative branch, it gains mass initially and grows exponentially (Corollary 2.6).
- The natural Riemann–Liouville/Marchaud initial datum produces a \(t^{\alpha-1}\) singularity and infinite norm at \(t=0\); imposing an ordinary nonzero initial value is inconsistent with a bounded classical right-hand side (Propositions 2.7–2.8).
- A local continuity equation can be written only with a nonlocal pair flux and a generally nonzero source \(S_f\) (Theorem 3.1). The source is explicitly nonzero for free plane waves (Proposition 3.2); this is the time-fractional counterpart of the source-term obstruction discussed for space-fractional equations in the background survey.
- The fractional Schrödinger state equation is incompatible with the fractional Liouville equation because \({}^{C}D^\alpha\) fails the product rule (Proposition 4.3).
- Above order one, even density-matrix positivity can fail: at \(\alpha=3/2\) the explicit three-level model gives a negative eigenvalue (Counterexample 4.4).

These statements do not rule out fractional calculus as an effective, dissipative, or coarse-grained description, nor do they address space-fractional Hamiltonians that remain self-adjoint and can generate unitary dynamics. They show that replacing the ordinary time derivative \(i\hbar\partial_t\) by a Caputo/RL/Marchaud derivative cannot simultaneously retain autonomous linearity, unitarity, semigroup composition, and the standard Born conservation law.

---

## 6. Open points

1. **Global imaginary-axis modulus.** Lemma 2.5 and Theorem 2.3 control small and large \(y\), and numerical evaluation shows \(|E_{\alpha}(-iy)|<1\) for all \(y>0\) when \(0<\alpha<1\); Proposition 4.3(3) now gives a short self-contained proof via (4.7) and Lemma 2.5. A complete characterization of the extrema of \(|E_{\alpha}(-iy)|\) remains open.
2. **Exact CP order threshold for all spectral spacings.** Theorem 4.2 is proved for \(0<\alpha\le1\), and Counterexample 4.4 disproves positivity at \(\alpha=3/2\). The behaviour for general \(\alpha\in(1,3/2)\), non-equally spaced energies, or nonzero initial derivative \(\rho'(0)\) remains to be classified.
3. **Unbounded-operator regularity.** The finite-dimensional/bounded-operator expansions are complete. For unbounded \(H\), optimal Sobolev/domain conditions on \(\psi_0\) for the source identity (3.6) near \(t=0\), especially when \(1/2<\alpha<1\) where the RL singularity is square-integrable, require a separate maximal-regularity analysis.
4. **Two-sided Marchaud/Weyl time operators.** Equation (2.18) treats the causal zero-extended version. Two-sided Weyl–Marchaud derivatives have no initial-value problem of the form studied here; whether they admit a different probabilistic or pseudo-unitary interpretation is outside this report.
