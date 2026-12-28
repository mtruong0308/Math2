# Local oscillatory singularity of the space-fractional wave kernel at the source

**Member:** `m3` (swarm `smy59stgp`), direction `d10`.
**Files of this directory:** `report.md` (this file), `sources.md`, `verify.py`, `verify_output.txt`.

**Status.** Complete proof of Theorem 1 below, with explicit constants and an explicit error rate, followed by its corollaries and a deterministic verification script. Archived statements are marked **[ARCHIVE]** and are not re-proved; every other statement is proved here from the classical facts listed in `sources.md`.

---

## 0. The archived open point settled here

The archived volume `results/fractional_pde_findings.tex`, Part V (*Space-fractional wave and Klein--Gordon equations*, member `m6` of swarm `smy3j7b6h`), defines on $\mathbb R^d$, $d\ge 1$, for $0<s<1$ and $m=0$ the fundamental kernels
\[
K_s(t,\cdot)=\mathcal F^{-1}\!\bigl[\cos(t|\xi|^s)\bigr],\qquad
L_s(t,\cdot)=\mathcal F^{-1}\!\left[\frac{\sin(t|\xi|^s)}{|\xi|^s}\right],
\]
with the Fourier convention
\(\widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx\),
\(f(x)=(2\pi)^{-d}\int_{\mathbb R^d}e^{ix\cdot\xi}\widehat f(\xi)\,d\xi\).
These are the fundamental distributions of \(\partial_t^2u+(-\Delta)^su=0\), where \((-\Delta)^s\) is the Riesz fractional Laplacian with Fourier multiplier \(|\xi|^{2s}\) **[ARCHIVE: Part V, (1.1), (3.4), (3.8)]**.

Its *Open points* section (Part V, `\section{Open points}`, item 2) states verbatim:

> “The value at \(x=0\) is a distributional singularity for \(0<s<1\); a precise local description (e.g.~oscillatory asymptotics as \(|x|\to0\)) is not included here.”

The same Part V proves that \(K_s\) and \(L_s\) are \(C^\infty\) on \(\mathbb R^d\setminus\{0\}\) and computes their large-\(|x|\) tails **[ARCHIVE: Part V, Lemma 3.2, Theorem 4]**. The follow-up report `results/fractional_pde_findings_ii/swarm_smy4zvbn2_m4/report.md` settled the complete nodal set at \(d=1,s=\tfrac12\) and explicitly recorded that “the local (oscillatory) expansion of \(K_{1/2}\) as \(x\to0\)” was not proved there. The present note settles Part V Open point 2 for the displacement kernel \(K_s\) in every dimension \(d\ge 1\) and every order \(0<s<1\), with explicit constants and error estimate.

---

## 1. Definitions and the main theorem

For \(t\ne0\) and \(x\ne0\), \(K_s(t,x)\) is the pointwise value of the tempered distribution \(K_s(t,\cdot)\); by Part V, Lemma 3.2 it is \(C^\infty\) on \(\mathbb R^d\setminus\{0\}\). Define, for \(d\ge1\), \(0<s<1\), \(t\ne0\),
\[
\gamma_{d,s}:=\frac{d(2-s)}{2(1-s)}>0,
\]
\[
C_{d,s}(t):=\frac{(s|t|)^{\frac{d}{2(1-s)}}}{(2\pi)^{d/2}\sqrt{1-s}}>0,
\]
\[
\Theta_{d,s}(t,x):=\frac{\pi(2-d)}{4}-(1-s)|t|\left(\frac{s|t|}{|x|}\right)^{\frac{s}{1-s}}.
\]

**Theorem 1 (local oscillatory asymptotics at the source).**
Let \(d\ge1\), \(0<s<1\) and \(t\ne0\). Then, as \(|x|\to0\) with \(x\ne0\),
\[
K_s(t,x)
=
\frac{(s|t|)^{\frac{d}{2(1-s)}}}{(2\pi)^{d/2}\sqrt{1-s}}\,
|x|^{-\frac{d(2-s)}{2(1-s)}}
\cos\!\left(
\frac{\pi(2-d)}4
-(1-s)|t|\left(\frac{s|t|}{|x|}\right)^{\frac{s}{1-s}}
\right)
+O\!\left(|x|^{-\gamma_{d,s}+\eta_{d,s}}\right),
\tag{1.1}
\]
where
\[
\eta_{d,s}:=\frac{s}{1-s}\,
\min\!\left\{1,\; d\!\left(\frac1s-\frac12\right)\right\}>0.
\tag{1.2}
\]
Equivalently, the leading term in (1.1) is nonzero and the error is
\(O(|x|^{-\gamma_{d,s}+\eta_{d,s}})=o(|x|^{-\gamma_{d,s}})\).
All constants are explicit and depend only on \(d,s,t\).

The proof occupies §§2--5. Its mechanism is a real-phase stationary analysis after the exact frequency rescaling \(\xi=\rho\eta\), with \(\rho=(s|t|/|x|)^{1/(1-s)}\); the dyadic estimates of §4 control the singular frequency origin and frequency infinity.

---

## 2. Classical analytical inputs

We use the following standard facts; full separation of archived, classical and new material is in `sources.md`.

**Lemma 2.1 (stationary phase, leading term with one-order remainder).**
Let \(U\subset\mathbb R^d\) be open, \(\phi\in C^\infty(U)\), \(\eta_0\in U\) with
\(\nabla\phi(\eta_0)=0\), and let
\(H=D^2\phi(\eta_0)\) be nonsingular. Let \(\chi\in C_c^\infty(U)\) be equal to \(1\) near \(\eta_0\). Then as \(\Lambda\to+\infty\),
\[
\int_{\mathbb R^d}\chi(\eta)e^{i\Lambda\phi(\eta)}\,d\eta
=
e^{i\Lambda\phi(\eta_0)}
\left(\frac{2\pi}{\Lambda}\right)^{d/2}
|\det H|^{-1/2}
e^{\,i\pi\,\mathrm{sgn}(H)/4}
+O(\Lambda^{-d/2-1}),
\tag{2.1}
\]
where \(\mathrm{sgn}(H)=\#\{\text{positive eigenvalues}\}-\#\{\text{negative eigenvalues}\}\) and the \(O\)-constant depends on \(\phi,\chi,d\) only.
This is the standard non-degenerate stationary phase theorem; for completeness, its proof consists of Taylor expansion of \(\phi\) at \(\eta_0\) to third order, the exact Fresnel integral
\(\int_{\mathbb R^d}e^{\frac{i\Lambda}{2}y^{\mathsf T}Hy}\,dy
=(2\pi/\Lambda)^{d/2}|\det H|^{-1/2}e^{i\pi\mathrm{sgn}(H)/4}\),
and scaling \(y=\Lambda^{-1/2}z\) with cutoffs at \(|z|\le\Lambda^{\varepsilon}\) and \(|z|\ge\Lambda^{\varepsilon}\) for a fixed \(0<\varepsilon<\frac12\).

**Lemma 2.2 (compact non-stationary estimate).**
Let \(V\subset\mathbb R^d\) be compact, \(\chi\in C_c^\infty(V)\), \(\phi\in C^\infty(V)\), and suppose
\(|\nabla\phi(\eta)|\ge c>0\) on \(V\). Then for every integer \(N\ge1\) and all \(\mu\ge1\),
\[
\left|\int_{\mathbb R^d}\chi(\eta)e^{i\mu\phi(\eta)}\,d\eta\right|
\le C_N\,\mu^{-N},
\tag{2.2}
\]
where \(C_N\) depends only on \(\chi,\phi,c,d,N\) (through finitely many derivatives). More generally the same bound holds with constants uniform in a family \(\{\phi_j\}\) for which derivatives up to order \(N\) are uniformly bounded and \(|\nabla\phi_j|\ge c>0\) on the fixed compact set.

*Proof.* Set \(L=\frac{1}{i\mu|\nabla\phi|^2}\nabla\phi\cdot\nabla\); then \(L e^{i\mu\phi}=e^{i\mu\phi}\). Integrating by parts \(N\) times and using that \(\chi\) has compact support gives (2.2). \(\square\)

**Lemma 2.3 (smooth dyadic partition).**
There exist smooth functions with the standard dyadic support and derivative bounds on shells
\(\{2^{-j-1}\le|\eta|\le 2^{-j}\}\) and \(\{2^j\le|\eta|\le2^{j+1}\}\) (\(j\ge1\)); we use this only to localize the sums below.

---

## 3. Exact rescaling and stationary points

The kernel is radial in \(x\) (its Fourier symbol is radial and real) and even in \(t\) (the symbol is even in \(t\)). Hence it suffices to prove (1.1) for \(t>0\) and \(x=r e_1\), \(r>0\), with \(e_1=(1,0,\dots,0)\in\mathbb R^d\); the general case follows by rotation and by replacing \(t\) by \(|t|\).

Put
\[
\rho:=\left(\frac{s t}{r}\right)^{\frac{1}{1-s}}>0,\qquad
\Lambda:=t\rho^s>0,\qquad r=ts\rho^{s-1}.
\tag{3.1}
\]
In the oscillatory integral of \(K_s(t,x)\) make the change of variables \(\xi=\rho\eta\):
\[
K_s(t,r e_1)
=\frac{\rho^d}{2(2\pi)^d}\bigl(J_+(\Lambda)+J_-(\Lambda)\bigr),
\tag{3.2}
\]
where, in the standard Abel/distributional oscillatory sense,
\[
J_\varepsilon(\Lambda):=\int_{\mathbb R^d}e^{i\Lambda\psi_\varepsilon(\eta)}\,d\eta,
\qquad
\psi_\varepsilon(\eta):=s\eta_1+\varepsilon|\eta|^s,\quad \varepsilon\in\{-1,+1\}.
\tag{3.3}
\]
Indeed
\[
e^{ix\cdot\xi}\cos(t|\xi|^s)
=e^{i\Lambda s\eta_1}\cos(\Lambda|\eta|^s)
=\frac12\left(e^{i\Lambda\psi_+(\eta)}+e^{i\Lambda\psi_-(\eta)}\right).
\]
The phase \(\psi_\varepsilon\) is \(C^\infty\) on \(\mathbb R^d\setminus\{0\}\). Its critical points are found from
\[
\nabla\psi_\varepsilon(\eta)=s e_1+\varepsilon s|\eta|^{s-2}\eta=0,
\]
which forces \(|\eta|^{s-1}=1\), hence \(|\eta|=1\), and \(\eta=-\varepsilon e_1\). Thus
\[
\text{critical point of }\psi_-:\ \eta=e_1,\qquad
\text{critical point of }\psi_+:\ \eta=-e_1.
\tag{3.4}
\]
At these points:
\[
\psi_-(e_1)=s-1=-(1-s),\qquad \psi_+(-e_1)=1-s,
\tag{3.5}
\]
and the Hessians have the following eigenvalues.

* For \(\psi_-\) at \(e_1\):
  \[
  D^2\psi_-(e_1)
  =-s\left[I+(s-2)e_1e_1^{\mathsf T}\right],
  \]
  with eigenvalue \(-s\) of multiplicity \(d-1\) (tangential directions) and eigenvalue \(s(1-s)>0\) (radial direction).
* For \(\psi_+\) at \(-e_1\): the Hessian is the negative of the preceding one, with eigenvalue \(s>0\) of multiplicity \(d-1\) and eigenvalue \(-s(1-s)<0\).

Consequently, in both cases
\[
|\det D^2\psi_\varepsilon(\pm e_1)|=s^d(1-s)>0,
\qquad
\mathrm{sgn}\bigl(D^2\psi_+(-e_1)\bigr)=d-2,\qquad
\mathrm{sgn}\bigl(D^2\psi_-(e_1)\bigr)=2-d.
\tag{3.6}
\]

---

## 4. Dyadic estimates near \(\eta=0\) and at \(|\eta|\to\infty\)

**Lemma 4.1 (singular-frequency origin).**
Let \(\varepsilon\in\{-1,+1\}\) and let \(z\in C_c^\infty(\{|\eta|\le\frac12\})\). Then
\[
\int_{\mathbb R^d}z(\eta)e^{i\Lambda\psi_\varepsilon(\eta)}\,d\eta
=O(\Lambda^{-d/s})\qquad(\Lambda\to+\infty).
\tag{4.1}
\]

*Proof.* Choose a smooth dyadic partition of unity on \(0<|\eta|\le\frac12\): functions \(z_j\in C_c^\infty(\{2^{-j-1}\le|\eta|\le2^{-j}\})\) (\(j\ge1\)) with \(\sum_{j\ge1}z_j=1\) on \(0<|\eta|\le\frac12\), uniformly bounded derivatives (Lemma 2.3). On the support of \(z_j\), put \(\eta=2^{-j}u\), so \(1/2\le|u|\le1\). Then
\[
\psi_\varepsilon(2^{-j}u)=2^{-js}q_{j,\varepsilon}(u),\qquad
q_{j,\varepsilon}(u)=s\,2^{-j(1-s)}u_1+\varepsilon|u|^s,
\]
and, with \(d\eta=2^{-jd}du\),
\[
\int z(\eta)z_j(\eta)e^{i\Lambda\psi_\varepsilon(\eta)}\,d\eta
=2^{-jd}\int \widetilde z_j(u)e^{i\mu_j q_{j,\varepsilon}(u)}\,du,
\qquad \mu_j:=\Lambda 2^{-js}.
\]
On \(1/2\le|u|\le1\), the gradients
\[
\nabla q_{j,\varepsilon}(u)
=s\,2^{-j(1-s)}e_1+\varepsilon s|u|^{s-2}u
\]
satisfy
\[
|\nabla q_{j,\varepsilon}(u)|
\ge s\left(|u|^{s-1}-2^{-j(1-s)}\right)
\ge s\left(1-2^{s-1}\right)=:c_s>0
\]
for all \(j\ge1\): indeed \(|u|^{s-1}\ge1\) because \(s-1<0\) and \(|u|\le1\), while \(2^{-j(1-s)}\le2^{-(1-s)}=2^{s-1}<1\); and all derivatives of \(q_{j,\varepsilon}\) are bounded uniformly in \(j\). Let
\[
J:=\left\lfloor\frac{\log\Lambda}{s\log 2}\right\rfloor,
\qquad\text{so}\qquad 2^{-J}\asymp\Lambda^{-1/s}.
\]
For \(1\le j\le J\) we have \(\mu_j\ge c>0\), so Lemma 2.2 with \(N=\lceil d/s\rceil+1\) gives
\[
|2^{-jd}\int \widetilde z_j e^{i\mu_j q_{j,\varepsilon}}du|
\le C_N\,2^{-jd}\mu_j^{-N}
=C_N\,\Lambda^{-N}2^{j(sN-d)}.
\]
Since \(sN-d>0\), summing \(j=1,\dots,J\) gives
\[
\sum_{j=1}^J C_N\,\Lambda^{-N}2^{j(sN-d)}
\le C\,\Lambda^{-N}2^{J(sN-d)}
\le C'\,\Lambda^{-d/s}.
\]
For \(j>J\), the trivial bound \(|\int z z_j e^{i\Lambda\psi_\varepsilon}|\le C2^{-jd}\) gives
\[
\sum_{j>J}C2^{-jd}\le C'2^{-Jd}\le C''\Lambda^{-d/s}.
\]
This proves (4.1). \(\square\)

**Lemma 4.2 (frequency infinity).**
Let \(\varepsilon\in\{-1,+1\}\), and let \(w\in C^\infty(\mathbb R^d)\) equal \(1\) for \(|\eta|\ge2\) and \(0\) for \(|\eta|\le\frac32\) (with all derivatives compactly supported). Then, for every \(N>d\),
\[
\int_{\mathbb R^d}w(\eta)e^{i\Lambda\psi_\varepsilon(\eta)}\,d\eta
=O(\Lambda^{-N})\qquad(\Lambda\to+\infty).
\tag{4.2}
\]

*Proof.* Use dyadic shells \(R_j=2^j\le|\eta|\le2^{j+1}\), \(j\ge1\), with a smooth partition, and set \(\eta=R_j u\), \(|u|\in[1,2]\). Then
\[
\psi_\varepsilon(R_j u)=R_j q_{j,\varepsilon}(u),\qquad
q_{j,\varepsilon}(u)=s u_1+\varepsilon R_j^{s-1}|u|^s,
\]
and the large parameter is \(\Lambda R_j\). On \(|u|\in[1,2]\), since \(s-1<0\) and \(R_j\ge2\),
\[
|\nabla q_{j,\varepsilon}(u)|
=\left|s e_1+\varepsilon s R_j^{s-1}|u|^{s-2}u\right|
\ge s\left(1-R_j^{s-1}\right)
\ge s\left(1-2^{s-1}\right)>0,
\]
and all derivatives of \(q_{j,\varepsilon}\) are bounded uniformly in \(j\). Lemma 2.2 therefore gives, for \(N>d\),
\[
\left|\int_{\text{shell }j} w e^{i\Lambda\psi_\varepsilon}\right|
\le C_N R_j^{d}(\Lambda R_j)^{-N}
=C_N\Lambda^{-N}R_j^{d-N}.
\]
Summing \(j\ge1\) yields \(O(\Lambda^{-N})\). The transition annulus \(\frac32\le|\eta|\le2\), where \(w\) is smooth and compactly supported and the phase has no critical point (its only critical radii are \(|\eta|=1\)), is treated directly by Lemma 2.2 and is \(O(\Lambda^{-N})\) as well. \(\square\)

---

## 5. Proof of Theorem 1

Fix \(\varepsilon\in\{-1,+1\}\). Let \(\eta_\varepsilon\in\mathbb R^d\) be the unique critical point of \(\psi_\varepsilon\) (so \(\eta_{-1}=e_1\), \(\eta_{+1}=-e_1\)). Choose a smooth partition of unity
\[
1 = \chi_{\mathrm{st}} + z + w + m,
\]
where: \(\chi_{\mathrm{st}}\in C_c^\infty\) is supported in a small ball around \(\eta_\varepsilon\) (on which \(\psi_\varepsilon\) is smooth) and equals \(1\) near \(\eta_\varepsilon\); \(z\in C_c^\infty(\{|\eta|\le\frac12\})\); \(w\in C^\infty(\mathbb R^d)\) equals \(1\) for \(|\eta|\ge2\) and \(0\) for \(|\eta|\le\frac32\); and \(m\in C_c^\infty(\{\frac12\le|\eta|\le2\})\) has support disjoint from \(\eta_\varepsilon\) (and from all critical points), so that \(|\nabla\psi_\varepsilon|\ge c>0\) on \(\operatorname{supp}m\). Such a partition is obtained by taking a small critical-point cut-off, a cut-off near the origin supported in \(|\eta|\le\frac12\), a far cut-off equal to \(1\) on \(|\eta|\ge2\), and a compactly supported remaining cut-off on the annulus; all overlaps are absorbed into the components. (Each compactly supported cut-off integral is absolutely convergent; the far-piece dyadic series converges absolutely by the bounds in Lemma 4.2, so this decomposition is legitimate in the standard Abel/distributional oscillatory sense used in Part V.)

Applying Lemma 2.1 at the unique critical point \(\eta_\varepsilon\), Lemma 4.1 to the \(z\)-term, Lemma 4.2 to the \(w\)-term, and Lemma 2.2 to the compact \(m\)-term (with arbitrary \(N\)) gives
\[
J_\varepsilon(\Lambda)
=
e^{i\Lambda\varepsilon(1-s)}
\left(\frac{2\pi}{\Lambda}\right)^{d/2}
\frac{e^{\,i\pi\varepsilon(d-2)/4}}{s^{d/2}\sqrt{1-s}}
+O(\Lambda^{-d/2-1})
+O(\Lambda^{-d/s}),
\qquad \Lambda\to+\infty.
\tag{5.1}
\]
Indeed, for \(\varepsilon=-1\) this is the contribution of \(\eta=e_1\) from (3.5)--(3.6), and for \(\varepsilon=+1\) that of \(\eta=-e_1\). Note that the right-hand sides of (5.1) for \(\varepsilon=+1\) and \(\varepsilon=-1\) are complex conjugates at leading order.

Insert (5.1) into (3.2). Using
\[
\frac12\left(e^{i\Lambda(1-s)}e^{i\pi(d-2)/4}
+e^{-i\Lambda(1-s)}e^{-i\pi(d-2)/4}\right)
=\cos\!\left(\Lambda(1-s)-\frac{\pi(d-2)}4\right)
=\cos\!\left(\frac{\pi(2-d)}4-\Lambda(1-s)\right),
\]
we obtain
\[
K_s(t,r e_1)
=
\frac{\rho^d}{2(2\pi)^d}\cdot
2\left(\frac{2\pi}{\Lambda}\right)^{d/2}
\frac{1}{s^{d/2}\sqrt{1-s}}\,
\cos\!\left(\frac{\pi(2-d)}4-\Lambda(1-s)\right)
+O\!\left(\rho^d\Lambda^{-d/2-1}\right)
+O\!\left(\rho^d\Lambda^{-d/s}\right).
\tag{5.2}
\]
The prefactor simplifies, using \(\Lambda=t\rho^s\) and \(\rho=(st/r)^{1/(1-s)}\), to
\[
\frac{\rho^d\Lambda^{-d/2}}{(2\pi)^{d/2}s^{d/2}\sqrt{1-s}}
=
\frac{(st)^{\frac{d}{2(1-s)}}}{(2\pi)^{d/2}\sqrt{1-s}}\;r^{-\frac{d(2-s)}{2(1-s)}}
=
C_{d,s}(t)\,r^{-\gamma_{d,s}}.
\tag{5.3}
\]
Moreover \(\Lambda(1-s)=(1-s)t\,(st/r)^{s/(1-s)}\). It remains to convert the two error terms in (5.2) to powers of \(r\). Since
\[
\Lambda=t\left(\frac{st}{r}\right)^{\frac{s}{1-s}}
=s^{\frac{s}{1-s}}t^{\frac{1}{1-s}}r^{-\frac{s}{1-s}},
\]
we have \(\Lambda^{-a}=O_{s,t}(r^{a s/(1-s)})\) for every fixed \(a>0\). Hence
\[
\rho^d\Lambda^{-d/2-1}=O\bigl(r^{-\gamma_{d,s}+\frac{s}{1-s}}\bigr),
\]
and
\[
\rho^d\Lambda^{-d/s}
=O\bigl(r^{-\gamma_{d,s}}\Lambda^{-(d/s-d/2)}\bigr)
=O\bigl(r^{-\gamma_{d,s}+\frac{s}{1-s}(\frac{d}{s}-\frac{d}{2})}\bigr)
=O\bigl(r^{-\gamma_{d,s}+\frac{d(1-s/2)}{1-s}}\bigr).
\]
The slower of these two error terms corresponds to the smaller of the two exponents, which gives exactly (1.1)--(1.2). For \(t<0\) or general \(x\), use evenness in \(t\) and radiality/evenness in \(x\). This proves Theorem 1. \(\square\)

---

## 6. Corollaries

### 6.1 Infinite sign changes and accumulation of zeros at the source

**Corollary 6.1.** Let \(d\ge1\), \(0<s<1\), \(t\ne0\). For every fixed unit vector \(e\in\mathbb S^{d-1}\), the function \(r\mapsto K_s(t,re)\) changes sign infinitely often as \(r\downarrow0\). In particular, for every such \(e\) there are zeros of \(K_s(t,\cdot)\) on the ray \(\{re:r>0\}\) accumulating at \(0\), and \(K_s(t,x)\) has no one-signed punctured neighborhood of \(x=0\).

*Proof.* By (1.1),
\[
\frac{K_s(t,re)}{C_{d,s}(t)r^{-\gamma_{d,s}}}
=\cos\Theta_{d,s}(t,re)+O(r^{\eta_{d,s}})\to
\cos\Theta_{d,s}(t,re)
\quad(r\downarrow0)
\]
uniformly in the sense that the error tends to \(0\). As \(r\downarrow0\),
\[
\Theta_{d,s}(t,re)
=\frac{\pi(2-d)}4-(1-s)|t|\left(\frac{s|t|}{r}\right)^{\frac{s}{1-s}}\longrightarrow-\infty
\]
continuously. Choose \(r_n\downarrow0\) with \(\Theta_{d,s}(t,r_ne)=-\pi n\) for all sufficiently large positive integers \(n\). Then \(\cos\Theta_{d,s}(t,r_ne)=(-1)^n\), while the error is \(o(1)\). Thus \(K_s(t,r_ne)\) has alternating signs for small \(n\). Continuity of \(r\mapsto K_s(t,re)\) on \((0,\infty)\) (Part V, Lemma 3.2) gives a zero between \(r_{n+1}\) and \(r_n\) for every large \(n\), hence zeros accumulate at \(0\). \(\square\)

### 6.2 Quantified distributional singularity at the source

**Corollary 6.2.** For every \(d\ge1\), \(0<s<1\) and \(t\ne0\), \(K_s(t,\cdot)\) is not locally integrable at \(x=0\): more precisely,
\[
\int_{|x|<\varepsilon}|K_s(t,x)|\,dx=+\infty
\quad\text{for every }\varepsilon>0.
\tag{6.1}
\]
In particular the singular support of the distribution \(K_s(t,\cdot)\) contains \(0\), with a pointwise oscillatory growth strictly stronger than \(|x|^{-d}\).

*Proof.* Since \(K_s(t,\cdot)\) is radial, put \(x=r e\) for any unit vector \(e\) and integrate in polar coordinates. Let \(a=s/(1-s)\) and \(A=(1-s)|t|(s|t|)^a>0\), so
\(\Theta_{d,s}(t,re)=\pi(2-d)/4-A r^{-a}\). On the set of \(r\in(0,\varepsilon)\) for which \(|\cos(\pi(2-d)/4-Ar^{-a})|\ge\frac12\), the asymptotic (1.1) gives
\(|K_s(t,re)|\ge c r^{-\gamma_{d,s}}\) for small \(r\). Substituting \(u=Ar^{-a}\), for which
\(r^{d-1-\gamma_{d,s}}dr\asymp u^{\frac{\gamma_{d,s}-d}{a}-1}du\), we obtain a lower bound proportional to
\[
\int^{+\infty} u^{\beta}\,\mathbf 1_{\{|\cos(\pi(2-d)/4-u)|\ge1/2\}}\,du,
\qquad
\beta=\frac{\gamma_{d,s}-d}{a}-1
=\frac d2-1\ge-\frac12>-1.
\]
The cosine condition holds on a fixed positive proportion of each period \(2\pi\), so this integral diverges; hence (6.1). \(\square\)

### 6.3 Consistency with the archived exact half-order one-dimensional formula

For \(d=1\), \(s=\tfrac12\), Theorem 1 gives
\[
K_{1/2}(t,x)
=
\frac{|t|}{2\sqrt{\pi}\,|x|^{3/2}}
\cos\!\left(\frac{t^2}{4|x|}-\frac{\pi}{4}\right)
+O(|x|^{-1/2}),
\qquad |x|\to0,\ t\ne0.
\tag{6.2}
\]
The archived exact formula of Part V, Theorem 7 (and of `swarm_smy4zvbn2_m4`, Theorem 1) is
\[
K_{1/2}(t,x)=\frac{|t|}{\pi|x|^{3/2}}
\left[\cos\!\left(\frac{t^2}{4|x|}\right)C_0(b)
+\sin\!\left(\frac{t^2}{4|x|}\right)S_0(b)\right],
\quad b=\frac{|t|}{2\sqrt{|x|}},
\]
with \(C_0(b)=\int_0^b\cos(v^2)\,dv\), \(S_0(b)=\int_0^b\sin(v^2)\,dv\). Since
\(C_0(b)\to\sqrt{\pi/8}\) and \(S_0(b)\to\sqrt{\pi/8}\) as \(b\to\infty\),
\[
C_0(b)\cos\frac{t^2}{4|x|}+S_0(b)\sin\frac{t^2}{4|x|}
\to
\sqrt{\frac{\pi}{8}}\left(\cos+\sin\right)
=\frac{\sqrt{\pi}}2\cos\!\left(\frac{t^2}{4|x|}-\frac{\pi}{4}\right),
\]
which reproduces the leading term in (6.2). Thus (6.2) is not a new claim for the special case \(d=1,s=\frac12\); it is the specialization of Theorem 1 and provides a check of all constants.

---

## 7. Sharpness, endpoints and remarks

1. **Error rate.** The proof yields the explicit upper bound
   \(O(|x|^{-\gamma_{d,s}+\eta_{d,s}})\), with
   \(\eta_{d,s}=\frac{s}{1-s}\min\{1,d(\frac1s-\frac12)\}\).
   It combines the one-order remainder of stationary phase (relative size
   \(\Lambda^{-1}\asymp |x|^{s/(1-s)}\)) and the singular-origin dyadic
   estimate (relative size
   \(\Lambda^{-(d/s-d/2)}\asymp |x|^{d(1-s/2)/(1-s)}\)). We do not claim this
   rate is optimal for each \((d,s)\); for \(d=1,s=\frac12\), the exact
   Fresnel formula shows that the first correction to the leading
   oscillation is in fact a constant term \(O(1)\), smaller than the bound
   \(O(|x|^{-1/2})\) in (6.2).
2. **Endpoints.** The statement is uniform for each fixed \(0<s<1\) and fixed
   \(t\ne0\), but is not uniform as \(s\downarrow0\) or \(s\uparrow1\):
   \(\gamma_{d,s}\to+\infty\) in both limits and the relevant powers
   degenerate. At \(s=1\) the kernel \(K_1\) is supported on the light cone
   (a sum of two Dirac masses in one dimension) **[ARCHIVE: Part V,
   Proposition 7.2]**, so no pointwise source asymptotics of the above form
   is expected. At \(t=0\), \(K_s(0,\cdot)=\delta_0\), excluded.
3. **Dimensionality.** Formula (1.1) is valid for every \(d\ge1\). In
   particular, the exponent \(\gamma_{d,s}=d(2-s)/(2(1-s))\) grows linearly
   in \(d\), and the phase shift is \(\pi(2-d)/4\). No assumption on \(d\)
   relative to \(s\) is required.
4. **Relation to the open point.** Theorem 1 gives the pointwise oscillatory
   asymptotic as \(|x|\to0\) that Part V Open point 2 listed as missing, and
   Corollaries 6.1--6.2 quantify the accumulation of zeros and the strength
   of the distributional singularity at the source.

---

## 8. Deterministic verification

`verify.py` (Python 3 with `sympy` and `mpmath`, no randomness) performs the following deterministic checks; its saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`.

* Symbolic verification of the Hessian determinant and signature computation (3.6) for \(d=1,\dots,5\) and symbolic \(s\), and of the algebraic simplification (5.3) of the leading amplitude for \(d=1,\dots,5\).
* Reduction of (1.1) at \(d=1,s=\tfrac12\) to the archived Fresnel leading term (6.2), and numerical comparison with the exact archived Fresnel formula at small \(|x|\) (using fixed-precision `mpmath`).
* For \(d=1\) and \(s\in\{0.3,0.5,0.7\}\), deterministic complex-contour quadrature of the rescaled integral \(J_-(\Lambda)\) at \(\Lambda=50,100,200,400\), verifying the leading asymptotics (5.1) and the predicted decaying upper bound with exponent \(\min\{3/2,1/s\}\).
* A direct finite-interval quadrature check of Lemma 4.1: with a smooth compactly supported cutoff near the origin, the integral decays at least at the rate \(\Lambda^{-1/s}\) for \(s=0.5,0.7\).
* Positivity of the error exponent \(\eta_{d,s}\) on a grid of \((d,s)\), and the exact large-\(b\) limits of \(C_0(b)\), \(S_0(b)\).

Numerical checks are corroborative only; the proof of Theorem 1 is analytic and is given in §§2--5.

---

## 9. Scope, limitations, and what is not claimed

* **What is settled.** The precise leading local oscillatory asymptotic of the displacement kernel \(K_s\) at the source \(x=0\), for all \(d\ge1\), all \(0<s<1\) and all \(t\ne0\), with explicit constant, phase, error exponent, and the two corollaries on sign changes and non-integrability.
* **What is not treated.** The velocity kernel \(L_s\) is not analyzed here; the massive case \(m>0\) is not treated (Theorem 1 is for \(m=0\) as in Part V Open point 2); the endpoint orders \(s=0,1\) and \(t=0\) are excluded; global behaviour away from \(x=0\), the far-field tails, nodal sets away from the source, and initial-data problems are not re-proved or claimed new.
* **Distributional regularization at \(x=0\).** The theorem is a pointwise statement for \(x\ne0\) as \(x\to0\), plus Corollary 6.2 showing non-integrability. It does not construct a canonical finite-part extension of \(K_s(t,\cdot)\) across \(x=0\), nor identify its delta-type distributional components at the origin.
* **Optimality.** The error rate \(\eta_{d,s}\) is the one delivered by the dyadic/stationary proof; no optimality of this rate is asserted.
* **Literature.** No literature-priority claim is made. The proof uses only the archived definitions/results explicitly quoted above and the classical stationary-phase/non-stationary-phase facts listed in `sources.md`.
* **Other conjectures.** No claim is made about the Riemann hypothesis or any other unsolved conjecture; the setting is the fractional wave equation described in §0.
