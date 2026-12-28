# Fractional Eichler integrals on the upper half-plane: rational-cusp reflection and a scalar quantum-modular obstruction

**Member:** `m2` (swarm `smy5a3jpa`, direction `d8`).  
**Files in this directory:** `report.md`, `sources.md`, `verify.py`, `verify_output.txt`.

---

## 0. Result in brief

Let \(f(\tau)=\sum_{n\ge1}a_ne^{2\pi i n\tau}\) be a holomorphic cusp form of even weight \(2K\) for \(\mathrm{SL}_2(\mathbb Z)\). For \(\alpha\in\mathbb C\) and \(\tau\in\mathbb H\) put
\[
F_\alpha(\tau):=\sum_{n\ge1}a_n n^{-\alpha}e^{2\pi i n\tau},
\qquad
q=e^{2\pi i\tau}.
\tag{0.1}
\]
For a rational cusp \(x\in\mathbb Q\) we define the regularized boundary value
\[
\mathbf F_\alpha(x):=\frac{(2\pi)^\alpha}{\Gamma(\alpha)}
   \int_0^\infty u^{\alpha-1}f(x+iu)\,du,
\tag{0.2}
\]
which converges absolutely and uniformly on compact \(\alpha\)-sets for every \(x\in\mathbb Q\) (because \(f(x+iu)\) decays super-exponentially as \(u\to0^+\) and exponentially as \(u\to\infty\)); for \(\operatorname{Re}\alpha>0\) it equals the radial limit \(\lim_{y\to0^+}F_\alpha(x+iy)\) (Lemma 2.1).

We prove three results.

1. **Rational-cusp reflection formula (Theorem 3.1).** If \(x=h/k\in\mathbb Q\) is in lowest terms (\(k\ge1\)), and \(a\in\mathbb Z\) satisfies \(ah\equiv-1\pmod k\), then for every \(\alpha\in\mathbb C\)
   \[
   \mathbf F_\alpha\!\left(\frac hk\right)
   =(-1)^K\left(\frac{2\pi}{k}\right)^{2\alpha-2K}
     \frac{\Gamma(2K-\alpha)}{\Gamma(\alpha)}\,
     \mathbf F_{2K-\alpha}\!\left(\frac ak\right).
   \tag{0.3}
   \]
   The right-hand side is entire in \(\alpha\) (the poles of \(\Gamma(2K-\alpha)\) are cancelled by the zeros \(\mathbf F_{-m}(a/k)=0\), \(m\ge0\), which follow from (0.2) and \(1/\Gamma(-m)=0\)). At \(h=0,k=1\) formula (0.3) recovers the archived leading cusp coefficient of Theorem 4.3 of the upper-half-plane archive; at general \(h/k\) it is a new exact duality between boundary values of fractional orders \(\alpha\) and \(2K-\alpha\).

2. **Denominator growth (Corollary 3.3).** For \(f=\Delta\) and \(0<\operatorname{Re}\alpha<5\) (so \(\operatorname{Re}(12-\alpha)>7\)),
   \[
   |\mathbf F_\alpha(h/k)|\le |C_\alpha|\,B_{12-\alpha}\,k^{\,12-2\operatorname{Re}\alpha}
   \qquad\text{for every }\frac hk\in\mathbb Q\text{ in lowest terms},
   \tag{0.4}
   \]
   with the explicit constants \(B_\beta\) and \(C_\alpha\) of (3.8)–(3.9).

3. **Scalar quantum-modular obstruction (Theorem 4.1).** Take \(f=\Delta\), \(K=6\), \(a_n=\tau(n)\). Let \(0<\operatorname{Re}\alpha<\tfrac52\). For every \(\kappa\in\mathbb C\), along the rationals \(x_h=h/(2h+1)\to\tfrac12\),
   \[
   \mathbf F_\alpha(-1/x_h)-x_h^{\,\kappa}\mathbf F_\alpha(x_h)
   \longrightarrow\infty
   \quad\text{in modulus as }h\to\infty.
   \tag{0.5}
   \]
   Consequently there is **no** weight \(\kappa\in\mathbb C\) and function \(R:\mathbb R\to\mathbb C\) continuous at \(1/2\) (indeed bounded near \(1/2\)) such that
   \[
   \mathbf F_\alpha(-1/x)-x^\kappa\mathbf F_\alpha(x)=R(x)
   \qquad\text{for all }x\in\mathbb Q\setminus\{0\}.
   \tag{0.6}
   \]
   Thus fractional Eichler integrals of low order admit no scalar quantum-modular completion in the strong sense (continuous period function); the obstruction is quantitative and occurs already at the rational point \(1/2\).

**Relation to an explicitly listed open point.** Volume I, `results/fractional_qseries_modular_findings/README.md`, “Open questions left by this volume”, item 1, asks to “determine modular completions (possibly vector-valued or higher depth) of \(\mathcal F_s\), fractional Eichler integrals and \(\eta^\alpha\)”; Volume II, `results/fractional_qseries_modular_findings_ii/README.md`, open item 1 repeats “fractional Eichler integrals and \(\eta^\alpha\) completions”. The fractional Eichler integrals \(F_\alpha\) are those introduced in the archived upper-half-plane report `results/fractional_qseries_modular_findings/swarm_smy4v4gqj_m2/report.md` (Theorem 4.1, formula (4.4); see Sources). The present note settles the scalar quantum-modular part of that request negatively in the range \(0<\operatorname{Re}\alpha<5/2\) (Theorem 4.1) and supplies the exact rational-cusp reflection law (0.3) valid for all complex orders. Vector-valued, higher-depth and mock-modular completions are not treated and remain open.

All statements are unconditional under the stated hypotheses. No literature-priority claim is made.

---

## 1. Setting, conventions and imported archive material

A **holomorphic cusp form of weight \(2K\) for \(\mathrm{SL}_2(\mathbb Z)\)** is a holomorphic function \(f\) on \(\mathbb H\) satisfying
\[
f(\gamma\tau)=(c\tau+d)^{2K}f(\tau)
\quad\left(\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z),\ \tau\in\mathbb H\right),
\tag{1.1}
\]
and vanishing at the cusp \(\infty\); equivalently \(f(\tau)=\sum_{n\ge1}a_ne^{2\pi i n\tau}\) with \(a_n=O(n^{K-1/2+\varepsilon})\) (Hecke bound; for \(f=\Delta\) one has \(\tau(n)=O(n^{11/2+\varepsilon})\) and the sharper Deligne bound \(|\tau(n)|\le d(n)n^{11/2}\)). Here \(K\ge2\) (the smallest case is \(\Delta\), weight \(12\), \(K=6\), \(a_n=\tau(n)\)).

The archived report `results/fractional_qseries_modular_findings/swarm_smy4v4gqj_m2/report.md` introduced (its (4.3))
\[
F_\alpha(\tau)=\sum_{n\ge1}a_n n^{-\alpha}e^{2\pi i n\tau},
\qquad \alpha\in\mathbb C,\ \tau\in\mathbb H,
\tag{1.2}
\]
and proved (its Theorem 4.1, equation (4.4)) that for \(\operatorname{Re}\alpha>0\)
\[
F_\alpha(\tau)=\frac{(2\pi)^\alpha}{\Gamma(\alpha)}
   \int_0^\infty u^{\alpha-1}f(\tau+iu)\,du .
\tag{1.3}
\]
It also proved an exact \(S\)-transform on the imaginary axis (its (4.7)) and the cusp-\(0\) period asymptotic (its (4.8)–(4.12)), and explicitly stated in its §5: “No claim of modularity for nonholomorphic fractional Eichler integrals is made beyond the exact transformation formulas (4.7)–(4.12).” The present note does not re-prove (1.3); it sharpens the boundary/transformation side.

We shall also use the elementary fact that for every rational \(x\) and every \(0<\Re\alpha\), the limit \(\lim_{y\to0^+}F_\alpha(x+iy)\) exists and equals the integral in (0.2) (proved below). No other analytic input is needed beyond (1.1), the Deligne bound for \(f=\Delta\), Abel's theorem, and standard Gamma identities; these classical inputs are listed separately in `sources.md`.

---

## 2. Regularized boundary values at rational cusps

**Definition 2.0.** For \(x\in\mathbb Q\) and \(\alpha\in\mathbb C\), define \(\mathbf F_\alpha(x)\) by (0.2):
\[
\mathbf F_\alpha(x)=\frac{(2\pi)^\alpha}{\Gamma(\alpha)}
\int_0^\infty u^{\alpha-1}f(x+iu)\,du .
\tag{2.1}
\]

**Lemma 2.1 (existence and radial meaning).** Fix \(x\in\mathbb Q\).  
(a) The integral in (2.1) converges absolutely and locally uniformly in \(\alpha\in\mathbb C\); hence \(\alpha\mapsto\mathbf F_\alpha(x)\) is entire.  
(b) If \(\operatorname{Re}\alpha>0\), then
\[
\lim_{y\to0^+}F_\alpha(x+iy)=\mathbf F_\alpha(x).
\tag{2.2}
\]
(c) \(\mathbf F_\alpha(x+n)=\mathbf F_\alpha(x)\) for all \(n\in\mathbb Z\) and all \(\alpha\).

*Proof.* Write \(x=h/k\) in lowest terms with \(k\ge1\). Choose \(a,b\in\mathbb Z\) with \(ah+bk=-1\); then \(\gamma=\begin{pmatrix}a&b\\k&-h\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\). For \(z=x+it\) (\(t>0\)),
\[
kz-h=ikt,\qquad \gamma z=\frac{a(x+it)+b}{k(x+it)-h}
=\frac ak+\frac{i}{k^2t},
\tag{2.3}
\]
because \(a h/k+b=(ah+bk)/k=-1/k\). By (1.1),
\[
f(x+it)=(ikt)^{-2K}f\!\left(\frac ak+\frac{i}{k^2t}\right)
=(-1)^K k^{-2K}t^{-2K}\sum_{n\ge1}a_n e^{2\pi i na/k}e^{-2\pi n/(k^2t)}.
\tag{2.4}
\]
Hence there are constants \(c,C>0\) (depending on \(f,h,k\)) with
\[
|f(x+it)|\le C\,t^{-2K}e^{-c/t}\quad(0<t\le1),
\qquad
|f(x+it)|\le C\,e^{-2\pi t}\quad(t\ge1).
\tag{2.5}
\]
Since \(\int_0^1 t^{\operatorname{Re}\alpha-1-2K}e^{-c/t}dt<\infty\) for every \(\alpha\in\mathbb C\) and \(\int_1^\infty t^{\operatorname{Re}\alpha-1}e^{-2\pi t}dt<\infty\), the integral (2.1) is absolutely and locally uniformly convergent in \(\alpha\), proving (a).

For (b), write \(F_\alpha(x+iy)\) using (1.3) with \(\tau=x+iy\):
\[
F_\alpha(x+iy)=\frac{(2\pi)^\alpha}{\Gamma(\alpha)}
\int_0^\infty u^{\alpha-1}f\bigl(x+i(y+u)\bigr)\,du .
\]
We show \(f(x+i(y+u))\to f(x+iu)\) dominatedly as \(y\to0^+\). For \(u\ge y\), (2.5) gives \(|f(x+i(y+u))|\le C u^{-2K}e^{-c/u}\) (and similarly exponentially at \(\infty\)); this is integrable against \(u^{\operatorname{Re}\alpha-1}\). For \(0<u<y\), put \(t=y+u\in(y,2y)\), use the bound \(C t^{-2K}e^{-c/t}\le C y^{-2K}e^{-c/(2y)}\), and integrate \(u^{\operatorname{Re}\alpha-1}\) over \((0,y)\): the contribution is \(O(y^{\operatorname{Re}\alpha-2K}e^{-c/(2y)})\to0\) since \(\operatorname{Re}\alpha>0\). Dominated convergence gives (2.2).  
Part (c) follows from \(F_\alpha(\tau+1)=F_\alpha(\tau)\) on \(\mathbb H\) and (2.2) for \(\operatorname{Re}\alpha>0\), then by entire continuation in \(\alpha\). \(\square\)

**Lemma 2.2 (zero of order at least one at nonpositive integers).** For every \(x\in\mathbb Q\) and every integer \(m\ge0\),
\[
\mathbf F_{-m}(x)=0.
\tag{2.6}
\]
For general \(\alpha\notin\{0,-1,-2,\ldots\}\), no assertion of vanishing is made.

*Proof.* In definition (2.1) the integral converges for every complex \(\alpha\) by (2.5), while \(1/\Gamma(-m)=0\). \(\square\)

**Lemma 2.3 (values at the cusp \(0\)).** Suppose \(\operatorname{Re}\beta>K+1\) (for \(f=\Delta\), \(\operatorname{Re}\beta>7\) suffices). Then
\[
\mathbf F_\beta(0)=\sum_{n\ge1}a_n n^{-\beta}=L(f,\beta),
\tag{2.7}
\]
where \(L(f,s)=\sum a_n n^{-s}\) is the \(L\)-function of \(f\).

*Proof.* By (1.1) and the Hecke bound, \(a_n=O(n^{K})\) in the cruder elementary bound, so \(\sum |a_n|n^{-\operatorname{Re}\beta}<\infty\) for \(\operatorname{Re}\beta>K+1\) (and for \(\Delta\), \(|\tau(n)|\le2n^6\) gives \(\operatorname{Re}\beta>7\)). For \(y>0\) and \(\operatorname{Re}\beta>0\), (1.3) with \(\tau=iy\) gives
\[
F_\beta(iy)=\sum_{n\ge1}a_n n^{-\beta}e^{-2\pi n y};
\]
letting \(y\to0^+\) termwise by absolute convergence and using Lemma 2.1(b) yields (2.7). \(\square\)

**Remark 2.4 (recovery of the archived cusp coefficient).** Take \(h=0,k=1,a=0\) in (0.3) (proved in §3) and use Lemma 2.2 to continue to all \(\alpha\). For \(0<\operatorname{Re}\alpha<2K\) with \(\operatorname{Re}(2K-\alpha)>K+1\), Lemma 2.3 gives
\[
\mathbf F_\alpha(0)=(-1)^K(2\pi)^{2\alpha-2K}\Gamma(2K-\alpha)L(f,2K-\alpha)/\Gamma(\alpha).
\tag{2.8}
\]
This is exactly the value at \(Y=0\) of the archived polynomial \(P_{\alpha,N}(Y)\) in formula (4.8) of `swarm_smy4v4gqj_m2/report.md` (its first term \(j=0\)). Thus (0.3) extends that archived cusp-\(0\) asymptotic coefficient to every rational cusp and to the dual order \(2K-\alpha\).

---

## 3. Rational-cusp reflection formula

**Theorem 3.1.** Let \(f\) be a holomorphic cusp form of weight \(2K\) for \(\mathrm{SL}_2(\mathbb Z)\), let \(x=h/k\in\mathbb Q\) be in lowest terms with \(k\ge1\), and let \(a\in\mathbb Z\) satisfy
\[
ah\equiv -1\pmod k .
\tag{3.1}
\]
Then for every \(\alpha\in\mathbb C\),
\[
\boxed{\;
\mathbf F_\alpha\!\left(\frac hk\right)
=(-1)^K\left(\frac{2\pi}{k}\right)^{2\alpha-2K}
 \frac{\Gamma(2K-\alpha)}{\Gamma(\alpha)}\,
 \mathbf F_{2K-\alpha}\!\left(\frac ak\right)\; } .
\tag{3.2}
\]
Formula (3.2) is unchanged if \(a\) is replaced by \(a+mk\) (\(m\in\mathbb Z\)), because \(\mathbf F_{2K-\alpha}\) is \(1\)-periodic (Lemma 2.1(c)). Both sides of (3.2) are entire functions of \(\alpha\).

*Proof.* We first prove (3.2) for \(0<\operatorname{Re}\alpha<2K\). Choose \(b\in\mathbb Z\) with \(ah+bk=-1\) (possible by (3.1)), so \(\gamma=\begin{pmatrix}a&b\\k&-h\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\). Let \(\operatorname{Re}\alpha>0\). By Lemma 2.1(b) and the archived integral representation (1.3),
\[
\mathbf F_\alpha(h/k)=\frac{(2\pi)^\alpha}{\Gamma(\alpha)}
\int_0^\infty u^{\alpha-1}f(h/k+iu)\,du .
\tag{3.3}
\]
The identity \(kz-h=ikt\) and \(\gamma(h/k+it)=a/k+i/(k^2t)\) from (2.3), together with (1.1), give
\[
f(h/k+iu)=(iku)^{-2K}f\!\left(a/k+\frac{i}{k^2u}\right)
=(-1)^Kk^{-2K}u^{-2K}f\!\left(a/k+\frac{i}{k^2u}\right).
\tag{3.4}
\]
Insert (3.4) into (3.3), and substitute \(t=1/(k^2u)\), so \(u=(k^2t)^{-1}\), \(du=-dt/(k^2t^2)\), and \(u:0\to\infty\) corresponds to \(t:\infty\to0\):
\[
\begin{aligned}
\mathbf F_\alpha(h/k)
&=\frac{(2\pi)^\alpha}{\Gamma(\alpha)}(-1)^Kk^{-2K}
\int_0^\infty u^{\alpha-1-2K}f\!\left(\frac ak+\frac{i}{k^2u}\right)du\\
&=(-1)^K\frac{(2\pi)^\alpha}{\Gamma(\alpha)}k^{2K-2\alpha}
\int_0^\infty t^{2K-\alpha-1}f\!\left(\frac ak+it\right)dt .
\end{aligned}
\tag{3.5}
\]
Let \(\beta:=2K-\alpha\). For \(0<\operatorname{Re}\alpha<2K\) we have \(\operatorname{Re}\beta>0\), so by Lemma 2.1(b) and (1.3) at \(x=a/k\),
\[
\int_0^\infty t^{\beta-1}f(a/k+it)\,dt
=\frac{\Gamma(\beta)}{(2\pi)^\beta}\,\mathbf F_\beta(a/k).
\tag{3.6}
\]
Combining (3.5)–(3.6) gives
\[
\mathbf F_\alpha(h/k)
=(-1)^K(2\pi)^{\alpha-\beta}k^{2K-2\alpha}
 \frac{\Gamma(\beta)}{\Gamma(\alpha)}\mathbf F_\beta(a/k),
\tag{3.7}
\]
and \(\alpha-\beta=2\alpha-2K\), \(\beta=2K-\alpha\); this is (3.2).

It remains to extend (3.2) in \(\alpha\). The left-hand side is entire in \(\alpha\) by Lemma 2.1(a). On the right-hand side, \(1/\Gamma(\alpha)\) is entire and \((2\pi/k)^{2\alpha-2K}\) is entire, so only \(\Gamma(2K-\alpha)\mathbf F_{2K-\alpha}(a/k)\) needs discussion. The function \(\Gamma(2K-\alpha)\) is meromorphic with simple poles only at \(\alpha=2K+m\), \(m\ge0\), i.e. \(\beta=-m\). At those points Lemma 2.2 gives \(\mathbf F_{-m}(a/k)=0\). Hence each pole is cancelled, and the right-hand side is entire in \(\alpha\). Since the two entire functions agree on the strip \(0<\operatorname{Re}\alpha<2K\), they agree for all \(\alpha\in\mathbb C\) by the identity theorem. \(\square\)

**Corollary 3.2 (involution on rational cusps).** Applying (3.2) twice returns \((h/k,\alpha)\). Indeed, if \(ah\equiv-1\pmod k\), then \(a^{-1}\equiv-h\pmod k\); applying (3.2) to the cusp \(a/k\) with the numerator \(a\) and the multiplier \(a'\) satisfying \(a'a\equiv-1\pmod k\) gives \(a'\equiv h\pmod k\), and the product of the two gamma factors is \(1\) and the two powers multiply to \(1\).

**Corollary 3.3 (explicit denominator growth).** Let \(f=\Delta\), \(K=6\), and let \(0<\operatorname{Re}\alpha<5\) (so \(\operatorname{Re}\beta>7\) with \(\beta=12-\alpha\)). Put
\[
B_\beta:=1+2\sum_{n=2}^{\infty}n^{6-\operatorname{Re}\beta}
   =1+2\bigl(\zeta(\operatorname{Re}\beta-6)-1\bigr)<\infty
\tag{3.8}
\]
(using \(|\tau(n)|\le d(n)n^{11/2}\le2n^6\)). Then for every rational \(h/k\) in lowest terms,
\[
|\mathbf F_\alpha(h/k)|
\le |C_\alpha|\,B_\beta\,k^{\,12-2\operatorname{Re}\alpha},
\qquad
C_\alpha:=(-1)^6(2\pi)^{2\alpha-12}\frac{\Gamma(12-\alpha)}{\Gamma(\alpha)}.
\tag{3.9}
\]
In particular, if \(\operatorname{Re}\alpha<6<12\), the boundary values grow at most as a power \(k^{12-2\operatorname{Re}\alpha}\) in the reduced denominator, and Theorem 4.1 below shows a matching lower-order obstruction for \(0<\operatorname{Re}\alpha<5/2\).

*Proof.* By (3.2) with \(2K=12\),
\[
\mathbf F_\alpha(h/k)=C_\alpha\,k^{12-2\alpha}\mathbf F_{12-\alpha}(a/k).
\]
Since \(\beta=12-\alpha\) has \(\operatorname{Re}\beta>7\), the Fourier series of \(\mathbf F_\beta\) converges absolutely and uniformly for real \(x\):
\[
|\mathbf F_\beta(a/k)|\le1+\sum_{n\ge2}|\tau(n)|n^{-\operatorname{Re}\beta}
\le 1+2\sum_{n\ge2}n^{6-\operatorname{Re}\beta}=B_\beta .
\]
Taking absolute values gives (3.9). \(\square\)

---

## 4. No scalar quantum-modular completion for low fractional orders

Throughout this section \(f=\Delta\), \(K=6\), so \(a_n=\tau(n)\), \(2K=12\), and (0.3) reads
\[
\mathbf F_\alpha(h/k)
=(-1)^6\left(\frac{2\pi}{k}\right)^{2\alpha-12}
 \frac{\Gamma(12-\alpha)}{\Gamma(\alpha)}
 \mathbf F_{12-\alpha}(a/k),
\qquad ah\equiv-1\pmod k .
\tag{4.1}
\]

**Definition 4.0 (scalar quantum-modular law of weight \(\kappa\)).** We say that the boundary function \(\mathbf F_\alpha:\mathbb Q\to\mathbb C\) satisfies a *strong scalar quantum-modular law of weight \(\kappa\in\mathbb C\)* if there is a function \(R:\mathbb R\to\mathbb C\) continuous (at least) at \(x=\tfrac12\) such that
\[
\mathbf F_\alpha(-1/x)-x^\kappa\mathbf F_\alpha(x)=R(x)
\qquad\text{for all }x\in\mathbb Q\setminus\{0\},
\tag{4.2}
\]
with \(x^\kappa=\exp(\kappa\log x)\) for \(x>0\). (This is the \(S\)-leg of the usual quantum-modular transformation law of weight \(\kappa\) on \(\mathrm{SL}_2(\mathbb Z)\); the \(T\)-leg \(\mathbf F_\alpha(x+1)=\mathbf F_\alpha(x)\) already holds identically by Lemma 2.1(c).)

**Theorem 4.1 (obstruction).** Let \(0<\operatorname{Re}\alpha<\tfrac52\). Then for every \(\kappa\in\mathbb C\), with
\[
x_h:=\frac{h}{2h+1}\qquad(h=1,2,3,\ldots),
\tag{4.3}
\]
one has
\[
\lim_{h\to\infty}
\left|\mathbf F_\alpha(-1/x_h)-x_h^\kappa\mathbf F_\alpha(x_h)\right|
=+\infty .
\tag{4.4}
\]
In particular, no strong scalar quantum-modular law of any weight \(\kappa\in\mathbb C\) exists for \(\mathbf F_\alpha\) in the strip \(0<\operatorname{Re}\alpha<\tfrac52\). More precisely, the defect in (4.2) is unbounded on every neighbourhood of \(1/2\).

*Proof.* Put \(\beta:=12-\alpha\), so \(\operatorname{Re}\beta=12-\operatorname{Re}\alpha>\tfrac{19}{2}=9.5\).

**Step 1 (uniform \(C^2\) regularity of \(\mathbf F_\beta\) at rational arguments).** For \(x\in\mathbb R\) put
\[
g_\beta(x):=\sum_{n\ge1}\tau(n)n^{-\beta}e^{2\pi i nx}.
\tag{4.5}
\]
The series converges absolutely and uniformly in \(x\), because \(|\tau(n)|\le d(n)n^{11/2}\le2n^6\) gives
\[
|\tau(n)|n^{-\operatorname{Re}\beta}\le 2n^{6-\operatorname{Re}\beta},
\qquad \sum_{n\ge1}n^{6-\operatorname{Re}\beta}<\infty
\quad(\operatorname{Re}\beta>7).
\]
For rational \(x\), absolute convergence permits taking the radial limit \(y\to0^+\) termwise in \(F_\beta(x+iy)\), and Lemma 2.1(b) identifies the limit with \(\mathbf F_\beta(x)\); hence \(\mathbf F_\beta(x)=g_\beta(x)\) at every rational \(x\). Termwise differentiation shows that \(g_\beta\in C^1(\mathbb R)\), with
\[
g_\beta'(x)=2\pi i\sum_{n\ge1}\tau(n)n^{1-\beta}e^{2\pi i nx},
\tag{4.6}
\]
and the differentiated series converges absolutely and uniformly because \(|\tau(n)|n^{1-\operatorname{Re}\beta}\le2n^{7-\operatorname{Re}\beta}\) and \(\operatorname{Re}\beta>9.5>8\). A second differentiation converges uniformly as well (\(\operatorname{Re}\beta>9.5>9\)), so \(g_\beta\in C^2(\mathbb R)\), and Taylor's theorem gives, uniformly for \(x\) in a fixed compact set,
\[
g_\beta(x)=g_\beta(0)+g_\beta'(0)x+O(x^2),
\qquad
g_\beta(x)=g_\beta(0)+g_\beta'(0)x+\tfrac12 g_\beta''(0)x^2+o(x^2)
\qquad(x\to0).
\tag{4.7}
\]
In (4.8)–(4.9) and in the expansions below we evaluate \(g_\beta\) only at rational arguments, where \(g_\beta=\mathbf F_\beta\); we write \(\mathbf F_\beta\) for both.

**Step 2 (non-vanishing at \(0\)).** From (4.5) and the bounds \(|\tau(n)|\le2n^6\),
\[
|\mathbf F_\beta(0)-1|
\le 2\sum_{n=2}^{\infty}n^{6-\operatorname{Re}\beta}
\le 2\sum_{n=2}^{\infty}n^{-3.5}
\le 2\int_1^{\infty}x^{-3.5}\,dx
=\frac{2}{2.5}=0.8<1,
\tag{4.8}
\]
so \(|\mathbf F_\beta(0)|>0.2\). Similarly, using (4.6),
\[
\left|\frac{\mathbf F_\beta'(0)}{2\pi i}-1\right|
\le 2\sum_{n=2}^{\infty}n^{7-\operatorname{Re}\beta}
\le 2\sum_{n=2}^{\infty}n^{-2.5} .
\]
Split the last sum at \(n=2\):
\[
\sum_{n=2}^{\infty}n^{-2.5}
\le 2^{-2.5}+\int_{5/2}^{\infty}x^{-2.5}\,dx
=0.176776\ldots+\frac23\left(\frac25\right)^{3/2}
<0.177+0.169=0.346 .
\]
Hence
\[
\left|\frac{\mathbf F_\beta'(0)}{2\pi i}-1\right|<0.692<1,
\qquad\text{so}\qquad
\mathbf F_\beta'(0)\ne0 .
\tag{4.9}
\]
(The first inequality also shows \(|\mathbf F_\beta'(0)/(2\pi i)|>0.308\).)

**Step 3 (exact defect along \(x_h\)).** Let \(h\ge1\) and \(k:=2h+1\). Then \(x_h=h/k\) is reduced and \(2h= k-1\equiv-1\pmod k\), so we may take \(a=2\) in (4.1):
\[
\mathbf F_\alpha(x_h)
=C_\alpha\,k^{12-2\alpha}\mathbf F_\beta\!\left(\frac{2}{k}\right),
\qquad
C_\alpha:=(-1)^6(2\pi)^{2\alpha-12}\frac{\Gamma(\beta)}{\Gamma(\alpha)} .
\tag{4.10}
\]
Also \(-1/x_h=-k/h=-2-\frac1h\equiv\frac{h-1}{h}\pmod1\). For the reduced fraction \((h-1)/h\), the integer \(a'=1\) satisfies \(a'(h-1)=h-1\equiv-1\pmod h\); hence (4.1) and periodicity give
\[
\mathbf F_\alpha(-1/x_h)=\mathbf F_\alpha\!\left(\frac{h-1}{h}\right)
=C_\alpha\,h^{12-2\alpha}\mathbf F_\beta\!\left(\frac1h\right).
\tag{4.11}
\]
Therefore, with \(\lambda:=12-2\alpha-\kappa\),
\[
\begin{aligned}
D_h(\kappa)&:=\mathbf F_\alpha(-1/x_h)-x_h^\kappa\mathbf F_\alpha(x_h)\\
&=C_\alpha h^{12-2\alpha}\left[
  \mathbf F_\beta\!\left(\frac1h\right)
  -2^{\lambda}\Bigl(1+\frac1{2h}\Bigr)^{\lambda}
   \mathbf F_\beta\!\left(\frac{2}{k}\right)
  \right],
\end{aligned}
\tag{4.12}
\]
because \((k/h)^\lambda=\bigl(2+\tfrac1h\bigr)^\lambda=2^\lambda\bigl(1+\tfrac1{2h}\bigr)^\lambda\).

Let \(B_h\) denote the bracket in (4.12). As \(h\to\infty\), we use (4.7) with \(1/h\to0\) and \(2/k=1/h+O(h^{-2})\to0\).

*Case 1: \(2^\lambda\ne1\).* Then
\[
B_h\longrightarrow (1-2^\lambda)\mathbf F_\beta(0)\ ,
\]
which is nonzero by Step 2. Hence \(|D_h(\kappa)|\ge c\,h^{12-2\operatorname{Re}\alpha}\) for some \(c>0\) and all large \(h\), and \(12-2\operatorname{Re}\alpha>12-5=7>0\), so \(|D_h(\kappa)|\to\infty\).

*Case 2: \(2^\lambda=1\) and \(\lambda\ne0\).* Then \(\lambda=2\pi i m/\log2\) with \(m\in\mathbb Z\setminus\{0\}\). Expanding (4.7) to first order and \(2/k=1/h-1/(2h^2)+O(h^{-3})\),
\[
\mathbf F_\beta(1/h)=\mathbf F_\beta(0)+\frac{\mathbf F_\beta'(0)}{h}+O(h^{-2}),
\]
\[
\Bigl(1+\frac1{2h}\Bigr)^{\lambda}=1+\frac{\lambda}{2h}+O(h^{-2}),
\]
and multiplying gives
\[
B_h=-\frac{\lambda\,\mathbf F_\beta(0)}{2h}+O(h^{-2}).
\]
Since \(\lambda\ne0\) and \(|\mathbf F_\beta(0)|>0.2\) by Step 2, \(|B_h|\ge c/h\). Hence \(|D_h(\kappa)|\ge c' h^{12-2\operatorname{Re}\alpha-1}\to\infty\), because \(12-2\operatorname{Re}\alpha-1>6>0\).

*Case 3: \(\lambda=0\).* Then \(12-2\alpha-\kappa=0\). Using the second-order expansion in (4.7) (in Peano form, with the remainder \(o(x^2)\)) and \(1/h-2/k=1/[h(2h+1)]\),
\[
B_h=\mathbf F_\beta(1/h)-\mathbf F_\beta(2/k)
=\mathbf F_\beta'(0)\left(\frac1h-\frac2k\right)+o(h^{-2})
=\frac{\mathbf F_\beta'(0)}{2h^2}+o(h^{-2}),
\]
because \(1/[h(2h+1)]=1/(2h^2)+O(h^{-3})\). Step 2 gives \(\mathbf F_\beta'(0)\ne0\), so \(|B_h|\ge c/h^2\), whence \(|D_h(\kappa)|\ge c' h^{12-2\operatorname{Re}\alpha-2}\to\infty\), since \(12-2\operatorname{Re}\alpha-2>5>0\).

In all three cases (4.4) holds. \(\square\)

**Remark 4.2 (why all weights fail; relation to the classical Eichler order).** The classical integer order \(\alpha=2K-1=11\) lies outside the strip of Theorem 4.1. There \(2K-2\alpha=-10=2-2K\), which is precisely the classical Eichler-integral weight, and \(F_{11}(\tau)=\sum\tau(n)n^{-11}q^n\) has an absolutely convergent boundary Fourier series (\(11>7\)); it is the standard quantum-modular Eichler integral of weight \(2-2K\) with polynomial period. For low noninteger orders (and for the integer orders \(\alpha=1,2\) covered by Theorem 4.1) the reflection formula (4.1) produces denominator growth \(k^{12-2\operatorname{Re}\alpha}\), and the defect in (4.12) cannot be tamed by any constant weight.

---

## 5. Scope, limitations, and what is not claimed

* **Range of the obstruction.** Theorem 4.1 is proved for \(0<\operatorname{Re}\alpha<\tfrac52\) for \(f=\Delta\). The bound \(5/2\) comes from the elementary tail estimates (4.8)–(4.9) using \(|\tau(n)|\le2n^6\) and the requirement \(\operatorname{Re}\beta>9.5\) for \(C^2\) control and non-vanishing at \(0\). We did not optimise it. The intermediate strip \(\tfrac52\le\operatorname{Re}\alpha\le7\) and complex directions in it are not asserted; for \(\operatorname{Re}\alpha>7\) the Fourier series of \(\mathbf F_\alpha\) converges absolutely, so \(\mathbf F_\alpha\) is already continuous on \(\mathbb R\) and any raw defect is automatically continuous (this is a trivial regularity statement, not a non-trivial modular completion).
* **Meaning of “scalar quantum-modular”.** Theorem 4.1 excludes a weight-\(\kappa\) \(S\)-transformation for \(\mathbf F_\alpha\) with a period function continuous at \(1/2\) (equivalently with a bounded defect near \(1/2\)). It does not address vector-valued, higher-depth, mock-modular, or non-holomorphic completions; those parts of the archived open request remain open. Nor do we claim a no-go for quantum-modularity defined only on \(\mathbb R\setminus\mathbb Q\) with period allowed to be unbounded near every rational point; our result is the quantitative unboundedness (4.4) near the rational point \(1/2\).
* **Branch conventions.** For positive real \(t\), \(t^\alpha=\exp(\alpha\log t)\). For rational \(x>0\), \(x^\kappa=\exp(\kappa\log x)\).
* **Regularized boundary.** For \(\operatorname{Re}\alpha\le0\), \(\mathbf F_\alpha(x)\) is defined by the entire integral (2.1); we do not assert that it is a radial limit of \(F_\alpha(\tau)\) (the radial limit is used only for \(\operatorname{Re}\alpha>0\)). The formula (0.3) is proved for all \(\alpha\in\mathbb C\) by analytic continuation.
* **Generality.** Theorem 3.1 holds for every holomorphic cusp form of even weight \(2K\) for \(\mathrm{SL}_2(\mathbb Z)\) (with the trivial multiplier); forms with nontrivial multiplier or level would require the corresponding factor \((c\tau+d)^{2K}\) at the matrix \(\gamma\) and are not treated here. Theorem 4.1 and Corollary 3.3 are stated for \(\Delta\) only. No literature-priority claim is made.

---

## 6. Deterministic verification

`verify.py` (run from this directory; output in `verify_output.txt`, final line `ALL CHECKS PASSED`) performs deterministic checks with `mpmath`/`numpy`:

1. verifies the Ramanujan coefficients \(\tau(n)\) used are computed from the exact recurrence \((n-1)\tau(n)=-24\sum_{m=1}^{n-1}\sigma_1(m)\tau(n-m)\) and satisfy \(|\tau(n)|\le d(n)n^{11/2}\);
2. checks the reflection formula (Theorem 3.1) at several rationals and several orders against independent high-precision evaluations of the boundary integral (0.2), using the exact modular reduction (2.3) to evaluate \(f(h/k+iu)\);
3. checks the cusp-\(0\) consistency (2.8) against the direct \(q\)-series \(L(\Delta,12-\alpha)\) for orders where the series converges absolutely;
4. checks the non-vanishing bounds (4.8)–(4.9) and the three asymptotic regimes of (4.12) for \(\alpha=1\) and several weights \(\kappa\) (including the resonant \(\lambda=0\) and \(\lambda=2\pi im/\log2\) cases), confirming the quantitative divergence (4.4).

These numerical checks are corroborative; the proof is the analytic argument of §§2–4.
