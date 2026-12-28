# Higher-dimensional sharp Hardy inequality for the spectral Dirichlet fractional Laplacian on half-spaces

**Member:** `m2` (swarm `smy56pqbi`), direction `d11`.
**Files of this directory:** `report.md` (this file), `sources.md`, `verify.py`, `verify_output.txt`.

**Status.** Complete proof of Theorem 1 below for every dimension $d\ge 1$ and every $0<s<1$.  The one-dimensional case $d=1$ is the accepted result of `results/fractional_pde_findings_iv/swarm_smy53rnyl_m8/report.md` (Theorem 1 there) and is used as an archived input; it is recalled for reference only and is **not** claimed as new.  The new content is the sharp higher-dimensional extension $d\ge2$, its explicit fiber deficit identity, and the dimension-free comparison with the archived restricted half-space constant.  All constants are explicit.  The deterministic script `verify.py` produces `verify_output.txt`, ending in `ALL CHECKS PASSED`.  No literature-priority claim is made.

---

## 0. Setting and statement of the theorem

Let $d\ge1$ and let
$$
H:=\{x=(x',x_d)\in\mathbb R^{d-1}\times\mathbb R:\ x_d>0\}
$$
be the upper half-space (for $d=1$, $H=(0,\infty)$).  Let $-\Delta_{D,H}$ be the Dirichlet Laplacian on $L^2(H)$ and, for $0<s<1$, let
$$
A_s:=(-\Delta_{D,H})^s
$$
be its spectral fractional power, with the quadratic form denoted by $\mathcal Q_s$.  Explicitly, for $u\in C_c^\infty(H)$ set
$$
\widehat u(\xi',\eta)
 :=(2\pi)^{-(d-1)/2}\sqrt{\frac{2}{\pi}}
 \int_{\mathbb R^{d-1}}\int_0^\infty e^{-ix'\cdot\xi'}\sin(x_d\eta)\,
 u(x',x_d)\,dx_d\,dx'
 \qquad(\xi'\in\mathbb R^{d-1},\ \eta>0).
\tag{0.1}
$$
The Fourier transform in $x'$ and the sine transform in $x_d$ are unitary.  Moreover $-\Delta_{D,H}$ is diagonalized by the generalized eigenfunctions $e^{ix'\cdot\xi'}\sin(x_d\eta)$ with eigenvalues $|\xi'|^2+\eta^2$, so both the Plancherel identity and the spectral quadratic-form identity for $A_s=(-\Delta_{D,H})^s$ read
$$
\int_H|u(x',x_d)|^2\,dx'\,dx_d
 =\int_{\mathbb R^{d-1}}\int_0^\infty|\widehat u(\xi',\eta)|^2\,d\eta\,d\xi',
\qquad
\mathcal Q_s(u)
 =\int_{\mathbb R^{d-1}}\int_0^\infty
   \bigl(|\xi'|^2+\eta^2\bigr)^s|\widehat u(\xi',\eta)|^2\,d\eta\,d\xi'.
\tag{0.2}
$$
Put
$$
W_s(u):=\int_H\frac{|u(x',x_d)|^2}{x_d^{2s}}\,dx'\,dx_d,
\qquad
C_{\mathrm{sp}}(s):=\frac{\Gamma\!\left(s+\frac12\right)^2}{\pi}\bigl(1+\sin(\pi s)\bigr).
\tag{0.3}
$$
Let $\mathcal X_s$ be the closure of $C_c^\infty(H)$ in the norm
$\|u\|_{\mathcal X_s}^2:=\mathcal Q_s(u)+W_s(u)$.

### Theorem 1 (sharp spectral higher-dimensional half-space Hardy inequality)

Let $d\ge1$ and $0<s<1$.

1. **(Inequality.)** For every $u\in C_c^\infty(H)$, and hence for every $u\in\mathcal X_s$,
   $$
   \boxed{\ \mathcal Q_s(u)\ \ge\ C_{\mathrm{sp}}(s)\,
   \int_H\frac{|u(x',x_d)|^2}{x_d^{2s}}\,dx'\,dx_d,\ }
   \tag{0.4}
   $$
   where $C_{\mathrm{sp}}(s)$ is given by (0.3).  The constant is independent of $d$.

2. **(Sharpness.)** For every $d\ge1$,
   $$
   \inf_{0\ne u\in C_c^\infty(H)}
   \frac{\mathcal Q_s(u)}{\displaystyle\int_H|u(x',x_d)|^2x_d^{-2s}\,dx'\,dx_d}
   = C_{\mathrm{sp}}(s).
   \tag{0.5}
   $$

3. **(Strictness and non-attainment.)** For every nonzero $u\in\mathcal X_s$ the inequality (0.4) is strict.  In particular, equality is not attained by any nonzero $u\in\mathcal X_s$.

4. **(Explicit fiber deficit.)** For $u\in C_c^\infty(H)$ and fixed $\xi'\in\mathbb R^{d-1}$, let
   $v_{\xi'}(t):=(2\pi)^{-(d-1)/2}\int_{\mathbb R^{d-1}}e^{-ix'\cdot\xi'}u(x',t)\,dx'$
   be the unitary Fourier transform in $x'$ only (with $v_{\xi'}=u$ when $d=1$), and
   $$
   \phi_{\xi'}(r):=e^{(1/2-s)r}v_{\xi'}(e^r),\qquad r\in\mathbb R ,
   \qquad
   a_s(\mu):=\frac1\pi\left|\Gamma\!\left(s+\frac12+i\mu\right)\right|^2
   \bigl(\cosh(\pi\mu)+\sin(\pi s)\bigr).
   \tag{0.6}
   $$
   Then
   $$
   \begin{aligned}
   \mathcal Q_s(u)-C_{\mathrm{sp}}(s)W_s(u)
   =\int_{\mathbb R^{d-1}}\Bigg[
     &\int_0^\infty\Bigl[\bigl(|\xi'|^2+\eta^2\bigr)^s-\eta^{2s}\Bigr]
       |\widehat u(\xi',\eta)|^2\,d\eta\\
     &+\frac{1}{2\pi}\int_{\mathbb R}
       \bigl(a_s(\mu)-C_{\mathrm{sp}}(s)\bigr)
       |\widehat\phi_{\xi'}(\mu)|^2\,d\mu
     \Bigg]\,d\xi'.
   \end{aligned}
   \tag{0.7}
   $$
   Both inner integrands are nonnegative, and $a_s(\mu)>C_{\mathrm{sp}}(s)$ for $\mu\ne0$.

5. **(Comparison with the restricted constant.)** Let
   $C_+(s):=\Gamma(s+\frac12)^2/\pi$ be the archived sharp constant of the restricted fractional Laplacian on $H$ (Part VII of `results/fractional_pde_findings.tex`, valid for every $d\ge1$).  Then
   $$
   C_{\mathrm{sp}}(s)=\bigl(1+\sin(\pi s)\bigr)C_+(s)>C_+(s).
   \tag{0.8}
   $$
   In particular $C_{\mathrm{sp}}(\frac12)=\frac2\pi$, $C_+(\frac12)=\frac1\pi$, and
   $$
   \lim_{s\downarrow0}C_{\mathrm{sp}}(s)=1,\qquad
   \lim_{s\uparrow1}C_{\mathrm{sp}}(s)=\frac14 .
   \tag{0.9}
   $$

At $d=1$ this is Theorem 1 of `smy53rnyl/m8`; the case $d\ge2$ is new here.

---

## 1. Inputs

### 1.1 Archived inputs (used as black boxes, not re-proved)

From `results/fractional_pde_findings_iv/swarm_smy53rnyl_m8/report.md`, Theorem 1 and Lemma 3 (equations (0.2)--(0.6)):

* **[A1] One-dimensional spectral half-line Hardy theorem.**  For every $0<s<1$ and $u\in C_c^\infty(0,\infty)$,
  $$
  \mathcal Q_{1,s}(u):=\int_0^\infty\eta^{2s}\bigl|\mathcal S u(\eta)\bigr|^2\,d\eta
  \ \ge\ C_{\mathrm{sp}}(s)\int_0^\infty\frac{|u(t)|^2}{t^{2s}}\,dt,
  \qquad
  C_{\mathrm{sp}}(s)=\frac{\Gamma(s+\frac12)^2}{\pi}\bigl(1+\sin(\pi s)\bigr).
  \tag{1.1}
  $$
  Here $(\mathcal S u)(\eta)=\sqrt{2/\pi}\int_0^\infty\sin(t\eta)u(t)\,dt$.  The constant $C_{\mathrm{sp}}(s)$ is sharp, the inequality is strict for every nonzero $u\in\mathcal X_{1,s}$ (the closure of $C_c^\infty(0,\infty)$ in the norm $\mathcal Q_{1,s}+W_{1,s}$), and equality is not attained by any nonzero such $u$.

* **[A2] One-dimensional Mellin symbol.**  For $v\in C_c^\infty(0,\infty)$ put $\phi(r):=e^{(1/2-s)r}v(e^r)$.  Then
  $$
  \mathcal Q_{1,s}(v)=\frac{1}{2\pi}\int_{\mathbb R}a_s(\mu)|\widehat\phi(\mu)|^2\,d\mu ,
  \qquad
  \int_0^\infty\frac{|v(t)|^2}{t^{2s}}\,dt=\int_{\mathbb R}|\phi(r)|^2\,dr,
  \tag{1.2}
  $$
  with $a_s$ given by (0.6), and $a_s(\mu)>a_s(0)=C_{\mathrm{sp}}(s)$ for every $\mu\ne0$.

* **[A3] Restricted comparison constant.**  Part VII of `results/fractional_pde_findings.tex`, Theorem 5, proves for every $d\ge1$ and $0<s<1$ the sharp restricted half-space Hardy inequality with the dimension-free constant $C_+(s)=\Gamma(s+\frac12)^2/\pi$.  It is used only in the comparison (0.8).

### 1.2 Classical facts

* The product of the unitary $(d-1)$-dimensional Fourier transform and the unitary sine transform on $(0,\infty)$ is unitary on $L^2(H)$; hence Plancherel gives (0.2).  The Dirichlet Laplacian on $H$ is diagonalized by $e^{ix'\cdot\xi'}\sin(x_d\eta)$ with eigenvalue $|\xi'|^2+\eta^2$, so (0.2) is also the spectral quadratic form of $A_s=(-\Delta_{D,H})^s$.
* $\Gamma$ identities: $\Gamma(1/2)^2=\pi$, $\Gamma(3/2)^2=\pi/4$.
* Dominated convergence and Fatou's lemma.

---

## 2. Fiber reduction: proof of (0.4), (0.7) and strictness for $C_c^\infty$

Let $m:=d-1$ (with $m=0$ when $d=1$).  For $u\in C_c^\infty(H)$ and $\xi'\in\mathbb R^m$, set
$$
v_{\xi'}(t):=(2\pi)^{-m/2}\int_{\mathbb R^m}e^{-ix'\cdot\xi'}u(x',t)\,dx',
\qquad t>0 .
\tag{2.1}
$$
Then $v_{\xi'}\in C_c^\infty(0,\infty)$ for every $\xi'$, and
$\widehat u(\xi',\eta)=(\mathcal S v_{\xi'})(\eta)$.  By (0.2) and Fubini,
$$
\mathcal Q_s(u)=\int_{\mathbb R^m}
 \left[\int_0^\infty\bigl(|\xi'|^2+\eta^2\bigr)^s
 |\mathcal S v_{\xi'}(\eta)|^2\,d\eta\right]d\xi',
\qquad
W_s(u)=\int_{\mathbb R^m}\left[\int_0^\infty|v_{\xi'}(t)|^2t^{-2s}\,dt\right]d\xi'.
\tag{2.2}
$$
For each fixed $\xi'$, the pointwise inequality
$$
\bigl(|\xi'|^2+\eta^2\bigr)^s\ge \eta^{2s}\qquad(\eta>0)
\tag{2.3}
$$
and the one-dimensional theorem **[A1]** applied to $v_{\xi'}$ give
$$
\int_0^\infty\bigl(|\xi'|^2+\eta^2\bigr)^s
 |\mathcal S v_{\xi'}(\eta)|^2\,d\eta
\ge \int_0^\infty\eta^{2s}|\mathcal S v_{\xi'}(\eta)|^2\,d\eta
\ge C_{\mathrm{sp}}(s)\int_0^\infty|v_{\xi'}(t)|^2t^{-2s}\,dt .
\tag{2.4}
$$
Integrating (2.4) over $\xi'\in\mathbb R^m$ and using (2.2) proves (0.4).  Since $C_c^\infty(H)$ is dense in $\mathcal X_s$ by definition and both $\mathcal Q_s$ and $W_s$ are continuous with respect to the $\mathcal X_s$ norm, (0.4) extends to all $u\in\mathcal X_s$.

Next, for each fixed $\xi'$, put $\phi_{\xi'}(r)=e^{(1/2-s)r}v_{\xi'}(e^r)$.  Applying **[A2]** to $v_{\xi'}$ gives
$$
\int_0^\infty\eta^{2s}|\mathcal S v_{\xi'}(\eta)|^2\,d\eta
 =\frac{1}{2\pi}\int_{\mathbb R}a_s(\mu)|\widehat\phi_{\xi'}(\mu)|^2\,d\mu ,
\qquad
\int_0^\infty|v_{\xi'}(t)|^2t^{-2s}\,dt
 =\frac{1}{2\pi}\int_{\mathbb R}|\widehat\phi_{\xi'}(\mu)|^2\,d\mu .
\tag{2.5}
$$
Subtracting $C_{\mathrm{sp}}(s)$ times the second identity from the first, and inserting into the fiber formula (2.2), yields exactly (0.7).  The first bracket in (0.7) is nonnegative by (2.3); the second is nonnegative because $a_s(\mu)\ge a_s(0)=C_{\mathrm{sp}}(s)$ by **[A2]**.

If $u\in C_c^\infty(H)$ is nonzero, then $v_{\xi'}$ is not identically zero for a set of $\xi'$ of positive measure.  For every such $\xi'$ the strict inequality in **[A1]** gives
$$
\int_0^\infty\eta^{2s}|\mathcal S v_{\xi'}(\eta)|^2\,d\eta
 > C_{\mathrm{sp}}(s)\int_0^\infty|v_{\xi'}(t)|^2t^{-2s}\,dt,
$$
and hence the corresponding bracket in (0.7) is strictly positive.  Integrating, (0.7) is strictly positive for nonzero $u\in C_c^\infty(H)$.  Thus (0.4) is strict on $C_c^\infty(H)\setminus\{0\}$.

---

## 3. Sharpness in every dimension

For $d=1$ sharpness is **[A1]**.  Let $d\ge2$ and let $m=d-1\ge1$.  Choose a nonzero real $\chi\in C_c^\infty(\mathbb R^m)$ and put $\chi_R(x'):=\chi(x'/R)$ for $R>0$.  Given any nonzero $w\in C_c^\infty(0,\infty)$ set
$$
u_R(x',x_d):=\chi_R(x')\,w(x_d)\in C_c^\infty(H).
\tag{3.1}
$$
Let $V(\eta)=(\mathcal S w)(\eta)$ and, for $\rho\ge0$,
$$
A_s(\rho):=\int_0^\infty(\rho^2+\eta^2)^s|V(\eta)|^2\,d\eta .
\tag{3.2}
$$
Then $A_s(0)=\mathcal Q_{1,s}(w)$.  Using the unitary Fourier transform in $x'$,
$$
\widehat\chi_R(\xi')=R^m\widehat\chi(R\xi'),
\qquad
\mathcal Q_s(u_R)
 =\int_{\mathbb R^m}A_s(|\xi'|)\,|\widehat\chi_R(\xi')|^2\,d\xi'
 =R^m\int_{\mathbb R^m}A_s(|\zeta|/R)\,|\widehat\chi(\zeta)|^2\,d\zeta ,
\tag{3.3}
$$
while
$$
W_s(u_R)=\left(\int_{\mathbb R^m}|\chi_R(x')|^2\,dx'\right)
 \int_0^\infty|w(t)|^2t^{-2s}\,dt
 =R^m\left(\int_{\mathbb R^m}|\chi(x')|^2\,dx'\right) W_{1,s}(w).
\tag{3.4}
$$
Since $\mathcal Q_{1,s}(w)<\infty$ and $w\in C_c^\infty(0,\infty)$ has a Schwartz sine transform, the bound
$$
0\le A_s(\rho)\le (1+\rho^2)^s\int_0^\infty(1+\eta^2)^s|V(\eta)|^2\,d\eta<\infty
\tag{3.5}
$$
holds for all $\rho\ge0$, and $\rho\mapsto A_s(\rho)$ is continuous.  Hence, by dominated convergence with respect to $|\widehat\chi(\zeta)|^2\,d\zeta$,
$$
\lim_{R\to\infty}
\frac{\mathcal Q_s(u_R)}{W_s(u_R)}
 =
\frac{A_s(0)}{W_{1,s}(w)}
 =
\frac{\mathcal Q_{1,s}(w)}{W_{1,s}(w)} .
\tag{3.6}
$$
By the sharpness part of **[A1]**, for every $\delta>0$ one can choose $w=w_\delta\in C_c^\infty(0,\infty)$ with
$\mathcal Q_{1,s}(w_\delta)/W_{1,s}(w_\delta)<C_{\mathrm{sp}}(s)+\delta$.  Then (3.6) gives $R_\delta$ with
$\mathcal Q_s(u_{R_\delta})/W_s(u_{R_\delta})<C_{\mathrm{sp}}(s)+2\delta$.  Together with (0.4), this proves (0.5).

(An explicit choice from **[A1]** is: take any nonzero $\psi\in C_c^\infty(\mathbb R)$ and, for $\varepsilon>0$, set
$\phi_\varepsilon(t)=\varepsilon^{1/2}\psi(\varepsilon t)$ and
$w_\varepsilon(x)=x^{s-1/2}\phi_\varepsilon(\log x)\in C_c^\infty(0,\infty)$; then
$\mathcal Q_{1,s}(w_\varepsilon)/W_{1,s}(w_\varepsilon)\to C_{\mathrm{sp}}(s)$ as $\varepsilon\downarrow0$.)

---

## 4. Strictness and non-attainment in $\mathcal X_s$

Let $u\in\mathcal X_s$ satisfy equality in (0.4).  Choose $u_n\in C_c^\infty(H)$ with
$\|u_n-u\|_{\mathcal X_s}\to0$, i.e.
$\mathcal Q_s(u_n-u)+W_s(u_n-u)\to0$.  By (0.7) for the $u_n$,
$$
0\le I(u_n):=\mathcal Q_s(u_n)-C_{\mathrm{sp}}(s)W_s(u_n)
 \longrightarrow \mathcal Q_s(u)-C_{\mathrm{sp}}(s)W_s(u)=0 .
\tag{4.1}
$$
We may pass to a subsequence such that, for a.e. $(\xi',\eta)$,
$\widehat u_n(\xi',\eta)\to\widehat u(\xi',\eta)$ and
$\widehat\phi_{\xi',n}(\mu)\to\widehat\phi_{\xi'}(\mu)$ for a.e. $(\xi',\mu)$; this follows from convergence in the two weighted $L^2$ spaces in (0.2) (weights $((|\xi'|^2+\eta^2)^s$ and $t^{-2s}$ after Plancherel).  Applying Fatou's lemma to the two nonnegative integrals in (0.7) gives
$$
0\le I(u)\le \liminf_{n\to\infty}I(u_n)=0,
\tag{4.2}
$$
where $I(u)$ denotes the right-hand side of (0.7) with $u$ in place of $u_n$.  Hence $I(u)=0$.

Now (0.7) is an integral of two nonnegative terms.  Therefore, for a.e. $\xi'\in\mathbb R^m$,
$$
\int_0^\infty\Bigl[\bigl(|\xi'|^2+\eta^2\bigr)^s-\eta^{2s}\Bigr]
 |\widehat u(\xi',\eta)|^2\,d\eta=0,
\qquad
\int_{\mathbb R}\bigl(a_s(\mu)-C_{\mathrm{sp}}(s)\bigr)
 |\widehat\phi_{\xi'}(\mu)|^2\,d\mu=0 .
\tag{4.3}
$$
Since $a_s(\mu)-C_{\mathrm{sp}}(s)>0$ for every $\mu\ne0$ by **[A2]**, the second identity in (4.3) forces $\widehat\phi_{\xi'}(\mu)=0$ for a.e. $\mu\in\mathbb R$, hence $\phi_{\xi'}=0$ and therefore $v_{\xi'}=\widehat u(\xi',\cdot)=0$, for a.e. $\xi'\in\mathbb R^m$ (this holds also when $m=0$, i.e. $d=1$).  By Plancherel, $\widehat u=0$ a.e. and hence $u=0$.

Thus no nonzero $u\in\mathcal X_s$ attains equality in (0.4); equivalently, every nonzero $u\in\mathcal X_s$ satisfies strict inequality.  This proves Theorem 1(3).

---

## 5. Comparison with the restricted constant

Using $\Gamma(\frac12)^2=\pi$ and $\Gamma(\frac32)=\frac12\sqrt\pi$,
$$
C_+(s)=\frac{\Gamma(s+\frac12)^2}{\pi},
\qquad
C_{\mathrm{sp}}(s)=\bigl(1+\sin(\pi s)\bigr)C_+(s).
\tag{5.1}
$$
Since $0<s<1$ implies $\sin(\pi s)>0$, the strict inequality $C_{\mathrm{sp}}(s)>C_+(s)$ follows.  For $s=\frac12$,
$C_{\mathrm{sp}}(\frac12)=2/\pi$ and $C_+(\frac12)=1/\pi$.  The limits in (0.9) follow from $\Gamma(\frac12)^2=\pi$ and $\Gamma(\frac32)^2=\pi/4$ together with $\sin(\pi s)\to0$ at both endpoints.  This proves (0.8)--(0.9); the restricted inequality itself is the archived Theorem 5 of Part VII and is not re-proved.

---

## 6. Deterministic verification

`verify.py` is deterministic (fixed parameters and quadrature tolerances; no random sampling) and checks:

1. the algebraic identities (0.3), (0.8), the special value $C_{\mathrm{sp}}(\frac12)=2/\pi$ and the endpoint limits;
2. the exact minimum property of the archived Mellin symbol $a_s(\mu)\ge a_s(0)=C_{\mathrm{sp}}(s)$ for several $s$ and $\mu\ne0$;
3. the strict fiber inequality (2.3)/(2.4) numerically on explicit functions, and strict one-dimensional inequality for explicit test functions;
4. the convergence (3.6) of the $d$-dimensional product ratios to the one-dimensional ratio for $d=2,3$ and $s=0.3,0.5,0.75$, with every computed ratio above $C_{\mathrm{sp}}(s)$;
5. the sharpness sequence of **[A1]** in logarithmic coordinates, whose ratio tends to $C_{\mathrm{sp}}(s)$ as $\varepsilon\downarrow0$.

The saved output `verify_output.txt` ends in `ALL CHECKS PASSED`.

---

## 7. Scope, limitations, and what is not claimed

* The theorem concerns the **spectral** Dirichlet fractional Laplacian $(-\Delta_{D,H})^s$ on a flat half-space $H\subset\mathbb R^d$ with zero Dirichlet boundary condition on $\{x_d=0\}$ and no other boundary.  It does not treat bounded intervals, bounded domains, exterior domains, boundary conditions other than Dirichlet, or restricted/integral fractional Laplacians.
* The case $d=1$ is the accepted theorem of `smy53rnyl/m8` and is not claimed as new.  The new content is the higher-dimensional extension $d\ge2$, the explicit deficit identity (0.7), and its consequences.
* The restricted half-space comparison constant $C_+(s)$ and its sharpness in all $d\ge1$ are archived inputs of Part VII; no restricted inequality is re-proved here.
* No statement is made for $s=0$, $s=1$, $s>1$ (higher-order operators), magnetic fields, variable coefficients, general weights other than $x_d^{-2s}$, or existence/non-existence of minimizers outside the form class $\mathcal X_s$.
* No claim of literature priority is made.
