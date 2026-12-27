# Exact constrained second variation and Rayleigh--Plateau instability of Euclidean fractional CMC cylinders

**Member:** `m1` — **swarm:** `smy52qsdd` — **direction:** `d3` (Part IV, open point 2: second variation around Euclidean fractional CMC cylinders).

**Status.** Complete, self-contained theorem with proof, explicit constants, sharp threshold, and deterministic numerical corroboration in `verify.py` (output `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made; provenance is separated in `sources.md`.

---

## 0. Result in one paragraph

Let $m\ge 2$, $k\ge 1$, $n=m+k$, $0<\alpha<1$, $R>0$. Consider the Euclidean cylinder
$$
C_R:=B_R^m\times\mathbb R^k\subset\mathbb R^n
$$
with the archived unnormalized fractional perimeter of kernel $|x-y|^{-n-\alpha}$. For axisymmetric normal perturbations which are periodic in the axial variable $z\in\mathbb R^k$ with period lattice $L\mathbb Z^k$ and preserve volume, we compute the exact second variation as a Fourier series. Its symbol is
$$
\Lambda(|q|)=2\bigl(F(|q|)-C_*\bigr),\qquad
F(\rho):=\int_{\mathbb R^k}(1-\cos(\rho h_1))\,B_0(h)\,dh,
$$
where $B_0$ is an explicit angular integral and $C_*$ has the closed form
$$
C_*=\frac{2^{-\alpha}\pi^{(n-1)/2}\omega_{m-1}R^{m-2-\alpha}}
{\Gamma\!\left(\frac{n+\alpha}{2}\right)}
\frac{\Gamma\!\left(\frac{m+\alpha}{2}\right)\Gamma\!\left(\frac{1-\alpha}{2}\right)}
{\Gamma\!\left(\frac{m-\alpha}{2}\right)}>0 ,
\qquad \omega_{m-1}=\frac{2\pi^{m/2}}{\Gamma(m/2)} .
$$
The function $F(\rho)$ is strictly increasing on $[0,\infty)$ from $F(0)=0$ to $+\infty$. Hence there is a unique threshold $\rho_*>0$ such that
$$
\Lambda(|q|)<0\quad(0<|q|<\rho_*),\qquad
\Lambda(|q|)=0\quad(|q|=\rho_*),\qquad
\Lambda(|q|)>0\quad(|q|>\rho_*).
$$
The dimensionless number $\varrho_*:=R\rho_*$ depends only on $m$ and $\alpha$ (not on $k$ or $R$). Consequently, on a periodic axial torus the cylinder is linearly unstable against axisymmetric volume-preserving perturbations exactly when a nonzero dual wavevector satisfies $|q|<\rho_*$; in particular, it is **not** a local minimizer of the volume-constrained fractional perimeter on sufficiently elongated tori, and it is strictly stable against all nonconstant axisymmetric volume-preserving modes when all nonzero dual wavevectors satisfy $|q|>\rho_*$. For $m=2,\alpha=\tfrac12$ one has $\varrho_*\approx1.07652$ (numerical corroboration; not needed in the proof).

---

## 1. Setting, conventions and archived inputs

Throughout, $m\ge2$, $k\ge1$, $n=m+k$, $0<\alpha<1$, and $R>0$. We write
$$
\beta:=\frac{n+\alpha}{2},\qquad \gamma:=\frac{m+\alpha}{2}=\beta-\frac k2>1 .
$$
In $\mathbb R^m\times\mathbb R^k$ we write a point as $X=(x,z)$ with $x\in\mathbb R^m$, $z\in\mathbb R^k$, and use the Euclidean distance
$$
|X-Y|^2=|x-y|^2+|z-w|^2 .
$$

### 1.1 Fractional perimeter per period

Let $L>0$ and let $T_L=[0,L)^k$ (we use a cubic period lattice $L\mathbb Z^k$; all formulas extend verbatim to a rectangular lattice). An $L$-periodic set $E\subset\mathbb R^m\times\mathbb R^k$ has fractional perimeter per period
$$
P_{\alpha,L}(E):=\int_{T_L}\!\!\int_{\mathbb R^m}\mathbf 1_E(x,z)
\int_{(\mathbb R^m\times\mathbb R^k)\setminus E}
|(x,z)-(y,w)|^{-n-\alpha}\,dy\,dw\,dx\,dz .
\tag{1.1}
$$
For the cylinder $C_R=\{X=(x,z):|x|<R\}$ and for smooth periodic graphs of small amplitude the integral is finite and equals the archived perimeter density per unit axial length multiplied by $L^k$; see archived Part IV, Theorem~1 and formula (4.8).

The **cylinder** is
$$
C_R=\{(x,z)\in\mathbb R^m\times\mathbb R^k:\ |x|\le R\},\qquad
\Sigma_R:=\partial C_R=S^{m-1}_R\times\mathbb R^k .
\tag{1.2}
$$
At $p=(R\omega,z)\in\Sigma_R$ (with $\omega\in\mathbb S^{m-1}$) the outward unit normal is $\nu(p)=(\omega,0)$. The classical mean curvature (sum of principal curvatures, with this normal) is the constant
$$
H_{\rm cl}:=\operatorname{div}_{\Sigma_R}\nu=\frac{m-1}{R}>0.
\tag{1.3}
$$

### 1.2 Archived inputs

We use three results of the archived volume `results/fractional_differential_geometry_findings.tex`, Part IV:

* **(A1)** Local integrability at a smooth boundary holds exactly for $0<\alpha<1$, and compactly supported (or periodic, by localization) graph variations have finite fractional perimeter (Theorem 1(a)).
* **(A2)** First variation: if $E_t$ is a normal variation of a smooth boundary with normal speed $\varphi$, then
  $$
  \left.\frac d{dt}\right|_{t=0}P_\alpha(E_t)=\int_{\partial E}H_{\alpha,E}\,\varphi\,d\sigma ,
  \tag{1.4}
  $$
  where
  $$
  H_{\alpha,E}(x)=\operatorname{PV}\int_{\mathbb R^n}
  \bigl(\mathbf 1_{E^c}(y)-\mathbf 1_E(y)\bigr)|x-y|^{-n-\alpha}\,dy
  \tag{1.5}
  $$
  is the archived fractional mean curvature (Theorem 3). Its sign is such that a convex Euclidean ball has $H_\alpha>0$.
* **(A3)** Exact fractional mean curvature of the cylinder: by Theorem 7(c), formula (4.7),
  $$
  H_{\alpha,C_R}(p)\equiv H_{\rm cyl}(R):=C_{n,m,\alpha}H^{\rm ball}_{m,\alpha}(R)>0,
  \tag{1.6}
  $$
  where
  $$
  C_{n,m,\alpha}:=\pi^{k/2}\frac{\Gamma(\gamma)}{\Gamma(\beta)},\qquad
  H^{\rm ball}_{m,\alpha}(R):=
  \frac{2^{1-\alpha}\pi^{(m-1)/2}\Gamma\!\left(\frac{1-\alpha}{2}\right)}
  {\alpha\,\Gamma\!\left(\frac{m-\alpha}{2}\right)}
  R^{-\alpha}>0 .
  \tag{1.7}
  $$
  In particular $C_R$ is a fractional constant-mean-curvature hypersurface.

The archived Part IV, open point~2 explicitly lists "the stability spectrum under volume-preserving perturbations ... of fractional CMC cylinders" as not computed. The previous swarm report `swarm_smy518nlu_m2` treated the periodic half-slab on flat tori and explicitly excluded Euclidean CMC cylinders from its claims. The present report treats precisely that Euclidean cylinder.

---

## 2. Second variation and volume constraint

### 2.1 General second-variation formula

We use the following classical nonlocal Jacobi formula (Dávila--del Pino--Wei, Proposition 4.1; stated here in the sign convention of the archive).

**Lemma 2.1 (second variation at a smooth hypersurface).**
*Let $E\subset\mathbb R^n$ be open with smooth boundary $\Sigma=\partial E$, let $\nu$ be the exterior unit normal, and let $h\in C_c^\infty(\Sigma)$. Let $E_{th}$ be the normal graph with boundary $\{x+t h(x)\nu(x):x\in\Sigma\}$ and exterior normal close to $\nu$. Then*
$$
\left.\frac{d^2}{dt^2}\right|_{t=0}P_\alpha(E_{th})
=
-2\int_\Sigma \mathcal J_\Sigma^\alpha[h](p)\,h(p)\,d\sigma(p)
-\int_\Sigma h(p)^2\,H_{\rm cl}(p)\,H_\alpha(p)\,d\sigma(p),
\tag{2.1}
$$
*where*
$$
\mathcal J_\Sigma^\alpha[h](p)
:=\operatorname{PV}\int_\Sigma
\frac{h(x)-h(p)}{|p-x|^{n+\alpha}}\,d\sigma(x)
+h(p)\int_\Sigma
\frac{\langle\nu(p)-\nu(x),\nu(p)\rangle}{|p-x|^{n+\alpha}}\,d\sigma(x),
\tag{2.2}
$$
*$H_{\rm cl}=\operatorname{div}_\Sigma\nu$, and $H_\alpha$ is (1.5).*

In the source the nonlocal mean curvature is opposite to (1.5), which is why the last term appears with the plus sign there and with the minus sign in (2.1) here. Note that for a flat slab $H_{\rm cl}=0$, so the last term of (2.1) drops; for a convex cylinder, (2.1) reproduces the exact unconstrained second derivative of the archived cylinder perimeter along uniform radial dilation (checked numerically in `verify.py`, Section 5). Thus all signs and constants in (2.1) are fixed relative to the archived convention.

For our unbounded cylinder we need a periodic version of (2.1). If $h$ is $C^\infty$ and $L$-periodic in $z$, apply (2.1) to $h_N(z)=h(z)\chi(z/N)$ with a smooth cutoff $\chi$ equal to $1$ on $|z|\le1$ and $0$ for $|z|\ge2$, divide by $L^k$, and let $N\to\infty$. For smooth periodic $h$ all resulting boundary integrals converge absolutely; this is checked directly after the angular reduction: near $|z-z'|\to0$ the kernels $B_0,C_0$ behave as $|h|^{-k-1-\alpha}$ and $|h|^{1-k-\alpha}$ respectively (Lemma 3.1 and the discussion of $C_*$), so the factors $(u(z)-u(z'))^2=O(|h|^2)$ and $1$ give integrands of order $|h|^{-\alpha}$ and $|h|^{1-k-\alpha}$ in $k$ dimensions, both integrable because $\alpha<1$. Far interactions decay like $|z-z'|^{-n-\alpha}$, integrable over $k$ dimensions since $m+\alpha>0$. This justifies the localization.

### 2.2 Constrained cylinder formula

At the cylinder the two mean curvatures are constant:
$$
H_\alpha\equiv H_{\rm cyl}(R)>0,\qquad H_{\rm cl}=\frac{m-1}{R}.
$$
Let $u\in C^\infty(T_L)$ be real, $L$-periodic, and consider the normal graph family
$$
\partial C_{t,u}:=\{(R+t u(z))\omega,z):\ \omega\in\mathbb S^{m-1},\ z\in T_L\}.
\tag{2.3}
$$
Its volume per period is
$$
V(t)=\frac{\omega_{m-1}}{m}\int_{T_L}(R+t u(z))^m\,dz.
\tag{2.4}
$$
If
$$
\int_{T_L}u(z)\,dz=0
\tag{2.5}
$$
then $V'(0)=0$, but $V''(0)\ne0$ because the cross-section is curved. More generally, a normal displacement $\varphi(t)=t u+t^2 c+O(t^3)$ with constant $c$ preserves volume up to order $t^3$ precisely when
$$
\int_{T_L}c\,dz=-\frac{m-1}{2R}\int_{T_L}u(z)^2\,dz ,
\tag{2.6}
$$
as follows by expanding (2.4) (with $R+t u+t^2 c$) to order $t^2$.

Let $E_t$ be any smooth family with normal velocity $u$ at $t=0$ and fixed volume. By (1.4) and (2.1),
$$
\left.\frac{d^2}{dt^2}\right|_{0}P_{\alpha,L}(E_t)
=
-2\int_{\Sigma_R}\mathcal J_{\Sigma_R}^\alpha[u]\,u\,d\sigma
-\int_{\Sigma_R}u^2H_{\rm cl}H_\alpha\,d\sigma
+2H_\alpha\int_{\Sigma_R} c\,d\sigma .
$$
Using (2.6) and $\int_{\Sigma_R}c\,d\sigma=(m-1)R^{m-2}\omega_{m-1}\int_{T_L}c\,dz$, the last two terms cancel:
$$
-\int_{\Sigma_R}u^2\frac{m-1}{R}H_\alpha\,d\sigma
+2H_\alpha\int_{\Sigma_R}c\,d\sigma
=-H_\alpha(m-1)R^{m-2}\omega_{m-1}\int_{T_L}u^2
+2H_\alpha\cdot\left(-\tfrac{m-1}{2R}\int u^2\right)R^{m-1}\omega_{m-1}=0.
$$
Thus the **constrained second variation** is
$$
Q_R[u]:=\left.\frac{d^2}{dt^2}\right|_{0}P_{\alpha,L}(E_t)
=-2\int_{\Sigma_R}\mathcal J_{\Sigma_R}^\alpha[u]\,u\,d\sigma .
\tag{2.7}
$$
Symmetrizing the principal-value term (using its antisymmetry under $p\leftrightarrow x$) gives, for $u=u(z)$ independent of $\omega$,
$$
Q_R[u]
=
\int_{\Sigma_R}\!\!\int_{\Sigma_R}(u(z)-u(z'))^2|X-X'|^{-n-\alpha}\,d\sigma_X d\sigma_{X'}
-2\int_{\Sigma_R}\!\!\int_{\Sigma_R}u(z)^2
\langle\nu(X),\nu(X)-\nu(X')\rangle |X-X'|^{-n-\alpha}\,d\sigma_X d\sigma_{X'},
\tag{2.8}
$$
where $X=(R\omega,z)$, $X'=(R\eta,z')$, and
$$
\langle\nu(X),\nu(X)-\nu(X')\rangle=1-\omega\cdot\eta .
\tag{2.9}
$$

---

## 3. Exact angular reduction and the threshold

Define, for $h\in\mathbb R^k$,
$$
B_0(h):=R^{2m-2}\int_{\mathbb S^{m-1}}\!\!\int_{\mathbb S^{m-1}}
\bigl[2R^2(1-\omega\cdot\eta)+|h|^2\bigr]^{-\beta}\,d\sigma(\omega)d\sigma(\eta),
\tag{3.1}
$$
$$
C_0(h):=R^{2m-2}\int_{\mathbb S^{m-1}}\!\!\int_{\mathbb S^{m-1}}
(1-\omega\cdot\eta)\bigl[2R^2(1-\omega\cdot\eta)+|h|^2\bigr]^{-\beta}\,d\sigma(\omega)d\sigma(\eta),
\tag{3.2}
$$
where $d\sigma$ is surface measure on the unit sphere $\mathbb S^{m-1}$. Since $d\sigma_{X}=R^{m-1}d\sigma(\omega)\,dz$, formula (2.8) becomes
$$
Q_R[u]=\int_{T_L}\!\!\int_{\mathbb R^k}
\Bigl[B_0(z'-z)\bigl(u(z')-u(z)\bigr)^2-2C_0(z'-z)u(z)^2\Bigr]\,dz'\,dz .
\tag{3.3}
$$

### 3.1 Fourier representation

Let $u\in C^\infty(T_L)$ be $L$-periodic with Fourier expansion
$$
u(z)=\sum_{q\in\Lambda_L}\widehat u_q e^{iq\cdot z},\qquad
\Lambda_L:=\frac{2\pi}{L}\mathbb Z^k,\qquad
\widehat u_q=\frac1{L^k}\int_{T_L}u(z)e^{-iq\cdot z}dz .
$$
Applying Parseval in $z$ to (3.3) (and using rotational invariance of $B_0,C_0$ to replace the direction of $q$ by $e_1$) gives
$$
Q_R[u]=L^k\sum_{q\in\Lambda_L\setminus\{0\}}|\widehat u_q|^2\,\Lambda(|q|)
\tag{3.4}
$$
provided $\int u=0$, with
$$
\Lambda(\rho):=2\bigl(F(\rho)-C_*\bigr),
\tag{3.5}
$$
$$
F(\rho):=\int_{\mathbb R^k}\bigl(1-\cos(\rho h_1)\bigr)B_0(h)\,dh,\qquad
C_*:=\int_{\mathbb R^k}C_0(h)\,dh .
\tag{3.6}
$$
(The $q=0$ mode is excluded by (2.5).) The convergence of the integrals (3.6) is proved in Sections 3.2–3.3 below.

### 3.2 The constant $C_*$

By the tangential Gaussian--gamma formula of archived Lemma 6 (formula (4.1)), for $A>0$ and $\beta>k/2$,
$$
\int_{\mathbb R^k}(A^2+|h|^2)^{-\beta}dh
=\pi^{k/2}\frac{\Gamma(\beta-k/2)}{\Gamma(\beta)}A^{k-2\beta}
=\pi^{k/2}\frac{\Gamma(\gamma)}{\Gamma(\beta)}A^{-2\gamma}.
\tag{3.7}
$$
Applying this with $A^2=2R^2(1-\omega\cdot\eta)$ in (3.2) yields
$$
C_*=
R^{2m-2}\pi^{k/2}\frac{\Gamma(\gamma)}{\Gamma(\beta)}
(2R^2)^{-\gamma}
\int_{\mathbb S^{m-1}}\!\!\int_{\mathbb S^{m-1}}
(1-\omega\cdot\eta)^{1-\gamma}\,d\sigma(\omega)d\sigma(\eta).
\tag{3.8}
$$
For $m\ge2$, fix $\omega$ and use the standard spherical distribution of $c=\omega\cdot\eta$:
$$
\int_{\mathbb S^{m-1}}\!\!\int_{\mathbb S^{m-1}}f(\omega\cdot\eta)\,d\sigma(\omega)d\sigma(\eta)
=\omega_{m-1}\omega_{m-2}\int_{-1}^{1}f(c)(1-c^2)^{(m-3)/2}\,dc ,
\tag{3.9}
$$
where $\omega_{j}=|\mathbb S^{j}|=2\pi^{(j+1)/2}/\Gamma((j+1)/2)$ (in particular $\omega_{m-1}=2\pi^{m/2}/\Gamma(m/2)$ and $\omega_{m-2}=2\pi^{(m-1)/2}/\Gamma((m-1)/2)$). With $f(c)=(1-c)^{1-\gamma}$ and $\gamma=(m+\alpha)/2$,
$$
\begin{aligned}
\int_{-1}^1(1-c)^{1-\gamma}(1-c^2)^{(m-3)/2}\,dc
&=\int_{-1}^1(1-c)^{-\frac{1+\alpha}{2}}(1+c)^{\frac{m-3}{2}}\,dc\\
&=2^{\frac{m-\alpha-2}{2}}B\!\left(\frac{1-\alpha}{2},\frac{m-1}{2}\right),
\end{aligned}
\tag{3.10}
$$
because the exponents of $1-c$ and $1+c$ are $a-1$ and $b-1$ with $a=(1-\alpha)/2>0$, $b=(m-1)/2>0$. Hence, using
$\omega_{m-2}B(a,b)=\frac{2\pi^{(m-1)/2}}{\Gamma((m-1)/2)}\frac{\Gamma((1-\alpha)/2)\Gamma((m-1)/2)}{\Gamma((m-\alpha)/2)}$,
$$
\int_{\mathbb S^{m-1}}\!\!\int_{\mathbb S^{m-1}}(1-\omega\cdot\eta)^{1-\gamma}\,d\sigma d\sigma'
=
2^{(m-\alpha)/2}\pi^{(m-1)/2}\omega_{m-1}\frac{\Gamma\!\left(\frac{1-\alpha}{2}\right)}{\Gamma\!\left(\frac{m-\alpha}{2}\right)}.
\tag{3.11}
$$
Inserting (3.11) into (3.8) and combining powers of $2$ and $\pi$ gives the closed form
$$
C_*=
\frac{2^{-\alpha}\pi^{(n-1)/2}\omega_{m-1}R^{m-2-\alpha}}
{\Gamma\!\left(\frac{n+\alpha}{2}\right)}
\frac{\Gamma\!\left(\frac{m+\alpha}{2}\right)\Gamma\!\left(\frac{1-\alpha}{2}\right)}
{\Gamma\!\left(\frac{m-\alpha}{2}\right)}>0.
\tag{3.12}
$$
This also proves finiteness and positivity of $C_*$.

### 3.3 Small-$|h|$ asymptotics and the function $F$

We need two elementary facts.

**Lemma 3.1 (small-distance kernel asymptotics).** *As $h\to0$ in $\mathbb R^k$,*
$$
B_0(h)=b_*|h|^{-k-1-\alpha}\bigl(1+o(1)\bigr),
\qquad
b_*:=R^{m-1}\omega_{m-1}\pi^{(m-1)/2}
\frac{\Gamma\!\left(\frac{k+1+\alpha}{2}\right)}{\Gamma\!\left(\frac{n+\alpha}{2}\right)} .
\tag{3.13}
$$
*Moreover $B_0(h)\le C|h|^{-k-1-\alpha}$ for $0<|h|\le1$ and $C_0(h)\le C'|h|^{1-k-\alpha}$ for $0<|h|\le1$.*

**Proof.** Use (3.9) in (3.1):
$$
B_0(h)=\omega_{m-1}\omega_{m-2}R^{2m-2}
\int_{-1}^1\bigl[2R^2(1-c)+|h|^2\bigr]^{-\beta}(1-c^2)^{(m-3)/2}\,dc .
\tag{3.14}
$$
Put $s=1-c$, so $1-c^2=s(2-s)$; as $|h|\to0$ only $s=O(|h|^2)$ contributes to the leading term. Substituting
$s=|h|^2t/(2R^2)$ gives, by dominated convergence on the rescaled integral,
$$
\begin{aligned}
B_0(h)
&\sim \omega_{m-1}\omega_{m-2}R^{2m-2}
|h|^{-2\beta}
2^{(m-3)/2}\left(\frac{|h|^2}{2R^2}\right)^{(m-3)/2}\frac{|h|^2}{2R^2}
\int_0^\infty t^{(m-3)/2}(1+t)^{-\beta}\,dt\\
&=\omega_{m-1}\omega_{m-2}R^{m-1}|h|^{-k-1-\alpha}
\frac12 B\!\left(\frac{m-1}{2},\beta-\frac{m-1}{2}\right).
\end{aligned}
$$
Since $\beta-(m-1)/2=(k+1+\alpha)/2$ and
$\omega_{m-2}B(\frac{m-1}{2},\frac{k+1+\alpha}{2})
=2\pi^{(m-1)/2}\Gamma(\frac{k+1+\alpha}{2})/\Gamma(\beta)$,
the constant in (3.13) follows. The bounds follow from the same representation and the elementary inequalities; for $C_0$ one uses the additional factor $1-c=s$, which raises the local exponent by $2$. $\square$

**Lemma 3.2 (strict monotonicity and divergence of $F$).**
*The function $F$ in (3.6) is finite for every $\rho\ge0$, satisfies $F(0)=0$, is strictly increasing in $\rho>0$, and*
$$
\lim_{\rho\to\infty}\frac{F(\rho)}{\rho^{1+\alpha}}
=b_*A_{k,1+\alpha}>0,
\tag{3.15}
$$
*where*
$$
A_{k,1+\alpha}:=\int_{\mathbb R^k}\bigl(1-\cos e_1\cdot y\bigr)|y|^{-k-1-\alpha}\,dy
=\frac{2^{-\alpha}\pi^{k/2}\Gamma\!\left(\frac{1-\alpha}{2}\right)}
{(1+\alpha)\Gamma\!\left(\frac{k+1+\alpha}{2}\right)} .
\tag{3.16}
$$
*Equivalently,*
$$
F(\rho)\sim
\frac{R^{m-1}\omega_{m-1}\pi^{(n-1)/2}2^{-\alpha}\Gamma\!\left(\frac{1-\alpha}{2}\right)}
{(1+\alpha)\Gamma\!\left(\frac{n+\alpha}{2}\right)}\,\rho^{1+\alpha}
\qquad(\rho\to\infty).
\tag{3.17}
$$

**Proof.** Write
$$
(A^2+|h|^2)^{-\beta}=\frac1{\Gamma(\beta)}\int_0^\infty t^{\beta-1}e^{-tA^2}e^{-t|h|^2}\,dt .
$$
Inserting this into (3.1) and using Tonelli (all integrands are positive) gives
$$
B_0(h)=\frac1{\Gamma(\beta)}\int_0^\infty t^{\beta-1}J_R(t)e^{-t|h|^2}\,dt,
\qquad
J_R(t):=R^{2m-2}\int_{\mathbb S^{m-1}}\!\!\int_{\mathbb S^{m-1}}
e^{-2tR^2(1-\omega\cdot\eta)}\,d\sigma d\sigma' .
\tag{3.18}
$$
Therefore, again by Tonelli,
$$
F(\rho)=\frac1{\Gamma(\beta)}\int_0^\infty t^{\beta-1}J_R(t)
\left(\frac{\pi}{t}\right)^{k/2}\bigl(1-e^{-\rho^2/(4t)}\bigr)\,dt .
\tag{3.19}
$$
For every $t>0$, $J_R(t)>0$, and $1-e^{-\rho^2/(4t)}$ is strictly increasing in $\rho^2$; hence $F$ is strictly increasing. The same representation and the bounds below also give continuity up to $\rho=0$ and $F(0)=0$ by dominated convergence. The integral converges: for $0<t\le1$, $J_R(t)\le R^{2m-2}\omega_{m-1}^2$ and $t^{\beta-1-k/2}=t^{(m+\alpha)/2-1}$ is integrable at $0$ because $(m+\alpha)/2>0$; for $t\ge1$, the Laplace bound $J_R(t)\le C t^{-(m-1)/2}$ and $1-e^{-\rho^2/(4t)}\le\rho^2/(4t)$ give an integrand bounded by $C\rho^2 t^{(\alpha-3)/2}$, integrable at $\infty$ since $(\alpha-3)/2<-1$ for $\alpha<1$.

Finally, the asymptotic (3.17) follows from Lemma 3.1 by scaling: split the integral defining $F$ into $|h|\le\delta$ and $|h|>\delta$. The outer part is bounded uniformly in $\rho$ because $B_0\in L^1(\{|h|>\delta\})$. In the inner part put $h=y/\rho$:
$$
\int_{|h|\le\delta}(1-\cos(\rho h_1))B_0(h)\,dh
=\rho^{-k}\int_{|y|\le\rho\delta}(1-\cos y_1)B_0(y/\rho)\,dy
=\rho^{1+\alpha}\int_{|y|\le\rho\delta}(1-\cos y_1)\frac{B_0(y/\rho)}
{|y/\rho|^{-k-1-\alpha}}\,\frac{dy}{|y|^{k+1+\alpha}},
$$
and dominated convergence using Lemma 3.1 gives $b_*A_{k,1+\alpha}\rho^{1+\alpha}+o(\rho^{1+\alpha})$. Formula (3.16) is the standard Riesz-kernel Fourier identity: in $\mathbb R^k$ the finite part of $|y|^{-k-1-\alpha}$ has Fourier transform proportional to $|\xi|^{\alpha+1}$; equivalently one obtains (3.16) from
$\int_{\mathbb R^k}(1-\cos(\xi\cdot y))|y|^{-k-1-\alpha}dy=C|\xi|^{1+\alpha}$ by analytic continuation of the Riesz identity (see e.g. formula (2.8) of the archived m2 report). Combining (3.13) with (3.16) gives (3.17). $\square$

### 3.4 Unique threshold

By (3.12), $C_*>0$. By Lemma 3.2, $F$ is continuous and strictly increasing on $[0,\infty)$ with $F(0)=0$ and $F(\rho)\to\infty$. Hence there exists a unique
$$
\rho_*=\rho_*(m,k,\alpha,R)\in(0,\infty)
\qquad\text{such that}\qquad F(\rho_*)=C_*.
\tag{3.20}
$$
Consequently,
$$
\Lambda(\rho)=2(F(\rho)-C_*)\begin{cases}
<0,&0\le\rho<\rho_*,\\
=0,&\rho=\rho_*,\\
>0,&\rho>\rho_* .
\end{cases}
\tag{3.21}
$$

For completeness, the Bessel representation used to evaluate the threshold numerically is as follows. For $q\ne0$ and $A>0$,
$$
\int_{\mathbb R^k}\bigl(1-\cos(q\cdot h)\bigr)(A^2+|h|^2)^{-\beta}\,dh
=\frac{\pi^{k/2}\Gamma(\gamma)}{\Gamma(\beta)}A^{-2\gamma}
-\frac{2\pi^{k/2}}{\Gamma(\beta)}\left(\frac{|q|}{2A}\right)^{\gamma}
K_\gamma\bigl(A|q|\bigr),
\tag{3.22a}
$$
which follows by subtracting the $q=0$ Gaussian-gamma integral (3.7) from the standard Bessel $K$-transform. Inserting (3.22a) into (3.1), using (3.9) in the angular variables, setting $c=\omega\cdot\eta$, $A=R\sqrt{2(1-c)}$ and $arrho=R\rho$, and cancelling the common positive factor
$\pi^{k/2}R^{m-2-\alpha}2^{-\gamma}\omega_{m-1}\omega_{m-2}/\Gamma(\beta)$
(the same factor occurs in $C_*$ by (3.12)) gives the universal dimensionless equation
$$
\begin{aligned}
&\int_{-1}^{1}(1-c)^{-\gamma}
\left[\Gamma(\gamma)-2\left(\frac{\varrho\sqrt{2(1-c)}}{2}\right)^{\gamma}
K_\gamma\!\bigl(\varrho\sqrt{2(1-c)}\bigr)\right](1-c^2)^{(m-3)/2}\,dc\\
&\hspace{2.5cm}
=\Gamma(\gamma)\int_{-1}^{1}(1-c)^{1-\gamma}(1-c^2)^{(m-3)/2}\,dc,
\end{aligned}
\tag{3.22}
$$
with $\varrho=R\rho_*$. Every factor depending on $k$ and $R$ cancels from (3.22); hence
$$
R\,\rho_*(m,k,\alpha,R)=\varrho_*(m,\alpha)
\quad\text{depends only on }m\text{ and }\alpha .
\tag{3.23}
$$
Here $K_\gamma$ is the modified Bessel function of the second kind. (Formula (3.22) is also what `verify.py` evaluates.)

---

## 4. Main theorem and consequences

**Theorem 4.1 (exact second variation and Rayleigh--Plateau threshold).**
*Let $m\ge2$, $k\ge1$, $n=m+k$, $0<\alpha<1$, $R>0$, $L>0$. Let $u\in C^\infty(T_L)$ be real, $L$-periodic and satisfy $\int_{T_L}u=0$. Let $E_t$ be any smooth fixed-volume normal-graph family of $C_R$ with normal velocity $u$ at $t=0$ (for example the family with radius $R_t(z)$ determined by $\int_{T_L}R_t(z)^m dz=L^kR^m$; its second-order expansion is $R_t=R+tu+t^2c+O(t^3)$ with $c$ given by the spatial average in (2.6)). Then:*

1. *(Exact second variation.)*
   $$
   Q_R[u]=\left.\frac{d^2}{dt^2}\right|_{0}P_{\alpha,L}(E_t)
   =L^k\sum_{q\in\Lambda_L\setminus\{0\}}|\widehat u_q|^2\,
   2\bigl(F(|q|)-C_*\bigr),
   \tag{4.1}
   $$
   where $F$ is defined in (3.6) and $C_*$ is the explicit constant (3.12).

2. *(Sharp sign threshold.)* There is a unique $\rho_*>0$ with $F(\rho_*)=C_*$, and the mode with wavevector $q\ne0$ is
   unstable if $|q|<\rho_*$, neutral if $|q|=\rho_*$, and stable if $|q|>\rho_*$. Equivalently, the quadratic form on the axisymmetric volume-preserving subspace is negative on every Fourier mode with $0<|q|<\rho_*$, zero on $|q|=\rho_*$, and positive on every mode with $|q|>\rho_*$.

3. *(Instability and non-minimality.)* If the dual lattice $\Lambda_L$ contains a nonzero vector with $|q|<\rho_*$, then for every such $q$ and for all sufficiently small nonzero $t$ the fixed-volume family with normal velocity $u(z)=\cos(q\cdot z)$ satisfies
   $$
   P_{\alpha,L}(E_t)=P_{\alpha,L}(C_R)+\frac{L^k t^2}{2}\bigl(F(|q|)-C_*\bigr)+o(t^2)<P_{\alpha,L}(C_R).
   \tag{4.2}
   $$
   In particular $C_R$ is not a local minimizer of the volume-constrained fractional perimeter (per period) among smooth axisymmetric sets. Since $\rho_*>0$ is finite, this happens for every fixed $(m,k,\alpha,R)$ once the axial period $L$ is sufficiently large; for a cubic lattice the critical period is $L_*=2\pi/\rho_*$.

4. *(Axisymmetric stability.)* If every nonzero $q\in\Lambda_L$ satisfies $|q|>\rho_*$ (for a cubic lattice this is $L<L_*$), then
   $$
   Q_R[u]>0\qquad\text{for every nonconstant real }u\in C^\infty(T_L)\text{ with }\int u=0 .
   \tag{4.3}
   $$
   If $|q|=\rho_*$ occurs, the corresponding mode is a neutral direction and (4.3) holds on the orthogonal complement.

**Proof.** Item 1 is (3.4)–(3.5). Item 2 is the monotonicity theorem of Lemma 3.2 together with (3.20)–(3.21). Item 3: for $u(z)=\cos(q\cdot z)$ one has $\widehat u_{\pm q}=\frac12$, all other coefficients vanish, so $(4.1)$ gives $Q_R[u]=\frac{L^k}{2}\cdot2(F(|q|)-C_*)=L^k(F(|q|)-C_*)$; if negative, Taylor's formula $P_{\alpha,L}(E_t)=P_{\alpha,L}(C_R)+\tfrac{t^2}{2}Q_R[u]+o(t^2)$ gives (4.2). The construction of an exactly volume-preserving family and the second-order expansion of $R_t$ are elementary: defining
$R_t(z):=(R^m+(R+tu(z))^m-\fint_{T_L}(R+tu)^m)^{1/m}$ gives $\int_{T_L}R_t^m=L^kR^m$ and $R_t=R+tu+t^2c+O(t^3)$ with constant $c$ satisfying (2.6) (the $z$-dependent second-order terms cancel in the expansion). Item 4 is immediate from (4.1) since $\widehat u_q\ne0$ for at least one $q\ne0$ whenever $u$ is nonconstant, and the sum is finite or convergent absolutely because $F(\rho)/\rho^{1+\alpha}\to c_*>0$ while smooth periodic $\widehat u_q$ decays faster than any power of $|q|$. $\square$

**Remark 4.2 (numerical values, corroboration only).** For $m=2$, $\alpha=\tfrac12$ one finds $\varrho_*\approx1.0765218$. For $m=2$, $\alpha=0.3,0.8$: $\varrho_*\approx1.09682,1.03581$; for $m=3,\alpha=\tfrac12$: $\varrho_*\approx1.45296$; for $m=4,\alpha=\tfrac12$: $\varrho_*\approx1.75592$. In the limit $\alpha\uparrow1$ these approach the classical Rayleigh--Plateau values $\sqrt{m-1}$ ($1,1.41421,1.73205$), a consistency check only; no theorem about the limit is claimed. On the cubic torus with $L>2\pi/\rho_*$ the first axial mode is unstable; for $m=2,k=1,\alpha=\tfrac12,R=1$, the critical period is $L_*=2\pi/1.0765218\approx5.83656$.

---

## 5. Scope, limitations and relation to prior work

* The theorem is a **second-variation** statement. It proves genuine linear instability (and hence failure of local minimality) for long tori, and strict axisymmetric stability for short tori, but does not assert a nonlinear instability theorem or existence of global minimizers. Global fractional isoperimetry on curved spaces (Part IV, open point 1) remains untouched.
* Only **axisymmetric** perturbations ($u$ independent of the angular variable on $\mathbb S^{m-1}$) are treated. This suffices for instability because an unstable perturbation inside the axisymmetric class already disproves local minimality. The full non-axisymmetric spectrum is not computed.
* For $m=1$ the cylinder is a flat slab; the archived slab formulas already give the exact curvature. The new phenomenon proved here is for the genuinely curved cylinders $m\ge2$, which were explicitly excluded from the earlier periodic half-slab report.
* No claim of priority in the literature is made.

---

## 6. Computational verification

`verify.py` performs deterministic checks (with output in `verify_output.txt`, ending in `ALL CHECKS PASSED`):

1. Checks the closed form (3.12) for $C_*$ against direct one-dimensional quadrature of $\int_{\mathbb R^k}C_0(h)\,dh$ for $m=2$ and several $(k,\alpha,R)$.
2. Checks the small-$|h|$ asymptotic constant $b_*$ in (3.13) against direct angular quadrature.
3. Checks $F(\rho)/(\rho^{1+\alpha})$ against the explicit constant (3.17) for large $\rho$, and strict monotonicity of $F$ on sample points.
4. Checks the universal equation (3.22), its independence of $k$ and the scaling $R\rho_*(R)=\varrho_*(m,\alpha)$, and locates the threshold $\varrho_*$ by bisection for several $(m,\alpha)$.
5. Checks the exact consistency identity between the Dávila curvature term and the archived exact cylinder second derivative along uniform dilation:
   $-2C_*+H_{\rm cyl}(R)\,(m-1)\omega_{m-1}R^{m-2}=P_{\rm cyl}''(R)$ for several $(m,k,\alpha,R)$.
6. Checks the real-space boundary-integral identity for the cosine mode against the Fourier symbol $F(|q|)-C_*$, and checks that the first mode of a long cubic period gives a negative symbol while a short-period mode gives a positive symbol.

Numerics corroborate, and are not used in, the proofs above.
