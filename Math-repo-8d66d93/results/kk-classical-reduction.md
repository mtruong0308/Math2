# Classical Kaluza–Klein reduction: exact action, spectrum, duality, and one-loop sums

**Member m5, swarm smxut12bf, direction d5.**
Files of this directory: `REPORT.md`, `kk_classical.py` (exact jet certificates, arithmetic in $\mathbb Q$),
`kk_spectrum.py` (numerical certificates, mpmath), `kk_classical_output.txt`, `kk_spectrum_output.txt` (verbatim outputs).
The existing notes `results/kk-sum.md`, `results/kk-primes.md`, `results/kk-rh.md`, `results/kk-modular.md`,
`results/kk-lorentz.md`, `results/kk-6d-2time.md`, `results/kk-simul.md`, `results/kk-lit-review.md` are cited
where they are used; nothing in `results/` is modified.

**Conventions.** $D=d+n$; coordinates $x^\mu$ ($\mu=0,\dots,d-1$) on $M_d$ and $y^a\sim y^a+L_a$ on $T^n$, $V_n=\prod_a L_a$.
Curvature: $R^\rho{}_{\sigma\mu\nu}=\partial_\mu\Gamma^\rho_{\nu\sigma}-\partial_\nu\Gamma^\rho_{\mu\sigma}
+\Gamma^\rho_{\mu\lambda}\Gamma^\lambda_{\nu\sigma}-\Gamma^\rho_{\nu\lambda}\Gamma^\lambda_{\mu\sigma}$,
$R_{\sigma\nu}=R^\rho{}_{\sigma\rho\nu}$, $R=g^{\sigma\nu}R_{\sigma\nu}$;
$\Box f=g^{\mu\nu}\nabla_\mu\partial_\nu f$, $(\partial f)^2=g^{\mu\nu}\partial_\mu f\partial_\nu f$.
The Einstein–Hilbert action is $S=\frac{1}{16\pi G_D}\int d^Dx\sqrt{|\hat g|}\,\hat R$ (mostly-plus signature $(-,+,\dots,+)$
when a signature is needed; the curvature identities are algebraic and hold in either signature).
The Kaluza–Klein ansatz is
$$\hat g = g_{\mu\nu}(x)\,dx^\mu dx^\nu+\gamma_{ab}(x)\,\theta^a\theta^b,\qquad
\theta^a=dy^a+A^a_\mu(x)dx^\mu,$$
with $\gamma_{ab}=e^{2\sigma}\bar\gamma_{ab}$, $\det\bar\gamma=1$, and
$$\phi:=\tfrac12\ln\det\gamma=n\sigma .$$
The field strengths are $F^a_{\mu\nu}=\partial_\mu A^a_\nu-\partial_\nu A^a_\mu$. For a single internal direction
($n=1$) we write $\gamma_{zz}=\epsilon\,e^{2\sigma}$ with $\epsilon=+1$ (spacelike circle) or $\epsilon=-1$
(timelike circle); for $n\ge2$ with a definite internal signature, $\gamma_{ab}=\epsilon\,e^{2\sigma}\bar\gamma_{ab}$
with the same $\epsilon$.

**Novelty ledger (summary).**

| item | status |
|---|---|
| exact n=1,2,3 Ricci identities incl. the timelike sign, exact jet certificates | proved + exact certificate (new in this form) |
| general-$n$ reduced action and Einstein-frame exponents $a=\sqrt{2(D-2)/(n(d-2))}$ | proved (standard reduction, self-contained) |
| timelike circle: ghost vector + tachyon tower + Wick rotation | proved + certificate (action-level complement to `kk-lorentz.md`) |
| charge quantisation, tower mass, gauge coupling $g_4^2=16\pi G_4/R^2$ | proved (standard, conventions fixed) |
| Casimir and thermal coefficients $C_D=-\Gamma(D/2)\zeta(D)/\pi^{D/2}$ | proved, independent numerical certificate |
| KK tower partition function $=e^{-\beta/12R}/\eta(i\beta/2\pi R)^2$ and modular transform | proved + 100-digit certificate (independently derived in direction d4, `.ultramath/smxut12bf/m2/REPORT.md` R6.1) |
| T-duality with winding, $SL(2,\mathbb Z)$ torus moduli and spectrum | proved + certificate |
| prime spectral zeta $Z_p(s)=2R^{2s}P(2s)$; no Casimir value; natural boundary | proved/standard + certificate |
| prime heat trace $\Theta_p(t)\sim\frac{2\sqrt\pi}{\sqrt t\,L}\sum_{k\ge0}\frac{(-1)^k\Gamma^{(k)}(1/2)}{L^k}$ | leading terms proved via PNT; certificate of trend |
| winding-prime contrast $2P(D)/L^D$ | proved + certificate (matches `kk-primes.md`) |

---

## 1. The Ricci scalar decomposition and the reduced action

### Lemma 1.1 (n=1 identity) [proof + exact certificate]
Let $\hat g=g_{\mu\nu}dx^\mu dx^\nu+\epsilon\,e^{2\sigma}(dz+A_\mu dx^\mu)^2$ with $g,\sigma,A$ independent of $z$.
Then
$$\boxed{\ \hat R=R[g]-2\Box_g\sigma-2(\partial\sigma)_g^2-\frac{\epsilon}{4}e^{2\sigma}F_{\mu\nu}F^{\mu\nu}\ } \tag{1.1}$$
where $F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu$.

**Proof.** (i) $A=0$. With $\hat g=g+e^{2\sigma}dz^2$ the only nonzero Christoffel symbols (in coordinates in which
$\partial_\mu g_{\nu\rho}=0$ at the point, which is enough for an invariant identity) are
$\hat\Gamma^\rho_{\mu\nu}=\Gamma^\rho_{\mu\nu}$,
$\hat\Gamma^\rho_{zz}=-e^{2\sigma}\partial^\rho\sigma$,
$\hat\Gamma^z_{\mu z}=\partial_\mu\sigma$.
Direct substitution into $R_{bd}=\partial_a\Gamma^a_{bd}-\partial_d\Gamma^a_{ab}
+\Gamma^a_{ae}\Gamma^e_{bd}-\Gamma^a_{de}\Gamma^e_{ba}$ gives
$$\hat R_{\mu\nu}=R_{\mu\nu}-\nabla_\mu\partial_\nu\sigma-\partial_\mu\sigma\partial_\nu\sigma,\qquad
\hat R_{zz}=-e^{2\sigma}\big(\Box\sigma+(\partial\sigma)^2\big),$$
hence $\hat R=R-2\Box\sigma-2(\partial\sigma)^2$.
(ii) Pure gauge part: at constant $\sigma$ the rescaling $z'=e^{\sigma}z$, $A'=e^{\sigma}A$ (a diffeomorphism)
reduces the metric to the $\sigma=0$ case and multiplies $F^2$ by $e^{2\sigma}$; for flat $g$ and $\sigma=0$
a direct expansion to second order in $A$ gives $\hat R=-\frac14 F_{\mu\nu}F^{\mu\nu}$.
(iii) Completeness: the difference between both sides of (1.1) is a scalar invariant, gauge invariant and at most
quadratic in first derivatives and linear in second derivatives of the fields. The only gauge-invariant scalars of
that order are $R[g]$, $\Box\sigma$, $(\partial\sigma)^2$ and $F_{\mu\nu}F^{\mu\nu}$ times functions of $\sigma$
(any contraction of $F_{\mu\nu}$ with $\partial\sigma$ needs three derivatives and cannot occur).
Step (i) fixes the coefficients of the first three to $1,-2,-2$; step (ii) fixes the coefficient of $F^2$ at
$\sigma=0$ to $-\epsilon/4$; the rescaling $z'=\lambda z$, $A'=\lambda A$ (a diffeomorphism) leaves
$e^{2\sigma}F^2$ invariant while multiplying $e^{2\sigma}$ by $\lambda^{-2}$ and $F^2$ by $\lambda^{2}$, so the
coefficient of $F^2$ is $-\frac{\epsilon}{4}e^{2\sigma}$ for all $\sigma$. $\square$

*Exact certificate (`kk_classical.py`, section [1]):* the residual of (1.1) is computed in exact rational
arithmetic at generic degree-2 jets for $d=2,3,4$ and $\epsilon=\pm1$, three seeds each:
`residuals [0, 0, 0]` in all six cases (`kk_classical_output.txt`).

### Theorem 1.2 (general-$n$ identity) [proof sketch + exact certificate]
For $\hat g=g_{\mu\nu}dx^\mu dx^\nu+\gamma_{ab}\theta^a\theta^b$, $\gamma=e^{2\sigma}\bar\gamma$, $\det\bar\gamma=1$,
$$\boxed{\ \hat R=R[g]-2n\,\Box_g\sigma-n(n+1)(\partial\sigma)_g^2
-\frac14\mathrm{Tr}\!\big(\bar\gamma^{-1}\partial_\mu\bar\gamma\,
\bar\gamma^{-1}\partial^\mu\bar\gamma\big)
-\frac{\epsilon}{4}e^{2\sigma}\bar\gamma_{ab}F^a_{\mu\nu}F^{b\mu\nu}\ } \tag{1.2}$$
with the trace and contractions taken with $g$ and with $\bar\gamma$ in the internal indices.

**Proof sketch.** (i) For constant $\bar\gamma$ and $A=0$, $\hat g$ is a warped product with flat $n$-torus fiber;
the standard warped-product formula (proved by the same Christoffel computation as in Lemma 1.1) is
$\hat R=R[g]-2n\Box\sigma-n(n+1)(\partial\sigma)^2$ (the coefficient of $(\partial\sigma)^2$ is $-n(n+1)$:
the metric $dt^2+e^{2t}\delta_{ab}dy^ady^b$ is $\mathbb H^{n+1}$ with $R=-n(n+1)$).
(ii) Varying $\bar\gamma$: the only new two-derivative invariant is $\mathrm{Tr}(\bar\gamma^{-1}\partial\bar\gamma)^2$;
its coefficient is $-1/4$ (fixed by the $n=2$ computation below and by the $n=1$ case, where $\bar\gamma=1$).
(iii) Gauge part: at constant $\gamma$ and flat $g$, the quadratic expansion gives $-\frac14\gamma_{ab}F^a_{\mu\nu}F^{b\mu\nu}$;
the constant rescaling $y^a\to\lambda y^a$ (a diffeomorphism) multiplies $\gamma$ by $\lambda^2$ and $A$ by
$\lambda^{-1}$, leaving $\gamma_{ab}F^aF^b$ invariant, so the $\sigma$-dependence is exactly $e^{2\sigma}$
(for $\gamma=e^{2\sigma}\bar\gamma$) and the sign is $\epsilon$. (iv) Derivative counting and gauge invariance exclude all
other terms. $\square$

*Exact certificate (`kk_classical.py`, sections [2], [2b]):* residual of (1.2) at generic degree-2 jets,
exact rational arithmetic:
- $n=2$, $d=2,4$, $\epsilon=\pm1$: residuals `[0,0,0]` (three seeds each);
- $n=3$, $d=2,3$, $\epsilon=\pm1$: residuals `[0,0,0]`;
- $n=1$: section [1] (all $d=2,3,4$).
Here $\bar\gamma(0)=I$ (or the $n=3$ Cholesky parametrisation $LDL^T$ with $d_1d_2d_3=1$), $\sigma(0)=0$,
$A(0)=0$; a nonzero polynomial identity of degree $\le2$ in the jets would vanish at a random rational point
with probability at most $2/|S|$ (Schwartz–Zippel), and all evaluations are exact zeros.

### Corollary 1.3 (integrated reduced action) [proof]
With $\sqrt{|\hat g|}=\sqrt{|g|}\,e^{\phi}$, $\phi=n\sigma=\frac12\ln\det\gamma$, integrating (1.2) over $T^n$
and by parts,
$$\boxed{\ \int d^Dx\sqrt{|\hat g|}\,\hat R
=V_n\int d^dx\sqrt{|g|}\,e^{\phi}\Big[
R[g]+\frac{n-1}{n}(\partial\phi)^2
-\frac14\mathrm{Tr}\!\big(\bar\gamma^{-1}\partial\bar\gamma\big)^2
-\frac{\epsilon}{4}e^{2\phi/n}\bar\gamma_{ab}F^a_{\mu\nu}F^{b\mu\nu}
\Big]+\text{total derivative}.\ } \tag{1.3}$$
**Proof.** Multiply (1.2) by $e^{n\sigma}$ and use
$\int\sqrt{|g|}e^{n\sigma}\Box\sigma=-\int\sqrt{|g|}\,e^{n\sigma}(\partial\sigma\cdot\partial\phi)
=-n\int\sqrt{|g|}e^{n\sigma}(\partial\sigma)^2$.
The coefficient of $(\partial\sigma)^2$ becomes $2n^2-n(n+1)=n(n-1)$, i.e. $\frac{n-1}{n}(\partial\phi)^2$;
$\mathrm{Tr}(\bar\gamma^{-1}\partial\bar\gamma)^2$ and $e^{2\sigma}\bar\gamma_{ab}F^aF^b=e^{2\phi/n}\dots$
are unchanged. $\square$

### Theorem 1.4 (Weyl rescaling to the Einstein frame) [proof + exact certificate]
Let $\tilde g_{\mu\nu}=e^{2\phi/(d-2)}g_{\mu\nu}$ (i.e. $g_{\mu\nu}=e^{-2\phi/(d-2)}\tilde g_{\mu\nu}$, $d\ge3$).
Then the action (1.3) becomes
$$\boxed{\ S=\frac{V_n}{16\pi G_D}\int d^dx\sqrt{|\tilde g|}\Big[
\tilde R-\frac{D-2}{n(d-2)}(\tilde\partial\phi)^2
-\frac14\mathrm{Tr}\!\big(\bar\gamma^{-1}\tilde\partial\bar\gamma\big)^2
-\frac{\epsilon}{4}e^{\frac{2(D-2)}{n(d-2)}\phi}\bar\gamma_{ab}\tilde F^a_{\mu\nu}\tilde F^{b\mu\nu}
\Big]\ } \tag{1.4}$$
(up to boundary terms). With the canonically normalised dilaton
$$\phi_c:=\sqrt{\frac{2(D-2)}{n(d-2)}}\ \phi,\qquad\text{(1.4) reads}\qquad
\tilde R-\tfrac12(\tilde\partial\phi_c)^2-\tfrac14\mathrm{Tr}(\bar\gamma^{-1}\tilde\partial\bar\gamma)^2
-\tfrac{\epsilon}{4}e^{a\phi_c}\bar\gamma_{ab}\tilde F^a\!\cdot\!\tilde F^b,$$
$$a=\sqrt{\frac{2(D-2)}{n(d-2)}}\qquad(d=4:\ a=\sqrt{(n+2)/n}\,). \tag{1.5}$$

**Proof.** Use the Weyl identity in $d$ dimensions,
$R[e^{2\omega}\tilde g]=e^{-2\omega}[\tilde R-2(d-1)\tilde\Box\omega-(d-1)(d-2)(\tilde\partial\omega)^2]$,
with $\omega=-\phi/(d-2)$ (certificate below), the relation
$\sqrt{|g|}e^{\phi}=\sqrt{|\tilde g|}\,e^{d\omega+\phi}=\sqrt{|\tilde g|}\,e^{-2\phi/(d-2)}$,
and $g^{\mu\rho}g^{\nu\sigma}=e^{4\phi/(d-2)}\tilde g^{\mu\rho}\tilde g^{\nu\sigma}$.
The Einstein–Hilbert term gives
$\tilde R-\frac{d-1}{d-2}(\tilde\partial\phi)^2$ (the $\tilde\Box\omega$ term is a total derivative);
the Jordan-frame $(\partial\phi)^2$ term is multiplied by
$e^{d\omega+\phi-2\omega}=e^{(d-2)\omega+\phi}=1$;
the trace term is multiplied by $e^{d\omega+\phi-2\omega}=1$;
the gauge term is multiplied by
$e^{d\omega+\phi+4\phi/(d-2)}e^{2\phi/n}=e^{2\phi/(d-2)+2\phi/n}$.
The total dilaton coefficient is
$-\frac{d-1}{d-2}+\frac{n-1}{n}=-\frac{D-2}{n(d-2)}$. $\square$

*Exact certificate (`kk_classical.py`, section [3]):* the Weyl identity is checked in exact rational arithmetic at
generic jets in $d=2,3,4$ (three seeds each), residuals `[0,0,0]`. Section [4] prints the coefficients
$-\frac{D-2}{n(d-2)}$ and $a^2=\frac{2(D-2)}{n(d-2)}$ for $(d,n)=(4,1),(4,2),(4,6),(5,1),(3,1)$:
$-\frac32,\ a^2=3$; $-1,\ a^2=2$; $-\frac23,\ a^2=\frac43$; $-\frac43,\ a^2=\frac83$; $-2,\ a^2=4$.

### Corollary 1.5 (4D Einstein–Maxwell–dilaton and general $D\to4$) [proof]
For $d=4$, (1.4) is
$$S=\frac{1}{16\pi G_4}\int d^4x\sqrt{|\tilde g|}\Big[\tilde R-\frac12(\partial\phi_c)^2-\frac14 e^{a\phi_c}\tilde F^2\Big]$$
for $n=1$, with $a=\sqrt3$, $\phi_c=\sqrt3\,\sigma$, $G_4=G_5/(2\pi R)$ (here $L=2\pi R$ is the circle
circumference in the $g$-frame at $\sigma=0$). For $n=2$, $a=\sqrt2$ and there are two gauge fields
$\tilde F^a$ with kinetic matrix $\bar\gamma_{ab}$; the scalar $\phi_c$ has $a^2=2$, and the two moduli
of $\bar\gamma\in SL(2,\mathbb R)/SO(2)$ have the positive-definite $\sigma$-model metric
$\frac14\mathrm{Tr}(\bar\gamma^{-1}d\bar\gamma)^2$. In general $D=4+n$ with $V_n=\prod_a L_a$, $G_4=G_D/V_n$ and the gauge coupling of each $U(1)$ is
fixed by (1.4) with the exponent (1.5).

**Positivity remark.** For positive-definite internal metric ($\epsilon=+1$), all kinetic terms in (1.4) have the
healthy sign: the dilaton term is $-\frac{D-2}{n(d-2)}(\partial\phi)^2$ with a positive coefficient, the moduli
metric $\frac14\mathrm{Tr}(\bar\gamma^{-1}d\bar\gamma)^2$ is positive definite on $SL(n,\mathbb R)/SO(n)$, and
the gauge kinetic matrix $\bar\gamma_{ab}$ is positive definite. No ghosts arise from a spacelike torus reduction.

---

## 2. Charge quantisation, tower mass, and the BPS relation

Take $d=4$, $n=1$ and work at the background $\sigma=\sigma_0$ with $e^{\sigma_0}=R$; the metric is
$$ds_5^2=g_{\mu\nu}dx^\mu dx^\nu+R^2(d\theta+A_\mu dx^\mu)^2,\qquad \theta\sim\theta+2\pi, \tag{2.1}$$
with $R$ the physical radius in the $g$-frame (so $e^{2\sigma}=R^2$ in the conventions of §1, with
$\theta$ the angular coordinate). For a fluctuating modulus $R(x)=R e^{\delta\sigma(x)}$ one expands (1.3)
around the background; the tower formula below is the constant-background statement.

### Proposition 2.1 (mode expansion and charge quantisation) [proof]
Expand a 5D field as $\Phi(x,\theta)=\sum_{k\in\mathbb Z}\Phi_k(x)e^{ik\theta}$. The KK gauge field
$A_\mu$ enters through the gauge-covariant derivative
$$D_\mu=\partial_\mu-ikA_\mu\qquad(k\in\mathbb Z), \tag{2.2}$$
so the KK charge is quantised: $q_k=k\in\mathbb Z$ (equivalently the 5D momentum is $p_\theta=k$).
The reduced 4D Maxwell action obtained from (1.3) with $e^{2\sigma}=R^2$ is
$$S_{\rm red}=\frac{1}{16\pi G_4}\int d^4x\sqrt{|g|}\Big[R[g]-\frac{R^2}{4}F_{\mu\nu}F^{\mu\nu}+\cdots\Big],
\qquad G_4=\frac{G_5}{2\pi R}, \tag{2.3}$$
hence the gauge coupling is
$$\boxed{\ g_4^2=\frac{16\pi G_4}{R^2}\ } \tag{2.4}$$
in the normalisation $S\supset-\frac{1}{4g_4^2}\int\sqrt{|g|}F^2$ (equivalently $\frac{R^2}{64\pi G_4}=\frac{1}{4g_4^2}$).

**Proof.** In (2.1), $\partial_\theta\Phi=ik\Phi$ and $A_\mu\partial_\theta\Phi=ikA_\mu\Phi$, so the
$y$-momentum is shifted to $p_\mu-kA_\mu$. The reduced Maxwell term follows from (1.3) with
$\sqrt{|\hat g|}=R\sqrt{|g|}$ and $\int_0^{2\pi}d\theta=2\pi$: the coefficient is
$\frac{2\pi R}{16\pi G_5}\frac{R^2}{4}=\frac{R^2}{64\pi G_4}$. $\square$

### Proposition 2.2 (tower mass formula) [proof]
At $A=0$ and $e^{2\sigma}=R^2$, a 5D mode $e^{ik\theta}$ satisfies
$\hat\Box\Phi=g^{\mu\nu}\partial_\mu\partial_\nu\Phi+R^{-2}\partial_\theta^2\Phi=(\Box_g-k^2/R^2)\Phi=0$;
for a 5D field of mass $m_0$,
$$\boxed{\ m_k^{(g)2}=m_0^2+\frac{k^2}{R^2},\qquad k\in\mathbb Z.\ } \tag{2.5}$$
In the Einstein frame $\tilde g_{\mu\nu}=e^{2\phi/(d-2)}g_{\mu\nu}=e^{\sigma}g_{\mu\nu}=R\,g_{\mu\nu}$
(for $d=4,n=1$), so the Einstein-frame radius is $R_E=e^{\sigma_0/2}R=R^{3/2}$ and
$$\boxed{\ m_k^{(E)}=\frac{|k|}{R_E}=\frac{|k|}{R^{3/2}},\qquad R_E=e^{\sigma_0/2}R.\ } \tag{2.5b}$$
Equivalently, if the Einstein-frame radius is used as the unit, $m_k=|k|/R_E$. With a background shift
$\delta\sigma_0$ relative to $e^{\sigma_0}=R$, $R\to R e^{\delta\sigma_0}$ and
$m_k^{(g)}=|k|e^{-\delta\sigma_0}/R$, $m_k^{(E)}=|k|e^{-3\delta\sigma_0/2}/R^{3/2}$.

**Proof.** In mostly-plus signature $\Box_g=-\partial_t^2+\nabla^2$, so
$(\Box_g-k^2/R^2)\Phi=0$ gives $\omega^2=\vec p^2+k^2/R^2$; with a 5D mass term $m_0^2$ the same computation
gives (2.5). For the Einstein frame, $g^{\mu\nu}=e^{-2\phi/(d-2)}\tilde g^{\mu\nu}=e^{-\sigma}\tilde g^{\mu\nu}$,
so $\tilde g^{\mu\nu}p_\mu p_\nu=e^{\sigma}g^{\mu\nu}p_\mu p_\nu$, i.e. $m^{(E)}=e^{-\sigma_0/2}m^{(g)}$;
with $e^{\sigma_0}=R$ this gives $m_k^{(E)}=|k|/R^{3/2}$. $\square$

### Proposition 2.3 (BPS / null bound) [proof]
The 5D mass-shell relation for a 5D massless mode with momentum $p_\theta=k$ is
$E_5^2=\vec p_4^{\,2}+p_\theta^2/R^2$; the 4D mass is $m_k=|p_\theta|/R=|k|/R$, hence
$$\boxed{\ m_k=\frac{|q_k|}{R}\ } \tag{2.6}$$
with $q_k=k$. The KK tower saturates the 5D null bound $E_5\ge|p_\theta|/R$; (2.6) is the statement that the
4D mass equals the KK charge in units $1/R$. In the Einstein frame one has $m_k^{(E)}=|k|/R_E$ with
$R_E=e^{\sigma_0/2}R=R^{3/2}$ (Proposition 2.2), so the same relation holds with the Einstein-frame radius.

**Proof.** The 5D mass-shell identity at $m_0=0$ is $E_5^2-\vec p_4^{\,2}=p_\theta^2/R^2=m_k^2$; the
identification $q_k=k$ is (2.2). $\square$

*Remark (4D extremality).* In the 4D Einstein–Maxwell–dilaton theory (Corollary 1.5, $a=\sqrt3$), the
dilaton black holes of Gibbons–Maeda are the 4D description of the 5D KK black hole/black string, and the
extremality bound is saturated by (2.6); we do not re-derive the Gibbons–Maeda solution here (standard,
marked as such).

---

## 3. One-loop sums on the circle and torus

### Proposition 3.1 (Poisson identity; re-derivation of `kk-sum.md` eq. (2)) [proof]
For $s>0$, $n\ge1$ and $L_1,\dots,L_n>0$,
$$\boxed{\ \sum_{k\in\mathbb Z^n}e^{-s\sum_a(2\pi k_a/L_a)^2}
=\frac{V_n}{(4\pi s)^{n/2}}\sum_{w\in\mathbb Z^n}e^{-\sum_a w_a^2L_a^2/(4s)}.\ } \tag{3.1}$$
**Proof.** Poisson summation applied to the Gaussian $g(x)=\exp(-s\sum_a(2\pi x_a/L_a)^2)$; its Fourier
transform is $\hat g(w)=\prod_a\frac{L_a}{2\sqrt{\pi s}}e^{-w_a^2L_a^2/(4s)}$. $\square$

*Certificate:* `kk_spectrum.py` section (D) checks (3.1) for $n=1$ and $n=2$ at three values of $s$; relative
errors are `0.0` or `1.4e-101` (the sums are truncated at $|k|,|w|\le80$).

### Theorem 3.2 (massless Casimir energy on $\mathbb R^{1,D-2}\times S^1_L$) [proof + certificate]
For a real massless scalar on $\mathbb R^{1,D-2}\times S^1_L$ (one compact spatial circle of circumference $L$,
$D-2$ non-compact spatial directions of volume $V_{D-2}$), the zeta-regularised Casimir energy is
$$\boxed{\ \frac{E_{\rm Cas}}{V_{D-2}}=C_D\,L^{-(D-1)},\qquad
C_D=-\frac{\Gamma(D/2)\,\zeta(D)}{\pi^{D/2}}.\ } \tag{3.2}$$
Numbers: $C_2=-\frac{\pi}{6}=-0.523598775598298873077\ldots$,
$C_4=-\frac{\pi^2}{90}=-0.109662271123215095765\ldots$,
$C_6=-\frac{2\pi^3}{945}=-0.065621749587936127356\ldots$,
$C_8=-0.061847041926350753801\ldots$

**Proof.** The one-loop effective action is
$\Gamma=-\frac12\int_0^\infty\frac{ds}{s}V_{D-1}(4\pi s)^{-(D-1)/2}\sum_{k\in\mathbb Z}e^{-s(2\pi k/L)^2}$
(where $V_{D-1}$ includes the Euclidean time extent $T$). By (3.1) with $n=1$,
$\sum_k e^{-s(2\pi k/L)^2}=\frac{L}{(4\pi s)^{1/2}}\sum_w e^{-w^2L^2/(4s)}$.
The $w=0$ term is the non-compact vacuum energy; for $w\ne0$ integrate term by term,
$$\int_0^\infty\frac{ds}{s}\,s^{-D/2}e^{-w^2L^2/(4s)}
=\Gamma(D/2)\left(\frac{4}{w^2L^2}\right)^{D/2},$$
so that, with $\sqrt{|\hat g|}$ and $\int d^Dx$ over the torus separated as usual,
$$\Gamma=-\frac12V_{D-1}L(4\pi)^{-D/2}\Gamma(D/2)2^D\sum_{w\ne0}|wL|^{-D}
=-\frac12V_{D-1}\pi^{-D/2}\Gamma(D/2)\sum_{w\ne0}|wL|^{-D}
=-V_{D-1}\pi^{-D/2}\Gamma(D/2)\zeta(D)L^{-D},$$
which is `kk-sum.md` eq. (5). Dividing by the time extent $T$ (with $V_{D-1}=T V_{D-2}$) gives (3.2). $\square$

*Independent check (`kk_spectrum.py`, section (A)):* $\zeta(-1),\zeta(-3),\zeta(-5)$ are extracted from
$\sum_{n\ge1}n^ke^{-\varepsilon n}-\Gamma(k+1)\varepsilon^{-k-1}$ with Richardson extrapolation in
exact-regime arithmetic; agreement with $\zeta(-k)$ is $9.0\times10^{-32}$, $1.6\times10^{-31}$,
$4.6\times10^{-31}$. In 2D, the direct zeta-regularised mode sum
$\frac{2\pi}{L}\zeta(-1)=-\frac{\pi}{6L}$ agrees with $C_2/L$ to all printed digits.

### Theorem 3.3 (thermal circle, Stefan–Boltzmann, thermal/spatial symmetry) [proof + certificate]
For a real massless scalar on $\mathbb R^{D-1}\times S^1_\beta$ (Euclidean time circle $\beta=1/T$),
$$\boxed{\ \frac{F}{V_{D-1}}=C_D\,T^D,\qquad
\frac{\log Z}{V_{D-1}}=\frac{\Gamma(D/2)\zeta(D)}{\pi^{D/2}}\,T^{D-1},\ } \tag{3.3}$$
and the one-loop effective action is symmetric in the two circle lengths:
$$\boxed{\ \beta\,F(\beta,L)=L\,F(L,\beta)\ } \tag{3.4}$$
for every $D$ and every mass (the Euclidean determinant depends on the multiset $\{L_a\}$ only; see
`kk-sum.md` §5(iii)). In particular $\beta F(\beta)=\beta\,C_D\beta^{-D}=C_D\beta^{-(D-1)}=E_{\rm Cas}(L=\beta)$.

**Proof.** (3.3) is (3.2) with $L\to\beta$ and $F=\Gamma/\beta$; (3.4) is the
permutation symmetry of (3.1) in the $L_a$'s. $\square$

*Certificate (`kk_spectrum.py`):* in 2D, $F/L=C_2\,T^2$ at $T=1$ equals $(2\pi)\zeta(-1)=-0.523598775598\ldots$;
in 4D the Epstein sum at $\beta=L=1$ equals $4\zeta(2)\mathrm{Cat}=6.0268120396919401235\ldots$, reproduced by
the theta integral $\int_0^\infty t(\theta_3(t)^2-1)dt$ to 25 digits (the direct box sum at $N=200$ gives
$6.02674809$, error $6.4\times10^{-5}$ consistent with the $N^{-3}$ tail).

### Proposition 3.4 (KK tower partition function, eta identity, modularity) [proof + certificate]
The partition function of the free KK momentum tower with masses $m_k=|k|/R$ ($k\in\mathbb Z$) is
(here the tower is treated as a $0+1$-dimensional gas of KK momentum states; the full 4D one-loop
determinant has in addition the $\mathbb R^3$ momentum integral)
$$\boxed{\ Z_{\rm tower}(\beta)=\prod_{k\in\mathbb Z}(1-e^{-\beta|k|/R})^{-1}
=\prod_{k\ge1}(1-e^{-\beta k/R})^{-2}
=\frac{e^{-\beta/(12R)}}{\eta\!\left(\frac{i\beta}{2\pi R}\right)^2}.\ } \tag{3.5}$$
The modular transformation $\eta(-1/\tau)=\sqrt{-i\tau}\,\eta(\tau)$ of the Dedekind eta gives the exact
high-temperature form
$$\boxed{\ Z_{\rm tower}(\beta)=\frac{\beta}{2\pi R}\,
e^{\frac{\pi^2R}{3\beta}-\frac{\beta}{12R}}\,
\prod_{k\ge1}\left(1-e^{-4\pi^2kR/\beta}\right)^{-2}.\ } \tag{3.6}$$
Consequently, as $\beta\to0$,
$$\log Z_{\rm tower}(\beta)=\frac{\pi^2R}{3\beta}-\frac{\beta}{12R}
+\log\frac{\beta}{2\pi R}+O\!\left(e^{-4\pi^2R/\beta}\right). \tag{3.7}$$

**Proof.** Write $q=e^{-\beta/R}=e^{2\pi i\tau}$ with $\tau=i\beta/(2\pi R)$; then
$\eta(\tau)=e^{\pi i\tau/12}\prod_{k\ge1}(1-q^k)=e^{-\beta/(24R)}\prod(1-q^k)$, giving (3.5).
Applying $\eta(-1/\tau)=\sqrt{-i\tau}\eta(\tau)$ with $\tau=i\beta/(2\pi R)$ gives
$\eta(\tau)=\sqrt{2\pi R/\beta}\,\eta(i2\pi R/\beta)$; substituting
$\eta(iy)=e^{-\pi y/12}\prod(1-e^{-2\pi yk})$ with $y=2\pi R/\beta$ gives (3.6), and expanding the log
gives (3.7). $\square$

*Certificate (`kk_spectrum.py`, section (C)):* (3.5) checked at $\beta/R=0.7,1.3,2.1$ (direct product to
$k=400$ vs eta) with relative differences $10^{-101}$–$10^{-100}$; the modular identity has residual
$<10^{-102}$; (3.6) checked at $\beta/R=0.3,0.5,0.8$ (direct product to $k=6000$ vs transformed product)
with relative differences $\le 2.7\times10^{-100}$; the remainder in (3.7) is $0$, $3.8\times10^{-86}$,
$1.4\times10^{-57}$ at $\beta/R=0.1,0.2,0.3$.

### Proposition 3.5 (T-duality with winding and $SL(2,\mathbb Z)$ on $T^2$) [proof + certificate]
(i) For the NS-NS string compactified on a circle of radius $R$ (standard T-duality setup), a state with
$k$ units of momentum and $w$ units of winding has 4D mass squared
$$\boxed{\ m^2_{k,w}=\frac{k^2}{R^2}+\frac{w^2R^2}{\alpha'^2},\qquad k,w\in\mathbb Z,\ } \tag{3.8}$$
invariant under the T-duality $R\to\alpha'/R$, $k\leftrightarrow w$.
(ii) For $n=2$ (a two-torus with metric $\gamma_{ab}$), $M\in SL(2,\mathbb Z)$ acts by
$\gamma\to M^T\gamma M$, $n\to M^Tn$ and leaves the KK mass $n^T\gamma^{-1}n$ invariant; the unimodular
moduli space is $SL(2,\mathbb Z)\backslash SL(2,\mathbb R)/SO(2)$, with modular parameter
$\tau=\tau_1+i\tau_2$ defined by
$\bar\gamma=\frac{1}{\tau_2}\begin{pmatrix}1&\tau_1\\ \tau_1&|\tau|^2\end{pmatrix}$ and metric
$$\boxed{\ \frac14\mathrm{Tr}\!\big(\bar\gamma^{-1}d\bar\gamma\big)^2
=\frac{d\tau_1^2+d\tau_2^2}{2\tau_2^2}.\ } \tag{3.9}$$

**Proof.** (i) The standard string mass formula on $S^1_R$ gives (3.8); the algebraic invariance under
$R\to\alpha'/R,\ k\leftrightarrow w$ is immediate. (ii) For $M\in SL(2,\mathbb Z)$,
$(M^T\gamma M)^{-1}=M^{-1}\gamma^{-1}M^{-T}$ and
$(M^Tn)^T(M^T\gamma M)^{-1}(M^Tn)=n^T\gamma^{-1}n$; a direct computation gives (3.9), and the
right-hand side of (3.9) is invariant under $\tau\mapsto(a\tau+b)/(c\tau+d)$ because
$|d\tau'|^2/\tau_2'^2=|d\tau|^2/\tau_2^2$. $\square$

*Certificate (`kk_spectrum.py`, section (C)):* (3.8) checked at four $(k,w)$ (differences $\le10^{-101}$);
the $SL(2,\mathbb Z)$ invariance checked for $M=\begin{pmatrix}1&1\\0&1\end{pmatrix}$,
$\begin{pmatrix}1&0\\1&1\end{pmatrix}$, $\begin{pmatrix}2&1\\1&1\end{pmatrix}$,
$\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ with spectrum residuals $\le2.8\times10^{-99}$;
(3.9) checked along three directions to 12 digits.

---

## 4. Lorentzian (timelike) circle and indefinite cases

### Proposition 4.1 (timelike circle: ghost vector, tachyon tower, Wick rotation) [proof + certificate]
For $\epsilon=-1$ (a compact timelike circle, metric $ds_D^2=g_{\mu\nu}dx^\mu dx^\nu
-e^{2\sigma}(dz+A_\mu dx^\mu)^2$), (1.1) gives
$$\hat R=R[g]-2\Box_g\sigma-2(\partial\sigma)^2+\frac14 e^{2\sigma}F_{\mu\nu}F^{\mu\nu}. \tag{4.1}$$
Hence in $d=4$ ($\phi=\sigma$):
$$\int d^5x\sqrt{|\hat g|}\hat R=2\pi R\!\int d^4x\sqrt{|g|}\,e^{\sigma}
\Big[R[g]+\frac14e^{2\sigma}F^2\Big]+\text{(total derivative)}, \tag{4.2}$$
and in the Einstein frame $\tilde g=e^{\sigma}g$,
$$\boxed{\ S=\frac{1}{16\pi G_4}\int d^4x\sqrt{|\tilde g|}
\Big[\tilde R-\frac32(\partial\sigma)^2+\frac14e^{3\sigma}\tilde F_{\mu\nu}\tilde F^{\mu\nu}\Big]\ } \tag{4.3}$$
(with $G_4=G_5/(2\pi R)$). In mostly-plus Lorentzian signature the $U(1)$ kinetic
term in (4.3) has the **wrong sign**: the KK vector is a ghost, and the tower mass squared is
$$\boxed{\ m_k^2=-\frac{k^2}{R^2}\qquad(k\ne0),\ } \tag{4.4}$$
so every non-zero KK level is tachyonic. The Euclidean continuation of the timelike circle is the thermal
circle: with $R=-i\beta$ the tower (4.4) becomes the Matsubara tower $m_k^2=k^2/\beta^2$, and (4.2) becomes
the Euclidean thermal KK action (after the standard continuation of the temporal component of $A_\mu$).

**Proof.** (4.1) is (1.1) with $\epsilon=-1$; (4.2) follows by multiplying by $e^\sigma$ and integrating
$-2e^\sigma\Box\sigma$ by parts; (4.3) is Theorem 1.4 with $\epsilon=-1$ and $d=4,n=1$.
For the tower, $\hat g^{zz}=-e^{-2\sigma}/R^2$, so $\hat\Box\Phi=(\Box_g-e^{-2\sigma}\partial_\theta^2/R^2)\Phi=0$;
on $e^{ik\theta}$ and $\sigma=0$ this is $(\Box_g+k^2/R^2)\Phi=0$, i.e. $m_k^2=-k^2/R^2$ in mostly-plus
signature. The Wick rotation statement is the analytic continuation $R=-i\beta$ of the mode equation and the
Euclidean action; the ghost sign of the Lorentzian $F^2$ term is the analytic continuation of the healthy
Euclidean sign. $\square$

*Certificate (`kk_classical.py`, sections [1],[2],[2b]):* the $\epsilon=-1$ identity (4.1) (and its $n=2,3$
analogues) is verified in exact arithmetic, residuals `[0,0,0]`.

*Relation to the existing notes.* The mode sums of the compact timelike circle (trigonometric sums,
light-cone poles, infinitely many tachyons, complex action) are derived in `results/kk-lorentz.md`; the
two-time $(-,-,+,+,+,+)$ case, its 2D indefinite mass lattice and the failure of convergence are in
`results/kk-6d-2time.md` and `results/kk-ctc.md`; the cone-restricted indefinite sums, their staircase
structure and the rapidity envelope are in `results/kk-simul.md` and `results/kk-lit-review.md`. The present
addendum is the action-level statement (4.1)–(4.3): the timelike reduction produces a ghost vector already in
the 4D effective action, so the instability is not an artefact of a summation order.

### Background 4.2 (indefinite sums; cited from existing notes, not re-proved here)
For the indefinite quadratic form $Q(n_0,n_4)=a^2n_4^2-b^2n_0^2$ of signature $(1,1)$ the unrestricted sum
$\sum' Q^{-s}$ diverges for every $s$ (rational ratio: exact null vectors; irrational ratio: unbounded
concentration of near-nulls); restricting to a strict subcone $n_4>k|n_0|$, $k>r=b/a$, makes it absolutely
convergent iff $\Re s>1$; its value depends on the wedge, with jump
$2\zeta(2s)/(p^2-r^2q^2)^s$ at each rational $k=p/q$, and grows as $S(k)=a_\eta\eta_{\max}+O(1)$ with
$\eta_{\max}=\operatorname{artanh}(r/k)$. These statements, the exact constants and the $r=\varphi$ case are
the content of `results/kk-simul.md`, `results/kk-6d-2time.md` and `results/kk-lit-review.md` and are not
re-derived here.

---

## 5. The prime-restricted KK tower

Let $P(s)=\sum_p p^{-s}$ be the prime zeta function ($\Re s>1$) with the Möbius/log representation
$$P(s)=\sum_{k\ge1}\frac{\mu(k)}{k}\log\zeta(ks)\qquad(\Re s>1),\qquad
\log\zeta(s)=\sum_{k\ge1}\frac{P(ks)}{k}. \tag{5.1}$$
The analytic structure (singularities at $s=1/k$ and $s=\rho/k$; natural boundary $\Re s=0$; the equivalences
PNT $\Leftrightarrow$ analytic on $\Re s=1$ except $s=1$, RH $\Leftrightarrow$ analytic on
$\frac12<\Re s<1$) is proved in `results/kk-rh.md`; we use it below and add the KK spectral-zeta statements.

### Proposition 5.1 (prime spectral zeta) [proof]
For the circle operator with mode numbers restricted to $|n|$ prime,
$$Z_p(s):=\sum_{\substack{n\in\mathbb Z\\ |n|\ \mathrm{prime}}}\left(\frac{n^2}{R^2}\right)^{-s}
=2R^{2s}P(2s),\qquad \Re s>\tfrac12, \tag{5.2}$$
absolutely convergent for $\Re s>\frac12$.

**Proof.** For even integrand, the sum over $n=\pm p$ is twice the sum over primes;
$(p^2/R^2)^{-s}=R^{2s}p^{-2s}$; absolute convergence for $2\Re s>1$. $\square$

*Certificate (`kk_spectrum.py`, section (B)):* at $s=1,\frac32,2$, $2P(2s)$ equals
$0.9044948400821309970\ldots$, $0.3495252785988870728\ldots$, $0.1539862795284936899\ldots$;
partial sums over $p\le2\cdot10^5$ agree to $8\times10^{-7}$ (s=1) and $2\times10^{-12}$ (s=1.5,2),
the residual being the tail.

### Theorem 5.2 (no zeta-regularised Casimir energy for the prime tower) [proof sketch + certificate]
The prime zeta $P(s)$ has a natural boundary at $\Re s=0$ (Estermann). Consequently $P(s)$ has no analytic
continuation to any negative real $s$. The zeta-regularised Casimir energy of the prime-restricted momentum
tower in $D$ dimensions would require $P(-(D-1))$ (in particular $P(-1)$ for $D=2$ and $P(-3)$ for $D=4$),
so it does not exist; likewise the mode sum with an exponential cutoff diverges as
$\sum_{p\le X}p\sim X^2/(2\log X)$ (and $\sum_{p\le X}p^{D-1}\sim X^D/(D\log X)$).

**Proof sketch.** (5.1) exhibits singularities of $P$ at $s=1/k$ (from the pole of $\zeta$ at $1$) and at
$s=\rho/k$ for every zero $\rho$ of $\zeta$. For any $t_0\in\mathbb R$, the scaled ordinates $\gamma/k$
of zeros $\rho=\beta+i\gamma$ are dense: the number of zeros with $|\gamma-k t_0|<\varepsilon k$ is
$\sim\frac{2\varepsilon k}{2\pi}\log(kt_0)\to\infty$ by Riemann–von Mangoldt; these are genuine logarithmic
singularities with $\Re(\rho/k)=\beta/k\to0^+$. Hence $P$ cannot be continued across any point of the
imaginary axis: a continuation across $it_0$ would make the singularities accumulate at an interior point.
(Estermann 1928; the same argument is in `results/kk-rh.md`.) The $D$-dimensional Casimir integral for the
momentum tower is, by dimensional regularisation,
$$\frac{E_p}{V_{D-2}}=\frac12\sum_p\int\frac{d^{D-2}k}{(2\pi)^{D-2}}\sqrt{k^2+\frac{p^2}{R^2}}
=\frac12\,\frac{\Gamma(-(D-1)/2)}{(4\pi)^{(D-2)/2}\Gamma(-1/2)}\sum_p\left(\frac pR\right)^{D-1},$$
so the analytic continuation needed is that of $\sum_p p^{D-1}=P(-(D-1))$. For $D=2$ this is
$\frac12R^{-1}\sum_p p\leftrightarrow \frac12R^{-1}P(-1)$; for $D=4$ it is proportional to $P(-3)$.
Since $-(D-1)<0$ lies beyond the natural boundary, no value exists. $\square$

*Certificate (`kk_spectrum.py`, section (B)):* partial sums of $\sum_p p$ at $X=10^3,10^4,10^5,10^6$ are
$76127,5736396,454396537,37550402023$ against $X^2/(2\log X)=72382.4,5428681.0,434294481.9,36191206825.3$
(ratios $1.052,1.057,1.046,1.038$, tending to $1$); the divergence is logarithmic in $X^2$, not a power.

### Theorem 5.3 (prime heat trace asymptotics) [proof of leading terms + certificate]
Let $\Theta_p(t)=2\sum_p e^{-tp^2}$ (the sum over $|n|$ prime of $e^{-tn^2}$). As $t\to0^+$, with
$L=\log(1/t)$,
$$\boxed{\ \Theta_p(t)=\frac{2\sqrt{\pi}}{\sqrt t\,L}\left(1+\frac{c_1}{L}+O\!\left(\frac{1}{L^2}\right)\right),
\qquad c_1=-\psi(\tfrac12)=\gamma+2\log2=1.9635100260214234794\ldots\ } \tag{5.3}$$
More generally, the Mellin representation
$$\Theta_p(t)=\frac{1}{2\pi i}\int_{(c)}\Gamma(s)t^{-s}\,2P(2s)\,ds\qquad (c>\tfrac12) \tag{5.4}$$
and the logarithmic branch point $2P(2s)=2\log\frac{1}{s-1/2}+(\text{analytic})$ at $s=\frac12$ give the
asymptotic series
$$\boxed{\ \Theta_p(t)\sim\frac{2}{\sqrt t}\sum_{k\ge0}\frac{(-1)^k\Gamma^{(k)}(\tfrac12)}{L^{k+1}}
=\frac{2\sqrt\pi}{\sqrt t\,L}\sum_{k\ge0}\frac{(-1)^k\Gamma^{(k)}(\tfrac12)}{\Gamma(\tfrac12)}\,\frac{1}{L^k}\ } \tag{5.5}$$
(so the relative coefficients are $1,\ 1.963510\ldots,\ 8.790\ldots,\ 53.47\ldots,\ 431.7\ldots,\dots$; the series is
divergent for fixed $L$, as usual for a Mellin asymptotic expansion). The coefficients
$(-1)^k\Gamma^{(k)}(1/2)/\Gamma(1/2)$ are printed by `kk_spectrum.py` (section (B)).

**Proof of the leading two terms.** By PNT with the de la Vallée Poussin error,
$\pi(x)=\mathrm{li}(x)+R(x)$, $R(x)=O(xe^{-c\sqrt{\log x}})$, and
$\mathrm{li}(x)=\frac{x}{\log x}+\frac{x}{\log^2x}+O(x/\log^3x)$. By partial summation
($\pi(2^-)=0$),
$$\Theta_p(t)=2\int_2^\infty 2tx\,e^{-tx^2}\pi(x)\,dx.$$
The contribution of $R$ is $O(t^{-1/2}e^{-c'\sqrt{\log(1/t)}})$ (exponentially small in $L$). For the main
term substitute $u=tx^2$ ($x=\sqrt{u/t}$, $\log x=\frac12(L+\log u)$):
$$2\int_2^\infty 2tx\,e^{-tx^2}\,\mathrm{li}(x)\,dx
=\frac{4}{\sqrt t}\int_0^\infty e^{-u}\frac{\sqrt u}{L+\log u}
\left(1+\frac{2}{L+\log u}+O\Big(\frac{1}{(L+\log u)^2}\Big)\right)du.$$
Expand $(L+\log u)^{-1}=L^{-1}(1-\frac{\log u}{L}+O(L^{-2}))$ and
$(L+\log u)^{-2}=L^{-2}(1+O(1/L))$; using
$\int_0^\infty e^{-u}u^{1/2}du=\Gamma(3/2)=\frac{\sqrt\pi}{2}$ and
$\int_0^\infty e^{-u}u^{1/2}\log u\,du=\Gamma(3/2)\psi(3/2)$ with
$\psi(3/2)=2-\gamma-2\log2$, the bracket is
$$1+\frac{2-\psi(3/2)}{L}+O(L^{-2})=1+\frac{-\psi(1/2)}{L}+O(L^{-2}),$$
which gives (5.3). For (5.5), write $2P(2s)=2\log\frac{1}{s-1/2}+h(s)$ with $h$ analytic in
$\Re s>\frac14$ (the next singularities are at $s=\frac14$ and $\Re s=\frac14$); shifting the contour in
(5.4) to the branch cut at $s=\frac12$ and expanding
$\Gamma(\frac12+w)t^{-w}$ in powers of $w$ gives the standard Mellin asymptotic series, whose term
$w^k\log(1/w)$ has inverse Mellin transform $(-1)^kk!/L^{k+1}$. $\square$

*Certificate (`kk_spectrum.py`, section (B)):* direct prime sums (sieve to $2\cdot10^6$) give
$\Theta_p(t)$ and the ratio to the leading term:

| $t$ | $\Theta_p(t)$ | $\Theta_p/\text{lead}$ | $L(\Theta_p/\text{lead}-1)$ |
|---|---|---|---|
| $10^{-3}$ | $18.6862085035$ | $1.151471523$ | $1.046$ |
| $10^{-4}$ | $45.7298064408$ | $1.188146823$ | $1.733$ |
| $10^{-5}$ | $114.972187828$ | $1.180792420$ | $2.081$ |
| $10^{-6}$ | $299.28985459$ | $1.166417434$ | $2.299$ |
| $10^{-7}$ | $798.50849957$ | $1.148122796$ | $2.387$ |
| $10^{-8}$ | $2177.14182172$ | $1.131325208$ | $2.419$ |
| $10^{-9}$ | $6040.8420984$ | $1.116736600$ | $2.419$ |

Further rows at $t=e^{-L}$ with the same sieve:

| $L$ | $\Theta_p(e^{-L})$ | ratio | $L(\text{ratio}-1)$ |
|---|---|---|---|
| 16 | $758.888600951$ | $1.149045496$ | $2.385$ |
| 18 | $1810.0116361$ | $1.134223400$ | $2.416$ |
| 20 | $4376.81544146$ | $1.121084837$ | $2.422$ |
| 22 | $10704.8451981$ | $1.109580560$ | $2.411$ |
| 24 | $26434.4728905$ | $1.099621396$ | $2.391$ |

The quantity $L(\Theta_p/\text{lead}-1)$ approaches $c_1=1.9635\ldots$ slowly because the next term in
(5.5) is $+(\psi(1/2)^2+\psi'(1/2))/L=+8.7902/L$: at $L=13.8$ the two-term prediction is
$1.9635+8.790/13.8=2.600$ (observed $2.299$); at $L=24$ the two-term prediction is
$1.9635+8.790/24=2.330$ (observed $2.391$). The values decrease through $2.42\to2.39$ in the range
$L=20\to24$, consistent with (5.5) and with the asymptotic (not convergent) character of the series; the
full transseries and rigorous error terms are the subject of direction d2.

### Proposition 5.4 (winding-prime contrast) [proof + certificate]
If instead the restriction to primes is imposed on the winding sum (a different ensemble), then
$$\sum_{\substack{w\in\mathbb Z\\ |w|\ \mathrm{prime}}}|wL|^{-D}=\frac{2P(D)}{L^D}, \tag{5.6}$$
and the winding Casimir energy is $C_D\,P(D)/\zeta(D)\cdot L^{-(D-1)}$, a finite number for $D>1$.
Numbers: $P(2)/\zeta(2)=0.2749334633865255889\ldots$,
$P(4)/\zeta(4)=0.0711369185896970072\ldots$,
$P(6)/\zeta(6)=0.0167790861200146880\ldots$ (cf. `results/kk-primes.md` §3).

**Proof.** Immediate from $\sum_{w\ne0}|w|^{-D}=2\zeta(D)$ and the definition of $P(D)$. $\square$

*Certificate (`kk_spectrum.py`, section (B)):* the three ratios above are printed to 20 digits and agree with
`results/kk-primes.md`.

---

## 6. Open problems / not proved here

1. **Full prime heat-trace transseries and optimal error terms.** (5.5) is proved as an asymptotic series
   in the Mellin sense; the precise remainder at optimal truncation and the contribution of the zeros
   $\rho/2$ (which give exponentially small terms $O(t^{-1/4})$) are the content of direction d2 and are
   not re-derived here. *Status: open/partially treated elsewhere.*
2. **Natural boundary of $P(s)$.** The proof sketch above uses the density of zero ordinates
   (Riemann–von Mangoldt) to accumulate singularities $\rho/k$ on the imaginary axis; a fully written-out
   proof is standard (Estermann 1928) and is also summarised in `results/kk-rh.md`. *Status: standard,
   complete in the literature.*
3. **4D extremality bound.** We use the 5D null bound (2.6); the identification with the extremality bound
   of the $a=\sqrt3$ Einstein–Maxwell–dilaton theory (Gibbons–Maeda) is standard and not proved here.
   *Status: standard.*
4. **Interacting KK theory.** All one-loop statements here are for free fields; no claim is made beyond one
   loop.
5. **Prime-restricted sums.** The natural boundary theorem rules out zeta continuation to negative
   arguments; whether a non-local renormalisation could define a preferred finite part is not addressed
   (and the analysis of `results/kk-primes.md` suggests no local one exists). *Status: open.*

**Coordination note (read on the board while this report was written).** Direction d4
(`.ultramath/smxut12bf/m2/REPORT.md`, finding f4/f5) independently derives the eta identity for the
KK momentum gas (its R6.1 coincides with (3.5)–(3.7) after $t=\beta/R$, $R=1$) and the prime-restricted
partition-function asymptotic $\log\Xi^P_{\rm KK}(t)\sim\pi^2/(3t\log(1/t))$, which is a different
observable from the heat trace (5.3) (energies $p$ vs eigenvalues $p^2$), so the two are consistent.
The direction-d7 audit errata (findings f6/f7) concern statements in `kk-sum.md`, `kk-modular.md`,
`kk-rh.md`, `kk-lorentz.md`, `kk-6d-2time.md`, `kk-simul.md` and `kk-ctc.md` that are not used as
quantitative inputs here: this report uses only `kk-sum.md` eq. (5) and the symmetry §5(iii), the
qualitative analytic structure of `kk-rh.md`, and cites `kk-lorentz.md`, `kk-6d-2time.md`,
`kk-simul.md`, `kk-lit-review.md` as background.

---

## Appendix A. Exact jet certificate method (`kk_classical.py`)

Each field is replaced by its Taylor polynomial of total degree $\le2$ in the $d$ base coordinates about
the origin, with symbolic coefficients specialised to random rationals; the metric and its inverse are
expanded to degree 2, Christoffel symbols and Ricci tensor are computed by the standard formulas, and the
scalar curvature is evaluated at the origin. All arithmetic is `fractions.Fraction`, so each check is an
exact zero/nonzero statement. Because every identity checked is polynomial of degree $\le2$ in the 2-jets
(the difference of the two sides is at most quadratic in first derivatives and linear in second
derivatives), a nonzero identity would vanish at a random point of a grid of size $S$ with probability at
most $2/S$ (Schwartz–Zippel); three independent seeds are used for every case. Conventions in the code:
$g_{\mu\nu}(0)=\delta_{\mu\nu}$ (Euclidean), $\partial_\lambda g_{\mu\nu}(0)=0$ (normal coordinates),
$\sigma(0)=0$, $A^a_\mu(0)=0$; the internal metric is $\bar\gamma(0)=I$.

## Appendix B. Reproduction

```
python3 results/kk_classical.py     # exact rational certificates; exits 0, prints ALL EXACT CHECKS PASSED
python3 results/kk_spectrum.py      # mpmath 100-dps numerical certificates; exits 0
```

The verbatim outputs are in `kk_classical_output.txt` and `kk_spectrum_output.txt`. Environment: Python 3.12 and
mpmath 1.3; `kk_classical.py` uses only the standard library (`fractions`, `random`), `kk_spectrum.py` uses
`mpmath`, `math`, `itertools`. No external data.

## References (standard textbook-level; not independently re-verified in this run)

Web search was unavailable in this session (provider answered HTTP 402), so the citations below are the
standard textbook/review attributions and are not claimed as independently verified; the literature audit is
direction d7.

- T. Kaluza, *Sitzungsber. Preuss. Akad. Wiss.* (1921) 966; O. Klein, *Z. Phys.* **37** (1926) 895
  (original KK papers; standard).
- J. M. Overduin, P. S. Wesson, *Kaluza–Klein gravity*, Phys. Rept. **283** (1997) 303
  (standard review of the reduction formulas).
- M. J. Duff, *Kaluza–Klein theory in perspective*, hep-th/9410046 (standard review).
- J. Polchinski, *String Theory*, Vol. I (CUP 1998), Ch. 8 (T-duality, $O(d,d;\mathbb Z)$).
- G. W. Gibbons, K. Maeda, *Black holes and membranes in higher-dimensional theories with dilaton fields*,
  Nucl. Phys. B **298** (1988) 741 (dilaton black holes; standard).
- T. Estermann, *On the representation of a number as the sum of two products*, Proc. London Math. Soc.
  **27** (1928) 435 (natural boundary of prime zeta; standard; cited through the summary in
  `results/kk-rh.md`).
- Existing project notes: `results/kk-sum.md`, `kk-primes.md`, `kk-rh.md`, `kk-modular.md`, `kk-lorentz.md`,
  `kk-6d-2time.md`, `kk-ctc.md`, `kk-simul.md`, `kk-lit-review.md`.
