# Covariant metric variation of spectral fractional actions: exact pseudodifferential stress-tensor kernel, Weyl scaling, and the locality obstruction

**Swarm `smy4re7kw`, member `m3`.** Direction `d2` (C2: curved-background metric variation for fractional kinetic actions).

This report computes the exact metric variation of the covariant spectral fractional action
\[
S_g^F[\varphi]=\frac12\int_M\varphi\,F(A_g)\varphi\,d\mathrm{vol}_g,\qquad A_g=-\Delta_g\ge 0,
\tag{0.1}
\]
on a closed Riemannian manifold (or at a flat background in $\mathbb R^d$), with the main case $F(a)=a^s$, $0<s<1$. It is the free canonical stress tensor obtained from a nonlocal covariant action, not an interacting DGR stress tensor. No claim is made about $O(3)$ invariance, clustering, a mass gap, or existence of a local stress tensor for interacting DGR fractional $\Phi^4_3$ accumulation points.

**Imported facts (not re-proved).**

* **(I1)** The DGR lattice fractional $\Phi^4_3$ accumulation points in $d=3$, $3/4<s\le1$, are tight, non-Gaussian, translation- and $B_3$-invariant, coordinate-reflection positive, with quartic exponential moments (`results/fractional_open_qft_findings/README.md`, `results/fractional_open_qft_ii_findings/README.md`). The only missing OS inputs are continuous $O(3)$ rotation invariance and clustering. Those questions are independent of this report.
* **(I2)** For the free fractional generalized field $K(p)=|p|^{2s}+m^2$, $0<s<1$, no translation-invariant local symmetric $2$-tensor of finite differential order and arbitrary finite Wick degree generates translations; the explicit nonlocal canonical bilinear solution $V^{\mathrm{can}}_{\mu\nu}$ of the Ward identity was constructed in `results/fractional_open_qft_ii_findings/swarm_smy4pcj4c_m6/report.md`, Theorem 2.1. For free Abelian fractional Maxwell, the analogous local no-go is Theorem 3.1 there. The present report does not duplicate those Ward-algebra no-go proofs; it computes the metric-variation representative and its covariant Weyl behaviour.
* **(I3)** The constant-Weyl scaling of the $2$D spectral fractional action and the nonzero integrated trace $\int\sqrt h\,T^a{}_a=-2(1-s)S_s$ were proved in `results/fractional_qft_string_findings/swarm_smy45encj_m4/REPORT.md`, Theorem 3.1; the determinant power identity $\det_\zeta(A_h^s)=\det_\zeta(A_h)^s$ is also there. Section 4 below extends both to arbitrary dimension and to general spectral functions, gives the exact pointwise flat-space kernel, and gives the quantum zeta-determinant Weyl law.
* **(I4)** The conformally covariant fractional GJMS operator $P_s^{S^d}$ and its difference from the spectral $(-\Delta_{S^d})^s$ were established in `results/fractional_qft_string_findings/swarm_smy45encj_m5/proof.md`; we only mention it as a contrast in §6.

All statements below are exact at the free quadratic level, except where explicitly labelled as formal/conditional. The main new results are Theorems 2.1, 3.1, 4.1, Corollaries 3.2 and 3.4, and Propositions 5.1–5.2.

---

## 1. The covariant fractional Laplacian and its spectral action

Let $(M,g)$ be a closed oriented Riemannian manifold of dimension $d$ (the flat torus or $\mathbb R^d$ with decaying fields is the translation-invariant case used for momentum formulas), and let
\[
A_g:=-\Delta_g=-\frac1{\sqrt g}\partial_\mu\!\left(\sqrt g\,g^{\mu\nu}\partial_\nu\right)\ge 0
\tag{1.1}
\]
be the nonnegative Laplace–Beltrami operator on real scalar functions, self-adjoint on $L^2(M,d\mathrm{vol}_g)$.

For $0<s<1$ there are two standard definitions of the covariant fractional Laplacian.

* **Spectral definition:** $A_g^s$ is the function of the self-adjoint operator $A_g$ defined by the spectral theorem.
* **Heat-kernel (Balakrishnan/subordination) definition:**
  \[
  A_{g,\mathrm{heat}}^s:=\frac{s}{\Gamma(1-s)}\int_0^\infty
  \bigl(I-e^{-tA_g}\bigr)t^{-1-s}\,dt ,
  \qquad 0<s<1.
  \tag{1.2}
  \]

**Lemma 1.1 (the two definitions coincide).** For every $0<s<1$ on a closed manifold and for the Dirichlet/Neumann self-adjoint realizations, $A_{g,\mathrm{heat}}^s=A_g^s$. In particular, on $\mathbb R^d$ with the flat metric both give the Fourier multiplier $|p|^{2s}$.

*Proof.* By the spectral theorem it suffices to check the scalar identity for $a>0$:
\[
\frac{s}{\Gamma(1-s)}\int_0^\infty (1-e^{-ta})t^{-1-s}\,dt
=a^s\cdot\frac{s}{\Gamma(1-s)}\int_0^\infty (1-e^{-u})u^{-1-s}\,du .
\]
Integration by parts gives $\int_0^\infty(1-e^{-u})u^{-1-s}\,du=\Gamma(1-s)/s$. The zero eigenvalue contributes $0$ on both sides. $\square$

Thus there is no ambiguity between the spectral and heat-kernel covariantizations on a closed manifold; we write $A_g^s$ for either. (The naive geodesic-distance jump integral is a different covariantization in general and is not used here; on the flat lattice a spectral/integral comparison was made in `results/fractional_open_qft_ii_findings/swarm_smy4pcj4c_m3/report.md` and is not duplicated.)

For a Borel/smooth function $F$ on $[0,\infty)$ with at most polynomial growth, define
\[
S_g^F[\varphi]:=\frac12\langle\varphi,F(A_g)\varphi\rangle_{L^2(g)}
=\frac12\int_M\varphi(x)\,F(A_g)\varphi(x)\,d\mathrm{vol}_g(x),
\tag{1.3}
\]
and write $S_g^{s}:=S_g^{a^s}$. For $m\ge0$ we also write
\[
S_g^{s,m}[\varphi]:=\frac12\int_M\varphi\,(A_g^s+m^2)\varphi\,d\mathrm{vol}_g.
\tag{1.4}
\]
The factor $1/2$ is the standard Euclidean quadratic-action normalization; the stress tensor below is defined by
\[
T^{\mu\nu}(x):=-\frac{2}{\sqrt{g(x)}}\frac{\delta S}{\delta g_{\mu\nu}(x)} ,
\qquad\text{equivalently}\qquad
\delta S=-\frac12\int_M T^{\mu\nu}(x)\,h_{\mu\nu}(x)\,d\mathrm{vol}_g+O(h^2),
\tag{1.5}
\]
where $g_{\mu\nu}\mapsto g_{\mu\nu}+h_{\mu\nu}$. At a flat background we raise and lower with $\delta_{\mu\nu}$; we write $h^{\mu\nu}:=\delta^{\mu\alpha}\delta^{\nu\beta}h_{\alpha\beta}$.

**Convention check.** For $F(a)=a$ (the local Dirichlet action), (1.5) gives
\[
T^{\mu\nu}=\partial^\mu\varphi\,\partial^\nu\varphi
-\frac12\delta^{\mu\nu}\bigl((\partial\varphi)^2+m^2\varphi^2\bigr),
\]
the standard positive Euclidean stress tensor. For a massless field in $d=2$, its trace vanishes identically; this is consistent with (4.4) below.

---

## 2. Exact metric variation at a flat background

### 2.1 The general spectral-function kernel

Let $g_0=\delta$ and write $g_{\mu\nu}=\delta_{\mu\nu}+h_{\mu\nu}$ to first order. Put
\[
a:=|p|^2,\qquad b:=|q|^2,\qquad k:=p+q,\qquad |k|^2=\sum_{\rho=1}^d(p_\rho+q_\rho)^2 .
\tag{2.1}
\]
For a differentiable spectral function $F$ define the divided difference
\[
I_F(a,b):=\begin{cases}
\dfrac{F(a)-F(b)}{a-b},& a\ne b,\\[6pt]
F'(a),& a=b .
\end{cases}
\tag{2.2}
\]
For $F(a)=a^s$, $0<s<1$, we also write $I_s(a,b):=I_{a^s}(a,b)$; in particular $I_s(a,a)=s a^{s-1}$ and, when $a,b>0$ and $a\ne b$,
\[
I_s(a,b)=\frac{a^s-b^s}{a-b}=\frac{\sin\pi s}{\pi}\int_0^\infty
\frac{\lambda^s\,d\lambda}{(\lambda+a)(\lambda+b)}.
\tag{2.3}
\]

**Theorem 2.1 (exact flat-background stress-tensor kernel of a spectral action).** Let $M$ be a flat torus or $\mathbb R^d$ with smooth compactly supported (or Schwartz) real field $\varphi$, and let $F$ be smooth with at most polynomial growth so that the variations below exist. Use the Fourier convention
\[
\varphi(x)=\int_{\mathbb R^d}\frac{d^dp}{(2\pi)^d}\,e^{ip\cdot x}\widehat\varphi(p).
\tag{2.4}
\]
Then
\[
\delta S^F=-\frac12\int_{\mathbb R^d} h^{\mu\nu}(x)\,T_{\mu\nu}(x)\,dx+O(h^2),
\tag{2.5}
\]
where
\[
T_{\mu\nu}(x)=\int\frac{d^dp\,d^dq}{(2\pi)^{2d}}\,
e^{i(p+q)\cdot x}\,V^F_{\mu\nu}(p,q)\,\widehat\varphi(p)\widehat\varphi(q),
\tag{2.6}
\]
with the symmetric kernel
\[
\boxed{\;
V^F_{\mu\nu}(p,q)=
-\frac12 I_F(a,b)\bigl(p_\mu q_\nu+p_\nu q_\mu\bigr)
+\frac14\delta_{\mu\nu}\Bigl(|k|^2 I_F(a,b)-F(a)-F(b)\Bigr).
\;}
\tag{2.7}
\]
The kernel is symmetric in $(\mu,\nu)$ and under $p\leftrightarrow q$. It satisfies the exact Ward identity
\[
\boxed{\;
(p+q)^\mu V^F_{\mu\nu}(p,q)
=-\frac12\Bigl(p_\nu F(|q|^2)+q_\nu F(|p|^2)\Bigr),
\;}
\tag{2.8}
\]
and its trace is
\[
V^F_{\mu\mu}(p,q)
=I_F(a,b)\left(\frac{d-2}{4}|k|^2+\frac{a+b}{2}\right)
-\frac d4\bigl(F(a)+F(b)\bigr).
\tag{2.9}
\]
At zero total momentum $k=0$ (i.e. $q=-p$),
\[
V^F_{\mu\mu}(p,-p)=|p|^2F'(|p|^2)-\frac d2F(|p|^2).
\tag{2.10}
\]

*Proof.* We give the complete argument in the main case $F(a)=a^s$, $0<s<1$, and then extend by linearity and perturbation theory.

Let $g_{\mu\nu}=\delta_{\mu\nu}+h_{\mu\nu}$ and set
\[
J_g:=g^{1/4},\qquad B_g:=J_g A_g J_g^{-1}\quad\text{on }L^2(M,dx).
\tag{2.11}
\]
The map $J_g:L^2(M,d\mathrm{vol}_g)\to L^2(M,dx)$ is unitary, because $\int |J_g f|^2dx=\int g^{1/2}|f|^2dx$. Hence
\[
\langle\varphi,A_g^s\varphi\rangle_{L^2(g)}
=\langle\psi_g,B_g^s\psi_g\rangle_{L^2(dx)},\qquad
\psi_g:=J_g\varphi .
\tag{2.12}
\]
At $g_0=\delta$, $J_0=1$, $B_0=A_0=-\Delta$. To first order $J_g=1+c+O(h^2)$ with $c=\frac14\operatorname{tr}h$, and a direct calculation gives
\[
\delta B:=\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}B_{\delta+\varepsilon h}
=\partial_\mu h^{\mu\nu}\partial_\nu+\frac14\partial^2(\operatorname{tr}h),
\tag{2.13}
\]
where $\partial^2:=\sum_{\rho=1}^d\partial_\rho^2=-A_0$. (Let us check (2.13) on the two pieces. First, the variation of the differential expression $A_g=-g^{-1/2}\partial_\mu(g^{1/2}g^{\mu\nu}\partial_\nu)$ is
$\delta A_{\mathrm{diff}}f=\partial_\mu(h^{\mu\nu}\partial_\nu f)-\frac12\partial_\mu((\operatorname{tr}h)\partial^\mu f)+\frac12(\operatorname{tr}h)\partial^2 f$; second, conjugating by $1+c$ adds $[c,A_0]f=2(\partial^\mu c)\partial_\mu f+(\partial^2 c)f$; inserting $c=\operatorname{tr}h/4$ cancels the $(\operatorname{tr}h)\partial^2$ term and the gradient-of-trace first-derivative term, leaving (2.13).)

For $0<s<1$, the scalar identity
\[
A_g^s=\frac{\sin\pi s}{\pi}\int_0^\infty \lambda^{s-1}\frac{A_g}{A_g+\lambda}\,d\lambda
\tag{2.14}
\]
gives, by differentiating the resolvent,
\[
\delta(A_0^s)=\frac{\sin\pi s}{\pi}\int_0^\infty \lambda^s
(A_0+\lambda)^{-1}(\delta B)(A_0+\lambda)^{-1}\,d\lambda .
\tag{2.15}
\]
Differentiating (2.12) at $g_0=\delta$ for real $\varphi$ gives
\[
\delta S^s=\langle c\varphi,A_0^s\varphi\rangle
+\frac12\langle\varphi,\delta(A_0^s)\varphi\rangle .
\tag{2.16}
\]
Let $u_\lambda:=(A_0+\lambda)^{-1}\varphi$. Then
\[
\langle\varphi,\delta(A_0^s)\varphi\rangle
=\frac{\sin\pi s}{\pi}\int_0^\infty\lambda^s
\left[-\int h^{\mu\nu}\partial_\mu u_\lambda\,\partial_\nu u_\lambda\,dx
+\frac14\int(\partial^2\operatorname{tr}h)\,u_\lambda^2\,dx\right]d\lambda ,
\tag{2.17}
\]
using integration by parts in the first term and the self-adjointness of $\delta B$. Integrating by parts twice in the second term,
\[
\frac14\int(\partial^2\operatorname{tr}h)u_\lambda^2
=\frac14\int(\operatorname{tr}h)\,\partial^2(u_\lambda^2)
=\frac14\int h^{\mu\nu}\delta_{\mu\nu}\,\partial^2(u_\lambda^2).
\tag{2.18}
\]
Collecting the coefficients of $-\frac12\int h^{\mu\nu}T_{\mu\nu}dx$ yields
\[
\boxed{\;
T_{\mu\nu}(x)=-\frac12\delta_{\mu\nu}\varphi A^s\varphi
+\frac{\sin\pi s}{\pi}\int_0^\infty\lambda^s
\left[\partial_\mu u_\lambda\,\partial_\nu u_\lambda
-\frac14\delta_{\mu\nu}\,\partial^2(u_\lambda^2)\right]d\lambda .
\;}
\tag{2.19}
\]
Formula (2.19) is already an exact position-space formula. To pass to Fourier space, note that $A_0$ is multiplication by $|p|^2$ on plane waves, so $\partial_\mu u_\lambda$ has Fourier multiplier $ip_\mu/(|p|^2+\lambda)$, and $\partial^2$ has multiplier $-|p+q|^2$ on a product with total momentum $p+q$. Symmetrizing the unsymmetrized product $-p_\mu q_\nu$ in $(\mu,\nu)$ and $(p,q)$, and using (2.3), gives exactly (2.7) with $F(a)=a^s$.

Finally, the general $F$ formula follows from the first-order perturbation identity for a spectral function in the eigenbasis of $A_0$:
\[
\langle f_p,\delta F(A_0)f_q\rangle
=I_F(|p|^2,|q|^2)\langle f_p,\delta B\,f_q\rangle ,
\tag{2.20}
\]
which is the standard divided-difference formula ($F(a)-F(b)$ over $a-b$ for $a\ne b$, and $F'(a)$ on the diagonal). Repeating the same algebra gives (2.7) for every admissible $F$; for polynomials one can also check it directly by the Leibniz rule, and the two sides are linear and continuous in $F$. $\square$

**Remark 2.2 (the $F=a^s$ kernel explicitly).** For $0<s<1$, $a=|p|^2$, $b=|q|^2$:
\[
\boxed{\;
V^s_{\mu\nu}(p,q)
=-\frac12\frac{a^s-b^s}{a-b}\bigl(p_\mu q_\nu+p_\nu q_\mu\bigr)
+\frac14\delta_{\mu\nu}\left(|k|^2\frac{a^s-b^s}{a-b}-a^s-b^s\right),
\;}
\tag{2.21}
\]
with the continuous value $s a^{s-1}$ at $a=b$. It is homogeneous of degree $2s$ in $(p,q)$, and near $k=0$ is locally bounded on $\mathbb R^{2d}\setminus\{0\}$ (the apparent $1/|k|^2$ cancels because $I_s$ and the bracket depend smoothly on $(p,q)$ when $p+q\to0$ and $p\ne0$). In particular it is tempered.

**Remark 2.3 (massive deformation).** For $S_g^{s,m}$ in (1.4), the mass term $\frac12m^2\int\varphi^2d\mathrm{vol}_g$ varies by
$\frac14m^2\int h^{\mu\nu}\delta_{\mu\nu}\varphi^2dx$, so
\[
V^{s,m}_{\mu\nu}(p,q)=V^s_{\mu\nu}(p,q)-\frac12m^2\delta_{\mu\nu},
\qquad
(p+q)^\mu V^{s,m}_{\mu\nu}
=-\frac12\Bigl(p_\nu(|q|^{2s}+m^2)+q_\nu(|p|^{2s}+m^2)\Bigr),
\tag{2.22}
\]
and
\[
V^{s,m}_{\mu\mu}=V^s_{\mu\mu}-\frac d2m^2.
\tag{2.23}
\]

**Proof of (2.8)–(2.10) (algebra).** The symmetry statements are immediate from (2.7). For (2.8), write $F_p:=F(a)$, $F_q:=F(b)$ and $k=p+q$; expand
\[
k^\mu V^F_{\mu\nu}
=-\frac12 I_F(a,b)\bigl((k\cdot p)q_\nu+(k\cdot q)p_\nu\bigr)
+\frac14 k_\nu\bigl(|k|^2 I_F(a,b)-F_p-F_q\bigr).
\]
Using $k\cdot p=(a-b+|k|^2)/2$ and $k\cdot q=(b-a+|k|^2)/2$, the coefficients of $q_\nu$ and $p_\nu$ become
\[
-\frac14 I_F(a,b)(a-b)-\frac14(F_p+F_q)=-\frac12 F_p,
\qquad
\frac14 I_F(a,b)(a-b)-\frac14(F_p+F_q)=-\frac12 F_q,
\]
respectively, proving (2.8). Formula (2.9) follows by taking the $\delta_{\mu\nu}$-trace of (2.7) and using $\delta_{\mu\nu}(p_\mu q_\nu+p_\nu q_\mu)=2p\cdot q$ and $p\cdot q=(|k|^2-a-b)/2$. Formula (2.10) is the case $k=0$: then $a=b$, $I_F(a,a)=F'(a)$, and (2.9) gives $\frac12(2a)F'(a)-\frac d4(2F(a))=aF'(a)-\frac d2F(a)$. $\square$

### 2.2 Verification of the kernel and comparison with the archived canonical tensor

For $s=1$, $I_1(a,b)=1$ and (2.21) reduces to
\[
V^1_{\mu\nu}(p,q)
=-\frac12(p_\mu q_\nu+p_\nu q_\mu)+\frac12\delta_{\mu\nu}p\cdot q,
\qquad
V^1_{\mu\mu}=\Bigl(\frac d2-1\Bigr)p\cdot q,
\tag{2.24}
\]
the Fourier vertex of the local Euclidean stress tensor (with the convention (2.6)). Formula (2.24) reproduces the $d=2$ traceless local tensor identically.

The archived `smy4pcj4c/m6` canonical tensor $V^{\mathrm{can}}_{\mu\nu}$ of `report.md` Theorem 2.1 satisfies, with $K(p)=|p|^{2s}$,
\[
(p+q)^\mu V^{\mathrm{can}}_{\mu\nu}(p,q)
=p_\nu |q|^{2s}+q_\nu |p|^{2s}.
\tag{2.25}
\]
Consequently the combination
\[
W_{\mu\nu}(p,q):=V^s_{\mu\nu}(p,q)+\frac12 V^{\mathrm{can}}_{\mu\nu}(p,q)
\tag{2.26}
\]
has zero contraction:
\[
(p+q)^\mu W_{\mu\nu}(p,q)=0.
\tag{2.27}
\]
Thus the metric-variation tensor $V^s$ is a particular representative of the same charge-carrying nonlocal class as `smy4pcj4c/m6`'s $V^{\mathrm{can}}$ (up to the overall Ward normalization), differing by the zero-charge improvement $W$. The new content relative to `smy4pcj4c/m6` is that (2.21) is the tensor selected by general covariance (metric variation of the spectral action), not an arbitrary solution of the Ward identity. The difference (2.27) is verified symbolically in `verify.py`.

At $s=1$, $V^1_{\mu\nu}=-\frac12 V^{\mathrm{imp}}_{\mu\nu}$ where $V^{\mathrm{imp}}_{\mu\nu}=p_\mu q_\nu+p_\nu q_\mu-\delta_{\mu\nu}p\cdot q$ is the local improved vertex of `smy4nezdq/m6` and `smy4pcj4c/m6`; again the difference has zero contraction.

---

## 3. Nonlocality and the locality dichotomy

### 3.1 The dichotomy

We now prove that the metric variation of a non-polynomial spectral kinetic function cannot be a local finite-order symmetric tensor.

**Theorem 3.1 (spectral locality dichotomy).** Let $d\ge2$, let $F$ be smooth on $[0,\infty)$ with at most polynomial growth, and suppose that there exists a translation-invariant symmetric bilinear local polynomial vertex
$V^{\mathrm{loc}}_{\mu\nu}(p,q)$ of finite total degree in $(p,q)$ satisfying, modulo any polynomial diagonal contact term $H_\nu(p,q)$ (the Fourier transform of a local distribution supported on the diagonals $x=y$ or $x=z$), the canonical translation Ward identity
\[
(p+q)^\mu V^{\mathrm{loc}}_{\mu\nu}(p,q)
=-\frac12\Bigl(p_\nu F(|q|^2)+q_\nu F(|p|^2)\Bigr)+H_\nu(p,q).
\tag{3.1}
\]
Then $F$ is a polynomial (hence the metric-variation vertex (2.7) is itself polynomial and local). Conversely, if $F$ is a polynomial of degree $m$, then (2.7) is a polynomial vertex of degree $2m$ in $(p,q)$, hence a local finite-order differential tensor of order $2m$.

*Proof.* If $V^{\mathrm{loc}}$ and $H_\nu$ are polynomial, then $(p+q)^\mu V^{\mathrm{loc}}_{\mu\nu}-H_\nu$ is polynomial. By (3.1),
\[
-\frac12\bigl(p_\nu F(|q|^2)+q_\nu F(|p|^2)\bigr)
\tag{3.2}
\]
is polynomial in $(p,q)$ for every $\nu$. Fix $\nu=1$, choose $p=t e_1$ and any $q$ with $q_1=0$ (possible because $d\ge2$). Then (3.2) becomes $-\frac12 t F(|q|^2)$. Since $t$ is independent, $F(|q|^2)$ is a polynomial in $q_2,\dots,q_d$ for all $q'=(q_2,\dots,q_d)\in\mathbb R^{d-1}$, hence a polynomial in $b=|q|^2$; thus $F$ is a polynomial. The converse follows immediately from the divided difference of a polynomial: if $F(a)=\sum_{j=0}^m c_j a^j$, then $I_F(a,b)=\sum_{j=1}^m c_j\sum_{\ell=0}^{j-1}a^{j-1-\ell}b^\ell$ is a polynomial in $a,b$, and (2.7) is a polynomial in $p,q$ of degree $2m$. (For $F\equiv c_0$ constant, $I_F=0$ and (2.7) is $-\frac12c_0\delta_{\mu\nu}$, a local constant.) $\square$

**Corollary 3.2 (spectral fractional action is necessarily nonlocal).** For every $0<s<1$ and $d\ge3$, the metric-variation vertex $V^s_{\mu\nu}$ of (2.21) is not a polynomial in $(p,q)$; hence the covariant stress tensor (2.19) is a genuinely nonlocal pseudodifferential bilinear expression of order $2s$, and there is no local finite-order symmetric tensor in the metric-variation (canonical-charge) class. In particular, combining with `smy4pcj4c/m6` Theorem 1.1, the free fractional generalized field of any $0<s<1$ admits no local translation-generating symmetric stress tensor of any finite Wick degree.

*Proof.* For $2s\notin\mathbb Z$, $V^s$ is homogeneous of degree $2s$ in $(p,q)$ and nonzero: for example in $d\ge3$, with $p=t e_1$, $q=t e_2$ (so $a=b=t^2$), $I_s(a,a)=s|t|^{2s-2}$, and
\[
V^s_{33}(t e_1,t e_2)
=\frac14\bigl(2t^2\cdot s|t|^{2s-2}-2|t|^{2s}\bigr)
=\frac{s-1}{2}|t|^{2s}.
\tag{3.3}
\]
A nonzero homogeneous polynomial has integer degree, so $\frac{s-1}{2}|t|^{2s}$ cannot be polynomial when $2s\notin\mathbb Z$ and $s\ne1$. For the remaining case $s=\frac12$, (3.3) gives
\[
V^{1/2}_{33}(t e_1,t e_2)=-\frac14|t|,
\tag{3.4}
\]
which is not a polynomial in $t$. Thus $V^s$ is never polynomial for $0<s<1$. Theorem 3.1 then contradicts the existence of a local representative. The last sentence uses the all-order Wick-composite reduction of `smy4pcj4c/m6` Theorem 1.1; the present argument supplies the metric-variation kernel and a simpler bilinear locality proof. $\square$

**Remark 3.3 (what is and is not an anomaly).** In $d=3$, $2s\in(3/2,2)$, so $2s\notin\mathbb Z$ throughout the DGR window $3/4<s<1$; the nonlocal order is genuinely fractional. At $s=1$, (2.24) is local of order $2$; at integer $s\ge2$ the spectral action is local higher-derivative and Theorem 3.1 says its metric variation is polynomial of degree $2s$. The obstruction for $0<s<1$ is not the trace (which can be formally removed by a nonlocal zero-charge improvement, see (3.5)) but the non-polynomiality of the charge-carrying symbol.

**Corollary 3.4 (distributional traceless representative in $d=3$).** For the massless kernel $V^s$ in $d=3$, define
\[
V'_{\mu\nu}(p,q):=V^s_{\mu\nu}(p,q)
+\left(|k|^2\delta_{\mu\nu}-k_\mu k_\nu\right)h,\qquad
h:=-\frac{V^s_{\rho\rho}(p,q)}{(d-1)|k|^2}.
\tag{3.5}
\]
Then $V'$ is symmetric, has the same Ward contraction as $V^s$, and is trace-free:
$V'_{\mu\mu}=0$. It is a tempered distribution (the factor $|k|^2$ cancels in the improvement, so it is locally bounded near $k=0$ in $d=3$); it is however nonlocal, because $k_\mu k_\nu/|k|^2$ is not polynomial. Thus (3.5) gives a traceless nonlocal canonical representative of the metric-variation class in $d=3$.

*Proof.* $k^\mu(|k|^2\delta_{\mu\nu}-k_\mu k_\nu)=|k|^2k_\nu-|k|^2k_\nu=0$ and the trace of the improvement is $(d-1)|k|^2h=-V^s_{\rho\rho}$. The boundedness near $k=0$ follows from $|k_\mu k_\nu|/|k|^2\le1$ and the local boundedness of $V^s_{\rho\rho}$. Nonlocality is the same as in Corollary 3.2: a polynomial traceless charge-carrying representative would contradict Theorem 3.1. $\square$

---

## 4. Trace, Weyl scaling, and the quantum determinant

### 4.1 Classical constant-Weyl identities in any dimension

The operator $A_g$ has the exact constant-rescaling covariance
\[
A_{e^{2\varepsilon}g}=e^{-2\varepsilon}A_g,\qquad
d\mathrm{vol}_{e^{2\varepsilon}g}=e^{d\varepsilon}d\mathrm{vol}_g .
\tag{4.1}
\]
Therefore, for any $F$,
\[
S_{e^{2\varepsilon}g}^F[\varphi]
=\frac12\int_M\varphi\,F(e^{-2\varepsilon}A_g)\varphi\,
e^{d\varepsilon}d\mathrm{vol}_g .
\tag{4.2}
\]
Differentiating at $\varepsilon=0$ and using $\delta S=-\varepsilon\int T^\mu_\mu\,d\mathrm{vol}_g$ (since $h_{\mu\nu}=2\varepsilon g_{\mu\nu}$) gives the exact integrated-trace identity
\[
\boxed{\;
\int_M T^\mu_\mu\,d\mathrm{vol}_g
=\int_M\varphi\left(A_g F'(A_g)-\frac d2F(A_g)\right)\varphi\,d\mathrm{vol}_g .
\;}
\tag{4.3}
\]
In particular, for $F(a)=a^s$,
\[
S_{e^{2\varepsilon}g}^{s}[\varphi]=e^{(d-2s)\varepsilon}S_g^{s}[\varphi],
\qquad
\int_M T^\mu_\mu\,d\mathrm{vol}_g=(2s-d)\,S_g^{s}[\varphi].
\tag{4.4}
\]
For $F(a)=a^s+m^2$ (with a fixed mass parameter $m$, i.e. the mass is held fixed under the rescaling),
\[
S_{e^{2\varepsilon}g}^{s,m}[\varphi]
=\frac12 e^{(d-2s)\varepsilon}\langle\varphi,A_g^s\varphi\rangle_g
+\frac12m^2 e^{d\varepsilon}\int_M\varphi^2d\mathrm{vol}_g,
\tag{4.5}
\]
and hence
\[
\int_M T^\mu_\mu\,d\mathrm{vol}_g
=(2s-d)S_g^{s}[\varphi]-d\,\frac{m^2}{2}\int_M\varphi^2d\mathrm{vol}_g .
\tag{4.6}
\]
Formulas (4.4) and (4.6) hold on any closed manifold, without curvature corrections, because (4.1) is exact. In $d=2$, (4.4) is precisely Theorem 3.1 of `smy45encj/m4` ($\int\sqrt h\,T^a{}_a=-2(1-s)S_s$); here it is extended to all $d$ and to general $F$.

At a flat background the pointwise trace kernel is (2.9), and (2.10) shows that the integrated trace (the $k=0$ Fourier component) is
\[
\int_{\mathbb R^d}T^\mu_\mu(x)\,dx
=\int\frac{d^dp}{(2\pi)^d}\left(|p|^2F'(|p|^2)-\frac d2F(|p|^2)\right)\widehat\varphi(p)\widehat\varphi(-p),
\tag{4.7}
\]
which agrees with (4.3) by Parseval. For $F(a)=a^s$, (2.10) gives
\[
V^s_{\mu\mu}(p,-p)=\left(s-\frac d2\right)|p|^{2s},
\tag{4.8}
\]
a non-polynomial function of $p$ for $0<s<1$; thus the pointwise trace density is nonlocal even though its integral is proportional to the nonlocal action (4.4).

### 4.2 Quantum zeta-determinant Weyl law

Let $A_g$ have positive eigenvalues $\lambda_n>0$ (zero modes omitted; for the Laplace–Beltrami operator on a closed connected manifold this means omitting the constants). Define the spectral zeta function
$\zeta_{A_g}(z):=\sum_n\lambda_n^{-z}$, initially for $\operatorname{Re}z>d/2$, and analytically continued; and the zeta-regularized determinant $\det_\zeta A:= \exp(-\zeta_A'(0))$.

**Theorem 4.1 (exact Weyl law for the free fractional determinant).** For every $0<s<1$ and every closed Riemannian manifold $M$,
\[
\zeta_{A_g^s}(z)=\zeta_{A_g}(sz),\qquad
\det_\zeta(A_g^s)=\bigl(\det_\zeta A_g\bigr)^s .
\tag{4.9}
\]
Let
\[
W_g^{(s)}:=\frac12\log\det_\zeta(A_g^s),\qquad
Z_g^{(s)}:=e^{-W_g^{(s)}}=\bigl(\det_\zeta A_g^s\bigr)^{-1/2}.
\tag{4.10}
\]
Then for every constant Weyl rescaling $g\mapsto e^{2\varepsilon}g$,
\[
\boxed{\;
W_{e^{2\varepsilon}g}^{(s)}-W_g^{(s)}
=-s\varepsilon\,\zeta_{A_g}(0),\qquad
\log Z_{e^{2\varepsilon}g}^{(s)}-\log Z_g^{(s)}
=+s\varepsilon\,\zeta_{A_g}(0).
\;}
\tag{4.11}
\]
For a closed connected $d$-manifold with the Laplace–Beltrami operator $A_g=-\Delta_g$:
\[
\zeta_{A_g}(0)=
\begin{cases}
-1,& d\ \text{odd},\\[3pt]
\dfrac{a_{d/2}}{(4\pi)^{d/2}}-1,& d\ \text{even},
\end{cases}
\tag{4.12}
\]
where $a_k$ are the integrated Seeley–DeWitt coefficients of the full Laplace-type operator,
\[
\operatorname{Tr}\,e^{-tA_g}\sim (4\pi t)^{-d/2}\sum_{k\ge0}a_k t^k\quad(t\downarrow0),
\]
with $a_{d/2}:=0$ when $d$ is odd (there is no integer $k=d/2$). Thus in $d=2$ on $S^2$ one has $a_1/(4\pi)=1/3$ and $\zeta_{A}(0)=1/3-1=-2/3$ (matching `smy45encj/m4`), while in $d=3$ one has
\[
\zeta_{A_g}(0)=-1,\qquad
W_{e^{2\varepsilon}g}^{(s)}-W_g^{(s)}=s\varepsilon,\qquad
\log Z_{e^{2\varepsilon}g}^{(s)}-\log Z_g^{(s)}=-s\varepsilon .
\tag{4.13}
\]
For a closed odd-dimensional manifold with $b_0$ connected components, $\zeta_{A_g}(0)=-b_0$.

*Proof.* From the eigenvalues of $A_g^s$ being $\lambda_n^s$, we get $\zeta_{A_g^s}(z)=\sum_n\lambda_n^{-sz}=\zeta_{A_g}(sz)$; differentiating at $z=0$ gives $\zeta_{A_g^s}'(0)=s\zeta_{A_g}'(0)$, hence (4.9). Under $g\mapsto e^{2\varepsilon}g$, $\lambda_n\mapsto e^{-2\varepsilon}\lambda_n$, so
$\zeta_{A_{e^{2\varepsilon}g}}(z)=e^{2\varepsilon z}\zeta_{A_g}(z)$. Differentiating at $z=0$,
$\zeta'_{A_{e^{2\varepsilon}g}}(0)=\zeta'_{A_g}(0)+2\varepsilon\zeta_{A_g}(0)$; since $W_g^{(s)}=-\frac s2\zeta'_{A_g}(0)$, the difference is
$-\frac s2(2\varepsilon\zeta_{A_g}(0))=-s\varepsilon\zeta_{A_g}(0)$, which is (4.11). Formula (4.12) is the standard relation between $\zeta_A(0)$, the constant heat coefficient, and the zero-mode dimension: for $d$ odd the exponents $t^{k-d/2}$ ($k\in\mathbb N_0$) never equal $0$, so the full heat trace has no $t^0$ heat coefficient and $\zeta_A(0)=-b_0$; for $d$ even the $t^0$ coefficient is $a_{d/2}/(4\pi)^{d/2}$, whence the stated formula. $\square$

**Remark 4.2 (interpretation and scope).** In even $d$ the coefficient $a_{d/2}$ contains the usual curvature invariants, so (4.11) is the integrated trace anomaly of the free fractional determinant. In odd $d$, in particular $d=3$, there is no curvature coefficient in $\zeta_{A_g}(0)$; the linear Weyl variation (4.13) is the constant zero-mode normalization contribution (and is consistent with the $S^2$ exponent $-2s/3$ of `smy45encj/m4` upon setting $d=2$, $a_1/(4\pi)=1/3$). This theorem concerns the free Gaussian determinant; it does not assert anything about interacting DGR determinants or their renormalization.

---

## 5. Fractional Maxwell on a curved background

Let $(M,g)$ be a closed oriented Riemannian manifold of dimension $d\ge2$, and let $\Delta_2$ be the Hodge–de Rham Laplacian on $2$-forms,
\[
\Delta_2=d\,d^*+d^*d\ge0 .
\tag{5.1}
\]
For a real Abelian $1$-form $A$ let $F=dA$. On exact $2$-forms (which are orthogonal to harmonic forms, so the negative power below is defined by spectral calculus), set
\[
S_\sigma[A;g]:=\frac12\langle F,\Delta_2^{\sigma-1}F\rangle_{L^2(\Lambda^2T^*M,g)},\qquad 0<\sigma<1,
\tag{5.2}
\]
with
\[
\langle\alpha,\beta\rangle_g=\int_M\alpha\wedge *_g\beta
=\frac1{2}\int_M\alpha_{\mu\nu}\beta^{\mu\nu}\,d\mathrm{vol}_g .
\tag{5.3}
\]
Since $F=dA$, $S_\sigma[A;g]$ is exactly invariant under $A\mapsto A+d\chi$. On flat $\mathbb R^d$, $\Delta_2$ acts componentwise as $-\partial^2$, so (5.2) reduces to the fractional Maxwell action
\[
S_\sigma[A]=\frac14\int F_{\mu\nu}(-\Delta)^{\sigma-1}F^{\mu\nu}\,dx
\tag{5.4}
\]
of `smy45encj/m7` and `smy4pcj4c/m6`.

**Proposition 5.1 (exact Weyl scaling of covariant fractional Maxwell).** For every constant rescaling $g\mapsto e^{2\varepsilon}g$ and every $d\ge2$, $0<\sigma<1$,
\[
\boxed{\;
S_\sigma[A;e^{2\varepsilon}g]
=e^{(d-2-2\sigma)\varepsilon}S_\sigma[A;g],
\qquad
\int_M T^\mu_\mu\,d\mathrm{vol}_g=(2\sigma+2-d)\,S_\sigma[A;g].
\;}
\tag{5.5}
\]
In particular:
* at $d=4$, $\sigma=1$ (local Maxwell) the exponent is $0$ and the trace vanishes classically;
* at $d=4$, $0<\sigma<1$ the exponent is $2-2\sigma>0$ and the integrated trace is $(2\sigma-2)S_\sigma<0$ for nonzero $A$;
* at $d=3$, $\sigma=1$ the trace is $+S_1=\frac14\int F_{\mu\nu}F^{\mu\nu}$, matching the standard Maxwell trace $(1-d/4)F^2$ in $d=3$;
* at $d=3$, $\sigma=\frac12$ the exponent vanishes (a formal conformal weight point, not a local theory).

*Proof.* Under $g\mapsto e^{2\varepsilon}g$, the Hodge star on $2$-forms scales as
$*_{e^{2\varepsilon}g}=e^{(d-4)\varepsilon}*_g$, because it scales as $e^{(d-2p)\varepsilon}$ on $p$-forms. Hence the $L^2$ inner product on $2$-forms scales by $e^{(d-4)\varepsilon}$. Simultaneously the Hodge Laplacian on forms scales by $e^{-2\varepsilon}$ (its eigenvalues scale by $e^{-2\varepsilon}$), so $\Delta_2^{\sigma-1}$ scales by $e^{-2(\sigma-1)\varepsilon}=e^{(2-2\sigma)\varepsilon}$. Multiplying gives the exponent $(d-4)+(2-2\sigma)=d-2-2\sigma$. The trace identity follows as in (4.3), from $\delta S=-\varepsilon\int T^\mu_\mu$ for $h_{\mu\nu}=2\varepsilon g_{\mu\nu}$. $\square$

**Proposition 5.2 (flat transverse mode and nonlocality).** In flat $\mathbb R^d$, $d\ge3$, consider the collinear gauge-field ansatz
$A=A_2(x_1)\,dx^2$ (all other components zero), so that $F_{12}=f(x_1)=\partial_1 A_2$ is the only nonzero field-strength component. Then
\[
S_\sigma[A]=\frac12\int_{\mathbb R^d} f(x_1)\,(-\partial_1^2)^{\sigma-1}f(x_1)\,dx
=\frac12\int_{\mathbb R^d} A_2(x_1)\,(-\partial_1^2)^{\sigma}A_2(x_1)\,dx .
\tag{5.6}
\]
Thus on this transverse collinear sector the kinetic operator is the scalar spectral function $F_\sigma(a)=a^\sigma$. The metric-variation vertex of this reduced scalar spectral action is given by Theorem 2.1 with $F(a)=a^\sigma$, hence contains the divided difference $I_\sigma(a,b)$ and is not a polynomial for any $0<\sigma<1$. This is the curved-background origin of the fractional-Maxwell nonlocal Ward symbol; the full local gauge-invariant no-go is `smy4pcj4c/m6` Theorem 3.1, which is not re-proved here.

*Proof.* With only $F_{12}=f(x_1)$ nonzero, (5.4) becomes
$\frac14(F_{12}(-\Delta)^{\sigma-1}F_{12}+F_{21}(-\Delta)^{\sigma-1}F_{21})
=\frac12\int f(-\partial_1^2)^{\sigma-1}f\,dx$, giving the first equality of (5.6). Substituting $f=\partial_1A_2$ and integrating by parts in $x_1$ (or Fourier transforming) gives $\frac12\int A_2(-\partial_1^2)^\sigma A_2dx$, the second equality. The reduced spectral function is $a^\sigma$; its divided difference $I_\sigma$ is non-polynomial for noninteger $\sigma$, and the claim follows from Theorem 2.1/Theorem 3.1. $\square$

**Remark 5.3 (harmonic modes/positive mass).** On a general closed manifold with nonzero Betti numbers, harmonic $2$-forms are excluded by restricting to exact $F=dA$; equivalently one can use the massive covariant operator $(\Delta_2+\mu^2)^{\sigma-1}$ with $\mu>0$ (the action considered in `smy4nezdq/m7`), for which the negative power is everywhere defined; its constant-Weyl variation is no longer a pure power because $\mu$ is held fixed, so Proposition 5.1 is stated for the massless exact-form case to keep the Weyl exponent exact. No renormalizability or interacting quantum claim is made for the covariant fractional Maxwell action.

---

## 6. Relation to the conformal fractional Laplacian and to OS/clustering

The conformally covariant fractional GJMS operator $P_s^{S^d}$ of `smy45encj/m5` has eigenvalues $\Gamma(k+d/2+s)/\Gamma(k+d/2-s)$ on $S^d$; on the round sphere it is a spectral function $F_s(A_{S^d})$, so Theorem 2.1 applies to it as well. It is a different operator from the spectral $(-\Delta_{S^d})^s$ except in the special cases classified in `smy45encj/m5` (Theorem 2.3: $(d,s)=(1,\frac12)$ or $(2,1)$ among $0<s\le1$). Thus the phrase “covariant fractional Laplacian” on a curved manifold must specify the spectral/heat-kernel operator used here versus the conformal GJMS operator; our locality obstruction is for the spectral/heat-kernel fractional Laplacian of the DGR-type kinetic term, not for GJMS.

No result here implies continuous $O(3)$ rotation invariance or clustering for DGR accumulation points. The free spectral stress tensor is nonlocal for $0<s<1$, and the existence of a local interacting DGR stress tensor would require an interacting composite-operator construction beyond the free quadratic metric variation computed here. The present theorems are consistent with the archived conclusions: the free fractional generalized field has no local translation-generating stress tensor (`smy4pcj4c/m6`), the constant-Weyl trace is nonzero for $0<s<1$ (`smy45encj/m4`, generalized in (4.4)), and the DGR accumulation points retain the two open OS inputs $O(3)$ invariance and clustering.

---

## 7. Novelty relative to the archived reports

* **Versus `smy45encj/m4`:** m4 proved the constant-Weyl obstruction in $d=2$ and noted nonlocality of the stress tensor in the worldsheet setting. Here the exact metric-variation stress-tensor kernel is computed in arbitrary dimension and for arbitrary spectral $F$ (Theorem 2.1, (2.19), (2.7)), the pointwise trace is computed, the constant-Weyl identity is extended to all $d$ and $F$ (4.3)–(4.6), and the zeta-determinant Weyl law (4.11)–(4.13) is derived in all $d$.
* **Versus `smy4pcj4c/m6` and `smy4nezdq/m6`:** m6 classified local versus nonlocal **solutions of the Ward identity** and gave an explicit nonlocal canonical solution $V^{\mathrm{can}}$. The present report derives the solution **selected by general covariance** (metric variation of the covariant spectral action), shows it differs from $V^{\mathrm{can}}$ by the zero-charge improvement (2.27), proves the locality dichotomy $V^F$ polynomial $\iff F$ polynomial (Theorem 3.1), and gives the distributional traceless nonlocal improvement (3.5). It does not repeat m6's all-order Wick or fractional-Maxwell Ward no-go proofs.
* **Versus `smy45encj/m7` and `smy4nezdq/m7`:** the covariant fractional Maxwell action is here formulated with the Hodge–de Rham Laplacian on $2$-forms on a curved manifold, and its exact constant-Weyl exponent $(d-2-2\sigma)$ and trace identity are given (Proposition 5.1); the flat collinear transverse reduction to the scalar spectral function $a^\sigma$ is Proposition 5.2.

## 8. What is verified numerically/symbolically

The companion script `verify.py` (output `verify_output.txt`) checks deterministically:

1. The integral formula (2.3) (symbolic and high-precision numerical quadrature).
2. Symmetry, the Ward identity (2.8), the trace formula (2.9), the $k=0$ identity (2.10), and the zero-charge relation (2.27) for $d=2,3,4$ using SymPy.
3. The local $s=1$ reduction (2.24), the massive Ward identity (2.22), and the traceless improvement (3.5).
4. The non-polynomiality witnesses (3.3)–(3.4) at $s=\frac12,\frac34$.
5. The general-$F$ formula on $F(a)=1,a,a^2$ and a high-precision numerical finite-difference metric-variation test in a $1$D periodic Fourier model (verifying the exact coefficient, sign, unitary conjugation, and measure factor of Theorem 2.1).
6. The constant-Weyl trace identities (4.3)–(4.6), the zeta-determinant scaling law (4.11)–(4.13) (including the $S^2$ value $-2/3$ and odd-$d$ value $-1$), and the fractional-Maxwell exponents (5.5).

All checks are algebraic or deterministic numerical; no Monte Carlo or fitting is used.
