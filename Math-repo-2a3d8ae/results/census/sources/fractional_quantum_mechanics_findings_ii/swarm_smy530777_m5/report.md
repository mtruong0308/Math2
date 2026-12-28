# Zero-energy resonance and threshold resolvent behavior of the critical fractional Coulomb operator at $\alpha=1$

## Scope, status, and relation to the archived volume

This report settles the open point in Part V of the archived volume
`results/fractional_quantum_mechanics_findings.tex` (swarm `smy3ieoz7`, member `m8`):

> "Critical Coulomb operator at $\alpha=1$. We proved nonnegativity and non-attainment of the form bottom at $\lambda=\lambda_c$, but the finer spectral type (zero resonance, resolvent behavior at $0$) is not analyzed here."

We work with the same operators and constants as that report. For $d\ge 2$, $\kappa>0$, let
$$
T_\alpha:=(-\Delta)^{\alpha/2},\qquad
\mathsf C_{d,1}:=2\,\frac{\Gamma\!\left(\frac{d+1}{4}\right)^2}{\Gamma\!\left(\frac{d-1}{4}\right)^2},
\qquad
\lambda_c(\kappa):=\kappa\,\mathsf C_{d,1},
$$
and consider at the critical coupling
$$
H_c:=\kappa T_1-\frac{\lambda_c(\kappa)}{|x|}.
$$
The archived report proved that the associated quadratic form is nonnegative, that its bottom is $0$, and that the bottom is not attained in the form domain $H^{1/2}(\mathbb R^d)$. Here we prove:

1. The function
   $$
   f(x):=|x|^{-(d-1)/2}
   $$
   belongs to $L^2_{\mathrm{loc}}(\mathbb R^d)\setminus L^2(\mathbb R^d)$ and satisfies
   $$
   \bigl(\kappa T_1-\lambda_c(\kappa)|x|^{-1}\bigr)f=0
   \qquad\text{in }\mathcal S'(\mathbb R^d).
   $$
   Thus $0$ is a **zero-energy resonance** of the critical operator, with the explicit profile $f$. We give the precise definition of resonance used below.
2. The exact homogeneous-power formula
   $$
   T_1|x|^{-\beta}=c_d(\beta)|x|^{-(\beta+1)},\qquad 0<\beta<d-1,
   $$
   with
   $$
   c_d(\beta)=2\,\frac{\Gamma\!\left(\frac{d-\beta}{2}\right)\Gamma\!\left(\frac{\beta+1}{2}\right)}
   {\Gamma\!\left(\frac{\beta}{2}\right)\Gamma\!\left(\frac{d-\beta-1}{2}\right)}.
   $$
   The function $c_d$ is symmetric about $\beta_0:=(d-1)/2$, strictly increasing on $(0,\beta_0)$, and satisfies
   $$
   \max_{0<\beta<d-1}c_d(\beta)=c_d(\beta_0)=\mathsf C_{d,1}.
   $$
   Hence $\beta_0$ is the unique exponent among homogeneous radial power profiles at criticality; for $0<\lambda<\kappa\mathsf C_{d,1}$ there are exactly two exponents, and for $\lambda>\kappa\mathsf C_{d,1}$ none.
3. A fractional **ground-state representation**
   $$
   \bigl\langle u,(\kappa T_1-\lambda_c|x|^{-1})u\bigr\rangle
   =\frac{\kappa\mathsf A_{d,1}}2
   \iint_{\mathbb R^d\times\mathbb R^d}
   \left(\frac{u(x)}{f(x)}-\frac{u(y)}{f(y)}\right)^2
   f(x)f(y)\,|x-y|^{-d-1}\,dx\,dy
   $$
   for $u\in C_c^\infty(\mathbb R^d\setminus\{0\})$, where
   $$
   \mathsf A_{d,1}:=\frac{\Gamma\!\left(\frac{d+1}{2}\right)}{\pi^{(d+1)/2}}
   $$
   is the normalization constant of the pointwise fractional Laplacian. The representation shows strict positivity on the form core and identifies the critical form with a closed weighted Dirichlet form. It yields a canonical self-adjoint operator $H_c$ (the Friedrichs extension) with $\sigma(H_c)=[0,\infty)$ and $0$ not an eigenvalue.
4. Exact **threshold resolvent scaling**: with the unitary dilation $(U_t\psi)(x)=t^{d/2}\psi(tx)$,
   $$
   U_t^{-1}H_cU_t=tH_c,\qquad
   (H_c+\varepsilon)^{-1}
   =\varepsilon^{-1}U_\varepsilon (H_c+1)^{-1}U_\varepsilon^{-1},
   \qquad
   \|(H_c+\varepsilon)^{-1}\|=\varepsilon^{-1}.
   $$
   Moreover, for every real $\varphi\in C_c^\infty(\mathbb R^d)$ with
   $A_\varphi:=\int_{\mathbb R^d}\varphi(x)f(x)\,dx\ne0$, the inverse quadratic form diverges at least logarithmically:
   $$
   \bigl\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\bigr\rangle
   \ge \frac{A_\varphi^2\log(1/\varepsilon)}
   {8\bigl(4K_d\mathfrak I_d+\sigma_{d-1}\bigr)}
   \qquad(\varepsilon\downarrow0),
   $$
   where
   $$
   K_d:=\frac{\kappa\mathsf A_{d,1}}2\sigma_{d-1},\qquad
   \Phi_d(w):=e^{(d+1)w/2}J_d(e^w,1),\qquad
   J_d(t,1):=\int_{\mathbb S^{d-1}}|t e_1-\eta|^{-d-1}\,d\sigma(\eta),
   $$
   $$
   \mathfrak I_d:=\int_{-\infty}^{\infty}w^2\Phi_d(w)\,dw<\infty,
   \qquad \sigma_{d-1}:=\frac{2\pi^{d/2}}{\Gamma(d/2)}.
   $$
   For $d=3$ one has the closed values $\Phi_3(w)=\pi/\sinh^2 w$ and $\mathfrak I_3=\pi^3/3$.
   In contrast, for the free operator $T_1$ in every $d\ge2$,
   $\langle\varphi,(T_1+\varepsilon)^{-1}\varphi\rangle$ converges to the finite limit
   $\int_{\mathbb R^d}|\widehat\varphi(\xi)|^2|\xi|^{-1}\,d\xi$. Thus the divergence is produced by the critical resonance.

Everything in items 1--4 is proved below, except the standard classical facts listed in `references.md`. Numerical checks in `verify.py` corroborate the constants, identities and signs; they do not replace the analytic proofs.

We do not claim a full off-diagonal asymptotic expansion of the resolvent kernel, nor an upper bound matching the logarithmic lower bound; those are stated as remaining open questions at the end. The result is the explicit threshold profile, its classification in the homogeneous power class, and the exact operator-norm/dilation behavior of the resolvent at zero.

---

## 1. Conventions and the classical fractional Laplacian kernel

We use the unitary Fourier transform
$$
\widehat g(\xi)=(2\pi)^{-d/2}\int_{\mathbb R^d}e^{-ix\cdot\xi}g(x)\,dx,
\qquad
\|g\|_2^2=\int_{\mathbb R^d}|\widehat g(\xi)|^2\,d\xi.
$$
The fractional Laplacian $T_\alpha=(-\Delta)^{\alpha/2}$ is the nonnegative Fourier multiplier
$$
\widehat{T_\alpha g}(\xi)=|\xi|^\alpha\widehat g(\xi),
\qquad D(T_\alpha)=H^\alpha(\mathbb R^d).
$$
For $0<\alpha<2$ and $g\in\mathcal S(\mathbb R^d)$, the pointwise formula
$$
T_\alpha g(x)
=\mathsf A_{d,\alpha}\operatorname{PV}\!\int_{\mathbb R^d}
\frac{g(x)-g(y)}{|x-y|^{d+\alpha}}\,dy,
\qquad
\mathsf A_{d,\alpha}
:=\frac{2^\alpha\Gamma\!\left(\frac{d+\alpha}{2}\right)}
{\pi^{d/2}|\Gamma(-\alpha/2)|}
\tag{1.1}
$$
is classical (see `references.md`). At $\alpha=1$, using $|\Gamma(-1/2)|=2\sqrt\pi$,
$$
\mathsf A_{d,1}=\frac{\Gamma\!\left(\frac{d+1}{2}\right)}{\pi^{(d+1)/2}}.
\tag{1.2}
$$
Equivalently, for $g\in C_c^\infty(\mathbb R^d)$,
$$
\langle g,T_1g\rangle
=\frac{\mathsf A_{d,1}}2
\iint_{\mathbb R^d\times\mathbb R^d}
\frac{(g(x)-g(y))^2}{|x-y|^{d+1}}\,dx\,dy.
\tag{1.3}
$$
We record (1.3) as a consequence of truncating the kernel at $|x-y|>\varepsilon$ and using monotone convergence; cf. the proof of Lemma 4 below.

We also recall the dilation convention of the archived report:
$$
(U_t g)(x):=t^{d/2}g(tx),\qquad t>0.
$$
Then, in the sense of forms on $C_c^\infty(\mathbb R^d)$,
$$
U_t^{-1}T_\alpha U_t=t^\alpha T_\alpha,
\qquad
U_t^{-1}|x|^{-1}U_t=t\,|x|^{-1}.
\tag{1.4}
$$
In particular $U_t^{-1}H_cU_t=tH_c$ for the formal critical operator.

---

## 2. Homogeneous powers: Fourier transform and action of $T_1$

### Lemma 1 (Fourier transform of $|x|^{-\beta}$)

Let $d\ge1$ and $0<\beta<d$. In $\mathcal S'(\mathbb R^d)$,
$$
\widehat{|x|^{-\beta}}(\xi)=a_d(\beta)\,|\xi|^{\beta-d},
\qquad
a_d(\beta):=2^{d/2-\beta}\,
\frac{\Gamma\!\left(\frac{d-\beta}{2}\right)}{\Gamma\!\left(\frac{\beta}{2}\right)}.
\tag{2.1}
$$
Both sides are locally integrable functions, so the identity also holds pointwise for $\xi\ne0$.

#### Proof

For $\beta\in(0,d)$ the function $|x|^{-\beta}$ is locally integrable and tempered, and so is $|\xi|^{\beta-d}$. Use the Gamma representation
$$
|x|^{-\beta}=\frac{1}{\Gamma(\beta/2)}
\int_0^\infty t^{\beta/2-1}e^{-t|x|^2}\,dt .
$$
For the non-unitary Fourier integral (with Lebesgue measure $dx$) we insert the Gaussian transform
$$
\int_{\mathbb R^d}e^{-ix\cdot\xi}e^{-t|x|^2}\,dx=(\pi/t)^{d/2}e^{-|\xi|^2/(4t)}
$$
and obtain, for $\xi\ne0$,
$$
\int_{\mathbb R^d}e^{-ix\cdot\xi}|x|^{-\beta}\,dx
=\frac{\pi^{d/2}}{\Gamma(\beta/2)}
\int_0^\infty t^{(\beta-d)/2-1}e^{-|\xi|^2/(4t)}\,dt.
$$
The substitution $s=|\xi|^2/(4t)$ gives
$$
\int_{\mathbb R^d}e^{-ix\cdot\xi}|x|^{-\beta}\,dx
=2^{d-\beta}\pi^{d/2}
\frac{\Gamma\!\left(\frac{d-\beta}{2}\right)}{\Gamma\!\left(\frac{\beta}{2}\right)}
|\xi|^{\beta-d}.
$$
Dividing by $(2\pi)^{d/2}$ yields (2.1) (the identity extends from $\xi\ne0$ to distributions because both sides are locally integrable; alternatively insert the factor $e^{-\eta|x|^2}$, let $\eta\downarrow0$, and use dominated convergence in $\mathcal S'$). $\square$

### Lemma 2 (Action of $T_1$ on powers)

Let $d\ge2$ and $0<\beta<d-1$. Then in $\mathcal S'(\mathbb R^d)$,
$$
T_1|x|^{-\beta}=c_d(\beta)\,|x|^{-\beta-1},
\tag{2.2}
$$
where
$$
c_d(\beta)
:=\frac{a_d(\beta)}{a_d(\beta+1)}
=2\,\frac{\Gamma\!\left(\frac{d-\beta}{2}\right)\Gamma\!\left(\frac{\beta+1}{2}\right)}
{\Gamma\!\left(\frac{\beta}{2}\right)\Gamma\!\left(\frac{d-\beta-1}{2}\right)}>0.
\tag{2.3}
$$
The condition $\beta<d-1$ ensures that $\beta+1<d$, so that Lemma 1 applies to both $|x|^{-\beta}$ and $|x|^{-\beta-1}$.

#### Proof

By definition,
$$
\widehat{T_1|x|^{-\beta}}(\xi)
=|\xi|\,\widehat{|x|^{-\beta}}(\xi)
=a_d(\beta)|\xi|^{\beta-d+1}.
$$
Since $\beta+1<d$, Lemma 1 gives
$$
\widehat{|x|^{-(\beta+1)}}(\xi)
=a_d(\beta+1)|\xi|^{(\beta+1)-d}
=a_d(\beta+1)|\xi|^{\beta-d+1}.
$$
Dividing by $a_d(\beta+1)>0$ and using the injectivity of the Fourier transform on $\mathcal S'$ gives (2.2). The expression (2.3) follows from (2.1). $\square$

At $\beta=\beta_0:=(d-1)/2\in(0,d-1)$ for $d\ge2$,
$$
c_d(\beta_0)
=2\,\frac{\Gamma\!\left(\frac{d+1}{4}\right)^2}
{\Gamma\!\left(\frac{d-1}{4}\right)^2}
=\mathsf C_{d,1}.
\tag{2.4}
$$
For orientation: $d=3$ gives $\beta_0=1$, $c_3(1)=\mathsf C_{3,1}=2/\pi$.

### Lemma 3 (Shape of $c_d$)

Let $d\ge2$. On $(0,d-1)$, the function $c_d$ is positive, smooth, and satisfies:

1. **Symmetry:** $c_d(d-1-\beta)=c_d(\beta)$.
2. **Limits:** $\lim_{\beta\downarrow0}c_d(\beta)=0$ and $\lim_{\beta\uparrow d-1}c_d(\beta)=0$.
3. **Unimodality:** $c_d$ is strictly increasing on $(0,\beta_0)$ and strictly decreasing on $(\beta_0,d-1)$.
4. Consequently,
   $$
   0<c_d(\beta)\le c_d(\beta_0)=\mathsf C_{d,1},
   \qquad
   c_d(\beta)=\mathsf C_{d,1}\iff \beta=\beta_0.
   \tag{2.5}
   $$

#### Proof

Symmetry is immediate from (2.3): replacing $\beta$ by $d-1-\beta$ interchanges the two Gamma factors in the numerator and the two in the denominator. The limits follow from $\Gamma(z)\sim 1/z$ as $z\downarrow0$: at $\beta\downarrow0$, $\Gamma(\beta/2)\to\infty$; at $\beta\uparrow d-1$, $\Gamma((d-\beta-1)/2)\to\infty$.

For monotonicity, write $\psi=\Gamma'/\Gamma$ for the digamma function. From (2.3),
$$
\frac{d}{d\beta}\log c_d(\beta)
=\frac12\Bigl[
\psi\!\left(\frac{\beta+1}{2}\right)-\psi\!\left(\frac{\beta}{2}\right)
+\psi\!\left(\frac{d-\beta-1}{2}\right)-\psi\!\left(\frac{d-\beta}{2}\right)
\Bigr].
$$
Set $A(x):=\psi(x+\tfrac12)-\psi(x)$ for $x>0$, and set
$x_1=\beta/2$, $x_2=(d-\beta-1)/2$. Then
$$
\frac{d}{d\beta}\log c_d(\beta)
=\frac12\bigl[A(x_1)-A(x_2)\bigr].
\tag{2.6}
$$
Since $\psi'(x)=\sum_{n=0}^\infty (x+n)^{-2}$ is strictly decreasing on $(0,\infty)$, the function
$A'(x)=\psi'(x+\tfrac12)-\psi'(x)<0$; hence $A$ is strictly decreasing. If $0<\beta<\beta_0=(d-1)/2$, then
$$
x_1=\frac{\beta}{2}<\frac{d-\beta-1}{2}=x_2,
$$
so $A(x_1)>A(x_2)$ and (2.6) is positive. If $\beta_0<\beta<d-1$, then $x_1>x_2$ and (2.6) is negative. This proves strict unimodality. $\square$

For general coupling $\lambda>0$, Lemma 2 and Lemma 3 give a complete classification of homogeneous radial power solutions:

### Proposition 1 (Homogeneous power threshold solutions)

Let $d\ge2$, $\kappa>0$, $\lambda>0$, and $0<\beta<d-1$. Then the distribution
$u_\beta(x):=|x|^{-\beta}$ satisfies
$$
\Bigl(\kappa T_1-\frac{\lambda}{|x|}\Bigr)u_\beta=0
\quad\text{in }\mathcal S'(\mathbb R^d)
\tag{2.7}
$$
if and only if
$$
\lambda=\kappa\,c_d(\beta).
\tag{2.8}
$$
Consequently:

* If $\lambda=\lambda_c(\kappa)=\kappa\mathsf C_{d,1}$, there is exactly one such exponent, namely $\beta=\beta_0=(d-1)/2$.
* If $0<\lambda<\kappa\mathsf C_{d,1}$, there are exactly two exponents
  $$
  \beta_-(\lambda)\in(0,\beta_0),\qquad
  \beta_+(\lambda)=d-1-\beta_-(\lambda)\in(\beta_0,d-1),
  $$
  and both satisfy (2.8).
* If $\lambda>\kappa\mathsf C_{d,1}$, there is no homogeneous power solution.

#### Proof

Multiply (2.2) by $\kappa$. Since $d\ge2$, both $|x|^{-\beta-1}$ and $|x|^{-1}|x|^{-\beta}=|x|^{-\beta-1}$ are locally integrable, so multiplication by $1/|x|$ is well defined in $\mathcal S'$ by the product of a smooth function on $\mathbb R^d\setminus\{0\}$ with a locally integrable distribution (and the result is again the locally integrable function $|x|^{-\beta-1}$). Equation (2.7) is therefore equivalent to
$\kappa c_d(\beta)\,|x|^{-\beta-1}=\lambda|x|^{-\beta-1}$ in $\mathcal S'$, i.e. to (2.8). The remaining statements follow from Lemma 3 and the intermediate value theorem applied to the strictly increasing bijection
$c_d:(0,\beta_0]\to(0,\mathsf C_{d,1}]$. $\square$

---

## 3. The zero-energy resonance at critical coupling

### Definition (zero-energy resonance)

Let $H$ be a self-adjoint extension (or a distributional operator) associated with a nonnegative Schrödinger form whose bottom of spectrum is $0$. We say that $0$ is a **zero-energy resonance** if there exists a nonzero
$u\in L^2_{\mathrm{loc}}(\mathbb R^d)\cap\mathcal S'(\mathbb R^d)$ such that
$$
u\notin L^2(\mathbb R^d),\qquad Hu=0\quad\text{in }\mathcal S'(\mathbb R^d).
\tag{3.1}
$$
This is the standard threshold notion: a generalized zero-energy solution which is locally square-integrable but not an $L^2$ eigenfunction.

### Theorem 1 (Explicit zero-energy resonance)

Let $d\ge2$, $\kappa>0$, $\lambda_c=\kappa\mathsf C_{d,1}$, and
$$
f(x):=|x|^{-\beta_0},\qquad \beta_0:=\frac{d-1}{2}.
\tag{3.2}
$$
Then
$$
\bigl(\kappa T_1-\lambda_c|x|^{-1}\bigr)f=0
\qquad\text{in }\mathcal S'(\mathbb R^d),
\tag{3.3}
$$
i.e.
$$
T_1|x|^{-(d-1)/2}
=\mathsf C_{d,1}\,|x|^{-(d+1)/2}.
\tag{3.4}
$$
Moreover:

1. $f\in L^2_{\mathrm{loc}}(\mathbb R^d)\setminus L^2(\mathbb R^d)$.
2. More precisely, with $p_*=2d/(d-1)$, one has $f\in L^q_{\mathrm{loc}}(\mathbb R^d)$ for every $1\le q<p_*$, $f\notin L^2(\mathbb R^d)$, and $f$ belongs to the weak space $L^{p_*,\infty}(\mathbb R^d)$:
   $$
   \bigl|\{|f|>t\}\bigr|=\omega_d\,t^{-p_*},\qquad
   \omega_d:=|B(0,1)|,
   \tag{3.5}
   $$
   so $\sup_{t>0}t^{p_*}|\{|f|>t\}|=\omega_d<\infty$.
3. In particular, $0$ is a zero-energy resonance of $H_c$ in the sense of (3.1).

#### Proof

Since $d\ge2$, we have $0<\beta_0=(d-1)/2<d-1$. Lemma 2 applies with $\beta=\beta_0$ and gives
$$
T_1|x|^{-\beta_0}=c_d(\beta_0)|x|^{-\beta_0-1}
=\mathsf C_{d,1}|x|^{-(d+1)/2}
$$
by (2.4). Multiplying by $\kappa$ and using
$\lambda_c|x|^{-1}f=\kappa\mathsf C_{d,1}|x|^{-(d+1)/2}$ gives (3.3). Both sides of (3.3) are locally integrable functions for $d\ge2$: $\beta_0+1=(d+1)/2<d$, so $|x|^{-(d+1)/2}\in L^1_{\mathrm{loc}}$.

For the membership properties, use spherical coordinates. On $0<|x|<1$,
$$
\int_{|x|<1}|x|^{-q(d-1)/2}\,dx
=\sigma_{d-1}\int_0^1 r^{d-1-q(d-1)/2}\,dr,
$$
which is finite iff $q(d-1)/2<d$, i.e. $q<p_*:=\frac{2d}{d-1}$. Since $d\ge2$, $p_*>2$. Hence $f\in L^2_{\mathrm{loc}}(\mathbb R^d)$. On $|x|>1$,
$$
\int_{1<|x|<R}f(x)^2\,dx
=\sigma_{d-1}\int_1^R r^{d-1-(d-1)}\,dr
=\sigma_{d-1}(R-1)\longrightarrow\infty .
$$
Thus $f\notin L^2(\mathbb R^d)$. The distribution function computation (3.5) follows from $|f(x)|>t\iff |x|<t^{-2/(d-1)}$. Finally, $f\in L^2_{\mathrm{loc}}\cap\mathcal S'$, $f\notin L^2$, and (3.3) holds; hence (3.1) holds with $u=f$. $\square$

**Example (d=3).** For $d=3$, $eta_0=1$, $\mathsf C_{3,1}=2/\pi$, and Theorem 1 reads
$$
\Bigl(\kappa(-\Delta)^{1/2}-rac{2\kappa}{\pi|x|}\Bigr)rac1{|x|}=0
\quad	ext{in }\mathcal S'(\mathbb R^3),
\qquad
(-\Delta)^{1/2}rac1{|x|}=rac{2}{\pi|x|^2}.
$$
The resonance profile is the Coulomb potential $|x|^{-1}$ itself.

### Corollary 1 (No zero eigenvalue on the form domain)

The function $f\notin L^2(\mathbb R^d)$, so it is not an $L^2$ eigenvalue of the Friedrichs operator constructed in Section 4. In turn, the ground-state representation proved in Section 4 shows that there is no nonzero $L^2$ form-domain solution of $H_c u=0$. Thus $0\notin\sigma_{\mathrm p}(H_c)$. It is nevertheless a resonance as in Theorem 1.

---

## 4. Fractional ground-state representation and closedness

For $d\ge2$, recall $f(x)=|x|^{-(d-1)/2}$. We will use the positive measure
$$
d\mu(x):=f(x)^2\,dx=|x|^{-(d-1)}\,dx,
\tag{4.1}
$$
which in spherical coordinates is simply
$$
d\mu = \sigma_{d-1}\,dr\otimes d\theta_{\mathbb S^{d-1}},
\tag{4.2}
$$
because $r^{-(d-1)}r^{d-1}dr=dr$. (The measure is infinite but $\sigma$-finite.)

### Lemma 4 (Ground-state identity on the core)

Let $d\ge2$, $\kappa>0$, $\lambda_c=\kappa\mathsf C_{d,1}$, and $f(x)=|x|^{-(d-1)/2}$. For every $u\in C_c^\infty(\mathbb R^d\setminus\{0\})$, writing $g:=u/f$ (which is also $C_c^\infty(\mathbb R^d\setminus\{0\})$), one has the absolutely convergent identity
$$
\begin{aligned}
q_c[u]&:=\kappa\langle u,T_1u\rangle
-\lambda_c\int_{\mathbb R^d}\frac{|u(x)|^2}{|x|}\,dx \\
&=\kappa\,\frac{\mathsf A_{d,1}}2
\iint_{\mathbb R^d\times\mathbb R^d}
\bigl|g(x)-g(y)\bigr|^2 f(x)f(y)\,|x-y|^{-d-1}\,dx\,dy .
\end{aligned}
\tag{4.3}
$$
Here $\mathsf A_{d,1}$ is given by (1.2).

#### Proof

Both sides of (4.3) are quadratic forms, so by polarization it suffices to prove the identity for real-valued $u$ (and hence real $g$). We first recall the kernel truncation proof of (1.3). For $\varepsilon>0$ define
$$
T_1^{(\varepsilon)}u(x)
:=\mathsf A_{d,1}\int_{|x-y|>\varepsilon}\frac{u(x)-u(y)}{|x-y|^{d+1}}\,dy .
$$
For $u\in C_c^\infty(\mathbb R^d)$ and $\varepsilon>0$, this integral is absolutely convergent (at infinity the integrand is bounded by $C|x-y|^{-d-1}$ integrated over $\mathbb R^d$; near $y=x$ the domain excludes the ball). Since the kernel is symmetric,
$$
\langle u,T_1^{(\varepsilon)}u\rangle
=\frac{\mathsf A_{d,1}}2
\iint_{|x-y|>\varepsilon}\frac{(u(x)-u(y))^2}{|x-y|^{d+1}}\,dx\,dy .
$$
As $\varepsilon\downarrow0$, the nonnegative integrands increase to the full double integral, and the left-hand side converges to $\langle u,T_1u\rangle$ (see (1.1)); hence (1.3), with both sides possibly infinite but in fact finite for $u\in C_c^\infty$ since $|u(x)-u(y)|\le C|x-y|$ near the diagonal and $|x-y|^{-d+1}$ is integrable in $\mathbb R^d$.

Now let $u=fg$. For fixed $\varepsilon>0$, insert $u=fg$ into the symmetric truncated form and use
$$
u(x)-u(y)=g(x)\bigl(f(x)-f(y)\bigr)+f(y)\bigl(g(x)-g(y)\bigr).
\tag{4.4}
$$
This gives the exact identity
$$
\begin{aligned}
\langle u,T_1^{(\varepsilon)}u\rangle
&=\mathsf A_{d,1}\int_{\mathbb R^d}\int_{|x-y|>\varepsilon}
f(x)g(x)^2\bigl(f(x)-f(y)\bigr)|x-y|^{-d-1}\,dy\,dx \\
&\quad+\mathsf A_{d,1}\int_{\mathbb R^d}\int_{|x-y|>\varepsilon}
f(x)f(y)g(x)\bigl(g(x)-g(y)\bigr)|x-y|^{-d-1}\,dy\,dx .
\end{aligned}
\tag{4.5}
$$
For the first term, let $x$ lie in the compact set $K:=\operatorname{supp}g\subset\mathbb R^d\setminus\{0\}$. Since $f$ is smooth near $x$,
$$
T_1^{(\varepsilon)}f(x)
=\mathsf A_{d,1}\int_{|x-y|>\varepsilon}\frac{f(x)-f(y)}{|x-y|^{d+1}}\,dy
\longrightarrow T_1f(x)=\mathsf C_{d,1}|x|^{-1}f(x)
\qquad(\varepsilon\downarrow0)
$$
by the classical principal-value convergence (the zero-order term is odd and cancels, while the remainder is $O(|x-y|^{-d+1})$, integrable). On a fixed compact neighborhood of $K$ the functions $T_1^{(\varepsilon)}f$ are uniformly bounded (the possible logarithmic term from the linear part cancels by symmetry; the remainder and the far-field contribution are uniformly integrable), so dominated convergence applies. Hence the first term tends to
$$
\int_{\mathbb R^d}g(x)^2 f(x)\,\mathsf C_{d,1}|x|^{-1}f(x)\,dx
=\mathsf C_{d,1}\int_{\mathbb R^d}\frac{|u(x)|^2}{|x|}\,dx .
\tag{4.6}
$$
For the second term, because the truncated kernel is symmetric, averaging the integrand with its value after the substitution $x\leftrightarrow y$ gives
$$
\begin{aligned}
&\mathsf A_{d,1}\int\!\!\int_{|x-y|>\varepsilon}
f(x)f(y)g(x)\bigl(g(x)-g(y)\bigr)|x-y|^{-d-1}\,dx\,dy\\
&\qquad=\frac{\mathsf A_{d,1}}2\int\!\!\int_{|x-y|>\varepsilon}
f(x)f(y)\bigl|g(x)-g(y)\bigr|^2|x-y|^{-d-1}\,dx\,dy .
\end{aligned}
\tag{4.7}
$$
The right-hand side of (4.7) is nonnegative, and the integrand is majorized by
$C_K|x-y|^{-d+1}$ near the diagonal because $g\in C_c^\infty(\mathbb R^d\setminus\{0\})$ is Lipschitz and supported in $K$, so it is integrable; at infinity and near $y=0$ it is integrable as noted above. Letting $\varepsilon\downarrow0$ and using monotone convergence on (4.7) shows that the second term tends to the right-hand side of (4.3) with factor $\kappa\,\mathsf A_{d,1}/2$ (recall $q_c[u]=\kappa\langle u,T_1u\rangle-\kappa\mathsf C_{d,1}\int|u|^2/|x|$). Combining this with (4.6) proves (4.3). $\square$

### Corollary 2 (Strict positivity on the form core)

For every nonzero $u\in C_c^\infty(\mathbb R^d\setminus\{0\})$,
$$
q_c[u]>0.
\tag{4.8}
$$
Moreover, the only measurable functions $g$ satisfying
$$
\int_{\mathbb R^d}\int_{\mathbb R^d}|g(x)-g(y)|^2 f(x)f(y)|x-y|^{-d-1}\,dx\,dy=0
$$
are constants a.e.; such a constant belongs to $L^2(\mu)$ only if it is $0$.

#### Proof

The integrand in (4.3) is nonnegative and the kernel $f(x)f(y)|x-y|^{-d-1}$ is strictly positive for a.e. $(x,y)$. Hence $q_c[u]=0$ implies $g(x)=g(y)$ for a.e. $(x,y)$, so $g$ is constant a.e. Since $g=u/f$ has compact support and $f>0$ everywhere, that constant must be $0$, so $u=0$. This proves (4.8). If $g\in L^2(\mu)$ is a.e. equal to a constant $c$, then $\int|g|^2d\mu=|c|^2\mu(\mathbb R^d)$ and $\mu(\mathbb R^d)=\infty$ by (4.2), so $c=0$. $\square$

### Lemma 5 (Closedness of the weighted Dirichlet form)

Let $\mathcal E$ be the nonnegative extended-valued quadratic form on $L^2(\mu)$ defined by
$$
\mathcal E(g):=\frac{\kappa\mathsf A_{d,1}}2
\iint_{\mathbb R^d\times\mathbb R^d}
|g(x)-g(y)|^2 f(x)f(y)|x-y|^{-d-1}\,dx\,dy\in[0,\infty],
\tag{4.9}
$$
with domain $D(\mathcal E):=\{g\in L^2(\mu):\mathcal E(g)<\infty\}$. Then $\mathcal E$ is closed: if $g_n\in D(\mathcal E)$, $g_n\to g$ in $L^2(\mu)$, and $\mathcal E(g_n-g_m)\to0$, then $g\in D(\mathcal E)$ and $\mathcal E(g_n-g)\to0$.

#### Proof

Pass to a subsequence $n_k$ such that $\|g_{n_{k+1}}-g_{n_k}\|_{L^2(\mu)}\le2^{-k}$. Then $\sum_k\|g_{n_{k+1}}-g_{n_k}\|_{L^2(\mu)}<\infty$, so $g_{n_k}\to g$ $\mu$-a.e. (and also in $L^2(\mu)$). Fix $n$. Since $g_{n_k}-g_n\to g-g_n$ $\mu$-a.e., Fatou's lemma applied to the nonnegative integrand in (4.9) gives
$$
\mathcal E(g-g_n)
\le\liminf_{k\to\infty}\mathcal E(g_{n_k}-g_n)
\le \limsup_{m\to\infty}\mathcal E(g_m-g_n).
$$
The right-hand side tends to $0$ as $n\to\infty$ because $(g_n)$ is $\mathcal E$-Cauchy. Hence $\mathcal E(g-g_n)\to0$. In particular $\mathcal E(g)<\infty$ by the triangle inequality for the nonnegative form (or directly from $\mathcal E(g)\le2\mathcal E(g-g_n)+2\mathcal E(g_n)$), so $g\in D(\mathcal E)$. $\square$

### Theorem 2 (The Friedrichs operator at criticality)

Let $J:L^2(\mathbb R^d,dx)\to L^2(\mu)$ be the unitary map
$$
(Ju)(x):=\frac{u(x)}{f(x)} .
\tag{4.10}
$$
Then:

1. The form $q_c$ defined on $C_c^\infty(\mathbb R^d\setminus\{0\})$ by (4.3) is closable. Its closure agrees with the closed form $u\mapsto\mathcal E(Ju)$ restricted to the closure of $J(C_c^\infty(\mathbb R^d\setminus\{0\}))$ in $D(\mathcal E)$.
2. Let $H_c$ be the self-adjoint operator associated with this closure by the Friedrichs representation theorem. Then
   $$
   H_c\ge0,\qquad 0\text{ is not an eigenvalue of }H_c.
   \tag{4.11}
   $$
3. The spectrum of $H_c$ is
   $$
   \sigma(H_c)=[0,\infty).
   \tag{4.12}
   $$

#### Proof

The map $J$ is unitary because
$$
\int_{\mathbb R^d}|Ju(x)|^2\,d\mu(x)
=\int_{\mathbb R^d}\frac{|u(x)|^2}{f(x)^2}\,f(x)^2\,dx
=\int_{\mathbb R^d}|u(x)|^2\,dx .
$$
The form $q(u):=\mathcal E(Ju)$ with domain $D(q):=\{u\in L^2(dx):Ju\in D(\mathcal E)\}$ is closed: if $u_n\to u$ in $L^2(dx)$ and $q(u_n-u_m)=\mathcal E(Ju_n-Ju_m)\to0$, then $g_n:=Ju_n$ is Cauchy in $L^2(\mu)$ and in $\mathcal E$; by Lemma 5 it converges in $\mathcal E$ to some $g\in D(\mathcal E)$, and since $J$ is an isometry, $g=Ju$; hence $q(u_n-u)\to0$. On $C_c^\infty(\mathbb R^d\setminus\{0\})$, (4.3) says $q_c(u)=q(u)$. Therefore $q_c$ is closable (the restriction of a closed form to a linear subspace is closable: if $u_n\to0$ in $L^2$ and $q_c(u_n-u_m)\to0$, then $Ju_n\to0$ in $L^2(\mu)$ and is $\mathcal E$-Cauchy, so $\mathcal E(Ju_n)\to0$). This proves assertion 1.

The associated operator $H_c$ is nonnegative because $q_c\ge0$. If $H_cu=0$ for $u\in D(H_c)\subset D(q_c)$, then $q_c(u)=\langle u,H_cu\rangle=0$. By assertion 1, $u$ belongs to the closure of $C_c^\infty(\mathbb R^d\setminus\{0\})$ in the closed-form norm. Choose $u_n\in C_c^\infty(\mathbb R^d\setminus\{0\})$ with $u_n\to u$ in $L^2$ and $q_c(u_n-u)\to0$. Then $g_n:=Ju_n\to Ju$ in $L^2(\mu)$, and $\mathcal E(Ju_n-Ju)=q_c(u_n-u)\to0$. Also $q_c(u)=\lim_n q_c(u_n)=\lim_n\mathcal E(Ju_n)$. Since $\mathcal E(Ju)=q_c(u)=0$, Lemma 5 applied to the sequence $g_n=Ju_n$ (whose $\mathcal E$-limit is $Ju$) gives $\mathcal E(Ju_n-Ju)\to0$ and hence $\mathcal E(Ju)=0$. By Corollary 2, $Ju=c$ a.e. for a constant $c$; since $Ju\in L^2(\mu)$ and $\mu(\mathbb R^d)=\infty$, $c=0$, so $u=0$ in $L^2$. Thus (4.11) holds.

For $\sigma(H_c)=[0,\infty)$: nonnegativity gives $\sigma(H_c)\subset[0,\infty)$. The reverse inclusion has two parts.

* $0\in\sigma(H_c)$: take $G\in C_c^\infty(\mathbb R)$ with $0\le G\le1$, equal to $1$ on $[0,1]$, supported in $[-1,2]$, and set $G_R(u):=G(u-\log R)$ for $R>1$. Then $u_R(x):=f(x)G_R(\log|x|)\in C_c^\infty(\mathbb R^d\setminus\{0\})$. By the change of variables $x=Rz$, $y=Rw$ in (4.3) and $f(Rz)=R^{-(d-1)/2}f(z)$, one has
  $$
  q_c(u_R)=\text{const}(G)\quad\text{independent of }R>1,
  \qquad
  \|u_R\|_2^2=\sigma_{d-1}\int G(u)^2e^{u+\log R}\,du
  =R\,\sigma_{d-1}\int G(u)^2e^u\,du .
  $$
  Hence $q_c(u_R)/\|u_R\|_2^2\to0$, so $\inf\sigma(H_c)=0$ and $0\in\sigma(H_c)$.
* Every $E>0$ belongs to $\sigma(H_c)$: choose $\psi\in C_c^\infty(\mathbb R^d)$ with $\|\psi\|_2=1$. By (1.4), $K_1(U_t\psi)=tK_1(\psi)$. Choose $t>0$ so that $\kappa K_1(U_t\psi)=E$. Let $\psi_R(x):=(U_t\psi)(x-Re_1)$ for $R>2$. Then $\|\psi_R\|_2=1$, $\psi_R\rightharpoonup0$ weakly in $L^2$ as $R\to\infty$, and
  $$
  q_c[\psi_R]
  =\kappa K_1(U_t\psi)-\kappa\mathsf C_{d,1}\int_{\mathbb R^d}\frac{|(U_t\psi)(x-Re_1)|^2}{|x|}\,dx
  \longrightarrow E,
  $$
  because the support of $U_t\psi$ is contained in a fixed ball of radius $M$, so for $R>M$ the denominator satisfies $|x|\ge R-M$ on the support, and the potential term is bounded by $\kappa\mathsf C_{d,1}(R-M)^{-1}\to0$. By the standard form Weyl criterion (a bounded sequence $\psi_R$ with $\|\psi_R\|=1$, $\psi_R\rightharpoonup0$, and $q_c[\psi_R]\to E$ implies $E\in\sigma(H_c)$), $E\in\sigma(H_c)$.

Thus $\sigma(H_c)=[0,\infty)$. $\square$

---

## 5. Threshold resolvent scaling and logarithmic divergence

### Theorem 3 (Resolvent at $0$)

Let $d\ge2$, $\kappa>0$, and let $H_c$ be the self-adjoint operator of Theorem 2. Then:

1. **Exact operator norm:**
   $$
   \|(H_c+\varepsilon)^{-1}\|=\frac1\varepsilon,\qquad \varepsilon>0.
   \tag{5.1}
   $$
2. **Exact dilation covariance:** with $(U_t\psi)(x)=t^{d/2}\psi(tx)$,
   $$
   U_t^{-1}(H_c+\varepsilon)^{-1}U_t
   =\frac1t\left(H_c+\frac{\varepsilon}{t}\right)^{-1},
   \qquad t>0,
   \tag{5.2}
   $$
   equivalently
   $$
   (H_c+\varepsilon)^{-1}
   =\varepsilon^{-1}U_\varepsilon(H_c+1)^{-1}U_\varepsilon^{-1}.
   \tag{5.3}
   $$
3. **Logarithmic threshold lower bound:** let $\varphi\in C_c^\infty(\mathbb R^d)$ be real with
   $A_\varphi:=\int_{\mathbb R^d}\varphi(x)f(x)\,dx\ne0$. Then for every sufficiently small $\varepsilon>0$,
   $$
   \bigl\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\bigr\rangle
   \ge
   \frac{A_\varphi^2\log(1/\varepsilon)}
   {8\bigl(4K_d\mathfrak I_d+\sigma_{d-1}\bigr)},
   \tag{5.4}
   $$
   where
   $$
   K_d:=\frac{\kappa\mathsf A_{d,1}}2\,\sigma_{d-1},
   \qquad
   \Phi_d(w):=e^{(d+1)w/2}\int_{\mathbb S^{d-1}}|e^w e_1-\eta|^{-d-1}\,d\sigma(\eta),
   \qquad
   \mathfrak I_d:=\int_{-\infty}^{\infty}w^2\Phi_d(w)\,dw .
   \tag{5.5}
   $$
   The constant $\mathfrak I_d$ is finite; for $d=3$,
   $$
   \Phi_3(w)=\frac{\pi}{\sinh^2 w},\qquad \mathfrak I_3=\frac{\pi^3}{3}.
   \tag{5.6}
   $$
4. **Contrast with the free operator:** for every $\varphi\in C_c^\infty(\mathbb R^d)$ and $d\ge2$,
   $$
   \lim_{\varepsilon\downarrow0}
   \bigl\langle\varphi,(T_1+\varepsilon)^{-1}\varphi\bigr\rangle
   =\int_{\mathbb R^d}\frac{|\widehat\varphi(\xi)|^2}{|\xi|}\,d\xi<\infty.
   \tag{5.7}
   $$

#### Proof of (5.1) and (5.2)

By Theorem 2, $\sigma(H_c)=[0,\infty)$. For a self-adjoint operator and $\varepsilon>0$,
$\|(H_c+\varepsilon)^{-1}\|=\operatorname{dist}(-\varepsilon,\sigma(H_c))^{-1}=\varepsilon^{-1}$, giving (5.1).

For (5.2), (1.4) gives $U_t^{-1}(H_c+\varepsilon)U_t=tH_c+\varepsilon=t(H_c+\varepsilon/t)$. Inverting both sides yields
$$
U_t^{-1}(H_c+\varepsilon)^{-1}U_t
=\frac1t\left(H_c+\frac{\varepsilon}{t}\right)^{-1}.
$$
Putting $t=\varepsilon$ yields (5.3). $\square$

### Radial reduction and the constant $\mathfrak I_d$

We need two elementary lemmas.

#### Lemma 6 (Radial form in logarithmic coordinates)

Let $G\in C_c^\infty(\mathbb R)$, and let $g(x):=G(\log|x|)$. Then $g\in C_c^\infty(\mathbb R^d\setminus\{0\})$, and
$$
\int_{\mathbb R^d}\int_{\mathbb R^d}(g(x)-g(y))^2 f(x)f(y)|x-y|^{-d-1}\,dx\,dy
=\sigma_{d-1}\int_{-\infty}^{\infty}\int_{-\infty}^{\infty}
\bigl(G(u)-G(v)\bigr)^2\Phi_d(u-v)\,du\,dv .
\tag{5.8}
$$

##### Proof

Write $x=r\theta$, $y=s\eta$, $r,s>0$, $\theta,\eta\in\mathbb S^{d-1}$. By rotational invariance,
$$
\int_{\mathbb S^{d-1}}\int_{\mathbb S^{d-1}}|r\theta-s\eta|^{-d-1}\,d\theta\,d\eta
=\sigma_{d-1}\,J_d(r,s),
$$
where
$$
J_d(r,s):=\int_{\mathbb S^{d-1}}|r e_1-s\eta|^{-d-1}\,d\eta .
$$
Since $|r e_1-s\eta|=s|(r/s)e_1-\eta|$, we have
$J_d(r,s)=s^{-d-1}J_d(e^{u-v},1)$ with $u=\log r$, $v=\log s$. Also
$$
f(x)f(y)\,dx\,dy
=r^{-(d-1)/2}s^{-(d-1)/2}\,r^{d-1}dr\,s^{d-1}ds\,d\theta\,d\eta
=(rs)^{(d-1)/2}dr\,ds\,d\theta\,d\eta .
$$
With $r=e^u$, $s=e^v$, we have $dr\,ds=e^{u+v}du\,dv$, $(rs)^{(d-1)/2}=e^{(d-1)(u+v)/2}$, so the product of the radial powers is
$e^{(d+1)(u+v)/2}$. Multiplying by $s^{-d-1}=e^{-(d+1)v}$ gives
$$
e^{(d+1)(u-v)/2}J_d(e^{u-v},1)=\Phi_d(u-v).
$$
Integrating over the angular variables produces the factor $\sigma_{d-1}$, and (5.8) follows. $\square$

#### Lemma 7 (Bounds on $\Phi_d$ and finiteness of $\mathfrak I_d$)

For $d\ge2$, the function $\Phi_d$ is even, strictly positive on $\mathbb R\setminus\{0\}$, and there is a finite constant $C_d>0$ such that
$$
0<\Phi_d(w)\le C_d
\begin{cases}
|w|^{-2}, & 0<|w|\le1,\\[2mm]
e^{-(d+1)|w|/2}, & |w|\ge1.
\end{cases}
\tag{5.9}
$$
In particular,
$$
\mathfrak I_d:=\int_{-\infty}^{\infty}w^2\Phi_d(w)\,dw<\infty.
\tag{5.10}
$$
Moreover, for $d=3$,
$$
\Phi_3(w)=\frac{\pi}{\sinh^2 w},\qquad \mathfrak I_3=\frac{\pi^3}{3}.
\tag{5.11}
$$

##### Proof

Evenness follows from the definition and the symmetry $J_d(r,s)=J_d(s,r)$ together with homogeneity of degree $-(d+1)$:
$$
\Phi_d(-w)=e^{-(d+1)w/2}J_d(e^{-w},1)
=e^{-(d+1)w/2}e^{(d+1)w}J_d(e^{w},1)=\Phi_d(w).
$$
For $|w|\le1$, put $t=e^w\in[e^{-1},e]$. Using spherical coordinates around $e_1$,
$$
|t e_1-\eta|^2=(t-1)^2+2t(1-\cos\theta)\ge (t-1)^2+c_d\theta^2
$$
on $\theta\in[0,\pi]$ with $c_d>0$ (since $1-\cos\theta\ge c\theta^2$ for a fixed $c>0$). Hence, with $\delta=|t-1|$,
$$
J_d(t,1)\le C_d'\int_0^\pi\bigl(\delta^2+c_d\theta^2\bigr)^{-(d+1)/2}\theta^{d-2}\,d\theta
\le C_d''\delta^{-2}.
$$
Since $\delta=|e^w-1|\ge c|w|$ for $|w|\le1$ and $e^{(d+1)w/2}$ is bounded there, $\Phi_d(w)\le C_d|w|^{-2}$.

For $w\ge1$, $t=e^w\ge e$ and $|te_1-\eta|\ge t-1$ for all $\eta\in\mathbb S^{d-1}$, hence
$$
0<\Phi_d(w)\le \sigma_{d-1}e^{(d+1)w/2}(e^w-1)^{-(d+1)}\le C_d e^{-(d+1)w/2}.
$$
For $w\le-1$, $t=e^w\le e^{-1}$ and $|te_1-\eta|\ge1-t\ge1-e^{-1}>0$, hence
$\Phi_d(w)\le \sigma_{d-1}(1-e^{-1})^{-(d+1)}e^{(d+1)w/2}=C_d e^{-(d+1)|w|/2}$. This proves (5.9) and (5.10).

For $d=3$, $J_3(t,1)=4\pi/(t^2-1)^2$ (integrate $(t^2+1-2t\cos\theta)^{-2}$ over the sphere). Then
$$
\Phi_3(w)=e^{2w}\,\frac{4\pi}{(e^{2w}-1)^2}
=\frac{\pi}{\sinh^2 w}.
$$
Finally,
$$
\mathfrak I_3
=2\pi\int_0^\infty\frac{w^2}{\sinh^2 w}\,dw
=2\pi\cdot\frac{\pi^2}{6}
=\frac{\pi^3}{3},
$$
where $\int_0^\infty w^2/\sinh^2 w\,dw=\pi^2/6$ follows by two integrations by parts (as checked numerically in `verify.py`). $\square$

#### Lemma 8 (Energy bound for Lipschitz profiles in log-radius)

Let $G\in C_c^\infty(\mathbb R)$ be real. Then
$$
\int_{-\infty}^{\infty}\int_{-\infty}^{\infty}
\bigl(G(u)-G(v)\bigr)^2\Phi_d(u-v)\,du\,dv
\le \mathfrak I_d\int_{-\infty}^{\infty}|G'(s)|^2\,ds.
\tag{5.12}
$$
More generally, (5.12) holds for any real Lipschitz function $G$ with compact support.

##### Proof

By the Cauchy–Schwarz inequality,
$$
\bigl(G(u)-G(v)\bigr)^2
=\left(\int_v^u G'(s)\,ds\right)^2
\le |u-v|\int_v^u |G'(s)|^2\,ds .
$$
Since $\Phi_d\ge0$,
$$
\begin{aligned}
&\iint (G(u)-G(v))^2\Phi_d(u-v)\,du\,dv\\
&\quad\le \int_{-\infty}^{\infty}\!\!\int_{-\infty}^{\infty}
|u-v|\,\Phi_d(u-v)\int_v^u |G'(s)|^2\,ds\,du\,dv .
\end{aligned}
$$
For $u>v$, write $w=u-v>0$ and interchange the order of integration over $u,v$ and $s$: for fixed $s$ and $w>0$, the condition $v\le s\le u=v+w$ is $v\in[s-w,s]$, of length $w$. The integral over $u>v$ equals therefore
$$
\int_0^\infty w^2\Phi_d(w)\,dw\int_{-\infty}^{\infty}|G'(s)|^2\,ds
=\frac{\mathfrak I_d}{2}\int|G'(s)|^2\,ds .
$$
The region $u<v$ is identical by symmetry, giving (5.12). $\square$

### Proof of the logarithmic lower bound (5.4)

Let $\varphi\in C_c^\infty(\mathbb R^d)$ be real and pick $0<\varepsilon<1$ small. Write
$$
L:=\frac12\log\frac1\varepsilon,\qquad
R:=R_L:=\frac{1}{\varepsilon L}=\frac{e^{2L}}{L},\qquad
b_L:=\log R-L=L-\log L .
$$
For $L$ large enough (depending on $\operatorname{supp}\varphi$) we have $b_L\ge \log(2M)$, where $\varphi$ is supported in the ball $B(0,M)$ (if $M<1$, replace $M$ by $2$). Choose a function $G_L\in C_c^\infty(\mathbb R)$ with
$$
0\le G_L\le1,\qquad
G_L=1\text{ on }[0,b_L],\qquad
\operatorname{supp}G_L\subset[-L,b_L+L],
\qquad
\int_{-\infty}^{\infty}|G_L'(u)|^2\,du\le\frac4L .
\tag{5.13}
$$
Such $G_L$ exists: start with the piecewise linear function equal to $0$ on $(-\infty,-L]$, $1+u/L$ on $[-L,0]$, $1$ on $[0,b_L]$, $1-(u-b_L)/L$ on $[b_L,b_L+L]$, and $0$ afterwards; its derivative has squared integral $2/L$. Convolve with a mollifier of width $\delta_L\ll1$ after slightly enlarging the support and slightly shifting the plateau inward; Young's inequality does not increase the $L^2$ norm of the derivative, and the factor $4/L$ leaves room for the small smoothing corrections.

Set
$$
u_L(x):=f(x)\,G_L(\log|x|)\in C_c^\infty(\mathbb R^d\setminus\{0\}).
$$
Because $G_L\le1$ and $\operatorname{supp}G_L\subset[-L,b_L+L]$,
$$
\|u_L\|_2^2
=\int_{\mathbb R^d}|f(x)G_L(\log|x|)|^2\,dx
=\sigma_{d-1}\int_{-\infty}^{\infty}G_L(u)^2e^u\,du
\le \sigma_{d-1}\int_{-\infty}^{b_L+L}e^u\,du
=\sigma_{d-1}e^{b_L+L}
=\frac{\sigma_{d-1}}{\varepsilon L}.
\tag{5.14}
$$
By Lemma 6 and Lemma 8,
$$
\begin{aligned}
q_c[u_L]
&=K_d\int\!\!\int \bigl(G_L(u)-G_L(v)\bigr)^2\Phi_d(u-v)\,du\,dv\\
&\le K_d\,\mathfrak I_d\int |G_L'(u)|^2\,du
\le \frac{4K_d\mathfrak I_d}{L}.
\end{aligned}
\tag{5.15}
$$
Finally, as $L\to\infty$, $G_L(\log|x|)\to1$ for every fixed $x\ne0$: for $|x|\ge1$, $\log|x|\ge0$ and eventually $\log|x|\le b_L$, while for $|x|<1$, $\log|x|\in(-L,0)$ eventually and $G_L(\log|x|)=1+\log|x|/L\to1$. Since $|f\varphi|\in L^1(\mathbb R^d)$ (near $0$, $f\in L^1_{\mathrm{loc}}$ because $\beta_0=(d-1)/2<d$; at infinity $\varphi$ vanishes), dominated convergence gives
$$
\langle\varphi,u_L\rangle
=\int_{\mathbb R^d}\varphi(x)f(x)G_L(\log|x|)\,dx
\longrightarrow A_\varphi:=\int_{\mathbb R^d}\varphi(x)f(x)\,dx .
\tag{5.16}
$$
Thus for all sufficiently large $L$ (i.e. all sufficiently small $\varepsilon$),
$\langle\varphi,u_L\rangle\ge A_\varphi/2$ after replacing $\varphi$ by $-\varphi$ if necessary (or, for a lower bound, use $|\langle\varphi,u_L\rangle|\ge|A_\varphi|/2$ and choose the sign of the trial multiple).

We now use the variational identity for the resolvent form of a nonnegative self-adjoint operator:
$$
\bigl\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\bigr\rangle
=\sup_{v\in D(q_c)}
\Bigl(2\langle\varphi,v\rangle-q_c[v]-\varepsilon\|v\|_2^2\Bigr).
\tag{5.17}
$$
Indeed, for $v\in D(q_c)$ and $v_\varepsilon:=(H_c+\varepsilon)^{-1}\varphi$,
$$
q_c(v)+\varepsilon\|v\|_2^2-2\langle\varphi,v\rangle
=\langle v-v_\varepsilon,(H_c+\varepsilon)(v-v_\varepsilon)\rangle
-\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\rangle\ge
-\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\rangle,
$$
and equality is attained at $v=v_\varepsilon$.

Insert the trial function $v=c\,u_L$ with $c\ge0$ (taking the sign of $u_L$ so that $\langle\varphi,u_L\rangle>0$). From (5.13)--(5.15),
$$
\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\rangle
\ge \sup_{c\ge0}\left(2c\langle\varphi,u_L\rangle
-c^2\left[\frac{4K_d\mathfrak I_d}{L}
+\frac{\sigma_{d-1}}{L}\right]\right)
=\frac{\langle\varphi,u_L\rangle^2 L}{4K_d\mathfrak I_d+\sigma_{d-1}} .
$$
Using $\langle\varphi,u_L\rangle\ge |A_\varphi|/2$ and $L=\tfrac12\log(1/\varepsilon)$ yields
$$
\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\rangle
\ge \frac{A_\varphi^2 L}{4(4K_d\mathfrak I_d+\sigma_{d-1})}
=\frac{A_\varphi^2\log(1/\varepsilon)}
{8(4K_d\mathfrak I_d+\sigma_{d-1})},
$$
which is (5.4). $\square$

### Proof of the free-operator contrast (5.7)

For the free self-adjoint operator $T_1\ge0$, the spectral theorem and the Fourier multiplier representation give, for $\varphi\in C_c^\infty(\mathbb R^d)$,
$$
\bigl\langle\varphi,(T_1+\varepsilon)^{-1}\varphi\bigr\rangle
=\int_{\mathbb R^d}\frac{|\widehat\varphi(\xi)|^2}{|\xi|+\varepsilon}\,d\xi .
$$
The integrand increases monotonically to $|\widehat\varphi(\xi)|^2/|\xi|$ as $\varepsilon\downarrow0$. This limit is integrable: near $\xi=0$, $|\widehat\varphi(\xi)|\le\|\varphi\|_1$, so $|\widehat\varphi(\xi)|^2/|\xi|\le\|\varphi\|_1^2|\xi|^{-1}$, and $\xi\mapsto|\xi|^{-1}$ is integrable near $0$ in dimension $d\ge2$; for $|\xi|>1$, $\widehat\varphi$ is rapidly decreasing while $|\xi|^{-1}$ is bounded. Monotone convergence gives (5.7). $\square$

---

## 6. Numerical verification

`verify.py` uses only `numpy`, `scipy`, `sympy`, and `mpmath` and is deterministic. It checks:

1. The equality $c_d(\beta_0)=\mathsf C_{d,1}$ for $d=2,3,4,5,6,7$, exact special values ($d=3$: $2/\pi$, $d=5$: $\pi/2$), the symmetry $c_d(d-1-\beta)=c_d(\beta)$, the limits at the endpoints, strict monotonicity on $(0,\beta_0)$ and strict decrease on $(\beta_0,d-1)$, and the maximum property (2.5).
2. The homogeneous Fourier constant $a_d(\beta)$ in (2.1) via the Gaussian pairing identity
   $$
   \int_{\mathbb R^d}|x|^{-\beta}e^{-t|x|^2}\,dx
   =\int_{\mathbb R^d}a_d(\beta)|\xi|^{\beta-d}(2t)^{-d/2}e^{-|\xi|^2/(4t)}\,d\xi,
   $$
   and the power action (2.2) via the Gaussian pairing
   $$
   \int_{\mathbb R^d}|x|^{-\beta}T_1(e^{-t|x|^2})(x)\,dx
   =c_d(\beta)\int_{\mathbb R^d}|x|^{-\beta-1}e^{-t|x|^2}\,dx .
   $$
   Both sides are reduced to Gamma values, so the checks are exact up to high-precision arithmetic.
3. The critical identity (3.4) in $d=3$ and $d=4$ (including the exact constants $1/\pi^2$ and $\Gamma(5/2)/\pi^{5/2}$ for $\mathsf A_{d,1}$), and the statement $f\in L^2_{\mathrm{loc}}\setminus L^2$ by direct quadrature of truncated integrals.
4. The ground-state identity (4.3) numerically in $d=3$ for a compactly supported smooth logarithmic profile: both sides are evaluated by 2D Gauss–Legendre quadrature in logarithmic coordinates, with the diagonal limit handled analytically; the agreement is checked to a fixed tolerance.
5. The closed formulas $\Phi_3(w)=\pi/\sinh^2 w$ and $\mathfrak I_3=\pi^3/3$, and the energy inequality (5.12) on a test profile.
6. The variational lower bound (5.4) on the logarithmic growth: for a concrete test $\varphi$ and decreasing $\varepsilon$, the trial-function lower bound is verified to increase like $\log(1/\varepsilon)$ and to be positive.
7. The free-operator limit (5.7): the integral $\int|\widehat\varphi|^2/(|\xi|+\varepsilon)$ is numerically checked to converge to the finite value $\int|\widehat\varphi|^2/|\xi|$.

The full numerical output is saved in `verification_output.txt`, ending with `ALL CHECKS PASSED`.

---

## 7. Remaining open points (not claimed here)

The following finer questions are not settled in this report:

1. **Matching upper bound and exact coefficient for the resolvent form.** The lower bound (5.4) shows at least logarithmic divergence. Whether
   $\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\rangle\asymp\log(1/\varepsilon)$,
   and whether the exact coefficient is proportional to $|A_\varphi|^2$, require a full threshold analysis of the weighted Dirichlet form in logarithmic coordinates.
2. **Off-diagonal resolvent kernel asymptotics as $\varepsilon\downarrow0$.** The scaling identity (5.2) fixes the kernel up to the behaviour of $(H_c+1)^{-1}$ at small arguments; a pointwise asymptotic formula for the kernel is not established here.
3. **Uniqueness among all homogeneous distributional solutions with angular dependence.** Proposition 1 classifies homogeneous radial power profiles. A spherical-harmonic analysis of all homogeneous solutions of $H_cu=0$ is not attempted.
4. **Absolute continuity of $H_c$ on $(0,\infty)$.** The spectrum is identified as the set $[0,\infty)$; possible embedded eigenvalues and the absolutely continuous nature of the spectrum are left aside.
