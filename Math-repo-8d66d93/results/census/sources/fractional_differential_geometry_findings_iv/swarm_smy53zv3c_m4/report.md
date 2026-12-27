# Linearized convexity preservation and a nonlinear minimum-curvature criterion for spectral fractional curve shortening

**Member:** `m4` — **swarm:** `smy53zv3c` — **direction:** `d7` (target DG8, Part III).
**Status.** Complete, self-contained proofs of two narrow results with explicit constants; deterministic verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made; classical, archived and new material are separated in `sources.md`.

---

## 0. Result in one page

Let \(0<\alpha<1\) and let \(X:\mathbb T\to\mathbb R^2\) be a smooth regular closed curve with induced metric \(g_X\), nonnegative Laplace--Beltrami operator \(\mathcal L_{g_X}=-\Delta_{g_X}\), and spectral fractional power \(\mathcal L_{g_X}^{\alpha}=(-\Delta_{g_X})^{\alpha}\). Consider the spectral fractional curve-shortening flow of Part III of the archive,
\[
\partial_t X = -(-\Delta_{g_X})^{\alpha}X,
\tag{0.1}
\]
and let \(\kappa\) be its signed curvature (positive for a counterclockwise convex curve). The archived Part III open point 3 asks whether the flow preserves convexity; Part III supplied the exact circle solution and every linearized Fourier multiplier \(\mu_m(\alpha)\) at the round circle, but left convexity preservation open.

We prove:

1. **Linearized convexity preservation at the round circle (Theorem A).** In the first variation around a round circle, the scale-invariant curvature \(q=R\kappa\) has the exact linearization
   \[
   q^{\mathrm{lin}}(\theta,\tau)
   =1+\varepsilon\sum_{|m|\ge 2}(m^2-1)h_m\,e^{\nu_m(\alpha)\tau}e^{im\theta},
   \qquad \nu_m(\alpha):=1+\mu_m(\alpha),
   \qquad \tau=\log\frac{R_0}{R(t)},
   \tag{0.2}
   \]
   for a zero-mean, zero-first-harmonic radial shape perturbation \(h(\theta)=\sum_{|m|\ge2}h_m e^{im\theta}\). All multipliers satisfy
   \[
   \nu_m(\alpha)\le \nu_2(\alpha)=-\frac{3^{2\alpha}-1}{4}
   =-\lambda_\alpha<0
   \qquad(m\ge2),
   \tag{0.3}
   \]
   and hence, with the explicit Sobolev constant
   \[
   S:=\sum_{|m|\ge2}\frac1{1+m^2}=\pi\coth\pi-2,
   \qquad \|f\|_{H^1}^2:=\sum_{m\in\mathbb Z}(1+m^2)|f_m|^2,
   \tag{0.4}
   \]
   one has
   \[
   \|q_1(\tau)\|_{H^1}\le e^{-\lambda_\alpha\tau}\|q_1(0)\|_{H^1},
   \qquad
   \|q_1(\tau)\|_{L^\infty}\le \sqrt S\,e^{-\lambda_\alpha\tau}\|q_1(0)\|_{H^1},
   \tag{0.5}
   \]
   where \(q_1(\theta,\tau)=\sum_{|m|\ge2}(m^2-1)h_m e^{\nu_m(\alpha)\tau}e^{im\theta}\), \(\nu_m(\alpha)=1+\mu_m(\alpha)\). Consequently, if
   \[
   \varepsilon\,\|q_1(0)\|_{H^1}<\frac15,
   \tag{0.6}
   \]
   then the initial polar curve \(r=(1+\varepsilon h)\) is strictly convex, \(q^{\mathrm{lin}}(\theta,\tau)>0\) for all \(\theta,\tau\ge0\), and
   \[
   q^{\mathrm{lin}}(\theta,\tau)\ge 1-\varepsilon\sqrt S\,\|q_1(0)\|_{H^1}e^{-\lambda_\alpha\tau}
   \longrightarrow 1
   \tag{0.7}
   \]
   uniformly in \(\theta\). Thus the exact first variation around the round circle contains no nonconvex perturbation: every shape mode with \(|m|\ge2\) is strictly damped, the modes \(m=0,1\) are only scaling and translation, and the linearized curvature stays in the convex cone for small smooth perturbations.

2. **A nonlinear curvature identity and a one-step minimum-curvature criterion (Theorem B).** For every smooth solution of (0.1) with \(0<\alpha<1\), let \(s\) be arclength, \(L\) the length, \(\phi\) a tangent angle (\(\phi_s=\kappa\)), and let \(K_{\alpha,L}(\cdot)>0\) be the positive spectral-fractional jump kernel of the circle of circumference \(L\) defined in (3.4) below. Then pointwise
   \[
   \boxed{\;
   \partial_t\kappa(s)
   =\int_0^L K_{\alpha,L}(s-s')
   \Bigl[\kappa(s)+\bigl(\kappa(s')-2\kappa(s)\bigr)\cos\bigl(\phi(s')-\phi(s)\bigr)\Bigr]\,ds' .
   \;}
   \tag{0.8}
   \]
   If the curve is strictly convex and \(M:=\max\kappa\le 2m:=2\min\kappa\), then at every point \(s_0\) where \(\kappa(s_0)=m\),
   \[
   \partial_t\kappa(s_0)
   \ge \int_0^L K_{\alpha,L}(s_0-s')\bigl(\kappa(s')-m\bigr)\,ds'
   =-\mathcal L_{g}^{\alpha}(\kappa-m)(s_0)>0
   \tag{0.9}
   \]
   for every non-circular curve. Hence inside the curvature-ratio regime \(M\le2m\) the minimum curvature cannot decrease; in particular any first loss of convexity of a smooth solution must occur only after the ratio \(M/m\) has left the regime \(M\le2m\).

The proofs are elementary once the archived circle linearization and the subordination representation of the spectral fractional Laplacian on a one-dimensional closed curve are used. The nonlinear identity (0.8) is new and also verifies the linearized signs independently.

**What is not claimed.** We do not claim global short-time existence for non-circular curves, nor global nonlinear convergence to a circle, nor that \(M\le2m\) is invariant for all time. Theorem A is a complete theorem about the exact linearization at the round circle; Theorem B is an exact pointwise identity valid for every smooth solution together with the one-step criterion (0.9). See §4.

---

## 1. Conventions and archived inputs

Let \(\mathbb T=\mathbb R/(2\pi\mathbb Z)\). For a smooth regular closed curve \(X:\mathbb T\to\mathbb R^2\) we write
\[
w_X(\theta):=|\partial_\theta X(\theta)|>0,\qquad
g_X=w_X^2\,d\theta^2,\qquad ds_X=w_X\,d\theta .
\tag{1.1}
\]
The scalar Laplace--Beltrami operator is
\[
\Delta_{g_X}f=\frac1{w_X}\partial_\theta\!\left(\frac1{w_X}\partial_\theta f\right)
=\frac{f_{\theta\theta}}{w_X^2}-\frac{w_{X,\theta}}{w_X^3}f_\theta .
\tag{1.2}
\]
It is symmetric and nonpositive on \(L^2(\mathbb T,w_X\,d\theta)\) with constants as kernel. For \(\alpha>0\) the nonnegative spectral fractional power is
\[
(-\Delta_{g_X})^\alpha f
=\sum_{\lambda_j>0}\lambda_j^\alpha\langle f,\phi_j\rangle_{L^2(ds_X)}\phi_j,
\tag{1.3}
\]
constants being sent to zero. We abbreviate \(\mathcal L_{g_X}=-\Delta_{g_X}\). Equation (0.1) is \(\partial_tX=(-\Delta_{g_X})^\alpha X\).

We use the following results of Part III of the archived volume (`results/fractional_differential_geometry_findings.tex`, member `m2`, swarm `smy3n6sgg`) as **inputs**, not as new statements:

* **Archived Proposition 3.1 (scaling covariance).** If \(X\) solves (0.1) and \(\lambda>0\), then \(\widetilde X(t,\theta)=\lambda X(\lambda^{-2\alpha}t,\theta)\) solves (0.1). Equivalently, with
  \[
  F(X):=-(-\Delta_{g_X})^\alpha X,
  \tag{1.4}
  \]
  one has
  \[
  F(\lambda X)=\lambda^{1-2\alpha}F(X).
  \tag{1.5}
  \]
* **Archived Theorem 4.1 (evolving circles).** For the circle \(X(t,\theta)=R(t)e^{i\theta}\),
  \[
  \dot R=-R^{1-2\alpha},\qquad
  R(t)^{2\alpha}=R_0^{2\alpha}-2\alpha t,\qquad
  T_\alpha(R_0)=\frac{R_0^{2\alpha}}{2\alpha}.
  \tag{1.6}
  \]
* **Archived Theorem 5.1 (linearized normal spectrum at the unit circle).** For a real radial perturbation \(X_\varepsilon(\theta)=(1+\varepsilon h(\theta))e^{i\theta}\) with \(h(\theta)=\cos(m\theta)\), or \(h(\theta)=\sin(m\theta)\), the radial component of \(F(X_\varepsilon)\) is
  \[
  \operatorname{Re}\!\bigl(F(X_\varepsilon)\overline{e^{i\theta}}\bigr)
  =-1+\varepsilon\,\mu_m(\alpha)h(\theta)+O(\varepsilon^2),
  \tag{1.7}
  \]
  where
  \[
  \mu_0(\alpha)=2\alpha-1,\qquad \mu_1(\alpha)=0,
  \qquad
  \mu_m(\alpha)=-\frac{(m-1)(m+1)^{2\alpha}+(m+1)(m-1)^{2\alpha}}{2m}
  \quad(m\ge2).
  \tag{1.8}
  \]
  For general finite trigonometric \(h\) with radial Fourier modes, (1.7) is linear in \(h\) with the corresponding multipliers \(\mu_m(\alpha)\).
* **Archived Corollary 5.2.** For every \(0<\alpha\le1\) and \(m\ge2\), \(\mu_m(\alpha)<0\), and \(\mu_m(1)=1-m^2\), \(\mu_m(\tfrac12)=-(m-\frac1m)\).

The archived open point we address is Part III, open point 3: whether a fractional-order analogue preserves convexity, in particular near a round circle.

---

## 2. Linearized convexity preservation at the round circle

### 2.1 Scaling coordinates

Let \(R_0>0\) and let \(R(t)=(R_0^{2\alpha}-2\alpha t)^{1/(2\alpha)}\) be the circle solution (1.6). Put
\[
\tau:=\int_0^t R(s)^{-2\alpha}\,ds=-\log\frac{R(t)}{R_0}\in[0,\infty).
\tag{2.1}
\]
Since \(\dot R=-R^{1-2\alpha}\), we have \(dR/d\tau=-R\), hence \(R(\tau)=R_0e^{-\tau}\); \(\tau\to\infty\) corresponds to extinction time \(T_\alpha(R_0)\). All linearized shape multipliers at radius \(R(t)\) are those at the unit circle multiplied by \(R(t)^{-2\alpha}\), because of (1.5). In the variable \(\tau\) this factor is absorbed:
\[
\frac{d\tau}{dt}=R(t)^{-2\alpha}.
\tag{2.2}
\]

### 2.2 Exact first variation of the relative curvature

Let \(h\in C^\infty(\mathbb T;\mathbb R)\) have real Fourier expansion
\[
h(\theta)=\sum_{m\in\mathbb Z}h_m e^{im\theta},\qquad h_{-m}=\overline{h_m},
\tag{2.3}
\]
and assume first \(h_0=h_1=h_{-1}=0\) (the modes \(m=0\) and \(|m|=1\) are absorbed into radius and translation below). For a scale parameter \(\varepsilon\) define the polar graph
\[
r_\varepsilon(\theta,t)=R(t)\bigl(1+\varepsilon h(\theta,\tau)\bigr),
\qquad
X_\varepsilon=r_\varepsilon e^{i\theta}.
\tag{2.4}
\]

For a polar graph \(r(\theta)>0\), the signed curvature is
\[
\kappa(\theta)=\frac{r^2+2r_\theta^2-r r_{\theta\theta}}{(r^2+r_\theta^2)^{3/2}}.
\tag{2.5}
\]
We define the scale-invariant relative curvature
\[
q(\theta):=R(t)\,\kappa(\theta).
\tag{2.6}
\]

**Proposition 2.1 (first variation of relative curvature).** For the family (2.4), uniformly in \(\theta\),
\[
q^\varepsilon(\theta,t)
=1-\varepsilon\bigl(h(\theta,\tau)+h_{\theta\theta}(\theta,\tau)\bigr)+O(\varepsilon^2),
\tag{2.7}
\]
and in Fourier modes
\[
q^\varepsilon(\theta,t)
=1+\varepsilon\sum_{|m|\ge2}(m^2-1)h_m(\tau)e^{im\theta}+O(\varepsilon^2).
\tag{2.8}
\]

**Proof.** Set \(u=\varepsilon h\). From (2.5),
\[
q^\varepsilon
=\frac{(1+u)^2+2u_\theta^2-(1+u)u_{\theta\theta}}
        {\bigl((1+u)^2+u_\theta^2\bigr)^{3/2}}.
\]
Numerator \(=1+2u-u_{\theta\theta}+O(\varepsilon^2)\), denominator \(=1+3u+O(\varepsilon^2)\). Their ratio is \(1-u-u_{\theta\theta}+O(\varepsilon^2)\). Since \(u=\varepsilon h\) and \(u_{\theta\theta}=\varepsilon h_{\theta\theta}\), (2.7) follows. Inserting \(h_m e^{im\theta}\), \(-(\partial_\theta^2+1)(h_m e^{im\theta})=-(1-m^2)h_m e^{im\theta}=(m^2-1)h_m e^{im\theta}\), giving (2.8). \(\square\)

### 2.3 Evolution in the logarithmic radius variable

Write \(r=R(t)(1+\varepsilon H(\theta,\tau)+O(\varepsilon^2))\) for the first variation; at first order the polar-graph equation is
\[
\partial_t r=F(X_\varepsilon)\cdot e_r+O(\varepsilon^2).
\tag{2.9}
\]
Indeed, if \(V=F\) is decomposed as \(V=V_r e_r+V_\theta e_\theta\) in polar coordinates, then the level-set evolution \(r=r(\theta,t)\) satisfies \(r_t=V_r-(r_\theta/r)V_\theta\), and \(r_\theta=O(\varepsilon)\), \(V_\theta=O(\varepsilon)\) at the round circle (there \(V=-R^{1-2\alpha}e_r\) is radial). Therefore the tangential part only contributes \(O(\varepsilon^2)\).

By (1.5), the radial component of \(F\) at radius \(R\) is \(R^{1-2\alpha}\) times the unit-circle radial component. Using (1.7) for general \(h\):
\[
F(X_\varepsilon)\cdot e_r
=R^{1-2\alpha}\left[-1+\varepsilon\sum_{|m|\ge2}\mu_m(\alpha)h_m(\tau)e^{im\theta}+O(\varepsilon^2)\right].
\tag{2.10}
\]
On the other hand, from (2.4),
\[
\partial_t r=\dot R(1+\varepsilon H)+\varepsilon R(1+O(\varepsilon))\,\frac{d\tau}{dt}\,\partial_\tau H+O(\varepsilon^2).
\]
Using \(\dot R=-R^{1-2\alpha}\), \(R\,d\tau/dt=R^{1-2\alpha}\), and writing \(H(\theta,\tau)=\sum_{|m|\ge2}H_m(\tau)e^{im\theta}\), this is
\[
\partial_t r=R^{1-2\alpha}\left[-1+\varepsilon\bigl(\partial_\tau H-H\bigr)\right]+O(\varepsilon^2).
\tag{2.11a}
\]
Comparing the order-\(\varepsilon\) terms in (2.10) and (2.11a) gives
\[
\partial_\tau H_m(\tau)-H_m(\tau)=\mu_m(\alpha)H_m(\tau),
\]
i.e.
\[
\partial_\tau H_m(\tau)=\nu_m(\alpha)H_m(\tau),
\qquad \nu_m(\alpha):=1+\mu_m(\alpha)
\qquad(|m|\ge2).
\tag{2.11}
\]
Hence
\[
H_m(\tau)=h_m(0)e^{\nu_m(\alpha)\tau}.
\tag{2.12}
\]
Inserting (2.12) into (2.8) yields the linearized relative curvature
\[
q^{\mathrm{lin}}(\theta,\tau)
=1+\varepsilon q_1(\theta,\tau),\qquad
q_1(\theta,\tau):=\sum_{|m|\ge2}(m^2-1)h_m(0)e^{\nu_m(\alpha)\tau}e^{im\theta}.
\tag{2.13}
\]
This proves (0.2). The extra \(-H\) term in (2.11a) is essential: for \(\alpha=1\) it gives \(\nu_m=2-m^2\), so the ellipse mode \(m=2\) decays as \(e^{-2\tau}\), and as \(\alpha\downarrow0\) the rate \(-\nu_2=(3^{2\alpha}-1)/4\to0\), as required since \((-\Delta)^0\) is the identity on nonconstants. We thank the referee for catching the omitted factor.

**Remark 2.2 (gauge modes).** If \(h\) has a mean component \(h_0\), changing \(R_0\) to \(R_0(1+\varepsilon h_0)\) absorbs it at first order; a first harmonic \(h_{\pm1}\) represents a translation of the circle (for which \(m^2-1=0\) in (2.13)). Thus we may and do assume \(h_0=h_{\pm1}=0\) when discussing shape convexity.

### 2.4 The uniform multiplier bound and Sobolev decay

**Lemma 2.3 (sharp uniform damping in log-radius time).** Put \(\nu_m(\alpha):=1+\mu_m(\alpha)\). For every \(0<\alpha<1\) and every \(m\ge2\),
\[
-\mu_m(\alpha)
=\frac12\left(1-\frac1m\right)(m+1)^{2\alpha}
 +\frac12\left(1+\frac1m\right)(m-1)^{2\alpha}
\ \ge\
\frac{3^{2\alpha}+3}{4}
=-\mu_2(\alpha).
\tag{2.14}
\]
Consequently
\[
\nu_m(\alpha)\le\nu_2(\alpha)
=1-\frac{3^{2\alpha}+3}{4}
=-\frac{3^{2\alpha}-1}{4}
=:-\lambda_\alpha<0
\qquad(m\ge2).
\tag{2.14a}
\]

**Proof.** The displayed algebraic identity is immediate from (1.8). For \(m\ge2\), \(m-1\ge1\) and \(m+1\ge3\), so \((m+1)^{2\alpha}\ge3^{2\alpha}\), \((m-1)^{2\alpha}\ge1\), \(1-\frac1m\ge\frac12\), and \(1+\frac1m\ge\frac32\). Therefore
\[
-\mu_m(\alpha)\ge \frac12\cdot\frac12\cdot 3^{2\alpha}
+\frac12\cdot\frac32\cdot1
=\frac{3^{2\alpha}+3}{4}.
\]
Equality is attained at \(m=2\) in both inequalities. Adding 1 gives (2.14a) and \(\lambda_\alpha=(3^{2\alpha}-1)/4>0\). \(\square\)

**Lemma 2.4 (Sobolev bound).** For every real trigonometric polynomial \(f(\theta)=\sum_{|m|\ge2}f_m e^{im\theta}\),
\[
\|f\|_{L^\infty(\mathbb T)}
\le \sqrt S\,\|f\|_{H^1},
\qquad
S=\sum_{|m|\ge2}\frac1{1+m^2}=\pi\coth\pi-2.
\tag{2.15}
\]
**Proof.** For every \(\theta\),
\[
|f(\theta)|\le\sum_{|m|\ge2}|f_m|
\le\Bigl(\sum_{|m|\ge2}(1+m^2)|f_m|^2\Bigr)^{1/2}
  \Bigl(\sum_{|m|\ge2}\frac1{1+m^2}\Bigr)^{1/2}.
\]
For the last sum, use \(\sum_{m\in\mathbb Z}(m^2+1)^{-1}=\pi\coth(\pi)\) and subtract the three omitted terms \(m=-1,0,1\) whose sum is \(\frac12+1+\frac12=2\). \(\square\)

We record the numerical value \(S=1.1533480949\ldots\), \(\sqrt S=1.0739404522\ldots\).

**Theorem A (linearized convexity preservation).** Let \(0<\alpha<1\). For every smooth real \(h\) with \(h_0=h_{\pm1}=0\), the linearized relative curvature \(q_1\) in (2.13) obeys, for all \(\tau\ge0\),
\[
\|q_1(\tau)\|_{H^1}\le e^{-\lambda_\alpha\tau}\|q_1(0)\|_{H^1},
\qquad
\|q_1(\tau)\|_{L^\infty}\le \sqrt S\,e^{-\lambda_\alpha\tau}\|q_1(0)\|_{H^1},
\tag{2.16}
\]
with \(\lambda_\alpha=(3^{2\alpha}-1)/4>0\) (and \(\nu_m=\mu_m+1\)). If
\[
\varepsilon\,\|q_1(0)\|_{H^1}<\frac15,
\tag{2.17}
\]
then:

1. the initial polar curve \(X_\varepsilon(0,\theta)=R_0(1+\varepsilon h(\theta))e^{i\theta}\) is strictly convex;
2. \(q^{\mathrm{lin}}(\theta,\tau)>0\) for every \(\theta\in\mathbb T\) and every \(\tau\ge0\), with the explicit bound
   \[
   q^{\mathrm{lin}}(\theta,\tau)\ge 1-\varepsilon\sqrt S\,\|q_1(0)\|_{H^1}e^{-\lambda_\alpha\tau}
   >1-\frac{\sqrt S}{5}>0.785;
   \tag{2.18}
   \]
3. \(q^{\mathrm{lin}}(\theta,\tau)\to1\) uniformly in \(\theta\) as \(\tau\) increases to \(\infty\) (i.e. as the round circle shrinks to extinction).

**Proof.** From (1.8) and Lemma 2.3, \(e^{\lambda_\alpha\tau}e^{\nu_m(\alpha)\tau}\le1\) for \(m\ge2\), \(\tau\ge0\). Therefore
\[
\|q_1(\tau)\|_{H^1}^2
=\sum_{|m|\ge2}(1+m^2)(m^2-1)^2|h_m|^2e^{2\nu_m(\alpha)\tau}
\le e^{-2\lambda_\alpha\tau}\|q_1(0)\|_{H^1}^2,
\]
which is the first bound in (2.16). The second follows from Lemma 2.4.

For strict convexity, put \(q_1(0)=-(h+h_{\theta\theta})\). Its Fourier coefficients are \((m^2-1)h_m\), hence \(h_m=q_m/(m^2-1)\). For \(j=0,1,2\),
\[
h^{(j)}(\theta)=\sum_{|m|\ge2}\frac{(im)^j}{m^2-1}q_m e^{im\theta}.
\]
For \(m\ge2\), \(1/(m^2-1)\le1/3\), \(m/(m^2-1)\le2/3\), and \(m^2/(m^2-1)\le4/3\). Lemma 2.4 gives
\[
\|h\|_{C^2}:=\max_{j=0,1,2}\|h^{(j)}\|_{L^\infty}
\le \frac43\sqrt S\,\|q_1(0)\|_{H^1}.
\tag{2.19}
\]
Let \(u=\varepsilon h\) and \(\delta:=\varepsilon\|h\|_{C^2}\). By (2.17) and (2.19),
\[
\delta\le \frac43\sqrt S\,\varepsilon\|q_1(0)\|_{H^1}
<\frac{4\sqrt S}{15}\approx0.2864<\frac13.
\tag{2.20}
\]
The numerator in (2.5) satisfies
\[
(1+u)^2+2u_\theta^2-(1+u)u_{\theta\theta}
\ge (1-\delta)^2-(1+\delta)\delta=1-3\delta>0,
\]
and the denominator is \(\ge(1-\delta)^3>0\). Hence \(\kappa>0\) everywhere.

Finally, by (2.13) and (2.16),
\[
|q^{\mathrm{lin}}(\theta,\tau)-1|
=\varepsilon|q_1(\theta,\tau)|
\le\varepsilon\sqrt S\,e^{-\lambda_\alpha\tau}\|q_1(0)\|_{H^1}.
\]
Under (2.17) this is \(<\)1 for all \(\tau\ge0\) (indeed its supremum is \(<\sqrt S/5\approx0.2148\)), so \(q^{\mathrm{lin}}>0\) and the stated lower bound holds. Uniform convergence to \(1\) follows from \(\lambda_\alpha>0\). \(\square\)

**Consequence for the convexity question at the linearized level.** Every nonconstant shape mode \(m\ge2\) is damped with the sharp uniform rate \(\lambda_\alpha=-\nu_2(\alpha)=(3^{2\alpha}-1)/4\). There is no Fourier mode of the exact linearization that turns a convex perturbation of a round circle into a nonconvex one, and the modes with \(m=0,1\) only rescale or translate the circle and have zero first variation in relative curvature. In this precise sense the answer to the linearized convexity-preservation question for \(0<\alpha<1\) is positive. The nonlinear identity below gives a further exact obstruction-free regime.

---

## 3. Exact nonlinear curvature evolution and the ratio criterion

### 3.1 Positive spectral-fractional kernel on a closed curve

Let \(X\) be a smooth regular closed curve of length \(L\), parametrized by arclength \(s\in\mathbb R/L\mathbb Z\). Because the induced metric on a closed curve is flat, the nonnegative Laplace--Beltrami operator is \(\mathcal L_g=-\partial_s^2\) on periodic functions of period \(L\). Its heat kernel is
\[
p_t^{(L)}(z)=\frac1L\sum_{k\in\mathbb Z}
e^{-(2\pi k/L)^2t}e^{2\pi i kz/L}>0,
\qquad \int_0^L p_t^{(L)}(z)\,dz=1.
\tag{3.1}
\]
For \(0<\alpha<1\) and \(\lambda>0\) we use the standard subordination identity
\[
\lambda^\alpha=\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^\infty(1-e^{-\lambda t})\,t^{-1-\alpha}\,dt.
\tag{3.2}
\]
Applied to \(\mathcal L_g\) (and using that constants are annihilated) this gives, for every smooth scalar function \(f\),
\[
\mathcal L_g^\alpha f(s)
=\int_0^L K_{\alpha,L}(s-s')\bigl(f(s)-f(s')\bigr)\,ds',
\tag{3.3}
\]
where
\[
K_{\alpha,L}(z):=\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^\infty t^{-1-\alpha}p_t^{(L)}(z)\,dt\in(0,\infty)
\quad(z\not\equiv0\bmod L).
\tag{3.4}
\]
The kernel is even, \(L\)-periodic, and strictly positive for \(z\not\equiv0\bmod L\); it has the expected singularity \(K_{\alpha,L}(z)\sim C_{\alpha}|z|^{-1-2\alpha}\) as \(z\to0\), with
\[
C_\alpha=\frac{\alpha\,2^{2\alpha}\Gamma(\alpha+\tfrac12)}{\sqrt\pi\,\Gamma(1-\alpha)}>0
\]
(obtained by inserting the leading heat-kernel parametrix \((4\pi t)^{-1/2}e^{-z^2/(4t)}\) into (3.4)). The same formula applies componentwise to vector-valued functions.

### 3.2 Geometric curvature evolution formula

Let \(X(t)\) be a smooth closed curve solving (0.1). Write
\[
T=\partial_sX,\qquad N=J T \quad(J\text{ rotation by }+\tfrac{\pi}{2}),
\qquad \partial_sT=\kappa N,
\tag{3.5}
\]
so that \(\kappa>0\) for a positively oriented strictly convex curve. Let
\[
V:=\partial_tX=-(-\Delta_{g_X})^\alpha X
\tag{3.6}
\]
and decompose \(V=\beta N+\sigma T\). Decompose the same way for every \(t\); \(s\) denotes the current arclength.

We need the standard formula
\[
\partial_t\kappa=\beta_{ss}+\kappa^2\beta+\sigma\kappa_s .
\tag{3.7}
\]
For completeness, here is a short derivation. Let \(w\) be any parameter speed. From \(V_s=\beta_sN+\beta N_s+\sigma_sT+\sigma T_s\) and \(N_s=-\kappa T\), \(T_s=\kappa N\), one gets
\[
w_t/w=\sigma_s-\beta\kappa,\qquad
T_t=(\beta_s+\sigma\kappa)N,\qquad
N_t=-(\beta_s+\sigma\kappa)T.
\]
Since \(T_s=\kappa N\) and \(T_s=T_\theta/w\), differentiating in \(t\) and commuting \(\partial_t,\partial_s\) through \(w_t/w=\sigma_s-\beta\kappa\) gives
\[
(T_s)_t=(\partial_s T_t)+(\beta\kappa-\sigma_s)T_s,
\]
whose normal component equals \(\kappa_t\); comparing with \((\kappa N)_t=\kappa_tN-\kappa(\beta_s+\sigma\kappa)T\) yields (3.7).

Now set \(A:=\mathcal L_g^\alpha X=-V\). Then
\[
\beta=-A\cdot N,\qquad \sigma=-A\cdot T.
\tag{3.8}
\]
Because \(\partial_s\) commutes with \(\mathcal L_g=-\partial_s^2\) and therefore with its functional power \(\mathcal L_g^\alpha\),
\[
A_s=\mathcal L_g^\alpha(\partial_s X)=\mathcal L_g^\alpha T,
\qquad
A_{ss}=\mathcal L_g^\alpha(\partial_s^2X)=\mathcal L_g^\alpha(\kappa N).
\tag{3.9}
\]
Differentiating (3.8),
\[
\beta_s=-A_s\cdot N+\kappa A\cdot T,\qquad
\beta_{ss}=-A_{ss}\cdot N+2\kappa A_s\cdot T+\kappa_s A\cdot T-\kappa^2\beta.
\]
Inserting these and \(\sigma=-A\cdot T\) into (3.7), the terms \(\sigma\kappa_s\) and \(\kappa_sA\cdot T\) cancel, giving the exact identity
\[
\partial_t\kappa
=-A_{ss}\cdot N+2\kappa A_s\cdot T
=-\bigl(\mathcal L_g^\alpha(\kappa N)\bigr)\cdot N
  +2\kappa\bigl(\mathcal L_g^\alpha T\bigr)\cdot T .
\tag{3.10}
\]
(One may also check (3.10) directly in fixed parameter coordinates; the tangential parts cancel identically.)

### 3.3 Kernel form and the one-step criterion

**Theorem B (exact pointwise curvature law).** Let \(0<\alpha<1\) and let \(X(t)\) be a smooth solution of (0.1). With the notation above, at every point \(s\),
\[
\boxed{\;
\partial_t\kappa(s)
=\int_0^L K_{\alpha,L}(s-s')
\Bigl[\kappa(s)+\bigl(\kappa(s')-2\kappa(s)\bigr)\cos\bigl(\phi(s')-\phi(s)\bigr)\Bigr]\,ds',
\;}
\tag{3.11}
\]
where \(\phi\) is a local tangent angle with \(\phi_s=\kappa\).

**Proof.** Let \(\phi\) be a tangent angle so that \(T=e^{i\phi}\) (in complex notation), \(N=iT\). Then for any \(s,s'\),
\[
T(s)\cdot T(s')=N(s)\cdot N(s')=\cos\bigl(\phi(s)-\phi(s')\bigr).
\]
Using (3.3) componentwise in (3.10),
\[
\mathcal L_g^\alpha(\kappa N)(s)\cdot N(s)
=\int_0^L K_{\alpha,L}(s-s')
\Bigl[\kappa(s)-\kappa(s')\cos\bigl(\phi(s')-\phi(s)\bigr)\Bigr]\,ds',
\]
and
\[
\mathcal L_g^\alpha T(s)\cdot T(s)
=\int_0^L K_{\alpha,L}(s-s')
\Bigl[1-\cos\bigl(\phi(s')-\phi(s)\bigr)\Bigr]\,ds'.
\]
Substitution into (3.10) gives
\[
\partial_t\kappa(s)
=\int_0^L K_{\alpha,L}(s-s')
\Bigl[-\kappa(s)+\kappa(s')\cos\Delta\phi
+2\kappa(s)\bigl(1-\cos\Delta\phi\bigr)\Bigr]\,ds',
\]
with \(\Delta\phi=\phi(s')-\phi(s)\). Simplifying the bracket gives (3.11). \(\square\)

**Corollary 3.1 (minimum-curvature monotonicity in the ratio regime).** Assume \(X(t)\) is strictly convex at time \(t\) and that
\[
M:=\max_{s}\kappa(s)\le 2m:=2\min_{s}\kappa(s).
\tag{3.12}
\]
If \(s_0\) is any point with \(\kappa(s_0)=m\), then
\[
\partial_t\kappa(s_0)
\ge \int_0^L K_{\alpha,L}(s_0-s')\bigl(\kappa(s')-m\bigr)\,ds'
=-\mathcal L_g^\alpha(\kappa-m)(s_0)\ge0,
\tag{3.13}
\]
and the inequality is strict unless \(\kappa\equiv m\) (a round circle).

**Proof.** In (3.11) at \(s=s_0\), put \(c(s'):=\kappa(s')-2m\). By (3.12), \(c(s')\le M-2m\le0\). Since \(\cos\Delta\phi\le1\) and \(c\le0\), we have \(c(s')\cos\Delta\phi\ge c(s')\). Therefore the bracket in (3.11) is at least
\[
m+c(s')=\kappa(s')-m\ge0.
\]
Integrating against \(K_{\alpha,L}>0\) gives the first inequality in (3.13). Finally, using (3.3) with \(f=\kappa-m\) (so \(f(s_0)=0\)),
\[
\mathcal L_g^\alpha(\kappa-m)(s_0)
=\int_0^L K_{\alpha,L}(s_0-s')\bigl(0-( \kappa(s')-m)\bigr)\,ds'
=-\int_0^L K_{\alpha,L}(s_0-s')(\kappa(s')-m)\,ds'.
\]
Thus \(-\mathcal L_g^\alpha(\kappa-m)(s_0)=\int K(\kappa(s')-m)\ge0\). If \(\kappa\) is not constant, the smooth nonnegative function \(\kappa-m\) is positive on a nonempty open set, and \(K_{\alpha,L}(z)>0\) for \(z\not\equiv0\), so the integral is strictly positive. \(\square\)

**Remark 3.2 (scope and meaning).** Corollary 3.1 is a nonlinear, pointwise statement valid for every smooth solution; it does not postulate that the ratio regime \(M\le2m\) is invariant. It says that as long as a smooth strictly convex solution remains in that regime, its minimum curvature cannot decrease, so convexity cannot be lost there. A first loss of convexity (if any) must occur after the curve has left \(M\le2m\). In particular, for a smooth flow starting with \(M(0)<2m(0)\), convexity persists on a nonempty time interval by continuity, and remains strict as long as \(M\le2m\). The linearized Theorem A gives the complementary quantitative statement near a round circle: all shape modes decay at rate at least \(\lambda_\alpha\), and small smooth perturbations stay in the linearized convex cone and converge to the round circle.

**Remark 3.3 (consistency with circles and with \(\alpha=1\)).** For a round circle of radius \(R\), (3.11) gives \(\partial_t\kappa=\kappa^{1+2\alpha}=R^{-1-2\alpha}\), matching (1.6) because \(\dot\kappa=R^{-2}R^{1-2\alpha}=R^{-1-2\alpha}\). As \(\alpha\uparrow1\), (1.8) becomes \(1-m^2\), the classical curve-shortening spectrum, and (3.11) is the integral precursor of the classical curvature equation \(\kappa_t=\kappa_{ss}+\kappa^3\).

---

## 4. What is proved, what is not, and relation to the open point

1. **Linearized convexity near the round circle is settled completely.** Theorem A proves that every non-constant shape mode satisfies \(\nu_m(\alpha)\le-\lambda_\alpha<0\) with the sharp rate \(\lambda_\alpha=(3^{2\alpha}-1)/4\), gives the exact linearized relative curvature (0.2), and shows explicitly that no small smooth perturbation of the round circle leaves the linearized convex cone. There is therefore no nonconvex perturbation arising from the exact linearization at the circle.
2. **A nonlinear pointwise identity and one-step criterion are proved.** Theorem B and Corollary 3.1 are exact identities for every smooth solution and show that the minimum curvature cannot decrease while \(M\le2m\). This provides a non-perturbative obstruction-free regime.
3. **Not claimed.** We do not prove short-time or global existence for non-circular curves, nor that \(M\le2m\) is invariant for all time, nor nonlinear convergence to a circle. Those are genuinely different analytic problems (quasilinear nonlocal parabolic well-posedness and a priori estimates), and the archived Part III already listed short-time existence as an open point. The present report does not claim to settle them.
4. **Relation to Part III.** Part III proved the exact circle solution, the linearized normal spectrum, and tangential non-normality; its open point 3 explicitly left convexity preservation open and warned that the nonlocal tangential term invalidates the classical maximum principle. Theorem A settles the linearized convexity question; Theorem B supplies the exact nonlinear curvature identity underlying the minimum-curvature criterion.

---

## 5. Computational verification

`verify.py` is deterministic and uses only NumPy and SymPy. It performs the following checks, all printed in `verify_output.txt`:

1. **Algebra.** Symbolic checks of \(\mu_2(\alpha)=-(3^{2\alpha}+3)/4\), \(\nu_2(\alpha)=1+\mu_2(\alpha)=-(3^{2\alpha}-1)/4\), \(\mu_m(1)=1-m^2\), \(\mu_m(\tfrac12)=-(m-\tfrac1m)\); numerical checks of the transformed formula and of the uniform bound \(-\nu_m\ge(3^{2\alpha}-1)/4=-\nu_2\) for \(m=2,\dots,200\); limits \(\lambda_1=2\) and \(\lambda_\alpha\to0\) as \(\alpha\to0\); exact evaluation of \(S=\pi\coth\pi-2\) and the elementary coefficient bounds in (2.19).
2. **Polar curvature linearization.** Numerical confirmation that \((q-1)/\varepsilon\to-(h+h_{\theta\theta})\) with \(O(\varepsilon)\) decay, scaling covariance \(q=R\kappa\), and the Fourier symbol \(m^2-1\).
3. **Direct spectral check of the archived multipliers and the corrected exponent.** On \(N=128\) Fourier points, the archived unitary-conjugation discretization is used to compute \(F(X_\varepsilon)\) for perturbed circles \(r=1+\varepsilon\cos m\theta\), \(\varepsilon=10^{-6}\); the extracted first variation matches \(\mu_m(\alpha)\) to \(<2\times10^{-7}\) for \(\alpha\in\{0.25,0.5,0.75\}\), \(m=2,3,4\), and matches a multi-mode superposition to \(<3\times10^{-6}\). A further tiny Euler step with the evolving base radius \(R(t)\) verifies the corrected log-radius exponent \(\nu_m=1+\mu_m\) directly (maximum error \(<8\times10^{-5}\)).
4. **H\(^1\) positivity and convexity threshold.** For a deterministic smooth test \(h\) with modes \(2,\dots,10\), the script verifies (2.19), strict convexity of the initial curve for \(\varepsilon\|q_1(0)\|_{H^1}=0.10\) and \(0.19\) (both \(<1/5\)), positivity and \(H^1\) decay of \(q^{\mathrm{lin}}\) for several \(\alpha,\tau\), and the uniform pointwise bound (2.16).
5. **Nonlinear identity.** For convex test curves with \(M<2m\), the spectral operator is applied to \(\kappa N\) and \(T\); the identity (3.10) is verified against a direct derivative of curvature with maximal error \(4.7\times10^{-8}\), the circle check \(\kappa_t=\kappa^{1+2\alpha}\) to \(5\times10^{-13}\), and the strict lower bound (3.13) is verified numerically. A near-boundary curve with \(M/m\approx1.7625<2\) is also checked.
6. **Subordination and kernel positivity.** The subordination constant integral in (3.2) is checked by deterministic quadrature to \(<4\times10^{-13}\), and truncated circle heat kernels \(p_t^{(L)}\) are checked strictly positive on samples.

The saved run ends with `ALL CHECKS PASSED`.
