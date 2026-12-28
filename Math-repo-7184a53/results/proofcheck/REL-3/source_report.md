# Relativistic kinetic transport with proper-time fractional relaxation: covariance, positivity, finite propagation, and a conservation no-go theorem

**Member:** m7, swarm `smy3daw2a`  
**Status:** self-contained report; all results below are proved here unless explicitly attributed to a prior accepted project input.

## Abstract

We formulate a relativistic kinetic relaxation equation for a scalar one-particle distribution $f(x,p)$ on the future mass shell $p^2=m^2c^2$ of Minkowski spacetime. The fractional operator is a Caputo derivative in **proper time along the free timelike geodesic carrying momentum $p$**, not a coordinate-time derivative and not a fractional power of the d'Alembertian. For every $0<\alpha\le 1$ the initial-value problem on a spacelike hyperplane has a unique mild solution given explicitly by the Mittag-Leffler relaxation function $\phi_\alpha(s/\tau_c)=E_\alpha(-(s/\tau_c)^\alpha)$. We prove:

1. positivity and complete monotonicity of the relaxation kernel, hence preservation of nonnegativity of $f$;
2. covariance of the family of Cauchy problems under proper orthochronous Lorentz transformations and translations, together with stationarity and Lorentz covariance of Jüttner equilibria;
3. exact finite propagation speed and domain dependence inside the future light cone, despite the algebraic long-time tail;
4. positivity of the stress-energy tensor (weak energy condition) and monotone decay of the Lagrangian relative entropy to a fixed equilibrium;
5. a **conservation no-go theorem**: for every nonzero nonnegative initial excess $h_0=f_0-f_{\rm eq}\ge0$ (not identically zero on a positive-measure momentum set) and every event $x$ at which $p\mapsto h_0(x_0(x,p),p)$ is strictly positive on a positive-measure set of momenta (the event condition of Corollary 7.2), the particle-number current and the energy-momentum flux have strictly negative local divergence, with exact formulas; moreover, for spatially homogeneous radial compact perturbations of either sign, conservation of the particle current for all time forces the perturbation to vanish (Mellin injectivity, Corollary 7.4). Thus proper-time fractional relaxation to a fixed global equilibrium is covariant, causal and positive, but it is not a closed conservative relativistic kinetic equation;
6. the corresponding Riemann--Liouville proper-time relaxation has no nontrivial bounded nonnegative solution (singular $s^{\alpha-1}$ initial layer), and coordinate-time Caputo relaxation fails boost covariance because boosts destroy the Caputo initial cusp.

We also quantify the exact momentum-dependent tail and compare proper-time and coordinate-time clocks. The report states precisely what is differentiated, which hypersurface carries the initial data, and what remains open.

---

## 1. Setting, definitions and function spaces

### 1.1 Minkowski spacetime, mass shell, and currents

We work in $d+1$ dimensional Minkowski spacetime with $d\in\{1,2,3\}$ and metric signature
$$
\eta_{\mu\nu}=\operatorname{diag}(+1,-1,\ldots,-1).
$$
We set $c=1$ in the main text. The physical mass shell is $E^2=|\mathbf p|^2c^2+m^2c^4$, the proper-time element is $d\tau=dt/\gamma$, and the relaxation scale $\tau_c>0$ has units of proper time; all fractional powers of $\tau_c$ restore the dimensions of the Caputo derivative. A point $x=(x^0,\mathbf x)\in\mathbb R^{1+d}$ has Minkowski square $x^2=(x^0)^2-|\mathbf x|^2$.

Fix $m>0$. The future mass shell is
$$
\mathcal H_m^+=\{p=(p^0,\mathbf p)\in\mathbb R^{1+d}:p^2=m^2,\ p^0>0\},
\qquad p^0=\sqrt{|\mathbf p|^2+m^2}.
$$
The Lorentz-invariant measure on $\mathcal H_m^+$ is
$$
d\mu_m(p)=\frac{d^d p}{(2\pi)^d\,2p^0}.
$$
(Any constant positive normalization is immaterial for the identities; this normalization is the conventional one.)

A one-particle distribution is a measurable function $f=f(x,p)$ on $\mathbb R^{1+d}\times\mathcal H_m^+$ which is scalar under proper orthochronous Lorentz transformations. We define the particle-number current and stress-energy tensor by
$$
N^\mu[f](x)=\int_{\mathcal H_m^+}p^\mu f(x,p)\,d\mu_m(p),
\qquad
T^{\mu\nu}[f](x)=\int_{\mathcal H_m^+}p^\mu p^\nu f(x,p)\,d\mu_m(p),
\tag{1.1}
$$
whenever the integrals converge.

**Assumption (A1).** In the statements on $N^\mu$ and $T^{\mu\nu}$, $f(x,\cdot)$ is nonnegative and integrable against $p^0 d\mu_m$ and $(p^0)^2d\mu_m$ on a Cauchy slice, and the differentiated quantities below are locally integrable so that the divergence formulas hold pointwise a.e. (or in $\mathcal D'$). The solution formula (3.2)--(3.3) below gives $f\ge0$ whenever $f_0,f_{\rm eq}\ge0$, so all moment statements are directly applicable.

### 1.2 Cauchy hyperplanes and proper-time characteristics

Let $n\in\mathbb R^{1+d}$ be a future timelike unit vector, $n^2=1$, and let $a\in\mathbb R$. The spacelike hyperplane
$$
\Sigma_{n,a}=\{x\in\mathbb R^{1+d}: n\cdot x=a\}
\tag{1.2}
$$
is a Cauchy hypersurface. For every future-pointing $p\in\mathcal H_m^+$ one has $n\cdot p>0$: in the frame where $n=(1,\mathbf 0)$, $n\cdot p=p^0\ge m>0$. A free timelike geodesic with momentum $p$ is
$$
x^\mu(s)=x_0^\mu+\frac{p^\mu}{m}s,
\tag{1.3}
$$
where $s$ is proper time because $(p/m)^2=1$. Given an event $x$, the unique backward characteristic meets $\Sigma_{n,a}$ at
$$
x_0(x,p)=x-\frac{p\,(n\cdot x-a)}{n\cdot p},
\qquad
s_{n,a}(x,p)=\frac{m(n\cdot x-a)}{n\cdot p}.
\tag{1.4}
$$
Indeed $n\cdot x_0=a$, and $x=x_0+(p/m)s_{n,a}$.

The material derivative along free streaming is
$$
D_s:=\frac{p^\mu}{m}\partial_\mu=\frac{p\cdot\partial}{m}.
\tag{1.5}
$$
For fixed $p$, if $F(s,p)=f(x_0+(p/m)s,p)$, then $\partial_s F(s,p)=(p\cdot\partial f)(x_0+(p/m)s,p)/m$.

For $n=(1,\mathbf 0)$ and $a=0$ (laboratory frame), (1.4) gives the familiar formulas
$$
s=\frac{m}{p^0}t=\frac{t}{\gamma_p},\qquad \gamma_p=\frac{p^0}{m},
\qquad
x_0=(0,\mathbf x-\mathbf v_p t),\qquad \mathbf v_p=\frac{\mathbf p}{p^0},\quad |\mathbf v_p|<1.
\tag{1.6}
$$
Thus $s$ is the proper time elapsed since crossing $t=0$, while $t$ is the laboratory time.

### 1.3 Fractional operators and the kinetic equation

Let $0<\alpha<1$. For a function $g\in AC_{\rm loc}[0,\infty)$ we use the Caputo and Riemann--Liouville derivatives with lower terminal $0$:
$$
{}^{C}D_s^\alpha g(s)
=\frac{1}{\Gamma(1-\alpha)}\int_0^s(s-r)^{-\alpha}g'(r)\,dr,
\tag{1.7}
$$
$$
{}^{RL}D_s^\alpha g(s)
=\frac{1}{\Gamma(1-\alpha)}\frac{d}{ds}\int_0^s(s-r)^{-\alpha}g(r)\,dr.
\tag{1.8}
$$
For $\alpha=1$ we set ${}^CD_s^1 g=g'$ and ${}^{RL}D_s^1g=g'$ on absolutely continuous functions. The fractional integral is
$$
I_s^\alpha g(s)=\frac{1}{\Gamma(\alpha)}\int_0^s(s-r)^{\alpha-1}g(r)\,dr.
\tag{1.9}
$$
All powers are principal real powers of positive arguments; no complex branch prescription is needed for the kinetic equation below.

Fix a relaxation time $\tau_c>0$ and an equilibrium profile $f_{\rm eq}=f_{\rm eq}(p)$ which is measurable, nonnegative, and depends only on $p$ (hence is constant along every free geodesic). The **proper-time Caputo relaxation equation** on the future of $\Sigma_{n,a}$ is
$$
\tau_c^\alpha\,{}^{C}D_s^\alpha\big(F(s,p)-f_{\rm eq}(p)\big)
+F(s,p)-f_{\rm eq}(p)=0,\qquad s>0,
\tag{PT-C}
$$
where $F(s,p)=f(x_0+(p/m)s,p)$ and $x_0=x_0(x,p)$ is the point where the characteristic through $(x,p)$ meets $\Sigma_{n,a}$. The initial condition is
$$
F(0,p)=f_0(p)\quad\text{on }\Sigma_{n,a},
\tag{1.10}
$$
where $f_0$ is a measurable function on $\Sigma_{n,a}\times\mathcal H_m^+$.

**Mild solution.** A function $F$ is a mild solution of (PT-C) on $s\ge0$ if, for a.e. $p$,
$$
F(s,p)-f_{\rm eq}(p)\ \text{is locally bounded and}\ 
h(s,p):=F(s,p)-f_{\rm eq}(p)
=h_0(p)-\tau_c^{-\alpha}I_s^\alpha h(s,p),
\tag{1.11}
$$
where $h_0(p)=f_0(x_0,p)-f_{\rm eq}(p)$. Equivalently, for classical data with $s\mapsto F(s,p)$ in $AC_{\rm loc}$, (1.11) is obtained by applying $I_s^\alpha$ to (PT-C); conversely a mild solution satisfying (1.11) satisfies (PT-C) whenever $h\in AC_{\rm loc}$ (standard Caputo--Volterra equivalence, cf. Podlubny and Samko--Kilbas--Marichev, and the accepted project inputs on general Sonine kernels).

**Remark 1.1 (What is differentiated; initial data).** The operator in (PT-C) differentiates with respect to **proper time along the worldline of each momentum mode $p$**, with lower terminal at the intersection of that worldline with the chosen spacelike Cauchy hyperplane $\Sigma_{n,a}$. Thus the equation contains no preferred coordinate frame, but the Caputo derivative does contain a base point on each worldline. The Cauchy hyperplane is part of the initial data. We prove the precise Poincaré-covariance statement in Section 4 and the obstruction to re-initializing a Caputo solution on a different hyperplane in Proposition 4.4.

**Remark 1.2 (Alternative past-history formulation).** One can replace the lower terminal $0$ by an entire past history $s<0$ on each worldline and use a Weyl--Marchaud derivative $\frac{1}{\Gamma(1-\alpha)}\int_{-\infty}^s(s-r)^{-\alpha}\partial_r h\,dr$. This removes the base point at the cost of prescribing history in the past. The Cauchy-problem formulation (PT-C) is the natural one for laboratory initial data and is the one analyzed here.

---

## 2. Special-function lemmas

For $\alpha\in(0,1]$ define
$$
\phi_\alpha(z):=E_\alpha(-z^\alpha)
=\sum_{k=0}^{\infty}\frac{(-1)^k z^{\alpha k}}{\Gamma(\alpha k+1)},\qquad z\ge0,
\tag{2.1}
$$
where $E_\alpha$ is the Mittag-Leffler function. For $\alpha=1$, $\phi_1(z)=e^{-z}$. Also set
$$
E_{\alpha,\alpha}(-z^\alpha)=\sum_{k=0}^{\infty}\frac{(-1)^k z^{\alpha k}}{\Gamma(\alpha(k+1))}.
\tag{2.2}
$$

### Lemma 2.1 (Caputo relaxation identity and derivative formula)

Let $0<\alpha\le 1$ and $\tau>0$. Set $u(s)=\phi_\alpha(s/\tau)=E_\alpha(-(s/\tau)^\alpha)$ for $s\ge0$. Then:

(i) $u\in C^\infty(0,\infty)\cap AC_{\rm loc}[0,\infty)$ for $0<\alpha<1$, $u(0)=1$, and
$$
{}^{C}D_s^\alpha u(s)=-\tau^{-\alpha}u(s),\qquad s>0.
\tag{2.3}
$$
For $\alpha=1$, $u(s)=e^{-s/\tau}$ and $u'(s)=-\tau^{-1}u(s)$.

(ii) For $0<\alpha<1$, the derivative with respect to the argument is
$$
\phi_\alpha'(z)=-z^{\alpha-1}E_{\alpha,\alpha}(-z^\alpha),\qquad z>0.
\tag{2.4}
$$

**Proof.** For $0<\alpha<1$, differentiate the convergent power series (2.1) on $z>0$:
$$
\phi_\alpha'(z)
=-\sum_{k=1}^{\infty}\frac{(-1)^{k-1}\alpha k\,z^{\alpha k-1}}{\Gamma(\alpha k+1)}
=-\sum_{j=0}^{\infty}\frac{(-1)^j z^{\alpha(j+1)-1}}{\Gamma(\alpha(j+1))}
=-z^{\alpha-1}E_{\alpha,\alpha}(-z^\alpha),
$$
using $\alpha(j+1)/\Gamma(\alpha(j+1)+1)=1/\Gamma(\alpha(j+1))$. This proves (ii).

For (i), the Caputo derivative of the constant term is zero; applying (1.7) to the series on $0<\delta\le s\le T$ (uniformly convergent) gives, for $k\ge1$,
$$
{}^{C}D_s^\alpha\Big[\Big(\frac{s}{\tau}\Big)^{\alpha k}\Big]
=\tau^{-\alpha k}\frac{\Gamma(\alpha k+1)}{\Gamma(\alpha k+1-\alpha)}s^{\alpha(k-1)}
=\tau^{-\alpha}\frac{\Gamma(\alpha k+1)}{\Gamma(\alpha(k-1)+1)}
\Big(\frac{s}{\tau}\Big)^{\alpha(k-1)}.
$$
Therefore
$$
{}^{C}D_s^\alpha u(s)
=\sum_{k=1}^{\infty}(-1)^k \tau^{-\alpha}
\frac{(s/\tau)^{\alpha(k-1)}}{\Gamma(\alpha(k-1)+1)}
=-\tau^{-\alpha}\sum_{j=0}^{\infty}\frac{(-1)^j(s/\tau)^{\alpha j}}{\Gamma(\alpha j+1)}
=-\tau^{-\alpha}u(s).
$$
The series is locally uniformly convergent on $(0,\infty)$; the remark about $AC_{\rm loc}$ follows from $u'(s)=-s^{\alpha-1}\tau^{-\alpha}E_{\alpha,\alpha}(-(s/\tau)^\alpha)$ and the bounds near $0$ and $\infty$ established in Lemma 2.2 (or directly from the power series). The case $\alpha=1$ is immediate. $\square$

### Lemma 2.2 (Complete monotonicity, positivity and spectral representation)

Let $0<\alpha<1$ and define
$$
K_\alpha(r):=\frac{\sin(\pi\alpha)}{\pi}\,
\frac{r^{\alpha-1}}{1+2r^\alpha\cos(\pi\alpha)+r^{2\alpha}},
\qquad r>0.
\tag{2.5}
$$
Then $K_\alpha(r)>0$ for all $r>0$, $\int_0^\infty K_\alpha(r)\,dr=1$, and
$$
\phi_\alpha(z)=\int_0^\infty e^{-zr}K_\alpha(r)\,dr,\qquad z\ge0.
\tag{2.6}
$$
(With $u=r^\alpha$, (2.6) becomes
$\phi_\alpha(z)=\frac{\sin(\pi\alpha)}{\pi\alpha}\int_0^\infty \frac{e^{-z u^{1/\alpha}}}{1+2u\cos(\pi\alpha)+u^2}\,du$,
which also displays the positivity and integrability directly.)
Consequently $\phi_\alpha$ is completely monotone on $(0,\infty)$:
$$
(-1)^n\phi_\alpha^{(n)}(z)=\int_0^\infty r^n e^{-zr}K_\alpha(r)\,dr>0
\qquad(n\ge0,\ z>0),
\tag{2.7}
$$
so $0<\phi_\alpha(z)\le1$, $\phi_\alpha$ is strictly decreasing on $(0,\infty)$, $\lim_{z\to\infty}\phi_\alpha(z)=0$. Moreover, for $s>0$,
$$
E_{\alpha,\alpha}(-z^\alpha)=z^{1-\alpha}\int_0^\infty r e^{-zr}K_\alpha(r)\,dr>0.
\tag{2.8}
$$
For $\alpha=1$, $\phi_1(z)=e^{-z}$ and $E_{1,1}(-z)=e^{-z}>0$.

**Proof.** The denominator satisfies
$$
1+2r^\alpha\cos(\pi\alpha)+r^{2\alpha}
=(1-r^\alpha)^2+2r^\alpha(1+\cos(\pi\alpha))>0
$$
for $r>0$ (or directly, it is $|1+r^\alpha e^{i\pi\alpha}|^2$). Since $\sin(\pi\alpha)>0$ for $0<\alpha<1$, $K_\alpha(r)>0$.

To prove (2.6), use the standard Laplace transform
$$
\int_0^\infty e^{-sz}\phi_\alpha(z)\,dz=\frac{s^{\alpha-1}}{s^\alpha+1}=:G(s),
\qquad s>0.
\tag{2.9}
$$
The function $G$ is a Stieltjes function: it is analytic on $\mathbb C\setminus(-\infty,0]$, positive on $(0,\infty)$, and $G(s)=1/(s+s^{1-\alpha})$ is the reciprocal of the complete Bernstein function $s+s^{1-\alpha}$ (for $0<1-\alpha<1$, $s^{1-\alpha}$ is complete Bernstein). By the Stieltjes inversion formula,
$$
K_\alpha(r)=-\frac{1}{\pi}\lim_{\varepsilon\downarrow0}\operatorname{Im}G(-r+i\varepsilon),
\qquad r>0.
$$
Writing $(-r+i0)^\alpha=r^\alpha e^{i\pi\alpha}$ and $(-r+i0)^{\alpha-1}=-r^{\alpha-1}e^{i\pi\alpha}$ gives
$$
G(-r+i0)=-\frac{r^{\alpha-1}e^{i\pi\alpha}}{1+r^\alpha e^{i\pi\alpha}}
=-\frac{r^{\alpha-1}(e^{i\pi\alpha}+r^\alpha)}
{1+2r^\alpha\cos(\pi\alpha)+r^{2\alpha}}.
$$
Hence $-\frac1\pi\operatorname{Im}G(-r+i0)=\frac{\sin(\pi\alpha)}{\pi}\frac{r^{\alpha-1}}{1+2r^\alpha\cos(\pi\alpha)+r^{2\alpha}}=K_\alpha(r)$. Stieltjes inversion also yields $G(s)=\int_0^\infty \frac{K_\alpha(r)}{s+r}\,dr$; inverting the Laplace transform in $s$ gives (2.6). (Equivalently, (2.6) is the standard spectral representation of $E_\alpha(-z^\alpha)$; we have included the inversion calculation for completeness.)

Equation (2.7) follows by differentiating under the integral, justified because $K_\alpha$ decays like $r^{-\alpha-1}$ at infinity and is integrable near $0$ (as $\alpha>0$). The bound $0<\phi_\alpha(z)\le \phi_\alpha(0)=\int K_\alpha=1$ follows from $e^{-zr}\in(0,1]$ and $K_\alpha>0$. Strict monotonicity follows from $-\phi_\alpha'(z)=\int r e^{-zr}K_\alpha(r)\,dr>0$. Letting $z\to\infty$, dominated convergence gives $0$.

Finally, by (2.4) and (2.6),
$$
-\phi_\alpha'(z)=\int_0^\infty r e^{-zr}K_\alpha(r)\,dr=z^{\alpha-1}E_{\alpha,\alpha}(-z^\alpha).
$$
Multiplying by $z^{1-\alpha}>0$ gives (2.8). The case $\alpha=1$ is immediate. $\square$

### Corollary 2.3 (Exact long-time asymptotic)

For $0<\alpha<1$, as $z\to\infty$,
$$
\phi_\alpha(z)=\frac{z^{-\alpha}}{\Gamma(1-\alpha)}+O(z^{-2\alpha}).
\tag{2.10}
$$
In particular, for fixed $\tau>0$ and $s\to\infty$,
$$
\phi_\alpha(s/\tau)=
\frac{\tau^\alpha s^{-\alpha}}{\Gamma(1-\alpha)}+O(s^{-2\alpha}).
\tag{2.11}
$$
More precisely, the first two terms of the asymptotic expansion are
$$
\phi_\alpha(z)
=\frac{z^{-\alpha}}{\Gamma(1-\alpha)}
-\frac{z^{-2\alpha}}{\Gamma(1-2\alpha)}
+O(z^{-3\alpha}),
\tag{2.12}
$$
with the convention that a term with a pole of $\Gamma$ is absent (e.g.\ at $\alpha=1/2$).

**Proof.** From (2.5), as $r\downarrow0$,
$$
K_\alpha(r)=\frac{\sin(\pi\alpha)}{\pi}r^{\alpha-1}+O(r^{2\alpha-1}),
$$
and as $r\to\infty$, $K_\alpha(r)=O(r^{-\alpha-1})$. Split the integral (2.6) at $r=1$. On $(0,1)$ subtract the leading singular term:
$$
\int_0^1 e^{-zr}\Big(K_\alpha(r)-\frac{\sin(\pi\alpha)}{\pi}r^{\alpha-1}\Big)\,dr
=O\Big(\int_0^1 e^{-zr}r^{2\alpha-1}\,dr\Big)=O(z^{-2\alpha}),
$$
using $0<2\alpha$ and dominated convergence after $u=zr$. On $(1,\infty)$ both $K_\alpha$ and $r^{\alpha-1}$ are $O(1)$ times integrable exponential tails, giving $O(e^{-z})$. The leading term is
$$
\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty e^{-zr}r^{\alpha-1}\,dr
=\frac{\sin(\pi\alpha)}{\pi}\Gamma(\alpha)z^{-\alpha}
=\frac{z^{-\alpha}}{\Gamma(1-\alpha)},
$$
by $\Gamma(\alpha)\Gamma(1-\alpha)=\pi/\sin(\pi\alpha)$. This proves (2.10). The second term follows by expanding the denominator in powers of $r^\alpha$ near $0$ and applying the same Watson-lemma argument; the coefficient is
$$
-\frac{2\cos(\pi\alpha)\sin(\pi\alpha)}{\pi}\Gamma(2\alpha)z^{-2\alpha}
=-\frac{\Gamma(2\alpha)\sin(2\pi\alpha)}{\pi}z^{-2\alpha}
=-\frac{z^{-2\alpha}}{\Gamma(1-2\alpha)}.
$$
We only use (2.10)--(2.11) in the main text; (2.12) is included because it is exact and checkable. $\square$

---

## 3. The exact solution: existence, uniqueness and positivity

Fix $\Sigma=\Sigma_{n,a}$ and initial data $f_0$ on $\Sigma\times\mathcal H_m^+$. Define
$$
h_0(x_0,p):=f_0(x_0,p)-f_{\rm eq}(p).
\tag{3.1}
$$

### Theorem 3.1 (Mild solution, uniqueness and positivity)

Let $0<\alpha\le 1$, $\tau_c>0$. For a.e. $p\in\mathcal H_m^+$, assume that $f_0(\cdot,p)$ is measurable and bounded on compact subsets of $\Sigma_{n,a}$ (and $f_{\rm eq}(p)$ is finite). Then:

(i) There is a unique mild solution of (PT-C) with initial data $f_0$, namely, for $x$ on the future side of $\Sigma$,
$$
\boxed{
f_{\alpha}(x,p)
=f_{\rm eq}(p)
+\phi_\alpha\!\left(\frac{s_{n,a}(x,p)}{\tau_c}\right)
\left[
f_0\!\left(x-\frac{p(n\cdot x-a)}{n\cdot p},p\right)
-f_{\rm eq}(p)
\right].
}
\tag{3.2}
$$
Equivalently, writing $s=s_{n,a}(x,p)$ and $x_0=x_0(x,p)$,
$$
f_\alpha(x,p)
=\big(1-\phi_\alpha(s/\tau_c)\big)f_{\rm eq}(p)
+\phi_\alpha(s/\tau_c)f_0(x_0,p).
\tag{3.3}
$$

(ii) If $f_0\ge0$ and $f_{\rm eq}\ge0$ (a.e.), then
$$
f_\alpha(x,p)\ge0
\quad\text{for all }s_{n,a}(x,p)\ge0,\ p\in\mathcal H_m^+.
\tag{3.4}
$$
In fact $f_\alpha$ is a convex combination of the initial value and the equilibrium value with coefficients $\phi_\alpha(s/\tau_c)$ and $1-\phi_\alpha(s/\tau_c)$, both in $[0,1]$.

(iii) If $f_0\in C^1(\Sigma\times\mathcal H_m^+)$ with bounded first derivatives and $f_{\rm eq}$ is bounded, then $f_\alpha$ is a classical solution on $s>0$ (with $s\mapsto F(s,p)\in AC_{\rm loc}[0,\infty)$ and $F_s$ locally integrable near $0$).

**Proof.** Set $h(s,p)=F(s,p)-f_{\rm eq}(p)$. Since $f_{\rm eq}(p)$ is independent of $s$, (PT-C) is the linear Caputo equation
$$
{}^{C}D_s^\alpha h(s,p)=-\tau_c^{-\alpha}h(s,p),\qquad h(0,p)=h_0(x_0,p).
\tag{3.5}
$$
By Lemma 2.1(i), for each fixed $p$,
$$
h(s,p)=\phi_\alpha(s/\tau_c)\,h_0(x_0,p)
\tag{3.6}
$$
is a solution in the classical sense for smooth data and in $AC_{\rm loc}$ for $\alpha<1$; for general measurable initial data it satisfies the Volterra identity $h=h_0-\tau_c^{-\alpha}I_s^\alpha h$ a.e. in $p$, hence is a mild solution.

**Uniqueness.** Let $h_1,h_2$ be two mild solutions with the same $h_0$, and set $w=h_1-h_2$. Then $w(0,p)=0$ and
$$
w(s,p)=-\tau_c^{-\alpha}I_s^\alpha w(s,p).
\tag{3.7}
$$
Iterating on $[0,T]$ gives, for every $n\ge1$,
$$
w(s,p)=\frac{(-1)^n\tau_c^{-\alpha n}}{\Gamma(n\alpha)}
\int_0^s(s-r)^{n\alpha-1}w(r,p)\,dr.
\tag{3.8}
$$
Since $\Gamma(n\alpha)\sim\sqrt{2\pi/(n\alpha)}(n\alpha/e)^{n\alpha}$, the operator norm of $I_{[0,T]}^{n\alpha}$ on $L^\infty(0,T)$ is $T^{n\alpha}/\Gamma(n\alpha+1)\to0$ (or simply $\sum_n \tau_c^{-\alpha n}T^{n\alpha}/\Gamma(n\alpha+1)<\infty$). For fixed $p$, (3.7) is a homogeneous Volterra equation of the second kind with kernel $(s-r)^{\alpha-1}/(\Gamma(\alpha)\tau_c^\alpha)$; the Neumann series converges and tends to zero because its terms are bounded by $(s/\tau_c)^{n\alpha}/\Gamma(n\alpha+1)\|w\|_\infty$. Hence $w=0$ a.e.; uniqueness follows.

**Positivity.** By Lemma 2.2, $0<\phi_\alpha(s/\tau_c)\le1$ for $s>0$. If $f_0\ge0$ and $f_{\rm eq}\ge0$, then (3.3) is a convex combination of two nonnegative numbers, hence nonnegative. (At $s=0$, $\phi_\alpha(0)=1$, giving $f_0$.)

**Classical regularity.** For $f_0\in C^1$, $f_0(x_0,p)$ is constant in $s$ along the characteristic, so (3.3) has the form $f_{\rm eq}(p)+\phi_\alpha(s/\tau_c)\bigl(f_0(x_0,p)-f_{\rm eq}(p)\bigr)$; $\phi_\alpha(s/\tau_c)$ is $AC_{\rm loc}$ on $[0,\infty)$ because $\phi_\alpha'(s/\tau_c)\sim -(\alpha/\Gamma(1+\alpha)) (s/\tau_c)^{\alpha-1}/\tau_c$ is integrable near $0$, and its Caputo derivative is computed by Lemma 2.1. $\square$

### Remark 3.2 (Momentum-dependent tail and effective clock)

In the laboratory frame $n=(1,\mathbf 0)$, $a=0$, formula (3.2) becomes
$$
f_\alpha(t,\mathbf x,p)
=f_{\rm eq}(p)+
\phi_\alpha\!\left(\frac{m t}{p^0\tau_c}\right)
\left[f_0\!\left(0,\mathbf x-\mathbf v_p t,p\right)-f_{\rm eq}(p)\right],
\qquad \mathbf v_p=\frac{\mathbf p}{p^0}.
\tag{3.9}
$$
Thus each momentum mode relaxes on the proper-time scale $\tau_c$, which in laboratory time is stretched by $\gamma_p=p^0/m$. For $p^0\gg m$, the mode relaxes much more slowly in laboratory time. For fixed $p$ and $t\to\infty$, if $f_0(\cdot,p)$ is bounded along the characteristic (e.g. globally bounded on $\Sigma_{n,a}$, as for compactly supported data), Corollary 2.3 gives
$$
f_\alpha(t,\mathbf x,p)-f_{\rm eq}(p)
=
\frac{1}{\Gamma(1-\alpha)}
\left(\frac{\tau_c p^0}{m t}\right)^\alpha
\left[f_0(0,\mathbf x-\mathbf v_pt,p)-f_{\rm eq}(p)\right]
+O(t^{-2\alpha}),
\tag{3.10}
$$
where the absolute $O(t^{-2\alpha})$ uses the boundedness of $f_0(\cdot,p)$ along the characteristic; without it the remainder is only $O(t^{-2\alpha})[f_0(0,\mathbf x-\mathbf v_pt,p)-f_{\rm eq}(p)]$. For $\alpha=1$ the tail is exponential in $mt/(p^0\tau_c)$. This algebraic tail is a property of the proper-time clock, not of a spatial operator; Section 5 shows that it does not produce superluminal spatial tails.

---

## 4. Poincaré covariance, equilibria, and the base-point obstruction

### 4.1 Covariance of the Cauchy-problem family

Let $\Lambda\in SO^+(1,d)$ be a proper orthochronous Lorentz transformation and $b\in\mathbb R^{1+d}$ a translation. Set
$$
x'=\Lambda x+b,\qquad p'=\Lambda p.
\tag{4.1}
$$
The hyperplane $\Sigma_{n,a}$ is mapped to $\Sigma_{n',a'}$ with
$$
n'=\Lambda n,\qquad a'=a+n'\cdot b.
\tag{4.2}
$$
Indeed, $n'\cdot x'=n\cdot x+n'\cdot b=a+n'\cdot b$ for $x\in\Sigma_{n,a}$.

Given a distribution $f$, define the Poincaré-transformed distribution by
$$
f'(x',p'):=f(x,p),\qquad x=\Lambda^{-1}(x'-b),\quad p=\Lambda^{-1}p'.
\tag{4.3}
$$
Because $f$ is scalar, this is the standard action on phase-space functions. The measure $d\mu_m$ is Lorentz invariant:
$$
d\mu_m(p')=d\mu_m(p)
\tag{4.4}
$$
(since $\det\Lambda=1$ and $d^dp'/p'^0=d^dp/p^0$ on the mass shell). Therefore $N^\mu$ and $T^{\mu\nu}$ transform as four-vector and four-tensor respectively.

### Theorem 4.1 (Poincaré covariance of the family of initial-value problems)

Let $0<\alpha\le1$. A distribution $f$ solves (PT-C) on the future of $\Sigma_{n,a}$ if and only if $f'$ defined by (4.3) solves (PT-C) on the future of $\Sigma_{n',a'}$ with the corresponding transformed initial data $f_0'(x',p')=f_0(x,p)$ and the correspondingly transformed equilibrium profile $f_{\rm eq}'(p')=f_{\rm eq}(\Lambda^{-1}p')$ (i.e. $f_{\rm eq}'(\Lambda p)=f_{\rm eq}(p)$).

**Proof.** Let $(x',p')$ be on the future side of $\Sigma_{n',a'}$, and set
$$
s'=s_{n',a'}(x',p')=\frac{m(n'\cdot x'-a')}{n'\cdot p'},\qquad
x_0'=x'-\frac{p'(n'\cdot x'-a')}{n'\cdot p'}.
$$
Using $n'=\Lambda n$, $a'=a+n'\cdot b$, $x'=\Lambda x+b$, $p'=\Lambda p$,
$$
n'\cdot x'-a'=(\Lambda n)\cdot(\Lambda x+b)-(a+n'\cdot b)
=n\cdot x+n'\cdot b-a-n'\cdot b=n\cdot x-a,
$$
and $n'\cdot p'=n\cdot p$. Hence
$$
s'=\frac{m(n\cdot x-a)}{n\cdot p}=s_{n,a}(x,p).
\tag{4.5}
$$
Moreover
$$
x_0'=\Lambda x+b-\frac{\Lambda p(n\cdot x-a)}{n\cdot p}
=\Lambda\left(x-\frac{p(n\cdot x-a)}{n\cdot p}\right)+b
=\Lambda x_0+b.
\tag{4.6}
$$
Along the characteristic,
$$
x'(s)=x_0'+\frac{p'}{m}s=\Lambda x_0+b+\frac{\Lambda p}{m}s
=\Lambda\Big(x_0+\frac{p}{m}s\Big)+b,
\tag{4.7}
$$
so if $F(s,p)=f(x_0+(p/m)s,p)$ and $F'(s,p')=f'(x_0'+(p'/m)s,p')$, then
$$
F'(s,\Lambda p)=f(\Lambda^{-1}(\Lambda x_0+b+\Lambda p s/m-b),\Lambda^{-1}\Lambda p)
=f(x_0+(p/m)s,p)=F(s,p).
\tag{4.8}
$$
In particular $F'(s,p')$ has the same proper-time dependence. Since $s$ is a scalar and the Caputo derivative uses the same lower terminal $s=0$ on each side, ${}^CD_s^\alpha$ commutes with the transformation:
${}^CD_s^\alpha F'(s,\Lambda p)={}^CD_s^\alpha F(s,p)$.
The profile $f_{\rm eq}(p)$ is scalar: $f_{\rm eq}'(\Lambda p)=f_{\rm eq}(p)$. Thus (PT-C) is preserved. The initial data transform as $f_0'(x',p')=f_0(x,p)$ on $\Sigma_{n',a'}$. The converse follows by applying the inverse transformation. $\square$

### Remark 4.2 (What covariance means here)

Theorem 4.1 says that the **rule** "solve (PT-C) on a spacelike Cauchy hyperplane" is Poincaré covariant. A fixed choice $n=(1,\mathbf0)$ is a choice of initial-data hyperplane, not a preferred frame in the law: under a boost it is mapped to the tilted hyperplane $\Sigma_{\Lambda n,a'}$. The material derivative $p\cdot\partial/m$ and the proper time $s$ are Lorentz scalars. This is the correct sense in which the Caputo proper-time equation is Lorentz covariant.

It is **not** true that a nonzero solution evolved from $\Sigma_{n,a}$ can be re-initialized on a different Cauchy hyperplane and continue to satisfy a homogeneous Caputo equation of the same order. That failure is intrinsic to fractional memory and is quantified in Proposition 4.4.

### 4.2 Jüttner equilibrium

For $\beta>0$ and a future timelike unit vector $U$ ($U^2=1$, $U^0>0$), define
$$
f_J^{(\beta,U)}(p)=A(\beta,m,d)\exp(-\beta\,U\cdot p),
\qquad p\in\mathcal H_m^+,
\tag{4.9}
$$
where $A>0$ is chosen so that $\int_{\mathcal H_m^+}f_J^{(\beta,U)}(p)\,d\mu_m(p)=1$; in $d=3$ one has the standard Bessel normalization. (The normalization is not needed for any identity below.)

### Proposition 4.3 (Stationarity, Lorentz covariance and no preferred frame)

(i) $f_J^{(\beta,U)}$ is constant along every free timelike geodesic, hence solves (PT-C) for every $0<\alpha\le1$ and every Cauchy hyperplane $\Sigma_{n,a}$. In particular, $f_{\rm eq}=f_J^{(\beta,U)}$ is a stationary equilibrium.

(ii) Under a Poincaré transformation $(\Lambda,b)$, $f_J^{(\beta,U)}$ transforms to $f_J^{(\beta,\Lambda U)}$. Thus the family of Jüttner equilibria is Lorentz covariant; $U$ is the four-velocity of the equilibrium frame (the macroscopic rest frame of the gas), not a preferred frame of the dynamical law.

**Proof.** $f_J$ depends on $p$ only, and $\partial_\mu f_J(p)=0$, so $p\cdot\partial f_J=0$; hence $D_s f_J=0$, and the constant function $f=f_{\rm eq}=f_J$ solves (PT-C). Under (4.3),
$$
f_J'(\Lambda p)=f_J(p)=A e^{-\beta U\cdot p}
=A e^{-\beta (\Lambda U)\cdot(\Lambda p)}
=f_J^{(\beta,\Lambda U)}(\Lambda p),
$$
using Lorentz invariance of the scalar product. $\square$

### 4.3 The Caputo base-point obstruction

### Proposition 4.4 (No local re-initialization of Caputo relaxation for $\alpha<1$)

Let $0<\alpha<1$, and let $h$ be a nontrivial solution of ${}^CD_s^\alpha h=-\tau_c^{-\alpha}h$ on $[0,\infty)$ (or a classical solution on an interval) with base point $s=0$. Suppose that at some $s_0>0$, $h(s_0)\ne0$ and $h$ is $C^1$ in a neighbourhood of $s_0$ (for example, a mild solution with smooth initial data, since $\phi_\alpha$ is $C^\infty$ on $(0,\infty)$). Then the function $g(\delta):=h(s_0+\delta)$ does **not** satisfy the Caputo equation ${}^CD_\delta^\alpha g=-\tau_c^{-\alpha}g$ with base point $\delta=0$.

**Proof.** If $g$ satisfied the Caputo equation with base $0$, then evaluating at $\delta\downarrow0$ would give
$$
{}^CD_\delta^\alpha g(\delta)\longrightarrow -\tau_c^{-\alpha}g(0)\ne0.
\tag{4.10}
$$
On the other hand, since $g$ is $C^1$ near $0$ and $g'$ is bounded in a neighbourhood of $0$,
$$
|{}^CD_\delta^\alpha g(\delta)|
\le \frac{\|g'\|_\infty}{\Gamma(1-\alpha)}
\int_0^\delta (\delta-r)^{-\alpha}\,dr
=\frac{\|g'\|_\infty\,\delta^{1-\alpha}}{(1-\alpha)\Gamma(1-\alpha)}
\longrightarrow0
\quad(\delta\downarrow0),
\tag{4.11}
$$
because $1-\alpha>0$. This contradicts (4.10). $\square$

For $\alpha=1$ the Caputo derivative is the ordinary derivative and the equation is Markovian, so re-initialization is possible. Proposition 4.4 is the precise statement that a fractional Caputo relaxation state on a Cauchy hypersurface is **not** determined by the instantaneous value of $f$ alone: the history from the lower terminal is part of the data. In the covariant formulation, the lower terminal is the intersection with the chosen Cauchy hypersurface, and it transforms consistently under Poincaré maps as proved in Theorem 4.1.

---

## 5. Finite propagation speed and domain dependence

The Mittag-Leffler tail (3.10) is algebraic in proper time. It is natural to ask whether it creates a superluminal spatial tail. In this model it does not: the fractional derivative acts only along the free timelike characteristic, and the momentum $p$ remains fixed on the mass shell.

### Theorem 5.1 (Domain of dependence and finite light-speed support)

Let $f_\alpha$ be the mild solution (3.2) on the future of $\Sigma_{n,a}$.

(i) For every $x$ on the future side of $\Sigma_{n,a}$ and every $p\in\mathcal H_m^+$,
$$
f_\alpha(x,p)-f_{\rm eq}(p)
\quad\text{depends only on}\quad
f_0(x_0,p)-f_{\rm eq}(p),
\qquad x_0=x-\frac{p(n\cdot x-a)}{n\cdot p}\in\Sigma_{n,a}.
\tag{5.1}
$$
Thus the domain of dependence of $f_\alpha(x,p)$ is contained in the intersection of $\Sigma_{n,a}$ with the past light cone of $x$ along momentum $p$.

(ii) Suppose in the laboratory frame $n=(1,\mathbf0)$, $a=0$ that for each $p$, the initial deviation $f_0(0,\mathbf y,p)-f_{\rm eq}(p)$ is supported in a ball $|\mathbf y|\le R_p$. Then for all $t\ge0$,
$$
f_\alpha(t,\mathbf x,p)-f_{\rm eq}(p)=0
\quad\text{whenever}\quad
|\mathbf x|>R_p+|\mathbf v_p|t,
\qquad \mathbf v_p=\frac{\mathbf p}{p^0}.
\tag{5.2}
$$
Since $|\mathbf v_p|<1$, the perturbation propagates strictly inside the future light cone. If $R_p\le R$ for all relevant $p$, the support is contained in the ball $|\mathbf x|\le R+t$ for all $t\ge0$.

(iii) In arbitrary Cauchy hyperplane coordinates, the support is contained in the causal future $J^+(\operatorname{supp}h_0\cap\Sigma_{n,a})$; in particular no event outside the future light cone of the initial support can be affected.

**Proof.** Part (i) is immediate from (3.2): the only dependence on the initial data is through $f_0(x_0,p)$ evaluated at the intersection point (1.4). For (ii), in the laboratory frame (3.9) gives
$$
f_\alpha(t,\mathbf x,p)-f_{\rm eq}(p)
=\phi_\alpha\!\left(\frac{mt}{p^0\tau_c}\right)
\left[f_0(0,\mathbf x-\mathbf v_pt,p)-f_{\rm eq}(p)\right].
$$
The prefactor is finite (and positive for $t\ge0$); this vanishes if $\mathbf x-\mathbf v_pt$ is outside the support of $f_0-f_{\rm eq}$. Hence $\mathbf x\in\operatorname{supp}(f_0-f_{\rm eq})+t\mathbf v_p$, which gives (5.2). Since $|\mathbf v_p|=|\mathbf p|/\sqrt{|\mathbf p|^2+m^2}<1$, the speed is strictly less than one for finite momentum. Part (iii) restates the timelike nature of the characteristics $x=x_0+(p/m)s$: the event $x$ lies in the future of $x_0$ because $p$ is future timelike and $s\ge0$. $\square$

### Remark 5.2 (No spatial tail, but slow temporal disappearance)

Theorem 5.1 shows that the algebraic tail $t^{-\alpha}$ in (3.10) is a **temporal** decay of the amplitude inside the propagated support, not a spread outside the light cone. For a compactly supported perturbation at $t=0$, the support at time $t$ is contained in the ball of radius $R+t$, and the solution remains zero outside it for every finite $t$ and every $\alpha\in(0,1]$. This is a sharp contrast with fractional powers of spatial operators or spacetime operators whose fundamental solutions typically have nonlocal tails; it is a consequence of placing the fractional operator on proper time along the mass-shell flow rather than on spacetime coordinates.

### Remark 5.3 (High-energy modes and proper-time clock)

At fixed laboratory time $t$, the argument of $\phi_\alpha$ in (3.9) is $mt/(p^0\tau_c)$. For $p^0\gg m$ this is small; using $\phi_\alpha(z)=1-z^\alpha/\Gamma(1+\alpha)+O(z^{2\alpha})$, high-energy modes satisfy
$$
f_\alpha(t,\mathbf x,p)-f_{\rm eq}(p)
\approx
\left[1-\frac{1}{\Gamma(1+\alpha)}
\left(\frac{mt}{p^0\tau_c}\right)^\alpha\right]
\left[f_0(0,\mathbf x-\mathbf v_pt,p)-f_{\rm eq}(p)\right].
\tag{5.3}
$$
Thus ultra-relativistic particles relax very slowly in laboratory time, while the spatial transport speed approaches $1$. This momentum-dependent clock is absent in a coordinate-time Caputo model; see Section 8.

---

## 6. Energy conditions and relative entropy

Although Section 7 proves that the current and stress-energy are not conserved, the model is not a ghost model: nonnegative distributions produce nonnegative energy and causal currents, and the relaxation decreases a suitable relative entropy.

### Proposition 6.1 (Positivity of energy and causal currents)

Assume $f(x,\cdot)\ge0$ and the moments in (1.1) exist. Then:

(i) $N^\mu(x)$ is future causal: for every future causal vector $V$,
$$
V_\mu N^\mu(x)=\int (p\cdot V)f(x,p)\,d\mu_m(p)\ge0.
\tag{6.1}
$$
If $f\not\equiv0$ and $V$ is future timelike, the inequality is strict.

(ii) The weak energy condition holds:
$$
V_\mu V_\nu T^{\mu\nu}(x)
=\int (p\cdot V)^2 f(x,p)\,d\mu_m(p)\ge0
\tag{6.2}
$$
for every future causal $V$, and $T^{00}(x)\ge0$.

**Proof.** In the rest frame of a future timelike $V$, write $V=(V^0,\mathbf0)$ with $V^0=\sqrt{V^2}>0$. For $p\in\mathcal H_m^+$, $p\cdot V=p^0V^0\ge mV^0>0$. Hence $p\cdot V\ge m\sqrt{V^2}\ge0$ for future causal $V$ (with the null limit understood by continuity). Integrating with $f\ge0$ gives (6.1) and (6.2). Strictness for $f\not\equiv0$ and timelike $V$ follows because $p\cdot V>0$ and $f$ is nonnegative with positive integral. $\square$

### 6.1 Lagrangian relative entropy (a bath H-theorem)

Assume $f_{\rm eq}(p)>0$ on $\mathcal H_m^+$. For $f\ge0$ define the pointwise Bregman (relative-entropy) density
$$
\mathcal D(f|f_{\rm eq})
:=f\log\frac{f}{f_{\rm eq}}-f+f_{\rm eq}\ge0,
\tag{6.3}
$$
with the continuous convention $0\log0=0$ and $\mathcal D(0|f_{\rm eq})=f_{\rm eq}$. The inequality $\mathcal D\ge0$ is the elementary convexity inequality $x\log(x/y)-x+y\ge0$ for $x,y\ge0$, with equality iff $x=y$.

### Theorem 6.2 (Monotone decay of relative entropy along characteristics)

Let $f_{\rm eq}>0$, $f_0\ge0$, and let $f_\alpha$ be the solution (3.2). Fix a characteristic labeled by $(x_0,p)\in\Sigma_{n,a}\times\mathcal H_m^+$. Then
$$
s\longmapsto
\mathcal D(f_\alpha(x_0+(p/m)s,p)\,|\,f_{\rm eq}(p))
\tag{6.4}
$$
is nonincreasing on $[0,\infty)$, and is strictly decreasing whenever $f_0(x_0,p)\ne f_{\rm eq}(p)$ and $\phi_\alpha(s/\tau_c)\in(0,1)$.

More explicitly, with $\varphi=\phi_\alpha(s/\tau_c)$ and $f_\varphi=(1-\varphi)f_{\rm eq}+\varphi f_0$,
$$
\frac{d}{ds}\mathcal D(f_\varphi|f_{\rm eq})
=\frac{1}{\tau_c}\phi_\alpha'(s/\tau_c)\,
\big(f_0-f_{\rm eq}\big)\log\frac{f_\varphi}{f_{\rm eq}}
\le0.
\tag{6.5}
$$
Consequently, for localized data with integrable relative-entropy excess, the total Lagrangian relative entropy
$$
\mathfrak S(t):=\int_{\mathbb R^d}\!\!\int_{\mathcal H_m^+}
\mathcal D\big(f_\alpha(t,\mathbf x,p)\,|\,f_{\rm eq}(p)\big)
\,d\mu_m(p)\,d^dx
\tag{6.6}
$$
is nonincreasing in laboratory time and tends to $0$ as $t\to\infty$ (under the stated integrability assumptions).

**Proof.** Fix $p$ and $x_0$, and write $f_0=f_0(x_0,p)$, $f_{\rm eq}=f_{\rm eq}(p)$. For $\varphi\in[0,1]$ set $f_\varphi=(1-\varphi)f_{\rm eq}+\varphi f_0$. Differentiate $D(\varphi):=\mathcal D(f_\varphi|f_{\rm eq})$:
$$
D'(\varphi)=(f_0-f_{\rm eq})\log\frac{f_\varphi}{f_{\rm eq}},
\qquad
D''(\varphi)=\frac{(f_0-f_{\rm eq})^2}{f_\varphi}\ge0
\tag{6.7}
$$
whenever $f_\varphi>0$. Also $D(0)=0$ and $D'(0)=0$ (if $f_0=0$, use the continuous extension). Hence $D$ is convex on $[0,1]$, so $D'(\varphi)\ge0$ for $\varphi\in[0,1]$; equivalently
$$
(f_0-f_{\rm eq})\log\frac{f_\varphi}{f_{\rm eq}}\ge0.
\tag{6.8}
$$
Indeed the two factors have the same sign because $\log(f_\varphi/f_{\rm eq})$ has the sign of $f_\varphi-f_{\rm eq}=\varphi(f_0-f_{\rm eq})$. Now $f_\alpha=f_{\phi_\alpha(s/\tau_c)}$ along the characteristic, and by Lemma 2.2 $\phi_\alpha'(s/\tau_c)<0$. Applying the chain rule to (6.8) gives (6.5), hence monotonicity.

For the total entropy (6.6), in the laboratory frame we may change variable $\mathbf x\mapsto\mathbf x-\mathbf v_p t$ at fixed $t$ and $p$; the Jacobian is $1$. Thus
$$
\mathfrak S(t)=\int_{\mathbb R^d}\!\!\int_{\mathcal H_m^+}
\mathcal D\Big(
(1-\phi_\alpha(mt/(p^0\tau_c)))f_{\rm eq}(p)
+\phi_\alpha(mt/(p^0\tau_c))f_0(0,\mathbf y,p)
\,\Big|\,f_{\rm eq}(p)\Big)
\,d\mu_m(p)\,d^dy,
\tag{6.9}
$$
which is nonincreasing by the pointwise statement because $mt/(p^0\tau_c)$ increases with $t$ for every $p$. If the initial excess is integrable and dominated by an integrable function (e.g. a localized perturbation of a positive Jüttner equilibrium), dominated convergence and $\phi_\alpha(z)\to0$ give $\mathfrak S(t)\to0$. $\square$

**Interpretation.** Theorem 6.2 is an $H$-theorem relative to a fixed bath equilibrium: relaxation lowers the relative entropy of the distribution on each worldline. It does **not** contradict Section 7: the fixed equilibrium $f_{\rm eq}$ can exchange particles and energy with the perturbation, so this is not a closed-system H-theorem. In a closed relativistic gas, the equilibrium profile would have to be matched to conserved currents, which is precisely the obstruction quantified next.

---

## 7. Conservation no-go theorem

The equation (PT-C) is covariant and causal, but it is not conservative. We now give exact divergence identities and a strict sign theorem for positive perturbations.

### Theorem 7.1 (Exact divergence identities)

Let $f_\alpha$ be the mild solution (3.2), let $N^\mu$ and $T^{\mu\nu}$ be the currents (1.1), and assume the moment integrability of Assumption (A1). Then, on the future of $\Sigma_{n,a}$,
$$
\boxed{
\partial_\mu N^\mu(x)
=\frac{m}{\tau_c}\int_{\mathcal H_m^+}
\phi_\alpha'\!\left(\frac{s_{n,a}(x,p)}{\tau_c}\right)
h_0(x_0(x,p),p)\,d\mu_m(p)
}
\tag{7.1}
$$
and, for every $\nu$,
$$
\boxed{
\partial_\mu T^{\mu\nu}(x)
=\frac{m}{\tau_c}\int_{\mathcal H_m^+}
p^\nu\,
\phi_\alpha'\!\left(\frac{s_{n,a}(x,p)}{\tau_c}\right)
h_0(x_0(x,p),p)\,d\mu_m(p),
}
\tag{7.2}
$$
where $h_0(x_0,p)=f_0(x_0,p)-f_{\rm eq}(p)$. Equivalently, using Lemma 2.1(ii),
$$
\partial_\mu N^\mu(x)
=-\frac{m}{\tau_c^\alpha}
\int_{\mathcal H_m^+}
s_{n,a}(x,p)^{\alpha-1}
E_{\alpha,\alpha}\!\left(-\left(\frac{s_{n,a}(x,p)}{\tau_c}\right)^\alpha\right)
h_0(x_0(x,p),p)\,d\mu_m(p),
\tag{7.3}
$$
and similarly for $T^{\mu\nu}$ with an extra factor $p^\nu$ under the integral. For $\alpha=1$, $s^0E_{1,1}(-s/\tau_c)=e^{-s/\tau_c}$ and (7.1)--(7.2) read
$$
\partial_\mu N^\mu(x)
=-\frac{m}{\tau_c}\int e^{-s_{n,a}(x,p)/\tau_c}\,
h_0(x_0(x,p),p)\,d\mu_m(p),\qquad
\partial_\mu T^{\mu\nu}(x)
=-\frac{m}{\tau_c}\int p^\nu e^{-s/\tau_c}h_0\,d\mu_m(p).
\tag{7.4}
$$

**Proof.** Along a characteristic $x(s)=x_0+(p/m)s$, write $h(s,p)=f_\alpha(x(s),p)-f_{\rm eq}(p)=\phi_\alpha(s/\tau_c)h_0(x_0,p)$. By (3.6) and Lemma 2.1(ii),
$$
\partial_s h(s,p)
=\frac{1}{\tau_c}\phi_\alpha'(s/\tau_c)h_0(x_0,p)
=-\frac{1}{\tau_c}\left(\frac{s}{\tau_c}\right)^{\alpha-1}
E_{\alpha,\alpha}\!\left(-\left(\frac{s}{\tau_c}\right)^\alpha\right)h_0(x_0,p).
\tag{7.5}
$$
The chain rule along the characteristic gives
$$
\partial_\mu N^\mu(x)
=\int_{\mathcal H_m^+}p^\mu\partial_\mu f_\alpha(x,p)\,d\mu_m(p)
=\int_{\mathcal H_m^+}m\,\partial_s h(s_{n,a}(x,p),p)\,d\mu_m(p),
\tag{7.6}
$$
because $p^\mu\partial_\mu f=m\partial_s h$ along the flow (equation (1.5)). Substituting (7.5) gives (7.1) and (7.3). The same computation with an extra factor $p^\nu$ in the definition (1.1) of $T^{\mu\nu}$ gives (7.2). For $\alpha=1$, (2.4) and $E_{1,1}(-z)=e^{-z}$ give (7.4). $\square$

### Corollary 7.2 (Strict nonconservation for positive perturbations)

Let $h_0(x_0,p)\ge0$ a.e. on $\Sigma_{n,a}\times\mathcal H_m^+$. Fix an event $x$ with $s_{n,a}(x,p)>0$ for all $p$, and suppose that the function $p\mapsto h_0(x_0(x,p),p)$ is strictly positive on a set of positive $d\mu_m$-measure. Then, for every $0<\alpha\le1$,
$$
\partial_\mu N^\mu(x)<0,\qquad
\partial_\mu T^{\mu 0}(x)<0
\tag{7.7}
$$
at that event. Thus no nonzero nonnegative perturbation can satisfy the source-free local conservation laws $\partial_\mu N^\mu=0$ or $\partial_\mu T^{\mu 0}=0$ in this model.

**Proof.** For $0<\alpha<1$ and $s>0$, set $z=s/\tau_c>0$ in (2.8). Then
$$
s^{\alpha-1}E_{\alpha,\alpha}(-(s/\tau_c)^\alpha)
=s^{\alpha-1}z^{1-\alpha}\int_0^\infty r e^{-zr}K_\alpha(r)\,dr
=\tau_c^{\alpha-1}\int_0^\infty r e^{-zr}K_\alpha(r)\,dr>0.
\tag{7.8}
$$
Therefore $s^{\alpha-1}E_{\alpha,\alpha}(-(s/\tau_c)^\alpha)>0$ for all $s>0$. Equivalently $\phi_\alpha'(s/\tau_c)<0$. The integrands in (7.1) and (7.3) are then nonpositive when $h_0\ge0$, and strictly negative on a set of positive measure under the stated hypothesis. For $T^{\mu0}$, the extra factor $p^0>0$ preserves the strict sign. For $\alpha=1$, $e^{-s/\tau_c}>0$ gives the same conclusion. $\square$

### Corollary 7.3 (Explicit finite excess and total decay)

Let $f_{\rm eq}=f_J>0$ be a positive equilibrium profile (e.g. a Jüttner distribution), let $R>0$, and in the laboratory frame $n=(1,\mathbf0)$, $a=0$ take initial data
$$
f_0(0,\mathbf x,p)=f_J(p)+f_J(p)\mathbf 1_{\{|\mathbf x|<R\}}.
\tag{7.9}
$$
Then $f_\alpha(t,\mathbf x,p)=f_J(p)+h_\alpha(t,\mathbf x,p)$ with
$$
h_\alpha(t,\mathbf x,p)
=\phi_\alpha\!\left(\frac{mt}{p^0\tau_c}\right)
f_J(p)\mathbf 1_{\{|\mathbf x-\mathbf v_p t|<R\}}\ge0.
\tag{7.10}
$$
The excess particle number and excess energy over the equilibrium background,
$$
Q_{\rm ex}(t):=\int_{\mathbb R^d}\!\!\int_{\mathcal H_m^+}
p^0 h_\alpha(t,\mathbf x,p)\,d\mu_m(p)\,d^dx,
\tag{7.11}
$$
$$
E_{\rm ex}(t):=\int_{\mathbb R^d}\!\!\int_{\mathcal H_m^+}
(p^0)^2 h_\alpha(t,\mathbf x,p)\,d\mu_m(p)\,d^dx,
\tag{7.12}
$$
are finite, positive for $0\le t<\infty$, strictly decreasing for $t>0$, and satisfy
$$
Q_{\rm ex}'(t)
=\frac{m}{\tau_c}\,V_dR^d
\int_{\mathcal H_m^+}
\phi_\alpha'\!\left(\frac{mt}{p^0\tau_c}\right)f_J(p)\,d\mu_m(p)<0,
\tag{7.13}
$$
$$
E_{\rm ex}'(t)
=\frac{m}{\tau_c}\,V_dR^d
\int_{\mathcal H_m^+}p^0
\phi_\alpha'\!\left(\frac{mt}{p^0\tau_c}\right)f_J(p)\,d\mu_m(p)<0,
\tag{7.14}
$$
and $\lim_{t\to\infty}Q_{\rm ex}(t)=\lim_{t\to\infty}E_{\rm ex}(t)=0$. Here $V_d$ is the volume of the unit ball in $\mathbb R^d$.

**Proof.** Formula (7.10) is (3.9) with $h_0=f_J\mathbf 1_{\{|\mathbf x|<R\}}$. To compute $Q_{\rm ex}$, change variable $\mathbf y=\mathbf x-\mathbf v_pt$ (Jacobian $1$):
$$
Q_{\rm ex}(t)
=V_dR^d\int_{\mathcal H_m^+}p^0
\phi_\alpha\!\left(\frac{mt}{p^0\tau_c}\right)f_J(p)\,d\mu_m(p).
\tag{7.15}
$$
Differentiating under the integral for $t>0$ (on $[t_0,T]\subset(0,\infty)$, $|\phi_\alpha'(mt/(p^0\tau_c))|\le C(mt/(p^0\tau_c))^{\alpha-1}\le C'(p^0)^{1-\alpha}$, so the integrand is dominated by an integrable multiple of $f_J$ since $\int (p^0)^{1-\alpha}f_J\,d\mu_m<\infty$), and using $\partial_t\phi_\alpha(mt/(p^0\tau_c))=\frac{m}{p^0\tau_c}\phi_\alpha'$, gives (7.13); the resulting derivative behaves like $t^{\alpha-1}$ as $t\downarrow0$ (which is integrable since $\alpha>0$), so $Q_{\rm ex}$ is strictly decreasing on $(0,\infty)$ by integrating (7.13) from any $t_0>0$ to $t$. Since $\phi_\alpha'<0$ and $f_J>0$, $Q_{\rm ex}'(t)<0$. The argument for $E_{\rm ex}$ is identical with an extra factor $p^0$. Finally $\phi_\alpha(z)\to0$ as $z\to\infty$; for every fixed $p$, $mt/(p^0\tau_c)\to\infty$ as $t\to\infty$, and dominated convergence with $\phi_\alpha\le1$ and integrability of $p^0f_J$ and $(p^0)^2f_J$ gives both limits zero. $\square$

### Corollary 7.4 (Mellin injectivity: no nonzero radial compact perturbation conserves the current)

Consider the laboratory frame $n=(1,\mathbf0)$, $a=0$ and a spatially homogeneous, rotationally invariant perturbation $h_0(p)=h(p^0)$ supported in a compact interval $p^0\in[m,P]$ (and all spatial momenta on the sphere). Let $0<\alpha\le1$, and suppose the moment integrability needed for (7.1) holds (positivity of $f$ is not needed for the divergence identity). If the corresponding solution (3.2) satisfies $\partial_\mu N^\mu(t)=0$ for all $t>0$, then $h=0$ a.e.

**Proof.** Since $h_0$ is independent of $\mathbf x$, $N^i$ is independent of $\mathbf x$ (and $N^i=0$ if $f_{\rm eq}$ is lab-isotropic); hence $\partial_\mu N^\mu=\partial_tN^0$ depends only on $t$. Set $c=m/\tau_c$ and $u=1/p^0\in[1/P,1/m]$. After integrating over angular variables, the exact divergence identity (7.1) has the form
$$
\partial_\mu N^\mu(t)
=\frac{m}{\tau_c}\int_{1/P}^{1/m}\phi_\alpha'(c t u)\,g(u)\,du,
\tag{7.16}
$$
where $g$ is a compactly supported integrable function on $[1/P,1/m]$ obtained from the radial measure and $h$; $g=0$ iff $h=0$.

For $0<\alpha<1$ the Mellin transform of $-\phi_\alpha'$ is
$$
M(s):=\int_0^\infty v^{s-1}\big(-\phi_\alpha'(v)\big)\,dv
=\Gamma(s)\int_0^\infty r^{1-s}K_\alpha(r)\,dr,
\qquad 1-\alpha<\Re s<1+\alpha,
\tag{7.17}
$$
where the interchange follows from the representation $-\phi_\alpha'(v)=\int_0^\infty r e^{-vr}K_\alpha(r)\,dr$ (Lemma 2.2) and the Gamma integral; both integrals converge absolutely in the stated strip. In particular $M(s)>0$ for every real $s\in(1-\alpha,1+\alpha)$. For $\alpha=1$, $M(s)=\Gamma(s)>0$ for $\Re s>0$. For any $s$ in this strip, Fubini's theorem (justified by the compact support of $g$ away from $u=0$) gives
$$
\int_0^\infty t^{s-1}\partial_\mu N^\mu(t)\,dt
=-\frac{m}{\tau_c}M(s)\int_{1/P}^{1/m}(c u)^{-s}g(u)\,du.
\tag{7.18}
$$
If $\partial_\mu N^\mu(t)=0$ for all $t>0$, the left-hand side is zero. Since $M(s)\ne0$, we obtain
$\int_{1/P}^{1/m} u^{-s}g(u)\,du=0$ for every $s$ in a nonempty open real interval. The function $s\mapsto\int u^{-s}g(u)\,du$ is entire (or analytic in a strip) because $u$ lies in a compact subset of $(0,\infty)$, and it vanishes on an interval; hence it vanishes identically and, by Mellin/Fourier inversion, $g=0$. Thus $h=0$. $\square$

### Remark 7.5 (What is, and is not, a fractional-specific obstruction)

Corollary 7.2 holds for every $0<\alpha\le1$, including $\alpha=1$: a relaxation sink to a fixed global equilibrium with the rate $m/\tau_c$ per proper time destroys positive excess particle number and energy. Thus the nonconservation is not solely an artifact of fractional order; it is a structural consequence of combining a fixed bath equilibrium with a proper-time relaxation rate and no source matching. For $\alpha<1$, there is an additional momentum-dependent noncommutation: the kernel in (7.3) depends on $p$ through $s=mt/p^0$, so even if initial total current and energy are arranged to agree with $f_{\rm eq}$ (which requires sign-changing perturbations), the proper-time fractional kernel weights different momenta differently and the matching cannot be preserved by the linear evolution. A closed conservative kinetic equation must replace the fixed sink by a current- and stress-energy-matched local equilibrium (as in Anderson--Witting type approximations) or add a source $S$ with $\int p^\mu S\,d\mu=0$. We leave the construction and analysis of such a conserving fractional collision operator open in Section 10.

---

## 8. Initial-data defects and the coordinate-time comparison

### 8.1 Riemann--Liouville proper-time relaxation

For completeness we record what happens if the Caputo derivative in (PT-C) is replaced by the Riemann--Liouville derivative (1.8) along each characteristic.

### Proposition 8.1 (RL relaxation: singular initial layer and loss of bounded positivity)

Let $0<\alpha<1$, $\tau>0$, and consider the RL equation
$$
\tau^\alpha\,{}^{RL}D_s^\alpha g(s)+g(s)=0,\qquad s>0,
\tag{8.1}
$$
with the natural RL initial datum
$$
c:=\lim_{s\downarrow0}I_s^{1-\alpha}g(s),
\tag{8.2}
$$
assumed to exist. In the class of real-valued functions for which the Laplace transform exists in a half-plane $\Re p>\sigma$ and $g$ is locally integrable on $[0,\infty)$, every solution has Laplace transform
$$
\widehat g(p)=\frac{\tau^\alpha c}{1+\tau^\alpha p^\alpha}
=\frac{c}{p^\alpha+\tau^{-\alpha}},
\qquad \Re p>\max(\sigma,0),
\tag{8.3}
$$
and hence
$$
g(s)=c\,s^{\alpha-1}E_{\alpha,\alpha}\!\left(-(s/\tau)^\alpha\right).
\tag{8.4}
$$
Consequently:

(i) if $c=0$, then $g\equiv0$;
(ii) if $c<0$, then $g(s)<0$ for all $s>0$;
(iii) if $c>0$, then
$$
g(s)=\frac{c}{\Gamma(\alpha)}s^{\alpha-1}+O(s^{2\alpha-1})
\quad(s\downarrow0),
\tag{8.5}
$$
so $g$ is unbounded at the base point and is not locally bounded on $[0,\infty)$.

In particular, for $0<\alpha<1$ the RL proper-time kinetic equation has **no** nontrivial bounded nonnegative solution: $c>0$ produces an unbounded (though locally integrable) singularity $s^{\alpha-1}$ at the base point, and $c<0$ produces a negative distribution (which cannot be a physical phase-space density). For $\alpha=1$, $c=g(0+)$ and (8.4) is $g(s)=ce^{-s/\tau}$, which is bounded and positive for $c>0$; at $\alpha=1$ RL and Caputo coincide on absolutely continuous data.

**Proof.** The Laplace transform of the Riemann--Liouville derivative on $[0,\infty)$ is
$$
\mathcal L\{{}^{RL}D_s^\alpha g\}(p)
=p^\alpha\widehat g(p)-c,
\tag{8.6}
$$
where $c=\lim_{s\downarrow0}I_s^{1-\alpha}g(s)$ (standard; cf. Podlubny and the project inputs on Caputo/RL initial-data defects). Applying $\mathcal L$ to (8.1) gives
$$
\tau^\alpha(p^\alpha\widehat g-c)+\widehat g=0
\quad\Longrightarrow\quad
\widehat g=\frac{\tau^\alpha c}{1+\tau^\alpha p^\alpha}.
\tag{8.7}
$$
Using the standard inverse Laplace transform
$$
\mathcal L\{s^{\alpha-1}E_{\alpha,\alpha}(-\lambda s^\alpha)\}(p)
=\frac{1}{p^\alpha+\lambda},\qquad p^\alpha+\lambda\ne0,
\tag{8.8}
$$
with $\lambda=\tau^{-\alpha}$ gives (8.4). The small-$s$ behavior follows from $E_{\alpha,\alpha}(0)=1/\Gamma(\alpha)$ and positivity of $E_{\alpha,\alpha}(-z^\alpha)$ from Lemma 2.2. Uniqueness in the Laplace class follows from (8.3). $\square$

**Remark 8.2.** Proposition 8.1 explains why the Caputo formulation (PT-C), not the RL formulation (8.1), is the relevant kinetic initial-value problem for bounded nonnegative distributions on a Cauchy slice. This reproduces, in the relativistic kinetic setting, the general Caputo/RL initial-data dichotomy established in the prior project inputs. The base-point obstruction of Proposition 4.4 applies equally to the RL formulation.

### 8.2 Coordinate-time Caputo transport is not Lorentz covariant

A natural laboratory-time alternative to (PT-C) is to use the particle's laboratory time $t$ as the clock along the free characteristic $d\mathbf x/dt=\mathbf v_p$, with Caputo lower terminal at $t=0$:
$$
\tau_c^\alpha\,{}^{C}D_t^\alpha h_{CT}(t,\mathbf x,p)+h_{CT}(t,\mathbf x,p)=0
\quad\text{along}\quad
\mathbf x(t)=\mathbf x_0+\mathbf v_p t,\quad \mathbf v_p=\frac{\mathbf p}{p^0}.
\tag{CT-C}
$$
This is the coordinate-time analogue of (PT-C): the clock is $t$ (not proper time $s=t/\gamma_p=m t/p^0$). With initial data $h_0(0,\mathbf x,p)$ on $t=0$, its unique mild solution is
$$
h_{CT}(t,\mathbf x,p)
=\phi_\alpha\!\left(\frac{t}{\tau_c}\right)
h_0(0,\mathbf x-\mathbf v_p t,p).
\tag{8.9}
$$
In particular, for spatially homogeneous initial data $h_0(0,\mathbf x,p)=h_0(p)$,
$$
h_{CT}(t,\mathbf x,p)=\phi_\alpha(t/\tau_c)h_0(p).
\tag{8.10}
$$

### Proposition 8.3 (Boost noncovariance of coordinate-time Caputo transport)

Let $0<\alpha\le1$. Let $h_0(p)$ be nonzero for some momentum $p$, and let $h_{CT}$ be the spatially homogeneous solution (8.10). Apply a nonzero Lorentz boost in the $1$-direction with rapidity $\eta\ne0$, velocity parameter $\beta=\tanh\eta\in(-1,1)$, $\gamma=(1-\beta^2)^{-1/2}>1$:
$$
t=\gamma(t'+\beta x'^1),\qquad x^1=\gamma(x'^1+\beta t'),\qquad p'=\Lambda p.
\tag{8.11}
$$
Define the boosted distribution
$$
\widetilde h(t',x'^1,p'):=h_{CT}(t,\mathbf x,p)
=\phi_\alpha\!\left(\frac{\gamma(t'+\beta x'^1)}{\tau_c}\right)h_0(p).
\tag{8.12}
$$
Along a primed free characteristic $x'^1(t')=x_0'^1+v_{p'}^1t'$, where $v_{p'}^1=p'^1/p'^0$, the laboratory time is
$$
t=\gamma\left(t'+\beta x_0'^1+\beta v_{p'}^1t'\right)=a+\lambda t',
\qquad a:=\gamma\beta x_0'^1,\qquad
\lambda:=\gamma\bigl(1+\beta v_{p'}^1\bigr)>0 .
\tag{8.13}
$$
Then:

(i) for $0<\alpha<1$, when $a=\gamma\beta x_0'^1>0$ and $h_0(p)\ne0$, $\widetilde h$ does **not** satisfy the primed coordinate-time (material) Caputo equation ${}^CD_{t'}^\alpha\widetilde h=-\tau_c^{-\alpha}\widetilde h$ with Caputo base $t'=0$ on any right neighbourhood of $t'=0$: the residual tends to $\tau_c^{-\alpha}\widetilde h|_{t'=0}\ne0$ as $t'\downarrow0$, so the equation fails for all sufficiently small $t'>0$ (it may still hold at isolated $t'>0$). At events with $a<0$, the point $t'=0$ maps to negative laboratory time $t=a<0$, outside the forward solution domain, so the fixed-$x'^1$ formulation is ill-posed there. At $a=0$, $\widetilde h$ solves the primed homogeneous equation with rate $(\lambda/\tau_c)^\alpha$; it coincides with $-\tau_c^{-\alpha}\widetilde h$ only when $\lambda=1$;

(ii) for $\alpha=1$, the material residual is
$$
\tau_c\,D_{t'}\widetilde h+\widetilde h
=(1-\lambda)\widetilde h,
\qquad D_{t'}:=\partial_{t'}+v_{p'}^1\partial_{x'^1},
\tag{8.14}
$$
so failure of the primed CT equation occurs whenever $\lambda\ne1$ and $\widetilde h\ne0$. At a special momentum satisfying $\lambda=1$ (for example $\beta=3/5$, $\gamma=5/4$, $v_{p'}^1=-1/3$), the $\alpha=1$ equation is accidentally satisfied along that characteristic. Coordinate-time Caputo relaxation therefore selects the laboratory hypersurface $t=0$ for generic momenta; it is not a Lorentz-covariant relativistic kinetic equation.

**Proof.** Fix $p'$ with $h_0(p)=h_0(\Lambda^{-1}p')\ne0$. Along a primed free characteristic $x'^1(t')=x_0'^1+v_{p'}^1t'$, the function
$$
g(t'):=\widetilde h\bigl(t',x_0'^1+v_{p'}^1t',p'\bigr)
=\phi_\alpha\!\left(\frac{a+\lambda t'}{\tau_c}\right)h_0(p)
\tag{8.15}
$$
has $a=\gamma\beta x_0'^1$ and $\lambda=\gamma(1+\beta v_{p'}^1)>0$. If $a>0$ and $0<\alpha<1$, then $g$ is $C^\infty$ near $t'=0$ and $g(0)=\phi_\alpha(a/\tau_c)h_0(p)\ne0$ by Lemma 2.2. Its Caputo derivative from base $t'=0$ tends to $0$ as $t'\downarrow0$, while the primed equation would require $-\tau_c^{-\alpha}g(0)\ne0$, a contradiction. If $a=0$, then $g(t')=\phi_\alpha(\lambda t'/\tau_c)h_0(p)$ satisfies ${}^CD_{t'}^\alpha g=-(\lambda/\tau_c)^\alpha g$, which equals $-\tau_c^{-\alpha}g$ precisely when $\lambda=1$. For $\alpha=1$, $g(t')=e^{-(a+\lambda t')/\tau_c}h_0(p)$ and
$$
\tau_c g'(t')+g(t')=(1-\lambda)g(t'),
\tag{8.16}
$$
which vanishes only when $\lambda=1$. This proves (i)--(ii). $\square$

### Remark 8.4 (Exact clock comparison: proper time versus laboratory time)

For the homogeneous perturbation $h_0(p)$, the two models give in the laboratory frame
$$
h_{PT}(t,p)=\phi_\alpha\!\left(\frac{m t}{p^0\tau_c}\right)h_0(p),
\qquad
h_{CT}(t,p)=\phi_\alpha\!\left(\frac{t}{\tau_c}\right)h_0(p).
\tag{8.18}
$$
They differ for every moving momentum $p^0>m$. Near $t=0$ (with $h_0(p)\ne0$, so that the ratio below is defined),
$$
\frac{h_{PT}(t,p)-h_0(p)}{h_{CT}(t,p)-h_0(p)}
\longrightarrow
\left(\frac{m}{p^0}\right)^\alpha=\gamma_p^{-\alpha}
\qquad(t\downarrow0).
\tag{8.19}
$$
Thus proper-time Caputo relaxation has the Lorentz time-dilation factor $\gamma^{-\alpha}$ in its short-time fractional clock, whereas coordinate-time Caputo relaxation has no such factor and fails covariance. For $\alpha=1$, the corresponding rates are $m/(p^0\tau_c)=\gamma_p^{-1}/\tau_c$ and $1/\tau_c$. Both models have finite spatial propagation speed (Section 5 applies to (8.9) with the same characteristic speed $|\mathbf v_p|<1$); the failure of (CT-C) is **frame dependence**, not spatial acausality.

---

## 9. Summary of what is possible and impossible

| Property | Proper-time Caputo (PT-C) | Proper-time RL (8.1) | Coordinate-time Caputo (CT-C) |
|---|---|---|---|
| What is differentiated | proper time $s$ along $p$ | proper time $s$ along $p$ | lab time $t$ along $\mathbf v_p$ |
| Base point / initial data | Cauchy hyperplane $\Sigma_{n,a}$ | Cauchy hyperplane, natural RL datum $c$ | lab hypersurface $t=0$ |
| Poincaré covariance | yes as a family of Cauchy problems (Thm. 4.1) | yes as a family | no (Prop. 8.3) |
| Nonnegativity $f\ge0$ | yes for $0<\alpha\le1$ (Thm. 3.1) | no bounded nontrivial solution for $0<\alpha<1$ (Prop. 8.1) | yes for $0<\alpha\le1$ |
| Local re-initialization | no for $0<\alpha<1$ (Prop. 4.4) | no | no |
| Finite propagation speed | yes (Thm. 5.1) | yes along characteristics if a solution exists | yes along characteristics |
| Mass shell | fixed $p\in\mathcal H_m^+$ | fixed $p$ | fixed $p$ |
| Jüttner equilibrium | stationary for any $U$, covariant (Prop. 4.3) | stationary for any $U$ | only lab-isotropic stationary form; not boost covariant |
| Energy positivity | weak energy condition holds (Prop. 6.1) | fails positivity if $c>0$ singular; if $c<0$ negative | holds |
| Relative entropy | decays along characteristics (Thm. 6.2) | not applicable to sign-changing/negative distributions | decays along characteristics |
| Current / stress-energy conservation | **fails** for positive perturbations (Thm. 7.1, Cor. 7.2); explicit excess decay (Cor. 7.3) | fails | fails |
| Long-time tail at fixed $p$ | $t^{-\alpha}/\Gamma(1-\alpha)$ (Cor. 2.3, (3.10)) | different singular class | $t^{-\alpha}/\Gamma(1-\alpha)$ |
| Momentum-dependent clock | present: $\gamma_p^{-\alpha}$ short-time factor (8.19) | present | absent |

The table summarizes the main map. The proper-time Caputo equation is the only one in this list that combines manifest Poincaré covariance (as a Cauchy-problem family), bounded positivity for all $0<\alpha\le1$, finite propagation, and a covariant Jüttner equilibrium. The price is the conservation no-go theorem of Section 7; the fractional order additionally creates a base-point/history dependence and a momentum-dependent relaxation clock.

---

## 10. Open problems

1. **Conservative fractional collision operators.** Construct a nonlinear relativistic Boltzmann--BGK equation in which the collision term is fractional in proper time and conserves $N^\mu$ and $T^{\mu\nu}$ exactly, while remaining nonnegative and causal. The fixed-equilibrium obstruction of Theorem 7.1 shows that a local-equilibrium matching condition is necessary; its fractional version is nontrivial because a proper-time fractional derivative does not commute with momentum moments.
2. **Fractional H-theorem for closed systems.** Prove entropy production for a conserving fractional collision operator. Theorem 6.2 covers a bath equilibrium only; the closed-system case requires matching the equilibrium to the conserved currents and treating the nonlocal fractional derivative inside the collision integral.
3. **General Sonine kernels.** Replace the power kernel by a general Sonine pair $(\kappa,k)$ along proper time. Positivity of the relaxation response is known for completely monotone pairs from the accepted project inputs; the conservation no-go for positive perturbations should extend whenever the response is strictly decreasing, but a full classification of positive relaxation responses and of their tail/clock behavior remains open.
4. **Quantum statistics.** Extend positivity and entropy results to Fermi--Dirac or Bose--Einstein distributions with fractional proper-time relaxation, where the nonlinearity and the Pauli exclusion principle interact with the nonlocal clock.
5. **Electromagnetic and gravitational backreaction.** Couple the distribution to Maxwell or Einstein fields and determine whether the nonconservation can be absorbed into a source in the field equations, and whether a gauge-invariant conserved total stress-energy exists.
6. **Global-in-time existence and asymptotics for nonlinear models.** The linear solution (3.2) is explicit. For nonlinear fractional kinetic equations (e.g. Boltzmann with fractional collision kernel), global existence, decay rates, and stability of Jüttner equilibria are open.
7. **Identifiability from integrated observables.** The exact momentum-dependent clock (8.18)--(8.19) is distinguishable from coordinate-time relaxation in principle if momentum-resolved data are available. Whether fractional order and momentum-dependent ordinary relaxation can be distinguished from only integrated charge/energy data is an inverse-problem question related to the non-identifiability gauges of the prior project inputs; it is not settled here.
8. **Past-history (Weyl) formulation.** A fully local-in-time translation-invariant formulation on complete worldlines requires selecting a past history or a source. A systematic comparison of Caputo, Weyl--Marchaud and distributed-order clocks on the mass-shell phase space, including their domains and conservation defects, remains open.

---

## 11. Verification materials

The numerical checks of the identities are collected in `verify_kinetic.py`; the saved output is `verify_output.txt`. The script checks, at multiple orders $\alpha$:

- agreement of the spectral integral (2.6) with the Mittag-Leffler series (2.1);
- positivity of $K_\alpha$ and the derivative identity (2.4);
- the asymptotic coefficient $1/\Gamma(1-\alpha)$ in (2.10);
- the Caputo relaxation identity (2.3) term by term;
- the sign and magnitude of the conservation defect (7.1) by numerical differentiation of the exact solution in a 1+1D momentum integral;
- monotonicity of the relative entropy (6.5);
- the singular RL initial layer exponent (8.5);
- the failure of boost covariance of the coordinate-time Caputo solution (8.14)--(8.16);
- positivity of the Mellin transform $M(s)$ used in Corollary 7.4.

The identities in this report are analytic; the script is a check, not a proof.

## References and prior inputs

See `references_source.md` for the separation between classical relativity/kinetic-theory tools, fractional-calculus tools, accepted prior project inputs used here, and the results proved in this report.
