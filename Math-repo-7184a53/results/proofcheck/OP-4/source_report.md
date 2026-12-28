# Empty spectrum and sharp exponential resolvent growth for fractional complex Airy operators

## Scope and status

This report proves independently, without any claim of literature priority or physical interpretation, a self-contained spectral and pseudospectral theorem for the one-parameter family of non-self-adjoint fractional pseudodifferential operators

\[
H_{\alpha,\gamma}:=-(-\Delta)^\alpha+i\gamma x \qquad (\alpha>0,\ \gamma>0)
\]

on \(L^2(\mathbb R)\). The main results are: closedness on an explicit maximal domain, empty spectrum for every \(\alpha>0\) and \(\gamma>0\), an exact Volterra resolvent-kernel representation, and the sharp asymptotic formula

\[
\|(H_{\alpha,\gamma}-(-\mu+i\eta))^{-1}\|
\sim
\sqrt{\frac{\pi}{\gamma p}}\,
\mu^{-\frac{p-1}{2p}}
\exp\!\left(\frac{2p}{(p+1)\gamma}\mu^{1+1/p}\right),
\qquad \mu\to+\infty,\quad p=2\alpha,
\]

uniformly in \(\eta\in\mathbb R\). Thus the spectrum is empty while the \(\varepsilon\)-pseudospectrum reaches to the left at least like \(\big(\log(1/\varepsilon)\big)^{p/(p+1)}\), with an exponential resolvent norm. Exact right-half-plane asymptotics and the numerical range are also determined.

All constants, domains, Fourier conventions and scaling factors are specified below. The computer checks in `verification.py` and `verification_output.txt` are independent numerical corroboration, not substitutes for the proofs.

---

## 1. Conventions, spaces and Fourier reduction

Let \(L^2(\mathbb R)\) have the standard norm. Use the unitary Fourier transform

\[
\widehat f(\xi)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}e^{-ix\xi}f(x)\,dx .
\]

Then multiplication by \(x\) and differentiation satisfy
\(\widehat{x f}=i\widehat f'\), and \(-\Delta\) is the positive operator with multiplier \(|\xi|^2\). For \(\alpha>0\), define the fractional Laplacian \((-\Delta)^\alpha\) by functional calculus, i.e. as the operator of multiplication by \(|\xi|^{2\alpha}\) under this Fourier transform. Put

\[
p:=2\alpha>0.
\]

For \(\gamma>0\), let \(B_{p,\gamma}\) be the differential operator

\[
(B_{p,\gamma}v)(\xi)=-|\xi|^p v(\xi)-\gamma v'(\xi)
\]

on

\[
D(B_{p,\gamma})=\left\{v\in L^2(\mathbb R):v'\in L^2(\mathbb R),\ |\xi|^pv\in L^2(\mathbb R)\right\}.
\tag{1.1}
\]

The equality \(D(B_{p,\gamma})=H^1(\mathbb R)\cap\{v:|\xi|^pv\in L^2(\mathbb R)\}\) is the same statement. The set contains the Schwartz space, hence is dense.

Define \(H_{\alpha,\gamma}\) by Fourier conjugation,

\[
H_{\alpha,\gamma}:=\mathcal F^{-1}B_{p,\gamma}\mathcal F,\qquad p=2\alpha.
\tag{1.2}
\]

Equivalently, because \(\widehat{xf}=i\widehat f'\) and \(\widehat{f'}=i\xi\widehat f\),

\[
D(H_{\alpha,\gamma})
=
\left\{u\in L^2(\mathbb R):
xu\in L^2(\mathbb R),\ (-\Delta)^\alpha u\in L^2(\mathbb R)
\right\},
\tag{1.3}
\]

and on this domain

\[
H_{\alpha,\gamma}u=-(-\Delta)^\alpha u+i\gamma xu.
\tag{1.4}
\]

Indeed, \(v'=i\widehat{xu}\in L^2\) is equivalent to \(xu\in L^2\), and \(|\xi|^pv\in L^2\) is equivalent to \((-\Delta)^\alpha u\in L^2\). For \(\alpha=1\) this is the complex Airy operator \(u\mapsto u''+i\gamma xu\) on its maximal weighted domain; for \(\alpha=\tfrac12\) it is \(H=-\sqrt{-\Delta}+i\gamma x\). The arguments below work for every \(\alpha>0\).

Set

\[
F_p(s):=\int_0^s |u|^p\,du
=\frac{\operatorname{sgn}(s)|s|^{p+1}}{p+1},
\qquad F_p'(s)=|s|^p.
\tag{1.5}
\]

In particular \(F_p\) is strictly increasing and \(F_p(s)\to\pm\infty\) as \(s\to\pm\infty\).

---

## 2. Exact resolvent and empty spectrum

### Lemma 1 (weighted Volterra boundedness)

Fix \(p>0\), \(\gamma>0\), \(\lambda\in\mathbb C\). Put
\(\mu:=-\operatorname{Re}\lambda\) and

\[
\psi_\mu(s):=\frac{\mu s-F_p(s)}{\gamma}.
\tag{2.1}
\]

For \(q\in\{0,p\}\), define

\[
(T_qg)(\xi):=\int_{-\infty}^{\xi}|\xi|^q e^{\psi_\mu(\xi)-\psi_\mu(t)}g(t)\,dt .
\tag{2.2}
\]

Then \(T_q\in\mathcal B(L^2(\mathbb R))\) for both \(q=0\) and \(q=p\).

#### Proof

Set \(K_q(\xi,t):=|\xi|^qe^{\psi_\mu(\xi)-\psi_\mu(t)}\mathbf 1_{t\le \xi}\ge0\). Since

\[
\psi_\mu'(s)=\frac{\mu-|s|^p}{\gamma}\sim-\frac{|s|^p}{\gamma}
\qquad (|s|\to\infty),
\tag{2.3}
\]

\(\psi_\mu\) is strictly decreasing on each tail \(|s|>|\mu|^{1/p}\) and increases at most on the finite interval between the extrema.

We use the Schur test. The row sum is
\(R_q(\xi)=\int_{-\infty}^{\xi}K_q(\xi,t)\,dt\); the column sum is
\(C_q(t)=\int_t^\infty K_q(\xi,t)\,d\xi\).

For \(\xi\to+\infty\), split the \(t\)-integral at \(0\) and at \(\xi/2\). On \((-\infty,0]\), \(\int_{-\infty}^0e^{-\psi_\mu(t)}dt<\infty\) because \(\psi_\mu(t)\to+\infty\) as \(t\to-\infty\), and \(e^{\psi_\mu(\xi)}\to0\). On \([\xi/2,\xi]\), for large \(\xi\) both points lie in the right decreasing tail, where \(-\psi_\mu'(s)\ge c|s|^p\); hence
\(\psi_\mu(\xi)-\psi_\mu(t)\le-c|\xi|^p(\xi-t)\), and the integral is \(O(|\xi|^{-p})\).
On the remaining interval \([0,\xi/2]\), either it lies in a compact set or, for \(\xi\) large, \(\psi_\mu(\xi)-\psi_\mu(t)\le\psi_\mu(\xi)-\psi_\mu(\xi/2)\) there, which decays super-polynomially; this interval contributes even less. Thus \(R_q(\xi)=O(|\xi|^{q-p})\) as \(\xi\to+\infty\). For \(\xi\to-\infty\), on \((-\infty,\xi]\) all points lie in the left decreasing tail and \(-\psi_\mu'(s)\ge c|s|^p\ge c|\xi|^p\); integrating from \(t\) to \(\xi\) gives \(R_q(\xi)=O(|\xi|^{q-p})\). Therefore \(R_q\) is bounded for \(q=0\), and \(R_p\) is bounded as well.

For the column sum, as \(t\to+\infty\) the same tail bound gives
\(C_q(t)=O(t^{q-p})\). As \(t\to-\infty\), split the integral at \(\xi=t+|t|/2\). On \([t,t+|t|/2]\) one has \(|\xi|\ge |t|/2\), so the left-tail bound gives
\(\int_t^{t+|t|/2}|\xi|^q e^{\psi_\mu(\xi)}d\xi=O(|t|^{q-p}e^{\psi_\mu(t)})\). On \([t+|t|/2,\infty)\), the factor \(e^{\psi_\mu(\xi)}\le e^{\psi_\mu(t/2)}\) (after splitting again at \(0\)) makes the contribution super-polynomially small compared with \(e^{\psi_\mu(t)}\), while on every fixed half-line \([0,\infty)\) the weighted integral is finite because \(\psi_\mu(\xi)\to-\infty\) superlinearly. After multiplication by \(e^{-\psi_\mu(t)}\), the first part is \(O(|t|^{q-p})\) and the second tends to \(0\) because \(\psi_\mu(t)\to+\infty\). In particular \(C_q(t)\) is bounded for \(q=0,p\). All row and column sums are continuous and finite on compact sets, so their suprema are finite. The Schur test yields the claim. \(\square\)

### Proposition 2 (resolvent formula, closedness and empty spectrum)

Fix \(p>0\), \(\gamma>0\). For every \(\lambda\in\mathbb C\) define

\[
A_\lambda(s):=\frac{\lambda s+F_p(s)}{\gamma},
\tag{2.4}
\]

and, for \(f\in L^2(\mathbb R)\) and \(\xi\in\mathbb R\),

\[
(R_\lambda f)(\xi)
:=
-\frac1\gamma e^{-A_\lambda(\xi)}
\int_{-\infty}^{\xi}e^{A_\lambda(t)}f(t)\,dt .
\tag{2.5}
\]

Then the following hold.

1. The integral in (2.5) converges absolutely for every \(\xi\), and \(R_\lambda\in\mathcal B(L^2(\mathbb R))\).
2. \(R_\lambda f\in D(B_{p,\gamma})\) and
   \((B_{p,\gamma}-\lambda)R_\lambda f=f\) for every \(f\in L^2\).
3. \(\ker(B_{p,\gamma}-\lambda)=\{0\}\).
4. Consequently \(B_{p,\gamma}\) is closed, every \(\lambda\in\mathbb C\) belongs to the resolvent set, and
   \[
   (B_{p,\gamma}-\lambda)^{-1}=R_\lambda,\qquad
   \sigma(B_{p,\gamma})=\sigma(H_{\alpha,\gamma})=\varnothing .
   \tag{2.6}
   \]
   The resolvent is an entire operator-valued function of \(\lambda\).

#### Proof

Absolute convergence at the lower endpoint follows because
\(\operatorname{Re}A_\lambda(t)=(-\mu t+F_p(t))/\gamma\to-\infty\)
as \(t\to-\infty\) (the \(F_p(t)\sim-|t|^{p+1}/(p+1)\) term dominates the linear term). Put \(\psi=\psi_\mu\) as in (2.1). For \(t\le\xi\),

\[
\left|e^{-A_\lambda(\xi)}e^{A_\lambda(t)}\right|
=e^{\psi_\mu(\xi)-\psi_\mu(t)}.
\tag{2.7}
\]

Thus the modulus of the kernel of \(R_\lambda\) is dominated by
\(\gamma^{-1}\) times the kernel of \(T_0\) from Lemma 1, so \(R_\lambda\) is bounded on \(L^2\).

Moreover
\[
|\xi|^p\,|(R_\lambda f)(\xi)|
\le \gamma^{-1}\big(T_p|f|\big)(\xi),
\]
so \(|\xi|^pR_\lambda f\in L^2\) by Lemma 1. Since the integrand is locally integrable, the fundamental theorem of calculus applied to
\(e^{A_\lambda(\xi)}(R_\lambda f)(\xi)\) gives, in \(L^2_{\rm loc}\),
\[
(R_\lambda f)'(\xi)+\frac{\lambda+|\xi|^p}{\gamma}(R_\lambda f)(\xi)
=-\frac1\gamma f(\xi).
\]
The right-hand side is in \(L^2\), and we already know both
\(R_\lambda f\) and \(|\xi|^pR_\lambda f\) are in \(L^2\); hence
\((R_\lambda f)'\in L^2\). Therefore \(R_\lambda f\in D(B_{p,\gamma})\), and rearranging gives \((B_{p,\gamma}-\lambda)R_\lambda f=f\).

If \(u\in\ker(B_{p,\gamma}-\lambda)\), then \(u'+\frac{\lambda+|\xi|^p}{\gamma}u=0\), hence \(u=C e^{-A_\lambda}\) on the connected line. As \(\xi\to-\infty\),
\[
|e^{-A_\lambda(\xi)}|=e^{-\operatorname{Re}A_\lambda(\xi)}\longrightarrow+\infty
\]
superexponentially, so \(u\in L^2\) forces \(C=0\). This proves injectivity.

The range identity \(B-\lambda\) composed with \(R_\lambda\) gives surjectivity. Since \(R_\lambda\) is a bounded two-sided inverse of \(B-\lambda\), the graph of \(B-\lambda\) is closed: if \(u_n\to u\) and \((B-\lambda)u_n\to w\), then
\(u_n=R_\lambda(B-\lambda)u_n\to R_\lambda w\), so \(u=R_\lambda w\in D(B)\) and \((B-\lambda)u=w\). Thus \(B\) is closed. Fourier conjugation preserves closedness and spectrum. \(\square\)

**Remark.** One can see directly where the empty spectrum comes from. The homogeneous equation has the formal solution
\(\exp[-(\lambda\xi+F_p(\xi))/\gamma]\); it decays as \(\xi\to+\infty\) but grows superexponentially as \(\xi\to-\infty\) because \(F_p(\xi)\to-\infty\). No linear combination can be in \(L^2\) at both ends.

---

## 3. Sharp resolvent norm asymptotics

### Lemma 3 (dependence only on the real part)

Let \(\lambda=-\mu+i\eta\) with \(\mu\in\mathbb R\), \(\eta\in\mathbb R\). Define the unitary multiplication operator
\[
(M_\eta v)(\xi):=e^{-i\eta\xi/\gamma}v(\xi).
\]
Then
\[
M_\eta B_{p,\gamma}M_\eta^{-1}=B_{p,\gamma}-i\eta .
\tag{3.1}
\]
Consequently, for \(\lambda=-\mu+i\eta\) and \(\mu\) such that \(\lambda\notin\sigma(B)\) (here every \(\mu\)),
\[
\|(B_{p,\gamma}-\lambda)^{-1}\|
=
\|(B_{p,\gamma}+\mu)^{-1}\|.
\tag{3.2}
\]
Thus the resolvent norm depends only on \(\operatorname{Re}\lambda\).

#### Proof

For \(w=M_\eta v\), \(v=M_\eta^{-1}w=e^{i\eta\xi/\gamma}w\). Then
\[
-\gamma v'=e^{i\eta\xi/\gamma}(-\gamma w'-i\eta w),
\]
and multiplying by \(e^{-i\eta\xi/\gamma}\) gives
\(M_\eta(-\gamma\partial_\xi)M_\eta^{-1}=-\gamma\partial_\xi-i\eta\). Multiplication by \(|\xi|^p\) is unchanged. This gives (3.1), and unitary conjugation preserves norms. \(\square\)

### Lemma 4 (three-quadrant kernel estimate)

Assume \(\lambda=-\mu\) with \(\mu>0\) real. Put

\[
a:=\mu^{1/p},\qquad
\delta:=\frac{p}{p+1}\frac{a^{p+1}}{\gamma}
=\frac{p}{p+1}\frac{\mu^{1+1/p}}{\gamma}.
\tag{3.3}
\]

For \(t\le\xi\), the resolvent kernel in (2.5) carries an overall minus sign and is strictly nonpositive; with the nonnegative kernel \(Q_\mu=-R_{-\mu}\) (or absolute values), it equals

\[
K_\mu(\xi,t)
=
-\frac1\gamma e^{\psi_\mu(\xi)-\psi_\mu(t)}\mathbf 1_{t\le\xi},
\qquad
Q_\mu(\xi,t)=\frac1\gamma e^{\psi_\mu(\xi)-\psi_\mu(t)}\mathbf 1_{t\le\xi}.
\tag{3.4}
\]
All block norms \(P(\mu),\|K_{\mathcal I}\|,\|K_{\mathcal{II}}\|,\|K_{\mathcal{III}}\|\) below are unchanged, since they depend only on the modulus of the kernel.

Split the triangle \(t\le\xi\) into the three measurable regions

\[
\mathcal I=\{t\le0\le\xi\},\qquad
\mathcal {II}=\{t\le\xi\le0\},\qquad
\mathcal {III}=\{0\le t\le\xi\},
\tag{3.5}
\]

and let \(K_{\mathcal I},K_{\mathcal {II}},K_{\mathcal {III}}\) be the corresponding kernels. Then:

1. \(K_{\mathcal I}\) is a rank-one kernel, and its norm as a block from \(L^2(-\infty,0)\) to \(L^2(0,\infty)\), extended by zero, is
   \[
   P(\mu):=\|K_{\mathcal I}\|
   =\frac1\gamma\int_0^\infty
   \exp\!\left[\frac2\gamma\left(\mu r-\frac{r^{p+1}}{p+1}\right)\right]dr .
   \tag{3.6}
   \]
2. For every \(\mu\ge1\) there is a constant \(C_{p,\gamma}>0\), depending only on \(p,\gamma\), such that
   \[
   \|K_{\mathcal {II}}\|+\|K_{\mathcal {III}}\|
   \le C_{p,\gamma}\,a\,e^{\delta}.
   \tag{3.7}
   \]

#### Proof

On \(\mathcal I\), \(t\le0\le\xi\), the kernel factors (up to the overall minus sign, which does not affect norms):
\[
K_\mu(\xi,t)
=
-\frac1\gamma\left(e^{-A_{-\mu}(\xi)}\right)\left(e^{A_{-\mu}(t)}\right)
=
-\frac1\gamma g(\xi)h(t),
\]
where \(|g(\xi)|=e^{\psi_\mu(\xi)}\) for \(\xi\ge0\), and with \(t=-r\),
\[
|h(-r)|=e^{A_{-\mu}(-r)}
=\exp\!\left[\frac{\mu r-r^{p+1}/(p+1)}{\gamma}\right]
=e^{\psi_\mu(r)},\qquad r\ge0.
\]
Hence the Hilbert-space norm of the rank-one block equals
\[
\frac1\gamma
\left(\int_0^\infty e^{2\psi_\mu(\xi)}\,d\xi\right)^{1/2}
\left(\int_{-\infty}^0|h(t)|^2\,dt\right)^{1/2}.
\]
With \(t=-r\), the second integral is
\(\int_0^\infty e^{2\psi_\mu(r)}\,dr\), exactly the same integral as the first. Thus
\[
\|K_{\mathcal I}\|
=\frac1\gamma\int_0^\infty e^{2\psi_\mu(r)}\,dr=P(\mu),
\]
which is (3.6).

For the two same-sign pieces we apply the Schur test. On \(\mathcal{II}\), write
\(\xi=-R\), \(t=-r\) with \(R,r\ge0\) and \(r\ge R\). Then
\[
\psi_\mu(-R)-\psi_\mu(-r)=\phi(R)-\phi(r),
\qquad
\phi(r):=\psi_\mu(-r)=\frac{-\mu r+r^{p+1}/(p+1)}{\gamma}.
\]
The derivative \(\phi'(r)=(r^p-\mu)/\gamma\) changes sign only at \(r=a\), and
\(\phi(a)=-\delta\), \(\phi(0)=0\). The row sums of \(K_{\mathcal {II}}\) are therefore
\[
\frac1\gamma\int_R^\infty e^{\phi(R)-\phi(r)}\,dr,
\]
and the column sums are
\[
\frac1\gamma\int_0^R e^{\phi(\rho)-\phi(R)}\,d\rho .
\]
For \(0\le R\le a\), the exponent in the row sum is at most
\(\phi(R)+\delta\le\delta\) because \(\phi(R)\le0\). Since \(\phi'(r)=(r^p-a^p)/\gamma\),
on \([a,2a]\) one has \(\phi'(r)\ge c_p a^{p-1}(r-a)/\gamma\) with
\(c_p=\min_{1\le u\le2}(u^p-1)/(u-1)>0\) (\(c_p=2^p-1\) for \(p<1\), \(c_p=p\) for \(p\ge1\)),
while on \([2a,\infty)\) one has \(r^p-a^p\ge(1-2^{-p})r^p\), so \(\phi'(r)\ge c_p' r^p/\gamma\);
splitting at \(r=2a\) with these two bounds shows that the total integral is at most
\(C_{p,\gamma}(1+a)e^\delta\). For \(R\ge a\), the row exponent is nonpositive and
decays away from \(r=R\); the same convexity estimate bounds the integral by
\(C_{p,\gamma}(1+a)\). The column integral is handled by the same split at \(R=a\)
and the monotonicity of \(\phi\) on \((a,\infty)\). Hence both the row and column
suprema for \(K_{\mathcal {II}}\) are at most
\(C_{p,\gamma}(1+a)e^\delta\).

On \(\mathcal{III}\), \(\psi_\mu(r)=\phi_+(r):=(\mu r-r^{p+1}/(p+1))/\gamma\) for
\(r\ge0\). Here \(\phi_+\) increases from \(0\) to its maximum \(\delta\) at \(a\) and then decreases superlinearly to \(-\infty\). For fixed \(0\le R\le\infty\),
the row and column integrals are
\[
\int_0^R e^{\phi_+(R)-\phi_+(r)}\,dr,
\qquad
\int_R^\infty e^{\phi_+(\xi)-\phi_+(R)}\,d\xi,
\]
and identical monotonicity and Gaussian-tail estimates give the same
\(C_{p,\gamma}(1+a)e^\delta\) bound. The Schur test then yields (3.7) (for \(a\ge1\), \(\sqrt{(1+a)^2}=(1+a)\le2a\)). \(\square\)

### Theorem 5 (sharp resolvent asymptotics)

Let \(p>0\), \(\gamma>0\). For \(\lambda=-\mu+i\eta\) with \(\mu>0\) and arbitrary \(\eta\in\mathbb R\),
\[
\|(H_{\alpha,\gamma}-\lambda)^{-1}\|
=
\|(B_{p,\gamma}+\mu)^{-1}\|
\ge P(\mu),
\tag{3.8}
\]
with \(P(\mu)\) given by (3.6). Moreover, as \(\mu\to+\infty\),
\[
\boxed{
\|(H_{\alpha,\gamma}-(-\mu+i\eta))^{-1}\|
=
\sqrt{\frac{\pi}{\gamma p}}\,
\mu^{-\frac{p-1}{2p}}
\exp\!\left(\frac{2p}{(p+1)\gamma}\mu^{1+1/p}\right)
\bigl(1+o(1)\bigr)
}
\tag{3.9}
\]
uniformly in \(\eta\in\mathbb R\).

#### Proof

By Lemma 3 it suffices to take \(\lambda=-\mu\). By Lemma 4,
\[
P(\mu)\le \|R_{-\mu}\|
\le P(\mu)+C_{p,\gamma}a\,e^\delta .
\tag{3.10}
\]
It remains to evaluate \(P(\mu)\) as \(\mu\to+\infty\). Put \(a=\mu^{1/p}\) and
\(r=at\). Then
\[
P(\mu)
=
\frac1\gamma\int_0^\infty
\exp\!\left[\frac{2\mu^{1+1/p}}{\gamma}
\left(t-\frac{t^{p+1}}{p+1}\right)\right]a\,dt .
\tag{3.11}
\]
The function \(h(t)=t-t^{p+1}/(p+1)\) has a unique maximum at \(t=1\) with
\(h(1)=p/(p+1)\) and \(h''(1)=-p\). Standard Laplace asymptotics give
\[
\int_0^\infty e^{\Lambda h(t)}\,dt
\sim e^{\Lambda h(1)}\sqrt{\frac{2\pi}{\Lambda p}},
\qquad
\Lambda:=\frac{2a^{p+1}}{\gamma}\to+\infty .
\tag{3.12}
\]
Consequently
\[
P(\mu)
\sim
\frac1\gamma\,e^{2\delta}
\sqrt{\frac{\pi\gamma}{p\,a^{p-1}}}
=
\frac1\gamma\,e^{2\delta}\sqrt{\frac{\pi\gamma}{p\,\mu^{(p-1)/p}}}
=
\sqrt{\frac{\pi}{\gamma p}}\,
\mu^{-\frac{p-1}{2p}}e^{2\delta}.
\tag{3.13}
\]
Since \(2\delta=\frac{2p}{(p+1)\gamma}\mu^{1+1/p}\), this gives (3.9).
Finally, \(a\,e^\delta/P(\mu)\le C a\,e^{-\delta}(1+o(1))\to0\), because
\(\delta\to+\infty\) super-polynomially while \(a=\mu^{1/p}\) is only polynomial. Thus the cross-quadrant rank-one block carries the full leading asymptotics. \(\square\)

### Explicit quasimodes and the mechanism

The proof also produces normalized quasimodes. For \(\lambda=-\mu\), take the input supported in \(t\le0\)
\[
f_\mu(-r):=c_\mu\,\mathbf 1_{r\ge0}\,
\exp\!\left[\frac{\mu r-r^{p+1}/(p+1)}{\gamma}\right],
\qquad t=-r,
\]
where \(c_\mu>0\) is chosen so that \(\|f_\mu\|_{L^2}=1\). Let \(u_\mu:=R_{-\mu}f_\mu\) (output concentrated near \(\xi=a\)). Then \(u_\mu\) is concentrated near the Fourier frequency \(+\xi=a\), while \(f_\mu\) is concentrated near \(-\xi=-a\), i.e. the solution transports a wave packet across the Fourier frequency interval \([-a,a]\), where the symbol \(-|\xi|^p+\mu\) is positive. The amplification across that interval is precisely
\[
\exp\!\left(\frac{2}{\gamma}\int_{-a}^{a}(\mu-|s|^p)\,ds\right)
=\exp(2\delta).
\]
Since \((B_{p,\gamma}+\mu)R_{-\mu}f_\mu=f_\mu\) and \(\|R_{-\mu}f_\mu\|\ge P(\mu)\) by (3.8), after normalizing \(u_\mu\) we obtain
\[
\frac{\|(B_{p,\gamma}+\mu)u_\mu\|_{L^2}}{\|u_\mu\|_{L^2}}
=
\frac{\|f_\mu\|_{L^2}}{\|R_{-\mu}f_\mu\|_{L^2}}
\le \frac1{P(\mu)}
\longrightarrow0
\]
exponentially fast; these are explicit approximate eigenfunctions for points \(\lambda=-\mu\) that lie far to the left of the empty spectrum.

---

## 4. Pseudospectral, right-half-plane and numerical-range consequences

### Corollary 6 (sharp left pseudospectrum threshold)

For \(\varepsilon>0\), define the pseudospectrum
\[
\Lambda_\varepsilon(H_{\alpha,\gamma})
:=\{\lambda\in\mathbb C:\|(H_{\alpha,\gamma}-\lambda)^{-1}\|>\varepsilon^{-1}\}.
\tag{4.1}
\]
Because the spectrum is empty, the resolvent exists for every \(\lambda\). Let
\(\mu=\mu(\varepsilon)>0\) be the large solution of
\[
\|(B_{p,\gamma}+\mu)^{-1}\|=\varepsilon^{-1}.
\tag{4.2}
\]
Then, for \(\varepsilon>0\) sufficiently small,
\[
\{\lambda\in\mathbb C:\operatorname{Re}\lambda<-\mu\}
\subseteq
\Lambda_\varepsilon(H_{\alpha,\gamma}),
\tag{4.3}
\]
and the threshold has the sharp asymptotics
\[
\mu(\varepsilon)
=
\left[\frac{\gamma(p+1)}{2p}\log\frac1\varepsilon\right]^{\frac{p}{p+1}}
\left(1+O\!\left(\frac{\log\log(1/\varepsilon)}{\log(1/\varepsilon)}\right)\right),
\qquad \varepsilon\downarrow0.
\tag{4.4}
\]
Equivalently, the \(\varepsilon\)-pseudospectral abscissa grows to \(-\infty\) like a constant times \(\big(\log(1/\varepsilon)\big)^{p/(p+1)}\), while the operator has no spectrum at all.

#### Proof

By (3.2), \(\|(H-\lambda)^{-1}\|=\|(B+\mu)^{-1}\|\) for
\(\lambda=-\mu+i\eta\). The asympt formula (3.9) shows that
\(\log\|(B+\mu)^{-1}\|=\frac{2p}{(p+1)\gamma}\mu^{1+1/p}
-\frac{p-1}{2p}\log\mu+O(1)\), which is eventually strictly increasing. Thus the threshold \(\mu(\varepsilon)\) is well defined for small \(\varepsilon\). Setting \(L:=\log(1/\varepsilon)\) and solving the leading equation
\[
\frac{2p}{(p+1)\gamma}\mu^{1+1/p}=L+O(\log\mu)
\]
gives (4.4). For \(\mu>\mu(\varepsilon)\) sufficiently large, the resolvent norm is larger than \(\varepsilon^{-1}\) for every imaginary part, which proves (4.3). \(\square\)

### Proposition 7 (exact right-half-plane asymptotics)

Let \(C>0\) and \(\eta\in\mathbb R\). Then
\[
\|(H_{\alpha,\gamma}-(C+i\eta))^{-1}\|
=
\|(B_{p,\gamma}-C)^{-1}\|
\sim \frac1C
\qquad (C\to+\infty).
\tag{4.5}
\]
Moreover, for every \(C>0\),
\[
\|(B_{p,\gamma}-C)^{-1}\|\le\frac1C.
\tag{4.6}
\]
Thus the exponential growth in Theorem 5 is genuinely one-sided: the pseudospectrum does not enter the half-plane \(\{\operatorname{Re}\lambda\ge\varepsilon\}\) for the level \(\varepsilon^{-1}\) when \(C\ge\varepsilon\). No sectorial opening angle is used or needed: the resolvent set is all of \(\mathbb C\); (4.6) is the only right-half-plane sector-type estimate in this report.

#### Proof

Again Lemma 3 handles \(\eta\). For \(C>0\) and \(t\le\xi\), (2.5) gives \(K_C(\xi,t)\le0\) and
\[
|K_C(\xi,t)|\le k_C(\xi-t):=\frac1\gamma e^{-C(\xi-t)/\gamma}\mathbf 1_{\xi\ge t}.
\]
The kernel \(k_C\) is the one-sided exponential convolution kernel. On \(L^2(\mathbb R)\), its Fourier multiplier is
\[
\int_0^\infty \frac1\gamma e^{-Cs/\gamma}e^{-i\omega s}\,ds
=\frac1{C+i\gamma\omega},
\]
so \(\|k_C*\,\|_{L^2\to L^2}=1/C\). By Young's inequality,
\(\|(B-C)^{-1}\|\le1/C\), proving (4.6).

For the matching lower bound, let \(L:=C^{1/(2p)}\) and
\[
f_C:=L^{-1/2}\mathbf 1_{[-L/2,L/2]},\qquad \|f_C\|_2=1.
\]
For \(\xi\in[-L/2+1,L/2]\) and \(t\in[-L/2,\xi]\), both \(|t|\) and \(|\xi|\) are at most \(L\), hence
\[
F_p(\xi)-F_p(t)=\int_t^\xi |u|^p\,du\le L^p(\xi-t),
\]
and therefore
\[
|K_C(\xi,t)|
\ge \frac1\gamma e^{-(C+L^p)(\xi-t)/\gamma}.
\]
Writing \(d:=\xi+L/2\ge1\),
\[
|(R_Cf_C)(\xi)|
\ge
\frac{1}{\sqrt L}\int_0^d\frac1\gamma e^{-(C+L^p)s/\gamma}\,ds
=
\frac{1}{\sqrt L\,(C+L^p)}
\left(1-e^{-(C+L^p)d/\gamma}\right).
\]
The factor is \(1-o(1)\) uniformly in \(\xi\), since \(C\to\infty\). Integrating over an interval of length \(L-1\) gives
\[
\|R_Cf_C\|_2^2
\ge
\frac{L-1}{L(C+L^p)^2}(1-o(1))^2.
\]
With \(L=C^{1/(2p)}\), one has \(L\to\infty\) and \(L^p=C^{1/2}\), so
\(\|R_Cf_C\|_2\ge(1-o(1))/C\). Together with (4.6), this proves (4.5). \(\square\)

### Proposition 8 (numerical range)

For \(H_{\alpha,\gamma}\), the numerical range satisfies
\[
\overline{W(H_{\alpha,\gamma})}
=
\{\lambda\in\mathbb C:\operatorname{Re}\lambda\le0\}.
\tag{4.7}
\]
In fact every point with strictly negative real part belongs to \(W(H_{\alpha,\gamma})\).

#### Proof

For \(u\in C_c^\infty(\mathbb R)\subset D(H)\) with \(\|u\|_2=1\), Plancherel gives
\[
\langle H_{\alpha,\gamma}u,u\rangle
=
-\int_{\mathbb R}|\xi|^p|\widehat u(\xi)|^2\,d\xi
+i\gamma\int_{\mathbb R}x|u(x)|^2\,dx .
\tag{4.8}
\]
The first term is real and nonpositive; the second is purely imaginary. Hence \(W(H)\subseteq\{\operatorname{Re}\lambda\le0\}\).

Conversely, let \(\lambda=a+ib\) with \(a<0\) and \(b\in\mathbb R\). Choose a nonzero \(\psi\in C_c^\infty(\mathbb R)\) and rescale its Fourier variable,
\[
\psi_t(\xi):=t^{-1/2}\psi(\xi/t),\qquad t>0.
\]
Then \(\|\psi_t\|_2=\|\psi\|_2\) and
\(\int|\xi|^p|\psi_t(\xi)|^2d\xi=t^p\int|\xi|^p|\psi|^2d\xi\), which attains every positive value as \(t\) varies. Choose \(t\) so that this equals \(-a\|\psi\|_2^2\). Let \(u_0=\mathcal F^{-1}\psi_t\). Translating \(u_0\) in \(x\) does not change \(|\widehat u|\) and therefore does not change the real part of (4.8); it shifts \(\int x|u|^2dx\) through all real values. Thus one can arrange the imaginary part to equal \(b\). Hence every \(a<0\) is attained, and taking limits gives (4.7). \(\square\)

**Remark.** Proposition 8 shows that the empty spectrum is not caused by a narrow numerical range: the operator has a full closed left half-plane as its numerical-range closure. What fails is any spectral or normal-operator interpretation: the resolvent on the left is enormous although every point there is in the resolvent set.

---

## 5. Scaling and special cases

### Scaling in \(\gamma\)

Let \(c:=\gamma^{1/(p+1)}\) and define the unitary dilation
\[
(S_cv)(y):=c^{1/2}v(cy)
\]
from \(L^2(d\xi)\) onto \(L^2(dy)\). A direct computation gives
\[
S_c\,B_{p,\gamma}\,S_c^{-1}=c^p B_{p,1},
\qquad c^{p+1}=\gamma.
\tag{5.1}
\]
Consequently,
\[
\|(B_{p,\gamma}+\mu)^{-1}\|
=c^{-p}\,
\left\|\left(B_{p,1}+\frac{\mu}{c^p}\right)^{-1}\right\|.
\tag{5.2}
\]
Substitution into (3.9) reproduces the factor \(\gamma^{-1}\) in the exponent and the factor
\(\gamma^{-1/2}\) in front: indeed
\(c^{-p}= \gamma^{-p/(p+1)}\),
\((c^p)^{(p-1)/(2p)}=\gamma^{(p-1)/(2(p+1))}\), and their product is
\(\gamma^{-1/2}\). This is a useful check on the constants.

### Classical and half-order cases

- For \(\alpha=1\), \(p=2\), (1.4) is the complex Airy operator
  \(u\mapsto u''+i\gamma xu\). Theorem 5 gives
  \[
  \|(H_{1,\gamma}-(-\mu+i\eta))^{-1}\|
  \sim
  \sqrt{\frac{\pi}{2\gamma}}\,\mu^{-1/4}
  \exp\!\left(\frac{4}{3\gamma}\mu^{3/2}\right).
  \tag{5.3}
  \]
- For \(\alpha=\tfrac12\), \(p=1\), \(H=-\sqrt{-\Delta}+i\gamma x\), and
  \[
  \|(H_{1/2,\gamma}-(-\mu+i\eta))^{-1}\|
  \sim
  \sqrt{\frac{\pi}{\gamma}}\,
  \exp\!\left(\frac{\mu^2}{\gamma}\right).
  \tag{5.4}
  \]
- In general \(p=2\alpha\), the exponential rate is
  \(\frac{4\alpha}{(2\alpha+1)\gamma}\mu^{1+1/(2\alpha)}\).
  This depends sharply on the fractional order \(\alpha\); letting \(\alpha\to\infty\) or \(\alpha\to0\) changes both the exponent power and the prefactor.

---

## 6. Numerical verification

The script `verification.py` uses `mpmath` and `scipy` to check the formulas numerically. Its complete output is in `verification_output.txt`.

1. **Laplace integral.** For \(p\in\{0.5,1,1.5,2\}\) and \(\gamma\in\{1,2\}\), the ratio
   \[
   \frac{P(\mu)}
   {\sqrt{\pi/(\gamma p)}\,\mu^{-(p-1)/(2p)}
     \exp\!\left(\frac{2p}{(p+1)\gamma}\mu^{1+1/p}\right)}
   \]
   computed from high-precision quadrature tends to \(1\). For example, for \(p=2,\gamma=1\) the ratios at \(\mu=4,9,16\) are approximately
   \(1.006870,\ 1.001959,\ 1.000819\); for \(p=0.5,\gamma=1\) they are
   \(0.999341,\ 0.999943,\ 0.999990\).

2. **Full kernel norm versus rank-one block.** A cell-centered Nyström discretization of the full Volterra kernel on a sufficiently large interval (with \(1200\) nodes) gives largest singular values \(s_0\) satisfying \(s_0/P(\mu)\to1\) as \(\mu\) increases. For \(p=1.5,\gamma=2\), the values \(s_0/P\) at \(\mu=4,9\) are \(1.000378\) and \(1.000000\); for \(p=2,\gamma=2\) they are \(1.000971\) and \(1.000000\). This agrees with the proof that the same-sign blocks are exponentially negligible relative to the cross block.

3. **Action of the imaginary part.** For fixed \(p=1.5,\mu=4,\gamma=2\), the computed largest singular values for \(\eta=0,2,10,50,200\) agree to all displayed digits, confirming Lemma 3.

4. **Right half-plane bound.** For \(p=2,\gamma=1\) and \(C=4,9,16\), the numerical \(C\cdot s_0\) stays below \(1\), in agreement with (4.6).

The computations have finite-grid and finite-precision errors and are not used as logical steps in any proof.

---

## 7. Open points

1. The exact finite-\(\mu\) resolvent norm \(N(\mu)=\|(B_{p,\gamma}+\mu)^{-1}\|\) is not given by a closed elementary function in this report; \(P(\mu)\) is an exact lower bound and the full norm equals \(P(\mu)(1+o(1))\) as \(\mu\to+\infty\). Determining the second asymptotic term, or an exact formula for \(N(\mu)\), would require the spectral analysis of the positive Volterra operator with kernel (3.4).
2. The behavior on the imaginary axis \(\operatorname{Re}\lambda=0\) is already resolved by the unitary conjugation (3.1)--(3.2): taking \(\lambda=i\eta\) gives
\[
\|(B_{p,\gamma}-i\eta)^{-1}\|=\|B_{p,\gamma}^{-1}\|
\qquad\text{for every }\eta\in\mathbb R.
\]
Thus the imaginary-axis resolvent norm is exactly constant; no sharp large-\(|\eta|\) asymptotic problem remains.
3. We treated the constant-coefficient fractional complex Airy family only. Replacing \(i\gamma x\) by a variable coefficient, or \((-\Delta)^\alpha\) by a variable-order fractional operator, would require different kernel estimates; the present proof uses the exact factorization of the first-order Volterra kernel.
4. No claim of optimality among all non-self-adjoint pseudospectral constructions is made. The result is an exact, explicitly solvable no-go statement: a closed fractional pseudodifferential operator can have empty spectrum and a numerical-range closure equal to a half-plane while its resolvent grows exponentially in the opposite half-plane.

---

## 8. Summary of the central statements

- **Closed realization and domain.** \(H_{\alpha,\gamma}\) is closed and densely defined on
  \(D=\{u\in L^2:|x|u\in L^2,\ (-\Delta)^\alpha u\in L^2\}\).
- **Empty spectrum.** \(\sigma(H_{\alpha,\gamma})=\varnothing\) for every \(\alpha>0\) and \(\gamma>0\).
- **Exact kernel.** For every \(\lambda\), the resolvent is given by the Volterra formula (2.5), with modulus kernel controlled by the fractional potential \(F_p\).
- **Sharp growth.** For \(\lambda=-\mu+i\eta\), \(\mu\to+\infty\),
  \[
  \|(H_{\alpha,\gamma}-\lambda)^{-1}\|
  \sim
  \sqrt{\frac{\pi}{\gamma p}}\,
  \mu^{-(p-1)/(2p)}
  \exp\!\left(\frac{2p}{(p+1)\gamma}\mu^{1+1/p}\right),
  \qquad p=2\alpha.
  \]
- **Pseudospectral consequence.** The \(\varepsilon\)-pseudospectrum contains left half-planes whose boundary behaves like
  \(\big((p+1)\gamma\log(1/\varepsilon)/(2p)\big)^{p/(p+1)}\) times \(1+o(1)\), while the right-half-plane resolvent decays like \(1/C\).
