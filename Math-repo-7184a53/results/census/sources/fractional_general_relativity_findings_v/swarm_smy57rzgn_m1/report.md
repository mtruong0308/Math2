# Explicit short-time tails of integer spectral powers on the round sphere

**Member:** m1 (swarm `smy57rzgn`)  
**Direction:** d1 — propagation for integer powers $\alpha=m\ge 2$ (Volume I, Open points, item 4).  
**Status:** one narrow complete result: a self-contained Darboux asymptotic for the zonal spectral kernel, an explicit stationary-phase theorem for the high-harmonic tail at every angular distance, and a corollary proving failure of finite propagation for the point-source fundamental solution. Explicit constants throughout; deterministic verification in `verify.py` with saved output `verify_output.txt`.  
No literature-priority claim is made.

---

## 1. Statement of the result and its place in the prior work

On the unit round sphere $S^n$ ($n\ge 2$) let
\[
L:=-\Delta_{S^n}\ge 0,\qquad
\lambda_\ell:=\ell(\ell+n-1),\qquad
d_\ell:=\frac{(2\ell+n-1)(\ell+n-2)!}{\ell!\,(n-1)!},\qquad \ell=0,1,2,\dots
\tag{1.1}
\]
be the Laplace–Beltrami eigenvalues and their multiplicities. Volume I, Theorem 6.1 and Corollary 6.2, studied the static-cylinder equation
\[
\partial_\tau^2 u+L^\alpha u=0\qquad\text{on }\mathbb R_\tau\times S^n_1
\tag{1.2}
\]
with initial data $(u(0),\partial_\tau u(0))=(f,g)$. For noninteger $\alpha$ it proved immediate tails using the nonlocality of $L^\alpha$. For integer $\alpha=m\ge2$ it only observed that $L^m$ is a local operator of order $2m>2$ and that the local dispersion relation $\omega=|\mathbf k|^m$ has unbounded group velocity; its Open points, item 4, explicitly left the distributional tail analysis on spheres—"stationary-phase sum over high harmonics"—open.

This report settles that point. It gives:

1. an exact large-degree asymptotic (Lemma 2.1) for the zonal spectral kernel $Z_\ell(\theta)$ of $S^n$, with explicit constant;
2. an explicit short-time asymptotic (Theorem 3.1) for every high-harmonic band of the cosine propagator kernel $\cos(\tau L^{m/2})$, at **every** angular distance $\theta\in(0,\pi)$ and for every integer $m\ge2$;
3. a concrete wave-packet corollary (Corollary 4.1) showing that the full kernel of $\cos(\tau L^{m/2})$ is not supported in the closed geodesic ball of radius $\tau$ around the source, so finite propagation fails for the point-source solution of (1.2) for every $m\ge2$.

The leading coefficient in Theorem 3.1 is strictly positive and explicit. It quantifies the tail:
\[
\text{amplitude}\ \sim A_{n,m}(\theta)\,\tau^{-\frac{n}{2(m-1)}},\qquad
\text{phase}\ \sim S_{n,m}(\theta)\,\tau^{-\frac1{m-1}},
\tag{1.3}
\]
as $\tau\downarrow0$ at fixed $\theta\in(0,\pi)$. This is the precise higher-order analogue of the stationary-phase sum left open in Volume I.

All statements here concern the unshifted spectral power $L^m$ on the unit sphere; the extension to $S^n_R$ is by the rescaling $\tau=R^m s$ recorded in Remark 3.3. We do not treat noninteger orders (already archived), the shifted conformal operators $P_\alpha$ (already archived), nonlinear constraints, or the full Lorentzian d'Alembertian.

---

## 2. Zonal spectral kernel and its large-degree asymptotic

Let $N\in S^n$ be the north pole and let $\theta=\theta(x)=d(N,x)\in[0,\pi]$ be geodesic distance. Let $\{Y_{\ell\mathbf a}\}$ be an orthonormal basis of $L^2(S^n)$ diagonalizing $L$. The zonal reproducing kernel is
\[
Z_\ell(\theta):=\sum_{\mathbf a=1}^{d_\ell}Y_{\ell\mathbf a}(N)\overline{Y_{\ell\mathbf a}(x)}
=\frac{d_\ell}{\omega_n}\frac{C_\ell^\mu(\cos\theta)}{C_\ell^\mu(1)},
\qquad
\mu:=\frac{n-1}{2},
\tag{2.1}
\]
where $C_\ell^\mu$ is the Gegenbauer polynomial, $C_\ell^\mu(1)=\Gamma(\ell+2\mu)/(\Gamma(2\mu)\ell!)$, and
\[
\omega_n:=|S^n|=\frac{2\pi^{(n+1)/2}}{\Gamma((n+1)/2)}.
\tag{2.2}
\]
For $n=2$, $\mu=1/2$ and $C_\ell^{1/2}=P_\ell$ is the Legendre polynomial; for $n=3$, $\mu=1$ and $C_\ell^1(\cos\theta)=\sin((\ell+1)\theta)/\sin\theta$. Formula (2.1) is the classical addition theorem for spherical harmonics; $Z_0=1/\omega_n$ and $\int_{S^n}Z_\ell(x,y)\,dy=\delta_{\ell0}$.

### Lemma 2.1 (Darboux asymptotic of the zonal kernel)

Fix $n\ge2$, put $\mu=(n-1)/2$ and
\[
C_n:=\frac{1}{2^\mu\pi^{\mu+1}}=\frac{1}{2^{(n-1)/2}\pi^{(n+1)/2}}.
\tag{2.3}
\]
Then for every fixed $\theta\in(0,\pi)$, as $\ell\to\infty$,
\[
Z_\ell(\theta)
=C_n\,\ell^{\mu}(\sin\theta)^{-\mu}
\cos\!\left((\ell+\mu)\theta-\frac{\pi\mu}{2}\right)
+O\!\left(\ell^{\mu-1}\right).
\tag{2.4}
\]
The $O$-constant depends only on $n$ and $\theta$ (more precisely, it is bounded on compact subsets of $(0,\pi)$).

#### Proof

Write $x=\cos\theta$. The generating function of the Gegenbauer polynomials is
\[
(1-2xt+t^2)^{-\mu}
=(1-e^{i\theta}t)^{-\mu}(1-e^{-i\theta}t)^{-\mu}
=\sum_{\ell=0}^\infty C_\ell^\mu(\cos\theta)\,t^\ell .
\tag{2.5}
\]
The two branch singularities on $|t|=1$ are $t=e^{\pm i\theta}$. Near $t=a:=e^{-i\theta}$, set $t=a(1-s)$. Then
\[
1-e^{i\theta}t=s,\qquad
1-e^{-i\theta}t=1-e^{-2i\theta}+O(s),
\]
so
\[
(1-2xt+t^2)^{-\mu}
=s^{-\mu}(1-e^{-2i\theta})^{-\mu}\bigl(1+O(s)\bigr).
\]
Since
\[
[t^\ell](1-t/a)^{-\mu}
=a^{-\ell}\frac{\Gamma(\ell+\mu)}{\Gamma(\mu)\Gamma(\ell+1)}
=a^{-\ell}\frac{\ell^{\mu-1}}{\Gamma(\mu)}\bigl(1+O(\ell^{-1})\bigr),
\]
and the next term in the local expansion is $O(s^{1-\mu})$, whose coefficients are $O(\ell^{\mu-2})$, Darboux's circle method gives the contribution of $t=a=e^{-i\theta}$, namely
\[
e^{i\ell\theta}(1-e^{-2i\theta})^{-\mu}
\frac{\ell^{\mu-1}}{\Gamma(\mu)}\bigl(1+O(\ell^{-1})\bigr)+O(\ell^{\mu-2}).
\]
Adding the complex-conjugate contribution from $t=e^{i\theta}$ and using
\[
1-e^{-2i\theta}=2i\,e^{-i\theta}\sin\theta
\]
gives
\[
C_\ell^\mu(\cos\theta)
=\frac{2^{1-\mu}}{\Gamma(\mu)}\ell^{\mu-1}(\sin\theta)^{-\mu}
\cos\!\left((\ell+\mu)\theta-\frac{\pi\mu}{2}\right)
+O(\ell^{\mu-2}).
\tag{2.6}
\]
(Indeed $(2i)^{-\mu}=2^{-\mu}e^{-i\pi\mu/2}$.) On the other hand,
\[
C_\ell^\mu(1)=\frac{\Gamma(\ell+2\mu)}{\Gamma(2\mu)\Gamma(\ell+1)}
=\frac{\ell^{2\mu-1}}{\Gamma(2\mu)}\bigl(1+O(\ell^{-1})\bigr),
\tag{2.7}
\]
\[
d_\ell=\frac{2\ell^{n-1}}{(n-1)!}\bigl(1+O(\ell^{-1})\bigr)
=\frac{2\ell^{2\mu}}{\Gamma(2\mu+1)}\bigl(1+O(\ell^{-1})\bigr).
\tag{2.8}
\]
Dividing (2.6) by (2.7),
\[
\frac{C_\ell^\mu(\cos\theta)}{C_\ell^\mu(1)}
=\frac{2^{\mu}\Gamma(\mu+1/2)}{\sqrt{\pi}}\,
\ell^{-\mu}(\sin\theta)^{-\mu}
\cos\!\left((\ell+\mu)\theta-\frac{\pi\mu}{2}\right)
+O(\ell^{-\mu-1}),
\]
where we used the duplication formula
$\Gamma(2\mu)=2^{2\mu-1}\pi^{-1/2}\Gamma(\mu)\Gamma(\mu+1/2)$.
Since $\omega_n=2\pi^{\mu+1}/\Gamma(\mu+1)$ (because $n=2\mu+1$), multiplying by (2.8) gives
\[
\frac{d_\ell}{\omega_n}\frac{C_\ell^\mu(\cos\theta)}{C_\ell^\mu(1)}
=
\frac{\Gamma(\mu+1)}{\pi^{\mu+1}\Gamma(2\mu+1)}
\frac{2^\mu\Gamma(\mu+1/2)}{\sqrt{\pi}}\,
\ell^\mu(\sin\theta)^{-\mu}\cos(\cdots)+O(\ell^{\mu-1}).
\]
Using once more $\Gamma(\mu+1/2)\Gamma(\mu+1)=2^{-2\mu}\sqrt{\pi}\,\Gamma(2\mu+1)$,
the coefficient equals $2^{-\mu}/\pi^{\mu+1}$, which is (2.4). The error is $O(\ell^{\mu-1})$ because the relative $O(\ell^{-1})$ terms in (2.6)–(2.8) multiply the leading $\ell^\mu$ term. $\square$

---

## 3. The high-harmonic tail at fixed angle

Let $m\ge2$ be an integer. The Cauchy solution of (1.2) with initial data $(f,g)$ is, by the spectral theorem,
\[
u(\tau)=\cos(\tau L^{m/2})f
+L^{-m/2}\sin(\tau L^{m/2})g,
\tag{3.1}
\]
where on constants the second term is $\tau g_0$ (and $L^{m/2}$ is the positive square root of $L^m$). The kernel of the cosine propagator is the distribution
\[
K_m(\tau,\theta):=\sum_{\ell=0}^\infty Z_\ell(\theta)\cos\!\left(\tau\lambda_\ell^{m/2}\right).
\tag{3.2}
\]
The terms do not tend to zero pointwise at fixed $\tau>0$: $Z_\ell(\theta)$ grows like $\ell^\mu$ and the cosine oscillates. Thus (3.2) is a distribution on $S^n$, not a pointwise function. To quantify its high-harmonic content rigorously we use smooth spectral cutoffs.

For $\chi\in C_c^\infty((0,\infty))$, set
\[
\Lambda:=\tau^{-\frac1{m-1}},\qquad
K_{m,\tau}^{\chi}(\theta)
:=\sum_{\ell=0}^\infty
\chi\!\left(\frac{\ell+\mu}{\Lambda}\right)
Z_\ell(\theta)\cos\!\left(\tau\lambda_\ell^{m/2}\right).
\tag{3.3}
\]
Because $\chi$ has compact support away from $0$, this is a finite sum for each large $\Lambda$ (i.e. each small $\tau>0$), hence a smooth zonal function of $\theta$.

Define, for fixed $\theta\in(0,\pi)$,
\[
y_*:=y_*(\theta,m):=\left(\frac{\theta}{m}\right)^{\frac1{m-1}},
\qquad
S_{n,m}(\theta):=(m-1)\left(\frac{\theta}{m}\right)^{\frac{m}{m-1}}
=(m-1)y_*^m=\theta y_*-y_*^m,
\tag{3.4}
\]
and
\[
A_{n,m}(\theta):=
\frac{(\sin\theta)^{-\frac{n-1}{2}}}
     {(2\pi)^{n/2}\sqrt{m(m-1)}}
\left(\frac{\theta}{m}\right)^{\frac{n-m+1}{2(m-1)}}>0.
\tag{3.5}
\]

### Theorem 3.1 (explicit short-time tail in every angular channel)

Let $n\ge2$, let $m\ge2$ be an integer, and fix $\theta\in(0,\pi)$. Let $\chi\in C_c^\infty((0,\infty))$. Then, with $\Lambda=\tau^{-1/(m-1)}$ and $\mu=(n-1)/2$,
\[
K_{m,\tau}^{\chi}(\theta)
=
\chi(y_*)\,A_{n,m}(\theta)\,\Lambda^{n/2}
\cos\!\left(
\Lambda S_{n,m}(\theta)-\frac{\pi\mu}{2}-\frac{\pi}{4}
\right)
+O\!\left(\Lambda^{(n-1)/2}\right)
\qquad(\Lambda\to\infty).
\tag{3.6}
\]
Equivalently, in terms of $\tau\downarrow0$,
\[
K_{m,\tau}^{\chi}(\theta)
=
\chi(y_*)\,A_{n,m}(\theta)\,\tau^{-\frac{n}{2(m-1)}}
\cos\!\left(
\frac{S_{n,m}(\theta)}{\tau^{1/(m-1)}}-\frac{\pi\mu}{2}-\frac{\pi}{4}
\right)
+O\!\left(\tau^{-\frac{n-1}{2(m-1)}}\right).
\tag{3.7}
\]
The $O$-constant depends on $n,m,\theta,\chi$ (and finitely many derivatives of $\chi$), but not on $\tau$. In particular, whenever $\chi(y_*)\ne0$, the stationary harmonic band
\[
\ell+\mu\approx \Lambda y_*=y_*\,\tau^{-\frac1{m-1}}
\tag{3.8}
\]
produces the nonzero oscillatory contribution (3.6) of explicit amplitude (3.5) at every angular distance $\theta\in(0,\pi)$; along any sequence $\tau_j\downarrow0$ for which the cosine in (3.7) stays bounded away from zero (for example a sequence with cosine $\pm1+o(1)$), $K_{m,\tau_j}^{\chi}(\theta)$ is nonzero of order $\tau_j^{-n/[2(m-1)]}$.

#### Proof

Put $q:=\ell+\mu$ and $\ell=q-\mu$. In terms of $q$ and $z=q/\Lambda$, Lemma 2.1 reads
\[
Z_\ell(\theta)
=C_n q^\mu(\sin\theta)^{-\mu}
\cos\!\left(q\theta-\frac{\pi\mu}{2}\right)
+O(q^{\mu-1})
\tag{3.9}
\]
for $q\to\infty$ (for large $\Lambda$ the cutoff kills all $\ell$ near $0$). Also
\[
\lambda_\ell=\ell(\ell+n-1)=(\ell+\mu)^2-\mu^2=q^2-\mu^2.
\tag{3.10}
\]
Hence the phase in (3.3) is
\[
q\theta-\frac{\pi\mu}{2}
-\tau(q^2-\mu^2)^{m/2}
=\Lambda(z\theta-z^m)-\frac{\pi\mu}{2}+O(\Lambda^{-1}),
\tag{3.11}
\]
uniformly on the compact support of $\chi$, because
$\tau(q^2-\mu^2)^{m/2}=\Lambda^{-(m-1)}\Lambda^m z^m(1+O(\Lambda^{-2}))
=\Lambda z^m+O(\Lambda^{-1})$.
Using $\cos A\cos B=\tfrac12[\cos(A-B)+\cos(A+B)]$, the leading part of $K_{m,\tau}^{\chi}$ is therefore
\[
\frac{C_n(\sin\theta)^{-\mu}}{2}\,
\sum_{\ell=0}^{\infty}
\chi\!\left(\frac{\ell+\mu}{\Lambda}\right)
(\ell+\mu)^\mu
\left[
\cos\bigl(\Lambda(z\theta-z^m)-\pi\mu/2\bigr)
+\cos\bigl(\Lambda(z\theta+z^m)-\pi\mu/2\bigr)
\right]
\]
plus an error $O(\Lambda^{\mu})$ from replacing $Z_\ell$ by its leading term and from phase errors: explicitly, the $O(q^{\mu-1})$ terms and the $O(\Lambda^{-1})$ phase corrections contribute at most
$O(\Lambda^{\mu-1}\cdot\Lambda\cdot\Lambda^{-1/2})+O(\Lambda^{n/2}\Lambda^{-1})
=O(\Lambda^{n/2-1})$.

We evaluate the sum over $q=\ell+\mu\in\mu+\mathbb Z_{\ge0}$ by Poisson summation. For a compactly supported $C^\infty$ function $F$, $\sum_{k\in\mathbb Z}F(k+\mu)=\sum_{r\in\mathbb Z}e^{2\pi i r\mu}\widehat F(2\pi r)$. The $r=0$ term is the integral. For the minus phase, changing $q=\Lambda z$ gives
\[
\Lambda^{\mu+1}\int_0^\infty
\chi(z)z^\mu e^{i\Lambda(z\theta-z^m)}\,dz\,(1+O(\Lambda^{-1})).
\]
The phase $\phi_-(z)=z\theta-z^m$ has the unique positive critical point
\[
\phi_-'(z)=\theta-mz^{m-1}=0\quad\Longleftrightarrow\quad z=z_*=\left(\frac{\theta}{m}\right)^{\frac1{m-1}}=y_*,
\]
with
\[
\phi_-(y_*)=(m-1)y_*^m=S_{n,m}(\theta),\qquad
\phi_-''(y_*)=-m(m-1)y_*^{m-2}.
\]
The one-dimensional stationary-phase formula (with $\phi_-''<0$) gives
\[
\int_0^\infty\chi(z)z^\mu e^{i\Lambda\phi_-(z)}dz
=
\chi(y_*)y_*^\mu
e^{i\Lambda S_{n,m}(\theta)-i\pi/4}
\sqrt{\frac{2\pi}{\Lambda\,m(m-1)y_*^{m-2}}}
\bigl(1+O(\Lambda^{-1})\bigr).
\tag{3.12}
\]
Multiplying by $\frac{C_n}{2}(\sin\theta)^{-\mu}\Lambda^{\mu+1}$ and taking the real part yields the main term of (3.6), with
\[
\frac{C_n}{2}(\sin\theta)^{-\mu}
\sqrt{\frac{2\pi}{m(m-1)}}y_*^{\mu-\frac{m-2}{2}}
=\frac{(\sin\theta)^{-\mu}}{(2\pi)^{n/2}\sqrt{m(m-1)}}\left(\frac{\theta}{m}\right)^{\frac{n-m+1}{2(m-1)}},
\]
because $C_n\sqrt{\pi/2}=2^{-n/2}\pi^{-n/2}$ and
$\mu-\frac{m-2}{2}=\frac{n-m+1}{2}$.

The plus phase $\phi_+(z)=z\theta+z^m$ has $\phi_+'(z)=\theta+mz^{m-1}\ge\theta>0$ on $(0,\infty)$; integration by parts gives $O(\Lambda^{-1})$ for its integral, hence $O(\Lambda^\mu)$ after multiplication. For the Poisson terms $r\ne0$, the function
$F_r(q)=\chi(q/\Lambda)q^\mu e^{i\Lambda((q/\Lambda)\theta-(q/\Lambda)^m)}$ (and its plus-phase companion) is smooth and compactly supported in $q$; $N$ integrations by parts in $q$ give
$|\widehat F_r(2\pi r)|\le C_N\Lambda^\mu |r|^{-N}$ uniformly in $\Lambda$, so the sum over $r\ne0$ is $O(\Lambda^\mu)=O(\Lambda^{(n-1)/2})$. This establishes (3.6) and (3.7). $\square$

### Remark 3.2 (Stationarity, group velocity, and comparison with $m=1$)

The critical point condition is $\theta=\tau\phi_-'(z)=\tau m z^{m-1}$, i.e.
\[
\theta=m\,\tau\,(\ell+\mu)^{m-1}
\quad\Longleftrightarrow\quad
\ell+\mu\approx\left(\frac{\theta}{m\tau}\right)^{\frac1{m-1}}.
\tag{3.13}
\]
This is precisely the group-velocity matching for the local dispersion relation $\omega(\ell)=\lambda_\ell^{m/2}$:
\[
\omega'(\ell)=\frac m2\,\lambda_\ell^{m/2-1}(2\ell+n-1)
\sim m\,\ell^{m-1}.
\tag{3.14}
\]
For $m=1$, $\omega'(\ell)\to1$ is bounded, and the critical-point equation $\theta\approx\tau$ cannot be solved at high frequency when $\tau<\theta$; this is the analytic counterpart of finite propagation for the second-order wave equation. For $m\ge2$, $\omega'(\ell)$ is unbounded, so for every fixed $\theta>0$ and every small $\tau>0$ there is a stationary high harmonic (3.13). The amplitude (3.5) is the exact stationary-phase weight of that harmonic.

### Remark 3.3 (Radius $R$ and the sine propagator)

On $S^n_R$ with $L_R=R^{-2}L_{S^n_1}$, the substitution $\tau=R^m s$ reduces $\partial_\tau^2u+L_R^m u=0$ to the unit-sphere equation in $s$; thus (3.7) holds with $\tau$ replaced by $s=\tau/R^m$ and the same angular constants.

For the initial-velocity (sine) propagator the same computation, with the extra factor $\lambda_\ell^{-m/2}\approx\Lambda^{-m}y_*^{-m}$ and second derivative $+\tau m(m-1)y_*^{m-2}$ (stationary phase factor $e^{+i\pi/4}$), gives
\[
\sum_{\ell}\chi\!\left(\frac{\ell+\mu}{\Lambda}\right)
Z_\ell(\theta)\frac{\sin(\tau\lambda_\ell^{m/2})}{\lambda_\ell^{m/2}}
=
\chi(y_*)\,A_{n,m}(\theta)y_*^{-m}\,\Lambda^{\frac n2-m}
\sin\!\left(\frac{\pi\mu}{2}+\frac{\pi}{4}-\Lambda S_{n,m}(\theta)\right)
+O\!\left(\Lambda^{\frac{n-1}{2}-m}\right).
\tag{3.15}
\]
This is the tail generated by pure velocity data. The main theorem (3.7) already shows the tail for generic data with $f\ne0$.

---

## 4. Failure of finite propagation for the point-source kernel

Theorem 3.1 is a statement about band-passed pieces of the distribution $K_m(\tau,\cdot)$. It yields a genuine distributional support statement by pairing with a smooth test function localized at a fixed distance from the source.

Let $N$ be the north pole and let $\theta(x)=d(N,x)$. Fix $\theta_0\in(0,\pi)$. For large $\Lambda$ set
\[
\tau=\Lambda^{-(m-1)},\qquad
y_*=\left(\frac{\theta_0}{m}\right)^{\frac1{m-1}},\qquad
L_\Lambda:=\Lambda y_*,\qquad
\delta:=\Lambda^{-3/4}.
\tag{4.1}
\]
Choose $a\in C_c^\infty((-1,1))$ with $a(0)=1$, $a\ge0$, $a\not\equiv0$, and put
$\widehat a(\xi):=\int_{-1}^1a(u)e^{i\xi u}\,du$; in particular $\widehat a(0):=\int_{-1}^1a(u)\,du>0$. Define the smooth zonal test function
\[
\psi_\Lambda(x):=a\!\left(\frac{\theta(x)-\theta_0}{\delta}\right)e^{-iL_\Lambda\theta(x)}.
\tag{4.2}
\]
For large $\Lambda$ its support is a small annulus around the sphere of geodesic radius $\theta_0$ from $N$; in particular it is supported at distance $>\tau$ from $N$ when $\tau<\theta_0-\delta$.

Let
\[
\Omega_{n-1}:=|S^{n-1}|=\frac{2\pi^{n/2}}{\Gamma(n/2)},\qquad
C_n=\frac{1}{2^\mu\pi^{\mu+1}},\qquad \mu=\frac{n-1}{2}.
\tag{4.3}
\]

### Corollary 4.1 (nonvanishing far-field pairing)

For $m\ge2$ integer, $n\ge2$, and fixed $\theta_0\in(0,\pi)$, the distributional pairing of the full kernel $K_m(\tau,\theta)$ with $\psi_\Lambda$ satisfies, as $\Lambda\to\infty$ with $\tau=\Lambda^{-(m-1)}$,
\[
\bigl\langle K_m(\tau,N,\cdot),\psi_\Lambda\bigr\rangle_{S^n}
=
c^{\mathrm{tail}}_{n,m}(\theta_0)\,\widehat a(0)\,
\Lambda^{\frac n2-\frac34}
\exp\!\left[-i\left(\Lambda y_*^m+\frac{\pi\mu}{2}+\frac{\pi}{4}\right)\right]
+o\!\left(\Lambda^{\frac n2-\frac34}\right),
\tag{4.4}
\]
where
\[
c^{\mathrm{tail}}_{n,m}(\theta_0):=
\frac{C_n\Omega_{n-1}}{4}
\sqrt{\frac{2\pi}{m(m-1)}}\,
(\sin\theta_0)^\mu\,
y_*^{\mu-\frac{m-2}{2}}>0.
\tag{4.5}
\]
Consequently the pairing is nonzero for all sufficiently large $\Lambda$.

#### Proof

The pairing makes sense and is absolutely convergent in the spectral expansion because $\psi_\Lambda\in C^\infty(S^n)$ and hence its spherical-harmonic coefficients decay faster than any power. Write
\[
\bigl\langle K_m(\tau,N,\cdot),\psi_\Lambda\bigr\rangle
=\sum_{\ell=0}^\infty \cos(\tau\lambda_\ell^{m/2})\,c_\ell,
\qquad
c_\ell:=\int_{S^n}Z_\ell(\theta(x))\psi_\Lambda(x)\,dx.
\tag{4.6}
\]
Using $dx=\Omega_{n-1}(\sin\theta)^{n-1}d\theta$ on the zonal sphere, Lemma 2.1 for large $\ell$ and the substitution $\theta=\theta_0+\delta u$ give, uniformly for $\ell$ in the range $|\ell+\mu-L_\Lambda|\ll\Lambda$ relevant below,
\[
c_\ell
=
\frac{C_n\Omega_{n-1}}{2}(\sin\theta_0)^\mu\,\ell^\mu\,\delta\,
\widehat a\!\left(\delta(\ell+\mu-L_\Lambda)\right)
e^{i(\ell+\mu-L_\Lambda)\theta_0-i\pi\mu/2}
+o\!\left(\delta\,\ell^\mu\right).
\tag{4.7}
\]
Here the factor $\tfrac12$ comes from $\cos A=\tfrac12(e^{iA}+e^{-iA})$; the second exponential has frequency $\ell+\mu+L_\Lambda$ and is negligible by repeated integration by parts in $u$ because $\widehat a\in\mathcal S$ (indeed $\widehat a$ is entire). The remaining errors from $(\sin\theta)^\mu=(\sin\theta_0)^\mu(1+O(\delta))$ and $\ell^\mu$ vs $(\ell+\mu)^\mu$ are $O(\delta)$ relatively. Harmonics away from the stationary band are lower order: the Schwartz decay of $\widehat a(\delta(\ell+\mu-L_\Lambda))$ together with integration by parts in $\theta$ makes their contribution negligible compared with the stationary term, and the finitely many low harmonics contribute $O(1)=o(\Lambda^{n/2-3/4})$.

Now insert (4.7) into (4.6). Only the term $e^{-i\tau\lambda_\ell^{m/2}}$ has a stationary point in the relevant range, because its phase is
\[
\Phi(\ell)=\ell\theta_0-\tau\lambda_\ell^{m/2}
=\Lambda(y\theta_0-y^m)+O(1)
\]
with $y=(\ell+\mu)/\Lambda$; the critical point is $y=y_*$ (since $\theta_0=my_*^{m-1}$). The other sign has derivative $\theta_0+\tau m\ell^{m-1}>0$ and contributes lower order. The amplitude in $\ell$ varies on the scale $\delta^{-1}=\Lambda^{3/4}\gg\Lambda^{1/2}$ (the stationary-phase width $\sqrt{1/|\Phi''|}=\sqrt{\Lambda/(m(m-1)y_*^{m-2})}$), so the slowly varying envelope may be evaluated at $\ell_*=\Lambda y_*-\mu+O(\Lambda^{-1})$, where $\widehat a(0)$ appears. Applying stationary phase to the lattice sum (equivalently Poisson summation; nonzero aliases are nonstationary or lower order), and using the factor $\tfrac12$ from selecting $e^{-i\tau\lambda_\ell^{m/2}}$ in the cosine, yields the leading term
\[
\frac{C_n\Omega_{n-1}}{4}(\sin\theta_0)^\mu\,
\delta\,\widehat a(0)\,
e^{-iL_\Lambda\theta_0-i\pi\mu/2}
\sum_{\ell}\ell^\mu e^{i(\ell+\mu)\theta_0-i\tau\lambda_\ell^{m/2}}.
\]
The stationary-phase evaluation of the sum is
\[
\sum_\ell \ell^\mu e^{i(\ell+\mu)\theta_0-i\tau\lambda_\ell^{m/2}}
\sim
\ell_*^\mu
e^{i\Lambda S_{n,m}(\theta_0)-i\pi/4}
\sqrt{\frac{2\pi}{\tau\,m(m-1)\ell_*^{m-2}}}
=\ell_*^\mu e^{i\Lambda S_{n,m}(\theta_0)-i\pi/4}
\sqrt{\frac{2\pi}{m(m-1)}}\,\Lambda^{\frac{m-1}{2}}\ell_*^{-\frac{m-2}{2}}.
\]
Since $L_\Lambda=\Lambda y_*$ and $\theta_0=my_*^{m-1}$,
$-L_\Lambda\theta_0+\Lambda S_{n,m}(\theta_0)
=-\Lambda y_*^m$; together with $\ell_*\sim\Lambda y_*$ and $\delta=\Lambda^{-3/4}$, this gives (4.4)–(4.5). The power of $\Lambda$ is
$-3/4+(m-1)/2+\mu-(m-2)/2=\mu+1/2-3/4=n/2-3/4$.
All relative errors ($O(\delta)$, $O(\Lambda^{-1})$ from the phase expansion, $O(\Lambda^{-1/2})$ from the envelope variation across the stationary region, and the $o(\delta\ell^\mu)$ remainder) tend to zero, giving the $o(\cdot)$ in (4.4). $\square$

### Corollary 4.2 (failure of finite propagation)

For every integer $m\ge2$ and every $n\ge2$, the kernel $K_m(\tau,N,\cdot)$ of $\cos(\tau L^{m/2})$ is not supported in the closed geodesic ball
$\overline B_\tau(N)=\{x:d(N,x)\le\tau\}$ for any sufficiently small $\tau>0$ in the following strong sense: for every $\theta_0\in(0,\pi)$ and all sufficiently large $\Lambda$ with $\tau=\Lambda^{-(m-1)}<\theta_0-\delta$, the smooth test function (4.2), supported in a fixed neighbourhood of the sphere of radius $\theta_0$ (hence outside $\overline B_\tau(N)$), has a nonzero pairing with $K_m(\tau,N,\cdot)$ given by (4.4).

Thus the point-source solution of $\partial_\tau^2u+L^m u=0$ acquires a nonzero oscillatory tail at every angular distance $\theta_0\in(0,\pi)$ for all sufficiently small positive time. Equivalently, finite propagation speed fails for (1.2) at every integer order $m\ge2$. This is the rigorous distributional version of the unbounded group velocity noted in Volume I, Corollary 6.2(3). Smooth compactly supported initial data with the same far-field tail are obtained by convolving the point source with a smooth bump supported in a small ball; the same stationary-phase computation applies with $\theta_0$ replaced by the distance from the support.

---

## 5. Scope, limitations, and what is not claimed

- **Operator and geometry.** Only the unshifted spectral power $L_{S^n}^m=(-\Delta_{S^n})^m$ on the unit round sphere is treated; the radius-$R$ scaling is given in Remark 3.3. No claim is made for general conformally flat, asymptotically flat, or inhomogeneous slices, nor for the conformal fractional powers $P_\alpha$.
- **Order range.** Only integer $m\ge2$. Noninteger orders were settled in Volume I, Theorem 6.1; no re-proof is attempted here.
- **Distributional sense.** The full kernel at fixed positive time is a distribution, not an ordinary function. Theorem 3.1 is a rigorous statement about smooth spectral bands; Corollary 4.1–4.2 upgrades it to a distributional support statement using a smooth $\tau$-dependent test wave packet. The theorem does not assert that the kernel has a pointwise value at fixed $\tau>0$.
- **Exact tail for smooth compactly supported data.** Corollary 4.2 proves nonzero tails and their far-field pairing for the fundamental solution; it does not compute the optimal decay rate in $\tau$ for a fixed smooth compactly supported initial datum (which is a different, flat-at-$\tau=0$ problem). No such rate is claimed.
- **No nonlinear or Lorentzian functional-calculus claims.** The nonlinear fractional constraints, the full Lorentzian d'Alembertian, and physical viability remain outside this report.
- **Priority.** No literature-priority claim is made; all classical inputs are standard special-function and stationary-phase tools, and all new steps are explicitly identified in `sources.md`.

---

## 6. Verification

`verify.py` performs deterministic checks with `mpmath` at 50-digit precision:

1. algebraic identities for $C_n$, the stationary point $y_*$, the phase value $S_{n,m}$, the second derivative, and the amplitude exponent;
2. the Darboux asymptotic (2.4) against exact Gegenbauer recurrences for $n=2,\dots,6$ and several angles and degrees;
3. the band-limited kernel formula (3.6)/(3.7) against direct finite spectral sums for several $(n,m,\theta,\Lambda)$ with explicit error bounds;
4. the sine-propagator formula (3.15) on sample cases;
5. positivity of the constant $c^{\mathrm{tail}}_{n,m}(\theta_0)$ in (4.5) and the support separation $\tau<\theta_0-\delta$ for the corollary's wave packet.

The saved output in `verify_output.txt` ends with `ALL CHECKS PASSED`.
