# Fractional power-singularity Toeplitz operators on $H^2(\mathbb D)$: index jumps, finite-section singular asymptotics, and a fractional-order semigroup

## Scope and status

This report studies one explicit family of bounded Toeplitz operators on the Hardy space $H^2(\mathbb D)$,
$$
T_\alpha:=M_{(1-z)^\alpha},\qquad \alpha>0,
$$
where the power is taken on the half-plane $\Re(1-z)>0$ and the boundary value at $z=1$ is set equal to $0$. The symbol has a single fractional power singularity at a boundary point. On the one hand the infinite-dimensional operators are analytically tractable: their full spectrum, essential spectrum, Fredholm index, point spectrum, resolvent norm, pseudospectrum, self-commutator trace and a continuous semigroup in the fractional parameter $\alpha$ can be computed exactly. On the other hand their natural finite Toeplitz sections exhibit a sharp failure of spectral convergence: every finite section has the single eigenvalue $1$, while the smallest singular values decay precisely like $N^{-\alpha}$, with limit constant given by the norm of the Riemann--Liouville fractional integral on $L^2(0,1)$.

All statements below are proved from standard one-variable Hardy-space and Toeplitz facts listed in `references.md`; the numbered results are derived here and no literature-priority claim is made. The finite-path lower-triangular matrices occurring in the project volume `results/fractional_quantum_mechanics_findings.tex` are the finite sections of the same analytic symbol; that background already records that they have only eigenvalue $1$ and are nonnormal. The present report does not re-claim that observation: it treats the infinite Hardy-space Toeplitz operators, their exact Fredholm geometry, the sharp multiplicity threshold at $\alpha=2$, the finite-section inverse-norm asymptotics, and the exact self-commutator trace.

---

## 1. Definitions, branch choices and Fourier coefficients

Let $\mathbb D=\{z\in\mathbb C:|z|<1\}$, $\mathbb T=\partial\mathbb D$, and let $d t/(2\pi)$ be normalized Lebesgue measure on $\mathbb T$. We identify
$$
H^2(\mathbb T)=\overline{\operatorname{span}}\{z^n:n\ge 0\}\subset L^2(\mathbb T),\qquad
H^2(\mathbb D)=\{f(z)=\sum_{n\ge0}\widehat f(n)z^n:\ \|f\|_{H^2}^2=\sum_{n\ge0}|\widehat f(n)|^2<\infty\}.
$$
The orthogonal projection is $P_+:L^2(\mathbb T)\to H^2(\mathbb T)$. For $\varphi\in L^\infty(\mathbb T)$ the Toeplitz operator is
$$
T_\varphi f=P_+(\varphi f),\qquad f\in H^2(\mathbb T),
$$
with domain $H^2(\mathbb T)$. In the orthonormal basis $\{e_n(z)=z^n:n\ge0\}$ its matrix is
$$
\langle T_\varphi e_k,e_j\rangle=\widehat\varphi(j-k),\qquad
\widehat\varphi(m)=\frac1{2\pi}\int_0^{2\pi}\varphi(e^{it})e^{-imt}\,dt.
$$

For $z\in\mathbb D$ we have $\Re(1-z)>0$, and we take the principal logarithm $\Log w$ with $|\Im\Log w|<\pi/2$ on the right half-plane. Put
$$
F_\alpha(z):=(1-z)^\alpha:=\exp\!\big(\alpha\Log(1-z)\big),\qquad z\in\mathbb D.
\tag{1.1}
$$
For $z=e^{it}$, $0<t<2\pi$,
$$
1-e^{it}=2\sin(t/2)\,e^{i(t/2-\pi/2)},
$$
so the continuous boundary value is
$$
F_\alpha(e^{it})=(2\sin(t/2))^\alpha e^{i\alpha(t/2-\pi/2)},\qquad 0<t<2\pi,
\qquad F_\alpha(1)=0\quad(\alpha>0).
\tag{1.2}
$$
Parametrizing $\theta=t/2-\pi/2\in[-\pi/2,\pi/2]$ gives
$$
\Gamma_\alpha:=F_\alpha(\mathbb T)
=\left\{(2\cos\theta)^\alpha e^{i\alpha\theta}:-\frac\pi2\le\theta\le\frac\pi2\right\}.
\tag{1.3}
$$
Because $\alpha>0$, $F_\alpha$ is continuous on $\overline{\mathbb D}$ and holomorphic on $\mathbb D$; hence
$F_\alpha\in A(\mathbb D):=\operatorname{Hol}(\mathbb D)\cap C(\overline{\mathbb D})\subset H^\infty$.
We write
$$
T_\alpha:=T_{F_\alpha}=M_{F_\alpha}:H^2(\mathbb T)\to H^2(\mathbb T).
\tag{1.4}
$$
It is bounded, with domain all of $H^2(\mathbb T)$.

### Lemma 1.1 (Fourier coefficients)

Write
$$
F_\alpha(z)=\sum_{n=0}^{\infty}c_n^{(\alpha)}z^n,\qquad |z|<1.
$$
Then $c_0^{(\alpha)}=1$ and
$$
c_n^{(\alpha)}=\frac{n-1-\alpha}{n}\,c_{n-1}^{(\alpha)},\qquad n\ge1.
\tag{1.5}
$$
If $\alpha\notin\mathbb N_0$, then for every $n\ge0$
$$
c_n^{(\alpha)}
=-\frac{\Gamma(\alpha+1)\sin(\pi\alpha)}{\pi}\,\frac{\Gamma(n-\alpha)}{\Gamma(n+1)},
\tag{1.6}
$$
and consequently
$$
|c_n^{(\alpha)}|\sim C_\alpha\,n^{-\alpha-1},\qquad
C_\alpha:=\frac{|\Gamma(\alpha+1)\sin(\pi\alpha)|}{\pi}=\frac1{|\Gamma(-\alpha)|}.
\tag{1.7}
$$
If $\alpha=m\in\mathbb N_0$, then $c_n^{(m)}=(-1)^n\binom mn$ for $0\le n\le m$ and $c_n^{(m)}=0$ for $n>m$.

**Proof.** Equation (1.5) follows by differentiating the power series or directly from $(1+F_{\alpha}-1)$:
$n c_n=[z^{n-1}]F_\alpha'(z)=-\alpha[z^{n-1}](1-z)^{\alpha-1}=-\alpha\,c_{n-1}^{(\alpha-1)}$; comparing with $(1-z)F_\alpha'=-\alpha F_\alpha$ gives
$n c_n-(n-1)c_{n-1}=-\alpha c_{n-1}$, i.e. (1.5). For noninteger $\alpha$,
$$
c_n=(-1)^n\binom{\alpha}{n}
=(-1)^n\frac{\Gamma(\alpha+1)}{\Gamma(n+1)\Gamma(\alpha-n+1)}.
$$
Euler's reflection formula gives
$$
\frac1{\Gamma(\alpha-n+1)}
=\frac{\Gamma(n-\alpha)\sin(\pi(n-\alpha))}{\pi}
=(-1)^{n+1}\frac{\Gamma(n-\alpha)\sin(\pi\alpha)}{\pi},
$$
which yields (1.6). Stirling's formula $\Gamma(n-\alpha)/\Gamma(n+1)\sim n^{-\alpha-1}$ gives (1.7). The integer case is the finite binomial theorem. $\square$

---

## 2. Exact spectrum, essential spectrum and Fredholm index

We use the standard facts that an analytic Toeplitz operator $M_f$ ($f\in H^\infty$) has norm
$$
\|M_f\|_{H^2\to H^2}=\|f\|_{L^\infty(\mathbb T)}
\tag{2.1}
$$
and that a Toeplitz operator with continuous scalar symbol $b\in C(\mathbb T)$ is Fredholm if and only if $b$ nowhere vanishes on $\mathbb T$; its index is the negative of the winding number of $b$ (see `references.md`). The analytic case below also admits a direct Blaschke factorization proof, which we include.

### Theorem 2.1 (spectrum and index of $T_\alpha$)

Let $\alpha>0$, $F=F_\alpha$ and $T_\alpha=M_F$ on $H^2(\mathbb T)$. Then:

1. $\ker T_\alpha=\{0\}$ and the range of $T_\alpha$ is dense but not closed.
2. The essential spectrum and the full spectrum are
   $$
   \sigma_{\mathrm{ess}}(T_\alpha)=\Gamma_\alpha=F_\alpha(\mathbb T),\qquad
   \sigma(T_\alpha)=K_\alpha:=\overline{F_\alpha(\mathbb D)}.
   \tag{2.2}
   $$
3. For every $\lambda\in\mathbb C$,
   $$
   \ker(T_\alpha-\lambda I)=\{0\}.
   \tag{2.3}
   $$
   In particular the point spectrum is empty.
4. For $\lambda\notin\Gamma_\alpha$, let
   $$
   m_\alpha(\lambda):=\#\{z\in\mathbb D:F_\alpha(z)=\lambda\},
   \tag{2.4}
   $$
   counted with multiplicity. Then $T_\alpha-\lambda I$ is Fredholm, injective, has closed range of codimension $m_\alpha(\lambda)$, and
   $$
   \operatorname{ind}(T_\alpha-\lambda I)=-m_\alpha(\lambda).
   \tag{2.5}
   $$
5. For $\lambda\notin K_\alpha$,
   $$
   (T_\alpha-\lambda I)^{-1}f
   =P_+\!\left(\frac{f}{F_\alpha-\lambda}\right),
   \qquad
   \|(T_\alpha-\lambda I)^{-1}\|=\frac1{\operatorname{dist}(\lambda,\Gamma_\alpha)}.
   \tag{2.6}
   $$
6. $\|T_\alpha\|_{H^2\to H^2}=2^\alpha$.

**Proof.** Since $F(e^{it})-\lambda$ is a nonconstant trigonometric/analytic boundary function, its zero set on $\mathbb T$ is finite (or empty). Hence $F-\lambda$ is nonzero almost everywhere on $\mathbb T$; if $(T_\alpha-\lambda I)f=0$, then $(F-\lambda)f=0$ a.e. on $\mathbb T$, so $f=0$ by Hardy-space boundary uniqueness. This proves (2.3) for all $\lambda$.

Suppose $\lambda\notin\Gamma_\alpha$. Then $F-\lambda$ has no boundary zeros and, by compactness of $\overline{\mathbb D}$ and analyticity, only finitely many zeros $z_1,\dots,z_m\in\mathbb D$ (counted with multiplicity). There is a finite Blaschke product $B$ of degree $m$ with the same zeros, and a zero-free function $g\in A(\mathbb D)$ such that
$$
F(z)-\lambda=B(z)g(z),\qquad z\in\overline{\mathbb D}.
\tag{2.7}
$$
Because $g$ is continuous and nonvanishing on $\overline{\mathbb D}$, both $g$ and $1/g$ belong to $H^\infty$. Multiplication $M_g$ is invertible on $H^2$ with inverse $M_{1/g}$. Multiplication $M_B$ is an isometry and $M_BH^2=BH^2$ has codimension $m$ in $H^2$ (the model space $H^2\ominus BH^2$ has dimension $m$). Consequently
$$
T_{F-\lambda}=M_F-\lambda I=M_B M_g
\tag{2.8}
$$
is injective, has closed range of codimension $m$, and is Fredholm with index $-m$. This proves (2.5). It is invertible exactly when $m=0$, equivalently when $\lambda\notin \overline{F(\mathbb D)}$.

If $\lambda\notin\overline{F(\mathbb D)}$, then $F-\lambda$ is bounded away from zero on $\mathbb T$, and by the maximum principle it has no zeros in $\mathbb D$; hence $(F-\lambda)^{-1}\in A(\mathbb D)\subset H^\infty$. Thus $M_{1/(F-\lambda)}$ is the two-sided inverse, and (2.1) gives
$$
\|(T_\alpha-\lambda I)^{-1}\|
=\left\|\frac1{F-\lambda}\right\|_\infty
=\frac1{\min_{w\in\mathbb T}|F(w)-\lambda|}
=\frac1{\operatorname{dist}(\lambda,\Gamma_\alpha)}.
$$
This proves (2.6).

If $\lambda\in F(\mathbb D)$ but $\lambda\notin\Gamma_\alpha$, then $m\ge1$ and (2.5) shows that $T_\alpha-\lambda I$ is not invertible. Together with invertibility outside $\overline{F(\mathbb D)}$, this shows $\sigma(T_\alpha)=\overline{F(\mathbb D)}$. Finally, for $\lambda\in\Gamma_\alpha$ the continuous symbol $F-\lambda$ vanishes on $\mathbb T$, so the continuous-symbol Fredholm criterion shows that $T_\alpha-\lambda I$ is not Fredholm; for $\lambda\notin\Gamma_\alpha$ it is Fredholm by (2.8). Hence $\sigma_{\mathrm{ess}}(T_\alpha)=\Gamma_\alpha$. Part 1 follows from (2.3). More directly, $F_\alpha$ is outer: $\log|F_\alpha(e^{it})|=\alpha\log(2\sin(t/2))$ is integrable near $t=0$ and $F_\alpha$ has no singular inner factor because it extends continuously to $\overline{\mathbb D}$. Thus $T_\alpha H^2=F_\alpha H^2$ is dense in $H^2$ by Beurling's theorem; since $F_\alpha$ has a boundary zero, $M_{F_\alpha}$ is not bounded below, so its range is not closed.

Finally, (2.1) and the maximum modulus principle give
$\|T_\alpha\|=\|F_\alpha\|_\infty=\max_{\mathbb T}|F_\alpha|=\max_{[-\pi/2,\pi/2]}(2\cos\theta)^\alpha=2^\alpha$. This proves (2.2)--(2.6) and part 6. $\square$

### Remark 2.2 (exact pseudospectrum and exact resolvent distance)

For $\varepsilon>0$, define the pseudospectrum
$\sigma_\varepsilon(T_\alpha)=\sigma(T_\alpha)\cup\{\lambda:\|(T_\alpha-\lambda I)^{-1}\|>1/\varepsilon\}$.
By (2.6),
$$
\sigma_\varepsilon(T_\alpha)
=K_\alpha\cup\{\lambda\notin K_\alpha:\operatorname{dist}(\lambda,\Gamma_\alpha)<\varepsilon\}.
\tag{2.9}
$$
Thus, despite nonnormality (proved below), there is no pseudospectral bulge outside the spectrum beyond the immediate $\varepsilon$-neighbourhood of the boundary curve: the nonnormality is concentrated in the residual/Fredholm-index region $K_\alpha\setminus\Gamma_\alpha$ and in the trace-class self-commutator computed in Section 3.

### Theorem 2.3 (root-count formula and the sharp multiplicity threshold $\alpha=2$)

Let $\alpha>0$ and $\lambda=|\lambda|e^{i\psi}\ne0$ with $\psi\in\mathbb R$ chosen arbitrarily. Put $\rho:=|\lambda|^{1/\alpha}$. Then
$$
m_\alpha(\lambda)
=\#\left\{n\in\mathbb Z:
\left|\psi+2\pi n\right|<\frac{\alpha\pi}{2},
\quad
\rho<2\cos\!\left(\frac{\psi+2\pi n}{\alpha}\right)
\right\}.
\tag{2.10}
$$
In particular,
$$
m_\alpha(\lambda)\le \left\lceil\frac{\alpha}{2}\right\rceil
\qquad (\lambda\notin\Gamma_\alpha),
\tag{2.11}
$$
and equality is attained for all sufficiently small $|\lambda|$ in a nonempty open cone of arguments.

Consequently:

- If $0<\alpha\le2$, then $m_\alpha(\lambda)\in\{0,1\}$ for every $\lambda\notin\Gamma_\alpha$.
- If $\alpha>2$, there exist $\lambda\notin\Gamma_\alpha$ with $m_\alpha(\lambda)\ge2$. Thus $\alpha=2$ is the sharp threshold at which the maximal Fredholm cokernel dimension jumps from $1$ to at least $2$.
- More precisely, for every $\alpha>2$ the maximal value $\lceil\alpha/2\rceil$ is attained.

**Proof.** Write $w:=1-z$. The disk $\mathbb D$ is carried conformally onto
$$
D_0:=\{w:|w-1|<1\}\subset\{\Re w>0\}.
$$
Thus $z\in\mathbb D$ satisfies $F_\alpha(z)=\lambda$ if and only if $w\in D_0$ satisfies $w^\alpha=\lambda$ with the principal power $\arg w\in(-\pi/2,\pi/2)$. Write $w=re^{i\theta}$, $\theta\in(-\pi/2,\pi/2)$, $r>0$. The condition $w\in D_0$ is
$$
|re^{i\theta}-1|<1\iff r^2-2r\cos\theta<0\iff r<2\cos\theta.
\tag{2.12}
$$
The equation $w^\alpha=\lambda$ is
$$
r=|\lambda|^{1/\alpha}=:\rho,\qquad \alpha\theta=\psi+2\pi n
\quad\text{for some }n\in\mathbb Z.
$$
Together with $\theta\in(-\pi/2,\pi/2)$ and (2.12) this gives exactly (2.10). The first inequality in (2.10) says that the lattice points $\psi+2\pi n$ lie in the open interval $(-\alpha\pi/2,\alpha\pi/2)$ of length $\alpha\pi$. Equivalently, after division by $2\pi$, an open interval of length $\alpha/2$ contains integer translates. Such an interval contains at most $\lceil\alpha/2\rceil$ lattice points (and if $\alpha/2\in\mathbb Z$, an open interval of that length contains at most $\alpha/2$ points). This proves (2.11). Choosing $\psi$ generically so that a maximal number of lattice points lies strictly inside the interval, their corresponding angles $\theta_n$ are strictly inside $(-\pi/2,\pi/2)$ and have $\cos\theta_n>0$. For $\rho<\min_n 2\cos\theta_n$ all these branches satisfy (2.10), and no other branch does. Hence the maximum is attained for small $|\lambda|$ in that angular cone. The assertions about $\alpha\le2$ and $\alpha>2$ follow from $\lceil\alpha/2\rceil=1$ for $0<\alpha\le2$ and $\lceil\alpha/2\rceil\ge2$ for $\alpha>2$. $\square$

### Corollary 2.4 (explicit $\alpha=5/2$ index-$(-2)$ example)

Let $\alpha=\frac52$ and let $0<\varepsilon<((\sqrt5-1)/2)^{5/2}$ (numerically $\varepsilon<0.300283\ldots$), and set $\lambda=-\varepsilon\notin\Gamma_{5/2}$. Then
$$
F_{5/2}(z)=-\varepsilon
$$
has exactly two solutions in $\mathbb D$, and
$$
\operatorname{ind}\!\left(T_{5/2}+\varepsilon I\right)=-2,
\qquad
\dim\operatorname{coker}\!\left(T_{5/2}+\varepsilon I\right)=2,
\qquad
\ker(T_{5/2}+\varepsilon I)=\{0\}.
\tag{2.13}
$$
Indeed, for $\lambda=-\varepsilon$ choose $\psi=\pi$. Since $\alpha=5/2$, the two branches
$$
\theta_\pm=\pm\frac{2\pi}{5},\qquad \rho=\varepsilon^{2/5},
$$
satisfy $|\theta_\pm|<\pi/2$ and $\cos\theta_\pm=\cos(2\pi/5)=(\sqrt5-1)/4$. The condition $\rho<2\cos(2\pi/5)=(\sqrt5-1)/2$ is exactly the displayed bound on $\varepsilon$. The third possible congruent branch lies outside the interval $(-\pi/2,\pi/2)$. Thus two distinct points $z_\pm=1-\rho e^{\pm 2\pi i/5}$ lie in $\mathbb D$. By Theorem 2.1(4) the index is $-2$. In contrast, for $\alpha=2$ and $\lambda=-\varepsilon$ there are no solutions in $\mathbb D$: the two square roots of $-\varepsilon$ are $w=\pm i\sqrt\varepsilon$, which satisfy $|w-1|=\sqrt{1+\varepsilon}>1$, hence lie strictly outside $\overline{D_0}$, not on its boundary circle. This explicitly shows the jump at $\alpha=2$.

### Proposition 2.5 (exact spectral product formula)

For every $\alpha,\beta>0$,
$$
\sigma(T_{\alpha+\beta})
=\sigma(T_\alpha T_\beta)
=\sigma(T_\alpha)\,\sigma(T_\beta)
:=\{\lambda_1\lambda_2:\lambda_1\in\sigma(T_\alpha),\ \lambda_2\in\sigma(T_\beta)\}.
\tag{2.14}
$$
Equivalently, the compact sets $K_\alpha=\overline{F_\alpha(\mathbb D)}$ satisfy $K_\alpha K_\beta=K_{\alpha+\beta}$.

**Proof.** Set $D_0=\{w:|w-1|<1\}$. For $w\in D_0$ write $w=re^{i\theta}$ with $r>0$ and $|\theta|<\pi/2$; the disk condition is equivalent to $r<2\cos\theta$ (as in (2.12)). Then
$$
F_\alpha(\mathbb D)=\{w^\alpha:w\in D_0\}.
$$
Take $w_1=r_1e^{i\theta_1},w_2=r_2e^{i\theta_2}\in D_0$. Put
$$
\theta:=\frac{\alpha\theta_1+\beta\theta_2}{\alpha+\beta}\in\left(-\frac\pi2,\frac\pi2\right),\qquad
r:=r_1^{\alpha/(\alpha+\beta)}r_2^{\beta/(\alpha+\beta)}.
$$
Since $\log\cos$ is strictly concave on $(-\pi/2,\pi/2)$ (its second derivative is $-\sec^2$), Jensen's inequality gives
$$
(\cos\theta_1)^{\alpha/(\alpha+\beta)}(\cos\theta_2)^{\beta/(\alpha+\beta)}
\le\cos\theta.
$$
Using $r_i<2\cos\theta_i$ and taking logarithms,
$$
r
<2\,(\cos\theta_1)^{\alpha/(\alpha+\beta)}
(\cos\theta_2)^{\beta/(\alpha+\beta)}
\le2\cos\theta.
$$
Thus $w:=re^{i\theta}\in D_0$ and
$$
w^{\alpha+\beta}
=(r_1e^{i\theta_1})^\alpha(r_2e^{i\theta_2})^\beta
=w_1^\alpha w_2^\beta.
$$
Hence $F_\alpha(\mathbb D)\,F_\beta(\mathbb D)\subset F_{\alpha+\beta}(\mathbb D)$. The reverse inclusion is immediate: if $\lambda=w^{\alpha+\beta}$ with $w\in D_0$, then $\lambda=w^\alpha\cdot w^\beta$ with $w^\alpha\in F_\alpha(\mathbb D)$ and $w^\beta\in F_\beta(\mathbb D)$. Therefore
$F_\alpha(\mathbb D)F_\beta(\mathbb D)=F_{\alpha+\beta}(\mathbb D)$. Taking closures (all sets are bounded and multiplication is continuous) yields
$K_\alpha K_\beta=K_{\alpha+\beta}$. Finally, $T_\alpha T_\beta=T_{\alpha+\beta}$ by Theorem 5.1(1) below (or directly from $F_\alpha F_\beta=F_{\alpha+\beta}$), and Theorem 2.1(2) identifies the spectra with $K_\alpha$. Thus (2.14) holds. $\square$

---

## 3. Self-commutator, nonnormality, and the positive fractional symbol

For real $\alpha>0$ put
$$
g_\alpha(e^{it}):=|F_\alpha(e^{it})|^2=|1-e^{it}|^{2\alpha}=(2\sin(t/2))^{2\alpha}.
\tag{3.1}
$$
Then $g_\alpha\in C(\mathbb T)$ is real and nonnegative; $T_{g_\alpha}$ is self-adjoint.

### Theorem 3.1 (exact self-commutator trace)

Let $\alpha>0$. Then
$$
T_\alpha^*T_\alpha=T_{g_\alpha}.
\tag{3.2}
$$
The bounded selfadjoint Toeplitz operator $T_{g_\alpha}$ has spectrum and essential spectrum
$$
\sigma(T_{g_\alpha})=\sigma_{\mathrm{ess}}(T_{g_\alpha})=[0,4^\alpha].
\tag{3.3}
$$
Moreover,
$$
D_\alpha:=T_\alpha^*T_\alpha-T_\alpha T_\alpha^*
=H_{\overline{F_\alpha}}^{\,*}H_{\overline{F_\alpha}}
\tag{3.4}
$$
belongs to the trace class, is nonzero, and
$$
\operatorname{Tr}D_\alpha
=\sum_{n=1}^{\infty}n\,|c_n^{(\alpha)}|^2
=\alpha^2\,\frac{\Gamma(2\alpha)}{\Gamma(1+\alpha)^2}.
\tag{3.5}
$$
Consequently $T_\alpha$ is hyponormal ($T_\alpha^*T_\alpha\ge T_\alpha T_\alpha^*$) but is not normal; its self-commutator is compact and trace class, so $T_\alpha$ is essentially normal. In particular, $T_\alpha$ is not compact.

**Proof.** First, since $F_\alpha$ is analytic, for $f\in H^2$ we have $P_+(F_\alpha f)=F_\alpha f$, and hence
$$
T_\alpha^*T_\alpha f
=P_+(\overline{F_\alpha}\,F_\alpha f)
=T_{|F_\alpha|^2}f=T_{g_\alpha}f.
$$
This proves (3.2). For a real continuous symbol $g$, $T_g$ is selfadjoint and the continuous-symbol essential-spectrum theorem gives $\sigma_{\mathrm{ess}}(T_g)=g(\mathbb T)$; since $g(\mathbb T)=[0,4^\alpha]$, (3.3) follows. (Also $\|T_{g_\alpha}\|=\|g_\alpha\|_\infty=4^\alpha$.)

Set $H^2_-:=L^2(\mathbb T)\ominus H^2(\mathbb T)$ and define the Hankel operator
$$
\mathsf H_{\overline{F_\alpha}}:H^2(\mathbb T)\to H^2_-(\mathbb T),
\qquad
\mathsf H_{\overline{F_\alpha}}f:=P_-( \overline{F_\alpha}f),
$$
where $P_-=I-P_+$. Its matrix relative to $\{z^k:k\ge0\}$ in the domain and $\{z^{-j-1}:j\ge0\}$ in the codomain is
$$
\left(\mathsf H_{\overline{F_\alpha}}\right)_{j,k}
=\overline{c^{(\alpha)}_{j+k+1}},\qquad j,k\ge0.
\tag{3.6}
$$
Indeed, the coefficient of $z^{-j-1}$ in
$\overline{F_\alpha(e^{it})}\sum_{k\ge0}f_k e^{ikt}
=\sum_{m\ge0}\overline{c_m}e^{-imt}\sum_{k\ge0}f_ke^{ikt}$
is $\sum_{k\ge0}\overline{c_{j+k+1}}f_k$.

The Hilbert--Schmidt norm is therefore
$$
\|\mathsf H_{\overline{F_\alpha}}\|_{\mathrm{HS}}^2
=\sum_{j,k\ge0}|c_{j+k+1}^{(\alpha)}|^2
=\sum_{n=1}^{\infty}n\,|c_n^{(\alpha)}|^2,
\tag{3.7}
$$
where the last equality groups $j+k+1=n$ (there are $n$ pairs). By Lemma 1.1, $|c_n^{(\alpha)}|\sim C_\alpha n^{-\alpha-1}$, so the series behaves like $\sum n^{-2\alpha-1}$ and converges for every $\alpha>0$; for integer $\alpha$ it is a finite sum. Hence $\mathsf H_{\overline{F_\alpha}}\in\mathfrak S_2$ and $D_\alpha:=\mathsf H^*\mathsf H\in\mathfrak S_1$.

To identify $D_\alpha$, note that for $f\in H^2$,
$$
T_\alpha T_{\overline{F_\alpha}}f
=P_+\big(F_\alpha P_+(\overline{F_\alpha}f)\big),
$$
while
$$
T_{|F_\alpha|^2}f
=P_+\big(F_\alpha\overline{F_\alpha}f\big)
=P_+\big(F_\alpha P_+(\overline{F_\alpha}f)\big)
+P_+\big(F_\alpha P_-(\overline{F_\alpha}f)\big).
$$
Since $T_{\overline{F_\alpha}}=T_\alpha^*$, the difference equals
$P_+(F_\alpha P_-(\overline{F_\alpha}f))=\mathsf H_{\overline{F_\alpha}}^{\,*}\mathsf H_{\overline{F_\alpha}}f$. Hence
$$
T_{g_\alpha}-T_\alpha T_\alpha^*
=\mathsf H_{\overline{F_\alpha}}^{\,*}\mathsf H_{\overline{F_\alpha}},
$$
which together with (3.2) proves (3.4).

It remains to sum (3.7). Write $b_n:=\binom{\alpha}{n}$, so $|c_n^{(\alpha)}|^2=b_n^2$. The Gauss hypergeometric identity
$$
\sum_{n=0}^{\infty}\binom{\alpha}{n}^2x^n
={}_2F_1(-\alpha,-\alpha;1;x)
$$
holds for $|x|<1$. Differentiating and using
$\frac{d}{dx}{}_2F_1(a,b;c;x)=\frac{ab}{c}{}_2F_1(a+1,b+1;c+1;x)$ gives
$$
\sum_{n=0}^{\infty}n\binom{\alpha}{n}^2x^n
=\alpha^2x\,{}_2F_1(1-\alpha,1-\alpha;2;x).
$$
Letting $x\uparrow1$ (all terms are nonnegative, so monotone convergence applies when $\alpha>0$, because the series $\sum n^{1-2\alpha-2}=\sum n^{-2\alpha-1}$ converges), Gauss's summation formula gives
$$
{}_2F_1(1-\alpha,1-\alpha;2;1)
=\frac{\Gamma(2)\Gamma(2\alpha)}
{\Gamma(2-(1-\alpha))^2}
=\frac{\Gamma(2\alpha)}{\Gamma(1+\alpha)^2},
$$
since $2-(1-\alpha)-(1-\alpha)=2\alpha>0$. Thus
$$
\operatorname{Tr}D_\alpha
=\alpha^2\frac{\Gamma(2\alpha)}{\Gamma(1+\alpha)^2},
$$
which proves (3.5). Since $c_1^{(\alpha)}=-\alpha\ne0$, the Hankel matrix (3.6) is nonzero, so $D_\alpha\ne0$ and $T_\alpha$ is not normal. The remaining assertions are immediate: $D_\alpha\in\mathfrak S_1$ implies compactness of the self-commutator and essential normality; $T_\alpha$ cannot be compact because its essential spectrum is the nontrivial curve $\Gamma_\alpha$. $\square$

For example, $\operatorname{Tr}D_1=1$ (the unilateral-shift case) and
$\operatorname{Tr}D_{1/2}=1/\pi$. Note also that every finite section $A_N$ of $T_\alpha$ satisfies
$\operatorname{Tr}(A_N^*A_N-A_NA_N^*)=0$ exactly (trace cyclicity in finite dimension), while the limit trace (3.5) is strictly positive: this trace defect is created by mass escaping to infinity along the Toeplitz diagonals.

---

## 4. Finite Toeplitz sections: spectrum, inverse norm, smallest singular values

For $N\ge1$, let
$$
H_N:=\operatorname{span}\{1,z,\dots,z^{N-1}\}\subset H^2(\mathbb T),\qquad
P_N:H^2(\mathbb T)\to H_N\ \text{orthogonal projection}.
$$
The $N$-th finite Toeplitz section of $T_\alpha$ is the $N\times N$ matrix
$$
A_N:=P_NT_\alpha\big|_{H_N}
=\big(c_{j-k}^{(\alpha)}\big)_{\substack{0\le j,k\le N-1\\ j\ge k}},
\tag{4.1}
$$
where entries with $j<k$ are $0$. Thus $A_N$ is lower-triangular Toeplitz with diagonal entries $c_0^{(\alpha)}=1$.

### Proposition 4.1 (finite-section spectra and norm convergence)

For every $N\ge1$:

1. $\det A_N=1$, and the characteristic polynomial is $(z-1)^N$; hence $\sigma(A_N)=\{1\}$ (algebraic multiplicity $N$).
2. $A_NP_N\to T_\alpha$ strongly on $H^2(\mathbb T)$ as $N\to\infty$.
3. $\|A_N\|_{2\to2}\to\|T_\alpha\|=2^\alpha$ as $N\to\infty$.

**Proof.** Lower triangularity and $c_0=1$ give $\det A_N=1$ and characteristic polynomial $(z-1)^N$. For strong convergence, if $f\in H^2$ and $P_N$ denotes both the projection and its restriction, then
$$
\|A_NP_Nf-P_NT_\alpha f\|
=\|P_N(T_\alpha P_Nf-T_\alpha f)\|
\le\|T_\alpha\|\,\|P_Nf-f\|\to0,
$$
and $P_N\to I$ strongly. Hence $A_NP_N\to T_\alpha$ strongly. For the norm, upper bound $\|A_N\|\le\|T_\alpha\|$ holds because $A_N$ is a compression of $T_\alpha$. For the reverse inequality, take the normalized reproducing kernels
$k_w(z)=(1-|w|^2)^{1/2}/(1-\bar wz)$ ($w\in\mathbb D$). For fixed $w$,
$\|A_NP_Nk_w\|\to\|T_\alpha k_w\|$ by strong convergence. Letting $w\to-1$ radially and using $|F_\alpha(-1)|=2^\alpha$ together with the Poisson integral formula
$$
\|M_{F_\alpha}k_w\|^2
=(1-|w|^2)\frac1{2\pi}\int_{\mathbb T}
\frac{|F_\alpha(e^{it})|^2}{|1-\bar w e^{it}|^2}\,dt
=P[|F_\alpha|^2](w)
\longrightarrow |F_\alpha(-1)|^2=4^\alpha\qquad(w\to-1\ \text{radially}),
$$
by the Poisson-kernel approximate identity and continuity of $|F_\alpha|^2$ at $-1$; this gives $\liminf_N\|A_N\|\ge2^\alpha$. Since $\|T_\alpha\|=2^\alpha$, the claim follows. $\square$

By Proposition 4.1, the finite sections converge to $T_\alpha$ strongly and $\|A_N\|_{2\to2}\to\|T_\alpha\|=2^\alpha$, yet their spectra are all the singleton $\{1\}$. (They do not converge in operator norm: $A_N$ has finite rank while $T_\alpha$ is not compact, and the test $f_N=z^{N-1}\in H_N$ gives $P_NT_\alpha P_Nf_N=z^{N-1}$ and hence $\|(T_\alpha-P_NT_\alpha P_N)f_N\|_2\ge|c_1^{(\alpha)}|=\alpha$.) This is possible because $T_\alpha$ is not compact and its spectrum is not determined continuously by strong convergence with convergence of norms; in fact $\{1\}\subset K_\alpha$ but, for $0<\alpha\le2$, $1\notin\Gamma_\alpha=\sigma_{\mathrm{ess}}(T_\alpha)$ and $\operatorname{dist}(1,\Gamma_\alpha)>0$ (see Corollary 4.4 below).

### Lemma 4.2 (inverse matrix)

$A_N$ is invertible and
$$
A_N^{-1}=(d_{j-k})_{j\ge k},\qquad
d_m=\frac{\Gamma(m+\alpha)}{\Gamma(\alpha)\Gamma(m+1)},\quad m\ge0.
\tag{4.2}
$$
For $m\to\infty$,
$$
d_m=\frac{m^{\alpha-1}}{\Gamma(\alpha)}+O(m^{\alpha-2})\qquad (m\ge1),
\tag{4.3}
$$
and in particular $d_m>0$.

**Proof.** The generating function $(1-z)^{-\alpha}=\sum_{m\ge0}d_mz^m$ gives
$(1-z)^\alpha(1-z)^{-\alpha}=1$; because both matrices are lower-triangular Toeplitz, truncation to indices $0\le j,k\le N-1$ preserves convolution, so $A_N(d_{j-k})=(A_N A_N^{-1})_{j,k}=\delta_{jk}$. Formula (4.2) and Stirling asymptotics (4.3) are standard. $\square$

Let $J_\alpha$ be the Riemann--Liouville fractional integral operator on $L^2(0,1)$:
$$
(J_\alpha f)(x):=\frac1{\Gamma(\alpha)}\int_0^x(x-s)^{\alpha-1}f(s)\,ds,\qquad 0<x<1.
\tag{4.4}
$$
It is bounded and compact for every $\alpha>0$ (for $\alpha>1/2$ the kernel is square-integrable; for $0<\alpha\le1/2$ approximate the kernel away from the diagonal by continuous kernels and use Young's inequality). Its norm satisfies
$$
\frac1{\sqrt{2\alpha+1}\,\Gamma(\alpha+1)}
\le\|J_\alpha\|_{L^2(0,1)\to L^2(0,1)}
\le \frac1{\Gamma(\alpha+1)}.
\tag{4.5}
$$
Indeed, the upper bound is the Schur test with kernel
$k(x,s)=(x-s)_+^{\alpha-1}/\Gamma(\alpha)$: both the $x$- and $s$-integrals are at most $1/\Gamma(\alpha+1)$. The lower bound follows by applying $J_\alpha$ to the constant function $1$:
$J_\alpha1(x)=x^\alpha/\Gamma(\alpha+1)$.

### Theorem 4.3 (exact finite-section inverse asymptotics)

With $A_N$ and $J_\alpha$ as above,
$$
\lim_{N\to\infty}\frac{\|A_N^{-1}\|_{2\to2}}{N^\alpha}
=\|J_\alpha\|_{L^2(0,1)\to L^2(0,1)}.
\tag{4.6}
$$
Consequently,
$$
s_{\min}(A_N)
=\frac1{\|A_N^{-1}\|_2}
\sim \frac{1}{\|J_\alpha\|\,N^\alpha},
\qquad
s_{\max}(A_N)\to2^\alpha,
\tag{4.7}
$$
and the Euclidean condition number satisfies
$$
\kappa_2(A_N)
=\frac{s_{\max}(A_N)}{s_{\min}(A_N)}
\sim 2^\alpha\,\|J_\alpha\|\,N^\alpha.
\tag{4.8}
$$

**Proof.** By (4.2), $(A_N^{-1})_{jk}=d_{j-k}$ for $j\ge k$. We compare $A_N^{-1}$ with the matrix
$$
K_N:=(k_{j-k})_{j\ge k},\qquad
k_0:=0,\qquad k_m:=\frac{m^{\alpha-1}}{\Gamma(\alpha)}\quad(m\ge1).
\tag{4.9}
$$
By (4.3), the error matrix $E_N:=A_N^{-1}-K_N$ has entries $e_0=1$ and
$e_m=O(m^{\alpha-2})$ for $m\ge1$. A Schur estimate gives
$$
\|E_N\|_2=
\begin{cases}
O(1),&0<\alpha<1,\\
O(N^{\alpha-1}),&\alpha\ge1,
\end{cases}
=o(N^\alpha)
\quad(\alpha>0).
\tag{4.10}
$$
For example, when $0<\alpha<1$, $\sum_{m\ge1}|e_m|<\infty$, so both row sums and column sums of $|E_N|$ are uniformly bounded; when $\alpha>1$, they are $O(N^{\alpha-1})$ (and for $\alpha=1$, $e_m=0$ for $m\ge1$). Hence it suffices to show
$\lim N^{-\alpha}\|K_N\|_2=\|J_\alpha\|$.

For $h=1/N$, let $x=(x_0,\dots,x_{N-1})\in\mathbb C^N$ and let
$U_Nx$ be the piecewise-constant function equal to $x_k$ on $I_k=[k/N,(k+1)/N)$. At the grid point $t_j=j/N$, $1\le j\le N$,
$$
(J_\alpha U_Nx)(t_j)
=\frac{N^{-\alpha}}{\Gamma(\alpha+1)}
\sum_{r=1}^{j}\big(r^\alpha-(r-1)^\alpha\big)x_{j-r}.
\tag{4.11}
$$
On the other hand, with the convention $0^{\alpha-1}=0$,
$$
N^{-\alpha}(K_Nx)_{j-1}
=\frac{N^{-\alpha}}{\Gamma(\alpha)}
\sum_{r=1}^{j}(r-1)^{\alpha-1}x_{j-r}.
\tag{4.12}
$$
Shifting $m=r-1$, the coefficient error on the $m$-th subdiagonal of the difference between (4.11) and (4.12) is
$$
e_m':=\frac{(m+1)^\alpha-m^\alpha}{\Gamma(\alpha+1)}
-\frac{m^{\alpha-1}}{\Gamma(\alpha)}\qquad(m\ge0),
\tag{4.12a}
$$
with the convention $0^{\alpha-1}=0$. It satisfies $e_0'=1/\Gamma(\alpha+1)=O(1)$ and $e_m'=O(m^{\alpha-2})$ for $m\ge1$. Let $y_N(x)\in\mathbb C^N$ be the grid-value vector $y_{N,j}:=(J_\alpha U_Nx)(t_{j+1})$, $0\le j\le N-1$. Equations (4.11)--(4.12a) give
$$
y_N(x)=N^{-\alpha}K_Nx+N^{-\alpha}E_N'x,
\tag{4.11a}
$$
where $E_N'$ is the lower-triangular Toeplitz matrix with entries $e'_{j-k}$. A Schur estimate on $|E_N'|$ gives
$\|E_N'\|_2=O(1)$ for $0<\alpha\le1$ and $\|E_N'\|_2=O(N^{\alpha-1})$ for $\alpha>1$; hence
$N^{-\alpha}\|E_N'\|_2\to0$. Let $V_N:\mathbb C^N\to L^2(0,1)$ be the right-endpoint step-function embedding $(V_Ny)|_{I_j}=y_j$. Since
$\|V_Ny\|_2=N^{-1/2}\|y\|_2$ and $\|U_Nx\|_2=N^{-1/2}\|x\|_2$, we have
$$
\frac{\|y_N(x)\|_2}{\|x\|_2}
=\frac{\|V_Ny_N(x)\|_2}{\|U_Nx\|_2}.
\tag{4.11b}
$$
The right-endpoint product-integration error satisfies (4.11c). Here is a direct Schur estimate. Let $g=J_\alpha U_Nx$; then $V_Ny_N(x)=Q_Ng$, where $Q_Ng$ is the right-endpoint step function on $I_j$ with value $g((j+1)/N)$. For $t=(j+u)h$, $h=1/N$, $0\le u\le1$,
$$
(Q_Ng-g)(t)=\frac{h^\alpha}{\Gamma(\alpha)}\sum_{k=0}^{j}x_k\,c_{j-k}(u),
\qquad
c_m(u):=\int_0^1\Bigl[(m+1-v)^{\alpha-1}-(m+u-v)_+^{\alpha-1}\Bigr]\,dv .
$$
One has $|c_0(u)|,|c_1(u)|\le C_\alpha$ and, by the mean-value theorem on $x^{\alpha-1}$, $|c_m(u)|\le C_\alpha m^{\alpha-2}$ for $m\ge2$ (and $c_m(u)=0$ for $m\ge1$ when $\alpha=1$). Hence the row and column sums of the lower-triangular Toeplitz matrix $C_N(u)=(c_{j-k}(u))$ are bounded by $S_N\le C_\alpha$ for $0<\alpha\le1$ and by $S_N\le C_\alpha N^{\alpha-1}$ for $\alpha>1$. Schur's test gives $\|C_N(u)\|_2\le S_N$ uniformly in $u$, and therefore
$$
\|Q_Ng-g\|_2^2=h^{2\alpha+1}\int_0^1\|C_N(u)x\|_2^2\,du\le h^{2\alpha+1}S_N^2\|x\|_2^2,
$$
so, since $\|U_Nx\|_2=h^{1/2}\|x\|_2$,
$$
\frac{\|V_Ny_N(x)-J_\alpha U_Nx\|_2}{\|U_Nx\|_2}\le h^\alpha S_N\le C_\alpha N^{-\min(\alpha,1)}\longrightarrow0.
$$
This proves
$$
\sup_{x\ne0}\frac{\|V_Ny_N(x)-J_\alpha U_Nx\|_2}{\|U_Nx\|_2}\longrightarrow0.
\tag{4.11c}
$$
Combining (4.11a)--(4.11c) gives $N^{-\alpha}\|K_N\|_{\ell^2\to\ell^2}\to\|J_\alpha\|$, and (4.6) follows from (4.10). Equations (4.7)--(4.8) are immediate from $s_{\min}=1/\|A_N^{-1}\|$ and Proposition 4.1(3). $\square$

### Corollary 4.4 (exact $\alpha=1$ constants and spectral invisibility)

For $\alpha=1$, $F_1(z)=1-z$ and $T_1=I-S$, where $S=T_z$ is the unilateral shift. Then
$$
s_k(A_N)=2\cos\frac{k\pi}{2N+1},\qquad k=1,\dots,N
\tag{4.13}
$$
(in decreasing order), so
$$
s_{\min}(A_N)=2\sin\frac{\pi}{4N+2}\sim\frac{\pi}{2N},
\qquad
\|A_N^{-1}\|_2\sim\frac{2N}{\pi},
\qquad
\kappa_2(A_N)\sim\frac{4N}{\pi}.
\tag{4.14}
$$
Thus $\|J_1\|_{L^2(0,1)\to L^2(0,1)}=2/\pi$, in agreement with (4.6).

Moreover, for every $0<\alpha\le2$ the point $1$ does not belong to the compact curve $\Gamma_\alpha$: if $1=(2\cos\theta)^\alpha e^{i\alpha\theta}$, then $|\alpha\theta|\le\alpha\pi/2\le\pi$ forces $\theta=0$, giving $1=2^\alpha$, impossible for $\alpha>0$. Therefore
$$
0<d_\alpha:=\operatorname{dist}(1,\Gamma_\alpha),
\tag{4.15}
$$
while every finite section has spectrum $\{1\}$. Hence $\bigcup_N\sigma(A_N)=\{1\}$ stays a positive distance away from the essential spectrum of $T_\alpha$, and $\sigma(A_N)$ fails to approximate $\Gamma_\alpha$ even though $A_N\to T_\alpha$ strongly and $\|A_N\|\to\|T_\alpha\|$.

**Proof of (4.13).** For $A_N=I-S_N$ with $S_N$ the truncated shift, $A_N^*A_N$ is tridiagonal with diagonal $(2,\dots,2,1)$ and off-diagonals $-1$. Its characteristic equation is solved by the vectors $v_j=\sin((j+1)\varphi_r)$ with $\varphi_r=(2r+1)\pi/(2N+1)$, $r=0,\dots,N-1$ (the last-row condition is $\sin((N+1)\varphi)=\sin(N\varphi)$); the eigenvalues are $2-2\cos\varphi_r=4\sin^2(\varphi_r/2)=4\cos^2((N-r)\pi/(2N+1))$, i.e.\ $4\cos^2(k\pi/(2N+1))$, $1\le k\le N$ after $k=N-r$. Taking square roots yields (4.13). The asymptotic in (4.14) follows from $\sin(\pi/(4N+2))\sim\pi/(4N+2)$. $\square$

---

## 5. A continuous fractional-order semigroup in $\alpha$

The family $\{T_\alpha\}_{\alpha\ge0}$ has a semigroup structure in the fractional parameter itself, although $T_\alpha$ is not unitary and is not a normal semigroup.

### Theorem 5.1 (strong continuity but norm discontinuity at $\alpha=0$)

Let $T_0:=I$ on $H^2(\mathbb T)$ and $T_\alpha$ be defined by (1.4) for $\alpha>0$. Then:

1. $T_\alpha T_\beta=T_{\alpha+\beta}$ for all $\alpha,\beta\ge0$ and $T_0=I$.
2. $\|T_\alpha\|=2^\alpha$ for every $\alpha\ge0$.
3. The map $\alpha\mapsto T_\alpha$ is strongly operator continuous on $[0,\infty)$: for every $f\in H^2(\mathbb T)$ and every $\alpha_0\ge0$,
   $$
   \|T_\alpha f-T_{\alpha_0}f\|_{H^2}\to0\qquad(\alpha\to\alpha_0).
   \tag{5.1}
   $$
4. The map is norm continuous at every $\alpha_0>0$, but not at $\alpha_0=0$. In fact,
   $$
   \lim_{\alpha\downarrow0}\|T_\alpha-I\|_{H^2\to H^2}=1.
   \tag{5.2}
   $$
5. The exponential growth bound in the parameter $\alpha$ is
   $$
   \omega_0:=\inf_{\alpha>0}\frac{\log\|T_\alpha\|}{\alpha}=\log2.
   \tag{5.3}
   $$

**Proof.** Since $\Re(1-z)>0$ on $\mathbb D$, the principal logarithms add to give
$F_\alpha F_\beta=F_{\alpha+\beta}$. Multiplication operators compose:
$T_\alpha T_\beta=M_{F_\alpha F_\beta}=M_{F_{\alpha+\beta}}=T_{\alpha+\beta}$. Part 2 was proved in Theorem 2.1(6).

For part 3, first take $\alpha\to0$ and fix $f\in H^2$. For $t\notin2\pi\mathbb Z$, $1-e^{it}\ne0$, hence
$F_\alpha(e^{it})\to1$ as $\alpha\to0$. For $0\le\alpha\le1$,
$|F_\alpha(e^{it})|=|1-e^{it}|^\alpha\le\max(1,2)=2=:M$, so
$|F_\alpha(e^{it})-1|^2|f(e^{it})|^2\le(M+1)^2|f(e^{it})|^2$. Since the exceptional set $t=0$ has measure zero, dominated convergence gives
$$
\|T_\alpha f-f\|_{H^2}^2
=\frac1{2\pi}\int_{\mathbb T}|F_\alpha-1|^2|f|^2\,dt\to0.
$$
For $\alpha\to\alpha_0>0$, the same argument uses pointwise convergence
$F_\alpha(e^{it})\to F_{\alpha_0}(e^{it})$ for $t\notin2\pi\mathbb Z$ and the domination
$|F_\alpha-1|\le M+1$ for $\alpha$ in a bounded interval around $\alpha_0$. Thus (5.1) holds.

For $\alpha_0>0$, norm continuity holds because the boundary convergence is uniform. Indeed, write $w=1-e^{it}$ and choose $\delta>0$ so small that $2\delta^{\eta}<\varepsilon$ for some fixed $\eta>0$ with $\eta<\min(\alpha_0,1)$ and for all $\alpha$ sufficiently close to $\alpha_0$ (so $\min(\alpha,\alpha_0)>\eta$). If $|w|<\delta$, then
$|w^\alpha-w^{\alpha_0}|\le |w|^\alpha+|w|^{\alpha_0}\le2\delta^\eta<\varepsilon$.
If $|w|\ge\delta$, then on the closed right half-plane $|\Log w|\le|\log\delta|+\pi/2=:M$, and
$$
|w^\alpha-w^{\alpha_0}|
\le |w|^\alpha\left|e^{(\alpha-\alpha_0)\Log w}-1\right|
\le 2^{\alpha}\,e^{|\alpha-\alpha_0|M}|\alpha-\alpha_0|M\to0
$$
uniformly as $\alpha\to\alpha_0$ (take $\alpha\le\alpha_0+1$). Hence $\|F_\alpha-F_{\alpha_0}\|_\infty\to0$, proving norm continuity at $\alpha_0>0$.

For (5.2), note first that at the boundary point $z=1$ we have $F_\alpha(1)=0$, so
$$
\|T_\alpha-I\|=\|F_\alpha-1\|_\infty\ge |F_\alpha(1)-1|=1.
\tag{5.4}
$$
For the upper bound, let $w=1-e^{it}=r e^{i\theta}$ with $0\le r\le2$ and
$|\theta|\le\pi/2$, and put $\delta=\delta_\alpha:=e^{-1/\sqrt\alpha}$. If $r\ge\delta$, then $|\log r|\le1/\sqrt\alpha$ for small $\alpha$, so
$$
|w^\alpha-1|
=|e^{\alpha(\log r+i\theta)}-1|
\le e^{\alpha(|\log r|+|\theta|)}-1
\le e^{\alpha(1/\sqrt\alpha+\pi/2)}-1=o(1)
$$
uniformly. If $0\le r<\delta$, then $r^\alpha\le e^{-\sqrt\alpha}\in[0,1]$, and
$$
|w^\alpha-1|^2
=(1-r^\alpha)^2+2r^\alpha\bigl(1-\cos(\alpha\theta)\bigr)
\le1+2\bigl(1-\cos(\alpha\pi/2)\bigr)=1+O(\alpha^2),
$$
so $|w^\alpha-1|\le1+O(\alpha^2)\le1+o(1)$ uniformly. Therefore $\|F_\alpha-1\|_\infty\le1+o(1)$ as $\alpha\to0$. Together with (5.4) this proves (5.2). Hence the semigroup is not norm continuous at $0$.

Finally, part 2 gives $\log\|T_\alpha\|/\alpha=\log2$ for every $\alpha>0$, proving (5.3). $\square$

### Remark 5.2 (sharp contrast)

The semigroup is strongly continuous on $[0,\infty)$ and has norm $\|T_\alpha\|=2^\alpha$, yet
$\|T_\alpha-I\|\not\to0$ at the initial point; the discontinuity is sharp with limiting distance exactly $1$. This is a concrete analytic-Toeplitz instance of a strongly continuous but not uniformly continuous semigroup whose generator is unbounded. In terms of the formal unbounded multiplication symbol, $T_\alpha$ acts by
$e^{\alpha L}$ with $L(e^{it})=\log|1-e^{it}|+i(t/2-\pi/2)$; we leave a full description of the multiplication-generator domain as an open point below.

---

## 6. Computational verification

The script `verification.py` and its saved output `verification_output.txt` perform independent numerical checks of the main formulas:

1. Fourier coefficients satisfy $n^{\alpha+1}|c_n^{(\alpha)}|\to C_\alpha$ to $10^{-4}$--$10^{-5}$ at $n=20000$.
2. The root-count formula gives multiplicity $2$ for $\alpha=5/2,\lambda=-0.01$ (two roots with $|w-1|=0.962895<1$), multiplicity $0$ for $\alpha=2,\lambda=-0.01$, and maximal multiplicity $\lceil\alpha/2\rceil$ for sampled $\alpha$ including $2.001,2.5,3.5,4.2,5.0$.
3. The closed formula $\alpha^2\Gamma(2\alpha)/\Gamma(1+\alpha)^2$ agrees with partial sums of $\sum n|c_n|^2$ (e.g. $\alpha=1/2$: $0.3183059$ versus $0.3183099$ at $20000$ terms; slow convergence at $\alpha=1/4$ is consistent with the $n^{-1.5}$ tail).
4. For finite sections $N=25,50,100,200,400,800$ and $\alpha=0.5,1,1.5,2,2.5$, $s_{\max}(A_N)\to2^\alpha$ and $N^\alpha s_{\min}(A_N)$ approaches a stable constant; at $\alpha=1$ the numerical values agree to machine precision with the exact formula $2\sin(\pi/(4N+2))$ and $N s_{\min}\to\pi/2=1.5707963$.
5. The spectral product identity was checked on random pairs in the disk with residual $<10^{-14}$.
6. Strong vs. norm continuity is visible: the operator-norm distance $\|T_\alpha-I\|_\infty$ equals at least $1$ for every $\alpha>0$ (the endpoint $w=0$), while $\|(T_\alpha-I)1\|_{H^2}$ decreases to $0$ as $\alpha\downarrow0$.
7. Finite-section traces of the self-commutator vanish to machine precision, in contrast with the positive trace formula.

These computations corroborate the proofs; they are not used as substitutes for them.

---

## 7. Open points

1. **Exact norm of $J_\alpha$ for general $\alpha$.** Theorem 4.3 reduces the sharp finite-section constant to the norm of the Riemann--Liouville integral $J_\alpha$ on $L^2(0,1)$. Exact values are elementary at $\alpha=1$ ($\|J_1\|=2/\pi$) and characterized by (4.5), but a closed formula for general $\alpha>0$ is not obtained here. This is a classical singular-value problem for a Volterra kernel; determining exact constants for rational $\alpha$ remains open in this note.
2. **Full singular-value asymptotics of $A_N$.** Only the extremal singular values and the condition-number exponent $\alpha$ are pinned down. The full counting asymptotics of all singular values would require a more detailed analysis of $J_\alpha$.
3. **Generator domain for the $\alpha$-semigroup.** Formally the generator is multiplication by
   $L(z)=\Log(1-z)$ on a suitable domain inside $H^2(\mathbb T)$. A complete closed-operator/domain description and its exact spectrum were not needed here and are left open.
4. **Beyond Hilbert--Schmidt for the Hankel defect.** The self-commutator enters the trace class for every $\alpha>0$ because the relevant Hankel matrix is Hilbert--Schmidt. The sharp Schatten-$p$ class of that Hankel matrix for $p\ne2$ is not addressed here.
5. **Positive fractional symbol finite sections.** The infinite selfadjoint Toeplitz operator with symbol $(2\sin(t/2))^{2\alpha}$ has exact spectrum $[0,4^\alpha]$; the detailed finite-section eigenvalue distribution (beyond spectrum convergence) was not pursued.

---

## References

See `references.md` for the separation between classical/prior results and results derived in this report.
