# $p$-Adic Strings and $p$-Adic Wheeler--DeWitt Minisuperspace: Exact Kernels, Vacuum Linearization and Spectral Obstructions

*Swarm `smxvenfuf`, member `m1`, direction `d7`. Working report, 20 December 2026.*

---

## 0. Summary

We formulate and analyse two genuinely $p$-adic gravitational/stringy objects on noncompact $p$-adic spaces (no $p$-adic circle compactification; that is direction d1):

1. **Volovich's $p$-adic string kinetic operator** on $\mathbb Q_p^D$, in the standard normalization where the $p$-adic Laplacian has symbol $|\xi|_p^2$ and
   $$T:=p^{-\Delta_p/2},\qquad \widehat{Tf}(\xi)=p^{-|\xi|_p^2/2}\,\widehat f(\xi).$$
   We determine its spectrum (pure point: eigenvalues $\tau_n=p^{-p^{2n}/2}$ of infinite multiplicity accumulating at $0$ and $1$), its exact convolution kernel $K_D$ (a strictly positive ultrametric probability density), and its nonlinear equation $T\phi=\phi^p$: constant vacua, positivity/unique continuation, absence of compactly supported and of finite-mass nonnegative lumps, and complete linearization.

2. **A $p$-adic Wheeler--DeWitt minisuperspace Hamiltonian**
   $$H_{\alpha,\beta}=D^\alpha+|a|_p^\beta\quad(\alpha,\beta>0)\qquad\text{on }L^2(\mathbb Q_p),$$
   where $a$ is the $p$-adic scale factor. We prove compact resolvent and purely discrete spectrum, existence and strict positivity of a simple ground state, and sharp obstructions: the free constraint has no $L^2$ zero mode, the archimedean DeWitt condition $\Psi(0)=0$ is not a boundary condition in $\mathbb Q_p$, and a nonnegative $p$-adic Hamiltonian has no nonzero $L^2$ zero-energy state.

The two main algebraic identities behind the explicit kernel and positivity are proved in Lemma 1.1. All numerical values quoted below are certified by interval arithmetic (`scripts/padic_string_certified.py`, output `outputs/padic_string_certified.txt`).

**Conventions.** $p$ is a prime. $|p|_p=p^{-1}$, $v_p(p)=1$, $|0|_p=0$; for $x\in\mathbb Q_p^D$, $|x|_p=\max_i|x_i|_p$. $\psi(x)=\exp(2\pi i\{x\}_p)$ is the standard additive character, trivial on $\mathbb Z_p$, where $\{x\}_p\in\mathbb Z[1/p]/\mathbb Z$ is the $p$-adic fractional part. Haar measure is normalized by $\mu(\mathbb Z_p^D)=1$. The Fourier transform is
$$\widehat f(\xi)=\int_{\mathbb Q_p^D}f(x)\psi(\xi\cdot x)\,dx.$$
With this normalization the Fourier transform is unitary on $L^2(\mathbb Q_p^D)$ and involutive up to $x\mapsto -x$; we use these standard facts (they follow from the self-duality of the pairing and Fubini for Schwartz--Bruhat functions).

---

## 1. $p$-adic Fourier analysis on $\mathbb Q_p^D$

### 1.1 Shell decomposition and the radial Fourier lemma

For $n\in\mathbb Z$ let
$$S_n:=\{\xi\in\mathbb Q_p^D:\ |\xi|_p=p^n\}=p^{-n}\mathbb Z_p^D\setminus p^{-n+1}\mathbb Z_p^D.$$
Then $\mu(S_n)=p^{nD}(1-p^{-D})$. We write $v=v_p(x):=\min_i v_p(x_i)\in\mathbb Z$ for $x\ne0$; then $|x|_p=p^{-v}$ and $x=p^v x_0$ with $x_0\in\mathbb Z_p^D\setminus p\mathbb Z_p^D$.

**Lemma 1.1 (Radial shell Fourier transform).** Let $g:\{p^n:n\in\mathbb Z\}\to\mathbb C$ satisfy $\sum_n p^{nD}|g(p^n)|<\infty$, and set $f(\xi)=g(|\xi|_p)$. Then for $x\ne0$, with $v=v_p(x)$,
$$\widehat f(x)=(1-p^{-D})\sum_{n\le v}p^{nD}g(p^n)-p^{vD}g(p^{v+1}), \tag{1.1}$$
and at $x=0$
$$\widehat f(0)=(1-p^{-D})\sum_{n\in\mathbb Z}p^{nD}g(p^n). \tag{1.2}$$

*Proof.* Partition $\mathbb Q_p^D=\bigsqcup_n S_n$. For $n\le v$, write $\xi=p^{-n}u$ with $u\in\mathbb Z_p^D\setminus p\mathbb Z_p^D$; then $\xi\cdot x=p^{v-n}u\cdot x_0\in\mathbb Z_p$, so $\psi(\xi\cdot x)=1$ and
$$\int_{S_n}\psi(\xi\cdot x)\,d\xi=p^{nD}\mu(\mathbb Z_p^D\setminus p\mathbb Z_p^D)=p^{nD}(1-p^{-D}).$$
For $n=v+1$, $u\mapsto\psi(p^{-1}u\cdot x_0)$ is a nontrivial character of $\mathbb F_p^D$ (because $x_0$ has a unit coordinate), and its sum over $\mathbb F_p^D$ is $0$; removing $u=0$ gives $-1$. Each residue class modulo $p$ has measure $p^{-D}$, hence
$$\int_{S_{v+1}}\psi(\xi\cdot x)\,d\xi=p^{(v+1)D}\cdot(-p^{-D})=-p^{vD}.$$
For $n\ge v+2$, put $k=n-v\ge2$. Summing first over all $u$ modulo $p^k$ gives $0$ (nontrivial character), and summing over those $u$ divisible by $p$ reduces to the same character modulo $p^{k-1}$, which also has sum $0$; hence the sum over primitive $u$ is $0$. Thus only $n\le v$ and $n=v+1$ contribute in (1.1). The case $x=0$ is immediate. $\square$

### 1.2 The Vladimirov operator

Let $\Delta_p=D^2$ be the Vladimirov operator of order $2$:
$$\widehat{\Delta_p f}(\xi)=|\xi|_p^2\,\widehat f(\xi).$$
More generally $D^\alpha$ is defined by the multiplier $|\xi|_p^\alpha$, $\alpha>0$. On the Schwartz--Bruhat space $D^\alpha$ is essentially self-adjoint, and $D^\alpha\ge0$ with form domain
$$\mathcal H^{\alpha/2}:=\Bigl\{f\in L^2(\mathbb Q_p^D):\ \int_{\mathbb Q_p^D}|\xi|_p^\alpha|\widehat f(\xi)|^2\,d\xi<\infty\Bigr\}.$$

---

## 2. The $p$-adic string kinetic operator $T=p^{-\Delta_p/2}$

### 2.1 Definition and spectrum

Define $T$ by functional calculus,
$$\widehat{Tf}(\xi)=\tau(\xi)\widehat f(\xi),\qquad \tau(\xi):=p^{-|\xi|_p^2/2}=\exp\!\Bigl(-\frac{\log p}{2}|\xi|_p^2\Bigr). \tag{2.1}$$
Thus $0<\tau(\xi)\le1$, $\tau(0)=1$, and $\tau(\xi)\to0$ as $|\xi|_p\to\infty$. Since $\tau$ is radial and in $L^1(\mathbb Q_p^D)$ (see (2.3) below), $T$ is convolution by an $L^1$ kernel.

**Theorem 2.1 (Spectrum of $T$).** On $L^2(\mathbb Q_p^D)$:
1. $T$ is bounded, positive and self-adjoint, with $0\le T\le I$ and $\|T\|=1$.
2. $T$ is injective with dense range, but not invertible.
3. Let $S_n:=\{\xi\in\mathbb Q_p^D:\ |\xi|_p=p^n\}$ ($n\in\mathbb Z$) and $\tau_n:=p^{-p^{2n}/2}$. Then each $\tau_n$ is an isolated eigenvalue of $T$ with eigenspace
   $$\ker(T-\tau_n I)=\mathcal F^{-1}L^2(S_n),$$
   which is infinite-dimensional (since $S_n$ is a nonempty compact open set of finite positive Haar measure $\mu(S_n)=p^{nD}(1-p^{-D})$ and has no isolated points). Thus each $\tau_n$ is isolated as a spectral value but has infinite eigenvalue multiplicity; an explicit normalized eigenfunction is $f_n=\mathcal F^{-1}(\mathbf 1_{S_n}/\sqrt{\mu(S_n)})$. The spectral measure of $T$ is purely atomic, $\sigma_c(T)=\sigma_r(T)=\varnothing$, and
   $$\sigma_{\rm pp}(T)=\Bigl\{\tau_n=p^{-p^{2n}/2}:\ n\in\mathbb Z\Bigr\},\qquad
   \sigma(T)=\{0\}\ \cup\ \Bigl\{p^{-p^{2n}/2}:\ n\in\mathbb Z\Bigr\}\ \cup\ \{1\}. \tag{2.2}$$
   The points $0$ and $1$ are accumulation points of $\sigma(T)$ (as $n\to+\infty$ and $n\to-\infty$, respectively) and are not eigenvalues; every $\tau_n$ is isolated in $\sigma(T)$. In particular $T$ is not compact (eigenvalues accumulate at $1$).

*Proof.* Since the Fourier transform is unitary, $T$ is unitarily equivalent to multiplication by $\tau$ on $L^2(\mathbb Q_p^D,d\xi)$. Decompose
$$\mathbb Q_p^D\setminus\{0\}=\bigsqcup_{n\in\mathbb Z}S_n,\qquad
L^2(\mathbb Q_p^D)=\bigoplus_{n\in\mathbb Z}L^2(S_n)$$
(the singleton $\{0\}$ has measure zero). On the summand $L^2(S_n)$ the multiplier $\tau$ is the constant $\tau_n=p^{-p^{2n}/2}$, because $|\xi|_p=p^n$ on $S_n$. Every $S_n$ is a nonempty compact open shell with finite positive measure $p^{nD}(1-p^{-D})$ and no isolated points, so $L^2(S_n)$ is infinite-dimensional; hence $\mathcal F^{-1}L^2(S_n)$ is the full eigenspace for $\tau_n$ and has infinite dimension. The map $n\mapsto\tau_n$ is strictly decreasing with limits $1$ as $n\to-\infty$ and $0$ as $n\to+\infty$; thus each $\tau_n$ is isolated and the closure of the eigenvalue set is $\{0,1\}\cup\{\tau_n:n\in\mathbb Z\}=\sigma(T)$. The value $1$ is attained by $\tau$ only at $\xi=0$, a null set, and $0$ is not attained at any finite $\xi$; hence neither $0$ nor $1$ is an eigenvalue. The spectral measure is supported on the eigenvalues $\{\tau_n\}$, so there is no continuous or residual spectrum. Finally $\tau>0$ everywhere on $\mathbb Q_p^D$, so $\ker T=\{0\}$, and $0\in\sigma(T)$ gives non-invertibility. $\square$

### 2.2 The exact propagator kernel

**Theorem 2.2 (Kernel of $T$).** Let $K_D:=T\delta_0=\mathcal F^{-1}\tau$, so that
$$K_D(x)=\int_{\mathbb Q_p^D}p^{-|\xi|_p^2/2}\psi(-\xi\cdot x)\,d\xi.$$
Set $F_n:=p^{-p^{2n}/2}$ ($n\in\mathbb Z$). Then $K_D$ is real-valued, radial, continuous, in $L^1(\mathbb Q_p^D)\cap C_0(\mathbb Q_p^D)$, and:
1. For $x\ne0$ with $v=v_p(x)$,
   $$K_D(x)=(1-p^{-D})\sum_{n\le v}p^{nD}F_n-p^{vD}F_{v+1}, \tag{2.3}$$
   and
   $$K_D(0)=(1-p^{-D})\sum_{n\in\mathbb Z}p^{nD}F_n. \tag{2.4}$$
2. $\int_{\mathbb Q_p^D}K_D(x)\,dx=1$ and $\widehat K_D=\tau$. In particular $K_D(x)\,dx$ is a probability measure on $\mathbb Q_p^D$, and $Tf=K_D*f$.
3. $K_D(x)>0$ for every $x\in\mathbb Q_p^D$, and $K_D(x)\le K_D(0)$. More precisely, with $v=v_p(x)$,
   $$K_D(x)\ge p^{vD}\bigl(F_v-F_{v+1}\bigr)>0, \tag{2.5}$$
   and the shell values $K_D(v):=K_D(x)$ ($v_p(x)=v$) satisfy
   $$K_D(v+1)-K_D(v)=p^{(v+1)D}\bigl(F_{v+1}-F_{v+2}\bigr)>0. \tag{2.6}$$
   Thus $K_D$ is strictly decreasing in $|x|_p$.
4. As $|x|_p\to\infty$,
   $$K_D(x)=C_D\,|x|_p^{-(D+2)}\bigl(1+O(|x|_p^{-2})\bigr),\qquad C_D:=\frac{\log p}{2}\cdot\frac{p^{D+2}(p^2-1)}{p^{D+2}-1}>0. \tag{2.7}$$

*Proof.* Since $\tau$ is radial and in $L^1$, Lemma 1.1 with $g(p^n)=F_n$ gives (2.3)--(2.4) (and also shows $K_D\in C_0$). Fourier inversion gives $\widehat K_D=\tau$ and $\int K_D=\widehat K_D(0)=\tau(0)=1$.

For positivity, $F_n$ is strictly decreasing in $n$ because $p^{2n}$ is strictly increasing. For $x\ne0$ with $v=v_p(x)$,
$$\sum_{n\le v}p^{nD}F_n\ge F_v\sum_{n\le v}p^{nD}=F_v\,\frac{p^{vD}}{1-p^{-D}}.$$
Inserting this into (2.3) gives (2.5), and hence $K_D(x)>0$. The identity (2.6) is a direct subtraction of (2.3) at $v$ and $v+1$; since $F_n$ is strictly decreasing, it is positive. Taking $v\to+\infty$ shows $K_D(0)=\sup_xK_D(x)$.

For (2.7), let $v\to-\infty$ (equivalently $|x|_p=p^{-v}\to\infty$). As $n\to-\infty$,
$$F_n=\exp\!\Bigl(-\frac{\log p}{2}p^{2n}\Bigr)=1-\frac{\log p}{2}p^{2n}+O(p^{4n}).$$
Substituting into (2.3) and summing the geometric series gives
$$\begin{aligned}
K_D(x)&=(1-p^{-D})\Bigl[\frac{p^{vD}}{1-p^{-D}}-\frac{\log p}{2}\frac{p^{(D+2)v}}{1-p^{-(D+2)}}+O(p^{(D+4)v})\Bigr]\\
&\qquad -p^{vD}\Bigl[1-\frac{\log p}{2}p^{2v+2}+O(p^{4v+4})\Bigr]\\
&=\frac{\log p}{2}\Bigl[p^2-\frac{1-p^{-D}}{1-p^{-(D+2)}}\Bigr]p^{(D+2)v}+O(p^{(D+4)v})\\
&=C_D\,p^{(D+2)v}\bigl(1+O(p^{2v})\bigr),
\end{aligned}$$
and $p^{(D+2)v}=|x|_p^{-(D+2)}$. Simplifying
$$p^2-\frac{1-p^{-D}}{1-p^{-(D+2)}}=\frac{p^{D+2}(p^2-1)}{p^{D+2}-1}$$
gives (2.7). $\square$

**Corollary 2.3 (Markov property).** $T$ is a positivity-preserving contraction on $L^\infty(\mathbb Q_p^D)$ with $T1=1$, and for nonnegative nonzero $f\in L^1$ one has $Tf(x)>0$ for all $x$.

### 2.3 Certified numerical checks

Using `mpmath.iv` interval arithmetic (35 decimal digits) with analytic geometric/Taylor tail bounds, we certify the following (full intervals in `outputs/padic_string_certified.txt`):

| $(p,D)$ | $K_D(0)$ (certified, 20 digits) | $C_D$ (certified, 20 digits) |
|---|---|---|
| $(2,1)$ | $1.0875525534921950686$ | $1.1882523095313348161$ |
| $(2,2)$ | $1.5605714046624596698$ | $1.1090354888959124951$ |
| $(2,3)$ | $2.7030883671468696611$ | $1.0732601505444314468$ |
| $(3,1)$ | $0.7188116204119005211$ | $4.5634664298521479489$ |
| $(3,2)$ | $0.6754107216448495058$ | $4.4493797691058442502$ |
| $(5,1)$ | $0.5526611820832872980$ | $19.469007005251214209$ |

Further certified facts:
- For all tested $(p,D,v)$ the interval for $K_D(x)$ satisfies $K_D(x)\ge p^{vD}(F_v-F_{v+1})>0$ (Table 2 of the output).
- The ratio $K_D(x)|x|_p^{D+2}/C_D$ lies in $(0.99980,0.99981)$ for $v=-6$ and in $(0.9999992,1.0000000)$ for $v=-10$ for the tested cases, confirming (2.7).
- The shell integral $\sum_v K_D(v)p^{-vD}(1-p^{-D})$ is certified to lie in an interval containing $1$ for $(2,1),(2,2),(3,1),(3,2),(5,1)$ (Table 4), with rigorous tail bounds; this checks $\int K_D=1$ numerically in addition to the Fourier proof.

---

## 3. The nonlinear $p$-adic string equation

### 3.1 Action and equation of motion

Volovich's $p$-adic string action (in the normalization above) is formally
$$S[\phi]=\int_{\mathbb Q_p^D}\Bigl[\frac12\phi\,T\phi-\frac{1}{p+1}\phi^{p+1}\Bigr]\,dx. \tag{3.1}$$
Because the volume of $\mathbb Q_p^D$ is infinite, (3.1) is not a finite functional on constant configurations; rigorously we study the Euler--Lagrange equation
$$T\phi=\phi^p \qquad\text{on }\mathbb Q_p^D. \tag{3.2}$$
For compactly supported variations $\delta\phi$, the first variation of (3.1) is well-defined and equals $\int(T\phi-\phi^p)\delta\phi\,dx$ because $T$ is self-adjoint; hence (3.2) is exactly the critical-point equation. The potential density is
$$V_{\rm eff}(c)=\frac12c^2-\frac{1}{p+1}c^{p+1},\qquad V_{\rm eff}''(c)=1-p\,c^{p-1}. \tag{3.3}$$

### 3.2 Constant vacua

**Proposition 3.1.** For $c\in\mathbb R$, $T(c)=c$. Hence the constant solutions of (3.2) are:
- $p=2$: $c=0$ and $c=1$;
- $p$ odd: $c=0$, $c=1$ and $c=-1$.

Moreover $V_{\rm eff}(1)-V_{\rm eff}(0)=\dfrac{p-1}{2(p+1)}>0$.

*Proof.* $Tc=c\int K_D=c$. Then $c=c^p$ gives $c(c^{p-1}-1)=0$; for $p$ odd, $c^{p-1}=1$ has the two real solutions $\pm1$, for $p=2$ only $c=1$. The density difference is $1/2-1/(p+1)=(p-1)/(2(p+1))$. $\square$

### 3.3 Positivity, bound and absence of compact lumps

**Theorem 3.2 (Structure of nonnegative solutions).** Let $\phi\in L^\infty(\mathbb Q_p^D)$, $\phi\ge0$, satisfy (3.2) almost everywhere. Then:
1. $\phi$ has a continuous representative (still denoted $\phi$).
2. $0\le\phi\le1$.
3. Either $\phi\equiv0$, or $\phi(x)>0$ for every $x\in\mathbb Q_p^D$.
4. If $\phi\not\equiv0$, then $\phi$ cannot have compact support and cannot vanish on any nonempty open subset of $\mathbb Q_p^D$.

*Proof.* Since $K_D\in L^1$ and $\phi\in L^\infty$, the convolution $T\phi(x)=\int K_D(x-y)\phi(y)\,dy$ is continuous and bounded by $\|\phi\|_\infty$. Thus $\phi^p=T\phi$ is continuous and nonnegative, so $\phi=(\phi^p)^{1/p}$ is continuous. Let $M=\|\phi\|_\infty$. If $M=0$ there is nothing to prove. Otherwise $T\phi\le M$, so $\phi^p\le M$, hence $\phi\le M^{1/p}$ and therefore $M\le M^{1/p}$, which forces $M\le1$.

If $\phi\not\equiv0$, then $\phi>0$ on a set of positive measure. For every $x\in\mathbb Q_p^D$, Theorem 2.2(3) gives $K_D(x-y)>0$ for all $y$, so
$$T\phi(x)=\int_{\mathbb Q_p^D}K_D(x-y)\phi(y)\,dy>0.$$
Thus $\phi(x)^p>0$ and $\phi(x)>0$ for all $x$. Statement 4 follows immediately: at any point of the complement of the support (or of a nonempty open zero set) one would have $T\phi(x)>0=\phi(x)^p$. $\square$

**Remark 3.3.** The strict positivity kernel is the ultrametric obstruction to localised $p$-adic lumps: in contrast to compactly supported solitons of local field equations, every nonzero nonnegative solution of (3.2) is strictly positive everywhere. This is a rigorous non-approximation theorem.

**Bound for sign-changing real solutions.** Let $\phi\in L^\infty(\mathbb Q_p^D)$ be real-valued and satisfy (3.2). Then $|\phi|\le1$ a.e. Indeed, put $M=\operatorname{ess\,sup}\phi$ and $m=\operatorname{ess\,inf}\phi$. If $M>0$, then $T\phi\le M$ and the equation give $\phi^p\le M$. For $p$ odd this yields $\phi\le M^{1/p}$ and hence $M\le M^{1/p}$, so $M\le1$; for $p=2$ it yields $M^2\le M$, so again $M\le1$ and then $|\phi|\le\sqrt M\le1$. Similarly, if $m<0$ and $p$ is odd, then $T\phi\ge m$ gives $\phi^p\ge m$; at the essential infimum $m^p\ge m$, and dividing by $m<0$ gives $m^{p-1}\le1$, i.e. $m\ge-1$. For $p=2$ the lower bound $m\ge-1$ follows from $|\phi|\le1$ already obtained. Thus $|\phi|\le1$ in all cases.

### 3.4 Linearization and the tachyon operator

Let $F(\phi):=T\phi-\phi^p$. At a constant solution $c\in\{0,\pm1\}$ the Fréchet derivative on $L^2(\mathbb Q_p^D)$ is
$$L_c:=F'(c)=T-p\,c^{p-1}I. \tag{3.4}$$

**Theorem 3.4 (Linearized spectrum).**
1. At $c=0$: $L_0=T$. It is positive and injective, with $\ker L_0=\{0\}$. Its spectrum is (2.2): the eigenvalues are $\tau_n=p^{-p^{2n}/2}$ ($n\in\mathbb Z$), each of infinite multiplicity with eigenspace $\mathcal F^{-1}L^2(S_n)$; they accumulate at $0$ and $1$, and $0,1$ are accumulation points which are not eigenvalues. There is no continuous or residual spectrum. Thus the true vacuum $\phi=0$ has no mass gap and no normalizable zero mode, but it has an infinite tower of normalizable positive modes $\tau_n\to0$.
2. At $c=1$, and also at $c=-1$ when $p$ is odd: $L_c=T-pI$ is negative definite:
   $$\langle \eta,L_c\eta\rangle\le(1-p)\|\eta\|_2^2<0\qquad(\eta\ne0), \tag{3.5}$$
   and $L_c$ is boundedly invertible with
   $$\|L_c^{-1}\|_{L^2\to L^2}\le\frac{1}{p-1}. \tag{3.6}$$
   Its spectrum is
   $$\sigma(L_c)=\{-p\}\ \cup\ \{1-p\}\ \cup\ \Bigl\{p^{-p^{2n}/2}-p:\ n\in\mathbb Z\Bigr\}\subset[-p,\,1-p], \tag{3.7}$$
   with pure point spectrum: the eigenvalues are $\tau_n-p=p^{-p^{2n}/2}-p$ ($n\in\mathbb Z$), each of infinite multiplicity with eigenspace $\mathcal F^{-1}L^2(S_n)$; they accumulate at $1-p$ from below (as $n\to-\infty$) and at $-p$ from above (as $n\to+\infty$). The endpoints $-p$ and $1-p$ are accumulation points and are not eigenvalues. The supremum of the spectrum, which is the $p$-adic tachyon mass squared in this normalization, is
   $$m_{\rm T}^2:=\sup\sigma(L_c)=1-p<0, \tag{3.8}$$
   and is not attained. In particular the tachyonic instability is carried by an infinite tower of normalizable negative modes (each eigenvalue of infinite multiplicity) accumulating at $1-p$ from below, not by a single isolated mode; there is also no continuous negative spectrum.

*Proof.* Statement 1 follows from Theorem 2.1. For statement 2, $0\le T\le I$ gives (3.5). A self-adjoint operator with spectrum in $[-p,1-p]$ satisfies (3.6) by the spectral theorem. Formula (3.7) and the eigenspaces follow from the explicit spectral resolution of $T$ in Theorem 2.1 and the spectral mapping theorem: $\tau_n-p<1-p<0$ for all $n$, $\tau_n-p\to1-p$ as $n\to-\infty$, and $\tau_n-p\to-p$ as $n\to+\infty$. $\square$

**Remark 3.5 (Energy interpretation).** In the Euclidean action (3.1), $\phi=0$ is a local minimum ($L_0=T>0$), while $\phi=\pm1$ are local maxima ($L_{\pm1}<0$): the tachyon condensation from the false vacua $\pm1$ to $\phi=0$ releases the formal density $V_{\rm eff}(1)-V_{\rm eff}(0)=(p-1)/(2(p+1))$. The instability is a pure-point accumulation phenomenon: there are infinitely many negative eigenvalues $\tau_n-p$ (each of infinite multiplicity) accumulating at $1-p$ from below, while the supremum $1-p$ is not attained. There is no single isolated tachyon mode and no continuous negative spectrum.

### 3.5 Nonexistence of finite-mass nonnegative lumps

**Theorem 3.6 (No finite-mass nonnegative solution).** Let $\phi\in L^1(\mathbb Q_p^D)$ with $\phi\ge0$ satisfy (3.2) almost everywhere. Then $\phi\equiv0$.

*Proof.* Since $K_D\in L^\infty$ and $\phi\in L^1$, the convolution $T\phi=K_D*\phi$ lies in $L^\infty$ with $\|T\phi\|_\infty\le\|K_D\|_\infty\|\phi\|_1$. As $T\phi=\phi^p$, we get $\phi\in L^\infty$. By Theorem 3.2, $\phi$ has a continuous representative with $0\le\phi\le1$, and if $\phi\not\equiv0$ then $\phi(x)>0$ for every $x$. Since $\phi\in L^1$ and $K_D\ge0$ with $\int K_D=1$, Fubini gives
$$\int_{\mathbb Q_p^D}T\phi(x)\,dx=\int_{\mathbb Q_p^D}\phi(y)\Bigl(\int_{\mathbb Q_p^D}K_D(x-y)\,dx\Bigr)dy=\int_{\mathbb Q_p^D}\phi(y)\,dy.$$
Using (3.2), we obtain
$$\int_{\mathbb Q_p^D}\bigl(\phi(x)-\phi(x)^p\bigr)\,dx=0. \tag{3.9}$$
Since $0\le\phi\le1$, the integrand $\phi-\phi^p$ is nonnegative everywhere. If $\phi\not\equiv1$, continuity and strict positivity give a point $x_0$ with $0<\phi(x_0)<1$, hence a nonempty open ball on which $\phi-\phi^p>0$; then the integral in (3.9) would be strictly positive, a contradiction. Therefore $\phi\equiv1$, but $\mathbf 1\notin L^1(\mathbb Q_p^D)$ because $\mu(\mathbb Q_p^D)=\infty$. Hence $\phi\equiv0$. $\square$

**Corollary 3.7.** The only constant nonnegative solutions of (3.2) are $0$ and $1$. Any nonconstant bounded nonnegative solution $\phi$ (if one exists) has:
1. $0\le\phi\le1$ and $\phi(x)>0$ for all $x$;
2. $\phi\not\equiv1$ and $\int_{\mathbb Q_p^D}\phi\,dx=+\infty$;
3. no compact support and no nonempty open zero set.

*Proof.* Items 1 and 3 are Theorem 3.2; item 2 follows from Theorem 3.6 and $\phi\not\equiv0$. $\square$

### 3.6 Scaling obstruction: no continuous scale invariance or T-duality

**Proposition 3.8.** For $\lambda\in\mathbb Q_p^\times$ let $(U_\lambda f)(x):=f(\lambda^{-1}x)$ be the unitary dilation on $L^2(\mathbb Q_p^D)$. Then
$$U_\lambda^{-1}TU_\lambda\ \text{has symbol}\ \xi\mapsto p^{-|\lambda|_p^{-2}|\xi|_p^2/2}. \tag{3.10}$$
Consequently $T$ commutes with $U_\lambda$ if and only if $|\lambda|_p=1$, i.e. $\lambda\in\mathbb Z_p^\times$. Under $\lambda=p^m$ the parameter $1/2$ in the exponent is multiplied by $p^{2m}$; the orbit is discrete. More generally, for $A\in\mathrm{GL}_D(\mathbb Q_p)$ and $(U_Af)(x):=f(A^{-1}x)$, the operator $U_A^{-1}TU_A$ has symbol $p^{-|(A^T)^{-1}\xi|_p^2/2}$; it equals $T$ if and only if $A\in\mathrm{GL}_D(\mathbb Z_p)$.

*Proof.* The Fourier transform intertwines $U_\lambda$ with dilation of $\xi$: $\widehat{U_\lambda f}(\xi)=|\lambda|_p\widehat f(\lambda\xi)$, and $\widehat{U_\lambda^{-1}g}(\xi)=|\lambda|_p^{-1}\widehat g(\lambda^{-1}\xi)$. Hence the multiplier $\tau(\xi)=p^{-|\xi|_p^2/2}$ of $U_\lambda^{-1}TU_\lambda$ is $\tau(\lambda^{-1}\xi)=p^{-|\lambda|_p^{-2}|\xi|_p^2/2}$. This equals $\tau(\xi)$ for all $\xi$ iff $|\lambda|_p=1$. $\square$

**Remark 3.9.** Thus a $p$-adic string has no continuous scale modulus: only the compact unit group $\mathbb Z_p^\times$ preserves the kinetic operator, and dilations by $p$ change the exponent discretely. In particular there is no $p$-adic analogue of a continuous radius $R$ (the would-be T-duality $R\leftrightarrow1/R$ has no continuous parameter); this is consistent with, but distinct from, the absence of a continuous radius on the compact $p$-adic circle of direction d1.

### 3.7 Open nonlinear problems

We do not prove existence of nonconstant bounded solutions of (3.2) (the $p$-adic tachyon lumps of the physics literature). The results above give sharp constraints on any such solution: it must satisfy $0\le\phi\le1$, be strictly positive everywhere, have no compact support, have infinite mass, and cannot vanish on a nonempty open set. Existence and classification of nonconstant solutions remain open in this report (see §6).

---

## 4. $p$-adic Wheeler--DeWitt minisuperspace

### 4.1 Formulation

In the Kaluza--Klein reduction of 5D gravity on a circle of radius $a$, the homogeneous minisuperspace sector is one-dimensional and its Wheeler--DeWitt constraint is a Hamiltonian constraint $H\Psi=0$ for a wavefunction of the scale factor $a>0$, with the DeWitt boundary condition $\Psi(0)=0$ at the archimedean Big-Bang boundary. We propose the $p$-adic replacement: the scale factor is $a\in\mathbb Q_p$ (the point $0$ has Haar measure zero, so $L^2(\mathbb Q_p)$ and $L^2(\mathbb Q_p^\times)$ are canonically isometric), the kinetic term is the Vladimirov operator $D^\alpha$ of order $\alpha>0$, and a confining potential is $V_\beta(a)=|a|_p^\beta$ ($\beta>0$). Thus
$$H_{\alpha,\beta}:=D^\alpha+|a|_p^\beta\quad\text{on }L^2(\mathbb Q_p), \tag{4.1}$$
defined as the Friedrichs operator of the closed nonnegative form
$$q_{\alpha,\beta}(f)=\int_{\mathbb Q_p}|\xi|_p^\alpha|\widehat f(\xi)|^2\,d\xi+\int_{\mathbb Q_p}|a|_p^\beta|f(a)|^2\,da. \tag{4.2}$$

### 4.2 The free constraint

**Theorem 4.1 (Free $p$-adic Wheeler--DeWitt operator).** On $L^2(\mathbb Q_p)$:
1. Let $S_n:=\{\xi\in\mathbb Q_p:\ |\xi|_p=p^n\}$ ($n\in\mathbb Z$). Then
   $$\sigma(D^\alpha)=\{0\}\ \cup\ \bigl\{p^{n\alpha}:\ n\in\mathbb Z\bigr\}.$$
   Each $p^{n\alpha}$ is an isolated eigenvalue of infinite multiplicity with eigenspace $\mathcal F^{-1}L^2(S_n)$; these eigenvalues accumulate at $0$ as $n\to-\infty$, and $0$ is not an eigenvalue. The spectral measure is purely atomic: $\sigma_c(D^\alpha)=\sigma_r(D^\alpha)=\varnothing$. In particular $\ker D^\alpha=\{0\}$ on $L^2(\mathbb Q_p)$.
2. The distributional equation $D^\alpha\Psi=0$ has the constant solutions; for $\alpha>1$ it also has the affine solutions $\Psi(a)=c_0+c_1a$. In particular, for $\alpha=2$ (the $p$-adic string/gravity order), $D^2 a=0$.
3. Hence the free WDW equation $D^\alpha\Psi=0$ has no nonzero $L^2(\mathbb Q_p)$ solution; the distributional solutions that vanish at $a=0$ are not unique (e.g. $\Psi(a)=a$ for $\alpha=2$).

*Proof.* In Fourier space $D^\alpha$ is multiplication by $|\xi|_p^\alpha$. The shells $S_n$ have finite positive measure $p^n(1-p^{-1})$ and are nonempty compact open sets with no isolated points, so $1_{S_n}\in L^2(\mathbb Q_p)$ and $L^2(S_n)$ is infinite-dimensional; on $L^2(S_n)$ the multiplier equals the constant $p^{n\alpha}$. Thus $p^{n\alpha}$ is an eigenvalue of infinite multiplicity with eigenspace $\mathcal F^{-1}L^2(S_n)$, and the closure of the eigenvalue set is $\{0\}\cup\{p^{n\alpha}:n\in\mathbb Z\}=\sigma(D^\alpha)$; $0$ is not attained by $|\xi|_p^\alpha$ on $\mathbb Q_p\setminus\{0\}$ (a set of full measure), so $0$ is an accumulation point but not an eigenvalue. The spectral measure is purely atomic, so there is no continuous or residual spectrum. For the distributional kernel, constants are annihilated since $|0|_p^\alpha=0$. For the affine function $a$, its Fourier transform is a nonzero multiple of $\delta_0'$. Since $f(\xi)=|\xi|_p^\alpha$ satisfies $f(0)=0$ and is differentiable at $0$ with derivative $0$ when $\alpha>1$, the product $f\,\delta_0'=0$, so $D^\alpha a=0$. $\square$

### 4.3 Confining potential: compact resolvent and discrete spectrum

We need the $p$-adic version of the Kolmogorov--Riesz compactness criterion.

**Lemma 4.2 ($p$-adic compact embedding).** Let $\mathcal B\subset L^2(\mathbb Q_p)$ be bounded and satisfy
$$\text{(i)}\quad \lim_{h\to0}\sup_{f\in\mathcal B}\|\tau_hf-f\|_2=0,\qquad
\text{(ii)}\quad \lim_{R\to\infty}\sup_{f\in\mathcal B}\int_{|a|_p>R}|f(a)|^2\,da=0,$$
where $(\tau_hf)(a)=f(a-h)$. Then $\mathcal B$ is relatively compact in $L^2(\mathbb Q_p)$.

*Proof (sketch).* Choose $\rho_n(a)=p^n\mathbf 1_{p^n\mathbb Z_p}(a)$, an approximate identity with $\rho_n\ge0$, $\int\rho_n=1$, $\operatorname{supp}\rho_n\subset p^n\mathbb Z_p$. Put $f_n=f*\rho_n$. Then $\|f_n-f\|_2\le\sup_{|h|_p\le p^{-n}}\|\tau_hf-f\|_2\to0$ uniformly on $\mathcal B$ by (i). For fixed $n$, the family $\{f_n:f\in\mathcal B\}$ is uniformly bounded (by $\|\rho_n\|_2\sup_{\mathcal B}\|f\|_2$), uniformly equicontinuous (by Cauchy--Schwarz, $|f_n(a)-f_n(b)|\le\|\rho_n\|_2\|\tau_{a-b}f-f\|_2$), and uniformly tight by (ii) (since $|f_n|^2\le |f|^2*\rho_n$). The $p$-adic Arzelà--Ascoli theorem on the compact balls $|a|_p\le R$ plus tightness gives relative compactness of $\{f_n\}$ in $L^2$; letting $n\to\infty$ gives relative compactness of $\mathcal B$. $\square$

**Theorem 4.3 (Spectrum of $H_{\alpha,\beta}$).** For every $\alpha>0$ and $\beta>0$, the operator $H_{\alpha,\beta}$ of (4.1) is self-adjoint, nonnegative, has compact resolvent, and therefore purely discrete spectrum
$$0<\lambda_0\le\lambda_1\le\lambda_2\le\cdots\longrightarrow+\infty, \tag{4.3}$$
each eigenvalue repeated according to finite multiplicity. In particular $\ker H_{\alpha,\beta}=\{0\}$.

*Proof.* The form $q_{\alpha,\beta}$ is closed, densely defined (it contains the Schwartz--Bruhat space) and nonnegative; let $H_{\alpha,\beta}$ be its Friedrichs operator. The unit ball $\mathcal B=\{f\in\operatorname{dom}q_{\alpha,\beta}:q_{\alpha,\beta}(f)+\|f\|_2^2\le1\}$ satisfies Lemma 4.2:
- For (i),
  $$\|\tau_hf-f\|_2^2=\int_{\mathbb Q_p}|\psi(h\xi)-1|^2|\widehat f(\xi)|^2\,d\xi\le4\int_{|\xi|_p>|h|_p^{-1}}|\widehat f(\xi)|^2\,d\xi\le4|h|_p^\alpha\int|\xi|_p^\alpha|\widehat f(\xi)|^2\,d\xi,$$
  because $\psi(h\xi)=1$ whenever $|h\xi|_p\le1$.
- For (ii), $\int_{|a|_p>R}|f(a)|^2\,da\le R^{-\beta}\int|a|_p^\beta|f(a)|^2\,da\le R^{-\beta}q_{\alpha,\beta}(f)$.

Hence the embedding $\operatorname{dom}q_{\alpha,\beta}\hookrightarrow L^2(\mathbb Q_p)$ is compact. Therefore $(H_{\alpha,\beta}+1)^{-1}$ is compact, so the resolvent is compact and the spectrum is discrete, bounded below, with no finite accumulation point. Finally $q_{\alpha,\beta}(f)=0$ implies $\widehat f=0$ on $\{\xi\ne0\}$ (a set of full measure), so $f=0$; hence $\lambda_0>0$. $\square$

### 4.4 Positivity improving and the ground state

**Theorem 4.4 (Ground state).** The semigroup $e^{-tH_{\alpha,\beta}}$ ($t>0$) is positivity improving. Consequently $\lambda_0$ is a simple eigenvalue and has an eigenfunction $\phi_0\in\operatorname{dom}q_{\alpha,\beta}$ with $\phi_0(a)>0$ for almost every $a\in\mathbb Q_p$.

*Proof.* First consider $D^\alpha$. For $t>0$ let
$$K_t^{(\alpha)}(x):=\int_{\mathbb Q_p}e^{-t|\xi|_p^\alpha}\psi(-\xi x)\,d\xi.$$
By Lemma 1.1 with $g(p^n)=e^{-tp^{n\alpha}}$ (which is strictly decreasing in $n$), for $x\ne0$ with $v=v_p(x)$,
$$K_t^{(\alpha)}(x)=(1-p^{-1})\sum_{n\le v}p^n e^{-tp^{n\alpha}}-p^v e^{-tp^{(v+1)\alpha}}\ge p^v\bigl(e^{-tp^{v\alpha}}-e^{-tp^{(v+1)\alpha}}\bigr)>0. \tag{4.4}$$
Also $K_t^{(\alpha)}\in L^1\cap C_0$ with integral $1$. Hence $e^{-tD^\alpha}f=K_t^{(\alpha)}*f$ maps a nonzero nonnegative $f\in L^2$ to a strictly positive function.

Write $P_t:=e^{-tD^\alpha}$; by (4.4) its transition density $K_t^{(\alpha)}(x-y)$ is continuous and strictly positive. For the bounded-below potential $V_\beta(a)=|a|_p^\beta\ge0$, the Feynman--Kac formula for the symmetric $p$-adic jump process generated by $-D^\alpha$ gives that $e^{-tH_{\alpha,\beta}}$ has a strictly positive integral kernel (equivalently, it is positivity improving): for $0\le f\not\equiv0$, $e^{-tH_{\alpha,\beta}}f(x)>0$ for every $x\in\mathbb Q_p$ up to null sets. Since $H_{\alpha,\beta}$ has compact resolvent, $e^{-tH_{\alpha,\beta}}$ is compact and self-adjoint; the Krein--Rutman (Perron--Frobenius) theorem for compact positivity-improving operators gives that the spectral radius $e^{-t\lambda_0}$ is a simple eigenvalue with strictly positive eigenfunction. $\square$

### 4.5 Obstructions to the WDW constraint and to the DeWitt boundary condition

**Proposition 4.5 (No zero-energy $L^2$ WDW state).** Let $H$ be either $D^\alpha$ on $L^2(\mathbb Q_p)$ or $H_{\alpha,\beta}$ with $\alpha,\beta>0$. If $H\Psi=0$ with $\Psi\in L^2(\mathbb Q_p)$, then $\Psi=0$. Thus a nonzero $p$-adic Wheeler--DeWitt state requires an eigenvalue condition $H\Psi=\lambda\Psi$ with $\lambda>0$ (equivalently, a negative cosmological term $H-\Lambda$ with $\Lambda=\lambda$); the smallest allowed $\lambda$ is $\lambda_0>0$ in the confining case.

*Proof.* For $D^\alpha$ this is Theorem 4.1(1); for $H_{\alpha,\beta}$, $0=\langle\Psi,H_{\alpha,\beta}\Psi\rangle=q_{\alpha,\beta}(\Psi)\ge0$ forces $q_{\alpha,\beta}(\Psi)=0$, hence $\Psi=0$ as in Theorem 4.3. $\square$

**Proposition 4.6 (DeWitt boundary condition is not a boundary condition in $\mathbb Q_p$).**
1. $\mathbb Q_p^\times$ is the disjoint union of the clopen shells $S_n=\{a:|a|_p=p^n\}$, $n\in\mathbb Z$. A function $f:\mathbb Q_p^\times\to\mathbb C$ is continuous iff each restriction $f|_{S_n}$ is continuous; it extends continuously to $0\in\mathbb Q_p$ iff $\lim_{|a|_p\to0}f(a)$ exists.
2. Consequently, prescribing $\Psi(0)=0$ does not constrain the values of $\Psi$ on any shell $S_n$: continuous data on shells with a limit $0$ as $n\to+\infty$ can be chosen arbitrarily otherwise, and any such choice defines a continuous function on $\mathbb Q_p$ vanishing at $0$. Point values of $L^2$ functions are not defined, and $\{0\}$ has Haar measure zero.
3. The free WDW equation $D^2\Psi=0$ has the nonconstant distributional solution $\Psi(a)=a$, which satisfies $\Psi(0)=0$ and is not zero; hence even the strong pointwise interpretation of the DeWitt condition does not select a unique solution.
4. In the confining model $H_{\alpha,\beta}$, the ground state $\phi_0$ is strictly positive a.e., so it does not vanish at $a=0$.

*Proof.* Statement 1 is immediate from the definition $|a|_p=p^n$ and the fact that each $S_n$ is clopen in $\mathbb Q_p^\times$. Statement 2 follows from 1. Statement 3 is Theorem 4.1(2). Statement 4 is Theorem 4.4. $\square$

**Remark 4.7.** In the archimedean half-line $a>0$, the point $a=0$ is a genuine boundary reached from every interior point; $\Psi(0)=0$ is a boundary condition for an ODE/PDE on $(0,\infty)$. In $\mathbb Q_p$ there is no order and no boundary: $0$ is a point whose complement is a union of independent clopen shells. Thus the archimedean "wavefunction vanishes at the Big Bang" has no canonical $p$-adic counterpart; the closest well-posed statements are the continuous-extension condition in Proposition 4.6(1) (which is not implied by the equation) and the spectral gap $\lambda_0>0$ of Theorem 4.3.

---

## 5. Comparison with archimedean strings/KK and relation to other directions

| Feature | Archimedean $\mathbb R^D$ | $p$-adic $\mathbb Q_p^D$ |
|---|---|---|
| Momentum | $\xi\in\mathbb R^D$, continuous $|\xi|$ | $\xi\in\mathbb Q_p^D$, $|\xi|_p\in\{0\}\cup\{p^n:n\in\mathbb Z\}$ |
| Kinetic symbol | $e^{-c|\xi|^2}\in(0,1]$ continuous | $\tau(\xi)=p^{-|\xi|_p^2/2}\in(0,1]$, countable values |
| Spectrum | $(0,1]$ (closure $[0,1]$) purely continuous | $\{0,1\}\cup\{p^{-p^{2n}/2}\}$: pure point; eigenvalues $p^{-p^{2n}/2}$ of infinite multiplicity accumulate at $0,1$ ($0,1$ not eigenvalues) |
| Kernel | Gaussian, superexponential decay | explicit ultrametric formula (2.3), power-law tail (2.7), strictly positive |
| Scaling | continuous dilations (parameter changes) | only units $\mathbb Z_p^\times$ stabilize $T$; discrete $p^{2m}$ orbit |
| Vacuum linearization | Gaussian smoothing; continuum | $L_1=T-pI$ negative definite; eigenvalues $p^{-p^{2n}/2}-p$ of infinite multiplicity accumulate at $1-p$ and $-p$; $m_{\rm T}^2=1-p$ is not attained |
| Nonlinearity | local differential/nonlocal | $T\phi=\phi^p$; nonnegative solutions are strictly positive everywhere, no compact lumps |
| WDW scale factor | $a>0$ half-line with boundary $a=0$ | $a\in\mathbb Q_p$; $0$ is not a boundary; confining $H_{\alpha,\beta}$ has discrete positive spectrum |

**Relation to the other swarm directions.** Direction d1 studies the compact $p$-adic circle $\mathbb Z_p$ (discrete KK tower, compact resolvent spectrum $p^{n\alpha}$ with multiplicities $\varphi(p^n)$). The present report studies noncompact $\mathbb Q_p^D$ and the bounded Volovich kinetic operator $T=p^{-\Delta_p/2}$: its spectrum is pure point with eigenvalues $\tau_n$ of infinite multiplicity accumulating at $0$ and $1$ (both non-eigenvalue accumulation points), its kernel is a strictly positive probability density, and the physics is the nonlinear tachyon equation, not a compact KK tower. Direction d2 concerns the archimedean prime-restricted zeta tower; d3 the Bruhat--Tits tree; d4/d5 the adelic additive/multiplicative products; d6 the $p$-adic Einstein equations and Berkovich reduction. The $p$-adic Wheeler--DeWitt operator $H_{\alpha,\beta}$ here is the quantum minisuperspace spectral problem, distinct from d6's classical $p$-adic Einstein/Berkovich analysis.

---

## 6. Proved / computed / open ledger

### Proved (self-contained in this report)
1. **Radial shell Fourier lemma** (Lemma 1.1) on $\mathbb Q_p^D$, including the vanishing of shells $n\ge v+2$.
2. **Spectral theorem for $T=p^{-\Delta_p/2}$** (Theorem 2.1): bounded positive, injective; pure point spectrum (2.2) with eigenvalues $\tau_n=p^{-p^{2n}/2}$ of infinite multiplicity (eigenspaces $\mathcal F^{-1}L^2(S_n)$) accumulating at $0$ and $1$; $0,1$ are not eigenvalues; no continuous/residual spectrum; $T$ is not compact.
3. **Exact kernel theorem** (Theorem 2.2): formula (2.3)--(2.4), $L^1\cap C_0$, $\int K_D=1$, $\widehat K_D=\tau$, strict positivity (2.5), monotonicity (2.6), tail asymptotic (2.7) with explicit $C_D$.
4. **Constant vacua** (Proposition 3.1) and energy density difference $(p-1)/(2(p+1))$.
5. **Structure of nonnegative bounded solutions** (Theorem 3.2): continuity, $0\le\phi\le1$, strict positivity everywhere for nonzero solutions, no compact support, no open zero set.
6. **Linearization/tachyon spectrum** (Theorem 3.4): negative definiteness at $c=\pm1$, inverse bound $(p-1)^{-1}$; pure point eigenvalues $\tau_n-p$ (infinite multiplicity) accumulating at $1-p$ and $-p$; $m_{\rm T}^2=1-p$ not attained; at $c=0$ eigenvalues $\tau_n$ accumulate at $0$ and $1$, no mass gap.
7. **Nonexistence of finite-mass nonnegative lumps** (Theorem 3.6): the only $L^1$ nonnegative solution is $0$; any nonconstant bounded nonnegative solution has infinite mass (Corollary 3.7).
8. **Dilation stabilizer** (Proposition 3.8): only units preserve $T$; discrete $p^{2m}$ scaling.
9. **Free $p$-adic WDW operator** (Theorem 4.1): $\sigma(D^\alpha)=\{0\}\cup\{p^{n\alpha}:n\in\mathbb Z\}$, pure point eigenvalues $p^{n\alpha}$ of infinite multiplicity accumulating at $0$ ($0$ not an eigenvalue); $\ker=0$ on $L^2$; distributional affine solution $D^2a=0$.
10. **Confining $p$-adic WDW operator** (Theorems 4.3, 4.4): compact resolvent, purely discrete spectrum $0<\lambda_0\le\lambda_1\le\cdots\to\infty$, simple strictly positive ground state.
11. **Obstructions** (Propositions 4.5, 4.6): no nonzero $L^2$ zero-energy WDW state; DeWitt condition is not a boundary condition in $\mathbb Q_p$ and does not ensure uniqueness.

### Certified / computed
- Interval arithmetic (`mpmath.iv`, 35 digits) with rigorous analytic tail bounds for $K_D(0)$, $K_D(x)$ at sample shells, positivity lower bounds, tail ratio (2.7), and the shell integral $\int K_D=1$; see `scripts/padic_string_certified.py` and `outputs/padic_string_certified.txt`.
- Independent high-precision checks of the shell Fourier transform by finite residue sums (`scripts/check_shells.py`) and of kernel values/integral/asymptotics (`scripts/check_kernel.py`, `scripts/check_integral.py`).
- Certified values: $K_1(0)=1.0875525534921950686\ldots$ ($p=2$), $C_1=1.1882523095313348161\ldots$ ($p=2$), $K_1(0)=0.7188116204119005211\ldots$ ($p=3$), $C_1=4.5634664298521479489\ldots$ ($p=3$); see table in §2.3.

### Open / not proved here
1. **Existence and classification of nonconstant bounded solutions of $T\phi=\phi^p$** ($p$-adic tachyon lumps). The physics literature contains formal solutions; we have not certified any. Theorem 3.2 and Theorem 3.6 give necessary conditions (strict positivity, $0\le\phi\le1$, no compact support, infinite mass).
2. **Renormalized action/energy** on infinite-volume $\mathbb Q_p^D$ (constant configurations have infinite volume); only density differences such as $V_{\rm eff}(1)-V_{\rm eff}(0)$ are defined.
3. **Rigorous worldsheet derivation** of Volovich's action: the $p$-adic string action is taken as the defining effective action; no path-integral construction over a $p$-adic worldsheet is attempted.
4. **Weyl law and multiplicity asymptotics** for $H_{\alpha,\beta}=D^\alpha+|a|_p^\beta$; only compactness/discreteness and the positivity of $\lambda_0$ are proved.
5. **Coupled $p$-adic gravity/gauge fields and $p$-adic Einstein--Hilbert reduction**; this lies in the direction d6.
6. **$p$-adic AdS/CFT or higher-rank buildings**; direction d3.

---

## 7. Reproducibility

All files are in `.ultramath/smxvenfuf/m1/`:

- `report.md` — this report.
- `scripts/check_shells.py` — direct finite-residue checks of the shell Fourier integrals in Lemma 1.1 (small $p,D$).
- `scripts/check_kernel.py`, `scripts/check_integral.py` — high-precision checks of (2.3)--(2.7) and $\int K_D=1$.
- `scripts/radial_test.py` — exploratory radial iteration/candidate tests (not used for any proof).
- `scripts/padic_string_certified.py` — certified interval arithmetic with analytic tail bounds.
- `outputs/padic_string_certified.txt` — saved output of the certified script.

Run:
```bash
python3 scripts/check_shells.py
python3 scripts/check_kernel.py
python3 scripts/check_integral.py
python3 scripts/padic_string_certified.py
```

---

## Appendix A. Auxiliary analytic estimates used in the certified script

For completeness, the certified script bounds infinite sums as follows.

- **Upper tail** $n\ge N+1$ in (2.4): with $t_n=p^{nD}F_n$,
  $$\frac{t_{n+1}}{t_n}=p^D p^{-p^{2n}(p^2-1)/2}\le \frac12\qquad(n\ge N\ \text{large}),$$
  so $\sum_{n\ge N+1}t_n\le t_{N+1}/(1-\frac12)$ more precisely $t_{N+1}/(1-R_N)$ with $R_N$ the displayed ratio.
- **Lower tail** $n\le -M-1$: write $a=(\log p)/2$ and expand $F_n=e^{-ap^{2n}}=\sum_{k=0}^{K}(-a)^k p^{2kn}/k!+R_{K,n}$ with $|R_{K,n}|\le \frac{a^{K+1}p^{2(K+1)n}}{(K+1)!}e^{ap^{2n}}$. Since $F_n\le e^{-ap^{2n}}$ and $p^{2n}\to0$, the geometric sums over $n\le-M-1$ converge and are bounded explicitly; this is what `iK0`/`iKx` implement.
- **Positivity lower bound** (2.5) gives a rational/interval lower bound $p^{vD}(F_v-F_{v+1})>0$ for every shell, independently of the summation.
