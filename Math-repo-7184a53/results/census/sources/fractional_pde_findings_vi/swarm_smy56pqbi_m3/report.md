# Uniform all-order small-time expansion of the spectral fractional heat kernel on the $d$-torus, including the diagonal layer and every point of the torus

**Member:** `m3` (swarm `smy56pqbi`), direction `d2`.
**Files of this directory:** `report.md` (this file), `sources.md`, `verify.py`, `verify_output.txt`.

---

## 0. Main results

Let $d\ge 1$ and let $\mathbb T^d=\mathbb R^d/(2\pi\mathbb Z)^d$. For $s>0$, $t>0$ and $z\in\mathbb R^d$, let
$$
K_{s,d}(t,z):=\frac1{(2\pi)^d}\sum_{m\in\mathbb Z^d}e^{-t|m|^{2s}}e^{im\cdot z},
\qquad |m|=\Big(\sum_{j=1}^d m_j^2\Big)^{1/2},
\tag{0.1}
$$
be the integral kernel of the spectral fractional heat semigroup $e^{-t(-\Delta_{\mathbb T^d})^s}$ on $\mathbb T^d$, normalised so that $\Delta_{\mathbb T^d}^s e^{im\cdot x}=|m|^{2s}e^{im\cdot x}$. It is $2\pi\mathbb Z^d$-periodic in $z$ and $K_{s,1}(t,z)$ is the kernel $k_s(t,z)$ of the accepted report `smy550zgn/m5`.

Throughout we set
$$
p:=2s>2,\qquad Q_d:=[-\pi,\pi]^d,
\qquad
\Phi_{p,d}(w):=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{-|\xi|^p}e^{-iw\cdot\xi}\,d\xi .
\tag{0.2}
$$
The function $\Phi_{p,d}$ is continuous, real, radial and even; at the origin
$$
\Phi_{p,d}(0)=\frac{\Gamma(d/p)}{p\,2^{d-1}\pi^{d/2}\Gamma(d/2)} .
\tag{0.3}
$$
For $k\ge1$ define the coefficient
$$
a_{p,k}^{(d)}
:=\frac{(-1)^{k+1}2^{kp}}{k!\,\pi^{d/2+1}}\,
\Gamma\!\left(\frac{kp+d}{2}\right)\Gamma\!\left(1+\frac{kp}{2}\right)
\sin\!\left(\frac{\pi kp}{2}\right).
\tag{0.4}
$$
Equivalently, with the homogeneous-distribution constant
$$
C_{d,a}:=\frac{2^{a+d}\pi^{d/2}\Gamma((a+d)/2)}{\Gamma(-a/2)}
\tag{0.5}
$$
(so that $C_{d,a}=0$ when $a$ is a nonnegative even integer), reflection in the Gamma function gives $a_{p,k}^{(d)}=(2\pi)^{-d}(-1)^k(k!)^{-1}C_{d,kp}$. In particular, for $d=1$ the coefficient (0.4) becomes
$$
a_{p,k}^{(1)}=a_{p,k}:=\frac{(-1)^{k+1}\Gamma(kp+1)}{\pi k!}\sin\!\left(\frac{\pi kp}{2}\right),
\tag{0.6}
$$
which is the coefficient of Lemma 2 of `smy550zgn/m5`.

For $z\in\mathbb R^d$ and $k\ge1$ put
$$
S_k^{(d)}(z):=\sum_{n\in\mathbb Z^d\setminus\{0\}}|2\pi n-z|^{-(kp+d)} .
\tag{0.7}
$$
Since $kp+d>d$, this series converges absolutely and uniformly for $z\in Q_d$ (indeed $|2\pi n-z|\ge\pi|n|$ on $Q_d$ for $n\ne0$), and
$$
\sup_{z\in Q_d}|S_k^{(d)}(z)|\le \pi^{-(kp+d)}Z_d(kp+d),
\qquad
Z_d(q):=\sum_{n\in\mathbb Z^d\setminus\{0\}}|n|^{-q}<\infty\quad(q>d).
\tag{0.8}
$$

### Theorem 1 (uniform all-order expansion on $\mathbb T^d$)

Let $d\ge1$, $s>1$ and $p=2s>2$. Then there is a finite constant $C_{\Phi}(p,N,d)$ depending only on $p,N,d$ (explicitly constructed in Lemma 2 below, in particular independent of $t$ and $z$) such that for every integer $N\ge1$, every $t\in(0,\pi^p]$ and every $z\in Q_d$,
$$
\boxed{\quad
\begin{aligned}
K_{s,d}(t,z)
&=t^{-d/p}\Phi_{p,d}\!\left(z\,t^{-1/p}\right)
+\sum_{k=1}^{N}a_{p,k}^{(d)}\,t^k\,S_k^{(d)}(z)+R_{N,d}(t,z),\\
|R_{N,d}(t,z)|
&\le C_{\Phi}(p,N,d)\,\pi^{-((N+1)p+d)}\,
Z_d\!\big((N+1)p+d\big)\,t^{N+1}.
\end{aligned}
\quad}
\tag{0.9}
$$
The bound is uniform in $z\in Q_d$; by periodicity it is uniform over the whole torus $\mathbb T^d$. The first term is the exact diagonal-layer profile (not expanded in $t$), and the series starts with the first power $t^1$.

### Corollary 1 (the circle $d=1$: uniformity as $z\to0$ and $z\to2\pi$)

For $d=1$, $s>1$, $p=2s$, $z\in[-\pi,\pi]$ and $t\in(0,\pi^p]$,
$$
\boxed{\quad
k_s(t,z)
=t^{-1/p}\Phi_{p,1}\!\left(z\,t^{-1/p}\right)
+\sum_{k=1}^{N}a_{p,k}\,t^k\,S_k(z)+O_{p,N}(t^{N+1}),
\quad}
\tag{0.10}
$$
with $O_{p,N}$ independent of $z\in[-\pi,\pi]$, where
$$
S_k(z):=\sum_{n\in\mathbb Z\setminus\{0\}}|2\pi n-z|^{-(2sk+1)}.
\tag{0.11}
$$
At $z=0$ this gives
$$
k_s(t,0)=\frac{\Gamma(1/(2s))}{2\pi s}\,t^{-1/(2s)}
+\sum_{k=1}^{N}B_k(s)\,t^k+O_{s,N}(t^{N+1}),
\tag{0.12}
$$
with $B_k(s)$ exactly as in (0.19) of `smy550zgn/m5`. At every fixed $z\in(0,2\pi)$ it implies the fixed-angle expansion of that report with the stronger error $O(t^{N+1})$ (after expanding the profile), while (0.10) remains valid uniformly up to $z=0$ and, by periodicity, up to $z=2\pi$.

### Corollary 2 (diagonal layer for $z$ varying with $t$)

Let $d\ge1$, $s>1$, $p=2s$, $z\in Q_d$ and $0<t\le\pi^p$. Then, with the constant of Theorem 1 for $N=1$,
$$
\boxed{\quad
t^{d/p}K_{s,d}(t,z)
=\Phi_{p,d}\!\left(z\,t^{-1/p}\right)
+a_{p,1}^{(d)}\,t^{\,1+d/p}\,S_1^{(d)}(z)+O_{p,d}\!\left(t^{\,2+d/p}\right),
\quad}
\tag{0.13}
$$
uniformly in $z\in Q_d$. Consequently, if $t_j\downarrow0$, $z_j\in\mathbb R^d$ and $\delta_j:=\operatorname{dist}(z_j,2\pi\mathbb Z^d)\downarrow0$, choose $z_j'\in Q_d$ with $K_{s,d}(t_j,z_j)=K_{s,d}(t_j,z_j')$ and put $\lambda_j:=|z_j'|t_j^{-1/p}$. If $\lambda_j\to\lambda\in[0,\infty)$, then
$$
\lim_{j\to\infty}t_j^{d/p}K_{s,d}(t_j,z_j)=\Phi_{p,d}(\lambda),
\tag{0.14}
$$
while if $\lambda_j\to\infty$ then the same scaled limit is $0$. At $\lambda=0$ the value is the right-hand side of (0.3).

### Proposition 1 (large-time behaviour, uniform in $z$)

For $s>1$, $d\ge1$, $t\ge1$ and all $z\in\mathbb R^d$,
$$
\boxed{\quad
K_{s,d}(t,z)
=\frac1{(2\pi)^d}\left(1+2e^{-t}\sum_{j=1}^d\cos z_j\right)+R^{\mathrm{LT}}(t,z),
\quad}
\tag{0.15}
$$
where
$$
|R^{\mathrm{LT}}(t,z)|\le
\frac{Z_d^{\mathrm{LT}}(s)}{(2\pi)^d}\,e^{-2^s t},
\qquad
Z_d^{\mathrm{LT}}(s):=\sum_{\substack{m\in\mathbb Z^d\\ |m|\ge\sqrt2}}
e^{-(|m|^{2s}-2^s)}<\infty .
\tag{0.16}
$$

All statements of Theorem 1, Corollaries 1--2 (new uniform and $d$-geometric parts) and Proposition 1 are proved below. The definitions, the Poisson method at $z=\pi$, the first and second coefficients, and the non-uniform fixed-angle and origin expansions for $s\in(1,2)$ are archived input from `smy550zgn/m5` (see Section 1 and `sources.md`); they are recovered as special cases but are not claimed as new.

---

## 1. Relation to the archived report and scope of the new statement

The accepted report `results/fractional_pde_findings_v/swarm_smy550zgn_m5/report.md` studies the case $d=1$, $1<s<2$. It proves:
* the antipodal full series $k_s(t,\pi)=\sum_{k=1}^N A_k(s)t^k+O(t^{N+\gamma_{N,s}})$;
* the fixed-angle series $k_s(t,z)=\sum_{k=1}^N\widetilde A_k(s,z)t^k+O_{z}(t^{N+\gamma_{N,s}})$ for each fixed $z\in(0,2\pi)$;
* the origin formula $k_s(t,0)=\Gamma(1/(2s))t^{-1/(2s)}/(2\pi s)+\sum_{k=1}^NB_k(s)t^k+O(t^{N+\gamma_{N,s}})$.

In its final "Not proved / not claimed" section that report explicitly lists: **uniformity as $z\to0$ or $z\to2\pi$**, **any expansion for $z$ varying with $t$**, **large-time behaviour**, and **any higher-dimensional torus extension**. The present report settles all four items in one uniform theorem:
1. Theorem 1 keeps the off-zero-lattice contribution exact as the profile $t^{-d/p}\Phi_{p,d}(zt^{-1/p})$ and expands only the nonzero lattice modes, so the remainder is uniform in $z$ and captures the transition $z\to0$ (and, by periodicity, $z\to2\pi$).
2. Corollary 2 treats $z=z(t)$ varying on the layer scale $t^{1/p}$, including $z$ comparable to $t^{1/p}$ and larger.
3. Proposition 1 gives the uniform large-time leading term with exponential error.
4. Theorem 1 works on $\mathbb T^d$ for every $d\ge1$.

The proof below also replaces the one-dimensional Fourier endpoint lemma of `smy550zgn/m5` by a $d$-dimensional expansion with the sharper remainder exponent $(N+1)p+d$ instead of $\lfloor Np+2\rfloor$; no archived proof is repeated.

---

## 2. Classical facts used

**(C1) Poisson summation in $\mathbb R^d$.** With $\widehat h(y)=(2\pi)^{-d}\int_{\mathbb R^d}h(\xi)e^{-iy\cdot\xi}d\xi$, if $h,\widehat h\in L^1(\mathbb R^d)$ then
$$
\sum_{m\in\mathbb Z^d}h(m)=(2\pi)^d\sum_{n\in\mathbb Z^d}\widehat h(2\pi n).
\tag{2.1}
$$
Unitary convention; references in `sources.md`.

**(C2) Fourier transform of a homogeneous function.** For $d\ge1$ and $a>0$, as a tempered distribution on $\mathbb R^d$,
$$
\mathcal F\big(|\xi|^a\big)(z)=\int_{\mathbb R^d}e^{-iz\cdot\xi}|\xi|^a\,d\xi
=C_{d,a}|z|^{-a-d},\qquad z\ne0,
\tag{2.2}
$$
with $C_{d,a}$ given by (0.5); for even integer $a$ the constant is $0$ and $\mathcal F(|\xi|^a)$ is supported at $z=0$. Indeed, for $0<a<2$ one has the subordination identity
$$
|\xi|^a=\frac1{\Gamma(-a/2)}\int_0^\infty\bigl(e^{-t|\xi|^2}-1\bigr)t^{-1-a/2}\,dt,
\tag{2.3}
$$
and $\int_{\mathbb R^d}e^{-t|\xi|^2}e^{-iz\cdot\xi}d\xi=(\pi/t)^{d/2}e^{-|z|^2/(4t)}$; substituting $s=|z|^2/(4t)$ gives (2.2). Analytic continuation in $a$ extends the identity to all $a>0$ away from even integers, and at $a=2m$ both sides vanish for $z\ne0$.

**(C3) Elementary Gaussian and Gamma facts.**
$$
\int_{\mathbb R^d}e^{-|\xi|^p}d\xi
=\frac{2\pi^{d/2}}{\Gamma(d/2)}\cdot\frac1p\Gamma(d/p),
\tag{2.4}
$$
whence (0.3), and $\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)$ gives the equivalence of the two formulas in (0.4)--(0.5). Riemann--Lebesgue holds for $\Phi_{p,d}$ because $e^{-|\xi|^p}\in L^1$, hence $\Phi_{p,d}(w)\to0$ as $|w|\to\infty$.

---

## 3. New $d$-dimensional Fourier expansion lemma

**Lemma 2 (all-order large-argument expansion of $\Phi_{p,d}$).** Let $d\ge1$, $p>2$ and $N\ge1$. There is a finite constant $C_{\Phi}(p,N,d)$, depending only on $p,N,d$ and a fixed smooth cutoff, such that for every $|z|\ge1$,
$$
\boxed{\quad
\Phi_{p,d}(z)=\sum_{k=1}^{N}a_{p,k}^{(d)}|z|^{-(kp+d)}+R_{N,d}(z),
\qquad
|R_{N,d}(z)|\le C_{\Phi}(p,N,d)\,|z|^{-((N+1)p+d)}.
\quad}
\tag{3.1}
$$
The constant is effective: it is a finite sum of sup-norms of derivatives of the fixed cutoffs in the proof, multiplied by elementary Gamma factors, and does not depend on $z$. In fact the proof gives the slightly stronger bound $|R|\le \widetilde C |z|^{-L}$ for every $L\ge1$ when the next homogeneous term is omitted, and (3.1) by keeping $L=(N+1)p+d$.

### Proof of Lemma 2

Choose an even radial cutoff $\varphi\in C_c^\infty(\mathbb R^d)$ with $0\le\varphi\le1$, $\varphi=1$ on $|\xi|\le1$, and $\operatorname{supp}\varphi\subset\{|\xi|\le2\}$. Write
$$
e^{-|\xi|^p}=\varphi(\xi)e^{-|\xi|^p}+(1-\varphi(\xi))e^{-|\xi|^p}.
\tag{3.2}
$$
The second summand is $C_c^\infty$ near the only singularity $\xi=0$ (because $1-\varphi$ vanishes to infinite order there) and is Schwartz at infinity; hence its Fourier transform is $O_L(|z|^{-L})$ for every $L\ge1$.

On $\operatorname{supp}\varphi$, the exponential series converges absolutely:
$$
\varphi(\xi)e^{-|\xi|^p}
=\varphi(\xi)\sum_{k=0}^{N}\frac{(-1)^k}{k!}|\xi|^{kp}
+\varphi(\xi)R_N(\xi),
\qquad
R_N(\xi):=\sum_{k=N+1}^\infty\frac{(-1)^k}{k!}|\xi|^{kp}.
\tag{3.3}
$$

**Step 1: homogeneous pieces.** For $a\ge p>2$ define
$$
J_a(z):=\int_{\mathbb R^d}\varphi(\xi)|\xi|^a e^{-iz\cdot\xi}\,d\xi .
\tag{3.4}
$$
Choose $\chi\in C_c^\infty(\mathbb R^d)$ with $\chi=1$ on a neighbourhood of $\operatorname{supp}\varphi$. Then
$$
\varphi|\xi|^a=\chi|\xi|^a-(\chi-\varphi)|\xi|^a.
$$
The function $(\chi-\varphi)|\xi|^a$ is $C_c^\infty$ and vanishes near $0$, hence is Schwartz and its Fourier transform is $O_L(|z|^{-L})$. Also $(1-\chi)|\xi|^a$ is smooth, vanishes near $0$, and for every integer $L>a+d$ all its classical derivatives of order $L$ are $O(|\xi|^{a-L})$, hence in $L^1(\mathbb R^d)$; distribution integration by parts gives
$\mathcal F[(1-\chi)|\xi|^a](z)=O_L(|z|^{-L})$ for $z\ne0$. Using (C2),
$$
J_a(z)=C_{d,a}|z|^{-a-d}+O_L(|z|^{-L})\qquad(|z|\ge1).
\tag{3.5}
$$
For each $k=1,\dots,N$, applying this with $a=kp$ and using (2.2) yields, after multiplication by $(2\pi)^{-d}(-1)^k/k!$, exactly the coefficient $a_{p,k}^{(d)}$ in (0.4). The $k=0$ term is $\int\varphi e^{-iz\xi}d\xi=O_L(|z|^{-L})$ because $\varphi\in C_c^\infty$.

**Step 2: the remainder $R_N$.** It remains to show
$$
\left|\int_{\mathbb R^d}\varphi(\xi)R_N(\xi)e^{-iz\cdot\xi}\,d\xi\right|
\le C_{p,N,d}\,|z|^{-A},
\qquad A:=(N+1)p+d,\quad |z|\ge1.
\tag{3.6}
$$
Near $|\xi|\le1$, (3.3) converges absolutely. Differentiating the series termwise for any multi-index $\alpha$ of order $\ell$ on an annulus $|\xi|\asymp\lambda\le1$ gives
$$
|\partial^\alpha R_N(\xi)|\le C_{\ell,p}\,|\xi|^{(N+1)p-\ell}\le C_{\ell,p}\lambda^{(N+1)p-\ell},
\tag{3.7}
$$
because for each $k\ge N+1$, $|\partial^\alpha |\xi|^{kp}|\le C_\ell(kp+1)^\ell|\xi|^{kp-\ell}$ and $|\xi|^{kp-\ell}\le|\xi|^{(N+1)p-\ell}$ for $|\xi|\le1$, and $\sum_{k\ge N+1}(kp+1)^\ell/k!<\infty$. Let $\eta\in C_c^\infty$ be $1$ on $|\xi|\le1/2$ and supported in $|\xi|\le1$. Then $(1-\eta)\varphi R_N$ is $C_c^\infty$ (its support lies at distance $\ge1/2$ from $0$), so its Fourier transform is $O_L(|z|^{-L})$ for every $L$ and is absorbed.

Take a standard dyadic partition $\sum_{j\in\mathbb Z}\psi(2^j\xi)=1$ on $\xi\ne0$ with $\psi\in C_c^\infty$ supported in $1/2\le|\xi|\le2$. On the support of $\eta$, only $j\ge0$ occur. Set $\lambda_j:=2^{-j}$ and
$$
I_j(z):=\int_{\mathbb R^d}\eta(\xi)\varphi(\xi)\psi(2^j\xi)R_N(\xi)e^{-iz\cdot\xi}\,d\xi .
$$
The support of the integrand has volume $\le C_d\lambda_j^d$. By (3.7) and the Leibniz rule, all derivatives of order $\ell$ of the product $\eta\varphi\psi(2^j\cdot)R_N$ are bounded by $C_{\ell,p,d}\lambda_j^{(N+1)p-\ell}$ on the support. Choosing a coordinate $q$ with $|z_q|\ge|z|/\sqrt d$ and integrating by parts $\ell$ times in $\xi_q$ gives
$$
|I_j(z)|\le C_{\ell,p,d}\,|z|^{-\ell}\lambda_j^{A-\ell},
\qquad\text{and trivially}\qquad
|I_j(z)|\le C_{p,d}\lambda_j^{A}.
\tag{3.8}
$$
Choose an integer $\ell>A$. Let $J:=\lfloor\log_2|z|\rfloor\ge0$. For $0\le j\le J$ we have $\lambda_j=2^{-j}\ge1/|z|$, so (3.8) yields
$$
|I_j(z)|\le C|z|^{-\ell}2^{j(\ell-A)},
\qquad
\sum_{j=0}^J|I_j(z)|\le C|z|^{-\ell}2^{J(\ell-A)}
\le C|z|^{-A}.
$$
For $j>J$ we have $\lambda_j<1/|z|$, and the trivial bound gives
$$
\sum_{j>J}|I_j(z)|\le C\sum_{j>J}2^{-jA}\le C'2^{-JA}\le C'|z|^{-A}.
$$
Combining both ranges proves (3.6). Together with (3.2)--(3.5), taking $L=A$ (or any larger integer) and absorbing every $O_L(|z|^{-L})$ term into the constant, this proves (3.1). $\square$

---

## 4. Proof of Theorem 1

Fix $d\ge1$, $s>1$, $p=2s>2$, $t>0$ and $z\in\mathbb R^d$. Let $f_t(\xi):=e^{-t|\xi|^p}$. Then
$$
\widehat f_t(y)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{-t|\xi|^p}e^{-iy\cdot\xi}\,d\xi
=t^{-d/p}\Phi_{p,d}\!\left(y\,t^{-1/p}\right).
\tag{4.1}
$$
Lemma 2 with $N=1$ gives $|\Phi_{p,d}(w)|\le C(1+|w|)^{-(p+d)}$; since $p+d>d$, $\Phi_{p,d}\in L^1(\mathbb R^d)$, so $\widehat f_t\in L^1$. Applying Poisson summation (2.1) to $h(\xi)=f_t(\xi)e^{iz\cdot\xi}$ yields $\widehat h(y)=\widehat f_t(y-z)$ and hence
$$
K_{s,d}(t,z)=\sum_{n\in\mathbb Z^d}\widehat f_t(2\pi n-z)
=t^{-d/p}\sum_{n\in\mathbb Z^d}\Phi_{p,d}\!\left((2\pi n-z)t^{-1/p}\right).
\tag{4.2}
$$
Separate the $n=0$ term. For $n\ne0$ and $z\in Q_d=[-\pi,\pi]^d$, for each coordinate $j$ one has
$|2\pi n_j-z_j|\ge\pi|n_j|$
(when $n_j=0$ this is trivial; when $n_j\ne0$, $|2\pi n_j-z_j|\ge2\pi|n_j|-|z_j|\ge\pi(2|n_j|-1)\ge\pi|n_j|$). Therefore
$$
|2\pi n-z|\ge\pi|n|\qquad(n\ne0,\ z\in Q_d).
\tag{4.3}
$$
For $0<t\le\pi^p$ we have $t^{-1/p}\ge1/\pi$, so
$$
w_n:=(2\pi n-z)t^{-1/p},\qquad |w_n|\ge|n|\ge1\qquad(n\ne0).
\tag{4.4}
$$
Applying Lemma 2 with $N$ to each $n\ne0$ gives
$$
\Phi_{p,d}(w_n)=\sum_{k=1}^{N}a_{p,k}^{(d)}|w_n|^{-(kp+d)}+R_n,
\qquad
|R_n|\le C_{\Phi}(p,N,d)|w_n|^{-((N+1)p+d)}.
\tag{4.5}
$$
Using $|w_n|^{-(kp+d)}=|2\pi n-z|^{-(kp+d)}t^{(kp+d)/p}$, multiplying by $t^{-d/p}$ gives
$t^{-d/p}|w_n|^{-(kp+d)}=t^k|2\pi n-z|^{-(kp+d)}$; summing over $n\ne0$ produces exactly $t^kS_k^{(d)}(z)$. The remainder satisfies, by (4.3)--(4.4),
$$
\begin{aligned}
t^{-d/p}\sum_{n\ne0}|R_n|
&\le C_{\Phi}(p,N,d)\,t^{-d/p}\sum_{n\ne0}\bigl(\pi|n|t^{-1/p}\bigr)^{-((N+1)p+d)}\\
&=C_{\Phi}(p,N,d)\,\pi^{-((N+1)p+d)}
t^{(N+1)p/p}\sum_{n\ne0}|n|^{-((N+1)p+d)}\\
&=C_{\Phi}(p,N,d)\,\pi^{-((N+1)p+d)}Z_d((N+1)p+d)\,t^{N+1}.
\end{aligned}
\tag{4.6}
$$
Here the lattice sum converges because $(N+1)p+d>d$. Together with (4.2), the $n=0$ profile and the displayed expansion, this proves (0.9). $\square$

---

## 5. Proofs of the corollaries and the large-time proposition

### 5.1 Corollary 1

Set $d=1$ in (0.9). With $p=2s$, $S_k^{(1)}(z)=\sum_{n\ne0}|2\pi n-z|^{-(kp+1)}=S_k(z)$, and $a_{p,k}^{(1)}=a_{p,k}$ by (0.6), which gives (0.10). Periodicity $k_s(t,z+2\pi)=k_s(t,z)$ covers $z\in[0,2\pi]$ with $z=2\pi$ identified with $z=0$.

At $z=0$,
$$
S_k(0)=\sum_{n\ne0}|2\pi n|^{-(2sk+1)}=2(2\pi)^{-(2sk+1)}\zeta(2sk+1),
$$
and the profile value is
$$
t^{-1/p}\Phi_{p,1}(0)=\frac{\Gamma(1/p)}{\pi p}t^{-1/p}=\frac{\Gamma(1/(2s))}{2\pi s}t^{-1/(2s)}
$$
by (0.3). Thus the $k$-th coefficient is $2a_{p,k}(2\pi)^{-(2sk+1)}\zeta(2sk+1)=B_k(s)$ as in (0.19) of `smy550zgn/m5`, proving (0.12). For fixed $z\in(0,2\pi)$, applying (3.1) to $\Phi_{p,1}(zt^{-1/p})$ in (0.10) adds the $n=0$ term $a_{p,k}|z|^{-(2sk+1)}$ to $S_k(z)$ and yields the fixed-angle coefficient $\widetilde A_k(s,z)$ of that report, with error $O(t^{N+1})$ instead of $O_z(t^{N+\gamma_{N,s}})$. Notice that (0.10) itself has a constant independent of $z$, which is the uniformity that was not claimed in `smy550zgn/m5`. $\square$

### 5.2 Corollary 2

Taking $N=1$ in (0.9) and multiplying by $t^{d/p}$ gives
$$
t^{d/p}K_{s,d}(t,z)
=\Phi_{p,d}(zt^{-1/p})
+a_{p,1}^{(d)}t^{1+d/p}S_1^{(d)}(z)
+O_{p,d}(t^{2+d/p}),
$$
because $t^{d/p}\cdot t^{2}=t^{2+d/p}$ and $S_1^{(d)}$ is uniformly bounded on $Q_d$ by (0.8). This is (0.13). For the scaling statement, choose $z'\in Q_d$ congruent to $z\bmod 2\pi\mathbb Z^d$; then $K(t,z)=K(t,z')$ and $|z'|=\delta$. If $\lambda_j\to\lambda<\infty$, continuity and radiality of $\Phi_{p,d}$ give $\Phi_{p,d}(z_j't_j^{-1/p})\to\Phi_{p,d}(\lambda)$; the remaining terms in (0.13) vanish as $t_j\to0$ (as $t_j^{1+d/p}\to0$). If $\lambda_j\to\infty$, Riemann--Lebesgue gives $\Phi_{p,d}(z_j't_j^{-1/p})\to0$, and the other terms also vanish, giving the asserted limit $0$. At $\lambda=0$, (0.3) gives the value. $\square$

### 5.3 Proposition 1

For $t\ge1$, all terms in (0.1) have $|e^{-t|m|^{2s}}e^{im\cdot z}|=e^{-t|m|^{2s}}$, and summing the modes with $|m|=1$ gives $2e^{-t}\sum_{j=1}^d\cos z_j$ (the $2d$ modes $\pm e_j$). All remaining modes have $|m|\ge\sqrt2$ and $|m|^{2s}\ge2^s$. Since $t\ge1$,
$$
t|m|^{2s}=2^st+t\bigl(|m|^{2s}-2^s\bigr)
\ge2^st+\bigl(|m|^{2s}-2^s\bigr),
$$
so
$$
\left|\sum_{|m|\ge\sqrt2}e^{-t|m|^{2s}}e^{im\cdot z}\right|
\le e^{-2^st}\sum_{|m|\ge\sqrt2}e^{-(|m|^{2s}-2^s)}
=e^{-2^st}Z_d^{\mathrm{LT}}(s).
$$
The sum defining $Z_d^{\mathrm{LT}}(s)$ converges because $|m|^{2s}$ grows faster than logarithmically and the lattice has polynomially many points in balls. Dividing by $(2\pi)^d$ proves (0.15)--(0.16). $\square$

---

## 6. Numerical verification

`verify.py` is deterministic: all grids, precisions, truncation cutoffs and tolerances are fixed in the script, and no randomness is used. Its saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`. It corroborates, but does not replace, the analytic proof. The checks are:

1. **Exact algebraic identities.** Using `sympy`, it checks for several rational $(d,p,k)$ that the two expressions for $a_{p,k}^{(d)}$ in (0.4)--(0.5) agree, that the $d=1$ reduction to (0.6) holds, and that $a_{p,k}^{(d)}=0$ when $kp$ is an even integer.
2. **One-dimensional uniform theorem.** For $s\in\{1.25,1.5,1.75\}$ and small $t$ ($10^{-2},10^{-3}$), it evaluates $k_s(t,z)$ by the absolutely convergent direct Fourier series with a certified integral tail bound, and compares it with the decomposition (0.10) for $N=1$ and $N=2$ at $z=0$, at interior points, at $z=\pi$, and on the shrinking layer $z=\lambda t^{1/p}$. It verifies that the residual divided by $t^{N+1}$ approaches the next coefficient $a_{p,N+1}S_{N+1}(z)$ with the predicted $O(t)$ error, uniformly in $z$.
3. **Profile and scaling limits.** It evaluates $\Phi_{p,1}$ and $\Phi_{p,2}$ by deterministic oscillatory quadrature (`mpmath.quadosc`), checks the value (0.3) at $0$, and verifies (0.13), including the $\lambda\to0$ and $\lambda\to\infty$ limits of (0.14).
4. **Two-dimensional torus.** For $d=2$, $s=1.25$, it checks (0.9) for $N=1$ at $t=10^{-2},10^{-3}$ and two points (including the origin), using vectorised lattice sums with truncation-stability checks and the direct two-dimensional Fourier sum. The residual divided by $t^2$ agrees with $a_{p,2}^{(2)}S_2^{(2)}(z)$ within the predicted $O(t)$ error.
5. **Origin coefficient comparison.** It checks that the $z=0$ coefficients in (0.12) coincide with the archived formula $B_k(s)$ of `smy550zgn/m5`, and that the leading singular coefficient is $\Gamma(1/(2s))/(2\pi s)$.
6. **Large-time bound.** For $d=1$ and $t\ge1$, it verifies (0.15) against the direct Fourier series and checks the exponential bound (0.16).

---

## 7. Scope, limitations, and what is not claimed

* **Proved here.** For every $d\ge1$ and $s>1$: the uniform all-order small-time expansion (0.9) on the full torus with the exact diagonal profile and uniform $O(t^{N+1})$ remainder; the circle corollary (0.10) uniformly up to $z=0,2\pi$ and the improved origin/fixed-angle errors; the layer scaling (0.13)--(0.14) for $z=z(t)$; and the uniform large-time formula (0.15) with exponential remainder.
* **Archived input.** The definition and operator normalisation, the Poisson representation at $z=\pi$, the first two antipodal coefficients, and the non-uniform fixed-angle/origin expansions for $s\in(1,2)$ come from `smy550zgn/m5` and earlier volumes. They are recovered as special cases but are not claimed as new. No archived theorem is re-proved here.
* **Not proved / not claimed.** The range $s\le1$ (i.e. $p\le2$) is not treated; at $s=1$ the cutoff expansion at $\xi=0$ fails (the flat Gaussian regime gives exponentially small antipodal values). We do not claim any expansion of the profile $\Phi_{p,d}$ valid uniformly as its argument varies over all scales beyond (0.13); we do not claim convergence of the formal series in $t$ (it is asymptotic only); no derivative/monotonicity statements in $t$ or $z$; no lower-dimensional/large-$z$ refined constants beyond those displayed; no literature-priority claim is made.
