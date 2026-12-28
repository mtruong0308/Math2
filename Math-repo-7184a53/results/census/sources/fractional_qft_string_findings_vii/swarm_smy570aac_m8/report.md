# Exact zeta values, eta invariants and determinants of the conformal fractional Laplacian on three-dimensional lens spaces

**Swarm `smy570aac`, member `m8`, direction `d2` (QFT7 follow-up).**

**Status.** This report proves one complete theorem package (Theorems 1–3 and Corollaries 3.1–3.2) for the conformal fractional Laplacian $P_s$ on all three-dimensional lens spaces $L(p,q)$ and all flat unitary character twists. The deterministic script `verify.py` (fixed-precision `mpmath` and exact rational/symbolic arithmetic, no randomness, no network) performs 62 checks and its saved output `verify_output.txt` ends in `ALL CHECKS PASSED`. Imported classical and archived inputs are separated in §7 and in `sources.md`. No literature-priority claim is made.

---

## 0. Definitions and summary of results

### 0.1 Lens spaces and twisted sectors

Let
$$
S^3=\{(z_1,z_2)\in\mathbb C^2:|z_1|^2+|z_2|^2=1\}\subset\mathbb C^2\cong\mathbb R^4
$$
with the round metric of sectional curvature $1$. Fix integers $p\ge2$ and $q$ with $\gcd(p,q)=1$, put $\omega=e^{2\pi i/p}$, and let $\gamma_{p,q}$ be the free isometric action
$$
\gamma_{p,q}(z_1,z_2)=(\omega z_1,\omega^q z_2).
$$
The lens space is $L(p,q)=S^3/\langle\gamma_{p,q}\rangle$; the action is free because $\gcd(p,q)=1$. For $r\in\mathbb Z/p\mathbb Z$ let $\chi_r:\langle\gamma_{p,q}\rangle\to U(1)$ be the character $\chi_r(\gamma_{p,q})=\omega^r$. It defines a flat unitary line bundle over $L(p,q)$ (equivalently, functions/sections equivariant with respect to $\chi_r$).

Let $\mathcal H_l$ be the complex vector space of spherical harmonics of degree $l\ge0$ on $S^3$. Classically $\dim\mathcal H_l=(l+1)^2$, $\mathcal H_l$ is the eigenspace of $-\Delta_{S^3}$ with eigenvalue $l(l+2)$, and under $\mathrm{Spin}(4)\cong SU(2)\times SU(2)$ it is the irreducible representation $V_{l/2}\otimes V_{l/2}$.

For $s>0$, let $P_s^{S^3}$ be the Branson–Graham–Zworski conformal fractional Laplacian. On $S^3$ it is the spectral multiplier
$$
P_s^{S^3}\big|_{\mathcal H_l}=\lambda_l(s),
\qquad
\lambda_l(s):=\frac{\Gamma(l+\frac32+s)}{\Gamma(l+\frac32-s)}.
\tag{0.1}
$$
Since it is a function of $-\Delta_{S^3}$, it commutes with every isometry of $S^3$, hence preserves the $\gamma_{p,q}$-equivariant subspaces of each character $\chi_r$ and descends to a self-adjoint operator $P_s^{(r)}$ on sections of the associated flat line bundle over $L(p,q)$. We denote its spectral zeta functions by
$$
\zeta_{p,q,r,s}(w):=\sum_{\substack{l\ge0\\ \lambda_l(s)\ne0}}D_l^{(r)}\;|\lambda_l(s)|^{-w},
\qquad
\eta_{p,q,r,s}(w):=\sum_{\substack{l\ge0\\ \lambda_l(s)\ne0}}D_l^{(r)}\;\operatorname{sgn}\lambda_l(s)\;|\lambda_l(s)|^{-w},
\tag{0.2}
$$
where $D_l^{(r)}$ is the multiplicity of $\omega^r$ in the action of $\gamma_{p,q}$ on $\mathcal H_l$; it is computed explicitly in Theorem 1. A prime denotes omission of the zero modes at critical orders.

### 0.2 Summary

1. **Exact spectrum on every twist (Theorem 1).** For all $p\ge2$, $\gcd(p,q)=1$, $r\in\mathbb Z/p$ and $l\ge0$,
   $$
   D_l^{(r)}
   =\frac1p\sum_{k=0}^{p-1}\omega^{-rk}\,
     U_l\!\Bigl(\frac{\pi k(1+q)}p\Bigr)
     U_l\!\Bigl(\frac{\pi k(1-q)}p\Bigr)
   =\#\Bigl\{(m,m')\in\mathcal W_l^2:\ (1+q)m+(1-q)m'\equiv r\pmod p\Bigr\},
   \tag{0.3}
   $$
   where $\mathcal W_l=\{-l/2,-l/2+1,\dots,l/2\}$ and $U_l(\theta)=\sin((l+1)\theta)/\sin\theta$ (with $U_l(0)=l+1$). Thus the spectrum of $P_s^{(r)}$ is $\{\lambda_l(s)$ with multiplicity $D_l^{(r)}\}_{l\ge0}$. For every $l$, $\sum_{r=0}^{p-1}D_l^{(r)}=(l+1)^2$.

2. **Quadratic quasi-polynomial weights and exact zeta value/eta invariant (Theorem 2 and Lemma 2.1).** Put $n=l+1$, $N=2p$, and $D_{r}(n):=D_{n-1}^{(r)}$. For each $j\in\{1,\dots,N\}$ and $m\ge0$,
   $$
   D_{r}(j+Nm)=a_{r,j}m^2+b_{r,j}m+c_{r,j},
   \tag{0.4}
   $$
   where $a_{r,j},b_{r,j},c_{r,j}\in\mathbb Q$ are determined by
   $$
   c_{r,j}=D_r(j),\quad
   a_{r,j}=\frac{D_r(j+2N)-2D_r(j+N)+D_r(j)}2,\quad
   b_{r,j}=D_r(j+N)-D_r(j)-a_{r,j}.
   \tag{0.5}
   $$
   For every noncritical $s>0$ (i.e. $s-\frac32\notin\mathbb Z_{\ge0}$), $\zeta_{p,q,r,s}(w)$ is regular at $w=0$, has a simple pole at $w=3/(2s)$ with residue $1/(2sp)$, and
   $$
   \boxed{\ \zeta_{p,q,r,s}(0)=0,\qquad
   \eta_{p,q,r,s}(0)=-2N_-(p,q,r;s)\ }
   \tag{0.6}
   $$
   where $N_-$ is the number of negative eigenvalues of $P_s^{(r)}$ counted with multiplicity. Explicitly, with $\alpha=s-\frac32$, if $\alpha\notin\mathbb Z_{\ge0}$ then $\lambda_l(s)<0$ exactly for
   $l=\lfloor\alpha\rfloor,\lfloor\alpha\rfloor-2,\dots\ge0$, so
   $$
   N_-(p,q,r;s)=\sum_{l=\lfloor\alpha\rfloor,\ \lfloor\alpha\rfloor-2,\dots\ge0}D_l^{(r)};
   \tag{0.7}
   $$
   at the critical order $s_0=\frac32+\mu$, $\mu\in\mathbb Z_{\ge0}$, one has $\lambda_l(s_0)=0$ for $0\le l\le\mu$ and $\lambda_l(s_0)>0$ for $l>\mu$, and the primed zeta function and eta invariant satisfy
   $$
   \zeta'_{p,q,r,s_0}(0)=\eta_{p,q,r,s_0}(0)=-N_0(p,q,r;\mu),
   \qquad
   N_0(p,q,r;\mu)=\sum_{l=0}^{\mu}D_l^{(r)}.
   \tag{0.8}
   $$

3. **Exact zeta determinants for all noncritical orders and all twists (Theorem 3).** Let
   $$
   c_k(s):=-\frac{2B_{2k+1}(\frac12+s)}{2k(2k+1)}\qquad(k\ge1),
   \tag{0.9}
   $$
   and define
   $$
   \tilde B_{r,j,2}:=a_{r,j},\qquad
   \tilde B_{r,j,1}:=b_{r,j}-\frac{2a_{r,j}j}{N},\qquad
   \tilde B_{r,j,0}:=c_{r,j}-\frac{b_{r,j}j}{N}+\frac{a_{r,j}j^2}{N^2}.
   \tag{0.10}
   $$
   Let $M\ge2$ be any integer, put
   $$
   \sigma_s^{(M)}(n):=\sum_{m=1}^{M-1}c_m(s)n^{-2m},\qquad
   \rho_s(n):=\log|\lambda_{n-1}(s)|-2s\log n-\sigma_s^{(M)}(n),
   \tag{0.11}
   $$
   and $P_{r,j}(m):=a_{r,j}m^2+b_{r,j}m+c_{r,j}$. Then for every noncritical $s>0$, every $r\in\mathbb Z/p$ and every $M\ge2$,
   $$
   \boxed{
   \begin{aligned}
   \log\det\nolimits_\zeta\bigl|P_s^{(r)}\bigr|
   ={}&-2s\sum_{j=1}^{N}\sum_{q=0}^{2}\tilde B_{r,j,q}\,
        \zeta_H'\!\Bigl(-q,\frac jN\Bigr)\\
   &+\sum_{m=1}^{M-1}c_m(s)\sum_{j=1}^{N}\sum_{q=0}^{2}
        \tilde B_{r,j,q}N^{-2m}\,
        \zeta_H^{\mathrm{FP}}\!\Bigl(2m-q,\frac jN\Bigr)\\
   &+\sum_{j=1}^{N}\sum_{\ell=0}^{\infty}P_{r,j}(\ell)\,
        \rho_s(j+N\ell),
   \end{aligned}}
   \tag{0.12}
   $$
   where $\zeta_H^{\mathrm{FP}}(1,a):=-\psi(a)$, and $\zeta_H^{\mathrm{FP}}=\zeta_H$ for all arguments other than $1$. The last series converges absolutely, like $\sum_\ell\ell^{2-2M}$, and its sum together with the finite sum is independent of $M\ge2$.

4. **Critical primed determinants (Corollary 3.1).** At $s_0=\frac32+\mu$, $\mu\in\mathbb Z_{\ge0}$, the same formula applies after deleting the finite set $l=0,\dots,\mu$; the precise shifted coefficients are given in Corollary 3.1.

5. **Calibration and exact checks.** At $p=1$ the formalism reduces to the archived $S^3$ determinant formula; it reproduces the archived values at $s=2$ and at the critical order $s=3/2$ to more than 30 digits. On $L(2,1)=\mathbb{RP}^3$ at $s=\frac12$ one gets the closed forms
   $$
   \log\det\nolimits_\zeta P_{1/2}^{(0)}
   =-\frac{3\zeta_R(3)}{4\pi^2},\qquad
   \log\det\nolimits_\zeta P_{1/2}^{(1)}
   =\frac{\zeta_R(3)}{\pi^2},
   \tag{0.13}
   $$
   whose sum is $\zeta_R(3)/(4\pi^2)=\log\det_\zeta P_{1/2}^{S^3}$. Explicit new values are collected in §5.

---

## 1. Exact spectrum on $L(p,q)$ and character twists

### 1.1 The character formula

On $S^3\subset\mathbb C^2$ the rotation $\gamma_{p,q}^k$ acts on the two complex coordinate planes with phases $e^{2\pi i k/p}$ and $e^{2\pi i qk/p}$. In $\mathrm{Spin}(4)\cong SU(2)\times SU(2)$ a rotation whose complex eigenvalues are $e^{\pm i\alpha}$ and $e^{\pm i\beta}$ is represented by angles
$$
a=\frac{\alpha+\beta}{2},\qquad b=\frac{\alpha-\beta}{2}
$$
in the two $SU(2)$ factors. Here $\alpha=2\pi k/p$, $\beta=2\pi qk/p$, so
$$
a_k=\frac{\pi k(1+q)}p,\qquad b_k=\frac{\pi k(1-q)}p.
\tag{1.1}
$$
Since $\mathcal H_l\cong V_{l/2}\otimes V_{l/2}$, the trace of $\gamma_{p,q}^k$ on $\mathcal H_l$ is
$$
\chi_l(k)=U_l(a_k)U_l(b_k),\qquad U_l(\theta)=\frac{\sin((l+1)\theta)}{\sin\theta}.
\tag{1.2}
$$
(At $\theta=m\pi\in\pi\mathbb Z$ the quotient is interpreted by continuity; since $U_l$ is the Chebyshev polynomial of the second kind, $U_l(m\pi)=(l+1)(-1)^{ml}$. Indeed $\lim_{\theta\to m\pi}\sin((l+1)\theta)/\sin\theta=(l+1)\cos((l+1)m\pi)/\cos(m\pi)=(l+1)(-1)^{ml}$. Here $l=n-1$.) The projector onto the $\omega^r$-eigenvalue sector is $p^{-1}\sum_{k=0}^{p-1}\omega^{-rk}\gamma_{p,q}^k$, which gives the first identity in (0.3).

For the second identity, in the weight basis of $V_{l/2}$ the weights are $m\in\mathcal W_l$, and the eigenvalue of $\gamma_{p,q}$ is $e^{2\pi i[(1+q)m+(1-q)m']/p}$. Hence the multiplicity of $\omega^r$ is exactly the number of pairs $(m,m')\in\mathcal W_l^2$ satisfying $(1+q)m+(1-q)m'\equiv r\pmod p$. This proves (0.3). Nonnegativity and integrality are manifest from the count; summing over $r$ gives the total dimension $(l+1)^2$. For $l=0$, $\mathcal W_0=\{0\}$, so $D_0^{(r)}=\delta_{r0}$.

### 1.2 Spectrum of $P_s^{(r)}$ and signs

Because $P_s^{S^3}$ has eigenvalue $\lambda_l(s)$ on $\mathcal H_l$ and commutes with $\gamma_{p,q}$, the eigenspace of $P_s^{(r)}$ with eigenvalue $\lambda_l(s)$ has dimension $D_l^{(r)}$. This proves the spectral statement in Theorem 1.

The sign statement is the archived sign lemma, included here for completeness. Put $\alpha=s-\frac32$, so
$$
\lambda_l(s)=\frac{\Gamma(l+3+\alpha)}{\Gamma(l-\alpha)}.
\tag{1.3}
$$
The numerator is positive for $l\ge0$. If $\mu:=\alpha\in\mathbb Z_{\ge0}$, the denominator has poles exactly for $l=0,\dots,\mu$, while for $l\ge\mu+1$ both Gamma arguments are positive; this gives the zero modes and positivity. If $\alpha\notin\mathbb Z_{\ge0}$ and $m=\lfloor\alpha\rfloor$, then for $l\ge m+1$ both arguments are positive; for $0\le l\le m$, write $l-\alpha=-(m-l+1)+(1-\{\alpha\})$ and use $\operatorname{sgn}\Gamma(-k+\theta)=(-1)^k$ for $k\ge1$, $0<\theta<1$ (proved from $\Gamma(-k+\theta+k)=\Gamma(-k+\theta)\prod_{j=0}^{k-1}(-k+\theta+j)$). This gives $\operatorname{sgn}\lambda_l(s)=(-1)^{m-l+1}$, hence negativity exactly when $m-l$ is even. This proves (0.6)–(0.8) once the zeta value $\zeta(0)=0$ is established in §3.

### 1.3 Quasi-polynomial structure

We now prove (0.4)–(0.5). Let $N=2p$, $n=l+1$, and write
$$
\theta_A:=\frac{2\pi A}{N}=\frac{\pi A}{p}.
$$
For the factor $U_l(\theta_A)=U_{n-1}(\theta_A)$ two cases occur.

* If $p\nmid A$, then $\sin\theta_A\ne0$ and $U_{n-1}(\theta_A)=\sin(n\theta_A)/\sin\theta_A$ is $N$-periodic in $n$ and antisymmetric under $n\mapsto N-n$:
  $$
  \sin((N-n)\theta_A)=\sin(2\pi A-n\theta_A)=-\sin(n\theta_A),\qquad U_{N-1}(\theta_A)=0.
  \tag{1.4}
  $$
* If $p\mid A$, then $\theta_A$ is a multiple of $\pi$ and
  $$
  U_{n-1}(\theta_A)=n\,\sigma_A(n),\qquad
  \sigma_A(n)=(-1)^{(n-1)(A/p)},
  \tag{1.5}
  $$
  where $\sigma_A$ is $N$-periodic and symmetric under $n\mapsto N-n$ because $N$ is even.

The sequence $D_r(n)=D_{n-1}^{(r)}$ is a fixed linear combination of products $U_{n-1}(\theta_{A_k})U_{n-1}(\theta_{B_k})$ with $A_k=k(1+q)$, $B_k=k(1-q)$. A product of two sequences of the form (1.4) is purely $N$-periodic; a product of one form (1.4) and one form (1.5) has the form $n\times$(periodic); a product of two of form (1.5) has the form $n^2\times$(periodic). Consequently, along each residue class $n\equiv j\pmod N$, $D_r(n)$ is a polynomial in $n$ (hence in $m=(n-j)/N$) of degree at most $2$. Evaluating at $m=0,1,2$ gives (0.5); its coefficients are rational because the values $D_r(n)$ are integers. This proves Theorem 2's quasi-polynomial assertion.

---

## 2. Vanishing finite sums and the regularization lemma

### 2.1 Vanishing of the two obstruction sums

For $j=1,\dots,N$ and $q=0,1,2$ define $\tilde B_{r,j,q}$ by (0.10). Two finite sums control $\zeta(0)$ and the logarithmic corrections in the determinant formula:
$$
\mathcal C_{p,q,r}:=\sum_{j=1}^{N}\sum_{q=0}^{2}\tilde B_{r,j,q}\,\zeta_H\!\Bigl(-q,\frac jN\Bigr),
\qquad
\mathcal S_{r}:=\sum_{j=1}^{N}\tilde B_{r,j,1}.
\tag{2.1}
$$

**Lemma 2.1 (parity cancellation).** For every $p\ge2$, $\gcd(p,q)=1$ and $r\in\mathbb Z/p$,
$$
\mathcal C_{p,q,r}=0,\qquad \mathcal S_r=0.
\tag{2.2}
$$

*Proof.* By linearity it suffices to consider a single character term
$s_k(n)=U_{n-1}(\theta_{A})U_{n-1}(\theta_B)$ with $A=k(1+q)$, $B=k(1-q)$, $n\ge1$. The functionals $\mathcal C,\mathcal S$ depend linearly on the quasi-polynomial coefficients (0.5), so it suffices to show they vanish for $s_k$ for every $k$.

There are three cases.

1. **Both factors nondegenerate.** Then $s_k(n)$ is $N$-periodic, symmetric under $n\mapsto N-n$, and $s_k(N)=0$. Its quasi-polynomial coefficients have $a_j=b_j=0$, $c_j=s_k(j)$. Hence
   $\mathcal C=\sum_{j=1}^N s_k(j)\zeta_H(0,j/N)=\sum_j s_k(j)(\frac12-\frac jN)$.
   Pair $j$ with $N-j$: $s_k(N-j)=s_k(j)$ while $(\frac12-\frac{N-j}{N})=-(\frac12-\frac jN)$; the fixed term $j=N$ has weight $-\frac12$ and $s_k(N)=0$, and $j=N/2$ has weight $0$. Thus $\mathcal C=0$. Also $\tilde B_{j,1}=0$ for all $j$, hence $\mathcal S=0$.

2. **Exactly one factor degenerate.** Say $U_{n-1}(\theta_A)=n\sigma_A(n)$ and $U_{n-1}(\theta_B)$ is nondegenerate. Then $s_k(n)=n\,t(n)$ with $t$ $N$-periodic, antisymmetric under $n\mapsto N-n$, and $t(N)=0$. Along $n=j+Nm$, $s_k(n)=(j+Nm)t(j)=Nt(j)m+jt(j)$, so $a_j=0$, $b_j=Nt(j)$, $c_j=jt(j)$. In the $x$-coordinate this is $Q_j(x)=t(j)x$, hence $\tilde B_{j,1}=N t(j)$ and only $q=1$ occurs. Therefore
   $$
   \mathcal C=N\sum_{j=1}^{N}t(j)\,\zeta_H(-1,j/N)
   =-\frac N2\sum_{j=1}^{N}t(j)B_2\!\Bigl(\frac jN\Bigr),
   $$
   which cancels in pairs $j\leftrightarrow N-j$ because $t(N-j)=-t(j)$ and $B_2$ is symmetric ($B_2(1-x)=B_2(x)$); the endpoint and midpoint terms vanish since $t(N)=0$ and $t(N/2)=0$. Furthermore $\mathcal S=\sum_j N t(j)=0$ by antisymmetry.

3. **Both factors degenerate.** Here $p\mid A$ and $p\mid B$, so $p\mid 2k$ with $1\le k\le p-1$; thus $p$ is even and $k=p/2$, and $\sigma(n)=(-1)^{n-1}$ (in particular its mean over a period $N=2p$ is zero). Hence $s_k(n)=n^2\sigma(n)$ with $\sigma$ $N$-periodic and symmetric under $n\mapsto N-n$. Along $n=j+Nm$ one has $a_j=N^2\sigma(j)$, $b_j=2Nj\sigma(j)$, $c_j=j^2\sigma(j)$, hence $Q_j(x)=\sigma(j)x^2$ and only $q=2$ occurs with $\tilde B_{j,2}=N^2\sigma(j)$. Thus
   $$
   \mathcal C=-\frac{N^2}{3}\sum_{j=1}^{N}\sigma(j)B_3\!\Bigl(\frac jN\Bigr)=0
   $$
   because $B_3(1-x)=-B_3(x)$, $\sigma(N-j)=\sigma(j)$, and $B_3(0)=B_3(1/2)=B_3(1)=0$. Also $\tilde B_{j,1}=0$, so $\mathcal S=0$.

This proves Lemma 2.1. $\square$

### 2.2 A regularization lemma

We need the following general summation lemma (a quadratic-weight, residue-class extension of the archived Stirling-subtraction lemma).

**Lemma 2.2.** Let $N\ge1$, $s>0$, and let $P_j(m)=a_jm^2+b_jm+c_j\in\mathbb R[m]$ for $j=1,\dots,N$. Let $\lambda_n\ne0$ ($n\ge1$) satisfy, for a fixed integer $M\ge2$,
$$
\log|\lambda_n|=2s\log n+\sum_{k=1}^{M-1}c_k n^{-2k}+O(n^{-2M})
\qquad(n\to\infty).
\tag{2.3}
$$
Put
$$
\rho(n):=\log|\lambda_n|-2s\log n-\sum_{k=1}^{M-1}c_k n^{-2k}
\tag{2.4}
$$
and define, initially for $\operatorname{Re}w$ large,
$$
Z(w):=\sum_{j=1}^{N}\sum_{m=0}^{\infty}P_j(m)\,|\lambda_{j+Nm}|^{-w}.
\tag{2.5}
$$
Define $\tilde B_{j,q}$ from $(P_j,N,j)$ by
$$
\tilde B_{j,2}=a_j,\quad
\tilde B_{j,1}=b_j-\frac{2a_jj}{N},\quad
\tilde B_{j,0}=c_j-\frac{b_jj}{N}+\frac{a_jj^2}{N^2}.
\tag{2.6}
$$
Then $Z$ has a meromorphic continuation to a neighbourhood of $w=0$, is regular at $0$ and satisfies
$$
Z(0)=\sum_{j=1}^{N}\sum_{q=0}^{2}\tilde B_{j,q}\zeta_H\!\Bigl(-q,\frac jN\Bigr)
-\frac{c_1}{2sN^2}\sum_{j=1}^{N}\tilde B_{j,1},
\tag{2.7}
$$
and
$$
\begin{aligned}
-Z'(0)={}&2s\sum_{j=1}^{N}\sum_{q=0}^{2}\tilde B_{j,q}
   \Bigl[(\log N)\zeta_H\!\Bigl(-q,\frac jN\Bigr)
         -\zeta_H'\!\Bigl(-q,\frac jN\Bigr)\Bigr]\\
&+\sum_{k=1}^{M-1}c_k\sum_{j=1}^{N}\sum_{q=0}^{2}
   \tilde B_{j,q}N^{-2k}\,
   \zeta_H^{\mathrm{FP}}\!\Bigl(2k-q,\frac jN\Bigr)\\
&-\frac{c_1}{N^2}(\log N)\sum_{j=1}^{N}\tilde B_{j,1}
+\sum_{j=1}^{N}\sum_{m=0}^{\infty}P_j(m)\rho(j+Nm).
\end{aligned}
\tag{2.8}
$$
The last series converges absolutely (like $\sum_m m^{2-2M}$).

*Proof.* For $x=j+Nm$ write $m=(x-j)/N$. Then
$P_j(m)=\sum_{q=0}^{2}B_{j,q}x^q$ with $B_{j,q}=\tilde B_{j,q}N^{-q}$, and for any $z$
$$
\sum_{m=0}^{\infty}P_j(m)(j+Nm)^{-z}
=\sum_{q=0}^{2}B_{j,q}\sum_{m=0}^{\infty}(j+Nm)^{q-z}
=\sum_{q=0}^{2}\tilde B_{j,q}N^{-z}\zeta_H\!\Bigl(z-q,\frac jN\Bigr).
\tag{2.9}
$$
Split
$$
Z(w)=\sum_{j,m}P_j(m)x^{-2sw}e^{-w\sigma(x)}
+\sum_{j,m}P_j(m)x^{-2sw}e^{-w\sigma(x)}\bigl(e^{-w\rho(x)}-1\bigr),
\tag{2.10}
$$
where $\sigma(x)=\sum_{k=1}^{M-1}c_kx^{-2k}$. Since $\rho(x)=O(x^{-2M})$, the second series defines a function holomorphic near $w=0$, vanishes at $0$, and its derivative at $0$ equals $-\sum_{j,m}P_j(m)\rho(j+Nm)$; this gives the last line of (2.8).

In the first series expand $e^{-w\sigma(x)}=1-w\sigma(x)+O(w^2\sigma(x)^2)$. Because $P_j(m)=O(m^2)$ and $\sigma(x)^2=O(x^{-4})$, the $O(w^2\sigma^2)$ part is holomorphic near $0$ and has zero value and derivative at $0$ (it is $O(w^2)\sum_m m^{-2}$). Thus only two pieces contribute to $Z(0)$ and $-Z'(0)$:
$$
S_0(w)=\sum_{j,q}\tilde B_{j,q}N^{-2sw}\zeta_H\!\Bigl(2sw-q,\frac jN\Bigr),
\tag{2.11}
$$
and
$$
S_1(w)=-w\sum_{k=1}^{M-1}c_k\sum_{j,q}\tilde B_{j,q}
N^{-2sw-2k}\zeta_H\!\Bigl(2sw+2k-q,\frac jN\Bigr).
\tag{2.12}
$$
For $S_0$:
$$
S_0(0)=\sum_{j,q}\tilde B_{j,q}\zeta_H(-q,j/N),
$$
and
$$
-S_0'(0)=2s\sum_{j,q}\tilde B_{j,q}
\Bigl[(\log N)\zeta_H(-q,j/N)-\zeta_H'(-q,j/N)\Bigr].
\tag{2.13}
$$
For $S_1$, the only term that can have a pole at $w=0$ is $(k,q)=(1,1)$ because $2k-q=1$ has the unique solution $k=1,q=1$ with $k\ge1$, $0\le q\le2$. Using
$\zeta_H(1+\varepsilon,a)=\varepsilon^{-1}-\psi(a)+O(\varepsilon)$ and $N^{-2sw-2}=N^{-2}(1-2sw\log N+O(w^2))$, one finds
$$
-wc_1\sum_j\tilde B_{j,1}N^{-2sw-2}\zeta_H(1+2sw,j/N)
=-\frac{c_1}{2sN^2}\sum_j\tilde B_{j,1}
+c_1\sum_j\tilde B_{j,1}N^{-2}w\bigl(\log N+\psi(j/N)\bigr)+O(w^2).
\tag{2.14}
$$
All other $(k,q)$ terms have regular Hurwitz factors at $w=0$, so their contribution to $S_1'(0)$ is $-c_k\sum\tilde B N^{-2k}\zeta_H(2k-q,j/N)$. Collecting these with (2.13) and using $\zeta_H^{\mathrm{FP}}(1,a)=-\psi(a)$ gives (2.7)–(2.8). Convergence follows from $P_j(m)=O(m^2)$ and $\rho(j+Nm)=O(m^{-2M})$, since $2M-2>1$ for $M\ge2$. $\square$

### 2.3 Proof of Theorem 3 and of the zeta/eta values

Specialize Lemma 2.2 to $|\lambda_n|=|\lambda_{n-1}(s)|$, $P_j(m)=a_{r,j}m^2+b_{r,j}m+c_{r,j}$, $N=2p$. The asymptotic (2.3) is the Stirling expansion
$$
\log\lambda_{n-1}(s)
=2s\log n+\sum_{k=1}^{M-1}c_k(s)n^{-2k}+O(n^{-2M}),
\tag{2.15}
$$
with $c_k(s)$ in (0.9), which is the archived Stirling formula applied with $x=n=l+1$, $u=\frac12+s$, $v=\frac12-s$ (the odd Bernoulli terms cancel because $B_m(1-t)=(-1)^mB_m(t)$).

By Lemma 2.1, $\mathcal C_{p,q,r}=0$ and $\mathcal S_r=0$; hence (2.7) gives $\zeta_{p,q,r,s}(0)=0$, and in (2.8) the terms carrying $\log N$ disappear. This gives (0.12). The pole at $w=3/(2s)$ comes from the $q=2$ part of $S_0(w)$:
$$
\sum_{j=1}^{N}\tilde B_{j,2}N^{-2sw}\zeta_H\!\Bigl(2sw-2,\frac jN\Bigr),
\qquad \tilde B_{j,2}=a_{r,j}.
\tag{2.16}
$$
At $w_0=3/(2s)$ the Hurwitz factor has residue $1/(2s)$, and $N^{-2sw_0}=N^{-3}$, so the residue is $N^{-3}(2s)^{-1}\sum_j a_{r,j}$. We claim $\sum_j a_{r,j}=N^3/p$ for every $r$. Indeed, in the quasi-polynomial decomposition of each character term $s_k(n)$ of §2.1, the quadratic coefficient in $n^2$ has zero average over the $N$ residues unless $k=0$: in cases 1–2 there is no quadratic term; in case 3 the quadratic coefficient is $\sigma(n)$ whose mean over a full period is zero. For $k=0$ one has $s_0(n)=n^2$, whose average quadratic coefficient is $1$. Since $D_r=(1/p)\sum_k\omega^{-rk}s_k$, the average quadratic coefficient of $D_r$ is $1/p$ for every $r$. On the residue class $n=j+Nm$, the coefficient $a_{r,j}$ is the coefficient of $m^2$, so the coefficient of $n^2$ on that residue is $a_{r,j}/N^2$. Averaging over the $N$ residues gives $\frac1N\sum_{j=1}^N a_{r,j}/N^2=1/p$, hence $\sum_{j=1}^N a_{r,j}=N^3/p$. (The check script verifies this identity in all tested cases.) Thus the residue at $w_0$ is
$N^{-3}(2s)^{-1}N^3/p=1/(2sp)$, as asserted. This proves Theorem 2 and Theorem 3.

For the eta invariant, at a noncritical order all eigenvalues are nonzero; splitting the definition into positive and negative eigenvalues gives
$$
\eta_{p,q,r,s}(0)=\zeta_{p,q,r,s}(0)-2\sum_{\lambda_l(s)<0}D_l^{(r)}
=0-2N_-(p,q,r;s),
\tag{2.17}
$$
which is (0.6)–(0.7). At $s_0=\frac32+\mu$, the zero modes are the finite set $l=0,\dots,\mu$; removing them from the spectral sum subtracts their count from the value at zero (equivalently, take the limit from noncritical $s\to s_0$). Since all nonzero eigenvalues at critical order are positive, the primed zeta and eta function coincide, and their value at $0$ is $-N_0$, proving (0.8). $\square$

---

## 3. Critical primed determinants

Fix a critical order $s_0=\frac32+\mu$, $\mu\in\mathbb Z_{\ge0}$. The omitted degrees are $\{0,\dots,\mu\}$, i.e. $n=l+1\le L-1$ with $L:=\mu+2$. For each residue $j\in\{1,\dots,N\}$ put
$$
m_j:=\max\Bigl(0,\Bigl\lceil\frac{L-j}{N}\Bigr\rceil\Bigr),\qquad
\ell_j:=j+Nm_j\ge L,
\tag{3.1}
$$
and shift the quadratic polynomial:
$$
\widehat P_j(m):=P_{r,j}(m+m_j)=A_jm^2+B_jm+C_j,
\tag{3.2}
$$
so that $A_j=a_{r,j}$, $B_j=b_{r,j}+2a_{r,j}m_j$, $C_j=a_{r,j}m_j^2+b_{r,j}m_j+c_{r,j}$ (suppressing $r$ in the left notation). Define
$$
\tilde B^{(L)}_{j,2}:=A_j,\quad
\tilde B^{(L)}_{j,1}:=B_j-\frac{2A_j\ell_j}{N},\quad
\tilde B^{(L)}_{j,0}:=C_j-\frac{B_j\ell_j}{N}+\frac{A_j\ell_j^2}{N^2}.
\tag{3.3}
$$
Then the same proof as Lemma 2.2, now with the residue class sums starting at $n=\ell_j$, yields the following.

**Corollary 3.1 (critical primed determinant).** Let $s_0=\frac32+\mu$, $L=\mu+2$, $M\ge2$ and $r\in\mathbb Z/p$. Then
$$
\boxed{
\begin{aligned}
\log\det\nolimits_\zeta'|P_{s_0}^{(r)}|
={}&2s_0\sum_{j=1}^{N}\sum_{q=0}^{2}\tilde B^{(L)}_{j,q}
 \Bigl[(\log N)\zeta_H\!\Bigl(-q,\frac{\ell_j}{N}\Bigr)
       -\zeta_H'\!\Bigl(-q,\frac{\ell_j}{N}\Bigr)\Bigr]\\
&+\sum_{k=1}^{M-1}c_k(s_0)\sum_{j=1}^{N}\sum_{q=0}^{2}
  \tilde B^{(L)}_{j,q}N^{-2k}\,
  \zeta_H^{\mathrm{FP}}\!\Bigl(2k-q,\frac{\ell_j}{N}\Bigr)\\
&-\frac{c_1(s_0)}{N^2}(\log N)\sum_{j=1}^{N}\tilde B^{(L)}_{j,1}
+\sum_{j=1}^{N}\sum_{m=0}^{\infty}\widehat P_j(m)\,\rho_{s_0}(\ell_j+Nm),
\end{aligned}}
\tag{3.4}
$$
where $\widehat P_j(m)=A_jm^2+B_jm+C_j$, $\rho_{s_0}$ is defined as in (0.11) (with the sum of $n^{-2k}$), and the last series converges absolutely. Its value at $w=0$ is
$$
\zeta'_{p,q,r,s_0}(0)
=\sum_{j=1}^{N}\sum_{q=0}^{2}\tilde B^{(L)}_{j,q}
\zeta_H\!\Bigl(-q,\frac{\ell_j}{N}\Bigr)
-\frac{c_1(s_0)}{2s_0N^2}\sum_{j=1}^{N}\tilde B^{(L)}_{j,1}
=-N_0(p,q,r;\mu).
\tag{3.5}
$$

*Proof.* The derivation of Lemma 2.2 applies verbatim after replacing the lower limit $m\ge0$ by $m\ge m_j$ and writing $m=m_j+m'$; the Hurwitz argument shifts from $j/N$ to $(j+Nm_j)/N=\ell_j/N$. The identity in (3.5) is the limit of the full (untruncated) $\zeta(0)=0$ decomposition minus the omitted finite modes, or equivalently the continuity argument of the archived proof; all nonzero eigenvalues at $s_0$ are positive, so this is also $\eta(0)$. $\square$

**Corollary 3.2 (twist-sum factorization).** For every noncritical $s>0$,
$$
\sum_{r=0}^{p-1}\log\det\nolimits_\zeta|P_s^{(r)}|
=\log\det\nolimits_\zeta|P_s^{S^3}|,
\tag{3.6}
$$
and similarly at critical orders for the primed determinants. Indeed, $\sum_rD_l^{(r)}=(l+1)^2$ for every $l$, so the sum of the spectra over all twists is exactly the sphere spectrum; at critical order the zero set $l=0,\dots,\mu$ is twist-independent. This identity is an exact check of every finite and remainder term in (0.12) and (3.4).

---

## 4. Low-order reductions and explicit closed forms

### 4.1 Calibration $p=1$: archived $S^3$ formula

Although the theorem is stated for $p\ge2$, the same residue-class formalism with $p=1$ ($N=2$) reduces to the archived $S^3$ formula (7.3) of `smy550znf_m8`. Indeed for $D(n)=n^2$ one checks $\mathcal C=\mathcal S=0$ and the $N=2$ formula reproduces
$$
\log\det\nolimits_\zeta|P_s^{S^3}|
=\frac{s\,\zeta_R(3)}{2\pi^2}-\frac{c_1(s)}2
+\sum_{l=0}^{\infty}(l+1)^2\Bigl[
\log\Bigl|\frac{\Gamma(l+\frac32+s)}{\Gamma(l+\frac32-s)}\Bigr|
-2s\log(l+1)-\frac{c_1(s)}{(l+1)^2}\Bigr].
\tag{4.1}
$$
At $s=2$ this gives $1.6415225802246834612023257\ldots$; at the critical order $s=3/2$ it gives the archived primed value $1.2360752570245799864841819\ldots$, in both cases to more than 30 digits in `verify.py`.

### 4.2 The case $L(2,1)=\mathbb{RP}^3$ at $s=\frac12$

At $s=\frac12$, $\lambda_l(\frac12)=l+1=n$ and all $c_k(\frac12)=0$, so $\rho=0$ and the determinant series terminates in the finite Hurwitz-derivative sum. For $p=2,q=1$ the multiplicities are
$$
D_{n-1}^{(0)}=\begin{cases}n^2,&n\ \text{odd},\\0,&n\ \text{even},\end{cases}
\qquad
D_{n-1}^{(1)}=\begin{cases}0,&n\ \text{odd},\\ n^2,&n\ \text{even},\end{cases}
\tag{4.2}
$$
since $\mathbb{RP}^3=S^3/\{\pm1\}$ and $-I$ acts by $(-1)^l$ on $\mathcal H_l$. Hence, for $\operatorname{Re}w>4$,
$$
\zeta_{2,1,0,1/2}(w)=\sum_{n\ \mathrm{odd}}n^{2-w}=(1-2^{2-w})\zeta_R(w-2),
\qquad
\zeta_{2,1,1,1/2}(w)=\sum_{n\ \mathrm{even}}n^{2-w}=2^{2-w}\zeta_R(w-2).
\tag{4.3}
$$
Using $\zeta_R(-2)=0$ and $\zeta_R'(-2)=-\zeta_R(3)/(4\pi^2)$ gives
$$
\log\det\nolimits_\zeta P_{1/2}^{(0)}
=-\zeta_{2,1,0,1/2}'(0)=-\frac{3\zeta_R(3)}{4\pi^2},
\qquad
\log\det\nolimits_\zeta P_{1/2}^{(1)}
=\frac{\zeta_R(3)}{\pi^2},
\tag{4.4}
$$
which is (0.13); their sum is $\zeta_R(3)/(4\pi^2)$, the archived $S^3$ value. This is an independent analytic check of (0.12).

More generally, at $s=\frac12$ the formula (0.12) gives an expression purely in terms of Hurwitz zeta derivatives at rational arguments $j/(2p)$ for every lens space and every twist; this is the $c_k=0$ specialization of Theorem 3.

---

## 5. Numerical values

The following values are computed by `verify.py` with `mpmath.mp.dps=60`, $M=8$, and the remainder cut at $n\le600$; the omitted tail is $O(600^{3-2M})=O(10^{-36})$ and all quoted digits are stable under increasing the cutoff. (They are corroborative only; the identities of Theorems 1–3 are proved analytically.)

Noncritical values of $\log\det_\zeta|P_s^{(r)}|$ on $L(p,q)$:
$$
\begin{array}{c|c|c|c|c}
(p,q)&r&s&\log\det_\zeta|P_s^{(r)}|&\eta(0) \\ \hline
(2,1)&0&\frac12&-0.09134537117517981234075459\ldots&0\\
(2,1)&1&\frac12& 0.12179382823357308312100612\ldots&0\\
(2,1)&0&1&-0.22775384925462056954641909\ldots&0\\
(2,1)&1&1& 0.35536795880701699073034982\ldots&0\\
(2,1)&0&2& 1.4038830981739792908779318\ldots&-2\\
(2,1)&1&2& 0.23763948205070417032439394\ldots&0\\
(3,1)&0&\frac12&-0.20522781246016925246900716\ldots&0\\
(3,1)&1&\frac12& 0.11783813475928126162462935\ldots&0\\
(3,1)&0&2& 0.63919108044102989802200104\ldots&-2\\
(3,1)&1&2& 0.50116574989182678159016234\ldots&0\\
(5,2)&0&\frac12&-0.37887976863600410384215682\ldots&0\\
(5,2)&0&2&-0.44163440405042882375594912\ldots&-2
\end{array}
\tag{5.1}
$$
(The values of $\eta(0)$ follow from Theorem 2; at $s=2$ only $l=0$ is negative and $D_0^{(r)}=\delta_{r0}$.)

At critical orders, for the primed absolute determinants:
$$
\begin{array}{c|c|c|c}
(p,q)&r&s_0&\log\det'_\zeta|P_{s_0}^{(r)}| \\ \hline
(2,1)&0&\frac32& 0.60382499058142121862745288\ldots\\
(2,1)&1&\frac32& 0.63225026644315876785672906\ldots\\
(3,1)&0&\frac32& 0.076566054239683753528433645\ldots\\
(3,1)&1&\frac32& 0.57975460139244811647787415\ldots\\
(2,1)&0&\frac52& 2.0951106818027331402196269\ldots\\
(2,1)&1&\frac52&-7.2574578550838768479153157\ldots
\end{array}
\tag{5.2}
$$
At $s_0=\frac32$, the entries for $p=2$ sum to $1.2360752570245799864841819\ldots$, and those for $p=3$ sum (including the repeated $r=2$) to the same archived $S^3$ value; at $s_0=\frac52$, the two $p=2$ entries sum to the corresponding $S^3$ primed value $-5.1623471732811437076956887\ldots$. These sum rules are checked in `verify.py`.

---

## 6. Deterministic verification

`verify.py` performs 62 printed checks, all passed:

* the character trace (1.2) equals the exact integer congruence count (0.3), and $\sum_rD_l^{(r)}=(l+1)^2$;
* exact rational quadratic quasi-polynomials (0.4)–(0.5) for $p=2,3,4,5$, all twists, many residues;
* the leading-coefficient identity $\sum_j a_{r,j}=N^3/p$;
* exact vanishing $\mathcal C=\mathcal S=0$ for all $p\le8$, all units $q$, all $r$;
* a synthetic exact test of Lemma 2.2 with $N=1$ and $N=2$ for $d(n)=n$, $\lambda_n=n^2-1/4$, confirming the $N^{-2}$ factor in the pole/log corrections against the closed binomial series;
* calibration against archived $S^3$ values at $s=2$, $s=1/2$ and critical $s=3/2$;
* the exact $\mathbb{RP}^3$ closed forms (4.4);
* the twist-sum identity (3.6) for $p=2,3,5$ at several noncritical and critical orders;
* $M$-independence ($M=7$ vs $M=8$);
* finite zero/negative mode counts and eta values (0.6)–(0.8);
* all numerical entries of Tables (5.1)–(5.2) against hard-coded 25-digit values.

No numerical step is used in the proofs; it is independent corroboration.

---

## 7. Scope, imported inputs, and what is not claimed

### 7.1 Imported classical inputs

* The spectrum and representation theory of spherical harmonics on $S^3$: decomposition $\mathcal H_l\cong V_{l/2}\otimes V_{l/2}$ of $\mathrm{Spin}(4)=SU(2)\times SU(2)$, characters $U_l$ of $SU(2)$, and the elementary lens-space multiplicity formula (equivalent to (0.3)); see e.g. the lens-space spectral literature listed in `sources.md`.
* The definition and spectrum (0.1) of the Branson–Graham–Zworski conformal fractional Laplacian $P_s$ on $S^3$, its isometry equivariance, and the Stokes/Stirling–Binet expansion of $\log\Gamma$.
* Standard properties of the Hurwitz zeta function: meromorphic continuation with one simple pole at $1$, expansion $\zeta_H(1+\varepsilon,a)=\varepsilon^{-1}-\psi(a)+O(\varepsilon)$, values at $0,-1,-2$ via Bernoulli polynomials, and the polygamma/Digamma function.
* The classical heat-kernel/zeta-determinant framework for positive elliptic pseudodifferential operators on closed manifolds (existence of meromorphic continuation, definition $\log\det_\zeta A=-\zeta_A'(0)$).

### 7.2 Archived inputs

* `results/fractional_qft_string_findings_v/swarm_smy53ro7n_m4/report.md`: definitions and spectral formula (0.1) for $P_s$ on round spheres, the $S^2$ determinant theorem, and the round-sphere $\zeta(0)$ formula; used as background and as a calibration for the $p=1$ limit.
* `results/fractional_qft_string_findings_vi/swarm_smy550znf_m8/report.md`: the supercritical spectrum/sign classification, eta-invariant formula, and the archived $S^3$ determinant formula (7.3), values at $s=2$ and at critical $s=3/2$; used as calibration and sign input.
* `results/fractional_qft_string_findings_vi/swarm_smy550znf_m7/report.md` and the archived $S^2$ monopole reports: context only; they identify lens spaces/non-flat geometries as the open QFT7 continuation. No formula for $S^2$ monopoles is used here.
* Archived lens-space reports in the same project (if any) are not used; all lens-space computations in this report are proved from the classical character formula and the trick of residue-class splitting.

### 7.3 New content proved here

* The exact twist-resolved spectrum (0.3) on every three-dimensional lens space $L(p,q)$ and the quadratic quasi-polynomial decomposition (0.4)–(0.5) with period $2p$.
* The exact value $\zeta_{p,q,r,s}(0)=0$ and pole residue $1/(2sp)$ for every noncritical $s>0$, all $p,q,r$ (Theorem 2 and Lemma 2.1).
* The exact eta invariant formulas (0.6)–(0.8), both noncritical and critical.
* The exact determinant formula (0.12) for every noncritical $s>0$, all $p,q,r$, and its critical primed version (3.4)–(3.5).
* The twist-sum factorization (3.6), the closed forms (0.13) for $\mathbb{RP}^3$ at $s=\frac12$, and the explicit numerical data (5.1)–(5.2).

### 7.4 What is not claimed

* No literature-priority claim: the classical Laplace spectrum on lens spaces and the character formula are well known; the new content is the $P_s$ zeta/determinant/eta package on twists.
* No twisted Dirac operators or spin structures on lens spaces; only the scalar conformal fractional Laplacian on flat unitary line-bundle twists is treated.
* No non-flat gauge fields, interacting matter, non-Abelian backgrounds, or higher-dimensional lens spaces.
* No non-round metrics or determinant variation with respect to a conformal factor; only the round quotient metric is used, and the descent of $P_s$ relies on isometry equivariance.
* No complete catalogue of all poles of $\zeta_{p,q,r,s}(w)$ in the left half-plane; only the leading pole at $w=3/(2s)$, regularity and value at $0$, and the determinant formula are asserted.
* No physical interpretation (unitarity, Lorentzian reflection positivity, partition functions) is claimed; this is an exact spectral-geometric theorem.

---

## Short references

Full details in `sources.md`.

[A1] Archived report `swarm_smy53ro7n_m4`, *Exact zeta values, determinants and Polyakov data for the conformal fractional Laplacian $P_s$ on round spheres*.

[A2] Archived report `swarm_smy550znf_m8`, *Supercritical spectrum, eta invariant and absolute zeta determinant of the conformal fractional Laplacian $P_s$ on round spheres*.

[A3] Archived report `swarm_smy550znf_m7`, *Exact fractional zeta functions, determinants and heat-trace data for the magnetic monopole Laplacian and twisted Dirac operator on $S^2$*.

[LMR] E. A. Lauret, R. J. Miatello, J. P. Rossetti, *Recent results on the spectra of lens spaces*, arXiv:1904.01146; and references therein (Ikeda–Yamamoto, Lauret–Miatello–Rossetti).

[BGZ] T. P. Branson, C. R. Graham, M. Zworski, *Exponentially accurate semiclassical spectral gaps and conformal fractional Laplacians* (background for $P_s$).

[DLMF] NIST Digital Library of Mathematical Functions, §§5, 25 (Gamma, Bernoulli polynomials, Hurwitz zeta).

[G] P. B. Gilkey, *Invariance Theory, the Heat Equation and the Atiyah–Singer Index Theorem*.
