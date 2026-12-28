# Fractional Källén–Lehmann ghosts on a mass window: exact Pontryagin index of truncated Hankel moment matrices and a sharp coupling threshold

**Member:** `m7` — **swarm:** `smy58rl4k` — **direction:** `d1`.

**Status.** Complete, self-contained proof of one narrow theorem (Theorem 1 and Corollary 1 below), with an exact rational benchmark (Proposition 2) and deterministic symbolic/numerical verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made; archived and classical inputs are separated from the new material in `sources.md`.

## 1. The fractional two-term spectral density and the main statement

The archived Lorentz-covariant fractional scalar has Källén–Lehmann weight
\[
\rho_\gamma(u)=\frac{\sin(\pi\gamma)}{\pi}\,u^{-\gamma},\qquad u>0,
\]
which is positive for $0<\gamma<1$ and negative (a ghost) for $1<\gamma<2$ (Part II of `results/fractional_qft_string_findings.tex`, Theorem `p2:thm:KL` and `p2:thm:ghost`). Here we consider the natural two-term model obtained by adding a healthy fractional term of order $\beta\in(0,1)$ and a ghost term of order $\alpha\in(1,2)$ on a compact mass-squared window above threshold.

Let
\[
0<\beta<1<\alpha<2,\qquad 0<a<b,\qquad c>0,
\]
and put
\[
\rho_c(u):=\frac{1}{\pi}\Bigl(\sin(\pi\beta)\,u^{-\beta}
      -c\,|\sin(\pi\alpha)|\,u^{-\alpha}\Bigr),\qquad u\in[a,b].
\tag{1.1}
\]
This is an integrable signed density on $[a,b]$. Define its moments and Hankel matrices
\[
\mu_k(c):=\int_a^b u^k\rho_c(u)\,du\quad(k\ge0),
\qquad
H_n(c):=\bigl(\mu_{j+k}(c)\bigr)_{0\le j,k\le n}\quad(n\ge0).
\tag{1.2}
\]
Writing
\[
I_k(\gamma):=\int_a^b u^{k-\gamma}\,du
=\frac{b^{k+1-\gamma}-a^{k+1-\gamma}}{k+1-\gamma}
\qquad(k\ge0,\ 0<\gamma<2),
\tag{1.3}
\]
(no denominator vanishes for the exponents $\gamma\in\{\alpha,\beta\}$ used here), we have
\[
H_n(c)=A_n-cB_n,
\]
where
\[
A_n:=\frac{\sin(\pi\beta)}{\pi}\bigl(I_{j+k}(\beta)\bigr)_{0\le j,k\le n},
\qquad
B_n:=\frac{|\sin(\pi\alpha)|}{\pi}\bigl(I_{j+k}(\alpha)\bigr)_{0\le j,k\le n}.
\tag{1.4}
\]
Both $A_n$ and $B_n$ are real symmetric positive definite: for $x\in\mathbb R^{n+1}$ with associated polynomial $p_x(u)=\sum_{j=0}^n x_j u^j$,
\[
x^{\mathsf T}A_nx=\frac{\sin(\pi\beta)}{\pi}\int_a^b u^{-\beta}p_x(u)^2\,du>0,
\qquad
x^{\mathsf T}B_nx=\frac{|\sin(\pi\alpha)|}{\pi}\int_a^b u^{-\alpha}p_x(u)^2\,du>0
\tag{1.5}
\]
for $x\ne0$.

Define the increasing fractional ratio, the critical coupling and the upper value
\[
w(u):=\frac{\sin(\pi\beta)}{|\sin(\pi\alpha)|}\,u^{\alpha-\beta},
\qquad
c_*:=w(a)=\frac{\sin(\pi\beta)}{|\sin(\pi\alpha)|}\,a^{\alpha-\beta},
\qquad
c_b:=w(b)=\frac{\sin(\pi\beta)}{|\sin(\pi\alpha)|}\,b^{\alpha-\beta}.
\tag{1.6}
\]
Since $\alpha-\beta>0$, $w$ is strictly increasing on $[a,b]$. The density factors as
\[
\rho_c(u)=\frac{|\sin(\pi\alpha)|}{\pi}\,u^{-\alpha}\bigl(w(u)-c\bigr).
\tag{1.7}
\]

For each $n\ge0$, let
\[
0<\lambda_0^{(n)}\le \lambda_1^{(n)}\le\cdots\le \lambda_n^{(n)}
\tag{1.8}
\]
be the generalized eigenvalues of the positive-definite pencil $A_nv=\lambda B_nv$ (roots of $\det(A_n-\lambda B_n)=0$, counted with multiplicity). For a symmetric $(n+1)\times(n+1)$ matrix $M$ let $\operatorname{In}(M)=(n_+,n_-,n_0)$ denote its inertia (numbers of positive, negative and zero eigenvalues). The number of negative squares of the Hermitian form $x\mapsto x^{\mathsf T}H_n(c)x$ is $n_-$.

**Theorem 1 (truncated fractional ghost moment problem).**

**(a) Exact inertia and Pontryagin index.** For every $n\ge0$ and every $c>0$,
\[
\operatorname{In}\bigl(H_n(c)\bigr)
 =\Bigl(n+1-\kappa_n(c)-m_n(c),\ \kappa_n(c),\ m_n(c)\Bigr),
\tag{1.9}
\]
where
\[
\kappa_n(c):=\#\bigl\{j\in\{0,\dots,n\}:\lambda_j^{(n)}<c\bigr\},
\qquad
m_n(c):=\#\bigl\{j\in\{0,\dots,n\}:\lambda_j^{(n)}=c\bigr\}.
\tag{1.10}
\]
Consequently $\kappa_n(c)$ is exactly the number of negative squares (the Pontryagin index) of the truncated moment functional
\[
L_c^{(n)}(pq):=\int_a^b p(u)q(u)\,\rho_c(u)\,du,\qquad p,q\in\mathcal P_n,
\tag{1.11}
\]
on the space $\mathcal P_n$ of real polynomials of degree at most $n$, after quotienting by its radical.

**(b) Endpoint bounds and convergence.** For every $n\ge0$,
\[
c_*<\lambda_0^{(n)}\le\lambda_n^{(n)}<c_b,
\tag{1.12}
\]
and, as $n\to\infty$,
\[
\lambda_0^{(n)}\searrow c_*,
\qquad
\lambda_n^{(n)}\nearrow c_b.
\tag{1.13}
\]

**(c) Sharp positivity threshold and divergence of the index.** The following are equivalent:
\[
\text{(i) }\kappa_n(c)=0\ \text{for every }n\ge0;
\qquad
\text{(ii) }\rho_c(u)\ge0\ \text{for every }u\in[a,b];
\qquad
\text{(iii) }c\le c_*.
\tag{1.14}
\]
If $c\le c_*$, the full quadratic form $Q_c(f):=\int_a^b f(u)^2\rho_c(u)\,du$ is positive definite on $C([a,b])$. If $c>c_*$, then for every integer $m\ge1$ there exists $N=N(c,m)$ such that
\[
\kappa_n(c)\ge m\qquad\text{for all }n\ge N;
\tag{1.15}
\]
in particular $\kappa_n(c)\to\infty$ as $n\to\infty$, and the full form $Q_c$ on $C([a,b])$ has infinite negative index. Thus no finite Pontryagin space $\Pi_\kappa$ can carry all monomials with Gram form $L_c$ when $c>c_*$.

**(d) Location of the sign change.** If $c>c_*$, set
\[
u_0(c):=\left(\frac{c\,|\sin(\pi\alpha)|}{\sin(\pi\beta)}\right)^{1/(\alpha-\beta)}.
\tag{1.16}
\]
Then $\rho_c(u)<0$ for $u\in[a,\min(u_0(c),b))$ (if $u_0(c)>a$) and $\rho_c(u)>0$ for $u\in(\max(a,u_0(c)),b]$. In particular, as $a\downarrow0$, $c_*(a)\downarrow0$: near the physical threshold every fixed ghost coupling produces a negative-density interval.

**(e) Hankel determinants and a sign rule.** For every $n\ge0$,
\[
\det H_n(c)=\det(B_n)\prod_{j=0}^n\bigl(\lambda_j^{(n)}-c\bigr).
\tag{1.17}
\]
Let $\Delta_0(c):=1$ and $\Delta_k(c):=\det(\mu_{i+j}(c))_{0\le i,j\le k-1}$ for $1\le k\le n+1$. If $\Delta_k(c)\ne0$ for $k=1,\dots,n+1$, then
\[
\kappa_n(c)=\#\bigl\{\text{sign changes in the sequence }(1,\Delta_1(c),\dots,\Delta_{n+1}(c))\bigr\}.
\tag{1.18}
\]
Finally, the signed measure $\rho_c(u)\,du$ on the compact interval $[a,b]$ is uniquely determined by the full moment sequence $\{\mu_k(c)\}_{k\ge0}$ (compact-interval determinacy).

**Corollary 1 (finite truncations cannot see the ghost threshold).** For every $n$ one has $c_*<\lambda_0^{(n)}$. Hence for every $c\in(c_*,\lambda_0^{(n)})$ the truncated Hankel matrix $H_n(c)$ is positive definite, although the density $\rho_c$ is negative on the interval $[a,\min(u_0(c),b))$. Thus positivity of any finite set of moment conditions holds strictly beyond the true density-positivity threshold $c_*$; the threshold is detected only in the limit $n\to\infty$ (or by the full form $Q_c$).

## 2. Proof of Theorem 1

### 2.1 Spectral interpretation of the density

For $z$ in the upper half-plane and a mass threshold $m^2>0$, the function $h_\gamma(z)=(m^2-z)^{-\gamma}$ with the principal branch has boundary value on the cut $s>m^2$ ($z=s+i0$)
\[
h_\gamma(s+i0)=(s-m^2)^{-\gamma}e^{i\pi\gamma},
\qquad
\frac1\pi\operatorname{Im}h_\gamma(s+i0)
 =\frac{\sin(\pi\gamma)}{\pi}(s-m^2)^{-\gamma}.
\tag{2.1}
\]
For $0<\gamma<1$ this is the positive Stieltjes/Källén–Lehmann density (and $h_\gamma(z)=\frac{\sin\pi\gamma}{\pi}\int_{m^2}^\infty (s-m^2)^{-\gamma}(s-z)^{-1}ds$ by the Beta integral), while for $1<\gamma<2$ it is the signed ghost density. With $u=s-m^2$, the boundary density of the two-term propagator
\[
G_{\alpha,\beta,c}(z):=(m^2-z)^{-\beta}+c\,(m^2-z)^{-\alpha}
\tag{2.2}
\]
is precisely $\rho_c(u)$ of (1.1). This identifies the moment functional (1.11) as the mass-window reduction of the two-term fractional scalar propagator with a positive-order term $\beta$ and a ghost term $\alpha$. The identity (2.1) is a direct boundary-value computation and the Beta integral is recalled in `sources.md`.

### 2.2 Inertia of the Hankel pencil

The matrices $A_n,B_n$ are positive definite by (1.5). Put
\[
C_n:=B_n^{-1/2}A_nB_n^{-1/2}.
\tag{2.3}
\]
Then $C_n$ is real symmetric and positive definite, its eigenvalues are $\lambda_0^{(n)},\dots,\lambda_n^{(n)}$, and
\[
H_n(c)=B_n^{1/2}\bigl(C_n-cI\bigr)B_n^{1/2}.
\tag{2.4}
\]
Since $B_n^{1/2}$ is invertible, Sylvester's law of inertia gives
\[
\operatorname{In}\bigl(H_n(c)\bigr)=\operatorname{In}\bigl(C_n-cI\bigr).
\tag{2.5}
\]
The eigenvalues of $C_n-cI$ are $\lambda_j^{(n)}-c$; hence their negative, zero and positive counts are exactly $\kappa_n(c)$, $m_n(c)$ and $n+1-\kappa_n(c)-m_n(c)$, proving (1.9). Taking determinants in (2.4) gives (1.17). The identification of $\kappa_n(c)$ as the number of negative squares of $L_c^{(n)}$ is the standard equality between the negative index of a finite-dimensional symmetric form and the maximal dimension of a subspace on which it is negative definite; on $\mathcal P_n$ the form is $x^{\mathsf T}H_n(c)y$ in the monomial basis. This proves (a) and the first part of (e).

### 2.3 Variational characterization and endpoint bounds

For a nonzero real polynomial $p\in\mathcal P_n$, using (1.4) and $w(u)u^{-\alpha}=\frac{\sin\pi\beta}{|\sin\pi\alpha|}u^{-\beta}$, we obtain
\[
R_n(p):=\frac{\int_a^b u^{-\beta}p(u)^2\,du}{\int_a^b u^{-\alpha}p(u)^2\,du}\cdot
\frac{\sin(\pi\beta)}{|\sin(\pi\alpha)|}
=\frac{\int_a^b w(u)\,u^{-\alpha}p(u)^2\,du}{\int_a^b u^{-\alpha}p(u)^2\,du}.
\tag{2.6}
\]
This is a weighted average of the continuous strictly increasing function $w$ with respect to the positive measure $u^{-\alpha}p(u)^2du$, which charges every nonempty open subinterval of $[a,b]$ positively (a nonzero polynomial has finitely many zeros). Therefore
\[
w(a)<R_n(p)<w(b)\qquad(0\ne p\in\mathcal P_n).
\tag{2.7}
\]
By the Rayleigh–Ritz (min–max) characterization of generalized eigenvalues,
\[
\lambda_0^{(n)}=\min_{0\ne p\in\mathcal P_n}R_n(p),
\qquad
\lambda_n^{(n)}=\max_{0\ne p\in\mathcal P_n}R_n(p),
\tag{2.8}
\]
so (2.7) gives (1.12): $c_*<\lambda_0^{(n)}\le\lambda_n^{(n)}<c_b$.

Because $\mathcal P_n\subset\mathcal P_{n+1}$, the minima are nonincreasing and the maxima are nondecreasing:
\[
\lambda_0^{(n+1)}\le\lambda_0^{(n)},\qquad
\lambda_{n+1}^{(n+1)}\ge\lambda_n^{(n)}.
\tag{2.9}
\]
To identify the limits, take the endpoint-concentrating polynomials
\[
p_n(u)=(b-u)^n,\qquad q_n(u)=(u-a)^n.
\tag{2.10}
\]
We claim
\[
\lim_{n\to\infty}R_n(p_n)=w(a),\qquad
\lim_{n\to\infty}R_n(q_n)=w(b).
\tag{2.11}
\]
For the first limit, write $g(u)=u^{-\alpha}$ and, given $\varepsilon>0$, choose $\delta\in(0,b-a)$ so small that $|w(u)-w(a)|<\varepsilon$ for $u\in[a,a+\delta]$. Let $M=\max_{[a,b]}|w-w(a)|$. On $[a,a+\delta/2]$ one has $p_n(u)\ge(b-a-\delta/2)^n$ and $g(u)\ge b^{-\alpha}$, so the denominator $D_n:=\int_a^b g\,p_n^2\,du$ satisfies
\[
D_n\ge \frac{\delta}{2}\,b^{-\alpha}\,(b-a-\delta/2)^{2n}.
\]
The contribution of $[a+\delta,b]$ to $\bigl|\int_a^b (w-w(a))g\,p_n^2\,du\bigr|$ is at most
\[
M\,a^{-\alpha}\int_{a+\delta}^b (b-u)^{2n}\,du
=\frac{M\,a^{-\alpha}(b-a-\delta)^{2n+1}}{2n+1},
\]
and the ratio of this quantity to $D_n$ tends to $0$ because $b-a-\delta<b-a-\delta/2$. On $[a,a+\delta]$ the contribution is bounded by $\varepsilon D_n$. Hence $\limsup_n|R_n(p_n)-w(a)|\le\varepsilon$; letting $\varepsilon\downarrow0$ proves the first limit. The second follows by the substitution $u\mapsto a+b-u$: $q_n(a+b-u)=(b-u)^n$ and $w$ becomes decreasing, so the same concentration argument gives $w(b)$.

From (2.8), (2.9) and (2.11),
\[
c_*<\lambda_0^{(n)}\le R_n(p_n)\longrightarrow c_*,
\qquad
c_b>\lambda_n^{(n)}\ge R_n(q_n)\longrightarrow c_b,
\]
which proves (1.13).

### 2.4 Sharp threshold and divergence of the Pontryagin index

By (1.7), $\rho_c(u)=\frac{|\sin\pi\alpha|}{\pi}u^{-\alpha}(w(u)-c)$. Since $w$ is strictly increasing with $w(a)=c_*$ and $w(b)=c_b$:
- If $c\le c_*$, then $w(u)\ge c$ on $[a,b]$ (strict on $(a,b]$ when $c=c_*$). For any nonzero $f\in C([a,b])$, $f^2>0$ on a set of positive measure, and $\rho_c\ge0$ is positive on an open subinterval of $(a,b]$; hence $Q_c(f)=\int f^2\rho_c>0$. In particular $H_n(c)$ is positive definite for every $n$, so $\kappa_n(c)=0$ for all $n$.
- If $c>c_*$, then $w(u)<c$ on $[a,a+\delta_0)$ for some $\delta_0>0$ (or on all of $[a,b)$ if $c\ge c_b$). Hence $\rho_c<0$ on that interval of positive length. We now show that this creates arbitrarily many negative squares.

**Localized-bump lemma.** Let $w\in C[a,b]$ be strictly increasing and let $d\mu(u)=u^{-\alpha}du$. For every integer $m\ge1$ and every $\eta>0$ there exist $N$ and an $m$-dimensional subspace $V\subset\mathcal P_N$ such that
\[
R_n(p)\le w(a)+\eta\qquad\text{for every }0\ne p\in V,\ n\ge N.
\tag{2.12}
\]
*Proof.* Choose $\delta>0$ with $w(u)<w(a)+\eta/2$ on $[a,a+\delta]$, and choose $m$ pairwise disjoint subintervals $J_1,\dots,J_m\subset[a,a+\delta]$ of positive length. Let $f_j=\mathbf 1_{J_j}$. The measure $\mu$ has a density bounded above and below by positive constants on $[a,b]$, so polynomials are dense in $L^2(\mu)$; hence for any $\varrho>0$ there is $N$ and polynomials $p_j\in\mathcal P_N$ with
\[
\|p_j-f_j\|_{L^2(\mu)}\le \varrho\|f_j\|_{L^2(\mu)}.
\]
For any coefficients $c_1,\dots,c_m$, put $f=\sum c_jf_j$ and $p=\sum c_jp_j$. Since the $J_j$ are disjoint, $\|f\|_{L^2(\mu)}^2=\sum c_j^2\|f_j\|_{L^2(\mu)}^2$, and by the Cauchy–Schwarz inequality
\[
\|p-f\|_{L^2(\mu)}\le \varrho\sum |c_j|\|f_j\|_{L^2(\mu)}
\le \varrho\sqrt m\,\|f\|_{L^2(\mu)}.
\]
In particular the $p_j$ are linearly independent for $\varrho\sqrt m<1$, so $V=\operatorname{span}\{p_1,\dots,p_m\}$ has dimension $m$. Since $f$ is supported in $[a,a+\delta]$, for $\eta$ small,
\[
\int_a^b w|p|^2\,d\mu
\le\Bigl(w(a)+\frac{\eta}{2}\Bigr)\int_{[a,a+\delta]}|p|^2\,d\mu
   +w(b)\int_{[a,b]\setminus[a,a+\delta]}|p|^2\,d\mu
\le\Bigl(w(a)+\frac{\eta}{2}\Bigr)\|p\|_{L^2(\mu)}^2
   +\bigl(w(b)-w(a)\bigr)\|p-f\|_{L^2(\mu)}^2 .
\]
Dividing by $\|p\|_{L^2(\mu)}^2$ and using $\|p\|_{L^2(\mu)}\ge(1-\varrho\sqrt m)\|f\|_{L^2(\mu)}$ gives
\[
R(p)\le w(a)+\frac{\eta}{2}
+\frac{\bigl(w(b)-w(a)\bigr)\varrho^2m}{(1-\varrho\sqrt m)^2}
\le w(a)+\eta
\]
after choosing $\varrho$ small enough. This proves the lemma. $\square$

Now fix $c>w(a)$ and $m\ge1$, and apply the lemma with $\eta=c-w(a)>0$. For every nonzero $p\in V$,
\[
\int_a^b (w(u)-c)\,u^{-\alpha}p(u)^2\,du
=\bigl(R_n(p)-c\bigr)\int_a^b u^{-\alpha}p(u)^2\,du<0.
\]
Since $H_N(c)$ represents this quadratic form on $\mathcal P_N$ up to the positive factor $|\sin(\pi\alpha)|/\pi$ (see (1.4) and (1.7)), the Hermitian form $x\mapsto x^{\mathsf T}H_N(c)x$ is negative definite on the $m$-dimensional subspace of coefficient vectors of $V$. By Sylvester's law of inertia, $\kappa_N(c)\ge m$. For $n\ge N$ the same subspace lies in $\mathcal P_n$, so $\kappa_n(c)\ge m$ as well. This proves (1.15); letting $m\to\infty$ shows that the full form $Q_c$ has infinite negative index. The equivalence (1.14) is now immediate from the sign of $w(u)-c$: if $c>c_*$, then $\rho_c<0$ on a nonempty interval and the argument above gives $\kappa_N(c)\ge1$ for some $N$; if $c\le c_*$, $\kappa_n(c)=0$ for all $n$ as shown.

### 2.5 Sign-change location and determinacy

The formula (1.16) is the unique solution of $w(u_0)=c$; since $w$ is strictly increasing, $w(u)<c$ for $u<u_0$ and $w(u)>c$ for $u>u_0$, which gives (d). As $a\downarrow0$, $c_*(a)=\frac{\sin\pi\beta}{|\sin\pi\alpha|}a^{\alpha-\beta}\to0$ because $\alpha-\beta>0$.

The density $\rho_c$ is integrable on $[a,b]$ (the exponents $\alpha,\beta$ are both $<2$ and $a>0$), so $\rho_c\,du$ is a finite signed Borel measure on the compact interval. If two finite signed measures on $[a,b]$ have the same moments, their difference is annihilated by every polynomial; by Weierstrass approximation it is annihilated by every continuous function, hence is the zero measure. This proves determinacy.

### 2.6 The leading-minor sign rule

Let $\Delta_k(c)$ be the leading principal minors of $H_n(c)$ ($\Delta_0=1$, $\Delta_k$ the determinant of the upper-left $k\times k$ block). If all $\Delta_k(c)\ne0$ ($1\le k\le n+1$), symmetric Gaussian elimination by congruence reduces $H_n(c)$ to the diagonal matrix with entries
\[
\frac{\Delta_k(c)}{\Delta_{k-1}(c)},\qquad k=1,\dots,n+1.
\]
The number of negative diagonal entries equals the number of sign changes in $(1,\Delta_1(c),\dots,\Delta_{n+1}(c))$, and congruence preserves inertia (Sylvester). This proves (1.18).

## 3. Exact rational benchmark (Proposition 2)

**Proposition 2 (exact rational benchmark).** Take
\[
\alpha=\frac32,\qquad \beta=\frac12,\qquad a=1,\qquad b=4.
\tag{3.1}
\]
Then $\sin(\pi\beta)=1$, $|\sin(\pi\alpha)|=1$, $\alpha-\beta=1$, and
\[
\rho_c(u)=\frac{1}{\pi}u^{-3/2}(u-c),
\qquad
c_*=1,\qquad c_b=4.
\tag{3.2}
\]
The moments are
\[
\mu_k(c)=\frac1\pi\left[\frac{2(2^{2k+1}-1)}{2k+1}
-c\,\frac{2(2^{2k-1}-1)}{2k-1}\right],\qquad k\ge0.
\tag{3.3}
\]
For $n=0$, $H_0(c)=\frac1\pi(2-c)$ and $\lambda_0^{(0)}=2$. For $n=1$,
\[
H_1(c)=\frac1\pi
\begin{pmatrix}
2-c & \frac{14}{3}-2c\\[2mm]
\frac{14}{3}-2c & \frac{62}{5}-\frac{14}{3}c
\end{pmatrix},
\qquad
\det H_1(c)=\frac{2}{45\pi^2}\bigl(15c^2-69c+68\bigr),
\tag{3.4}
\]
whose generalized eigenvalues are
\[
\lambda_0^{(1)}=\frac{69-\sqrt{681}}{30}\approx1.43013410995334,
\qquad
\lambda_1^{(1)}=\frac{69+\sqrt{681}}{30}\approx3.16986589004666.
\tag{3.5}
\]
Both lie strictly between $c_*=1$ and $c_b=4$. At $c=\frac32$,
\[
H_1\!\left(\frac32\right)=\frac1\pi
\begin{pmatrix}\frac12 & \frac53\\[1mm] \frac53 & \frac{27}{5}\end{pmatrix},
\qquad
\det H_1\!\left(\frac32\right)=-\frac{7}{90\pi^2}<0,
\]
and the trace is positive, so the inertia is $(1,1,0)$ and $\kappa_1(\frac32)=1$. This is already an explicit case with $c>c_*=1$ where the ghost tail is detected by the degree-one moment matrix. The first few endpoint eigenvalues, obtained from the generalized eigenvalues of $(A_n,B_n)$, are:

\[
\begin{array}{c|cc}
n & \lambda_0^{(n)} & \lambda_n^{(n)}\\ \hline
0 & 2 & 2\\
1 & \dfrac{69-\sqrt{681}}{30}\approx1.430134 & \dfrac{69+\sqrt{681}}{30}\approx3.169866\\
2 & 1.2440774398\ldots & 3.5836446230\ldots\\
3 & 1.1582647462\ldots & 3.7541447512\ldots\\
4 & 1.1111964652\ldots & 3.8386263258\ldots
\end{array}
\tag{3.6}
\]
The left column decreases strictly toward $c_*=1$ and the right column increases strictly toward $c_b=4$, as predicted by (1.13). All entries were checked symbolically/rational-arithmetically for $n\le4$ and at high precision in `verify.py`.

For instance, at $c=0.8<1$, $H_1$ and $H_2$ are positive definite (no negative squares); at $c=1.5$, the leading-minor sequence for $n=1$ is $(1,\Delta_1,\Delta_2)=(1,+,\,-)$ with one sign change, while for $n=2$ the three generalized eigenvalues (approximately $1.2441,2.2862,3.5836$) give $\kappa_2(1.5)=1$; at $c=3$, $\kappa_2(3)=2$; at $c=4$, $\kappa_2(4)=3$. These values are all checked in `verify.py`.

## 4. Scope, limitations, and relation to archived work

- **Archived inputs used.** The exact Källén–Lehmann weight $\rho_\gamma(u)=\sin(\pi\gamma)u^{-\gamma}/\pi$ and its sign dichotomy (positive for $0<\gamma<1$, ghost for $1<\gamma<2$) are taken from Part II of `results/fractional_qft_string_findings.tex` (Theorems `p2:thm:KL` and `p2:thm:ghost`). They are quoted, not reproved. The archived compact-interval moment determinacy and Jacobi reconstruction results (`results/fractional_operator_spectral_theory_findings.tex`, Part VI, Theorems 4 and 8) are classical background for the positive-measure case; the present signed Hankel-pencil theorem is not contained there. The open problem on quantum positivity/ghosts in `results/relativistic_mechanics_findings.tex` (Open item 4) and the split-kinetic-term remark in Part II of `fractional_qft_string_findings.tex` motivate the two-term model. No archived statement is re-proved, and no archived file was modified.
- **What is new here.** The two-term fractional density (1.1), the critical coupling $c_*$ in (1.6), the Hankel-pencil inertia formula (1.9)–(1.10), the monotone endpoint limits (1.13), the divergence theorem (1.15) (infinite Pontryagin index of the continuum form), the finite-truncation invisibility statement (Corollary 1), and the exact rational benchmark (3.1)–(3.6). No literature-priority claim is made.
- **Limitations.** (i) We treat a two-term model and a compact mass-squared window $[a,b]$ with $a>0$; the region $u\downarrow0$ near the threshold is excluded from the window (and is precisely where the ghost term dominates). We do not construct a global Krein space or a Wightman field for the full two-term continuum. (ii) The Pontryagin index computed is that of the truncated moment functional on polynomials of degree at most $n$ (equivalently, the inertia of the Hankel matrix); we do not prove a spectral theorem for a differential/fractional operator realization, nor a Krein–Langer canonical model for this density. (iii) We do not address reflection positivity in Euclidean signature, interactions, renormalization, or four-dimensional QFT. (iv) We do not claim that the two-term completion is unique or physically selected. (v) The endpoint cases $\alpha=1$, $\beta=0$ and the degenerate case $a=b$ are excluded.

## 5. Files and verification

- `report.md` — this file: statement, proof, scope, relation to archived work.
- `sources.md` — separation of archived and classical inputs from new material.
- `verify.py` — deterministic verification: exact SymPy checks for the rational benchmark (including rational leading minors, determinant factorizations and inertias), high-precision mpmath checks for generic parameters, monotonicity and convergence of $\lambda_0^{(n)},\lambda_n^{(n)}$, the inertia count $\kappa_n(c)$ and its growth with $n$, and the leading-minor sign rule.
- `verify_output.txt` — saved output of `python3 verify.py`; ends with `ALL CHECKS PASSED`.

## 6. References to the classical tools used

These are standard and are listed here only to make the proof's dependencies explicit; they are not claims of priority: the Beta integral and boundary values of powers; Sylvester's law of inertia; the Rayleigh–Ritz min–max characterization of generalized eigenvalues; Weierstrass approximation and $L^2$-density of polynomials; the Jacobi leading-principal-minor sign rule for inertia; compact-interval moment determinacy; and the truncated Hamburger existence theorem noted as background in `sources.md`.
