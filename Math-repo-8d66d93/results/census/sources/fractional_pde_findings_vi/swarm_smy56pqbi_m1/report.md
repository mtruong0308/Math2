# Growth-class rigidity for the one-sided fractional obstacle problem at and above the critical order $s=\tfrac12$

**Member:** `m1` (swarm `smy56pqbi`, direction `d5`).  
**Files of this directory:** `report.md` (this file, complete proof), `sources.md`, `verify.py`, `verify_output.txt`.

---

## 0. Scope and main result

The archived Part III (`results/fractional_pde_findings.tex`, Theorem 5.1 and Open point 4) proves a sharp no-go theorem for **decaying** complementarity solutions of the one-dimensional restricted fractional obstacle problem when $\tfrac12\le s<1$, and leaves open the non-decaying growth classes, specifically subquadratic and quadratic growth. The accepted follow-up reports `fractional_pde_findings_iv/swarm_smy53rnyl_m4` and `fractional_pde_findings_v/swarm_smy550zgn_m7` construct explicit **linear-growth** complementarity solutions on the halfline and prove continuum non-uniqueness inside that linear-growth class; both explicitly leave other growth classes open (m7 §4: “No claim is made ... about quadratic growth”).

This note settles the growth classification in the whole polynomial-growth class with compactly supported source. For $s\in[\tfrac12,1)$, every continuous polynomial-growth solution of $(-\Delta)^s u=\mu$ with $\mu$ a finite nonnegative compactly supported Radon measure has the exact form
\[
u(x)=a x+b+\int_{\mathbb R}G_s(x-y)\,d\mu(y),
\qquad a,b\in\mathbb R .
\tag{0.1}
\]
At and above the critical order $s=\tfrac12$ the potential tends to $-\infty$ whenever $\mu\neq0$; hence:

* **No nontrivial sublinear solution.** If $u\ge0$ on a ray and $u(x)/x\to0$ as $x\to+\infty$, then $\mu=0$ and $u\equiv b$ is constant.
* **No quadratic or superlinear solution.** If $\mu\neq0$ and $u\ge0$ on a ray, then necessarily $a>0$, and $u(x)/x\to a>0$ at $+\infty$ (and at $-\infty$).
* **Consequence for the one-sided complementarity problem** on $\Omega=(0,\infty)$ with a nonnegative obstacle: outside the source-free affine supersolutions, the only polynomial-growth compact-source solutions are exactly the positive-slope linear-growth solutions (which are the subject of m4 and m7).
* **Sharpness of $s=\tfrac12$.** For every $0<s<\tfrac12$, the archived decaying quadratic-obstacle solution, translated into the halfline, is a bounded (sublinear) nonzero-source complementarity solution. Thus the conclusion changes precisely at $s=\tfrac12$.

**What is not claimed.** We do not prove uniqueness in the linear-growth class (m7 proves the opposite: a continuum of solutions for one fixed obstacle and slope), do not classify contact topologies inside the linear-growth class, do not treat non-compact sources or sources touching the boundary $x=0$, and do not treat functions that fail to have polynomial growth at $-\infty$ or that are defined only on $(0,\infty)$ with an independent exterior Dirichlet condition. No literature-priority claim is made.

---

## 1. Definitions and inputs

### 1.1 Fractional Laplacian and Riesz kernel

For $0<s<1$, with Fourier transform $\widehat f(\xi)=\int_{\mathbb R}e^{-ix\xi}f(x)\,dx$, the fractional Laplacian $(-\Delta)^s$ is the Fourier multiplier $|\xi|^{2s}$ on tempered distributions $\mathcal S'(\mathbb R)$. We use the inverse Riesz kernel
\[
G_s(x)=c_s|x|^{2s-1}\quad(s\ne\tfrac12),\qquad
c_s=\frac{\Gamma(\frac{1-2s}{2})}{2^{2s}\sqrt{\pi}\,\Gamma(s)},
\tag{1.1}
\]
and $G_{1/2}(x)=-\frac1\pi\log|x|$. Then $(-\Delta)^sG_s=\delta_0$ in $\mathcal S'(\mathbb R)$ (archived Part III Lemma 2.1). The sign is
\[
c_s>0\quad(0<s<\tfrac12),\qquad c_s<0\quad(\tfrac12<s<1),
\tag{1.2}
\]
because $\Gamma(\frac{1-2s}{2})>0$ for $s<\tfrac12$ and $\Gamma(\frac{1-2s}{2})<0$ for $\tfrac12<s<1$. In particular, for $\tfrac12<s<1$, $2s-1>0$ and $c_s<0$; at $s=\tfrac12$ the kernel grows like $-\pi^{-1}\log|x|$.

For a finite compactly supported signed Radon measure $\mu$ we write
\[
M:=\mu(\mathbb R),\qquad
U_\mu(x):=\int_{\mathbb R}G_s(x-y)\,d\mu(y).
\tag{1.3}
\]
The integral is well defined because $G_s\in L^1_{\mathrm{loc}}(\mathbb R)$.

### 1.2 Function class and one-sided complementarity formulation

A continuous function $u:\mathbb R\to\mathbb R$ has **polynomial growth** if
\[
|u(x)|\le C(1+|x|)^N\qquad(x\in\mathbb R)
\tag{1.4}
\]
for some $C,N>0$.

Following the accepted reports m4 and m7, a **one-sided complementarity solution** on $\Omega=(0,\infty)$ for an obstacle $\varphi:\Omega\to[0,\infty)$ is a continuous function $u:\mathbb R\to\mathbb R$ such that
\[
u\ge\varphi\ \text{on }\Omega,\qquad
\mu:=(-\Delta)^su\ \text{is a finite nonnegative Radon measure with }\operatorname{supp}\mu\subset\Omega,
\tag{1.5}
\]
and
\[
\operatorname{supp}\mu\subset\{x\in\Omega:u(x)=\varphi(x)\}.
\tag{1.6}
\]
The equation $(-\Delta)^su=\mu$ is understood in $\mathcal S'(\mathbb R)$; no boundary condition on $(-\infty,0]$ is imposed, which is exactly the setting of m4 and m7.

### 1.3 Archived and classical inputs used as black boxes

1. **Riesz-potential representation and kernel properties** (archived Part III, Lemma 2.1 and Lemma 2.2): $(-\Delta)^sG_s=\delta_0$ and, for a finite compactly supported measure $\mu$, $(-\Delta)^sU_\mu=\mu$; also the sign (1.2).
2. **Affine functions are $s$-harmonic** (archived Part III §1 and m4 (1.3)): $(-\Delta)^s(ax+b)=0$ for $0<s<1$. For $\tfrac12<s<1$ this follows in Fourier space because $|\xi|^{2s}$ is $C^1$ at $0$ with value and derivative $0$, so it annihilates the distributions $\delta_0$ and $\delta'_0$ which are the Fourier transforms of $1$ and $x$; at $s=\tfrac12$ it follows from the symmetric principal-value integral of the odd function $(x-y)/|x-y|^2$.
3. **Archived decaying solution for $0<s<\tfrac12$** (Part III Theorem 4.1), used only for the sharpness statement in §4.2.

No theorem or construction from the accepted reports is reproved here.

---

## 2. Two lemmas

### Lemma 2.1 (Riesz potentials of compact measures)

Let $0<s<1$ and let $\mu$ be a finite compactly supported signed Radon measure on $\mathbb R$ with $M=\mu(\mathbb R)$. Put $K:=\operatorname{supp}\mu$ and $R_0:=\max_{y\in K}|y|$ (if $\mu=0$, any $R_0\ge0$). Then:

1. $U_\mu\in C(\mathbb R)$ has polynomial growth and $(-\Delta)^sU_\mu=\mu$ in $\mathcal S'(\mathbb R)$.
2. As $x\to+\infty$ (and similarly $x\to-\infty$),
   \[
   U_\mu(x)=
   \begin{cases}
   c_sM\,x^{2s-1}+O(x^{2s-2}), & s\ne\tfrac12,\\[1mm]
   -\dfrac{M}{\pi}\log x+O(x^{-1}), & s=\tfrac12.
   \end{cases}
   \tag{2.1}
   \]
   In particular $U_\mu(x)=o(x)$ as $|x|\to\infty$, and for $s\in[\tfrac12,1)$ with $M>0$,
   \[
   \lim_{x\to+\infty}U_\mu(x)=-\infty.
   \tag{2.2}
   \]

**Proof.** The continuity and the distributional equation are archived facts (Part III Lemma 2.1; linearity extends them from nonnegative to signed finite compactly supported measures). For the asymptotics, assume $x>2R_0$ (if $R_0=0$ replace it by $1$). For $s\ne\tfrac12$ and $y\in K$,
\[
|x-y|^{2s-1}=x^{2s-1}\left(1-\frac yx\right)^{2s-1}
=x^{2s-1}+O(x^{2s-2}),
\]
uniformly in $y\in K$, since the derivative of $t\mapsto t^{2s-1}$ is bounded on $[x-R_0,x+R_0]$. Integrating against $\mu$ gives the first line of (2.1). At $s=\tfrac12$, for $x>2R_0$,
\[
\log|x-y|=\log x+\log\left(1-\frac yx\right)=\log x+O(x^{-1}),
\]
and $U_\mu(x)=-\frac1\pi\int\log|x-y|\,d\mu(y)$ gives the second line. Since $2s-1<1$ for $s<1$, and $\log x=o(x)$, we get $U_\mu(x)=o(|x|)$ as $|x|\to\infty$. If $s>\tfrac12$ then $c_s<0$ and $2s-1>0$, so $c_sM x^{2s-1}\to-\infty$ for $M>0$; if $s=\tfrac12$, $-\frac{M}{\pi}\log x\to-\infty$. $\square$

### Lemma 2.2 (tempered $s$-harmonic distributions are affine)

Let $0<s<1$ and let $h\in\mathcal S'(\mathbb R)$ satisfy $(-\Delta)^sh=0$ in $\mathcal S'(\mathbb R)$. Then $h(x)=ax+b$ for some $a,b\in\mathbb R$.

**Proof.** Both multipliers $|\xi|^{2s}$ and $|\xi|^{2(1-s)}$ are locally integrable at $\xi=0$ and of polynomial growth, hence define continuous linear operators on $\mathcal S'(\mathbb R)$; composition multiplies symbols, so
\[
(-\Delta)^{1-s}(-\Delta)^s=(-\Delta)
\]
on $\mathcal S'(\mathbb R)$. Applying $(-\Delta)^{1-s}$ to $(-\Delta)^sh=0$ gives $(-\Delta)h=0$, i.e. $h''=0$ in $\mathcal S'(\mathbb R)$. A distribution on $\mathbb R$ with zero second derivative is a first-order polynomial, so $h(x)=ax+b$. $\square$

---

## 3. Main theorem: growth-class rigidity

### Theorem 3.1 (exact form and growth dichotomy)

Let $0<s<1$, let $\mu$ be a finite nonnegative Radon measure with compact support, and let $u:\mathbb R\to\mathbb R$ be continuous with polynomial growth (1.4) and satisfy
\[
(-\Delta)^su=\mu\qquad\text{in }\mathcal S'(\mathbb R).
\tag{3.1}
\]
Then there exist unique $a,b\in\mathbb R$ such that
\[
u(x)=ax+b+U_\mu(x)\qquad(x\in\mathbb R).
\tag{3.2}
\]
Moreover, if $\tfrac12\le s<1$, the following hold.

1. **Exact linear slope.** $\displaystyle \lim_{x\to+\infty}\frac{u(x)}{x}=\lim_{x\to-\infty}\frac{u(x)}{x}=a$.
2. **Sublinear rigidity.** If $u\ge0$ on some ray $[X,\infty)$ and $\displaystyle\lim_{x\to+\infty}\frac{u(x)}x=0$, then $a=0$, $\mu=0$, and $u\equiv b$ is constant (with $b\ge0$).
3. **Positive-slope linear growth for nonzero source.** If $\mu\neq0$ and $u\ge0$ on some ray $[X,\infty)$, then $a>0$; in particular
   \[
   \lim_{x\to+\infty}\frac{u(x)}x=a>0,\qquad
   \lim_{x\to+\infty}u(x)=+\infty,
   \tag{3.3}
   \]
   and $u$ has exact positive linear growth at $+\infty$ and $-\infty$.
4. **No superlinear growth.** Under (3.1), $u(x)/x$ is bounded as $|x|\to\infty$; in particular quadratic or any faster growth is impossible.

**Proof.** Set $h:=u-U_\mu$. Since $u$ has polynomial growth and $U_\mu$ has polynomial growth by Lemma 2.1, $h$ is a tempered distribution. By Lemma 2.1 and (3.1),
\[
(-\Delta)^sh=(-\Delta)^s(u-U_\mu)=\mu-\mu=0\quad\text{in }\mathcal S'(\mathbb R).
\]
Lemma 2.2 gives $h(x)=ax+b$, proving (3.2). Lemma 2.1 then gives $U_\mu(x)/x\to0$ as $|x|\to\infty$ and hence $u(x)/x\to a$ at both ends, proving item 1.

For items 2 and 3 assume $\tfrac12\le s<1$ and $u\ge0$ on $[X,\infty)$.

If $a<0$, then by (3.2) and $U_\mu(x)=o(x)$ we have $u(x)=ax+o(x)\to-\infty$ as $x\to+\infty$, contradicting $u\ge0$ on $[X,\infty)$. Hence $a\ge0$.

If $a=0$, then $u=U_\mu+b$. If $\mu\neq0$ then $M=\mu(\mathbb R)>0$ (nonnegativity); by Lemma 2.1, $U_\mu(x)\to-\infty$ as $x\to+\infty$ (both for $s>\tfrac12$ and for $s=\tfrac12$), contradicting $u(x)\ge0$ for large $x$. Hence $M=0$ and, since $\mu\ge0$, $\mu=0$; then $u\equiv b\ge0$, proving item 2.

If $\mu\neq0$, we already ruled out $a\le0$ (the case $a=0$ contradicts $U_\mu\to-\infty$), so $a>0$. Then $u(x)=ax+O(1)+U_\mu(x)\sim ax\to+\infty$ as $x\to+\infty$, proving item 3. Item 4 is immediate from (3.2) and $U_\mu=o(x)$. $\square$

### Remark 3.2 (sharpness of the threshold and comparison with archived solutions)

For $s\in[\tfrac12,1)$ the mechanism is the sign in (1.2): $U_\mu$ with $M>0$ is pushed to $-\infty$ at both ends, while the only global polynomial $s$-harmonic terms available are affine. A positive linear term $ax$ ($a>0$) can dominate the slower negative growth $x^{2s-1}$ or $\log x$ at $+\infty$ (and simultaneously forces $-\infty$ at $-\infty$, which is why the halfline one-sided formulation is used in m4/m7). A constant term cannot compensate a negative divergence, and no quadratic polynomial is $s$-harmonic. This is exactly the content of items 2–4.

---

## 4. Consequence for the one-sided obstacle problem and sharpness

### 4.1 Corollary (complementarity classification)

Let $\tfrac12\le s<1$, let $\varphi:\Omega=(0,\infty)\to[0,\infty)$ be any nonnegative obstacle, and let $u:\mathbb R\to\mathbb R$ be a continuous polynomial-growth one-sided complementarity solution in the sense of (1.5)–(1.6). Then exactly one of the following holds:

1. **Source-free affine case:** $\mu=0$ and $u(x)=ax+b$ with $a\ge0$ and $ax+b\ge\varphi(x)$ on $(0,\infty)$. The contact source is empty; no free-boundary density is present. If in addition $u$ is sublinear at $+\infty$ (e.g. bounded or decaying), then $a=0$ and $u\equiv b$ is constant.
2. **Active linear-growth case:** $\mu\neq0$; then $a>0$, $u(x)=ax+b+U_\mu(x)$, and
   \[
   \lim_{x\to\pm\infty}\frac{u(x)}x=a>0.
   \]
   In particular every active compact-source one-sided complementarity solution has exact positive linear growth; it cannot be bounded, decaying, sublinear, quadratic, or faster than linear.

**Proof.** Since $\varphi\ge0$, $u\ge\varphi\ge0$ on the whole halfline $(0,\infty)$. Apply Theorem 3.1 to $u$ and $\mu$. If $\mu=0$, then $u=ax+b$ by (3.2) with $U_0=0$; $u\ge0$ on $(0,\infty)$ forces $a\ge0$ (if $a<0$ then $u(x)\to-\infty$), and $u\ge\varphi$ is exactly the supersolution condition. If $\mu\neq0$, item 3 of the theorem gives $a>0$ and the asserted limits. If $u$ is sublinear at $+\infty$ in the source-free case, item 2 gives $u\equiv b$. $\square$

**Comparison with m4/m7.** The construction of m4, and the continuum family of m7, have $u\in C^1(\mathbb R)$, $u\ge\varphi\ge0$ on $(0,\infty)$, a nonzero compactly supported density $\rho$ in $(0,\infty)$ with $\operatorname{supp}\rho\subset\{u=\varphi\}$, and limiting slope $a=2\beta z_v>0$. They satisfy all hypotheses of the corollary and fall into case 2, with the representation (3.2) explicitly verified in §5. m7's continuum lives inside this unique active polynomial-growth class; our theorem shows that there are no other polynomial-growth compact-source classes to classify.

### 4.2 Sharpness of the critical order $s=\tfrac12$

For every $0<s<\tfrac12$, the archived Part III Theorem 4.1 gives a bounded decaying complementarity solution for the quadratic obstacle $\varphi_{A,R}(x)=A(R^2-x^2)_+$: with $a=R\sqrt{1-2s}>0$,
\[
u(x)=\frac{A}{I_0D_s}\int_{-a}^{a}|x-y|^{2s-1}(a^2-y^2)^{1-s}\,dy,
\qquad
\rho(y)=\frac{A}{c_sI_0D_s}(a^2-y^2)^{1-s}\mathbf 1_{[-a,a]}(y),
\tag{4.1}
\]
one has $(-\Delta)^su=\rho$ in $\mathcal S'(\mathbb R)$, $\rho\ge0$ nonzero with compact support $[-a,a]$, $u\ge\varphi_{A,R}$ on $\mathbb R$ with equality exactly on $[-a,a]$, and $u(x)\to0$ as $|x|\to\infty$. Here $c_s>0$ and $u$ is bounded, so $u(x)/x\to0$ at $+\infty$ and $\mu\neq0$. Translating $u$ and $\varphi_{A,R}$ by any $L>R$ puts the obstacle and source support strictly inside $(0,\infty)$, giving a one-sided complementarity solution with polynomial growth (indeed bounded), nonzero compact source, and sublinear growth. Thus the sublinear rigidity in Theorem 3.1 and Corollary 4.1 is false for every $s<\tfrac12$ and the threshold $s=\tfrac12$ is sharp.

---

## 5. Deterministic verification

`verify.py` uses fixed-precision `mpmath` arithmetic (45 decimal digits) and no randomness. It performs the following checks, all of which pass:

1. **Kernel sign:** $\Gamma$-formula values of $c_s$ are positive for $s\in\{0.1,0.25,0.4\}$ and negative for $s\in\{0.51,0.6,0.75,0.9\}$, with the exact special value $c_{3/4}=-\sqrt{2/\pi}$.
2. **Symbol composition:** $|\xi|^{2s}|\xi|^{2(1-s)}=|\xi|^2$ to working precision on a grid of $s$ and $\xi$, corroborating Lemma 2.2.
3. **Affine $s$-harmonicity:** symmetric principal-value quadrature of the linear part of the fractional Laplacian vanishes (residuals at most $1.8\times10^{-42}$) for $s=\tfrac12$ and $s=\tfrac34$.
4. **Potential asymptotics:** for the positive compact densities $\rho_{s,a,\beta}\propto(a^2-t^2)^{1-s}$ at $s=0.55,0.75,0.9$ and the semicircle density at $s=\tfrac12$, the numerically integrated mass equals its Beta/Gamma formula, and $U_\mu(x)/(c_sM x^{2s-1})\to1$ (respectively $U_\mu(x)/(-(M/\pi)\log x)\to1$) with decreasing relative error at $x=80,300$, and $U_\mu(x)<0$ for large $x$.
5. **Representation identity on archived m4/m7 solutions:** for the explicit parameters $(s,a,\beta,m,z_v,b)=(\tfrac34,\tfrac12,1,2,\tfrac45,\tfrac{11}2)$ and $(\tfrac12,\tfrac12,1,2,\tfrac45,\tfrac92)$ of m7, the identities $u(x)=U_\rho(x)+\beta b+2\beta z_v(x-m)$ hold at interior and exterior points to at least $10^{-20}$; the slope is $u(x)/x\to8/5$, $u(x)/x^2\to0$ at $x=10^6$, while setting the affine slope to $0$ makes $U_\mu+\text{const}$ negative at large $x$, confirming the no-go mechanism.
6. **Sharpness below $s=\tfrac12$:** at $s=\tfrac14$ the archived density (4.1) has positive mass and the potential is positive, bounded, decays like $c_sMx^{-1/2}\to0$, and satisfies $u(10^3)/10^3<10^{-3}$, confirming a bounded nonzero-source sublinear solution below the threshold.

The saved output is `verify_output.txt` and ends in `ALL CHECKS PASSED`.
