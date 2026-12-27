# Vanishing-moment tail asymptotics for the space-fractional wave equation

**Member:** `m3` (swarm `smy550zgn`), direction **d12** (target PDE10 / archived Part V open point 3).
**Status:** complete self-contained proof of Theorem 1 and its corollaries; deterministic
numerical verification in `verify.py` (saved output in `verify_output.txt`, ends in
`ALL CHECKS PASSED`). No literature-priority claim is made.

---

## 0. Result and relation to the archive

Let $d\ge 1$, $0<s<1$, $t\ne 0$, $m=0$, and consider the space-fractional wave equation
$$
\partial_t^2 u+(-\Delta)^s u=0,\qquad u(0)=f,\qquad \partial_tu(0)=g,
\tag{0.1}
$$
where $\widehat{(-\Delta)^s v}(\xi)=|\xi|^{2s}\widehat v(\xi)$. Its solution is
$$
u(t,x)=(K_s(t,\cdot)*f)(x)+(L_s(t,\cdot)*g)(x),
\qquad
\widehat u(t,\xi)=\widehat f(\xi)\cos(t|\xi|^s)
 +\widehat g(\xi)\frac{\sin(t|\xi|^s)}{|\xi|^s}.
\tag{0.2}
$$
Archive Part V (`results/fractional_pde_findings.tex`, Theorems 4--5) proves that if
$B(t):=\frac{t^2}{2}\int f+\frac{t^3}{6}\int g\ne0$, then
$$
u(t,x)=A_{d,s}B(t)|x|^{-d-2s}+o(|x|^{-d-2s}),
\qquad
A_{d,s}:=\frac{2^{2s}s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}>0,
\tag{0.3}
$$
and lists as an open point (Part V, *Open points*, item 3) a sharp tail description for
data whose homogeneous moments vanish. The case $d=1,s=\frac12$ with zero total mass was
settled through order $|x|^{-5}$ in the accepted report `smy4zvbn2/m4`. The present note
settles the general vanishing-moment leading asymptotics for every $d\ge1$ and $0<s<1$,
and identifies the shifted sharp moment threshold.

For a multi-index $\alpha\in\mathbb N_0^d$ put
$$
M_{f,\alpha}:=\int_{\mathbb R^d}x^\alpha f(x)\,dx,
\qquad
P_{f,N}(\xi):=\int_{\mathbb R^d}(\xi\cdot x)^N f(x)\,dx
 =\sum_{|\alpha|=N}\frac{N!}{\alpha!}M_{f,\alpha}\,\xi^\alpha ,
\tag{0.4}
$$
and $P_{g,N}$ analogously. Thus $P_{f,N}$ is a homogeneous polynomial of degree $N$ in
$\xi$ (and $P_{f,0}=\int f$). Set
$$
Q_{t,N}(\xi):=\frac{t^2}{2}P_{f,N}(\xi)+\frac{t^3}{6}P_{g,N}(\xi).
\tag{0.5}
$$
For a polynomial $Q(\xi)=\sum q_\alpha\xi^\alpha$ write
$Q(\nabla):=\sum q_\alpha\partial_x^\alpha$.

### Theorem 1 (vanishing-moment tail)

Let $d\ge1$, $0<s<1$, $t\ne0$, and let $f,g\in\mathcal S(\mathbb R^d)$ (in particular
$f,g\in C_c^\infty(\mathbb R^d)$). Let $N\in\mathbb N_0$ be such that
$$
M_{f,\alpha}=M_{g,\alpha}=0\qquad\text{for every }|\alpha|<N .
\tag{0.6}
$$
Assume that the homogeneous polynomial $Q_{t,N}$ is not identically zero. Then, as
$|x|\to\infty$,
$$
\boxed{\;
u(t,x)=\frac{(-1)^N A_{d,s}}{N!}\,
 Q_{t,N}(\nabla)\bigl(|x|^{-d-2s}\bigr)
 +o\bigl(|x|^{-d-2s-N}\bigr).
\;}
\tag{0.7}
$$
The right-hand side of (0.7) is a nonzero homogeneous function of degree
$-(d+2s+N)$, smooth on $\mathbb R^d\setminus\{0\}$. In particular the decay is sharp:
$u(t,\cdot)$ is not $O(|x|^{-d-2s-N-\varepsilon})$ for any $\varepsilon>0$ unless
$Q_{t,N}\equiv0$.

For $N=0$ condition (0.6) is vacuous, $Q_{t,0}=\frac{t^2}{2}\int f+\frac{t^3}{6}\int g
=B(t)$, and (0.7) reproduces the archived leading theorem (0.3).

### Corollary 2 (zero total mass, $N=1$)

If $\int f=\int g=0$ and
$$
M_t:=\frac{t^2}{2}\int_{\mathbb R^d}x\,f(x)\,dx
 +\frac{t^3}{6}\int_{\mathbb R^d}x\,g(x)\,dx\ne0,
\tag{0.8}
$$
then, with $m_f:=\int x f$, $m_g:=\int x g$,
$$
u(t,x)=A_{d,s}(d+2s)\,(M_t\cdot x)\,|x|^{-d-2s-2}
 +o\bigl(|x|^{-d-2s-1}\bigr)
\qquad(|x|\to\infty).
\tag{0.9}
$$
For $d=1$, $s=\frac12$, (0.9) becomes
$$
u(t,x)=\frac{1}{\pi}\Bigl(t^2m_f+t^3m_g/3\Bigr)
 \operatorname{sgn}(x)|x|^{-3}+o(|x|^{-3}),
\tag{0.10}
$$
which is exactly the leading term of the accepted $d=1,s=\frac12$ vanishing-mass theorem
(`smy4zvbn2/m4`, Theorem 3, with $g=0$ or symmetrized).

### Corollary 3 (shifted sharp absolute-moment threshold)

Under the hypotheses of Theorem 1, for every $p\ge0$ the absolute $p$-th moment
$$
M_p[u(t)]:=\int_{\mathbb R^d}|x|^p|u(t,x)|\,dx
\tag{0.11}
$$
is finite if and only if
$$
p<2s+N .
\tag{0.12}
$$
At $p=2s+N$ it diverges logarithmically, and for $p>2s+N$ it diverges as a positive
power of the cut-off. Thus each vanishing homogeneous moment shifts the threshold of
Part V Theorem 5 by one; in particular, for zero total mass ($N=1$) one has the sharp
threshold $p<2s+1$, so a finite second absolute moment is possible already for
$s>\frac12$ in the zero-mass class, while it still diverges for $s\le\frac12$.

---

## 1. Imported facts and conventions

Fourier convention:
$$
\widehat v(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}v(x)\,dx,
\qquad
v(x)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot\xi}\widehat v(\xi)\,d\xi .
\tag{1.1}
$$

* **(F1) Archived Riesz kernel** (Part V, Lemma 3.1). For $\alpha>0$,
  $\alpha\notin2\mathbb N_0$,
  $$
  \mathcal F^{-1}\bigl(|\xi|^\alpha\bigr)(x)
   =c_{d,\alpha}|x|^{-d-\alpha},
  \qquad
  c_{d,\alpha}=2^\alpha\pi^{-d/2}\frac{\Gamma((d+\alpha)/2)}{\Gamma(-\alpha/2)} .
  \tag{1.2}
  $$
  For $\alpha=2j\in2\mathbb N_0$, $\mathcal F^{-1}(|\xi|^{2j})$ is a derivative of
  $\delta_0$ supported at $x=0$. For $0<s<1$ one has $2s\notin2\mathbb N_0$ and
  $$
  c_{d,2s}=-A_{d,s},\qquad
  A_{d,s}=\frac{2^{2s}s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}>0 .
  \tag{1.3}
  $$
* **(F2) Derivative rule** (classical). For a tempered distribution $h$ and a
  multi-index $\alpha$,
  $$
  \mathcal F^{-1}\bigl(\xi^\alpha h(\xi)\bigr)(x)
   =(-i)^{|\alpha|}\partial_x^\alpha\mathcal F^{-1}(h)(x).
  \tag{1.4}
  $$
* **(F3) Archived leading tail** (Part V, Lemma 3.2 and Theorem 4). In particular
  $K_s(t,\cdot),L_s(t,\cdot)$ are $C^\infty$ away from $0$, and (0.3) holds with the
  constant (1.3). Only (1.2) and standard Fourier analysis are used in the proof below;
  (0.3) serves as a consistency check at $N=0$.
* **(F4) Dyadic decay lemma** (proved in Section 2.1 below, following the method of
  Part V, Lemma 3.2). It is stated explicitly so that all constants are tracked.

All other steps are proved below.

---

## 2. Two elementary lemmas

### 2.1 Dyadic remainder lemma

**Lemma 2.1.** Fix an integer $M>d$ and a real number $A>0$. Suppose
$r\in C_c^\infty(\mathbb R^d)$ is supported in $|\xi|\le2$ and satisfies
$$
|\partial_\xi^\beta r(\xi)|\le C_\beta |\xi|^{A-|\beta|}
\qquad(|\xi|\le2,\ |\beta|\le M).
\tag{2.1}
$$
Then there is $C=C(A,M,d,\{C_\beta\})$ such that
$$
|\mathcal F^{-1}(r)(x)|\le C\,|x|^{-d-A}\qquad(|x|\ge2).
\tag{2.2}
$$
(The right side is understood as $O(|x|^{-d-A})$; at small $x$ one simply uses that
$r\in L^1$.)

*Proof.* Choose $\psi\in C_c^\infty(\{\frac12\le|\eta|\le2\})$ with
$\sum_{j\in\mathbb Z}\psi(2^j\eta)=1$ for $\eta\ne0$, and set
$r_j(\xi):=r(\xi)\psi(2^j\xi)$ for $j\ge1$ (only $j\ge1$ meet the support of $r$
inside $|\xi|\le1$, and for $j\le0$ the $C^0$ bound and compact support give an
absolutely convergent finite sum). Put
$$
\Phi_j(\eta):=2^{jA}r_j(2^{-j}\eta)=2^{jA}r(2^{-j}\eta)\psi(\eta).
$$
By (2.1) and the Leibniz rule, for $|\beta|\le M$,
$$
|\partial_\eta^\beta\Phi_j(\eta)|
 \le C\sum_{\gamma\le\beta}2^{-j|\gamma|}
 |\partial_\xi^\gamma r(2^{-j}\eta)|\,|\partial^{\beta-\gamma}\psi(\eta)|
 \le C_\beta ,
\tag{2.3}
$$
uniformly in $j$. Since $\Phi_j$ is supported in the fixed annulus
$\{\frac12\le|\eta|\le2\}$, integration by parts gives
$|\mathcal F^{-1}\Phi_j(y)|\le C_M(1+|y|)^{-M}$.

The scaling of the Fourier transform yields
$$
\mathcal F^{-1}(r_j)(x)=2^{-j(A+d)}\bigl(\mathcal F^{-1}\Phi_j\bigr)(x/2^j).
\tag{2.4}
$$
Let $J_x$ be the largest integer with $2^{J_x}\le|x|$. For $j\le J_x$, using
$|x|/2^j\ge1$ and taking $M>A+d$,
$$
\sum_{j\le J_x}2^{-j(A+d)}\Bigl(1+\frac{|x|}{2^j}\Bigr)^{-M}
 \le C\,|x|^{-M}\sum_{j\le J_x}2^{j(M-A-d)}
 \le C'|x|^{-d-A}.
$$
For $j>J_x$, $(1+|x|/2^j)^{-M}\le1$, hence
$$
\sum_{j>J_x}2^{-j(A+d)}\le C''2^{-J_x(A+d)}\le C''|x|^{-d-A}.
$$
Summing over $j$ proves (2.2). $\square$

### 2.2 Multiplication by a near-zero cutoff

**Lemma 2.2.** Let $H\in C^\infty(\mathbb R^d\setminus\{0\})$ be homogeneous of degree
$\alpha\in\mathbb R$, and let $\chi\in C_c^\infty(\mathbb R^d)$ satisfy $\chi=1$ in a
neighborhood of $0$. Then for every $N\ge1$,
$$
\mathcal F^{-1}(\chi H)(x)=\mathcal F^{-1}(H)(x)+O_N(|x|^{-N})
\qquad(|x|\to\infty),
\tag{2.5}
$$
in the sense of distributions off $x=0$.

*Proof.* The difference is $\mathcal F^{-1}((\chi-1)H)$. The function
$(\chi-1)H$ is $C^\infty$ on $\mathbb R^d$ and vanishes near $0$; on every dyadic
annulus $2^j\le|\xi|\le2^{j+1}$ ($j\ge0$) its derivatives of order $\beta$ are
$O(|\xi|^{\alpha-|\beta|})$. Splitting into dyadic annuli, rescaling each annulus to a
fixed one, and integrating by parts $M$ times in the oscillatory integral
$(2\pi)^{-d}\int e^{ix\cdot\xi}(\chi-1)H(\xi)\,d\xi$ (no phase stationary point since
$x\ne0$) gives a bound $O_M(|x|^{-M})$ for every $M$; the boundary terms at infinity
represent a distribution supported at $x=0$. This is the same non-stationary-phase
argument used in Part V, proof of Lemma 3.2. $\square$

---

## 3. Taylor expansion and multiplier expansion

Let $f,g\in\mathcal S(\mathbb R^d)$. Then $\widehat f,\widehat g\in\mathcal S(\mathbb R^d)$
are entire and all their derivatives at $0$ are moments:
$$
\partial_\xi^\beta\widehat f(0)=\int_{\mathbb R^d}(-ix)^\beta f(x)\,dx
 =(-i)^{|\beta|}M_{f,\beta}.
\tag{3.1}
$$
Hence, if (0.6) holds,
$$
\widehat f(\xi)=\frac{(-i)^N}{N!}P_{f,N}(\xi)+R_f(\xi),
\tag{3.2}
$$
where $R_f$ vanishes at $\xi=0$ to order at least $N+1$. More generally, for every
integer $L>N$, Taylor's theorem gives a polynomial $T_{f,<L}$ of degree $<L$ and a
$C^\infty$ remainder $S_{f,L}$ such that
$$
\widehat f=T_{f,<L}+S_{f,L},\qquad
T_{f,N}=\frac{(-i)^N}{N!}P_{f,N},\qquad
\partial^\beta S_{f,L}(\xi)=O(|\xi|^{L-|\beta|})
\tag{3.3}
$$
for $|\beta|\le L-1$; here we use that $\widehat f$ is Schwartz. The same holds for $g$.

Near $\xi=0$ the scalar multipliers have the convergent expansions
$$
\cos(t|\xi|^s)=\sum_{k=0}^{K-1}\frac{(-1)^kt^{2k}}{(2k)!}|\xi|^{2ks}+R_c(\xi),
\qquad
\frac{\sin(t|\xi|^s)}{|\xi|^s}
 =\sum_{k=0}^{K-1}\frac{(-1)^kt^{2k+1}}{(2k+1)!}|\xi|^{2ks}+R_s(\xi),
\tag{3.4}
$$
with $R_c,R_s$ smooth away from $0$ and, on $|\xi|\le2$,
$$
\partial^\beta R_c(\xi),\ \partial^\beta R_s(\xi)
 =O(|\xi|^{2Ks-|\beta|})\qquad(|\beta|\le M),
\tag{3.5}
$$
provided $K$ is chosen so that $2K>M$ and $2Ks>M$. (This follows by differentiating
the power-series remainder in $u=|\xi|^s$, using $u^{2K}=|\xi|^{2Ks}$, or directly
from homogeneity of each $|\xi|^{2ks}$ term.)

Multiplying (3.2)--(3.4) and collecting terms, the only homogeneous term of degree
$\le N+2s$ which is not a polynomial is
$$
-\frac{(-i)^N}{N!}\,Q_{t,N}(\xi)\,|\xi|^{2s},
\tag{3.6}
$$
coming from $T_{f,N}$ and $T_{g,N}$ against the $k=1$ terms
$-\frac{t^2}{2}|\xi|^{2s}$ and $-\frac{t^3}{6}|\xi|^{2s}$. Every other non-polynomial
term in the finite expansion has homogeneity degree $>N+2s$: this is because
$T_{f,j}=0$ and $T_{g,j}=0$ for $j<N$, while for $j\ge N+1$ the degree is
$j+2s>N+2s$, and for $k\ge2$ the degree is $j+2ks\ge N+4s>N+2s$. Terms that are pure
polynomials in $\xi$ have inverse Fourier transform supported at $x=0$ before
localization; after multiplication by $\chi\in C_c^\infty$ they are compactly supported
smooth functions of $\xi$, whose inverse Fourier transform is Schwartz and hence
contributes only $O(|x|^{-N})$ for every $N$. All residual products have vanishing order
in $\xi$ which can be made $>M$ by taking $L$ and $K$ sufficiently large, and their
derivatives up to order $M$ satisfy the hypotheses of Lemma 2.1 (each product is a sum
of finitely many homogeneous-type pieces plus a $C^\infty$ term vanishing to order
$>M$ near $0$, multiplied by the cutoff $\chi$ of Lemma 2.2).

Let us write this decomposition explicitly. Choose $\chi\in C_c^\infty(\mathbb R^d)$
with $\chi=1$ for $|\xi|\le\frac12$ and $\chi=0$ for $|\xi|\ge1$, and put
$$
\widehat u=\chi\widehat u+(1-\chi)\widehat u .
\tag{3.7}
$$
On $|\xi|\ge\frac12$ the factor $\cos(t|\xi|^s)$ and
$\sin(t|\xi|^s)/|\xi|^s$ are $C^\infty$ with all derivatives bounded (since
$|\partial^\beta|\xi|^s|\le C_\beta|\xi|^{s-|\beta|}$ and $s<1$), while
$\widehat f,\widehat g$ are Schwartz; therefore $(1-\chi)\widehat u$ is Schwartz and
its inverse Fourier transform is rapidly decreasing, i.e. $O(|x|^{-N})$ for every $N$.
On $\chi\widehat u$, after placing the compactly supported polynomial terms into a
Schwartz error, write
$$
\chi\widehat u
 =-\frac{(-i)^N}{N!}\,\chi(\xi)Q_{t,N}(\xi)|\xi|^{2s}+r(\xi),
\tag{3.8}
$$
where, by the preceding paragraph and the choice of $L,K>M$,
$$
|\partial^\beta r(\xi)|\le C_\beta|\xi|^{N+2s+\delta-|\beta|}
\qquad(|\xi|\le1,\ |\beta|\le M)
\tag{3.9}
$$
for some $\delta>0$ (one may take $\delta=\min(1,2s)$ before any resonances; terms
which are smooth polynomials are simply placed into the rapidly decaying/Schwartz
part; see also Section 4 below). Applying Lemma 2.1 to $r$ (and absorbing a cutoff
supported near $0$) gives
$$
\mathcal F^{-1}(r)(x)=O\bigl(|x|^{-d-N-2s-\delta_0}\bigr)
 =o\bigl(|x|^{-d-2s-N}\bigr)
\tag{3.10}
$$
for some $\delta_0>0$ (possibly smaller than $\delta$ if a finite homogeneous term of
degree between $N+2s$ and $N+2s+\delta$ was isolated; any such isolated term already
has the required faster decay by Lemma 3.1 of Part V). Lemma 2.2 with
$H=Q_{t,N}(\xi)|\xi|^{2s}$ shows that replacing $\chi H$ by $H$ changes
$\mathcal F^{-1}$ only by a rapidly decreasing term.

Consequently,
$$
u(t,x)=-\frac{(-i)^N}{N!}\,
 \mathcal F^{-1}\bigl(Q_{t,N}(\xi)|\xi|^{2s}\bigr)(x)
 +o\bigl(|x|^{-d-2s-N}\bigr).
\tag{3.11}
$$

---

## 4. Inversion of the leading homogeneous term

Write $Q_{t,N}(\xi)=\sum_{|\alpha|=N}q_\alpha\xi^\alpha$. By (F1) and (F2),
$$
\mathcal F^{-1}\bigl(\xi^\alpha|\xi|^{2s}\bigr)(x)
 =(-i)^N\partial_x^\alpha\bigl(c_{d,2s}|x|^{-d-2s}\bigr)
 =-(-i)^N A_{d,s}\,\partial_x^\alpha|x|^{-d-2s}.
\tag{4.1}
$$
Therefore
$$
\mathcal F^{-1}\bigl(Q_{t,N}(\xi)|\xi|^{2s}\bigr)(x)
 =-(-i)^N A_{d,s}\sum_{|\alpha|=N}q_\alpha\partial_x^\alpha
   \bigl(|x|^{-d-2s}\bigr).
\tag{4.2}
$$
Substituting (4.2) into (3.11) and using
$-(-i)^N\cdot(-(-i)^N)=(-i)^{2N}=(-1)^N$ yields (0.7):
$$
u(t,x)=\frac{(-1)^N A_{d,s}}{N!}\,Q_{t,N}(\nabla)|x|^{-d-2s}
 +o\bigl(|x|^{-d-2s-N}\bigr).
$$
For $N=1$, write $M_t=\frac{t^2}{2}m_f+\frac{t^3}{6}m_g$ and
$Q_{t,1}(\xi)=M_t\cdot\xi$. Since
$$
\partial_{x_j}|x|^{-d-2s}=-(d+2s)x_j|x|^{-d-2s-2},
$$
formula (0.7) gives
$$
u(t,x)=(-1)^1\frac{A_{d,s}}{1!}\,M_t\cdot\nabla|x|^{-d-2s}
 =A_{d,s}(d+2s)\,(M_t\cdot x)|x|^{-d-2s-2},
$$
which is (0.9). This proves Theorem 1 and Corollary 2.

**Nonvanishing of the leading term.** We verify that (0.7) is not identically zero when
$Q_{t,N}\not\equiv0$. If the homogeneous function
$G_N(x):=Q_{t,N}(\nabla)|x|^{-d-2s}$ vanished identically on
$\mathbb R^d\setminus\{0\}$, then as a distribution its Fourier transform would be
supported at $\xi=0$, hence would be a polynomial $P(\xi)$. By (4.2) its Fourier
transform is (up to a nonzero scalar) $Q_{t,N}(\xi)|\xi|^{2s}$. Thus
$Q_{t,N}(\xi)|\xi|^{2s}$ would be a polynomial. Choosing a ray $\xi=r\theta$ with
$Q_{t,N}(\theta)\ne0$, the function of $r$ on that ray would be
$Q_{t,N}(\theta)r^N|r|^{2s}$. Since $0<2s<2$, this function is not a polynomial in $r$
near $r=0$ (its first non-smooth derivative occurs at an order $\le N+2$; explicitly
$r^N|r|^{2s}$ is not $C^\infty$ at $0$), a contradiction. Hence $G_N$ is a nonzero
real-analytic function on $\mathbb R^d\setminus\{0\}$ (it is homogeneous of degree
$-(d+2s+N)$), so it is nonzero on a nonempty open cone. Therefore the remainder in
(0.7) is indeed $o(|x|^{-d-2s-N})$, and the decay rate $|x|^{-d-2s-N}$ is sharp.
This proves the sharpness assertion of Theorem 1.

---

## 5. Sharp moment threshold: proof of Corollary 3

By Theorem 1, for large $|x|$
$$
u(t,x)=\frac{(-1)^N A_{d,s}}{N!}G_N(x)+o(|x|^{-d-2s-N}),
\tag{5.1}
$$
where $G_N$ is homogeneous of degree $-(d+2s+N)$ and nonzero on a nonempty open cone.
Thus there exist $c_0>0$ and a nonempty open set $\Sigma\subset S^{d-1}$ such that
$|G_N(r\theta)|\ge c_0 r^{-d-2s-N}$ for $\theta\in\Sigma$ and $r\ge R_0$. Consequently
$$
\int_{|x|\ge R_0}|x|^p|u(t,x)|\,dx
 \ge c_1\int_{R_0}^\infty r^{p-d-2s-N}r^{d-1}\,dr
 =c_1\int_{R_0}^\infty r^{p-1-2s-N}\,dr,
\tag{5.2}
$$
which diverges when $p\ge 2s+N$ (logarithmically at equality). Conversely, from (5.1)
there is $C>0$ with $|u(t,x)|\le C|x|^{-d-2s-N}$ for $|x|\ge R_0$, so the same radial
integral converges for $p<2s+N$. Local integrability near the origin and on bounded
sets is automatic since $u(t,\cdot)$ is smooth (a convolution of the compactly
supported distributions $K_s,L_s$ with Schwartz data; cf. Part V, proof of Theorem 5).
This proves (0.12). $\square$

---

## 6. Consistency with accepted special cases and what is new

* At $N=0$, formula (0.7) becomes
  $u(t,x)=A_{d,s}\bigl(\frac{t^2}{2}\int f+\frac{t^3}{6}\int g\bigr)|x|^{-d-2s}$,
  which is exactly Part V, Theorem 5 (4.2).
* At $d=1$, $s=\frac12$, $N=1$, formula (0.9) reduces to
  $\frac{1}{\pi}(t^2m_f+\frac13t^3m_g)\operatorname{sgn}(x)|x|^{-3}$, the leading
  term of the accepted `smy4zvbn2/m4` Theorem 3. The verification script also checks
  the exact full coefficient of `smy4zvbn2/m4` in the case $g=0$.
* For $N=2$ and $d=2$ with a radial zero-mass datum, $P_{f,2}(\xi)
  =\frac{\pi}{2}|\xi|^2$ (for the Gaussian test datum used below) and (0.7) reduces
  to an explicit multiple of $\Delta|x|^{-2-2s}=(2+2s)^2|x|^{-4-2s}$, which is
  checked numerically.
* What is new here is the general all-$(d,s)$ leading theorem (0.7), the explicit
  differential-operator constant, and the shifted sharp moment threshold (0.12). No
  claim of literature priority is made.

### Scope and limitations

* The theorem requires all moments $|\alpha|<N$ of both data to vanish and the
  combination $Q_{t,N}$ to be nonzero. If $Q_{t,N}\equiv0$ (a possible cancellation at
  special times or special data), the leading term cancels and the next decay order
  is not determined here; it may involve the competing homogeneous degrees
  $2s+N+1$ and $4s+N$ (and higher powers $2ks+N$), with arithmetic resonances when
  $2ks$ is an even integer.
* No second-order term is claimed for general $(d,s)$; the accepted
  $d=1,s=\frac12$ expansion through $|x|^{-5}$ remains the sharp special case.
* The proof uses only Schwartz data (hence compactly supported smooth data). No
  statement for non-smooth finite-energy data or for $m>0$ is made.
