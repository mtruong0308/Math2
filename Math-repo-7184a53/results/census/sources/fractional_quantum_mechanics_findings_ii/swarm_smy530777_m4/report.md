# Borderline Sobolev failure at $\alpha=d$: an explicit logarithmic counterexample and cutoff delta-well renormalization

## 0. Scope and result

This report settles the first part of Open Point 3 in the archived Part II report
`.ultramath/smy3ieoz7/m6/report.md` (see also `results/fractional_quantum_mechanics_findings_humanized.tex`,
Part II and ``Provenance, verification and open edges''). The archived report proved that point
evaluation is bounded on the fractional Sobolev space $H^{\alpha/2}(\mathbb R^d)$ if and only if
$\alpha>d$, but at the borderline $\alpha=d$ (equivalently $s=\alpha/2=d/2$) it invoked the standard
non-embedding endpoint without writing an explicit counterexample. Here we supply:

1. an explicit frequency-truncated family $\psi_R\in H^s(\mathbb R^d)$ (for every $s\ge0$) with
   $\psi_R(0)=1$ and
   $$
   \|\psi_R\|_{H^{d/2}}^2=\frac{(2\pi)^d}{I_d(R)}
   =\frac{2^{d-1}\pi^{d/2}\Gamma(d/2)}{\log R}\,(1+o(1))\longrightarrow0
   \qquad(R\to\infty),
   $$
   together with the exact two-sided bounds on $I_d(R)$;
2. the exact sharp band-limited evaluation constant
   $$
   \sup_{\substack{f\in H^{d/2}(\mathbb R^d)\\ \operatorname{supp}\widehat f\subset \overline{B_R}}}
   \frac{|f(0)|^2}{\|f\|_{H^{d/2}}^2}=\frac{I_d(R)}{(2\pi)^d},
   $$
   attained by $\psi_R$;
3. exact real-space formulas in the two physically allowed borderline cases
   $(d,\alpha)=(1,1)$ and $(d,\alpha)=(2,2)$ (since $0<\alpha\le2$ forces $d\le2$ at $\alpha=d$);
4. as a complementary boundary computation, the exact frequency-cutoff Green function and
   cutoff delta-well consistency formula at $\alpha=d$, which exhibit logarithmic renormalization:
   a fixed bound-state energy requires a bare coupling $g_R(E)\sim D_d(2\pi)^d/(S_{d-1}\log R)\to0$,
   while with fixed $g>0$ the cutoff bound-state energy
   $E_b(R)\sim D_dR^d e^{-dD_d(2\pi)^d/(gS_{d-1})}$ diverges.

All constants and hypotheses are explicit below. The analytic proof is self-contained; the
numerical script `verify.py` corroborates every identity and inequality and its saved output
`verification_output.txt` ends with `ALL CHECKS PASSED`.

---

## 1. Fourier convention and Sobolev norms

For $d\ge1$ use the unitary Fourier transform
$$
\widehat f(\xi)=(2\pi)^{-d/2}\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx,
\qquad
f(x)=(2\pi)^{-d/2}\int_{\mathbb R^d}e^{ix\cdot\xi}\widehat f(\xi)\,d\xi
$$
on the Schwarz space, extended by Plancherel. For $s\ge0$ define
$$
\|f\|_{H^s(\mathbb R^d)}^2
 :=\int_{\mathbb R^d}(1+|\xi|^2)^s\,|\widehat f(\xi)|^2\,d\xi ,
\qquad
\|f\|_{\dot H^s(\mathbb R^d)}^2
 :=\int_{\mathbb R^d}|\xi|^{2s}\,|\widehat f(\xi)|^2\,d\xi .
$$
With this normalization $\|f\|_2=\|\widehat f\|_2$ and
$f(0)=(2\pi)^{-d/2}\int_{\mathbb R^d}\widehat f(\xi)\,d\xi$ whenever
$\widehat f\in L^1(\mathbb R^d)\cap L^2(\mathbb R^d)$. This is the same convention used in
Theorem 12 of the archived report.

Let
$$
S_{d-1}:=\frac{2\pi^{d/2}}{\Gamma(d/2)}
$$
be the $(d-1)$-dimensional surface measure of the unit sphere in $\mathbb R^d$ (so $S_0=2$), and
for $R>0$ put
$$
I_d(R):=\int_{|\xi|\le R}\frac{d\xi}{(1+|\xi|^2)^{d/2}}
      =S_{d-1}\int_0^R\frac{r^{d-1}}{(1+r^2)^{d/2}}\,dr .
\tag{1.1}
$$

---

## 2. The explicit logarithmic counterexample

### Theorem 1 (explicit borderline family and sharp band-limited constant)

Fix $d\ge1$ and $R>0$. Define
$$
c_R:=\frac{(2\pi)^{d/2}}{I_d(R)},\qquad
\widehat\psi_R(\xi):=c_R\,(1+|\xi|^2)^{-d/2}\,\mathbf 1_{\{|\xi|\le R\}},
\tag{2.1}
$$
and let $\psi_R:=\mathcal F^{-1}\widehat\psi_R$. Then:

1. $\psi_R\in H^s(\mathbb R^d)$ for every $s\ge0$; $\psi_R$ is real-valued, radial and continuous,
   and $\psi_R\in C_0(\mathbb R^d)$.
2. $\psi_R(0)=1$.
3. Exact norm identity:
   $$
   \|\psi_R\|_{H^{d/2}(\mathbb R^d)}^2=\frac{(2\pi)^d}{I_d(R)} .
   \tag{2.2}
   $$
4. Sharp band-limited evaluation inequality: for every $f\in H^{d/2}(\mathbb R^d)$ whose Fourier
   transform vanishes a.e. outside $\{|\xi|\le R\}$,
   $$
   |f(0)|^2\le \frac{I_d(R)}{(2\pi)^d}\,\|f\|_{H^{d/2}(\mathbb R^d)}^2 ,
   \tag{2.3}
   $$
   with equality if and only if $f=f(0)\,\psi_R$ (in particular $\psi_R$ attains equality in
   (2.3)).
5. Logarithmic growth of $I_d(R)$ and sharp decay rate: for all $R\ge1$,
   $$
   S_{d-1}\left(\frac{2^{-d/2}}{d}+2^{-d/2}\log R\right)
   \le I_d(R)\le
   S_{d-1}\left(\frac1d+\log R\right).
   \tag{2.4}
   $$
   Consequently, with
   $$
   C_d:=\frac{(2\pi)^d}{S_{d-1}}=2^{d-1}\pi^{d/2}\Gamma(d/2),
   \tag{2.5}
   $$
   one has
   $$
   \|\psi_R\|_{H^{d/2}}^2=\frac{C_d}{\log R}\,(1+o(1))\qquad(R\to\infty),
   \tag{2.6}
   $$
   and more explicitly, for every $L\ge1$ taking $R=e^L$,
   $$
   \psi_{e^L}(0)=1,\qquad
   \|\psi_{e^L}\|_{H^{d/2}}^2
   \le \frac{2^{d/2}(2\pi)^d}{S_{d-1}\,L}\longrightarrow0 .
   \tag{2.7}
   $$
6. The homogeneous critical energy also vanishes:
   $$
   \|\psi_R\|_{\dot H^{d/2}}^2
   :=\int_{|\xi|\le R}|\xi|^d\,|\widehat\psi_R(\xi)|^2\,d\xi
   =\frac{C_d}{\log R}\,(1+o(1))\longrightarrow0 .
   \tag{2.8}
   $$

In particular point evaluation is unbounded on $H^{d/2}(\mathbb R^d)$: for every $C>0$ there is
$f\in H^{d/2}(\mathbb R^d)$ with $|f(0)|>C\|f\|_{H^{d/2}}$. Thus the critical Sobolev embedding
$H^{d/2}(\mathbb R^d)\hookrightarrow C_0(\mathbb R^d)$ fails explicitly at the logarithmic rate
(2.6)--(2.7).

### Proof of Theorem 1

**1. Regularity and reality.** Since $|\widehat\psi_R(\xi)|\le c_R$ is bounded and supported in the
compact ball $\overline{B_R}$, one has $\int(1+|\xi|^2)^s|\widehat\psi_R|^2d\xi<\infty$ for every
$s\ge0$, so $\psi_R\in H^s$ for all $s\ge0$. Also $\widehat\psi_R\in L^1\cap L^2$, so
Riemann--Lebesgue gives $\psi_R\in C_0$. The function $\widehat\psi_R$ is radial, real and even;
hence $\psi_R$ is real, radial and even.

**2. Value at the origin.** Using Fourier inversion at $x=0$ and (1.1),
$$
\psi_R(0)=(2\pi)^{-d/2}\int_{\mathbb R^d}\widehat\psi_R(\xi)\,d\xi
=(2\pi)^{-d/2}c_R\,I_d(R)=1
$$
by the definition of $c_R$.

**3. Norm identity.** By Plancherel,
$$
\|\psi_R\|_{H^{d/2}}^2
 =\int_{|\xi|\le R}(1+|\xi|^2)^{d/2}\,c_R^2(1+|\xi|^2)^{-d}\,d\xi
 =c_R^2I_d(R)=\frac{(2\pi)^d}{I_d(R)} .
$$

**4. Sharp band-limited inequality.** Let $\operatorname{supp}\widehat f\subset\overline{B_R}$.
Write
$$
f(0)=(2\pi)^{-d/2}\int_{\overline{B_R}}\widehat f(\xi)\,d\xi
=(2\pi)^{-d/2}\int_{\overline{B_R}}
 \bigl[(1+|\xi|^2)^{-d/4}\bigr]\bigl[(1+|\xi|^2)^{d/4}\widehat f(\xi)\bigr]\,d\xi .
$$
Cauchy--Schwarz and (1.1) give
$$
|f(0)|^2\le (2\pi)^{-d}I_d(R)
 \int_{\overline{B_R}}(1+|\xi|^2)^{d/2}|\widehat f(\xi)|^2\,d\xi
 =\frac{I_d(R)}{(2\pi)^d}\|f\|_{H^{d/2}}^2 ,
$$
which is (2.3). Equality holds iff $(1+|\xi|^2)^{d/4}\widehat f(\xi)$ is a scalar multiple of
$(1+|\xi|^2)^{-d/4}$ a.e. on $\overline{B_R}$, i.e.
$\widehat f(\xi)=\lambda(1+|\xi|^2)^{-d/2}$ on $\overline{B_R}$ for some $\lambda\in\mathbb C$.
Then $f=f(0)\psi_R$ because $\psi_R(0)=1$; conversely every scalar multiple of $\psi_R$ gives
equality. (For $f=0$ the statement is trivial.)

**5. Logarithmic growth and decay.** Use polar coordinates in (1.1):
$I_d(R)=S_{d-1}\int_0^R r^{d-1}(1+r^2)^{-d/2}dr$. On $0\le r\le1$,
$2^{-d/2}\le(1+r^2)^{-d/2}\le1$, hence
$$
\frac{2^{-d/2}}{d}\le\int_0^1\frac{r^{d-1}}{(1+r^2)^{d/2}}\,dr\le\frac1d .
$$
For $1\le r\le R$, we have $r^d\le(1+r^2)^{d/2}\le2^{d/2}r^d$, so
$2^{-d/2}r^{-1}\le r^{d-1}(1+r^2)^{-d/2}\le r^{-1}$ and therefore
$$
2^{-d/2}\log R\le\int_1^R\frac{r^{d-1}}{(1+r^2)^{d/2}}\,dr\le\log R .
$$
This proves (2.4). In particular $I_d(R)=S_{d-1}\log R+O(1)$ as $R\to\infty$, and (2.2) gives
(2.6). The inequality (2.7) follows from the lower bound in (2.4) at $R=e^L$ together with
$I_{d}(e^L)\ge S_{d-1}2^{-d/2}L$; namely
$\|\psi_{e^L}\|_{H^{d/2}}^2\le(2\pi)^d2^{d/2}/(S_{d-1}L)$.

**6. Homogeneous energy.** Put
$$
Q_d(R):=\int_{|\xi|\le R}\frac{|\xi|^d}{(1+|\xi|^2)^d}\,d\xi
=S_{d-1}\int_0^R\frac{r^{2d-1}}{(1+r^2)^d}\,dr .
$$
For $r\ge1$, $2^{-d}\le(1+r^2)^{-d}r^{2d}\le1$, so
$2^{-d}r^{-1}\le r^{2d-1}(1+r^2)^{-d}\le r^{-1}$; on $[0,1]$ the integrand is between
$2^{-d}r^{2d-1}$ and $r^{2d-1}$. Hence $Q_d(R)=S_{d-1}\log R+O(1)=I_d(R)(1+o(1))$.
Therefore
$$
\|\psi_R\|_{\dot H^{d/2}}^2=c_R^2Q_d(R)
 =\frac{(2\pi)^d}{I_d(R)^2}Q_d(R)
 =\frac{(2\pi)^d}{S_{d-1}\log R}(1+o(1))=\frac{C_d}{\log R}(1+o(1)).
$$
This proves (2.8). $\square$

### Remark (physical meaning of the cutoff)

The family $\psi_R$ is the frequency cutoff of the Fourier kernel $(1+|\xi|^2)^{-d/2}$. As
$R\to\infty$, for fixed $x\ne0$ it is asymptotically the truncated fundamental kernel, which has a
logarithmic singularity at the origin; the normalization forces $\psi_R(0)=1$, while the
$L^2$- and $H^{d/2}$-norms decrease only logarithmically. This is the precise logarithmic
mechanism behind the failure of the critical embedding.

---

## 3. The two physically allowed borderline cases

Because the fractional quantum-mechanics range is $0<\alpha\le2$, the equality $\alpha=d$ can occur
only for $(d,\alpha)=(1,1)$ and $(d,\alpha)=(2,2)$. We record the explicit formulas.

### Corollary 2 (d=1, alpha=1)

For $d=1$ one has $I_1(R)=2\operatorname{arsinh}R$, and the family (2.1) is
$$
\psi_R(x)=\frac{1}{\operatorname{arsinh}R}\int_0^R\frac{\cos(x\xi)}{\sqrt{1+\xi^2}}\,d\xi ,
\qquad \psi_R(0)=1,
\tag{3.1}
$$
with
$$
\|\psi_R\|_{H^{1/2}(\mathbb R)}^2=\frac{\pi}{\operatorname{arsinh}R}
=\frac{\pi}{\log R}\,(1+o(1))\longrightarrow0 .
\tag{3.2}
$$
In particular, point evaluation is unbounded on $H^{1/2}(\mathbb R)$. The homogeneous energy also
vanishes: $\|\psi_R\|_{\dot H^{1/2}}^2\sim\pi/\log R$.

### Corollary 3 (d=2, alpha=2)

For $d=2$ one has $I_2(R)=\pi\log(1+R^2)$, and the family (2.1) is
$$
\psi_R(x)=\frac{1}{\pi\log(1+R^2)}\int_{|\xi|\le R}\frac{e^{ix\cdot\xi}}{1+|\xi|^2}\,d\xi ,
\qquad \psi_R(0)=1,
\tag{3.3}
$$
with
$$
\|\psi_R\|_{H^1(\mathbb R^2)}^2=\frac{4\pi}{\log(1+R^2)}
=\frac{2\pi}{\log R}\,(1+o(1))\longrightarrow0 .
\tag{3.4}
$$
In particular, point evaluation is unbounded on $H^1(\mathbb R^2)$, the classical borderline case
of the Dirichlet energy in two dimensions; again $\|\psi_R\|_{\dot H^1}^2\sim2\pi/\log R$.

### Proof of Corollaries 2 and 3

For $d=1$: $S_0=2$ and $\int_0^R(1+r^2)^{-1/2}dr=\operatorname{arsinh}R$, so
$I_1(R)=2\operatorname{arsinh}R$. Formula (3.1) follows from Fourier inversion:
$\psi_R(x)=(2\pi)^{-1/2}\int_{-R}^R e^{ix\xi}c_R(1+\xi^2)^{-1/2}d\xi$ with
$c_R=\sqrt{2\pi}/(2\operatorname{arsinh}R)$. Then (2.2) gives (3.2), and
$\operatorname{arsinh}R=\log(R+\sqrt{1+R^2})=\log(2R)+o(1)$.
For $d=2$: $S_1=2\pi$ and
$\int_0^R r(1+r^2)^{-1}dr=\tfrac12\log(1+R^2)$, so $I_2(R)=\pi\log(1+R^2)$; Fourier inversion
gives (3.3) and (2.2) gives (3.4). The homogeneous statements follow from (2.8). $\square$

### Corollary 4 (failure of the delta form at $\alpha=d$)

Let $\alpha=d$, let $D_d>0$ and $g>0$. On the dense subspace of $H^{d/2}(\mathbb R^d)$
consisting of functions continuous at $0$ (which contains every $\psi_R$), consider the formal
quadratic expression
$$
q_g(\psi):=D_d\|\psi\|_{\dot H^{d/2}}^2-g|\psi(0)|^2 .
$$
Then
$$
\frac{q_g(\psi_R)}{\|\psi_R\|_{H^{d/2}}^2}\longrightarrow-\infty\qquad(R\to\infty).
\tag{3.5}
$$
Consequently this point perturbation is not form-bounded on the critical form domain: there is
no constant $C$ with $|\psi(0)|^2\le C\|\psi\|_{H^{d/2}}^2$, and no constant $M$ with
$q_g(\psi)\ge-M\|\psi\|_{H^{d/2}}^2$ on that subspace. In particular the quadratic form
$q(\psi)=D_d\langle\psi,(-\Delta)^{d/2}\psi\rangle-g|\psi(0)|^2$ is not defined as a closed
semibounded form on $H^{d/2}(\mathbb R^d)$. This makes explicit the failure at $\alpha=d$
stated in the archived Theorem 12(1).

Indeed, by (2.6) and (2.8), $\|\psi_R\|_{H^{d/2}}^2\to0$,
$\|\psi_R\|_{\dot H^{d/2}}^2\to0$ and $\psi_R(0)=1$, so
$q_g(\psi_R)=D_d\|\psi_R\|_{\dot H^{d/2}}^2-g\to-g<0$, while the denominator tends to $0$;
(3.5) follows. If $q_g(\psi)\ge-M\|\psi\|_{H^{d/2}}^2$, then along $\psi_R$ the left side tends
to $-g<0$ while the right side tends to $0$, a contradiction; and $|\psi(0)|^2\le C\|\psi\|^2$
would contradict $|\psi_R(0)|^2/\|\psi_R\|^2\to+\infty$. $\square$

---

## 4. Cutoff delta well at $\alpha=d$: exact Green function and logarithmic renormalization

The archived report's bound-state formula (6.2) requires $\alpha>d$; at $\alpha=d$ the scalar
Green integral (6.4) diverges logarithmically. The following exact cutoff computation quantifies
this divergence and the associated renormalization.

### Proposition 5 (cutoff Green function)

Let $d\ge1$, $D_d>0$, $E>0$ and $R>0$, and define
$$
G_d^{(R)}(E):=\frac{1}{(2\pi)^d}\int_{|\xi|\le R}\frac{d\xi}{D_d|\xi|^d+E}.
\tag{4.1}
$$
Then
$$
G_d^{(R)}(E)
 =\frac{S_{d-1}}{dD_d(2\pi)^d}\,
   \log\!\left(1+\frac{D_dR^d}{E}\right).
\tag{4.2}
$$
In particular, for fixed $E>0$,
$$
G_d^{(R)}(E)=\frac{S_{d-1}}{D_d(2\pi)^d}\log R+O(1)\longrightarrow+\infty
\qquad(R\to\infty),
\tag{4.3}
$$
so the untruncated Green integral diverges logarithmically at $\alpha=d$.

**Proof.** Using polar coordinates and the substitution $u=D_dr^d/E$,
$$
\begin{aligned}
G_d^{(R)}(E)
&=\frac{S_{d-1}}{(2\pi)^d}\int_0^R\frac{r^{d-1}}{D_dr^d+E}\,dr\\
&=\frac{S_{d-1}}{(2\pi)^d}\frac{1}{dD_d}
  \int_0^{D_dR^d/E}\frac{du}{1+u}
 =\frac{S_{d-1}}{dD_d(2\pi)^d}
  \log\!\left(1+\frac{D_dR^d}{E}\right).
\end{aligned}
$$
Formula (4.3) follows from
$\log(1+D_dR^d/E)=d\log R+\log(D_d/E)+o(1)$. $\square$

### Corollary 6 (cutoff bound-state equation and logarithmic renormalization)

Suppose one imposes the cutoff analogue $1=g\,G_d^{(R)}(E)$ of the archived delta-well consistency
equation (6.4).

1. For fixed $g>0$ and $R>0$ the unique solution $E=E_b^{(R)}(g)>0$ is
   $$
   E_b^{(R)}(g)=
   \frac{D_dR^d}
   {\exp\!\left(\dfrac{dD_d(2\pi)^d}{gS_{d-1}}\right)-1}.
   \tag{4.4}
   $$
   For fixed $g>0$ it grows like
   $E_b^{(R)}(g)\sim D_d e^{-dD_d(2\pi)^d/(gS_{d-1})}R^d$ as $R\to\infty$.
2. To keep a fixed energy $E>0$ as the cutoff is removed, the required bare coupling is
   $$
   g_R(E)=\frac{1}{G_d^{(R)}(E)}
   =\frac{dD_d(2\pi)^d}
     {S_{d-1}\log\!\left(1+D_dR^d/E\right)}
   \sim\frac{D_d(2\pi)^d}{S_{d-1}\log R}\longrightarrow0 .
   \tag{4.5}
   $$
   Thus the critical $\alpha=d$ delta interaction requires logarithmic renormalization of the
   coupling.

3. In the two physical borderline cases:
   - $d=1,\alpha=1$: $G_1^{(R)}(E)=\dfrac{1}{\pi D_1}\log(1+D_1R/E)$ and
     $E_b^{(R)}(g)=\dfrac{D_1R}{e^{\pi D_1/g}-1}$.
   - $d=2,\alpha=2$: $G_2^{(R)}(E)=\dfrac{1}{4\pi D_2}\log(1+D_2R^2/E)$ and
     $E_b^{(R)}(g)=\dfrac{D_2R^2}{e^{4\pi D_2/g}-1}$.

**Proof.** Solving (4.2) for $E$ in $gG_d^{(R)}(E)=1$ gives
$\log(1+D_dR^d/E)=dD_d(2\pi)^d/(gS_{d-1})$, which is (4.4). Equation (4.5) is the reciprocal
of (4.2). The two special cases follow from $S_0=2$ and $S_1=2\pi$. $\square$

This cutoff statement is a scalar resolvent computation; it does not assert uniqueness of a
self-adjoint extension at $\alpha=d$. It shows exactly what fails in the archived formula (6.2)
at the boundary: the Green integral diverges as $\log R$, so a fixed bare coupling produces a
cutoff-scale energy, while a fixed energy requires a logarithmically vanishing coupling.

---

## 5. Verification

The deterministic script `verify.py` (saved output in `verification_output.txt`) performs the
following checks using adaptive one-dimensional quadrature and closed formulas only:

1. numerical evaluation of $I_d(R)$ versus the exact formulas for $d=1,2,3$
   ($I_1=2\operatorname{arsinh}R$, $I_2=\pi\log(1+R^2)$,
   $I_3=4\pi(\operatorname{arsinh}R-R/\sqrt{1+R^2})$) to relative error $<10^{-11}$;
2. the two-sided logarithmic bounds (2.4) for $d=1,\dots,5$ and several $R$;
3. the normalization $\psi_R(0)=1$ and the exact norm identity (2.2), including the real-space
   formulas (3.1) and (3.3);
4. monotone decay and the sharp asymptotic rate (2.6), including the two-sided bounds at
   $R=10^6$ and the limiting constant $C_d$;
5. decay of the homogeneous energy (2.8) and its ratio to the inhomogeneous norm;
6. the sharp band-limited inequality (2.3): equality for $\psi_R$ and strict inequality for
   independent band-limited test profiles;
7. the cutoff Green formula (4.2) for $d=1,2,3$ and the cutoff bound-state formulas (4.4)--(4.5),
   including the limiting $g_R(E)\log R$ constant;
8. a cross-check of the archived $\alpha>d$ bound-state formula (6.2) against the values recorded
   in the archived report.

Numerical evidence only corroborates the analytic proof; all inequalities used in the proof are
established in Sections 2--4.

---

## 6. Relation to prior results, scope, and limitations

- **Archived input.** `.ultramath/smy3ieoz7/m6/report.md`, Theorem 12 and Open Point 3: point
  evaluation on $H^{\alpha/2}(\mathbb R^d)$ is bounded iff $\alpha>d$, with the explicit bound
  state (6.2) for $d=1$, $1<\alpha\le2$. The present note supplies the omitted explicit
  borderline counterexample at $\alpha=d$, plus the exact cutoff resolvent at the boundary.
- **Classical input.** Only elementary Fourier inversion, Plancherel, Cauchy--Schwarz, polar
  coordinates and the surface-area formula are used; no external theorem beyond standard
  Sobolev-space definitions is needed. The failure of $H^{d/2}\hookrightarrow C_0$ is proved here
  directly by (2.1)--(2.8), so no literature-priority claim is made.
- **Scope.** The result is for the free fractional Laplacian on $\mathbb R^d$ and the point
  delta perturbation. It does not treat interacting many-body systems, real-time paths,
  time-fractional derivatives, or the classification of renormalized self-adjoint extensions at
  $\alpha=d$; those remain outside this note.
- **No numerical substitution.** The verification script checks identities and rates; the
  proofs are analytic and self-contained.
