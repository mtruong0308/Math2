# Homogeneous solutions of the critical fractional Coulomb equation: complete spherical-harmonic classification in the strip $1-d<\nu<1$

**Member:** m1, swarm `smy57rz97`, direction `d9`.
**Target:** remaining open point (iii) of the accepted report of `smy54xc8w/m7` (Remark 7.4, also §7 item 3 of `smy530777/m5`): *"Uniqueness among all homogeneous distributional solutions with angular dependence. Proposition 1 classifies homogeneous radial power profiles. A spherical-harmonic analysis of all homogeneous solutions of $H_cu=0$ is not attempted."*
**Status:** complete, self-contained proofs of all statements below, with explicit constants; deterministic numerical verification in `verify.py`, saved output in `verify_output.txt` (ends in `ALL CHECKS PASSED`). No literature-priority claim is made. Archived inputs are quoted and identified in `sources.md`; no archived result is re-proved as the main claim.

---

## 0. Result in one page

Let $d\ge 2$ and $\kappa>0$. As in the archived reports `smy530777/m5` and `smy54xc8w/m7`, put
$$
T_1:=(-\Delta)^{1/2},\qquad
\mathsf C_{d,1}:=2\,\frac{\Gamma\!\left(\frac{d+1}{4}\right)^2}{\Gamma\!\left(\frac{d-1}{4}\right)^2},
\qquad
\lambda_c(\kappa):=\kappa\,\mathsf C_{d,1},
\qquad
H_c:=\kappa\,T_1-\frac{\lambda_c(\kappa)}{|x|}.
\tag{0.1}
$$
Here $T_1$ is the Fourier multiplier $|\xi|$ on $\mathbb R^d$; on $\mathbb R^d\setminus\{0\}$ it is also given by the principal-value integral
$$
T_1 f(x)=C^\ast_{d,1}\ \mathrm{PV}\!\int_{\mathbb R^d}\frac{f(x)-f(y)}{|x-y|^{d+1}}\,dy ,
\qquad C^\ast_{d,1}:=\frac{\Gamma\!\left(\frac{d+1}{2}\right)}{\pi^{(d+1)/2}} .
\tag{0.2}
$$

**Admissible class.** Fix $\nu\in(1-d,1)$. A function $u\in L^1_{\mathrm{loc}}(\mathbb R^d)$ is *homogeneous of degree $\nu$* if $u(\lambda x)=\lambda^\nu u(x)$ for a.e. $x$ and all $\lambda>0$. For such $u$ both $u$ and $|x|^{-1}u$ are locally integrable, and the distribution $T_1u$ is well defined by the absolutely convergent pairing
$$
\langle T_1u,\varphi\rangle :=\int_{\mathbb R^d} u(x)\,T_1\varphi(x)\,dx ,
\qquad \varphi\in C_c^\infty(\mathbb R^d),
\tag{0.3}
$$
because $|T_1\varphi(x)|\le C_\varphi(1+|x|)^{-d-1}$ (Lemma 2.2). Thus $H_cu=0$ in $\mathcal D'(\mathbb R^d)$ is a genuine identity of locally integrable functions of homogeneity $\nu-1$. This is the maximal homogeneity range in which both terms of $H_cu$ are canonical locally integrable functions (§6 item 1). Every homogeneous distribution of degree $\nu>-d$ is such a function, so the class contains **all** homogeneous distributional solutions in the strip.

Let $H_l$ be the space of spherical harmonics of degree $l\ge 0$ on $S^{d-1}$, and define, for $l\ge0$,
$$
c_l(\nu):=2\,\frac{\Gamma\!\left(\frac{l+d+\nu}{2}\right)\Gamma\!\left(\frac{l+1-\nu}{2}\right)}
{\Gamma\!\left(\frac{l+d+\nu-1}{2}\right)\Gamma\!\left(\frac{l-\nu}{2}\right)},
\qquad
\nu_c:=\frac{1-d}{2},
\qquad
T_l:=c_l(\nu_c)=2\left[\frac{\Gamma\!\left(\frac{2l+d+1}{4}\right)}{\Gamma\!\left(\frac{2l+d-1}{4}\right)}\right]^2 .
\tag{0.4}
$$
Thus $T_0=c_0(\nu_c)=\mathsf C_{d,1}$. The function $c_l$ is the Mellin symbol of $T_1$ on the harmonic $r^\nu Y_l$: $T_1(r^\nu Y_l)=c_l(\nu)\,r^{\nu-1}Y_l$ (Lemma 2.1).

Define
$$
L(d):=\max\Bigl(\{0\}\cup\bigl\{l\ge1:\ c_l(1)<\mathsf C_{d,1}\bigr\}\Bigr).
\tag{0.5}
$$
One has $L(d)\ge1$ for every $d\ge2$ (because $c_1(1)=0$), and $L(d)<\infty$ (because $c_l(1)\to\infty$). For $1\le l\le L(d)$ let $\nu_l$ be the unique solution in $(\nu_c,1)$ of $c_l(\nu)=\mathsf C_{d,1}$ (Lemma 3.4), and put $m_l:=2\nu_c-\nu_l=(1-d)-\nu_l$.

> **Theorem 0.1 (complete spherical-harmonic classification).** Let $d\ge2$, $\kappa>0$, $1-d<\nu<1$, and let $u\in L^1_{\mathrm{loc}}(\mathbb R^d)$ be nonzero and homogeneous of degree $\nu$. Then $u$ solves $H_cu=0$ in $\mathcal D'(\mathbb R^d)$ if and only if
> $$
> u(x)=c\,r^\nu Y_l(\theta),\qquad r=|x|,\ \theta=x/r,\quad c\in\mathbb C\setminus\{0\},\quad Y_l\in H_l\setminus\{0\},
> $$
> for a pair $(\nu,l)$ in the finite set
> $$
> \mathcal S_d:=\{(\nu_c,0)\}\ \cup\ \bigl\{(\nu_l,l):1\le l\le L(d)\bigr\}\ \cup\ \bigl\{(m_l,l):1\le l\le L(d),\ \nu_l<0\bigr\}.
> \tag{0.6}
> $$
> The numbers $\nu$ attached to distinct pairs of $\mathcal S_d$ are pairwise distinct; in particular every nonzero homogeneous solution in the strip is a scalar multiple of a *single* spherical harmonic.

The main structural facts behind (0.6) are the Euler product identity and its monotonicity (Theorem 3.1 and Lemma 3.2):
$$
c_l(\nu_c+t)=T_l\prod_{n=0}^{\infty}\frac{1-\dfrac{t^2}{b_n^2}}{1-\dfrac{t^2}{(b_n+1)^2}},
\qquad b_n:=\frac{2l+d-1}{2}+2n,
\tag{0.7}
$$
which shows that $c_l(\nu_c+\cdot)$ is even in $t$ and, on every component where it is positive, strictly decreasing in $t>0$.

### Corollaries

**Corollary 0.2 (uniqueness at the critical degree).** Among homogeneous solutions of the critical degree $\nu=\nu_c=(1-d)/2$ the solution space is one-dimensional, spanned by $|x|^{-(d-1)/2}$; that is, $\mathcal S_d\cap\{\nu=\nu_c\}=\{(\nu_c,0)\}$. Indeed $c_l(\nu_c)=T_l>T_0=\mathsf C_{d,1}$ for every $l\ge1$ (Lemma 3.3).

**Corollary 0.3 (uniqueness fails; explicit nonradial homogeneous solutions).** For every $d\ge2$ the index $l=1$ contributes the root $\nu_1\in(\nu_c,1)$ of $c_1(\nu)=\mathsf C_{d,1}$, and $u(x)=r^{\nu_1}Y_1(\theta)$ solves $H_cu=0$ for every $Y_1\in H_1$. Numerically certified values (10 digits) are
$$
\begin{array}{c|ccccc}
d&2&3&4&5&6\\ \hline
\nu_1&0.8728337342&0.6521885156&0.3975781305&0.1214268440&-0.1712374294
\end{array}
$$
For instance at $d=3$ (where $\mathsf C_{3,1}=2/\pi$ and $\nu_c=-1$) the function
$$
u(x)=|x|^{0.6521885156\ldots}\,\cos\theta_3
$$
is a nonradial homogeneous solution of $H_cu=0$ (it is a growing profile, $u=|x|^{-\beta}Y_1$ with $\beta=-0.6521885156\ldots$ in the notation $|x|^{-\beta}$). A solution of the decaying type $u=|x|^{-\beta}Y_1$ with $0<\beta<d-1$ (the exponent range of archived Proposition 1, `smy530777/m5`) requires $\nu=-\beta\in(1-d,0)$; for $l=1$ this happens precisely when $\nu_1<0$, which is the case for $6\le d\le12$ (e.g. $d=6$: $\nu_1=-0.1712374294\ldots$, $\beta=0.1712374294\ldots\in(0,5)$), and there are then two nonradial degrees $l=1$ solutions, $\nu_1$ and its mirror $m_1=(1-d)-\nu_1$. Thus the radial uniqueness of archived Proposition 1 does not extend beyond radial profiles: already in its exponent range there are nonradial homogeneous solutions.

**Corollary 0.4 (count).** The number of distinct degrees $\nu$ realized by nonzero homogeneous solutions in the strip is
$$
1+L(d)+\#\{1\le l\le L(d):\nu_l<0\}.
\tag{0.8}
$$

---

## 1. Setting, archived inputs, and the precise open point

### 1.1 Archived inputs (quoted, not reproved)

From the accepted report `smy530777/m5` (ii/m5):

* the definitions (0.1) of $\mathsf C_{d,1}$, $\lambda_c(\kappa)$ and of the critical operator $H_c=\kappa T_1-\lambda_c(\kappa)/|x|$, $d\ge2$;
* the **radial symbol formula** (their (2.x), Lemma 2): for $d\ge2$, $0<\beta<d-1$,
  $$
  T_1|x|^{-\beta}=c_d(\beta)\,|x|^{-\beta-1},\qquad
  c_d(\beta)=2\,\frac{\Gamma\!\left(\frac{d-\beta}{2}\right)\Gamma\!\left(\frac{\beta+1}{2}\right)}
  {\Gamma\!\left(\frac{d-\beta-1}{2}\right)\Gamma\!\left(\frac{\beta}{2}\right)};
  \tag{1.1}
  $$
* their **Lemma 3** (shape of $c_d$): $c_d$ is positive and smooth on $(0,d-1)$, symmetric about $\beta_0=(d-1)/2$, and unimodal with $\max c_d=c_d(\beta_0)=\mathsf C_{d,1}$;
* their **Proposition 1**: for $d\ge2$, $\kappa>0$, $\lambda>0$ and $0<\beta<d-1$, the distribution $u_\beta(x)=|x|^{-\beta}$ satisfies $(\kappa T_1-\lambda/|x|)u_\beta=0$ in $\mathcal S'(\mathbb R^d)$ if and only if $\lambda=\kappa c_d(\beta)$; at $\lambda=\lambda_c(\kappa)$ the only such exponent is $\beta_0=(d-1)/2$;
* the **zero-energy resonance** at exponent $\beta_0=(d-1)/2$ (their §3).

From the accepted report `smy54xc8w/m7` (iii/m7), Remark 7.4, and `smy530777/m5`, §7 item 3: the **open point** is a spherical-harmonic analysis of *all* homogeneous solutions of $H_cu=0$, in particular whether the radial profile is the only homogeneous distributional solution.

Identifications of notation: a radial profile $|x|^{-\beta}$ of [ii/m5] has homogeneity degree $\nu=-\beta$ in our convention, and
$$
c_0(\nu)=c_d(-\nu),\qquad \nu\in(1-d,0),
\tag{1.2}
$$
so (1.1) and (0.4) agree at $l=0$.

### 1.2 What is new here

1. The **Mellin symbol on higher harmonics** $T_1(r^\nu Y_l)=c_l(\nu)r^{\nu-1}Y_l$ (Lemma 2.1), its explicit gamma form (0.4) and its elementary identities (Lemma 2.3: Kelvin symmetry, the composition law $c_l(\nu)c_l(\nu-1)=$ symbol of $-\Delta$, vanishing at harmonic polynomials, the 1-dimensional closed form $-\nu\tan(\pi\nu/2)$).
2. The **Euler product identity** (0.7) (Theorem 3.1) and the **monotonicity lemma** (Lemma 3.2); strict $l$-monotonicity (Lemma 3.3).
3. The **complete classification** Theorem 0.1 and Corollaries 0.2--0.4, including explicit nonradial homogeneous solutions, which disprove uniqueness in the sense of the open point.

---

## 2. The Mellin symbol on homogeneous spherical harmonics

### Lemma 2.1 (Mellin symbol of $T_1$ on $r^\nu Y_l$)

Let $d\ge1$, $l\ge0$ and $Y_l\in H_l$, $Y_l\not\equiv0$.

(a) For every $\nu$ with $1-d<\nu<1$,
$$
T_1\bigl(r^\nu Y_l\bigr)=c_l(\nu)\,r^{\nu-1}Y_l
\qquad\text{in }\mathcal D'(\mathbb R^d),
\tag{2.1}
$$
with $c_l(\nu)$ given by (0.4).

(b) The constant satisfies
$$
c_l(\nu)=\frac{K_l(\nu)}{K_l(\nu-1)},\qquad
K_l(\nu):=2^{\nu+d}\pi^{d/2}\frac{\Gamma\!\left(\frac{l+\nu+d}{2}\right)}{\Gamma\!\left(\frac{l-\nu}{2}\right)} .
\tag{2.2}
$$

#### Proof

*Step 1: existence of the constant.* For $1-d<\nu<1$ the function $u=r^\nu Y_l$ belongs to $L^1_{\mathrm{loc}}$ because $\nu>-d$; by Lemma 2.2 below the pairing (0.3) is absolutely convergent, and $T_1u$ is a distribution. Both $T_1$ and multiplication by $|x|^{-1}$ commute with dilations: for $\varphi_\lambda(x):=\varphi(x/\lambda)$ one has $T_1(\varphi_\lambda)=\lambda^{-1}(T_1\varphi)_\lambda$, hence
$\langle T_1u,\varphi_\lambda\rangle=\lambda^{\nu-1}\langle T_1u,\varphi\rangle$ and similarly for $|x|^{-1}u$; so $T_1u$ is homogeneous of degree $\nu-1$. Since $\nu-1>-d$, every homogeneous distribution of degree $\nu-1$ is a locally integrable function: $T_1(r^\nu Y)(r\theta)=r^{\nu-1}(L_lY)(\theta)$ for a linear map $L_l:H_l\to L^1(S^{d-1})$. For $R\in SO(d)$ and $(U_Rf)(x):=f(Rx)$ one has $T_1(U_Ru)=U_R(T_1u)$ because the kernel $|x-y|^{-d-1}$ in (0.2) is rotation invariant; thus $L_l$ commutes with the action of $SO(d)$ on $H_l$ and its image lies in $H_l$ (the isotypic component of degree $l$). Since the representation of $SO(d)$ on $H_l$ is irreducible, Schur's lemma gives $L_l=c_l(\nu)\,\mathrm{id}$ for a scalar $c_l(\nu)\in\mathbb C$. This gives (2.1).

*Step 2: value of the constant.* We use the classical Fourier transform of homogeneous functions (Stein--Weiss; Gelfand--Shilov). With $\widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx$, for $-d<\operatorname{Re}\nu<0$ and $Y_l\in H_l$,
$$
\widehat{r^\nu Y_l}(\xi)
=\varepsilon_l\,K_l(\nu)\,|\xi|^{-d-\nu}\,Y_l(\xi/|\xi|),
\tag{2.3}
$$
where $K_l(\nu)$ is (2.2) and $\varepsilon_l$ is a phase depending only on $l$ and on the normalization convention for $Y_l$ (for real $Y_l$, $\varepsilon_l\in\{\pm1,\pm i\}$; it is the same for all $\nu$). Since $T_1$ is the Fourier multiplier $|\xi|$,
$$
|\xi|\widehat{r^\nu Y_l}(\xi)
=\varepsilon_l K_l(\nu)|\xi|^{1-d-\nu}Y_l(\xi/|\xi|)
=\frac{K_l(\nu)}{K_l(\nu-1)}\,\varepsilon_l K_l(\nu-1)|\xi|^{1-d-\nu}Y_l(\xi/|\xi|)
=\frac{K_l(\nu)}{K_l(\nu-1)}\widehat{r^{\nu-1}Y_l}(\xi),
$$
because $\nu-1\in(-d,-1)\subset(-d,0)$ and $K_l(\nu-1)\neq0$ for $\nu\in(-d,0)$: the zeros of $K_l$ are at $\nu=l+2k\ge0$ and the poles at $\nu=-l-d-2k\le-d$. Taking inverse Fourier transforms gives (2.1) for $\nu\in(-d,0)$, hence on $(1-d,0)$ (in that range $\nu-1\in(-d,-1)$ is locally integrable, so no distribution-theoretic subtlety arises).

*Step 3: extension to $\nu\in[0,1)$.* The right side of (2.1), $\nu\mapsto c_l(\nu)r^{\nu-1}Y_l$, is holomorphic in $\nu$ on the strip $1-d<\nu<1$: $K_l(\nu)$ has no pole in $\nu>-d$, $K_l(\nu-1)$ has no zero or pole for $1-d<\nu<1$ (zeros at $\nu=l+1+2k\ge1$; poles at $\nu=1-l-d-2k\le 1-d$), and $\nu\mapsto r^{\nu-1}\in L^1_{\mathrm{loc}}$ is holomorphic for $\nu>1-d$. The left side is holomorphic in $\nu$ on the same strip because for $\varphi\in C_c^\infty$ the function $\nu\mapsto\langle T_1(r^\nu Y_l),\varphi\rangle=\int r^\nu Y_l(\theta)\,T_1\varphi\,dx$ is a convergent integral with an integrable majorant (Lemma 2.2) on compact subsets of the strip, hence holomorphic by dominated convergence. Two holomorphic $\mathcal D'$-valued functions that agree on the interval $(1-d,0)$ agree on the connected strip. This proves (2.1) on $1-d<\nu<1$. $\square$

### Lemma 2.2 (decay of $T_1\varphi$; well-definedness of the pairing)

Let $\varphi\in C_c^\infty(\mathbb R^d)$ with $\operatorname{supp}\varphi\subset B_R$. Then
$$
|T_1\varphi(x)|\le C_\varphi\,(1+|x|)^{-d-1},\qquad x\in\mathbb R^d,
\tag{2.4}
$$
for a constant $C_\varphi$ depending only on $\varphi,d$. Consequently, for every $1-d<\nu<1$ and every $u\in L^1_{\mathrm{loc}}(\mathbb R^d)$ homogeneous of degree $\nu$, the integral (0.3) converges absolutely.

#### Proof

For $|x|\ge2R$ one has $\varphi(x)=0$ and $|x-y|\ge|x|/2$ for $y\in B_R$, so by (0.2)
$$
|T_1\varphi(x)|\le C^\ast_{d,1}\int_{B_R}\frac{|\varphi(y)|}{|x-y|^{d+1}}dy
\le C^\ast_{d,1}2^{d+1}|x|^{-d-1}\|\varphi\|_{L^1}.
$$
For $|x|\le 2R$, split the principal-value integral on $|x-y|\le1$ and $|x-y|>1$: on the first region subtract the first-order Taylor term, $|\varphi(x)-\varphi(y)+\nabla\varphi(x)\cdot(x-y)|\le\frac12\|D^2\varphi\|_\infty|x-y|^2$ (which is legitimate because $\int_{|z|\le1}z|z|^{-d-1}dz=0$ by oddness), giving an integrand bounded by $\frac12\|D^2\varphi\|_\infty|x-y|^{1-d}$ with finite integral $\int_{|z|\le1}|z|^{1-d}dz<\infty$; on the second region the integrand is bounded by $2\|\varphi\|_\infty|x-y|^{-d-1}$, whose integral over $\{|z|>1\}$ is finite. This gives (2.4) on $|x|\le2R$.

For the second claim, write $u(r\theta)=r^\nu g(\theta)$ with $g\in L^1(S^{d-1})$ (this follows from $u\in L^1_{\mathrm{loc}}$ and homogeneity: $\int_{B_1}|u|=\frac{1}{\nu+d}\int_{S^{d-1}}|g|$). Then, using (2.4),
$$
\int_{\mathbb R^d}|u(x)T_1\varphi(x)|\,dx
\le C\int_{S^{d-1}}|g|\int_0^1 r^{\nu+d-1}dr + C_\varphi\int_{S^{d-1}}|g|\int_1^\infty r^{\nu-2}dr<\infty,
$$
because $\nu+d>1$ and $\nu<1$. $\square$

### Lemma 2.3 (elementary identities)

Let $c_l(\nu)$ be given by (0.4), $K_l$ by (2.2). Then, as meromorphic functions of $\nu$:

1. *(Kelvin symmetry)* $c_l(\nu)=c_l(1-d-\nu)$; equivalently $c_l(\nu_c+t)=c_l(\nu_c-t)$.
2. *(Composition law)* $c_l(\nu)\,c_l(\nu-1)=-(\nu-l)(\nu+l+d-2)$, the Mellin symbol of $-\Delta$ on $r^\nu Y_l$.
3. *(Harmonic polynomials)* $c_l(l)=0$ for all $l\ge0$; $c_0(0)=0$.
4. *(One-dimensional closed form)* for $d=1$, $l=0$: $c_0(\nu)=-\nu\tan(\pi\nu/2)$.
5. *(Effective parameter)* with $m:=2l+d$ and $\nu=\nu_c+t$,
   $$
   c_l(\nu_c+t;d)=2\,\frac{\Gamma\!\left(\frac{m+1+2t}{4}\right)\Gamma\!\left(\frac{m+1-2t}{4}\right)}
   {\Gamma\!\left(\frac{m-1+2t}{4}\right)\Gamma\!\left(\frac{m-1-2t}{4}\right)},
   \tag{2.5}
   $$
   which depends on $(l,d)$ only through $m=2l+d$. In particular $T_l=c_l(\nu_c)=\mathsf C_{2l+d,1}$.
6. *(Strict monotonicity in $l$)* for every fixed $\nu\in(1-d,1)$ one has $c_0(\nu)<c_1(\nu)<c_2(\nu)<\cdots$ (all finite); in particular $T_0<T_1<T_2<\cdots$.

#### Proof

(1) Substitute $\nu\mapsto1-d-\nu$: the numerator arguments become $(l+1-\nu)/2$ and $(l+d+\nu)/2$, the denominator arguments $(l-\nu)/2$ and $(l+d+\nu-1)/2$; the two multisets coincide. (2) Multiply and cancel:
$$
c_l(\nu)c_l(\nu-1)=4\frac{\Gamma\left(\frac{l+d+\nu}{2}\right)\Gamma\left(\frac{l+2-\nu}{2}\right)}
{\Gamma\left(\frac{l-\nu}{2}\right)\Gamma\left(\frac{l+d+\nu-2}{2}\right)},
$$
and use $\Gamma(\frac{l+d+\nu}{2})=\frac{l+d+\nu-2}{2}\Gamma(\frac{l+d+\nu-2}{2})$ and $\Gamma(\frac{l+2-\nu}{2})=\frac{l-\nu}{2}\Gamma(\frac{l-\nu}{2})$. (3) At $\nu=l$ the denominator factor $\Gamma((l-\nu)/2)$ has a pole. (4) Use $\Gamma(\frac{1+\nu}{2})\Gamma(\frac{1-\nu}{2})=\pi/\cos(\pi\nu/2)$ and $\Gamma(\frac{\nu}{2})\Gamma(-\frac{\nu}{2})=-\frac{2\pi}{\nu\sin(\pi\nu/2)}$. (5) Immediate substitution. (6) Write
$$
c_l(\nu)=2\,\frac{\Gamma\!\left(\frac{l+d+\nu}{2}\right)}{\Gamma\!\left(\frac{l+d+\nu-1}{2}\right)}
\cdot\frac{\Gamma\!\left(\frac{l+1-\nu}{2}\right)}{\Gamma\!\left(\frac{l-\nu}{2}\right)} .
$$
Each factor is of the form $y\mapsto\Gamma(y+\frac12)/\Gamma(y)$ evaluated at $y=(l+d+\nu-1)/2$ and $y=(l-\nu)/2$; since $\frac{d}{dy}\log\frac{\Gamma(y+1/2)}{\Gamma(y)}=\psi(y+\tfrac12)-\psi(y)>0$ (the digamma function $\psi$ is strictly increasing on $(0,\infty)$), both factors are strictly increasing in $l$ wherever their arguments are positive. For $\nu\in(1-d,0]$ both arguments are $\ge0$ already at $l=0$ (with $y=0$ interpreted by continuity, where $\Gamma(y+\frac12)/\Gamma(y)=0$), and $c_0(\nu)<c_1(\nu)<\cdots$ follows by strict monotonicity of the product. For $\nu\in(0,1)$ a direct sign check gives $c_0(\nu)<0$ (numerator $\Gamma((d+\nu)/2)\Gamma((1-\nu)/2)>0$, denominator $\Gamma((d+\nu-1)/2)\Gamma(-\nu/2)<0$) and $c_1(\nu)>0$ (all four gamma factors positive), while $c_1<c_2<\cdots$ by the same monotonicity. $\square$

---

## 3. Euler product, monotonicity, and the root structure

### Theorem 3.1 (Euler product identity)

Let $l\ge0$, $d\ge1$, $\nu=\nu_c+t$ with $\nu_c=(1-d)/2$. Put
$$
b_n:=2l+d-1\ \Big/\ 2\;+\;2n = \frac{2l+d-1}{2}+2n,\qquad n=0,1,2,\dots
\tag{3.1}
$$
and $T_l=c_l(\nu_c)$ as in (0.4). Then, as meromorphic functions of $t$,
$$
\boxed{\;c_l(\nu_c+t)=T_l\prod_{n=0}^{\infty}\frac{1-\dfrac{t^2}{b_n^2}}{1-\dfrac{t^2}{(b_n+1)^2}}\;}
\tag{3.2}
$$
the product converging absolutely and locally uniformly on $\mathbb C\setminus\{\pm b_n,\pm(b_n+1):n\ge0\}$.

#### Proof

Use the Weierstrass product $\frac{1}{\Gamma(z)}=ze^{\gamma z}\prod_{n\ge1}(1+\frac zn)e^{-z/n}$ twice to obtain, for $z\notin\{0,-1,-2,\dots\}$ and $a\in\mathbb C$,
$$
\frac{\Gamma(z+a)\Gamma(z-a)}{\Gamma(z)^2}
=\prod_{n=0}^{\infty}\left(1-\frac{a^2}{(z+n)^2}\right)^{-1}.
\tag{3.3}
$$
Indeed the exponentials and the factor $e^{2\gamma z}$ cancel, and one is left with
$\frac{z^2}{z^2-a^2}\prod_{n\ge1}\frac{(n+z)^2}{(n+z)^2-a^2}=\prod_{n\ge0}\bigl(1-\frac{a^2}{(z+n)^2}\bigr)^{-1}$.
By (2.5) with $m=2l+d$,
$$
c_l(\nu_c+t)=2\,\frac{\Gamma(A+t/2)\Gamma(A-t/2)}{\Gamma(B+t/2)\Gamma(B-t/2)},
\qquad A:=\frac{m+1}{4},\quad B:=\frac{m-1}{4}=A-\frac12 .
$$
Applying (3.3) with $(z,a)=(A,t/2)$ and $(z,a)=(B,t/2)$,
$$
c_l(\nu_c+t)=2\frac{\Gamma(A)^2}{\Gamma(B)^2}\prod_{n=0}^\infty
\frac{1-\frac{(t/2)^2}{(B+n)^2}}{1-\frac{(t/2)^2}{(A+n)^2}}
=T_l\prod_{n=0}^\infty\frac{1-\frac{t^2}{(2B+2n)^2}}{1-\frac{t^2}{(2A+2n)^2}},
$$
using $T_l=2\Gamma(A)^2/\Gamma(B)^2$ (which is (0.4) since $A=(2l+d+1)/4$, $B=(2l+d-1)/4$) and $2A=2B+1$; finally $2B+2n=\frac{2l+d-1}{2}+2n=b_n$ and $2A+2n=b_n+1$. $\square$

### Lemma 3.2 (monotonicity in $t$)

Let $t>0$ with $t\notin\{b_n,b_n+1:n\ge0\}$. Then
$$
\frac{d}{dt}\log\bigl|c_l(\nu_c+t)\bigr|
=-2t\sum_{n=0}^{\infty}\frac{2b_n+1}{\bigl((b_n+1)^2-t^2\bigr)\bigl(b_n^2-t^2\bigr)} .
\tag{3.4}
$$
Consequently:
* for $0<t<b_0$ one has $(b_n+1)^2-t^2>0$ and $b_n^2-t^2>0$ for all $n\ge0$, so every numerator in the sum of (3.4) is positive and the log-derivative is negative: $c_l(\nu_c+t)$ is strictly decreasing on $(0,b_0)$;
* for every $k\ge0$ and $t\in(b_k+1,b_{k+1})$ one has $(b_n+1)^2-t^2<0$ and $b_n^2-t^2<0$ for $n\le k$, and both $>0$ for $n\ge k+1$; the product $((b_n+1)^2-t^2)(b_n^2-t^2)$ is positive for every $n$, so again every term of the sum in (3.4) is positive and the log-derivative is strictly negative. On these intervals $c_l(\nu_c+t)>0$, and it decreases from $+\infty$ (as $t\downarrow b_k+1$) to $0$ (as $t\uparrow b_{k+1}$).

#### Proof

Differentiating (3.2) termwise (justified by local uniform convergence),
$$
\frac{d}{dt}\log\left|\frac{1-t^2/b_n^2}{1-t^2/(b_n+1)^2}\right|
=\frac{-2t/b_n^2}{1-t^2/b_n^2}-\frac{-2t/(b_n+1)^2}{1-t^2/(b_n+1)^2}
=\frac{2t}{(b_n+1)^2-t^2}-\frac{2t}{b_n^2-t^2},
$$
and $\frac{1}{(b_n+1)^2-t^2}-\frac{1}{b_n^2-t^2}=-\frac{2b_n+1}{((b_n+1)^2-t^2)(b_n^2-t^2)}$. The sign statements follow immediately. The sign of $c_l(\nu_c+t)$ on $(b_k+1,b_{k+1})$: in (3.2) the numerator factors are negative for $n\le k$ and positive for $n\ge k+1$ ($k+1$ negative factors); the denominator factors are negative for $n\le k$ and positive for $n\ge k+1$ ($k+1$ negative factors), so the quotient is positive. The limits follow from the zero at $t=b_{k+1}$ (factor $n=k+1$ of the numerator) and the pole at $t=b_k+1$ (factor $n=k$ of the denominator). $\square$

### Lemma 3.3 ($l$-monotonicity and comparison with $\mathsf C_{d,1}$)

For every fixed $\nu\in(1-d,1)$, $l\mapsto c_l(\nu)$ is strictly increasing (where finite); in particular
$$
T_0=\mathsf C_{d,1}<T_1<T_2<\cdots,\qquad T_l=\mathsf C_{2l+d,1}.
\tag{3.5}
$$

This is Lemma 2.3(6),(5).

### Lemma 3.4 (root structure on the strip)

Fix $d\ge2$ and $l\ge0$. Write $\nu=\nu_c+t$, $b_0=\frac{2l+d-1}{2}=l-\nu_c$.

(a) $c_0$ is even about $\nu_c$, $c_0\le \mathsf C_{d,1}$ on $(1-d,1)$ with equality only at $\nu=\nu_c$, and $c_0(0)=0$. Hence $c_0(\nu)=\mathsf C_{d,1}$ has the unique solution $\nu=\nu_c$ in the strip.

(b) For $l\ge1$ the function $c_l$ has no zero and no pole in the strip $(1-d,1)$, is positive there, even about $\nu_c$, and strictly decreasing in $t>0$ on $(0,b_0)=(0,l-\nu_c)$; it maps $(\nu_c,l)$ onto $(0,T_l)$.

(c) Let $l\ge1$. Then $c_l(\nu)=\mathsf C_{d,1}$ has a solution in $(\nu_c,1)$ if and only if $c_l(1)<\mathsf C_{d,1}$; then the solution $\nu_l$ is unique, and $\nu_l\in(\nu_c,1)$. There is an additional solution in $(1-d,\nu_c)$ if and only if $\nu_l<0$, and then it equals $m_l=2\nu_c-\nu_l\in(1-d,\nu_c)$. There are no other solutions in the strip.

#### Proof

The zeros of $c_l$ are at $\nu=l+2k$ and $\nu=1-l-d-2k$ ($k\ge0$), its poles at $\nu=l+1+2k$ and $\nu=-l-d-2k$ ($k\ge0$); this follows directly from (0.4) and the pole set of $\Gamma$. For $l\ge1$ all zeros lie at $\nu\ge1$ or $\nu\le-d<1-d$ and all poles at $\nu\ge2$ or $\nu\le-d<1-d$, so $c_l$ is smooth and, being positive at $\nu_c$ ($c_l(\nu_c)=T_l>0$), positive throughout the strip. For $l=0$ the zeros in the strip are $\nu=0$; the poles are $\nu\ge1$ and $\nu\le-d$; and $c_0(\nu_c)=\mathsf C_{d,1}$.

(a) By Lemma 2.3(1) (or directly from (3.2)), $c_0(\nu_c+t)$ is even in $t$; by Lemma 3.2 it is strictly decreasing for $0<t<b_0=\frac{d-1}{2}$ (note $\nu_c+b_0=0$), hence strictly increasing on $(-b_0,0)$. Moreover $\lim_{\nu\to0}c_0(\nu)=0$ (the factor $\Gamma((1-\nu)/2)/\Gamma(-\nu/2)$ tends to $0$ because $\Gamma(1/2)$ is finite and $\Gamma(-\nu/2)$ has a pole at $\nu=0$), so $c_0$ is positive on $(1-d,0)$ and vanishes at $0$. On $(0,1)$ one has $\Gamma((1-\nu)/2)>0$, $\Gamma((d+\nu)/2)/\Gamma((d+\nu-1)/2)>0$ and $\Gamma(-\nu/2)<0$ (as $-\nu/2\in(-\frac12,0)$), so $c_0(\nu)<0$ there. Therefore $c_0\le \mathsf C_{d,1}$ on $(1-d,1)$ with equality only at $\nu=\nu_c$.

(b) Immediate from the zero/pole analysis and Lemma 3.2: the component of the regular set containing $t=0$ is $(0,b_0)$ and $c_l$ decreases there from $T_l$ to $c_l(l)=0$.

(c) Since $1\le l$, the interval $(\nu_c,1)\subset(\nu_c,l]$. By (b), $c_l$ decreases strictly from $T_l>\mathsf C_{d,1}$ to $c_l(1)\ge0$ on $(\nu_c,1)$. A root exists iff $c_l(1)<\mathsf C_{d,1}$, and then it is unique. On $(1-d,\nu_c)$ use the evenness $c_l(\nu)=c_l(2\nu_c-\nu)$ with $2\nu_c-\nu\in(\nu_c,2\nu_c-(1-d))=(\nu_c,0)\subset(\nu_c,1)$: the roots in $(1-d,\nu_c)$ are the mirrors of the roots in $(\nu_c,0)$. Since $c_l$ is strictly decreasing on $(\nu_c,1)$, there is a root in $(\nu_c,0)$ iff $c_l(0)>\mathsf C_{d,1}$, iff (as $c_l(\nu_l)=\mathsf C_{d,1}$ with $\nu_l$ the root in $(\nu_c,1)$) $\nu_l<0$; then that root is $\nu_l$ itself and its mirror $m_l=2\nu_c-\nu_l$ is the root in $(1-d,\nu_c)$. If $\nu_l\in[0,1)$ there is no root in $(\nu_c,0)$ and none in $(1-d,\nu_c)$. If $c_l(1)\ge\mathsf C_{d,1}$ then $c_l>\mathsf C_{d,1}$ on $(\nu_c,1)$ (strictly decreasing from $T_l$) and on $(\nu_c,0)$ hence, by evenness, on $(1-d,\nu_c)$; no roots. $\square$

---

## 4. Proof of the main theorem

Let $d\ge2$, $\kappa>0$, $1-d<\nu<1$, and let $u\in L^1_{\mathrm{loc}}(\mathbb R^d)$ be nonzero, homogeneous of degree $\nu$, and satisfy
$$
\kappa\, T_1 u=\lambda_c(\kappa)\,|x|^{-1}u\qquad\text{in }\mathcal D'(\mathbb R^d),
\tag{4.1}
$$
i.e. $\kappa\langle T_1u,\varphi\rangle=\lambda_c(\kappa)\int_{\mathbb R^d}|x|^{-1}u(x)\varphi(x)\,dx$ for all $\varphi\in C_c^\infty(\mathbb R^d)$ (all integrals are absolutely convergent by Lemma 2.2).

Write $u(r\theta)=r^\nu g(\theta)$ with $g\in L^1(S^{d-1})$ and $g\not\equiv0$.

**Step 1: angular projectors.** For $l\ge0$ let $P_l$ be the orthogonal projector of $L^2(S^{d-1})$ onto the isotypic component $H_l$; it is given by $P_l=d_l\int_{SO(d)}\chi_l(R)U_R\,dR$ (Haar measure, $d_l=\dim H_l$, $\chi_l$ the character of $H_l$), it commutes with rotations, has a $C^\infty$ kernel, and satisfies $P_l(L^1(S^{d-1}))\subset H_l$. Extend $P_l$ radially to functions on $\mathbb R^d$: $(P_lf)(r\theta):=(P_lf_r)(\theta)$, $f_r(\theta):=f(r\theta)$. Then:
* $P_lu(x)=r^\nu g_l(\theta)$ with $g_l:=P_lg\in H_l$, $C^\infty$;
* $P_l$ commutes with $T_1$: for $R\in SO(d)$, $(U_Rf)(x):=f(Rx)$ satisfies $T_1U_R=U_RT_1$ (rotation invariance of the kernel in (0.2)), hence $T_1P_l=P_lT_1$ on $C_c^\infty$ and, by the symmetry below, on our class;
* $P_l$ is symmetric: $\int_{\mathbb R^d}(P_lf)\overline h\,dx=\int_{\mathbb R^d}f\,\overline{P_lh}\,dx$ whenever $f\in L^1_{\mathrm{loc}}$ is homogeneous with degree in $(-d,d)$ and $h$ is bounded with $P_l h$ as above (Fubini against the Hermitian kernel of $P_l$); also $P_l$ commutes with multiplication by radial functions such as $|x|^{-1}$.

**Step 2: each harmonic component solves the equation.** Let $\varphi\in C_c^\infty(\mathbb R^d)$. Then $P_l\varphi\in C_c^\infty(\mathbb R^d)$. Using (4.1) with the test function $P_l\varphi$, the symmetry of $P_l$ and $T_1P_l=P_lT_1$,
$$
\kappa\int_{\mathbb R^d}u\,T_1(P_l\varphi)\,dx
=\kappa\int_{\mathbb R^d}u\,P_l(T_1\varphi)\,dx
=\kappa\int_{\mathbb R^d}(P_lu)\,T_1\varphi\,dx ,
$$
and similarly $\int|x|^{-1}u\,P_l\varphi\,dx=\int|x|^{-1}(P_lu)\,\varphi\,dx$. Hence
$$
\kappa\,T_1(P_lu)=\lambda_c(\kappa)\,|x|^{-1}(P_lu)\qquad\text{in }\mathcal D'(\mathbb R^d)
\tag{4.2}
$$
for every $l$.

**Step 3: the symbol condition.** Fix $l$ with $g_l\ne0$. By (4.2) and Lemma 2.1 applied to the finitely many harmonics spanning $g_l$,
$$
\kappa\,c_l(\nu)\,r^{\nu-1}g_l(\theta)=\lambda_c(\kappa)\,r^{\nu-1}g_l(\theta)
\quad\text{a.e.},
$$
so
$$
c_l(\nu)=\frac{\lambda_c(\kappa)}{\kappa}=\mathsf C_{d,1}.
\tag{4.3}
$$
Some $l$ satisfies $g_l\neq0$: if $g_l=0$ for all $l$ then $\int_{S^{d-1}}g\,Y\,d\theta=0$ for every spherical harmonic $Y$, and since spherical harmonics are dense in $C(S^{d-1})\subset L^\infty(S^{d-1})=(L^1)'$, $g=0$, contrary to $u\ne0$.

**Step 4: classification.** By Lemma 3.4(c) and (a), the pairs $(\nu,l)$ satisfying (4.3) in the strip are exactly those of $\mathcal S_d$ in (0.6). For a fixed $\nu$, (4.3) can hold for at most one $l$ by Lemma 3.3 (strict monotonicity of $l\mapsto c_l(\nu)$: it takes the value $\mathsf C_{d,1}$ at most once, and as $l\to\infty$ it tends to $+\infty$). Hence exactly one $l$ has $g_l\ne0$, and $g=g_l\in H_l$ is a multiple of $Y_l$: $u=c\,r^\nu Y_l(\theta)$ with $c\ne0$. This proves necessity.

**Step 5: sufficiency.** Conversely, if $(\nu,l)\in\mathcal S_d$ and $Y_l\in H_l\setminus\{0\}$, then $c_l(\nu)=\mathsf C_{d,1}$ by construction, so by Lemma 2.1, $T_1(r^\nu Y_l)=c_l(\nu)r^{\nu-1}Y_l=\mathsf C_{d,1}r^{\nu-1}Y_l=\lambda_c(\kappa)\kappa^{-1}|x|^{-1}r^\nu Y_l$, and all objects are well-defined in the strip. Hence $H_c(r^\nu Y_l)=0$. This proves Theorem 0.1. $\square$

### Proof of the corollaries

Corollary 0.2 is Lemma 3.4(a) plus the fact that no $l\ge1$ satisfies (4.3) at $\nu=\nu_c$ (Lemma 3.3: $c_l(\nu_c)=T_l>T_0=\mathsf C_{d,1}$).

Corollary 0.3: $c_1(1)=0$ because $\Gamma((l-\nu)/2)=\Gamma(0)$ appears in the denominator of (0.4) at $l=1,\nu=1$; in particular $c_1(1)=0<\mathsf C_{d,1}$, so Lemma 3.4(c) gives the root $\nu_1\in(\nu_c,1)$. The tabulated values are obtained by solving $c_1(\nu)=\mathsf C_{d,1}$ numerically (see §7 for the certified residuals). The kernel of $c_1(\nu)=\mathsf C_{d,1}$ contains a second strip element iff $\nu_1<0$, namely the mirror $m_1=2\nu_c-\nu_1=(1-d)-\nu_1$; for $d=6$, $\nu_1=-0.1712374294\ldots$ and $m_1=-4.8287625706\ldots$ both lie in $(1-6,1)=(-5,1)$. In the notation $u_\beta=|x|^{-\beta}$ of archived Proposition 1 the exponent is $\beta=-\nu$; since $\nu\in(1-d,0)\iff\beta\in(0,d-1)$, decaying nonradial solutions in the archived range exist iff $\nu_1<0$.

Corollary 0.4: count the elements of (0.6): $1$ for $l=0$; for each $1\le l\le L(d)$ the element $(\nu_l,l)$ and, iff $\nu_l<0$, the mirror $(m_l,l)$. $\square$

---

## 5. Explicit examples and tables

Values computed with `mpmath` at 40-digit precision (residuals in §7). $\nu_c=(1-d)/2$.

| $d$ | $\mathsf C_{d,1}$ | $L(d)$ | solutions $\nu$ in the strip $(1-d,1)$ (and harmonic degree $l$) |
|---|---|---|---|
| 2 | $0.2284732905$ | 1 | $\nu_c=-0.5$ ($l=0$); $\nu_1=0.8728337342$ ($l=1$) |
| 3 | $0.6366197724=2/\pi$ | 1 | $\nu_c=-1$ ($l=0$); $\nu_1=0.6521885156$ ($l=1$) |
| 4 | $1.0942198076$ | 1 | $\nu_c=-1.5$ ($l=0$); $\nu_1=0.3975781305$ ($l=1$) |
| 5 | $1.5707963268=\pi/2$ | 1 | $\nu_c=-2$ ($l=0$); $\nu_1=0.1214268440$ ($l=1$) |
| 6 | $2.0562596147$ | 1 | $\nu_c=-2.5$ ($l=0$); $\nu_1=-0.1712374294$, $m_1=-4.8287625706$ ($l=1$) |
| 7 | $2.5464790895$ | 2 | $\nu_c=-3$ ($l=0$); $\nu_1=-0.4774655161$, $m_1=-5.5225344839$ ($l=1$); $\nu_2=0.8445684135$ ($l=2$) |
| 8 | $3.0394994656$ | 2 | $\nu_c=-3.5$ ($l=0$); $\nu_1=-0.7951703685$, $m_1=-6.2048296315$ ($l=1$); $\nu_2=0.5841153850$ ($l=2$) |
| 9 | $3.5342917353$ | 2 | $\nu_c=-4$ ($l=0$); $\nu_1=-1.1227449917$, $m_1=-6.8772550083$ ($l=1$); $\nu_2=0.3126386321$ ($l=2$) |
| 10 | $4.0302688448$ | 2 | $\nu_c=-4.5$ ($l=0$); $\nu_1=-1.4589034656$, $m_1=-7.5410965344$ ($l=1$); $\nu_2=0.0313078780$ ($l=2$) |
| 11 | $4.5270739368$ | 2 | $\nu_c=-5$ ($l=0$); $\nu_1=-1.8025958666$, $m_1=-8.1974041334$ ($l=1$); $\nu_2=-0.2588719649$, $m_2=-9.7411280351$ ($l=2$) |
| 12 | $5.0244787084$ | 3 | $\nu_c=-5.5$ ($l=0$); $\nu_1=-2.1529537874$, $m_1=-8.8470462126$; $\nu_2=-0.5570321767$, $m_2=-10.4429678233$; $\nu_3=0.7998626441$ ($l=3$) |

Other exact values: $T_l=\mathsf C_{2l+d,1}$, e.g. $T_1(d=3)=\pi/2$, and $c_2(1;d=2)=3/2$.

**The explicit counterexample to uniqueness.** At $d=3$, $\kappa>0$, $\lambda_c=2\kappa/\pi$, the operator $H_c=\kappa(-\Delta)^{1/2}-\frac{2\kappa}{\pi|x|}$ annihilates
$$
u_1(x)=|x|^{0.6521885156\ldots}\,\cos\theta_3,
\qquad\text{and also}\qquad
u_0(x)=|x|^{-1},
$$
with $\cos\theta_3=x_3/|x|\in H_1$; $u_1$ is not radial, so the homogeneous solutions of degree $\nu_c$ are not the only homogeneous ones. In the archived exponent convention $u_1=|x|^{-\beta}\cos\theta_3$ with $\beta=-0.6521885156\ldots$ (growing profile); at $d=6$ the decaying profile $u_1=|x|^{-0.1712374294\ldots}\cos\theta_3$ lies in the archived exponent range $0<\beta<d-1=5$.

---

## 6. Scope and limitations

1. **Homogeneity range.** The theorem classifies solutions with a *single* homogeneity degree $\nu\in(1-d,1)$. This is the maximal range in which the equation $H_cu=0$ is an identity of locally integrable functions of degree $\nu-1$: $\nu>1-d$ is exactly $|x|^{-1}u\in L^1_{\mathrm{loc}}$, and $\nu<1$ is exactly the absolute convergence of $\langle T_1u,\varphi\rangle=\int uT_1\varphi$ (the bound (2.4) is sharp: $T_1\varphi(x)\sim -C^\ast_{d,1}|x|^{-d-1}\int\varphi$). For $\nu\ge1$ the pairing diverges and $T_1(r^\nu Y_l)$ requires a finite-part/analytic-continuation definition; the meromorphic formula (2.1) then continues to $\nu\notin\{l+1+2k\}$, while at $\nu\in\{1,3,5,\dots\}$ (already in $d=1$: $(-\Delta)^{1/2}|x|=\frac1\pi\log|x|+\text{const}$) logarithmic terms appear. For $\nu\le1-d$ the product $|x|^{-1}u$ is not locally integrable. Neither range is claimed.
2. **Homogeneous solutions only.** Non-homogeneous solutions, superpositions of different homogeneity degrees (which are not homogeneous), inhomogeneous equations, couplings $\lambda\ne\lambda_c$, and $d=1$ ($\mathsf C_{1,1}=0$) are not treated.
3. **Not claimed.** Nothing is claimed about the other remaining open points of `smy54xc8w/m7` Remark 7.4 (pointwise off-diagonal resolvent kernel asymptotics as $\varepsilon\downarrow0$; the $O(1)$ remainder of the resolvent form; absolute continuity of $H_c$ on $(0,\infty)$). The classification concerns zero-energy homogeneous solutions only; it does not describe general zero-energy resonances.
4. **Numerical values.** The tabulated roots $\nu_l$ are numerically computed (mpmath, deterministic bisection); the *existence and uniqueness* statements are proved analytically. The paper-and-pencil identities behind the numbers are checked exactly/high-precision in `verify.py`.
5. **No literature-priority claim.** The classical inputs are (2.3) (Fourier transform of homogeneous functions), the Weierstrass product (3.3), and standard facts on spherical harmonics and the digamma function. The radial formula (1.1) and the definitions (0.1) are archived inputs from `smy530777/m5`.

---

## 7. Deterministic verification (`verify.py`, `verify_output.txt`)

`verify.py` is deterministic (no random sampling) and prints `ALL CHECKS PASSED` at the end. It checks:

1. **(A1)** the archived radial symbol (1.2) and the identity $c_0(\nu_c)=\mathsf C_{d,1}$ for $d=2,\dots,12$ to 30+ digits, plus the exact closed forms $\mathsf C_{3,1}=2/\pi$, $\mathsf C_{5,1}=\pi/2$;
2. **(A2)** the 1-dimensional closed form $c_0(\nu)=-\nu\tan(\pi\nu/2)$ ($d=1$), and a direct principal-value quadrature of $T_1|x|^\nu$ at $x=1$ matching $c_0(\nu)$ for $\nu=0.2,0.5,0.8$;
3. **(A3)** Kelvin symmetry, the composition law (Lemma 2.3(2)), the harmonic-polynomial zeros $c_l(l)=0$, the effective-parameter identity $c_l(\nu_c+t;d)=c_{l'}(\nu_c'+t;d')$ when $2l+d=2l'+d'$, and $T_l=\mathsf C_{2l+d,1}$, on grids;
4. **(A4)** strict $l$-monotonicity of $c_l(\nu)$ on sampled $\nu$;
5. **(A5)** the Euler product identity (3.2): truncated product vs. the exact gamma quotient, with error decreasing like $O(1/N^2)$;
6. **(A6)** the monotonicity formula (3.4): numerical derivative of $\log|c_l(\nu_c+t)|$ vs. the closed-form sum (truncated), and the sign on the positive components;
7. **(A7)** the root structure for $d=2,\dots,12$: $L(d)$ from (0.5), bisection of $\nu_l$ with residual $|c_l(\nu_l)-\mathsf C_{d,1}|<10^{-25}$, $\nu_c<\nu_l<1$, $c_l'(\nu_l)<0$, the mirror criterion ($m_l>1-d\iff\nu_l<0$), absence of further roots by sign checks at sample points, and the counting formula (0.8);
8. **(A8)** the explicit counterexample values at $d=3$ and $d=6$ (residuals, strip membership, sign);
9. **(A9)** an independent numerical check of the Mellin symbol in $d=3$: the pairing $\int_{\mathbb R^3}r^\nu Y_l\,T_1\varphi\,dx=c_l(\nu)\int_{\mathbb R^3}r^{\nu-1}Y_l\,\varphi\,dx$ for the Gaussian test function $\varphi(x)=x_3e^{-|x|^2}$ ($l=1$, $\nu=0.3,0.5,0.8,-0.5$), where $T_1\varphi$ is computed from its Fourier representation; agreement within $2\cdot10^{-4}$ relative;
10. **(A10)** a Gaussian-damped numerical check of the homogeneous Fourier transform formula (2.3) (magnitudes $K_l(\nu)$) for $d=3$, $l=0,1$, $\nu=0.3,0.5,-0.5$.

---

## 8. Sources

See `sources.md`.
