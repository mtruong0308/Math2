# Frozen-order variable-order Hadamard calculus on theta kernels: exact Mellin modes and failure of the one-parameter group law

**Member:** `m8`, swarm `smy58ipnt`  
**Direction:** `d4` (theta kernels and Hadamard calculus; variable order)  
**Status:** self-contained theorem/counterexample package. The Riemann Hypothesis is neither assumed nor proved here. No literature-priority claim is made.

---

## 0. Scope and summary

The accepted report `smy578f5e/m8` constructed the arbitrary **constant** real-order renormalized Hadamard calculus on the flat theta-kernel remainders. It explicitly left open (Section 6, item 2) the case of a **variable order** $\alpha=\alpha(t)$. The original Part II of `results/riemann_hypothesis_findings.tex` likewise listed variable-order operators as untreated (Section "What remains open and limitations", item 3).

This report settles one narrow, canonical variable-order case: the **frozen-order** extension, obtained by freezing the archived Mellin symbol $(-s/2)^\alpha$ at the running order $\alpha(t)$ (equivalently, replacing the constant order in the archived Weyl kernel representation by $\alpha(t)$). It proves:

1. **Exact mode formula** (Theorem 1.1). On $x=\log t$, for $0<\alpha(x)<1$ define
   $$
   (V_\alpha F)(x)=\frac{1}{\Gamma(1-\alpha(x))}
     \int_0^\infty w^{-\alpha(x)}F'(x-w)\,dw .
   $$
   For constant $\alpha$ this is exactly the archived operator $\mathscr D_\alpha=D_x\mathcal W_{1-\alpha}=\mathcal W_{1-\alpha}D_x$ on the archived class $\mathfrak A$. For a Mellin mode $f_Z(x)=e^{Zx}=t^Z$ with $Z>0$ (i.e. $s=-2Z$ in the half-plane $\Re s<0$ of the archived Mellin transforms),
   $$
   V_\alpha f_Z(x)=Z^{\alpha(x)}f_Z(x).
   $$
   Thus for nonconstant $\alpha$ there is no single scalar Mellin multiplier: the output depends on $x$ pointwise.

2. **Exact failure of the group law for a step order** (Theorem 2.1). For $0<a<b<\tfrac12$ and
   $$
   \alpha(x)=a\quad(x<0),\qquad \alpha(x)=b\quad(x>0),
   $$
   one has, for every $Z>0$ and $x<0$,
   $$
   \bigl(V_\alpha^2f_Z-V_{2\alpha}f_Z\bigr)(x)=0,
   $$
   while for every $x>0$,
   $$
   \boxed{\ 
   \bigl(V_\alpha^2f_Z-V_{2\alpha}f_Z\bigr)(x)
   =\frac{Z^b-Z^a}{\Gamma(1-b)}
     \left[x^{-b}-e^{Zx}Z^b\,\Gamma(1-b,Zx)\right].
   \ }
   $$
   The bracket is strictly positive for all $Z,x>0$; the defect therefore has the sign of $(b-a)\log Z$ and is nonzero whenever $Z\ne1$. It diverges like
   $\dfrac{Z^b-Z^a}{\Gamma(1-b)}x^{-b}$ as $x\downarrow0$, reflecting the jump created by the order change. At $a=\tfrac14$, $b=\tfrac13$, $Z=e$, $x=1$ the defect equals
   $$
   \frac{e^{1/3}-e^{1/4}}{\Gamma(2/3)}
     \Bigl[1-e^{\,e}e^{1/3}\Gamma(2/3,e)\Bigr]
     \approx 0.00722231635>0.
   $$
   A general step-order defect formula valid for every $F\in\mathfrak A$ is given in Proposition 2.2, and Corollary 2.3 shows the failure occurs on $\mathfrak A$ itself (not only on exponential modes).

3. **Smooth variable order also fails at first order** (Theorem 3.1). For $a\in(0,\tfrac12)$, $k\ne0$, $Z>1$ and $\alpha_\varepsilon(x)=a+\varepsilon\cos(kx)$ one has the exact first-order asymptotic
   $$
   \bigl(V_{\alpha_\varepsilon}^2-V_{2\alpha_\varepsilon}\bigr)f_Z(x)
   =\varepsilon(\log Z)Z^a e^{Zx}
     \Bigl[\frac{(Z+ik)^a-Z^a}{2}e^{ikx}
           +\frac{(Z-ik)^a-Z^a}{2}e^{-ikx}\Bigr]+O(\varepsilon^2).
   $$
   At $x=0$ the coefficient is
   $$
   (\log Z)Z^a\Bigl[\Re\bigl((Z+ik)^a\bigr)-Z^a\Bigr]>0 .
   $$
   Hence the constant-order group law fails for every sufficiently small nonzero $\varepsilon$, even for real-analytic variable orders (no jump is involved).

What is **not** claimed: RH, any zero-set statement, any uniqueness theorem for all variable-order definitions, or the inclusion/exclusion of non-frozen nonlinear variable-order constructions. See Section 6.

---

## 1. Frozen-order variable-order calculus

### 1.1 The archived setting

We use the notation of `smy578f5e/m8`. Put $x=\log t$ and let $F(x)$ correspond to a function of $t>0$ via $F(x)=F(e^x)$. The archived class $\mathfrak A$ consists of $C^\infty$ functions $F:\mathbb R\to\mathbb C$ such that
$$
F^{(j)}(x)=O(e^{-N|x|})\quad(x\to-\infty)\quad\text{for every }N\ge0,\ j\ge0,
$$
and
$$
\forall j\ge0\ \exists M_j\ge0:\qquad
F^{(j)}(x)=O\bigl((1+|x|)^{M_j}\bigr)\quad(x\to+\infty).
\tag{1.1}
$$
Every theta remainder $F_{a,b}(x)=q_{a,b}(e^x)$ introduced in `smy578f5e/m8` belongs to $\mathfrak A$ (archived Lemma 1.2 and Section 3.1); in particular, for the classical remainders
$$
q(t)=\varphi(t)-\tfrac12,\qquad
r(t)=\psi(t)-\frac{1}{2\sqrt t}+\tfrac12,
$$
the functions $q(e^x)$ and $r(e^x)$ lie in $\mathfrak A$.

For a constant $\alpha\in(0,1)$ and $F\in\mathfrak A$, the archived operator is
$$
(\mathscr D_\alpha F)(x)
 =D_x(\mathcal W_{1-\alpha}F)(x)
 =(\mathcal W_{1-\alpha}D_xF)(x)
 =\frac{1}{\Gamma(1-\alpha)}
   \int_0^\infty w^{-\alpha}F'(x-w)\,dw .
\tag{1.2}
$$
The first equality is the archived definition $\mathscr D_\alpha=D_x^k\mathcal W_{k-\alpha}$ with $k=1$; the second is the archived commutation identity $D_x\mathcal W_{1-\alpha}=\mathcal W_{1-\alpha}D_x$ (`smy578f5e/m8`, Lemma 3.1(2)). Its Mellin/Laplace transform on modes is $(-s/2)^\alpha$: for $z=s/2$ with $\Re z<0$, i.e. $Z=-z>0$,
$$
D_\alpha e^{Zx}=Z^\alpha e^{Zx}.
\tag{1.3}
$$

### 1.2 The frozen-order operator

Let $\alpha:\mathbb R\to(0,1)$ be smooth with bounded derivatives and with
$$
0<\alpha_-:=\inf_{\mathbb R}\alpha
 \le \alpha_+:=\sup_{\mathbb R}\alpha<1 .
\tag{1.4}
$$
Define the **frozen-order** (or pointwise frozen-symbol) operator on $\mathfrak A$ by
$$
\boxed{\ 
(V_\alpha F)(x)
 :=\frac{1}{\Gamma(1-\alpha(x))}
   \int_0^\infty w^{-\alpha(x)}F'(x-w)\,dw,\qquad F\in\mathfrak A .
\ }
\tag{1.5}
$$
When $\alpha$ is a constant function, (1.5) is exactly (1.2). On a Mellin exponential it is the pointwise frozen archived symbol.

**Lemma 1.1 (well-definedness and constant-order reduction).**
Let $\alpha$ satisfy (1.4), with bounded derivatives of every order. Then:

1. The integral in (1.5) converges absolutely for every $x\in\mathbb R$ and $F\in\mathfrak A$.
2. $V_\alpha F\in\mathfrak A$ for every $F\in\mathfrak A$.
3. If $\alpha(x)\equiv c\in(0,1)$, then $V_\alpha=\mathscr D_c$ on $\mathfrak A$.

**Proof.** Fix $x$. Near $w=0$, $F'(x-w)$ is bounded and
$\int_0^1w^{-\alpha(x)}|\log w|^k\,dw<\infty$ because $\alpha(x)\le\alpha_+<1$. At $w\to\infty$, $x-w\to-\infty$ and the flatness in (1.1) gives, for any $N>\alpha_+$,
$|F'(x-w)|\le C_Ne^{-N|x-w|}$; splitting $w\in[1,\infty)$ this is integrable against $w^{-\alpha(x)}$. This proves (1).

For $x\to-\infty$, write $w\in[0,1]$ and $w\ge1$. On $[0,1]$ one has
$|F'(x-w)|\le C_Ne^{-N|x-w|}=C_Ne^{-N(|x|+w)}$ and the kernel is integrable uniformly in $x$; on $[1,\infty)$, $w^{-\alpha(x)}\le1$ and $\int_1^\infty e^{-N(|x|+w)}dw\le Ce^{-N|x|}$. Thus the integral is $O(e^{-N|x|})$ for every $N$. Derivatives in $x$ differentiate the kernel in $\alpha(x)$ and $w$, producing factors $\log w$ and $\alpha^{(j)}$; these remain integrable near $w=0$ and give the same flatness. As $x\to+\infty$, use the polynomial bound on $F'$ in (1.1); splitting $w\le x/2$ and $w\ge x/2$ gives $O((1+x)^{M+1})$ and $O((1+x)^{M})$ respectively (the exact exponents are irrelevant; only polynomial growth is needed), and similarly for derivatives. Hence $V_\alpha F\in\mathfrak A$. Part (3) is (1.2). $\square$

**Piecewise-smooth convention.** When $\alpha$ has a jump at a point (as in Section 2) and $g$ is piecewise $C^1$ with a jump, the second application of (1.5) is taken through the distributional derivative of $g$:
$$
(V_\alpha g)(x)
 =\frac{1}{\Gamma(1-\alpha(x))}
 \left[\int_{-\infty}^x (x-y)^{-\alpha(x)}g'_{\mathrm{ac}}(y)\,dy
 +\sum_{y_0<x}\frac{g(y_0+)-g(y_0-)}{(x-y_0)^{\alpha(x)}}\right].
\tag{1.6}
$$
This is the canonical action of the kernel $(x-y)^{-\alpha(x)}$ on $g'$ and is the limit of (1.5) for smooth approximations. For $\alpha$ smooth no jump occurs and (1.6) reduces to (1.5).

### 1.3 Exact action on Mellin modes

**Theorem 1.1 (mode formula).**
Let $\alpha$ satisfy (1.4) and let $Z>0$. For $f_Z(x)=e^{Zx}=t^Z$, corresponding to $s=-2Z\in\{ \Re s<0\}$ in the archived Mellin convention, one has
$$
\boxed{\ (V_\alpha f_Z)(x)=Z^{\alpha(x)}e^{Zx}=Z^{\alpha(x)}f_Z(x).\ }
\tag{1.7}
$$
For constant $\alpha\equiv c$ this is (1.3), and the archived scalar symbol is $(-s/2)^c=Z^c$. For nonconstant $\alpha$, the output (1.7) is not a scalar multiple of $f_Z$; hence $V_\alpha$ is not represented by any single scalar Mellin multiplier on modes.

**Proof.** Insert $f_Z'(x-w)=Z\,e^{Z(x-w)}$ in (1.5):
$$
(V_\alpha f_Z)(x)
 =\frac{Ze^{Zx}}{\Gamma(1-\alpha(x))}
  \int_0^\infty w^{-\alpha(x)}e^{-Zw}\,dw .
$$
The substitution $u=Zw$ gives
$\int_0^\infty w^{-\alpha(x)}e^{-Zw}dw
 =Z^{\alpha(x)-1}\Gamma(1-\alpha(x))$.
Multiplying yields (1.7). $\square$

For $x\mapsto\alpha(x)$ a nonconstant continuous function, (1.7) shows at once that translation invariance in $x$, and with it any constant scalar Mellin symbol, is lost. This is the structural reason why the zero-set reformulation of `smy578f5e/m8` (Corollary 3.4) does not automatically extend to variable order. Since every $F\in\mathfrak A$ is recovered from its two-sided Laplace transform in $\Re z<0$, (1.7) also shows that (1.5) is the unique linear extension to the Mellin-mode space of the pointwise frozen multiplier rule $e^{Zx}\mapsto Z^{\alpha(x)}e^{Zx}$.

---

## 2. Step order: exact defect formula and an explicit counterexample

In this section let \(0<a<b<\tfrac12\) and define
$$
\alpha(x)=\begin{cases}a,&x<0,\\ b,&x>0.\end{cases}
\tag{2.1}
$$
For $2b<1$ the frozen operators $V_\alpha$ and $V_{2\alpha}$ are well defined by (1.5)/(1.6).

### 2.1 The exact defect on exponential modes

**Theorem 2.1 (step-order defect).**
For every $Z>0$ and every $x\in\mathbb R$:
$$
\bigl(V_\alpha^2 f_Z\bigr)(x)-\bigl(V_{2\alpha}f_Z\bigr)(x)
 =\begin{cases}
 0,&x<0,\\[1ex]
 \displaystyle
 \frac{Z^b-Z^a}{\Gamma(1-b)}
 \left[x^{-b}-e^{Zx}Z^b\,\Gamma(1-b,Zx)\right],&x>0,
 \end{cases}
\tag{2.2}
$$
where $\Gamma(1-b,u)=\int_u^\infty s^{-b}e^{-s}\,ds$ is the upper incomplete gamma function.

For $x>0$, put $u=Zx>0$. Then
$$
x^{-b}-e^{Zx}Z^b\,\Gamma(1-b,Zx)
 =Z^b e^{u}\int_u^\infty\bigl(u^{-b}-s^{-b}\bigr)e^{-s}\,ds>0.
\tag{2.3}
$$
Consequently the defect is nonzero for every $Z\ne1$ and has sign $\operatorname{sgn}((b-a)\log Z)$. As $x\downarrow0$,
$$
\bigl(V_\alpha^2 f_Z-V_{2\alpha}f_Z\bigr)(x)
 \sim \frac{Z^b-Z^a}{\Gamma(1-b)}\,x^{-b}.
\tag{2.4}
$$

**Explicit numerical counterexample.** Take $a=\tfrac14$, $b=\tfrac13$, $Z=e$, $x=1$. Then $2b=\tfrac23<1$ and
$$
\bigl(V_\alpha^2 f_e-V_{2\alpha}f_e\bigr)(1)
 =\frac{e^{1/3}-e^{1/4}}{\Gamma(2/3)}
  \left[1-e^{\,e}e^{1/3}\Gamma(2/3,e)\right]
 \approx 0.00722231635246>0.
\tag{2.5}
$$

**Proof.** Let $f=f_Z$. For $x<0$ the first application gives $g(x):=(V_\alpha f)(x)=Z^a e^{Zx}$ for $x<0$ and $b$ on the right; explicitly
$$
g(y)=\begin{cases}
Z^a e^{Zy},&y<0,\\
Z^b e^{Zy},&y>0.
\end{cases}
\tag{2.6}
$$
On $(-\infty,0)$, $g=Z^a e^{Zy}$ is a constant-order $a$ eigenfunction, so
$(V_\alpha g)(x)=D_a g(x)=Z^{2a}e^{Zx}=D_{2a}f(x)=(V_{2\alpha}f)(x)$ for $x<0$. This gives the first line.

Now let $x>0$. The distributional derivative of $g$ is
$$
g'_{\mathrm{dist}}(y)
 =g'_{\mathrm{ac}}(y)+J\,\delta_0,\qquad
J:=g(0+)-g(0-)=Z^b-Z^a,
\tag{2.7}
$$
where $g'_{\mathrm{ac}}(y)=Z^{b+1}e^{Zy}$ for $y>0$ and $Z^{a+1}e^{Zy}$ for $y<0$. By (1.6) with $\alpha(x)=b$,
$$
(V_\alpha g)(x)=\frac{1}{\Gamma(1-b)}
\left[
 \int_0^x w^{-b}Z^{b+1}e^{Z(x-w)}\,dw
 +J\,x^{-b}
 +\int_x^\infty w^{-b}Z^{a+1}e^{Z(x-w)}\,dw
\right].
\tag{2.8}
$$
Using
$$
\int_0^x w^{-b}e^{-Zw}\,dw=Z^{b-1}\gamma(1-b,Zx),\qquad
\int_x^\infty w^{-b}e^{-Zw}\,dw=Z^{b-1}\Gamma(1-b,Zx),
$$
(where $\gamma(1-b,u)$ is the lower incomplete gamma function), (2.8) becomes
$$
(V_\alpha g)(x)=\frac{e^{Zx}}{\Gamma(1-b)}
 \left[Z^{2b}\gamma(1-b,Zx)+J\,e^{-Zx}x^{-b}
       +Z^{a+b}\Gamma(1-b,Zx)\right].
\tag{2.9}
$$
On the other hand
$D_{2b}f(x)=Z^{2b}e^{Zx}
 =\dfrac{e^{Zx}}{\Gamma(1-b)}Z^{2b}
  \bigl(\gamma(1-b,Zx)+\Gamma(1-b,Zx)\bigr)$.
Subtracting,
$$
\begin{aligned}
(V_\alpha g)(x)-D_{2b}f(x)
 &=\frac{1}{\Gamma(1-b)}
  \left[Jx^{-b}
   +e^{Zx}\bigl(Z^{a+b}-Z^{2b}\bigr)\Gamma(1-b,Zx)\right]\\
 &=\frac{J}{\Gamma(1-b)}
  \left[x^{-b}-e^{Zx}Z^b\,\Gamma(1-b,Zx)\right],
\end{aligned}
$$
because $Z^{a+b}-Z^{2b}=Z^b(Z^a-Z^b)=-Z^bJ$. This is (2.2). Since $2\alpha(x)=2b$ for $x>0$ and $2b<1$, $V_{2\alpha}f(x)=D_{2b}f(x)$.

Formula (2.3) follows from $x^{-b}=Z^bu^{-b}$,
$e^{Zx}=e^u$ and
$\Gamma(1-b,u)=\int_u^\infty s^{-b}e^{-s}ds$:
$$
u^{-b}=e^u\int_u^\infty u^{-b}e^{-s}\,ds,
$$
so the bracket is
$Z^be^u\int_u^\infty(u^{-b}-s^{-b})e^{-s}ds>0$ for $u>0$.
The asymptotic (2.4) follows because $e^{Zx}Z^b\Gamma(1-b,Zx)\to Z^b\Gamma(1-b)$ as $x\downarrow0$. $\square$

### 2.2 General step-order defect on $\mathfrak A$

**Proposition 2.2 (general defect formula).**
Let $F\in\mathfrak A$, $0<a<b<\tfrac12$, and let $\alpha$ be the step order (2.1). Put
$$
H_F(y):=(D_aF)(y)-(D_bF)(y),\qquad y<0,
\tag{2.10}
$$
where $D_a,D_b$ are the archived constant-order operators (1.2). Then, for $x>0$,
$$
\boxed{\ 
(V_\alpha^2F-D_{2b}F)(x)
 =\frac{1}{\Gamma(1-b)}
 \left[\int_{-\infty}^0(x-y)^{-b}H_F'(y)\,dy
       -H_F(0)\,x^{-b}\right].
\ }
\tag{2.11}
$$
For $F=f_Z$ this reduces to (2.2).

**Proof.** The first application is
$$
g(y):=(V_\alpha F)(y)
 =\begin{cases}
 (D_aF)(y),&y<0,\\
 (D_bF)(y),&y>0.
 \end{cases}
$$
Since $D_bF$ is smooth across $0$, we can write
$g=D_bF+\mathbf 1_{(-\infty,0)}H_F$.
The distributional derivative of the step term is
$\mathbf 1_{(-\infty,0)}H_F'-H_F(0)\delta_0$.
Applying the distributional formula (1.6) at $x>0$ and using
$D_b(D_bF)=D_{2b}F$ (archived group law for constant orders) gives (2.11). $\square$

**Corollary 2.3 (failure on $\mathfrak A$, not only on modes).**
Fix $0<a<b<\tfrac12$ and $Z>1$. For $\delta>0$ define
$$
F_\delta(x):=e^{Zx}\exp\!\bigl(-\delta e^x-\delta e^{-x}\bigr).
\tag{2.12}
$$
Then $F_\delta\in\mathfrak A$, and for every fixed $x>0$,
$$
\lim_{\delta\downarrow0}
 \bigl(V_\alpha^2F_\delta-D_{2\alpha}F_\delta\bigr)(x)
 =\frac{Z^b-Z^a}{\Gamma(1-b)}
  \left[x^{-b}-e^{Zx}Z^b\Gamma(1-b,Zx)\right]\ne0.
\tag{2.13}
$$
Hence there exists $\delta_0>0$ (depending on $a,b,Z,x$) such that the constant-order group law fails on $F_\delta$ for every $0<\delta<\delta_0$.

**Proof.** As $x\to-\infty$, the factor $\exp(-\delta e^{-x})$ decays faster than any $e^{-N|x|}$; as $x\to+\infty$, $\exp(-\delta e^x)$ decays faster than any power. Derivatives are of the same type (uniformly for $0<\delta\le1$), so $F_\delta\in\mathfrak A$. As $\delta\downarrow0$, $F_\delta\to e^{Zx}$ in $C^\infty$ on compact subsets, and $F_\delta$ and its derivatives are uniformly dominated on $(-\infty,0]$ by flat functions independent of $\delta\in(0,1]$; dominated convergence in the formula (2.11) gives (2.13). The limit is nonzero by (2.2)–(2.3). $\square$

**Remark 2.4 (the intermediate function genuinely changes).**
For any nonzero $F\in\mathfrak A$ and $0<a<b<\tfrac12$, one has $D_aF\ne D_bF$ as functions. Indeed, the two-sided Laplace transform
$\widehat F(z)=\int_{\mathbb R}e^{zx}F(x)\,dx$ is analytic for $\Re z<0$, and $(D_\gamma F)\widehat{\ }(z)=(-z)^\gamma\widehat F(z)$. If $D_aF=D_bF$, then
$((-z)^a-(-z)^b)\widehat F(z)=0$ for all $\Re z<0$. On that half-plane, $(-z)^a=(-z)^b$ only at $z=-1$: writing $-z=re^{i\theta}$ with $r>0$, $|\theta|<\pi/2$, the equation $r^{a-b}e^{i(a-b)\theta}=1$ forces $\theta=0$ and $r=1$. Thus $\widehat F$ vanishes on a nonempty open subset of $\{\Re z<0\}$ and hence identically; injectivity of the Laplace transform on $\mathfrak A$ gives $F=0$. $\square$

---

## 3. Smooth variable order: failure at first order

The step example has a jump at $x=0$. The failure is not an artifact of discontinuity: even real-analytic nonconstant orders violate the constant-order group law at first order in the perturbation.

### 3.1 Order differentiation

For $a\in(0,1)$ and $F\in\mathfrak A$ define
$$
(L_aF)(x)
 :=\left.\frac{\partial}{\partial\gamma}\mathscr D_\gamma F(x)\right|_{\gamma=a}
 =\frac{1}{\Gamma(1-a)}
  \int_0^\infty w^{-a}\bigl(\psi(1-a)-\log w\bigr)F'(x-w)\,dw,
\tag{3.1}
$$
where $\psi=\Gamma'/\Gamma$ is the digamma function. Differentiating
$w^{-\gamma}/\Gamma(1-\gamma)$ gives the bracket; absolute convergence and the mapping $L_aF\in\mathfrak A$ follow as in Lemma 1.1, using $\int_0^1w^{-a}|\log w|\,dw<\infty$ and the flatness/polynomial bounds in (1.1).

**Lemma 3.1.** For $0<a<\tfrac12$ and $F\in\mathfrak A$,
$$
D_aL_aF=L_{2a}F=L_aD_aF.
\tag{3.2}
$$
Here the first $D_a$ is the archived constant-order operator (1.2).

**Proof.** Differentiate the archived constant-order group law
$D_\beta D_\gamma F=D_{\beta+\gamma}F$ (`smy578f5e/m8`, Lemma 3.2) with respect to $\gamma$ at $\gamma=a$ in the neighborhood $2a<1$. The left side differentiates to $D_aL_aF$, the right side to $L_{2a}F$. Differentiating $D_\gamma D_\beta$ gives the other identity. $\square$

### 3.2 First-order defect for a cosine order

**Theorem 3.1 (smooth-order first-order defect).**
Let $a\in(0,\tfrac12)$, $k\ne0$, $Z>1$, $f_Z(x)=e^{Zx}$, and
$$
\alpha_\varepsilon(x)=a+\varepsilon\cos(kx)
\tag{3.3}
$$
with $|\varepsilon|$ so small that $0<\alpha_\varepsilon(x)<\tfrac12$ for all $x$. Then
$$
\boxed{\ 
\bigl(V_{\alpha_\varepsilon}^2-V_{2\alpha_\varepsilon}\bigr)f_Z(x)
 =\varepsilon(\log Z)Z^a e^{Zx}
 \left[\frac{(Z+ik)^a-Z^a}{2}e^{ikx}
      +\frac{(Z-ik)^a-Z^a}{2}e^{-ikx}\right]
 +O(\varepsilon^2),
\quad \varepsilon\to0,
\ }
\tag{3.4}
$$
uniformly for $x$ in compact sets. In particular, at $x=0$,
$$
\left.\bigl(V_{\alpha_\varepsilon}^2-V_{2\alpha_\varepsilon}\bigr)f_Z(x)
\right|_{x=0}
 =\varepsilon(\log Z)Z^a
  \Bigl[\Re\bigl((Z+ik)^a\bigr)-Z^a\Bigr]+O(\varepsilon^2).
\tag{3.5}
$$
For every $Z>1$, $k\ne0$ and $a\in(0,1)$ the coefficient in (3.5) is strictly positive; hence for every sufficiently small nonzero $\varepsilon$ the constant-order group law fails.

**Proof.** By Taylor's formula in the order parameter at each fixed $x$,
$$
V_{\alpha_\varepsilon}F(x)
 =\mathscr D_{a+\varepsilon\cos(kx)}F(x)
 =\mathscr D_aF(x)+\varepsilon\cos(kx)\,(L_aF)(x)+O(\varepsilon^2).
\tag{3.6}
$$
Write $M_h$ for multiplication by $h(x)=\cos(kx)$. Then as operators on smooth data (and on the exponential modes)
$$
V_{\alpha_\varepsilon}=D_a+\varepsilon M_hL_a+O(\varepsilon^2),
\qquad
V_{2\alpha_\varepsilon}=D_{2a}+2\varepsilon M_hL_{2a}+O(\varepsilon^2).
\tag{3.7}
$$
Thus
$$
\begin{aligned}
V_{\alpha_\varepsilon}^2-V_{2\alpha_\varepsilon}
 &=\varepsilon\bigl(M_hL_aD_a+D_aM_hL_a-2M_hL_{2a}\bigr)+O(\varepsilon^2)\\
 &=\varepsilon[D_a,M_h]L_a+O(\varepsilon^2),
\end{aligned}
\tag{3.8}
$$
where in the last step we used $L_aD_a=D_aL_a=L_{2a}$ from Lemma 3.1, namely
$M_hL_aD_a=M_hL_{2a}$ and
$D_aM_hL_a=M_hD_aL_a+[D_a,M_h]L_a=M_hL_{2a}+[D_a,M_h]L_a$.

On an exponential mode $f_Z$, $D_\gamma f_Z=Z^\gamma f_Z$, so
$L_af_Z=(\log Z)Z^af_Z$ and
$$
D_a\bigl(h f_Z\bigr)=(M_hD_a+[D_a,M_h])f_Z.
$$
For $h(x)=\cos(kx)=\frac12(e^{ikx}+e^{-ikx})$,
$$
M_hD_af_Z(x)=\frac{Z^a}{2}\bigl(e^{(Z+ik)x}+e^{(Z-ik)x}\bigr),
\tag{3.9}
$$
while
$$
D_a(h f_Z)(x)
 =\frac12\Bigl((Z+ik)^a e^{(Z+ik)x}+(Z-ik)^a e^{(Z-ik)x}\Bigr).
\tag{3.10}
$$
Subtracting gives
$$
[D_a,M_{\cos(k\cdot)}]f_Z(x)
 =\frac{e^{Zx}}{2}
  \left[\bigl((Z+ik)^a-Z^a\bigr)e^{ikx}
       +\bigl((Z-ik)^a-Z^a\bigr)e^{-ikx}\right].
\tag{3.11}
$$
Multiplying by $(\log Z)Z^a$ and using (3.8) yields (3.4); evaluating at $x=0$ yields (3.5).

It remains to check positivity. Let $Z+ik=re^{i\theta}$, where $r>Z>0$, $\cos\theta=Z/r$, and $0<|\theta|<\pi/2$. For fixed $\theta$ set
$g(t)=\log\cos(t\theta)-t\log\cos\theta$ on $[0,1]$. Then
$g(0)=g(1)=0$ and
$g''(t)=-\theta^2\sec^2(t\theta)<0$, so $g$ is strictly concave on $[0,1]$ and positive on $(0,1)$. Hence
$\cos(a\theta)>\cos^a\theta$ for $0<a<1$ and $\theta\ne0$. Therefore
$$
\Re\bigl((Z+ik)^a\bigr)=r^a\cos(a\theta)
 >r^a\cos^a\theta=(r\cos\theta)^a=Z^a,
\tag{3.12}
$$
which proves the strict positivity. $\square$

**Remark 3.2.** For $Z=2$, $k=1$, $a=\tfrac14$ the coefficient in (3.5) is
$(\log2)2^{1/4}\bigl[\Re((2+i)^{1/4})-\sqrt[4]{2}\bigr]\approx0.0209633340>0$.
Numerical evaluation of the full defect for $\varepsilon=10^{-4}$ gives
$2.09717\times10^{-6}$, whose ratio to $\varepsilon$ times this coefficient is $1.00040$, confirming (3.4)–(3.5).

---

## 4. Interpretation in terms of the archived theta calculus

1. **Reduction at constant order.** For constant $\alpha=c$, (1.5) is exactly the archived $\mathscr D_c$ of `smy578f5e/m8`, and (1.7) is its archived Mellin symbol $(-s/2)^c$. Thus the present construction contains the accepted constant-order calculus as a special case and only adds the functional dependence of the order on $x=\log t$.

2. **Loss of the scalar Mellin-symbol class.** The archived identity
   $\mathscr M[\mathcal H_\alpha^{a,b}](s)=(-s/2)^\alpha\mathcal M_{a,b}(s)$
   relies on the order being constant. For a nonconstant frozen order, (1.7) produces the factor $Z^{\alpha(x)}$ depending on $x$; equivalently, on the theta-kernel side the output does not have a scalar Mellin transform of the archived form. Thus the zero-set reformulation of `smy578f5e/m8` (Corollary 3.4) does not extend to variable order in this frozen sense.

3. **No extension of the one-parameter group.** The archived group law
   $\mathscr D_\alpha\mathscr D_\beta=\mathscr D_{\alpha+\beta}$ (Lemma 3.2 and Corollary 3.4(2) of `smy578f5e/m8`) has no frozen-order analogue: Theorem 2.1 gives an exact nonzero defect already for $\alpha=\beta$ and a step order, and Theorem 3.1 shows the defect persists to first order for smooth real-analytic orders.

4. **Theta remainders.** By (1.1) and the archived endpoint classification, every theta remainder $F_{a,b}(x)=q_{a,b}(e^x)$ lies in $\mathfrak A$, so Proposition 2.2 applies with $D_a,D_b$ the archived constant-order theta-kernel operators. For the alternating remainder $F(x)=q(e^x)=\varphi(e^x)-\tfrac12$, direct numerical evaluation at $a=\tfrac14$, $b=\tfrac13$, $x=1$ gives the defect $-1.86078\times10^{-4}\ne0$, in agreement with (2.11) and with the two-stage direct evaluation (checked in `verify.py`).

---

## 5. Deterministic numerical corroboration

The companion script `verify.py` uses only fixed sample points, fixed quadrature splits and fixed tolerances (mpmath/scipy). It checks:

1. the constant-order mode identity (1.3) by numerical quadrature for several $\alpha$ and $Z$;
2. the frozen mode formula (1.7) for variable $\alpha(x)$ at sample $x$;
3. the step-order defect formula (2.2) against direct evaluation of (2.8) and against the incomplete-gamma representation for several $(a,b,Z,x)$ with $0<a<b<\tfrac12$;
4. positivity of the bracket (2.3) and the explicit value (2.5);
5. the exact first-order coefficient in (3.5) and the convergence of the defect divided by $\varepsilon$ to that coefficient for $\varepsilon=10^{-2},10^{-3},10^{-4}$;
6. the theta functions $F'(x),F''(x)$ used in the theta check against the direct theta series and the modular formula, and the general step defect formula (2.11) on the classical theta remainder $q(e^x)$, including its nonzero value;
7. consistency of the general formula (2.11) with the direct two-stage definition of $V_\alpha^2F$ on the theta remainder.

The saved output is `verify_output.txt`, ending in `ALL CHECKS PASSED`. These computations corroborate, but are not part of, the proofs.

---

## 6. Scope, limitations, and what is not claimed

1. **One quantization only.** "Variable order" admits several inequivalent definitions in the literature. The theorem concerns the frozen-order (pointwise frozen archived Mellin symbol) quantization (1.5). It does not classify schemes in which the order is placed inside a Riemann–Liouville/Caputo differentiation before applying $D_x$, nor variable order depending on the Mellin variable $s$, nor nonlinear combinations of theta observables. For example, the alternative $U_\alpha=D_x\mathcal W_{1-\alpha(\cdot)}$ gives on a mode $f_Z$
   $$
   U_\alpha f_Z(x)=Z^{\alpha(x)}e^{Zx}
      \left(1+\frac{\alpha'(x)\log Z}{Z}\right),
   $$
   so it already differs from the frozen symbol at zero order in $\alpha'$; it is likewise not translation-invariant. We make no claim about whether some other variable-order construction could produce informative zero sets.

2. **Order range.** We assume $0<\alpha(x)<1$ and, in the step composition, $2\alpha(x)<1$. Variable orders crossing integers would require a separate treatment of the sign/branch conventions in $(-s/2)^\alpha$ and are left open.

3. **No RH or zero-set result.** Nothing here proves RH, locates zeros of $\zeta$, or gives a positivity/sign criterion. The results are exact operator-calculus formulas and an explicit obstruction to extending the archived constant-order group law.

4. **Numerical verification is finite.** The script samples finitely many points and quadratures; it corroborates formulas and does not certify any infinite statement.

5. **No literature-priority claim.** Gamma/Beta/incomplete-gamma identities, fractional calculus on the line, and the inequality $\cos(a\theta)>\cos^a\theta$ are standard; the contribution is their exact application to the frozen-order theta-kernel calculus and the explicit defect formulas.

---

## 7. Bottom line

The archived constant-order renormalized Hadamard calculus is an exact one-parameter group $\mathscr D_\alpha$ with Mellin symbol $(-s/2)^\alpha$ on theta-kernel remainders. Its canonical frozen-order extension to a variable order $\alpha(x)$ still acts on each Mellin mode by the pointwise frozen symbol, $V_\alpha e^{Zx}=Z^{\alpha(x)}e^{Zx}$, but it **does not** preserve a scalar Mellin symbol and **does not** satisfy the group law. The failure is explicit and quantitative:
$$
\bigl(V_\alpha^2-V_{2\alpha}\bigr)e^{Zx}(x)
 =\frac{Z^b-Z^a}{\Gamma(1-b)}
  \left[x^{-b}-e^{Zx}Z^b\Gamma(1-b,Zx)\right]\quad(x>0)
$$
for the step order $a<b$ across $x=0$, strictly nonzero for $Z\ne1$, with an explicit smooth-order first-order defect
$(\log Z)Z^a[\Re((Z+ik)^a)-Z^a]\,$ at $x=0$ for $\alpha_\varepsilon=a+\varepsilon\cos(kx)$. This closes the variable-order edge of the archived report in the negative for the frozen-order quantization while leaving all other variable-order conventions outside its scope.
