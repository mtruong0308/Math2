# Inertia dichotomy for signed distributed-order fractional Fourier multipliers on the torus

**Swarm:** `smy5elw3c` (Krein spaces via fractional calculus, open questions follow-up III), member `m4`, direction `d3`.

**One-line result.** For a finite signed Borel measure $\mu$ of compact support in $[0,\infty)$ (an *indefinite* order distribution), let $b=\max\operatorname{supp}\mu$ and $c_b=\mu(\{b\})$ be the top-order atom. If $b>0$ and $c_b\ne0$, then the self-adjoint Fourier multiplier $T_\mu$ on $L^2(\mathbb T)$ with symbol
$$
\varphi_\mu(x)=\int x^\alpha\,d\mu(\alpha),\qquad x\ge 0,
$$
has finite-dimensional negative spectral subspace for every spectral shift $\lambda$ exactly when $c_b>0$, and infinite-dimensional negative spectral subspace for every $\lambda$ exactly when $c_b<0$; at $b=0$ the symbol is constant and this conclusion fails. When the top atom vanishes, an explicit Abelian criterion on the top-order density decides the same dichotomy, and when neither an atom nor a limiting density is present the dichotomy can fail completely: an explicit finitely atomic signed measure is constructed for which $T_\mu+\lambda I$ has infinite-dimensional negative spectral subspace for **every** $\lambda\in\mathbb R$.

---

## 1. Setting and definitions

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ with the orthonormal Fourier basis $e_k(x)=(2\pi)^{-1/2}e^{ikx}$, $k\in\mathbb Z$, and let $L^2(\mathbb T)\cong \ell^2(\mathbb Z)$ via $u\leftrightarrow(\hat u(k))_{k\in\mathbb Z}$. Write $x^0:=1$ for every $x\ge 0$ (including $x=0$) and $0^\alpha:=0$ for $\alpha>0$.

**Definition 1.1 (order measure and symbol).** Let $\mu$ be a nonzero finite signed Borel measure on $[0,\infty)$ with compact support $K=\operatorname{supp}\mu\subset[0,B]$. Put
$$
b:=\max K\in[0,\infty),\qquad c_b:=\mu(\{b\}),
$$
and
$$
\varphi_\mu(x):=\int_K x^\alpha\,d\mu(\alpha)\qquad(x\ge 0).
$$
Note $\varphi_\mu(0)=\mu(\{0\})$, $\varphi_\mu$ is continuous on $[0,\infty)$, and $|\varphi_\mu(x)|\le \max(1,x^B)\,\|\mu\|_{\mathrm{TV}}$.

**Definition 1.2 (distributed-order multiplier).** Define the self-adjoint operator $T_\mu$ on $L^2(\mathbb T)$ by the Fourier multiplier
$$
(T_\mu u)\,\hat{}(k)=\varphi_\mu(k^2)\,\hat u(k),\qquad
D(T_\mu)=\Big\{u\in L^2(\mathbb T):\sum_{k\in\mathbb Z}|\varphi_\mu(k^2)|^2\,|\hat u(k)|^2<\infty\Big\}.
$$
Multiplication by a real sequence on $\ell^2(\mathbb Z)$ is self-adjoint, so $T_\mu=T_\mu^*$; it is a diagonal operator with eigenvalues $\varphi_\mu(k^2)$ and eigenvectors $e_k$. We also write, for $\lambda\in\mathbb R$,
$$
n_-(\mu,\lambda):=\#\{k\in\mathbb Z:\ \varphi_\mu(k^2)+\lambda<0\}\in\mathbb N\cup\{\infty\},
$$
and for the Fourier–Galerkin truncation $P_N$ onto $\operatorname{span}\{e_k:|k|\le N\}$ ($N\in\mathbb N_0$),
$$
n_-(\mu,\lambda;N):=\#\{k\in\mathbb Z:\ |k|\le N,\ \varphi_\mu(k^2)+\lambda<0\}.
$$

**Definition 1.3 (negative index).** On $D(T_\mu)$ consider the symmetric quadratic form $q_{\mu,\lambda}(u):=\langle (T_\mu+\lambda I)u,u\rangle=\sum_{k\in\mathbb Z}(\varphi_\mu(k^2)+\lambda)|\hat u(k)|^2$. By Sylvester's law in diagonal form, the maximal dimension of a subspace of $D(T_\mu)$ on which $q_{\mu,\lambda}$ is strictly negative equals $n_-(\mu,\lambda)$; if $n_-(\mu,\lambda)=p<\infty$ we say $q_{\mu,\lambda}$ has **negative index** $p$ (Pontryagin index $p$ in the Krein-space reading).

**Remark 1.4 (order range).** Although the motivating fractional powers satisfy $0<\alpha\le1$, all arguments below use only $0\le\alpha\le B<\infty$; the theorem is stated for arbitrary compact order support in $[0,\infty)$. The endpoints $\alpha=0$ (identity order) and $b=0$ (pure constant symbol) are treated separately in Theorem 1(3).

**Remark 1.5 (measure-theoretic content).** For a nonnegative $\mu$ one has $\varphi_\mu\ge0$ and $T_\mu\ge0$. Indefiniteness enters here through the *signed order measure*: negative coefficients at some orders. This is the "distributed-order" analogue of a difference of fractional powers, $T_\mu=\int(-\Delta)^\alpha\,d\mu(\alpha)$ spectrally on the circle. No single-order operator is the object of study.

**Remark 1.6 (relation to the archived boundary problem).** In the language of Open problem 8 of `results/fractional_qft_string_findings.tex` (the precise boundary between positive-metric and Krein-space models), $n_-(\mu,0)$ is exactly the negative-square index of the indefinite form $q_\mu$: a positive top atom gives a finite Pontryagin index and a negative top atom an infinite one. The present report settles this boundary only for the distributed-order Fourier-multiplier family below; it does not settle the general open problem, and no archived theorem is used.

---

## 2. Main results

### Theorem 1 (top-atom dichotomy)

Let $\mu\ne0$ be as in Definition 1.1, with $b=\max\operatorname{supp}\mu$ and $c_b=\mu(\{b\})$.

1. **(finite index; positive top atom, $b>0$)** If $b>0$ and $c_b>0$, then
   $$
   \lim_{x\to\infty}\frac{\varphi_\mu(x)}{x^b}=c_b>0.
   $$
   In particular $\varphi_\mu(x)\to+\infty$ as $x\to\infty$, $\varphi_\mu$ is bounded below, and:
   - $n_-(\mu,\lambda)<\infty$ for every $\lambda\in\mathbb R$;
   - $\lambda\mapsto n_-(\mu,\lambda)$ is nonincreasing, and
     $$
     n_-(\mu,\lambda)=0\quad\Longleftrightarrow\quad
     \lambda\ge \lambda_{\mathrm{sp}}(\mu):=\max_{k\in\mathbb Z}\big(-\varphi_\mu(k^2)\big);
     $$
   - moreover $\lambda_{\mathrm{sp}}(\mu)\le \lambda_{\mathrm{sym}}(\mu):=-\min_{x\ge0}\varphi_\mu(x)$, and $T_\mu+\lambda I\ge0$ if and only if $\lambda\ge\lambda_{\mathrm{sp}}(\mu)$;
   - for every $\lambda$ there is $N_0(\lambda)$ such that $n_-(\mu,\lambda;N)=n_-(\mu,\lambda)$ for all $N\ge N_0(\lambda)$ (the Galerkin indices stabilize).

2. **(infinite index; negative top atom, $b>0$)** If $b>0$ and $c_b<0$, then
   $$
   \lim_{x\to\infty}\frac{\varphi_\mu(x)}{x^b}=c_b<0.
   $$
   Hence $\varphi_\mu(x)\to-\infty$, and for every $\lambda\in\mathbb R$:
   - $n_-(\mu,\lambda)=\infty$;
   - there is $K(\lambda)$ such that $\varphi_\mu(k^2)+\lambda<0$ for every $|k|\ge K(\lambda)$; consequently
     $$
     n_-(\mu,\lambda;N)=2N+O(1)\quad(N\to\infty),\qquad
     \frac{n_-(\mu,\lambda;N)}{2N+1}\longrightarrow 1 .
     $$
   In particular $T_\mu$ is not bounded below and $q_\mu=q_{\mu,0}$ has infinite negative index.

3. **(endpoint $b=0$)** If $b=0$, then $\operatorname{supp}\mu=\{0\}$ and $\mu=c_0\delta_0$; hence $\varphi_\mu\equiv c_0$, $T_\mu=c_0 I$, and
   $$
   n_-(\mu,\lambda)=
   \begin{cases}
   0,&\lambda\ge -c_0,\\
   \infty,&\lambda<-c_0,
   \end{cases}
   \qquad
   \ker(T_\mu+\lambda I)=
   \begin{cases}
   0,&\lambda\ne -c_0,\\
   L^2(\mathbb T),&\lambda=-c_0.
   \end{cases}
   $$
   Thus a positive top atom at the endpoint $\alpha=0$ still gives an infinite negative index for all $\lambda<-c_0$, because the symbol is constant rather than tending to $+\infty$.

**Terminology.** Call $\lambda_{\mathrm{sym}}(\mu)=-\min_{x\ge0}\varphi_\mu(x)$ the *symbol positivity threshold* and $\lambda_{\mathrm{sp}}(\mu)=-\min_{k\in\mathbb Z}\varphi_\mu(k^2)$ the *spectral positivity threshold*. Always $\lambda_{\mathrm{sp}}\le\lambda_{\mathrm{sym}}$; equality may fail because the minimum of the continuous symbol need not be attained at an integer square $k^2$ (explicitly measured in Theorem 4).

### Theorem 2 (Abelian criterion: no top atom, but a limiting top density)

Let $b>0$, $c_b=\mu(\{b\})$, and suppose there exist $\eta>0$, $\gamma>-1$, $C\in\mathbb R$, $M<\infty$ and a measurable $w:(0,\eta)\to\mathbb R$ such that
$$
|\!w(\beta)\!|\le M\beta^\gamma,\qquad \lim_{\beta\downarrow0}\frac{w(\beta)}{\beta^\gamma}=C,
$$
and such that the restriction of $\mu$ to the open interval $(b-\eta,b)$ is absolutely continuous with density $w(b-\alpha)\,d\alpha$; the remaining part of $\mu$ may be an arbitrary finite signed measure on $[0,b-\eta]$ together with the atom $c_b\delta_b$. Then, with $t=\log x$,
$$
x^{-b}\varphi_\mu(x)
= c_b+\frac{C\,\Gamma(\gamma+1)}{t^{\gamma+1}}+o\!\left(\frac1{t^{\gamma+1}}\right)
\qquad(x\to\infty).
$$
In particular, if $c_b=0$ and $C\ne0$, then:

- $C>0$ gives $\varphi_\mu(x)\to+\infty$, and $n_-(\mu,\lambda)<\infty$ for every $\lambda$, with Galerkin stabilization as in Theorem 1(1);
- $C<0$ gives $\varphi_\mu(x)\to-\infty$, and $n_-(\mu,\lambda)=\infty$ for every $\lambda$, with $n_-(\mu,\lambda;N)/(2N+1)\to1$ as in Theorem 1(2).

The constant $C\Gamma(\gamma+1)$ is sharp: for $w(\beta)=\beta^\gamma$ (with $\eta>0$) one has $\int_0^\eta e^{-\beta t}\beta^\gamma d\beta=\Gamma(\gamma+1)t^{-\gamma-1}+O(e^{-\eta t})$, so $C=1$ and $\varphi(e^t)=e^t\Gamma(\gamma+1)t^{-(\gamma+1)}(1+o(1))$; the exact integrals for $\gamma=0,1,2$ are checked symbolically in `verify.py`.

### Theorem 3 (failure without a top atom or top density)

Set $r=\tfrac14$, $\beta_n=2^{-2^n}$, $\alpha_n=1-\beta_n$ for $n\ge1$, and define the finitely atomic signed measure
$$
\mu_*:=\sum_{n=1}^{\infty}(-1)^n\,r^n\,\delta_{\alpha_n}.
$$
Then:

1. $\mu_*$ is a finite signed Borel measure on $[0,1]$ with $\|\mu_*\|_{\mathrm{TV}}=\sum_{n\ge1}r^n=\tfrac13$, $\max\operatorname{supp}\mu_*=1$, and $\mu_*(\{1\})=0$; it has no top atom and no top density (its support is discrete accumulating at $1$).
2. $\varphi_{\mu_*}(x)$ takes positive and negative values diverging to $\pm\infty$ along subsequences: there exist integers $k_N\ge1$ ($N\ge2$) with
   $$
   k_N^2\in[A_N,B_N],\qquad
   A_N=e^{(s_*+\log2)/\beta_N},\quad B_N=e^{2s_*/\beta_N},\quad s_*=\log 5,
   $$
   and
   $$
   \operatorname{sgn}\varphi_{\mu_*}(k_N^2)=(-1)^{N+1},\qquad
   |\varphi_{\mu_*}(k_N^2)|\ge 0.03\,r^N A_N\longrightarrow+\infty .
   $$
3. Consequently, for **every** $\lambda\in\mathbb R$,
   $$
   n_-(\mu_*,\lambda)=\#\{k\in\mathbb Z:\varphi_{\mu_*}(k^2)+\lambda<0\}=\infty,
   $$
   so $T_{\mu_*}+\lambda I$ has infinite-dimensional negative spectral subspace for every real shift $\lambda$; moreover $T_{\mu_*}$ is unbounded above and below. In particular the conclusion of Theorem 1 cannot be recovered from “no top atom” or from positivity of finitely many moments (all moments $\int\alpha^j\,d\mu_*$ here exist and the total mass $\varphi_{\mu_*}(1)=\sum(-1)^nr^n=-1/5<0$ is not the deciding quantity).

The explicit constants $0.03$ and $s_*=\log 5$ come from the elementary estimates of Section 3.4 and are not optimized.

### Theorem 4 (exact two-term thresholds, count, and the flagship order pair $\alpha\in\{\tfrac12,1\}$)

Let $0\le p<q$ and $a>0$, $b>0$, and let
$$
\mu=a\,\delta_q-b\,\delta_p,\qquad
\varphi_\mu(x)=a x^q-b x^p\quad(x\ge0).
$$

1. **(symbol minimum and threshold)** If $p>0$, then $\varphi_\mu(0)=0$, and $\varphi_\mu$ has the unique global minimum on $[0,\infty)$ at
   $$
   x_m=\left(\frac{bp}{aq}\right)^{1/(q-p)},\qquad
   \varphi_\mu(x_m)=-\lambda_{\mathrm{sym}},\qquad
   \lambda_{\mathrm{sym}}=\frac{b(q-p)}{q}\left(\frac{bp}{aq}\right)^{p/(q-p)}>0.
   $$
   If $p=0$, then $\varphi_\mu(x)=a x^q-b$ is strictly increasing, $\varphi_\mu(0)=-b$, and $\lambda_{\mathrm{sym}}=b$.

2. **(exact spectral threshold)** For $p>0$ let $k_0\in\mathbb Z_{\ge0}$ maximize $\psi(k^2)$ where $\psi(y):=b\,y^p-a\,y^q$; equivalently $k_0^2$ is an integer square nearest to $x_m$ (so $k_0\in\{\lfloor\sqrt{x_m}\rfloor,\lceil\sqrt{x_m}\rceil\}$). Then
   $$
   \lambda_{\mathrm{sp}}=\max_{k\in\mathbb Z}\big(-\varphi_\mu(k^2)\big)=b\,k_0^{2p}-a\,k_0^{2q}.
   $$
   For $p=0$, $\lambda_{\mathrm{sp}}=b$ (attained at $k=0$). In all cases $T_\mu+\lambda I\ge0$ if and only if $\lambda\ge\lambda_{\mathrm{sp}}$; at $\lambda=\lambda_{\mathrm{sp}}$ the kernel is the span of the maximizing modes, and $\lambda_{\mathrm{sp}}\le\lambda_{\mathrm{sym}}$ with equality if and only if $x_m$ (for $p>0$) is an integer square.

3. **(exact negative index at $\lambda=0$)** If $p>0$,
   $$
   n_-(\mu,0)=2\left(\left\lceil\left(\frac ba\right)^{1/(2(q-p))}\right\rceil-1\right).
   $$
   If $p=0$,
   $$
   n_-(\mu,0)=1+2\left(\left\lceil\left(\frac ba\right)^{1/(2q)}\right\rceil-1\right).
   $$

4. **(exact index for every shift $\lambda$)** For $p>0$ and $\lambda\in\mathbb R$ put $M:=-\lambda$. One has $n_-(\mu,\lambda)=0$ for all $\lambda\ge\lambda_{\mathrm{sym}}$ (in particular at $\lambda=\lambda_{\mathrm{sym}}$, where the symbol is nonnegative). For $\lambda<\lambda_{\mathrm{sym}}$ the set $\{y>0:h(y)<M\}$ is an interval with endpoints
   - $(0,y_+(M))$ if $\lambda\le0$ (so $M\ge0$), where $y_+(M)$ is the unique root of $h(y)=M$ in $(x_m,\infty)$ (and $y_+(0)=\rho:=(b/a)^{1/(q-p)}$);
   - $(y_-(M),y_+(M))$ if $0<\lambda<\lambda_{\mathrm{sym}}$ (so $-\lambda_{\mathrm{sym}}<M<0$), where $0<y_-<x_m<y_+$ are the two roots of $h(y)=M$.
   With $Y_-:=0$ when $\lambda\le0$ and $Y_-:=y_-(M)$ when $0<\lambda<\lambda_{\mathrm{sym}}$, and $Y_+:=y_+(M)$,
   $$
   n_-(\mu,\lambda)=\mathbf 1_{\{\lambda<0\}}+2\,\max\!\Big(0,\ \big\lceil\sqrt{Y_+}\,\big\rceil-\big\lfloor\sqrt{Y_-}\,\big\rfloor-1\Big).
   $$
   For $p=0$,
   $$
   n_-(\mu,\lambda)=\mathbf 1_{\{\lambda<b\}}+2\,\max\!\Big(0,\ \Big\lceil\Big(\frac{b-\lambda}{a}\Big)^{1/(2q)}\Big\rceil-1\Big)
   \qquad(\text{with the second term }0\text{ if }\lambda\ge b).
   $$

5. **(flagship pair $p=\tfrac12,q=1$)** For $\mu=a\,\delta_1-b\,\delta_{1/2}$ one has $\varphi_\mu(x)=a x-b\sqrt{x}$, and with $y=\sqrt{x}$ this is the quadratic $a y^2-b y$:
   $$
   \lambda_{\mathrm{sym}}=\frac{b^2}{4a},\qquad
   \lambda_{\mathrm{sp}}=b\,k_0-a\,k_0^2,\quad k_0\in\mathbb Z_{\ge0}\ \text{nearest to }\frac{b}{2a},
   $$
   $$
   \lambda_{\mathrm{sym}}-\lambda_{\mathrm{sp}}=a\left(k_0-\frac{b}{2a}\right)^2\ge0,
   \qquad
   n_-(\mu,0)=2\left(\left\lceil\frac ba\right\rceil-1\right).
   $$
   For every $\lambda$ with $\lambda\le\lambda_{\mathrm{sym}}$, setting
   $k_\pm=\dfrac{b\pm\sqrt{b^2-4a\lambda}}{2a}$ and $L=\max(0,k_-)$, one has
   $$
   n_-(\mu,\lambda)=\mathbf 1_{\{\lambda<0\}}+2\,\max\!\big(0,\ \lceil k_+\rceil-\lfloor L\rfloor-1\big).
   $$

### Immediate consequences

**Corollary 5 (moments do not decide inertia).**
1. $\mu_1=\delta_1-10\delta_0$ has total mass $\int d\mu_1=-9<0$, yet $T_{\mu_1}$ has finite negative index, indeed $\varphi_{\mu_1}(k^2)=k^2-10$ and $n_-(\mu_1,0)=7$ ($k=0,\pm1,\pm2,\pm3$). Here $b=1$, $c_1=1>0$.
2. $\mu_2=2\delta_{3/4}-\delta_1+2\delta_0$ has total mass $\int d\mu_2=3>0$ **and** first order moment $\int\alpha\,d\mu_2=\tfrac12>0$, and $\varphi_{\mu_2}(k^2)>0$ for $|k|\le4$, yet $b=1$, $c_1=-1<0$, so $n_-(\mu_2,\lambda)=\infty$ for every $\lambda$ (explicitly $\varphi_{\mu_2}(k^2)=2k^{3/2}-k^2+2<0$ for all $|k|\ge5$).

Thus neither the total mass, nor the first moment, nor positivity of $\varphi_\mu(k^2)$ on a finite range of modes determines the inertia; the top atom does.

**Corollary 6 (higher-dimensional torus).** On $\mathbb T^d$, $d\ge1$, with modes $k\in\mathbb Z^d$ and $T_\mu e_k=\varphi_\mu(|k|^2)e_k$, the statements of Theorem 1 hold verbatim with
$n_-(\mu,\lambda)=\#\{k\in\mathbb Z^d:\varphi_\mu(|k|^2)+\lambda<0\}$; the proofs use only $|k|^2\to\infty$ as $|k|\to\infty$. In the negative-top-atom case the Galerkin density satisfies $n_-(\mu,\lambda;N)/(2N+1)^d\to1$ where the truncation is $|k|_\infty\le N$.

**Corollary 7 (contrast with $\mathbb R^d$).** On $\mathbb R^d$ the Fourier multiplier with continuous symbol $\varphi_\mu(|\xi|^2)$ is a multiplication operator on a non-atomic measure space. If $\inf_{x\ge0}\varphi_\mu(x)<0$ then the negative spectral subspace is infinite-dimensional, and if $\inf\ge0$ it is $\{0\}$. Hence no finite nonzero negative index can occur on $\mathbb R^d$; the compact torus is the setting where a finite Pontryagin index is possible.

**Corollary 8 (Pontryagin reading).** In the setting of Theorem 1(1), the form $q_\mu$ on $D(T_\mu)$ has finite negative index $p=n_-(\mu,0)$ and $L^2(\mathbb T)=\mathcal H_+\oplus\mathcal H_0\oplus\mathcal H_-$, where $\mathcal H_-=\operatorname{span}\{e_k:\varphi_\mu(k^2)<0\}$ has dimension $p$; the nondegenerate part is a Pontryagin-type form of index $p$. For $\mu=a\delta_q-b\delta_p$ with $p>0$ this index is the explicit integer $2(\lceil(b/a)^{1/(2(q-p))}\rceil-1)$ of Theorem 4(3). In the setting of Theorem 1(2) or Theorem 3 the negative index is infinite for every shift.

---

## 3. Proofs

### 3.1 A dominated-convergence lemma

**Lemma 9 (top-order limit).** Let $\mu\ne0$ be a finite signed Borel measure with compact support $K\subset[0,\infty)$, $b=\max K$. Then
$$
\lim_{x\to+\infty}x^{-b}\varphi_\mu(x)=\mu(\{b\}).
$$

*Proof.* Write $x^{-b}\varphi_\mu(x)=\int_K g_x(\alpha)\,d\mu(\alpha)$ with $g_x(\alpha)=x^{\alpha-b}=e^{-(b-\alpha)\log x}$. For $\alpha\le b$ and $x\ge1$ one has $0\le g_x(\alpha)\le1$, and $g_x(\alpha)\to 0$ for $\alpha<b$, $g_x(b)=1$. Since $|\mu|$ is a finite measure, dominated convergence yields $\int g_x\,d\mu\to\mu(\{b\})$. $\square$

### 3.2 Proof of Theorem 1

1. Let $b>0$, $c_b>0$. By Lemma 9, $\varphi_\mu(x)/x^b\to c_b$, so there is $X_0\ge1$ with $\varphi_\mu(x)\ge \tfrac{c_b}{2}x^b$ for all $x\ge X_0$. Since $b>0$, $\varphi_\mu(x)\to+\infty$. As $\varphi_\mu$ is continuous on $[0,\infty)$, it is bounded below and attains its minimum. For any fixed $\lambda\in\mathbb R$, choose $X_\lambda\ge X_0$ such that $\tfrac{c_b}{2}x^b\ge -\lambda$ for $x\ge X_\lambda$; then $\varphi_\mu(x)+\lambda\ge0$ for $x\ge X_\lambda$. Hence the set $\{k\in\mathbb Z:\varphi_\mu(k^2)+\lambda<0\}$ is contained in $\{k:k^2<X_\lambda\}$, which is finite: $n_-(\mu,\lambda)<\infty$. Monotonicity in $\lambda$ is immediate from the definition. Since $\varphi_\mu(k^2)\to+\infty$ as $|k|\to\infty$, the sequence $(\varphi_\mu(k^2))_{k\in\mathbb Z}$ attains a minimum at finitely many $k$, so $\lambda_{\mathrm{sp}}(\mu)=\max_k(-\varphi_\mu(k^2))$ is finite; and
   $$
   n_-(\mu,\lambda)=0\iff \forall k,\ \varphi_\mu(k^2)\ge-\lambda
   \iff -\lambda\le\min_k\varphi_\mu(k^2)\iff \lambda\ge\lambda_{\mathrm{sp}}(\mu).
   $$
   Consequently $T_\mu+\lambda I\ge0$ (as a quadratic form on $D(T_\mu)$) iff $\lambda\ge\lambda_{\mathrm{sp}}(\mu)$. Since $\{k^2:k\in\mathbb Z\}\subset[0,\infty)$ and the continuous $\varphi_\mu$ attains its minimum, $\min_k\varphi_\mu(k^2)\ge\min_{x\ge0}\varphi_\mu(x)$, i.e. $\lambda_{\mathrm{sp}}\le\lambda_{\mathrm{sym}}$. Finally, with $X_\lambda$ as above, any $N$ with $N^2\ge X_\lambda$ gives $n_-(\mu,\lambda;N)=n_-(\mu,\lambda)$: stabilization.

2. Let $b>0$, $c_b<0$. Lemma 9 gives $\varphi_\mu(x)/x^b\to c_b<0$ and $\varphi_\mu(x)\to-\infty$. For fixed $\lambda$, choose $K(\lambda)\ge1$ so that $\varphi_\mu(k^2)+\lambda<0$ for all $|k|\ge K(\lambda)$ (possible since $\varphi_\mu(k^2)\le \tfrac{c_b}{2}k^{2b}\to-\infty$). Then all $k$ with $|k|\ge K(\lambda)$ contribute to $n_-(\mu,\lambda;N)$ when $N\ge K(\lambda)$. Hence $n_-(\mu,\lambda)=\infty$ and
   $$
   n_-(\mu,\lambda;N)=\#\{k:|k|\le N\}-\#\{k:|k|\le N,\ \varphi_\mu(k^2)+\lambda\ge0\}
   =2N+1+O_\lambda(1)=2N+O(1),
   $$
   so the ratio tends to $1$. In particular $T_\mu+\lambda I$ is not bounded below for any $\lambda$. ∎

3. If $b=0$, then $K=\{0\}$ and $\mu=\mu(\{0\})\delta_0=:c_0\delta_0$, where $\alpha=0$ is the only order and $x^0=1$ for every $x\ge0$; hence $\varphi_\mu\equiv c_0$, $T_\mu=c_0I$. The stated count is immediate. $\square$

### 3.3 An Abelian (Laplace) lemma and proof of Theorem 2

**Lemma 10.** Let $\eta>0$.
1. If $w:(0,\eta)\to\mathbb R$ is bounded and $\lim_{\beta\downarrow0}w(\beta)=\ell$, then for $t\to+\infty$
   $$
   t\int_0^\eta e^{-\beta t}w(\beta)\,d\beta\longrightarrow \ell .
   $$
2. If $\gamma>-1$, $M<\infty$, $|w(\beta)|\le M\beta^\gamma$ and $w(\beta)/\beta^\gamma\to C$ as $\beta\downarrow0$, then
   $$
   t^{\gamma+1}\int_0^\eta e^{-\beta t}w(\beta)\,d\beta\longrightarrow C\,\Gamma(\gamma+1).
   $$

*Proof.* Substitute $s=\beta t$: $t^{\gamma+1}\int_0^\eta e^{-\beta t}w(\beta)\,d\beta=\int_0^{\eta t}e^{-s}s^\gamma\big[(s/t)^{-\gamma}w(s/t)\big]\,ds$. For $0<s\le\eta t$ the bracket is bounded by $M$ and, for each fixed $s>0$, tends to $C$ as $t\to\infty$. Extending the integrand by $0$ for $s>\eta t$, dominated convergence with the integrable majorant $M e^{-s}s^\gamma$ gives $C\int_0^\infty e^{-s}s^\gamma\,ds=C\Gamma(\gamma+1)$. Part 1 is the case $\gamma=0$ with $C=\ell$ (or the same substitution directly). $\square$

*Proof of Theorem 2.* Write $x=e^t$. By hypothesis,
$$
x^{-b}\varphi_\mu(x)=\int_{[0,b-\eta]}x^{\alpha-b}d\mu(\alpha)
+c_b+\int_{b-\eta}^{b}x^{\alpha-b}\,w(b-\alpha)\,d\alpha .
$$
The first integral is bounded in absolute value by $|\mu|([0,b-\eta])\,x^{-\eta}=O(e^{-\eta t})$, which is $o(t^{-\gamma-1})$ for every $\gamma>-1$ and $\eta>0$. The last integral, with $\beta=b-\alpha$, equals $\int_0^\eta e^{-\beta t}w(\beta)\,d\beta$. Lemma 10(2) gives $t^{\gamma+1}\int_0^\eta e^{-\beta t}w(\beta)\,d\beta\to C\Gamma(\gamma+1)$, so
$x^{-b}\varphi_\mu(x)=c_b+C\Gamma(\gamma+1)t^{-(\gamma+1)}+o(t^{-(\gamma+1)})$. When $c_b=0$ and $C\ne0$, the sign of $\varphi_\mu(x)$ equals $\operatorname{sgn}C$ for all sufficiently large $x$, and $|\varphi_\mu(x)|\asymp x^b/(\log x)^{\gamma+1}\to\infty$. The finite/infinite index statements then follow exactly as in the proof of Theorem 1(1),(2): a positive limit gives $\varphi_\mu(x)\ge x^b/(2(\log x)^{\gamma+1})>0$ for large $x$, leaving finitely many negative modes; a negative limit gives $\varphi_\mu(k^2)\to-\infty$, so all sufficiently large $|k|$ are negative. Galerkin stabilization/density follows from the same argument. $\square$

### 3.4 Proof of Theorem 3

Recall $r=1/4$, $\beta_n=2^{-2^n}$, $\alpha_n=1-\beta_n$, $c_n=(-1)^nr^n$. Since $\sum|c_n|=r/(1-r)=1/3<\infty$, $\mu_*:=\sum c_n\delta_{\alpha_n}$ converges in total variation; its support is $\{\alpha_n:n\ge1\}\cup\{1\}$, since $\alpha_n\uparrow1$. Hence $b=1$ and $\mu_*(\{1\})=0$. Also $\beta_{n+1}=\beta_n^2$, and for $N\ge2$, $\beta_{N-1}/\beta_N=2^{2^{N-1}}\ge4$. For $x>0$ put $t=\log x$. Directly from the definition,
$$
\varphi_{\mu_*}(x)=\sum_{n=1}^\infty (-1)^n r^n x^{1-\beta_n}=x\,G(t),\qquad
G(t):=\sum_{n=1}^\infty (-1)^n r^n e^{-\beta_n t}.
$$

Fix $N\ge2$ and $s\in[s_*+\log2,\,2s_*]$, where $s_*=\log5$, and set $t=s/\beta_N$. Split
$$
G(t)=(-1)^Nr^Ne^{-s}+R_N^>+R_N^<,
$$
where
$$
R_N^>=\sum_{j\ge1}(-1)^{N+j}r^{N+j}e^{-(\beta_{N+j}/\beta_N)s},
\qquad
R_N^<=\sum_{n=1}^{N-1}(-1)^nr^ne^{-(\beta_n/\beta_N)s}.
$$
For $R_N^>$: using $\beta_{N+j}/\beta_N=\beta_N^{2^j-1}\le\beta_N$ and $|e^{-u}-1|\le u$ for $u\ge0$,
$$
\Big|R_N^>-\sum_{j\ge1}(-1)^{N+j}r^{N+j}\Big|
\le \sum_{j\ge1} r^{N+j}\beta_N s
= r^N\,s\beta_N\frac{r}{1-r}
= r^N\,\frac{s\beta_N}{3}.
$$
Since $s\le2s_*=3.2189$ and $\beta_N\le\beta_2=1/16$, this normalized error is at most $3.2189/(48)<0.0671$. Moreover
$\sum_{j\ge1}(-1)^{N+j}r^{N+j}=(-1)^{N+1}r^{N+1}/(1+r)=-(-1)^Nr^N/5$ because $r=1/4$.

For $R_N^<$: $\beta_n\ge\beta_{N-1}$ for $n<N$, so
$$
|R_N^<|\le e^{-(\beta_{N-1}/\beta_N)s}\sum_{n=1}^{N-1}r^n
\le \frac13 e^{-(\beta_{N-1}/\beta_N)s}.
$$
Now $\beta_{N-1}/\beta_N=2^{2^{N-1}}$ (because $\beta_{n+1}=\beta_n^2$), and $r^N=4^{-N}$, so
$$
\frac{|R_N^<|}{r^N}\le \frac{4^N}{3}\,e^{-2^{2^{N-1}}(s_*+\log2)}
=\frac{4^N}{3}\,10^{-2^{2^{N-1}}} .
$$
For $N=2$ this equals $\frac{16}{3}\cdot10^{-4}<0.0006$; for $N\ge3$ it is far smaller (it equals $\frac{64}{3}10^{-16}$ at $N=3$ and decreases super-exponentially in $N$). Hence this normalized error is $<0.0006$ for all $N\ge2$.
Therefore, with $|E_N(s)|<0.068$,
$$
\frac{G(s/\beta_N)}{(-1)^N r^N}=e^{-s}-\frac15+E_N(s),\qquad |E_N(s)|<0.068 .
$$
For $s\in[s_*+\log2,2s_*]$ one has $e^{-s}\in[e^{-2s_*},e^{-(s_*+\log2)}]=[1/25,1/10]$, so $e^{-s}-\frac15\in[-0.16,-0.10]$. Hence
$-0.228\le G(s/\beta_N)/((-1)^Nr^N)\le -0.032<0$, so
$$
\operatorname{sgn}G(t)=(-1)^{N+1},\qquad |G(t)|\ge 0.03\,r^N \tag{3.4}
$$
for all $t\in[(s_*+\log2)/\beta_N,\ 2s_*/\beta_N]$.

Now set $A_N=e^{(s_*+\log2)/\beta_N}$, $B_N=e^{2s_*/\beta_N}$. Then
$B_N/A_N=e^{(s_*-\log2)/\beta_N}=e^{(\log(5/2))/\beta_N}\ge e^{16\log(5/2)}>4$ for $N\ge2$, and $A_N\ge e^{36}>9$. If $A\ge9$ and $B\ge2A$, then with $k=\lceil\sqrt A\rceil$,
$A\le k^2\le A+2\sqrt A+1\le 2A\le B$. Hence each interval $[A_N,B_N]$ contains an integer square $k_N^2$. At $x=k_N^2$, (3.4) gives
$$
\operatorname{sgn}\varphi_{\mu_*}(k_N^2)=\operatorname{sgn}G(\log k_N^2)=(-1)^{N+1},
\qquad
|\varphi_{\mu_*}(k_N^2)|=k_N^2|G(\log k_N^2)|\ge0.03\,r^N A_N\to+\infty .
$$
For even $N$, $\varphi_{\mu_*}(k_N^2)\le-0.03\,r^N A_N\to-\infty$. Given any $\lambda\in\mathbb R$, choose an even $N$ so large that $0.03\,r^N A_N>|\lambda|$; then $\varphi_{\mu_*}(k_N^2)+\lambda<0$. The intervals $[A_N,B_N]$ for even $N$ are pairwise disjoint because $A_{N+2}=e^{(\log10)/\beta_N^4}>e^{2s_*/\beta_N}=B_N$ for $\beta_N\le1/16$, so the $k_N$ are distinct; hence $n_-(\mu_*,\lambda)=\infty$. For odd $N$ the same argument gives $\varphi_{\mu_*}(k_N^2)\to+\infty$, so $T_{\mu_*}$ is unbounded above. This proves all assertions. $\square$

### 3.5 Proof of Theorem 4

Let $h(y):=a y^q-b y^p$ for $y\ge0$.

**Case $p>0$.** Then $h(0)=0$, $h(y)=y^p(a y^{q-p}-b)$ is negative on $(0,\rho)$ and positive on $(\rho,\infty)$, where $\rho=(b/a)^{1/(q-p)}$, and $h(y)\to+\infty$. Its derivative
$$
h'(y)=a q y^{q-1}-b p y^{p-1}=y^{p-1}\big(a q\,y^{q-p}-b p\big)
$$
has the unique positive zero $y=x_m:=(bp/(aq))^{1/(q-p)}$, with $h'<0$ on $(0,x_m)$ and $h'>0$ on $(x_m,\infty)$. Since $\varphi_\mu(x)=a x^q-bx^p=h(x)$ for all $x\ge0$, the unique minimum on $(0,\infty)$ is at $x_m$, and it is the global minimum since $\varphi_\mu(0)=0>h(x_m)$ because
$$
\varphi_\mu(x_m)=x_m^p\Big(a x_m^{q-p}-b\Big)
=x_m^p\Big(\frac{bp}{q}-b\Big)
=-\frac{b(q-p)}{q}\,x_m^p<0 .
$$
This gives $\lambda_{\mathrm{sym}}=-\varphi_\mu(x_m)=\frac{b(q-p)}q\big(\frac{bp}{aq}\big)^{p/(q-p)}>0$.

For the spectral threshold, $\lambda_{\mathrm{sp}}=\max_{k\ge0}\{-h(k^2)\}=\max_{k\ge0}\{b k^{2p}-a k^{2q}\}$. Since $h$ is strictly decreasing then strictly increasing, $-h$ is strictly increasing then strictly decreasing and attains its maximum over $\{k^2:k\in\mathbb Z_{\ge0}\}$ at the admissible square nearest to $x_m$, i.e. at $k_0^2$ with $k_0\in\{\lfloor\sqrt{x_m}\rfloor,\lceil\sqrt{x_m}\rceil\}$ (either one if $x_m$ is a perfect square). The formula $\lambda_{\mathrm{sp}}=b k_0^{2p}-ak_0^{2q}$ follows. Equality $\lambda_{\mathrm{sp}}=\lambda_{\mathrm{sym}}$ holds iff $h(k_0^2)=h(x_m)$, and strict monotonicity of $h$ on each side of $x_m$ gives $k_0^2=x_m$. At $\lambda=\lambda_{\mathrm{sp}}$ the kernel is the span of all modes attaining $\min_k\varphi_\mu(k^2)$: it is $\operatorname{span}\{e_{\pm k_0}\}$ when $k_0\ge1$, and $\operatorname{span}\{e_0\}$ when $k_0=0$ (which occurs when the nearest integer square to $x_m$ is $0$).

For the counts, note that for $y=k^2$ ($k\ge1$) we have $\varphi_\mu(k^2)=h(k^2)$. For $\lambda\in\mathbb R$, set $M=-\lambda$. By the shape of $h$:
- if $M<-\lambda_{\mathrm{sym}}$, then $h(y)>M$ for all $y>0$ and $\varphi_\mu(0)+\lambda=\lambda>\lambda_{\mathrm{sym}}>0$, so $n_-(\mu,\lambda)=0$;
- if $M\ge0$, then $h(0)=0\le M$ and the sublevel set is $\{y>0:h(y)<M\}=(0,Y_+(M))$ where $Y_+(M)$ is the unique root of $h(y)=M$ in $(x_m,\infty)$; for $M=0$ it is $(0,\rho)$;
- if $-\lambda_{\mathrm{sym}}<M<0$, then $h(0)=0>M$ and there are exactly two roots $0<Y_-<x_m<Y_+$ of $h(y)=M$, and $\{y>0:h(y)<M\}=(Y_-,Y_+)$.
In all cases with $M\ge-\lambda_{\mathrm{sym}}$, with the convention $Y_-=0$ for $M\ge0$,
$$
\{k\ge1:\varphi_\mu(k^2)<-\lambda\}=\{k\ge1:Y_-<k^2<Y_+\}
=\{k\in\mathbb Z:\sqrt{Y_-}<k<\sqrt{Y_+}\},
$$
whose cardinality is $\max(0,\lceil\sqrt{Y_+}\rceil-\lfloor\sqrt{Y_-}\rfloor-1)$: the largest integer below $\sqrt{Y_+}$ is $\lceil\sqrt{Y_+}\rceil-1$, the smallest integer above $\sqrt{Y_-}$ is $\lfloor\sqrt{Y_-}\rfloor+1$, and their difference plus one gives the formula (with the maximum $0$ when the interval is empty). The $k=0$ mode contributes iff $\varphi_\mu(0)+\lambda<0\iff\lambda<0$. This proves (4). At $\lambda=0$, $M=0$, $Y_+=\rho$, $Y_-=0$, and $\sqrt{\rho}=(b/a)^{1/(2(q-p))}$, giving (3).

**Case $p=0$.** Now $h(y)=a y^q-b$ is strictly increasing on $[0,\infty)$ with $h(0)=-b$, and $\varphi_\mu(x)=a x^q-b$. The unique minimizer is $x=0$ with value $-b$, so $\lambda_{\mathrm{sym}}=b$. Also $-\varphi_\mu(k^2)=b-a k^{2q}$ is maximal at $k=0$, so $\lambda_{\mathrm{sp}}=b$ (attained at $k=0$, kernel $\operatorname{span}\{e_0\}$ at $\lambda=b$). For general $\lambda$, the $k=0$ mode contributes iff $\lambda<b$; for $k\ge1$, $\varphi_\mu(k^2)+\lambda<0\iff a k^{2q}<b-\lambda\iff k<((b-\lambda)/a)^{1/(2q)}$. The number of integers $k\ge1$ strictly below $R=((b-\lambda)/a)^{1/(2q)}$ (provided $b-\lambda>0$) is $\lceil R\rceil-1$; taking the maximum with $0$ yields (4) for $p=0$. At $\lambda=0$, $R=(b/a)^{1/(2q)}$ and the $k=0$ mode contributes ($0<b$), giving (3).

**Flagship pair.** For $p=1/2$, $q=1$, writing $y=\sqrt x$ gives $\varphi_\mu(x)=a y^2-b y$; the formulas are the specialization $x_m=b^2/(4a^2)$, $\lambda_{\mathrm{sym}}=(b(q-p)/q)(bp/(aq))=b^2/(4a)$, and the quadratic roots $y_\pm=(b\pm\sqrt{b^2-4a\lambda})/(2a)$ in (4) (note $k_\pm$ there are the roots in $k=\sqrt{x}$, exactly $y_\pm$). The identity $\lambda_{\mathrm{sym}}-\lambda_{\mathrm{sp}}=a(k_0-b/(2a))^2$ is a direct square completion:
$b^2/(4a)-(b k_0-a k_0^2)=a k_0^2-b k_0+b^2/(4a)=a(k_0-b/(2a))^2$. The $\lambda=0$ count is (3) with $q-p=1/2$, so $2(q-p)=1$ and $(b/a)^{1/(2(q-p))}=b/a$. ∎

### 3.6 Proof of Corollaries 5–8

**Corollary 5.** For $\mu_1$: $\varphi_{\mu_1}(x)=x-10$, $b=1$, $c_1=1>0$; Theorem 1(1) gives finite negative index, and $\varphi_{\mu_1}(k^2)=k^2-10<0\iff k^2<10\iff |k|\le3$, giving $1+2\cdot3=7$ modes; the $p=0,q=1,a=1,b=10$ formula of Theorem 4(3) gives $1+2(\lceil\sqrt{10}\rceil-1)=7$. Total mass $\int d\mu_1=1-10=-9$. For $\mu_2$: $\varphi_{\mu_2}(x)=2x^{3/4}-x+2$, $b=1$, $c_1=-1<0$, so $n_-(\mu_2,\lambda)=\infty$ for every $\lambda$ by Theorem 1(2). Total mass $=2-1+2=3>0$; first moment $=2\cdot\frac34-1\cdot1+2\cdot0=\frac12>0$. For $k=0,1,2,3,4$ direct evaluation gives $2,3,4\sqrt2-2,6\sqrt3-7,2>0$; for $k\ge5$, $\varphi_{\mu_2}(k^2)<0\iff k^2-2>2k^{3/2}$; both sides are nonnegative and squaring reduces this to $k^4-4k^3-4k^2+4>0$, which holds for $k\ge5$ because the polynomial at $5$ equals $29>0$ and its derivative $4k(k^2-3k-2)>0$ for $k\ge4$.

**Corollary 6.** Repeat the proofs of Theorem 1 with the index set $\mathbb Z$ replaced by $\mathbb Z^d$; the only property used is that $\#\{k\in\mathbb Z^d:|k|^2<X\}<\infty$ for every $X<\infty$ and that $|k|^2\to\infty$ as $|k|\to\infty$. For the density in the negative case, all modes with $|k|\ge K$ are negative, and $\#\{|k|_\infty\le N\}=(2N+1)^d$.

**Corollary 7.** On $\mathbb R^d$, $T_\mu$ is multiplication by the continuous function $\xi\mapsto\varphi_\mu(|\xi|^2)$ on $L^2(\mathbb R^d_\xi)$ (via Fourier transform). If $\varphi_\mu$ has a negative value at some $x\ge0$, then by continuity there is a nonempty open set $U\subset\mathbb R^d$ with $\varphi_\mu(|\xi|^2)<0$ on $U$; the spectral subspace is the (infinite-dimensional) space of $L^2$ functions supported in $U$. If $\varphi_\mu\ge0$ everywhere, the operator is nonnegative with zero negative subspace.

**Corollary 8.** Diagonalize the quadratic form in the ONB $\{e_k\}$: $q_\mu(\sum u_ke_k)=\sum_k\varphi_\mu(k^2)|u_k|^2$ on the dense finite-support subspace, which is the form core. The negative index is the number of negative diagonal entries; the positive and null subspaces are described by the signs of $\varphi_\mu(k^2)$. In the finite-index case, restricting $q_\mu$ to $\mathcal H_+=\operatorname{span}\{e_k:\varphi_\mu(k^2)>0\}$ gives a positive definite form and $\mathcal H_-$ is finite-dimensional of dimension $p$; this is the standard Pontryagin-type fundamental decomposition for an indefinite form with finite negative index. The explicit value for the two-term measure is Theorem 4(3). ∎

---

## 4. Sharpness, endpoint discussion, and interpretation

**(a) Top atom versus lower-order negativity.** The mechanism is not the sign of the measure at low orders but the highest order present. A negative lower-order atom (a "ghost") is harmless for the finite-index property as long as the top atom is positive; it can produce a finite Pontryagin index whose exact value is given by Theorem 4(3). Conversely a negative top atom produces an infinite negative index regardless of positive lower-order masses (Corollary 5(2)).

**(b) The two thresholds.** For a general measure with $c_b>0$, the continuous symbol has a minimum $-\lambda_{\mathrm{sym}}$; the operator is nonnegative iff $\lambda\ge\lambda_{\mathrm{sp}}$, where $\lambda_{\mathrm{sp}}=-\min_{k}\varphi_\mu(k^2)\ge\lambda_{\mathrm{sym}}$. The gap $\lambda_{\mathrm{sp}}<\lambda_{\mathrm{sym}}$ occurs because only the integer-square modes $\{k^2\}$ are spectral. Theorem 4(5) quantifies the gap exactly for $\mu=a\delta_1-b\delta_{1/2}$: $\lambda_{\mathrm{sym}}-\lambda_{\mathrm{sp}}=a(k_0-b/(2a))^2$ with $k_0$ nearest integer to $b/(2a)$. For example $a=1,b=5/2$ gives $\lambda_{\mathrm{sym}}=25/16=1.5625$, $\lambda_{\mathrm{sp}}=3/2=1.5$, gap $1/16$.

**(c) Endpoints.** $b=0$ is genuinely exceptional: a positive atom at the only order gives a constant positive symbol, so the negative index is still infinite for $\lambda<-c_0$ (Theorem 1(3)). The endpoint $\alpha=0$ inside a multi-order measure enters through the $k=0$ mode: $\varphi_\mu(0)=\mu(\{0\})$, so an atom at order $0$ shifts the zero mode only; its sign decides whether $k=0$ belongs to the negative subspace at $\lambda=0$. The endpoint $q=1$ and $p=0$ are included in Theorem 4; the exponent range $0<\alpha\le1$ itself is not special, all proofs only need compact order support.

**(d) Vanishing top atom and borderline densities.** If $\mu(\{b\})=0$ and the top density vanishes to all orders (e.g. $C=0$ in Theorem 2), the elementary Abelian argument is inconclusive. Theorem 3 shows that the dichotomy can then fail maximally: sign oscillation at super-exponentially growing scales can make every shift have infinite negative index; hence some hypothesis beyond finite total variation is needed for a general classification. The construction of Theorem 3 uses atoms at $\alpha_n\uparrow1$ with alternating signs, which is exactly the mechanism by which the top atom is absent yet the Laplace transform $G(t)=\int e^{-\beta t}d\nu(\beta)$ (with $\nu$ the pullback of $\mu$ under $\alpha\mapsto b-\alpha$) changes sign infinitely often at super-exponentially spaced scales.

**(e) Finite sections.** In Fourier space the Galerkin truncation $P_NT_\mu P_N$ is diagonal with entries $\varphi_\mu(k^2)$, $|k|\le N$, so the finite-section index is exactly $n_-(\mu,\lambda;N)$; Theorem 1 gives stabilization in the finite case and density $1$ in the negative-top-atom case. As a non-diagonal finite-section application, on the discrete cycle $C_N$ with the integer symbol $\lambda_m=4\sin^2(\pi m/N)$ and the two-term measure $a\delta_2-b\delta_1$, the matrix $T_N=a L_N^2-bL_N$ is an integer symmetric circulant matrix whose exact negative inertia equals $2R_N+1_{\{N\ \mathrm{even},\ \delta<-1\}}$, where $R_N$ is the number of distinct roots of the Chebyshev polynomial $T_N(x)-1$ in $(\max(\delta,-1),1)$ with $\delta=1-b/(2a)$; this is checked against exact rational congruence elimination in `verify.py`. This is a consistency application, not used in the proofs.

**(f) Pauli–Villars reading.** A two-term measure $a\delta_q-b\delta_p$ with $a,b>0$ and $q>p$ has a negative lower-order atom (ghost) at order $p$ and a positive higher-order regulator at order $q$; the outcome is a *finite* Pontryagin index when the regulator is the top order. If the ghost sits at the top order ($-b\delta_q$ highest), the negative index is infinite. This is the distributed-order analogue of the usual Pauli–Villars sign rule.

---

## 5. Deterministic verification (`verify.py`)

`verify.py` runs deterministic symbolic and exact-arithmetic checks and prints `ALL CHECKS PASSED` on success. It verifies:

1. symbolic stationarity and the closed form of $\lambda_{\mathrm{sym}}$ for several rational pairs $(p,q)$, and the identity $\lambda_{\mathrm{sym}}-\lambda_{\mathrm{sp}}=a(k_0-b/(2a))^2$;
2. brute-force exact enumeration of negative modes versus the closed formulas of Theorem 4 for the pairs $p=\frac12,q=1$ and $p=0,q=1$ over grids of rational $(a,b,\lambda)$;
3. the moment counterexamples $\mu_1,\mu_2$ of Corollary 5 (masses, first moments, exact signs of $\varphi(k^2)$, finite/infinite growth);
4. the Abelian asymptotics of Theorem 2 via exact sympy integrals for $\gamma=0,1,2$ and the limits $t^{\gamma+1}\varphi(e^t)/e^t\to\Gamma(\gamma+1)$; plus sign/inertia tests for $w(\alpha)=1-\alpha$ and its negative;
5. the oscillation estimates of Theorem 3: high-precision evaluation of $G(t)$ on the theoretical intervals for $N=2,\dots,6$, sign $=(-1)^{N+1}$, the explicit error bound, the interval-ratio and integer-square existence inequalities;
6. exact rational congruence inertia (Sylvester) of $C_N$ circulant integer matrices $aL_N^2-bL_N$ versus the exact Sturm/Chebyshev root count for a list of $(N,a,b)$;
7. the two-dimensional torus count for $\mu_1$ ($29$ modes) and the endpoint $b=0$ truth table.

The numerical evaluations are corroborative only; no numerical value enters a proof.

---

## 6. Scope, limitations, and separation of material

**Archived material (not reproved, not claimed as new).**
- The Krein I and Krein II reports (`results/fractional_krein_space_findings/`, `results/fractional_krein_space_findings_ii/`) concern finite-cycle covariances, a boundary triple for the spectral fractional Dirichlet Laplacian with a point interaction, Pick kernels of $z^\alpha$, finite-rank indefinite weights and truncated sign-changing trigonometric weights, PT-symmetric finite lattices and rank-two circle perturbations, Grünwald–Letnikov Hermitian parts, fractional Källén–Lehmann Hankel/Pick objects, Caputo work forms, order barriers for higher-order Caputo forms, the two-sided fractional Sturm–Liouville boundary triple, and a uniform finite-size Weyl law. None of these is the distributed-order signed-measure Fourier multiplier considered here, and no theorem from them is used as a premise. The only shared background is the general Krein/Pontryagin interpretation of indefinite forms and the circle/Fourier setting.
- The adjacent relativistic-mechanics volumes (`results/relativistic_mechanics_findings*.tex` and the distributed-order proper-time reports `swarm_smy587bzq_m7`, `swarm_smy59d7ve_m7`, `swarm_smy5akore_m5`) treat *time-Caputo distributed-order relaxation along mass-shell characteristics*, with emphasis on the response kernel $Q_\mu$, complete monotonicity for positive measures, endpoint atoms, and kinetic conservation laws. They do not study self-adjoint spatial Fourier multipliers, negative spectral subspaces, or the inertia dichotomy of Theorems 1–4. Their definitions of distributed-order Caputo operators motivated the terminology; no proof or constant is taken from them.
- The archived QFT/reflection-positivity volumes concern reflection positivity of fractional covariance kernels and Källén–Lehmann spectral densities; those are different objects (Euclidean covariance positivity, Lorentzian spectral measures) from the spectral inertia of a signed order distribution.

**Classical tools.**
Dominated convergence with finite signed measures; Sylvester's law of inertia/diagonalization of forms in an orthonormal basis; the Laplace substitution and dominated convergence in Lemma 10; the Gamma integral $\int_0^\infty e^{-s}s^\gamma ds=\Gamma(\gamma+1)$; one-variable calculus (monotonicity and roots of $h$); integer-floor/ceiling counting; Chebyshev polynomial root structure and Sturm's theorem (used in the numerical application only); elementary algebra for integer squares in intervals.

**New material.**
The exact top-order limit theorem and the resulting finite/infinite inertia dichotomy (Theorem 1), the Abelian density criterion with the sharp constant $C\Gamma(\gamma+1)$ (Theorem 2), the explicit oscillating counterexample with fully explicit constants and interval geometry (Theorem 3), the exact two-term thresholds/counts including the symbol-versus-spectral threshold gap (Theorem 4), the moment counterexamples, and the precise statements for $\mathbb T^d$ and $\mathbb R^d$ (Corollaries 5–8). No literature-priority claim is made; the definitions and elementary character of the arguments are classical. A literature search for signed/distributed-order spatial multipliers found only standard distributed-order calculus with positive measures (e.g. Kochubei's distributed-order calculus) and thermodynamical nonnegativity discussions; no claim is made that the present elementary dichotomy is absent from or present in the literature.

**Limitations / what is not claimed.**
1. The operator is a diagonal Fourier multiplier on a torus (or a compact-order measure in frequency); no claim is made about non-diagonal nonlocal operators such as the restricted fractional Laplacian on an interval, variable-order operators, or pseudodifferential operators with non-constant coefficients.
2. For a general measure with $c_b=0$ and no limiting top density (and in the borderline $C=0$ of Theorem 2), no general classification is claimed beyond the counterexample of Theorem 3; deciding the inertia there can depend on fine oscillatory/Diophantine properties of the symbol at integer squares.
3. No rate of convergence in Lemma 9 is claimed for general measures (a rate requires a gap or a density hypothesis).
4. Theorem 3 does not claim that the spectrum of $T_{\mu_*}$ is all of $\mathbb R$, nor does it compute finite-section densities in the oscillatory example.
5. No physical interpretation (ghost fields, quantization, unitarity, reflection positivity, Källén–Lehmann reconstruction) is claimed; the words "ghost" and "Pontryagin index" are used in the linear-algebraic/operator-theoretic sense only.
6. All numerical/symbolic computations are corroborative. The proof of Theorem 3 uses the explicit bounds of Section 3.4; the constant $0.03$ and the interval endpoints are not optimized.

---

## 7. References and files

- `sources.md` in this directory: file-by-file overlap check and list of classical tools; no archived file was modified.
- `verify.py`, `verify_output.txt`: deterministic verification scripts and their output.
- Classical background cited in `sources.md`: dominated convergence, Gamma integral, Sylvester inertia, Sturm sequences, Chebyshev polynomials; distributed-order calculus background (Kochubei, arXiv:math-ph/0703046 and arXiv:0710.1710) for the positive-measure convention only.
