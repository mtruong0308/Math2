# Indefinite rank-one boundary forms for the two-sided fractional Sturm–Liouville operator: boundary triple, Weyl–Titchmarsh function, and sharp Pontryagin-index threshold

**Member m6, swarm `smy5apaiy`, direction d1.**
No literature-priority claim is made. All archived inputs and all new material are separated in `sources.md`.

---

## 0. Summary

Let $T>0$ and $1/2<\alpha\le 1$. Consider the two-sided fractional Sturm–Liouville expression
$$L_\alpha u:=D_{T-}^{\alpha}\,{}^C D_{0+}^{\alpha}u$$
introduced and studied in the archived Dirichlet spectral theorem [A]. In the present report we construct the **exact boundary triple** of its minimal symmetric realization at the right endpoint $T$, classify all self-adjoint extensions by a real parameter $\lambda\in\mathbb R\cup\{\infty\}$, compute the **Weyl–Titchmarsh function** $m(z)$ and the **Krein resolvent formula**, and determine the sharp threshold for the rank-one **indefinite boundary form**
$$Q_\beta(u)=Q_\alpha(u)+\beta\,|u(T)|^2,\qquad \beta\in\mathbb R,$$
where $Q_\alpha(u)=\|{}^C D_{0+}^{\alpha}u\|_2^2$ is the archived Dirichlet energy on the form domain $X_\alpha=I_{0+}^{\alpha}L^2(0,T)$.

The threshold is explicit:
$$G_T:=\|g_T\|_2^2=\frac{T^{2\alpha-1}}{(2\alpha-1)\Gamma(\alpha)^2},\qquad
\boxed{\ \beta_c:=-\frac1{G_T}=-\frac{(2\alpha-1)\Gamma(\alpha)^2}{T^{2\alpha-1}}.\ }$$
With $\beta_c<0$, the associated self-adjoint operator $A_\beta$ (defined precisely below) satisfies:

* $\beta>\beta_c$: $Q_\beta$ is positive definite and $A_\beta$ is strictly positive with zero negative eigenvalues;
* $\beta=\beta_c$: $Q_\beta\ge0$ has one-dimensional radical $\mathbb C q_0$, and $A_{\beta_c}\ge0$ has the simple zero eigenvalue with explicit eigenfunction
  $$q_0(t)=(I_{0+}^{\alpha}g_T)(t)
  =\frac{1}{\Gamma(\alpha)^2}\int_0^t(t-s)^{\alpha-1}(T-s)^{\alpha-1}\,ds;
  $$
* $\beta<\beta_c$: $Q_\beta$ has **Pontryagin index exactly $1$** (one negative square and no others), and $A_\beta$ has **exactly one simple negative eigenvalue**, the rest of its discrete spectrum being positive.

The threshold is attained, not merely approached. At $\alpha=1$ one recovers the classical Dirichlet-at-$0$/Robin-at-$T$ Laplacian with $\beta_c=-1/T$; at $\alpha=1/2$ the endpoint trace is unbounded, so the boundary form ceases to be defined. These endpoints are sharp.

---

## 1. Definitions, conventions, and archived inputs

Throughout, $L^2(0,T)$ is complex with inner product **linear in the first argument**,
$$\langle f,g\rangle:=\int_0^T f(t)\overline{g(t)}\,dt.$$
For $\alpha>0$ let
$$(I_{0+}^{\alpha}f)(t):=\frac1{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}f(s)\,ds,\qquad
(I_{T-}^{\alpha}f)(t):=\frac1{\Gamma(\alpha)}\int_t^T(s-t)^{\alpha-1}f(s)\,ds,$$
and set $I:=I_{0+}^{\alpha}$, so that $I^*=I_{T-}^{\alpha}$ (archived [A, §1 and Lemma 1(2)]). Define
$$X_\alpha:=I(L^2(0,T)),\qquad
g_T(s):=\frac{(T-s)^{\alpha-1}}{\Gamma(\alpha)}.$$
For $1/2<\alpha\le 1$ the archived Lemma 1 of [A] gives:
$$g_T\in L^2(0,T),\qquad
\|g_T\|_2^2=G_T=\frac{T^{2\alpha-1}}{(2\alpha-1)\Gamma(\alpha)^2},
\tag{1.1}$$
$$I,I^*\in\mathcal S_2\ \text{(Hilbert--Schmidt)},\qquad
K:=I^*I=I_{T-}^{\alpha}I_{0+}^{\alpha}\in\mathcal S_1,
\tag{1.2}$$
$$D_{T-}^{\alpha}g_T=0,\qquad D_{T-}^{\alpha}I_{T-}^{\alpha}h=h\quad(h\in L^2),
\tag{1.3}$$
where $D_{T-}^{\alpha}=-\frac d{dt}I_{T-}^{1-\alpha}$. (These are quoted, not reproved.) The range space $X_\alpha$ carries the closed positive form
$$Q_\alpha(I f):=\|f\|_2^2,\qquad f\in L^2(0,T).
\tag{1.4}$$
For $u=If\in X_\alpha$, the right endpoint trace is the bounded functional
$$u(T)=(If)(T)=\int_0^T g_T(s)f(s)\,ds=\langle f,g_T\rangle.
\tag{1.5}$$
Put
$$q_0:=I g_T\in X_\alpha.
\tag{1.6}$$
The positive self-adjoint operator associated with the form $Q_\alpha$ on the full domain $X_\alpha$ will be denoted by $A_N$, and the Friedrichs (Dirichlet) operator associated with the restriction $u(T)=0$ by $A_D$; both are recalled precisely in Theorem A below. We write
$$A_N^{-1}=II^*,\qquad D(A_N)=\operatorname{Ran}(II^*).
\tag{1.7}$$
Indeed $Q_\alpha(A_N^{-1}w,h)=\langle w,h\rangle$ for $w\in L^2$, $h\in X_\alpha$ is equivalent to $A_N^{-1}w=II^*w$; this is the archived Dirichlet analysis [A, Theorem 1] extended from the Dirichlet subspace to the full form domain $X_\alpha$.

> **Archived status of the boundary problem.** [A, Theorem 1] treats only the Dirichlet restriction $u(T)=0$ (the form domain $X_{\alpha,0}$), its spectrum and trace identity. The boundary triple, the classification of all self-adjoint extensions, the Weyl function, the Krein resolvent formula, and the indefinite rank-one form $Q_\beta$ are new here.

---

## 2. Main results

### Theorem A (minimal operator, boundary triple, and all self-adjoint extensions)

Assume $T>0$ and $1/2<\alpha\le1$. Put
$$q_0=I g_T,\qquad
D_0:=\{\,II^*w:\ w\in L^2(0,T),\ \langle w,q_0\rangle=0\,\},
\tag{A.1}$$
and define $T_0(II^*w):=w$ on $D_0$.

1. $D_0$ is dense in $L^2(0,T)$, $T_0$ is closed and symmetric, and
   $$D(T_0^*)=\{\,II^*w+c\,q_0:\ w\in L^2(0,T),\ c\in\mathbb C\,\},\qquad
   T_0^*(II^*w+c\,q_0)=w.
   \tag{A.2}$$
   The representation is unique.
2. Define on $D(T_0^*)$ the two linear functionals
   $$\Gamma_0(II^*w+c\,q_0):=c,\qquad
   \Gamma_1(II^*w+c\,q_0):=\langle w,q_0\rangle.
   \tag{A.3}$$
   Then $(\mathbb C,\Gamma_0,\Gamma_1)$ is a boundary triple for $T_0$: it maps $D(T_0^*)$ onto $\mathbb C^2$, one has
   $$\ker\Gamma_0\cap\ker\Gamma_1=D_0,$$
   and the Green identity holds:
   $$\langle T_0^*u,v\rangle-\langle u,T_0^*v\rangle
   =\Gamma_1(u)\overline{\Gamma_0(v)}-\Gamma_0(u)\overline{\Gamma_1(v)},
   \qquad u,v\in D(T_0^*).
   \tag{A.4}$$
   In particular the deficiency indices of $T_0$ are $(1,1)$.
3. For every $\lambda\in\mathbb R\cup\{\infty\}$ let
   $$D(T_\lambda):=\{u\in D(T_0^*):\ \Gamma_1(u)=\lambda\Gamma_0(u)\}\quad(\lambda\in\mathbb R),
   \qquad D(T_\infty):=\ker\Gamma_0,
   \tag{A.5}$$
   and set $T_\lambda:=T_0^*|_{D(T_\lambda)}$. Each $T_\lambda$ is self-adjoint, and every self-adjoint extension of $T_0$ is uniquely one of the $T_\lambda$. Moreover
   $$T_\infty=A_N\qquad(\text{free right trace; Neumann-type}),
   \tag{A.6}$$
   and
   $$T_{-G_T}=A_D\qquad(\text{Dirichlet }u(T)=0).
   \tag{A.7}$$

### Theorem B (Robin forms, Weyl–Titchmarsh function, and Krein resolvent formula)

Under the assumptions of Theorem A:

1. For $\beta\in\mathbb R$, the Hermitian form
   $$Q_\beta(u):=Q_\alpha(u)+\beta\,|u(T)|^2,\qquad u\in X_\alpha,
   \tag{B.1}$$
   is closed and semibounded below on $X_\alpha$. Let $A_\beta$ be its associated self-adjoint operator. Set
   $$\lambda(\beta):=-G_T-\frac1\beta\quad(\beta\in\mathbb R\setminus\{0\}),\qquad
   \lambda(\infty):=-G_T,\qquad \lambda(0):=\infty.
   \tag{B.2}$$
   Then $A_\beta=T_{\lambda(\beta)}$. Equivalently, for finite response parameter $\lambda\ne-G_T$,
   $$A_\lambda:=T_\lambda=A_\beta\quad\text{with}\quad \beta=-\frac1{\lambda+G_T}.
   \tag{B.3}$$
2. Put
   $$\sigma(A_N)=\{\mu_1\le\mu_2\le\cdots\},\qquad \mu_n>0,\quad\mu_n\to\infty,
   \tag{B.4}$$
   and let $\mu$ be the positive finite spectral measure of $A_N$ at $q_0$:
   $$\langle f(A_N)q_0,q_0\rangle=\int_0^\infty f(t)\,d\mu(t).
   \tag{B.5}$$
   Then
   $$\int_0^\infty d\mu(t)=\|q_0\|_2^2,\qquad
   \int_0^\infty t\,d\mu(t)=\|A_N^{1/2}q_0\|_2^2=Q_\alpha(q_0)=\|g_T\|_2^2=G_T.
   \tag{B.6}$$
   For $z\in\mathbb C\setminus\sigma(A_N)$ define
   $$m(z):=z\|q_0\|_2^2+z^2\langle(A_N-z)^{-1}q_0,q_0\rangle,
   \tag{B.7}$$
   $$\gamma(z):=(I+z(A_N-z)^{-1})q_0.
   \tag{B.8}$$
   Then
   $$m(z)=-G_T+\int_0^\infty\frac{t^2}{t-z}\,d\mu(t),
   \tag{B.9}$$
   so $m$ is a Herglotz–Nevanlinna function ($\operatorname{Im}m(z)>0$ for $\operatorname{Im}z>0$) and is real and **strictly increasing** on $(-\infty,0)$, with
   $$\lim_{x\downarrow-\infty}m(x)=-G_T,\qquad \lim_{x\uparrow0}m(x)=m(0)=0.
   \tag{B.10}$$
   Hence $m$ maps $(-\infty,0)$ bijectively onto $(-G_T,0)$.
3. For every $z\in\mathbb C\setminus\sigma(A_N)$,
   $$T_0^*\gamma(z)=z\,\gamma(z),\qquad \Gamma_0(\gamma(z))=1,\qquad
   \Gamma_1(\gamma(z))=m(z).
   \tag{B.11}$$
   For every real $\lambda$ and every $z\notin\sigma(A_N)$ with $m(z)\ne\lambda$, the Krein resolvent formula holds:
   $$(T_\lambda-z)^{-1}g=(A_N-z)^{-1}g
   +\frac{\langle g,\gamma(\bar z)\rangle}{\lambda-m(z)}\,\gamma(z),
   \qquad g\in L^2(0,T).
   \tag{B.12}$$
   In particular every $T_\lambda$ has compact resolvent.
4. For real $x\notin\sigma(A_N)$, $x$ is an eigenvalue of $T_\lambda$ ($\lambda\in\mathbb R$) if and only if $m(x)=\lambda$; the eigenspace is then one-dimensional and spanned by $\gamma(x)$. Moreover $0$ is an eigenvalue of $T_\lambda$ if and only if $\lambda=0$, in which case the kernel is exactly $\mathbb C q_0$.

### Theorem C (sharp Pontryagin index and negative eigenvalue count)

Let $\beta_c=-1/G_T<0$ be as in (1.1). The operator $A_\beta$ of Theorem B has the following exact index behaviour.

1. **Positive-definite range $\beta>\beta_c$.** The form $Q_\beta$ is positive definite and
   $$Q_\beta(If)=\|f\|_2^2+\beta|\langle f,g_T\rangle|^2
   \ge \min\{1,\,1+\beta G_T\}\,\|f\|_2^2>0.
   \tag{C.1}$$
   Consequently $A_\beta>0$ is strictly positive and has no negative eigenvalues.
2. **Critical point $\beta=\beta_c$.** The form is non-negative,
   $$Q_{\beta_c}(If)=\|f\|_2^2-\frac{|\langle f,g_T\rangle|^2}{G_T}\ge0,
   \tag{C.2}$$
   with one-dimensional radical $\operatorname{Rad}Q_{\beta_c}=\mathbb C\,q_0$. The associated operator satisfies
   $$A_{\beta_c}\ge0,\qquad
   \ker A_{\beta_c}=\mathbb C\,q_0,\qquad A_{\beta_c}q_0=0.
   \tag{C.3}$$
   Explicitly,
   $$q_0(t)=\frac{1}{\Gamma(\alpha)^2}\int_0^t(t-s)^{\alpha-1}(T-s)^{\alpha-1}\,ds
   =\frac{T^{2\alpha-1}}{\Gamma(\alpha)^2}\frac{u^\alpha}{\alpha}\,
   {}_2F_1(1-\alpha,1;\alpha+1;u)\Big|_{u=t/T},
   \tag{C.4}$$
   and $q_0(T)=\|g_T\|_2^2=G_T$.
3. **Indefinite range $\beta<\beta_c$.** The Hermitian form $Q_\beta$ has Pontryagin index exactly $1$: it is lower semibounded and has one negative square and no others. Equivalently, $A_\beta$ has exactly one simple negative eigenvalue $x_\beta<0$; all its remaining spectrum is positive and discrete. The eigenvalue is the unique solution $x_\beta\in(-\infty,0)$ of
   $$m(x_\beta)=\lambda(\beta)\in(-G_T,0),
   \tag{C.5}$$
   with eigenfunction $\gamma(x_\beta)$. In addition $x_\beta\downarrow-\infty$ as $\beta\downarrow-\infty$ and $x_\beta\uparrow0$ as $\beta\uparrow\beta_c$.
4. **Parameter form.** For the boundary parameter $\lambda\in\mathbb R\cup\{\infty\}$,
   $$A_\lambda\text{ has Pontryagin index }1
   \iff \lambda\in(-G_T,0);
   \tag{C.6}$$
   $$\ker A_\lambda\ne\{0\}\iff\lambda=0;$$
   and $A_\lambda>0$ for $\lambda\in(0,\infty)\cup(-\infty,-G_T)\cup\{\infty,-G_T\}$.

The threshold is sharp: at $\beta=\beta_c$ the zero mode (C.3) exists; for every $\beta>\beta_c$ there is no negative direction; for every $\beta<\beta_c$ the negative direction is explicit (e.g. $Q_\beta(q_0)=G_T(1+\beta G_T)<0$).

---

## 3. Proofs

### 3.1 Elementary facts

Recall $I$ and $I^*$ are injective. Injectivity of $I$ is classical (left inversion by $D_{0+}^{\alpha}$; quoted in [A, proof of Theorem 1]) and injectivity of $I^*$ follows from $D_{T-}^{\alpha}I^*h=h$ in (1.3). Hence $II^*$ is injective. Moreover $g_T\notin\operatorname{Ran}I^*$: if $g_T=I^*h$, then (1.3) gives $h=D_{T-}^{\alpha}I^*h=D_{T-}^{\alpha}g_T=0$ and $g_T=0$, contradiction. Consequently
$$q_0=I g_T\notin\operatorname{Ran}(II^*). \tag{3.1}$$
Indeed $II^*w=q_0$ would imply $I^*w=g_T$ by injectivity of $I$. This non-membership is exactly what produces the one-dimensional boundary quotient below.

### 3.2 Proof of Theorem A

**Density of $D_0$.** Suppose $h\in L^2$ satisfies $\langle h,II^*w\rangle=0$ for all $w\perp q_0$. Since $II^*$ is self-adjoint, $\langle II^*h,w\rangle=0$ for all $w\in\{q_0\}^{\perp}$, so $II^*h=\rho q_0$ for some $\rho\in\mathbb C$. By (3.1), $\rho=0$; since $II^*$ is injective, $h=0$. Thus $D_0^\perp=\{0\}$ and $D_0$ is dense.

**Closedness and symmetry.** If $II^*w_n\to u$ and $w_n\to w$ in $L^2$ with $w_n\perp q_0$, then $I^*w_n\to I^*w$ and $u=II^*w$; also $w\perp q_0$. Thus $T_0$ is closed. For $u=II^*w$, $v=II^*z\in D_0$,
$$\langle T_0u,v\rangle-\langle u,T_0v\rangle
=\langle w,II^*z\rangle-\langle II^*w,z\rangle=0$$
because $II^*$ is self-adjoint. Hence $T_0$ is symmetric.

**Adjoint.** Let $u\in D(T_0^*)$ and put $v:=T_0^*u$. For every $h\perp q_0$,
$$\langle h,u\rangle=\langle T_0(II^*h),u\rangle=\langle II^*h,v\rangle=\langle h,II^*v\rangle.$$
Therefore $u-II^*v\in(\{q_0\}^{\perp})^\perp=\mathbb C q_0$, i.e. $u=II^*v+cq_0$ with $c\in\mathbb C$. Conversely, if $u=II^*v+cq_0$ with $v\in L^2$ and $c\in\mathbb C$, then for every $h\perp q_0$,
$$\langle T_0(II^*h),u\rangle=\langle h,II^*v+cq_0\rangle=\langle h,II^*v\rangle=\langle II^*h,v\rangle,$$
so $u\in D(T_0^*)$ and $T_0^*u=v$. This proves (A.2); uniqueness follows from (3.1).

**Boundary triple.** Formula (A.4) was verified in the calculation above: for $u=II^*w+cq_0$, $v=II^*z+dq_0$,
$$\begin{aligned}
\langle T_0^*u,v\rangle-\langle u,T_0^*v\rangle
&=\langle w,II^*z+dq_0\rangle-\langle II^*w+cq_0,z\rangle\\
&=\bar d\,\langle w,q_0\rangle-c\,\langle q_0,z\rangle\\
&=\Gamma_1(u)\overline{\Gamma_0(v)}-\Gamma_0(u)\overline{\Gamma_1(v)} .
\end{aligned}$$
Clearly $\ker\Gamma_0\cap\ker\Gamma_1=D_0$. Surjectivity onto $\mathbb C^2$ is immediate: given $a,b\in\mathbb C$, take $c=a$ and $w=(b/\|q_0\|_2^2)q_0$; then $\Gamma_0(\cdot)=a$, $\Gamma_1(\cdot)=b$. Hence $(\mathbb C,\Gamma_0,\Gamma_1)$ is a boundary triple for $T_0$, and therefore [classical boundary-triple theorem] the deficiency indices are $\dim\mathbb C=1$ each.

**Self-adjoint extensions.** By the standard boundary-triple theorem (classical; see `sources.md`), the self-adjoint extensions of $T_0$ are exactly the restrictions of $T_0^*$ to the Lagrangian lines $\Gamma_1=\lambda\Gamma_0$ ($\lambda\in\mathbb R$) and $\Gamma_0=0$ ($\lambda=\infty$), which is (A.5). For $\lambda=\infty$, $D(T_\infty)=\ker\Gamma_0=\{II^*w\}=D(A_N)$ and $T_\infty(II^*w)=w=A_N(II^*w)$ by (1.7), proving (A.6). For $\lambda=-G_T$, the boundary condition is $\langle w,q_0\rangle=-G_Tc$. For $u=II^*w+cq_0=I(I^*w+cg_T)$ we have
$$u(T)=\langle I^*w+cg_T,g_T\rangle=\langle w,q_0\rangle+cG_T=0,$$
so $D(T_{-G_T})=\{u\in D(T_0^*):u(T)=0\}$. Green's identity and the self-adjointness just proved show that $T_{-G_T}$ is the self-adjoint operator of the Dirichlet restriction of $Q_\alpha$ to $\ker\{u\mapsto u(T)\}$; this is precisely $A_D$. This proves (A.7). $\square$

### 3.3 Proof of Theorem B

**Form realization and inverse formula.** Let $u=If\in X_\alpha$ and $h=Ik\in X_\alpha$. Then
$$Q_\beta(u,h)=Q_\alpha(u,h)+\beta\,u(T)\overline{h(T)}
=\langle f,k\rangle+\beta\langle f,g_T\rangle\langle g_T,k\rangle
=\langle f+\beta\langle f,g_T\rangle g_T,\ k\rangle. \tag{3.2}$$
For a given $w\in L^2$, the equation $A_\beta u=w$ with $u=If$ is therefore
$$f+\beta\langle f,g_T\rangle g_T=I^*w. \tag{3.3}$$
Write $f=I^*w+c\,g_T$. Since $\langle f,g_T\rangle=\langle I^*w,g_T\rangle+cG_T=\langle w,q_0\rangle+cG_T$, equation (3.3) becomes
$$c+\beta\big(\langle w,q_0\rangle+cG_T\big)=0
\quad\Longleftrightarrow\quad
c=-\frac{\beta}{1+\beta G_T}\langle w,q_0\rangle
\tag{3.4}$$
when $\beta\ne-1/G_T$. Hence
$$A_\beta^{-1}w=II^*w-\frac{\beta}{1+\beta G_T}\langle w,q_0\rangle\,q_0,
\qquad \beta\ne-\frac1{G_T},
\tag{3.5}$$
and $f=I^*w+c\,g_T$. Comparing with (A.3), for this $u$ we have
$$\Gamma_0(u)=c=-\frac{\beta}{1+\beta G_T}\Gamma_1(u),
\tag{3.6}$$
which is equivalent, for $\beta\ne0$, to
$$\lambda:=-G_T-\frac1\beta,\qquad \Gamma_1(u)=\lambda\Gamma_0(u).$$
For $\beta\ne0,-1/G_T$ the operator $A_\beta$ is self-adjoint (the form is closed and semibounded below, and the explicit boundary condition identifies its domain with $D(T_{\lambda(\beta)})$), so $A_\beta=T_{\lambda(\beta)}$. For $\beta=0$, (3.5) gives $A_0^{-1}=II^*$, hence $A_0=A_N=T_\infty$. At $\beta=\beta_c=-1/G_T$, equation (3.3) with $f=I^*w+c g_T$ gives $c+\beta_c(\Gamma_1(u)+cG_T)=0$, i.e. $\Gamma_1(u)=0$; this is the boundary condition $\lambda=0$ in (A.5), so $A_{\beta_c}=T_0$. For $\beta=\infty$ one restricts the form to $\ker\{u\mapsto u(T)\}$; by (A.7) the resulting self-adjoint operator is $T_{-G_T}=A_D$. This proves (B.1)–(B.3).

**Spectral measure and $m$.** Since $A_N^{-1}=II^*$ is trace class and injective, $A_N$ is positive self-adjoint with compact resolvent and spectrum (B.4). Since $q_0=I g_T\in X_\alpha=D(A_N^{1/2})$ and $Q_\alpha(q_0)=\|g_T\|_2^2$, the form-domain identity gives
$$\int_0^\infty t\,d\mu(t)=\|A_N^{1/2}q_0\|_2^2=Q_\alpha(q_0)=G_T;$$
the total mass is $\|q_0\|_2^2$. This is (B.6).

For $z\notin\sigma(A_N)$ the spectral theorem gives
$$\langle(A_N-z)^{-1}q_0,q_0\rangle=\int_0^\infty\frac{d\mu(t)}{t-z}.$$
From $z^2/(t-z)=t^2/(t-z)-t-z$ and (B.6),
$$\begin{aligned}
z\|q_0\|_2^2+z^2\int_0^\infty\frac{d\mu(t)}{t-z}
&=z\int_0^\infty d\mu(t)
 +\int_0^\infty\left(\frac{t^2}{t-z}-t-z\right)d\mu(t)\\
&=-\int_0^\infty t\,d\mu(t)+\int_0^\infty\frac{t^2}{t-z}\,d\mu(t)\\
&=-G_T+\int_0^\infty\frac{t^2}{t-z}\,d\mu(t).
\end{aligned}$$
This proves (B.9).

For $\operatorname{Im}z>0$, $\operatorname{Im}(t-z)<0$, hence $\operatorname{Im}\frac1{t-z}>0$; since $t^2d\mu$ is a positive measure supported on $(0,\infty)$, $\operatorname{Im}m(z)>0$. For $x<0$,
$$m'(x)=\int_0^\infty\frac{t^2}{(t-x)^2}\,d\mu(t)>0,$$
because $\mu\ne0$ (indeed $q_0\ne0$). As $x\uparrow0$, $t^2/(t-x)\to t$ and $t^2/(t-x)\le t$ for $x\le0$, so dominated convergence using $\int t\,d\mu=G_T$ gives $m(0)=0$. As $x=-R\downarrow-\infty$, $t^2/(t+R)\le t$ and tends to $0$ pointwise, so $m(-R)\to-G_T$. Thus (B.10) and the bijectivity of $m:(-\infty,0)\to(-G_T,0)$ follow from continuity and strict monotonicity.

**$\gamma(z)$ and Green data.** Set $\gamma(z):=(I+z(A_N-z)^{-1})q_0$. From $A_N(A_N-z)^{-1}=I+z(A_N-z)^{-1}$ and $A_N^{-1}II^*=I$, one checks
$$\gamma(z)=II^*\big[z(I+z(A_N-z)^{-1})q_0\big]+q_0.
\tag{3.7}$$
Because $T_0^*(II^*w+cq_0)=w$, with $w=z(I+z(A_N-z)^{-1})q_0$ and $c=1$, one obtains
$$T_0^*\gamma(z)=w=z(I+z(A_N-z)^{-1})q_0=z\,\gamma(z),$$
and $\Gamma_0(\gamma(z))=1$. Moreover
$$\Gamma_1(\gamma(z))=\langle z(I+z(A_N-z)^{-1})q_0,q_0\rangle
=z\|q_0\|^2+z^2\langle(A_N-z)^{-1}q_0,q_0\rangle=m(z),$$
proving (B.11). (Equivalently (3.7) uses $I+zR=A_NR$ with $R=(A_N-z)^{-1}$.)

**Krein formula.** Let $g\in L^2$, set $u_N:=(A_N-z)^{-1}g$, and put
$$a:=\frac{\langle g,\gamma(\bar z)\rangle}{\lambda-m(z)},\qquad u:=u_N+a\gamma(z).$$
Since $(T_0^*-z)u_N=g$ (because $u_N\in D(A_N)=\ker\Gamma_0$ and $T_0^*u_N=A_Nu_N$) and $(T_0^*-z)\gamma(z)=0$, we have $(T_0^*-z)u=g$. It remains to check the boundary condition $\Gamma_1(u)=\lambda\Gamma_0(u)$. We have $\Gamma_0(u)=a$ and
$$\Gamma_1(u_N)=\langle A_Nu_N,q_0\rangle
=\langle g,A_N(A_N-\bar z)^{-1}q_0\rangle
=\langle g,\gamma(\bar z)\rangle,$$
where we used that $A_N(A_N-z)^{-1}$ has adjoint $A_N(A_N-\bar z)^{-1}$ and $\gamma(\bar z)=A_N(A_N-\bar z)^{-1}q_0$. Therefore
$$\Gamma_1(u)=\langle g,\gamma(\bar z)\rangle+a\,m(z)
=a\,(\lambda-m(z))+a\,m(z)=\lambda a=\lambda\Gamma_0(u).$$
Thus $u\in D(T_\lambda)$ and $u=(T_\lambda-z)^{-1}g$, proving (B.12). Since the second term in (B.12) has rank one, $T_\lambda$ has compact resolvent.

**Eigenvalue criterion.** Suppose $x\in\mathbb R\setminus\sigma(A_N)$ and $T_\lambda u=xu$ with $0\ne u\in D(T_\lambda)$. Write $u=II^*w+cq_0$; then $w=xu$. If $c=0$, $u=II^*w\in D(A_N)$ and $A_Nu=xu$, impossible since $x\notin\sigma(A_N)$ and $u\ne0$. Thus $c\ne0$. Dividing by $c$ gives a nonzero solution of $T_0^*\gamma=x\gamma$ with $\Gamma_0=1$, namely $\gamma(x)$; by uniqueness in (A.2) and (B.11), $u=c\gamma(x)$ and $m(x)=\Gamma_1(\gamma(x))/\Gamma_0(\gamma(x))=\lambda$. Conversely, if $m(x)=\lambda$ with $x\notin\sigma(A_N)$, then $\gamma(x)\ne0$ satisfies $T_0^*\gamma=x\gamma$ and $\Gamma_1=\lambda\Gamma_0$, hence $\gamma(x)\in D(T_\lambda)$ is an eigenfunction. At $x=0$ we have $m(0)=0$ and $\gamma(0)=q_0$; if $T_\lambda u=0$ then $u=II^*w+cq_0$ with $w=0$, so $\Gamma_1=0=\lambda c$; if $\lambda\ne0$ then $c=0$, $u=0$, while if $\lambda=0$ then $u=cq_0$. This proves item 4. $\square$

### 3.4 Proof of Theorem C

Let $u=If$. By (1.5),
$$Q_\beta(u)=\|f\|_2^2+\beta|\langle f,g_T\rangle|^2. \tag{3.8}$$
By Cauchy–Schwarz, $|\langle f,g_T\rangle|^2\le G_T\|f\|_2^2$.

* If $\beta\ge0$, the right side of (3.8) is $\ge\|f\|_2^2$. If $-1/G_T<\beta<0$, then
  $$Q_\beta(If)\ge \|f\|_2^2+\beta G_T\|f\|_2^2=(1+\beta G_T)\|f\|_2^2>0.$$
  This proves (C.1) and positivity of the associated operator.
* For $\beta=\beta_c=-1/G_T$, (3.8) gives
  $$Q_{\beta_c}(If)=\|f\|_2^2-\frac{|\langle f,g_T\rangle|^2}{G_T}\ge0,$$
  with equality iff $f\in\mathbb C g_T$, i.e. $u\in\mathbb C q_0$. For $q_0=I g_T$,
  $$Q_{\beta_c}(q_0)=\|g_T\|_2^2-\frac{\|g_T\|_2^4}{G_T}=0.$$
  Hence the radical is exactly $\mathbb C q_0$. The associated operator is nonnegative and its kernel is the radical viewed as a subspace of the operator domain: $A_{\beta_c}q_0=0$ (equivalently $\gamma(0)=q_0$ in (B.11) and $\lambda(\beta_c)=0$). Formula (C.4) is quoted from [A, (3.6) and (3.9)]; at $u=1$ Gauss's summation formula gives $q_0(T)=T^{2\alpha-1}/((2\alpha-1)\Gamma(\alpha)^2)=G_T$.
* If $\beta<\beta_c$ (so $1+\beta G_T<0$), then $Q_\beta(q_0)=G_T+\beta G_T^2=G_T(1+\beta G_T)<0$, so the negative index is at least $1$. On the other hand, if $f\perp g_T$, then $Q_\beta(If)=\|f\|_2^2>0$; hence any negative-definite subspace of $Q_\beta$ intersects $\{g_T\}^{\perp}$ trivially, and its dimension is at most the codimension one of $\{g_T\}^{\perp}$ in $L^2$. Therefore the negative index is exactly $1$. For lower semiboundedness, when $\beta<0$,
  $$Q_\beta(If)\ge\|f\|_2^2+\beta G_T\|f\|_2^2=(1+\beta G_T)\|f\|_2^2,$$
  which is a finite (negative) lower bound; hence the associated self-adjoint operator is well defined (also directly by (3.5)–(3.6)). The operator's negative eigenvalue count is exactly one by item 4 of Theorem B: for the corresponding $\lambda(\beta)=-G_T-1/\beta\in(-G_T,0)$, equation $m(x)=\lambda$ has exactly one root $x_\beta<0$ because $m:(-\infty,0)\to(-G_T,0)$ is a strictly increasing bijection (B.10). It is simple because the eigenspace is spanned by $\gamma(x_\beta)$, and there are no other negative eigenvalues because all negative eigenvalues must solve the same unique equation. As $\lambda\uparrow0$ (i.e. $\beta\uparrow\beta_c$) monotonicity gives $x_\beta\uparrow0$, and as $\lambda\downarrow-G_T$ ($\beta\downarrow-\infty$) gives $x_\beta\downarrow-\infty$. This proves (C.3)–(C.5). Item 4 of Theorem C follows from (B.10)–(B.11) and the zero-mode discussion. $\square$

---

## 4. Endpoint sharpness and classical checks

### 4.1 The endpoint $\alpha=1/2$ is excluded

At $\alpha=1/2$,
$$\|g_T\|_2^2=\frac{1}{\Gamma(1/2)^2}\int_0^T\frac{ds}{T-s}=+\infty.$$
More quantitatively, with $g_{T,n}:=g_T\mathbf 1_{(0,T-1/n]}$,
$$\|g_{T,n}\|_2^2=\frac{1}{\pi}\log(Tn)\longrightarrow+\infty
\qquad(n\to\infty).$$
For $f_n:=g_{T,n}/\|g_{T,n}\|_2$ we have $\|f_n\|_2=1$ (so $Q_\alpha(I f_n)=1$), while
$$(I f_n)(T)=\langle f_n,g_T\rangle=\|g_{T,n}\|_2\to\infty.$$
Thus the endpoint trace is not continuous in the energy norm at $\alpha=1/2$; the rank-one form $\beta|u(T)|^2$ is not defined there. For every $\alpha>1/2$ the trace is bounded with exact norm $\|g_T\|_2=\sqrt{G_T}$ by (1.5)–(1.1). The endpoint $\alpha=1/2$ is therefore sharp.

### 4.2 The endpoint $\alpha=1$ recovers the classical Sturm–Liouville case

At $\alpha=1$, $I_{0+}^1$ and $I_{T-}^1$ are ordinary one-fold integrals, $D_{T-}^1{}^CD_{0+}^1=-d^2/dt^2$, and for $u\in H^1(0,T)$ with $u(0)=0$,
$$Q_1(u)=\int_0^T|u'(t)|^2\,dt,\qquad
G_T=T,\qquad \beta_c=-\frac1T.$$
The zero mode (C.4) is $q_0(t)=t$, and indeed $\int_0^T|q_0'|^2dt=T$ and $q_0(T)=T$, so $Q_{\beta_c}(q_0)=T-(1/T)T^2=0$. The form $Q_\beta$ is the standard Dirichlet-at-$0$/Robin-at-$T$ form: its associated operator is $-d^2/dt^2$ with boundary conditions
$$u(0)=0,\qquad u'(T)+\beta u(T)=0.$$
The exact threshold $\beta_c=-1/T$ is the classical capacity threshold (the minimum of $\int_0^T|u'|^2$ at $u(T)=1$ is $1/T$, attained at $u(t)=t/T$), and the boundary condition at $\beta=\beta_c$ is $u'(T)-u(T)/T=0$, whose solution $u(t)=t$ is the zero mode. Thus the fractional formulas reduce exactly to the classical ones at $\alpha=1$.

### 4.3 Behaviour at $\beta=0$ and $\beta=\infty$

At $\beta=0$, $Q_0=Q_\alpha$ on the full domain $X_\alpha$; its operator is $A_N=A_\infty$, the free-right-trace extension with $A_N^{-1}=II^*$. At $\beta=\infty$ the form is restricted to $u(T)=0$ and gives the archived Dirichlet operator $A_D=A_{-G_T}$ of [A, Theorem 1]. At $\beta=\beta_c$ the zero mode appears. The exact rank-one resolvent formula (3.5) at $\beta\to\infty$ gives
$$A_D^{-1}w=A_N^{-1}w-\frac1{G_T}\langle w,q_0\rangle\,q_0,
\qquad
\operatorname{tr}A_D^{-1}=\operatorname{tr}A_N^{-1}-\frac{\|q_0\|_2^2}{G_T},
\tag{4.1}$$
which is precisely the archived trace identity [A, (3.8)] (with $\operatorname{tr}A_N^{-1}=\operatorname{tr}K$). This confirms consistency with the archived Dirichlet spectral theorem; (4.1) is a corollary of the new resolvent formula, not claimed as new archived content.

---

## 5. Scope, limitations, and what is not claimed

1. **Parameter range and endpoint.** We treat $1/2<\alpha\le1$. For $\alpha\le1/2$ the endpoint trace fails to be bounded (Section 4.1), so the present rank-one boundary form is not defined. Orders $\alpha>1$ are not treated; in that range the form domain and the left-endpoint trace structure change and are outside this report.
2. **One boundary endpoint.** Only the right endpoint $T$ is a boundary degree of freedom in the natural space $X_\alpha=I_{0+}^{\alpha}L^2$: the left condition is encoded in the range space ($u(0)=0$ in the fractional sense). The boundary quotient is one-dimensional and the boundary triple is $(\mathbb C,\Gamma_0,\Gamma_1)$. No two-boundary-point extension or indefinite ambient Pontryagin space is constructed here.
3. **Operators versus physical models.** The results are operator-theoretic: they concern the two-sided fractional Sturm–Liouville form and its self-adjoint extensions. No claim is made about a physical ghost interpretation of the negative eigenvalue, nor about full fractional field quantization.
4. **What is not claimed.** We do not claim existence of closed-form eigenvalues of $A_\beta$ for general $\beta$ (the negative eigenvalue is characterized by the scalar equation (C.5)); we do not claim a heat-kernel asymptotics, determinant formula, or nonlocal boundary condition at both endpoints; we do not address the spectral fractional Laplacian point-interaction model of archived m2 (a different operator and a $2$-dimensional Krein boundary quotient), and no literature-priority claim is made.
5. **Classical inputs.** The boundary-triple classification theorem, the spectral theorem for compact self-adjoint operators, Hilbert–Schmidt/trace-class facts, Cauchy–Schwarz, dominated convergence, and Gauss's summation formula are classical; they are separated from the new material in `sources.md`.

---

## 6. Relation to archived work

* **Archived operator and Dirichlet theorem.** The operator $L_\alpha=D_{T-}^{\alpha}\,{}^CD_{0+}^{\alpha}$, the range space $X_\alpha=I_{0+}^{\alpha}L^2(0,T)$, the functional $g_T$, and the Dirichlet spectral theorem (including the trace identity (3.8)) are from `results/fractional_general_relativity_findings_ii/swarm_smy54b9w9_m1/report.md` [A], Lemmas 1 and Theorem 1. Our report uses these as quoted inputs and extends the analysis from the Dirichlet restriction to the full boundary triple and all Robin extensions.
* **Archived fractional Krein-space report m2 (different object).** The archived report `results/fractional_krein_space_findings/swarm_smy58rl4k_m2/report.md` studies the spectral fractional Dirichlet Laplacian $(-\Delta_D)^s$ on $(0,1)$ with a point interaction at $x=1/2$ in the Pontryagin ambient space $L^2(0,1)\oplus\mathbb C$ with an indefinite metric. Its boundary quotient is two-dimensional, its Weyl function is a generalized Nevanlinna function with a nonreal-spectrum window and Krein collisions. The present report studies a different operator (the two-sided Riemann–Liouville/Caputo Sturm–Liouville form), a one-dimensional boundary triple in ordinary $L^2$, an ordinary Herglotz–Nevanlinna function, and an explicit sharp critical coupling $\beta_c$ for a rank-one form. No theorem or formula from m2 is used or duplicated.
* **Other archived work.** The finite-cycle reflection forms and fractional Laplace spectral results in `results/fractional_krein_space_findings/` (m1, m3–m8) concern different objects. The operator-theoretic Dirichlet/compression analysis in `results/fractional_operator_spectral_theory_findings.tex` concerns the one-sided Caputo resolvent/determinant and is not used here. No archived file was modified.

---

## 7. Deterministic verification

`verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`) performs 60 deterministic checks with `sympy`, `mpmath`, and `numpy`, without randomness:

1. exact symbolic identities: derivative/antiderivative for $G_T$, the critical cancellation $G_T+\beta_cG_T^2=0$, explicit values of $\beta_c$ for rational $\alpha,T$, the classical $\alpha=1$ form, Gauss summation for $q_0(T)$, and the exact $\alpha=1/2$ divergence $\int_0^{T-1/n}(T-s)^{-1}ds=\log(Tn)$;
2. high-precision quadrature checks of $G_T=\|g_T\|_2^2$ and of the integral versus hypergeometric representation of $q_0$ for $\alpha\in\{0.55,0.6,0.75,0.9,1.0\}$; positivity/negativity of $Q_\beta$ above/below $\beta_c$;
3. exact Galerkin finite-section corroboration at $\alpha=3/4,T=1$ in the shifted Legendre basis: monotone convergence of $\operatorname{tr}K_N$ toward the archived exact trace, monotone convergence of the compressed Dirichlet trace toward the archived trace identity;
4. a finite-dimensional model of the boundary-triple Green identity (matching convention (A.4)) and a finite-spectral-measure check of the Stieltjes representation (B.9), strict monotonicity, limits (B.10), and uniqueness of the negative root (C.5).

All numerical computations are corroborative only; the proof of Theorems A–C is the analytic argument in Section 3.
