# The Caputo--Fabrizio exponential-kernel work form: exact Pontryagin index one, boundary ghost, and sharp boundary-defect threshold

**Member:** `m4` — **swarm:** `smy5g23om` — **direction:** `d11`.

**Status.** Complete, self-contained proofs of Theorems A--C below, with
deterministic symbolic and numerical verification in `verify.py` and saved
output in `verify_output.txt` ending in `ALL CHECKS PASSED`. No
literature-priority claim is made. Archived inputs, classical tools and new
material are separated in `sources.md`.

---

## 1. Setting and summary of results

Let $T>0$ and $0<\beta<1$. Put
$$
b:=\frac{\beta}{1-\beta}>0.
\tag{1.1}
$$
On the real Sobolev space $H^1(0,T)$ we use the **Caputo--Fabrizio derivative**
with the normalization $M(\beta)=1$:
$$
({}^{CF}D_{0+}^{\beta}v)(t)
 :=\frac{1}{1-\beta}\int_0^t e^{-b(t-s)}\,v'(s)\,ds,
 \qquad 0<t<T,
\tag{1.2}
$$
where $v'$ is the weak derivative in $L^2(0,T)$. (Multiplication of the
right-hand side by any fixed positive constant $M(\beta)>0$ multiplies the
work form below by $M(\beta)$ and the critical coupling $\lambda_c$ by the
same positive factor; the inertia indices are unchanged. We keep $M(\beta)=1$
throughout.) Define the **work quadratic form** and its symmetric
polarization by
$$
q_\beta(v):=\int_0^T v(t)\,({}^{CF}D_{0+}^{\beta}v)(t)\,dt,
\qquad
b_\beta(v,w):=\frac12\bigl(q_\beta(v+w)-q_\beta(v)-q_\beta(w)\bigr),
\qquad v,w\in H^1(0,T).
\tag{1.3}
$$
For a symmetric bilinear form $b$ on a real vector space $V$ (or its
complexification) we write
$$
\kappa_\pm(b):=\sup\bigl\{\dim V_0:\ V_0\subset V,\ \pm b(v,v)>0
 \ \text{for all }v\in V_0\setminus\{0\}\bigr\},
\qquad
\operatorname{rad}(b):=\{v:\ b(v,w)=0\ \forall w\in V\}.
\tag{1.4}
$$
Thus $\kappa_-$ is the Pontryagin (negative-square) index.

For $v\in H^1(0,T)$ put
$$
F:={}^{CF}D_{0+}^{\beta}v,
\qquad \ell(F):=\int_0^T F(t)\,dt,
\tag{1.5}
$$
and define the positive definite quadratic form on $L^2(0,T)$
$$
Q(F):=(1-\beta)\int_0^T |F(t)|^2\,dt+\frac{\beta}{2}\left(\int_0^T F(t)\,dt\right)^2.
\tag{1.6}
$$

### Theorem A (ODE representation, bijection, and exact quadratic identity)

Let $T>0$, $0<\beta<1$, $b=\beta/(1-\beta)$, and $v\in H^1(0,T)$. Then:

1. $F={}^{CF}D_{0+}^{\beta}v$ belongs to $H^1(0,T)$, satisfies $F(0)=0$, and
   $$
   (1-\beta)F'(t)+\beta F(t)=v'(t)\qquad\text{a.e. on }(0,T),
   \qquad\text{equivalently}\qquad
   F'(t)+bF(t)=\frac{v'(t)}{1-\beta}.
   \tag{1.7}
   $$
   Moreover
   $$
   v(t)=v(0)+(1-\beta)F(t)+\beta\int_0^t F(s)\,ds,\qquad 0\le t\le T.
   \tag{1.8}
   $$
2. The linear map
   $$
   J:H^1(0,T)\longrightarrow \mathbb R\times\mathcal F_0,
   \qquad
   J(v):=(v(0),F),
   \qquad
   \mathcal F_0:=\{F\in H^1(0,T):F(0)=0\},
   \tag{1.9}
   $$
   is a bijection. Its inverse is
   $$
   (c,F)\longmapsto v(t):=c+(1-\beta)F(t)+\beta\int_0^t F(s)\,ds.
   \tag{1.10}
   $$
3. The work form obeys the exact identity
   $$
   \boxed{\;
   q_\beta(v)
   =(1-\beta)\int_0^T |F(t)|^2\,dt
    +\frac{\beta}{2}\left(\int_0^T F(t)\,dt\right)^2
    +v(0)\int_0^T F(t)\,dt
   =Q(F)+\ell(F)\,v(0).
   \;}
   \tag{1.11}
   $$
   In particular, if $v(0)=0$, then $q_\beta(v)=Q(F)>0$ for every $v\ne0$.

### Theorem B (exact Pontryagin index on $H^1$ and on the left-vanishing hyperplane)

Fix $T>0$ and $0<\beta<1$. Then:

1. The symmetric form $b_\beta$ is bounded on $H^1(0,T)$ and has
   $$
   \boxed{\quad \kappa_-(b_\beta)=1,\qquad
   \kappa_+(b_\beta)=\infty,\qquad
   \operatorname{rad}(b_\beta)=\{0\}.\quad}
   \tag{1.12}
   $$
   Thus $b_\beta$ is a nondegenerate Pontryagin form of index exactly one.
2. On the hyperplane $\{v\in H^1(0,T):v(0)=0\}$ the form $b_\beta$ is
   positive definite:
   $$
   q_\beta(v)=Q({}^{CF}D_{0+}^{\beta}v)>0\qquad(v\ne0,\ v(0)=0),
   \tag{1.13}
   $$
   so the restriction has $(\kappa_+,\kappa_-,\operatorname{rad})
   =(\infty,0,\{0\})$.
3. An explicit negative direction is obtained as follows. Put
   $$
   Q_1:=\frac{1-\beta}{3}T^3+\frac{\beta}{8}T^4
       =\frac{T^3}{24}\bigl(8-8\beta+3\beta T\bigr)>0,
   \qquad
   M_*:=\frac{T^2}{4Q_1}=\frac{6}{T(8-8\beta+3\beta T)}>0,
   \tag{1.14}
   $$
   and
   $$
   v_*(t):=1-M_*(1-\beta)t-\frac{\beta M_*}{2}t^2,\qquad 0\le t\le T.
   \tag{1.15}
   $$
   Then ${}^{CF}D_{0+}^{\beta}v_*(t)=-M_*t$, and
   $$
   q_\beta(v_*)=M_*^2Q_1-\frac{M_*T^2}{2}
   =-\frac{T^4}{16Q_1}
   =-\frac{3T}{2(8-8\beta+3\beta T)}<0.
   \tag{1.16}
   $$

### Theorem C (sharp boundary-defect threshold at the left endpoint)

Fix $T>0$ and $0<\beta<1$, and for $\lambda\in\mathbb R$ define the
boundary-defect form
$$
q_{\beta,\lambda}(v):=q_\beta(v)+\lambda |v(0)|^2,
\qquad
b_{\beta,\lambda}(v,w):=b_\beta(v,w)+\lambda v(0)w(0),
\qquad v,w\in H^1(0,T).
\tag{1.17}
$$
Put
$$
\boxed{\;
\lambda_c(\beta,T):=\frac{T}{2\bigl(2(1-\beta)+\beta T\bigr)}
=\frac{T}{4-4\beta+2\beta T}>0.
\;}
\tag{1.18}
$$
Then:

1. **Subcritical regime $\lambda<\lambda_c(\beta,T)$.** The form
   $b_{\beta,\lambda}$ has
   $$
   \kappa_-(b_{\beta,\lambda})=1,\qquad
   \kappa_+(b_{\beta,\lambda})=\infty,\qquad
   \operatorname{rad}(b_{\beta,\lambda})=\{0\}.
   \tag{1.19}
   $$
   In particular $\lambda=0$ is subcritical for every $\beta,T$, so
   Theorem B(1) is the case $\lambda=0$ of this statement.
2. **Critical and supercritical regime $\lambda\ge\lambda_c(\beta,T)$.** The
   form $b_{\beta,\lambda}$ is positive definite on $H^1(0,T)$:
   $$
   q_{\beta,\lambda}(v)>0\qquad\text{for every }v\in H^1(0,T)\setminus\{0\}.
   \tag{1.20}
   $$
   Hence $\kappa_-(b_{\beta,\lambda})=0$, $\kappa_+(b_{\beta,\lambda})=\infty$,
   and $\operatorname{rad}(b_{\beta,\lambda})=\{0\}$. In particular the critical
   form at $\lambda=\lambda_c$ is **strictly positive definite, with no
   radical and no zero mode**.
3. **Sharpness and non-attainment at the critical point.** Define
   $$
   g:=\frac{1}{(1-\beta)+\beta T/2},\qquad C:=Tg=\frac{2T}{2(1-\beta)+\beta T}
   =4\lambda_c(\beta,T).
   \tag{1.21}
   $$
   Then the exact master identity
   $$
   \boxed{\;
   q_{\beta,\lambda}(v)
   =(1-\beta)\left\|F+\frac{v(0)}{2}g\,\mathbf 1\right\|_2^2
    +\frac{\beta}{2}\left(\ell(F)+\frac{v(0)}{2}gT\right)^2
    +\bigl(\lambda-\lambda_c(\beta,T)\bigr)v(0)^2
   \;}
   \tag{1.22}
   $$
   holds for every $v\in H^1(0,T)$ with $F={}^{CF}D_{0+}^{\beta}v$ and
   $\mathbf 1(t)\equiv1$. Moreover, for every sequence $\varepsilon_n\downarrow0$,
   the functions
   $$
   F_n(t):=-\frac g2\bigl(1-e^{-t/\varepsilon_n}\bigr)\in\mathcal F_0
   \tag{1.23}
   $$
   satisfy
   $$
   F_n+\frac g2\mathbf 1=\frac g2e^{-t/\varepsilon_n}\longrightarrow0
   \quad\text{in }L^2(0,T),
   \tag{1.24}
   $$
   and hence the corresponding $v_n=J^{-1}(1,F_n)$ obey
   $$
   q_{\beta,\lambda}(v_n)\longrightarrow\lambda-\lambda_c(\beta,T)
   \qquad(n\to\infty).
   \tag{1.25}
   $$
   Thus for every $\lambda<\lambda_c$ one has an explicit sequence with
   $q_{\beta,\lambda}(v_n)<0$ eventually, while at $\lambda=\lambda_c$
   $q_{\beta,\lambda_c}(v_n)\downarrow0$ and the infimum $0$ of the Rayleigh
   quotient $q_{\beta,\lambda_c}(v)/|v(0)|^2$ is not attained. Equivalently,
   since $q_{\beta,\lambda_c}(v)=q_\beta(v)+\lambda_c(\beta,T)|v(0)|^2$,
   $$
   \inf_{\substack{v\in H^1(0,T)\\ v(0)\ne0}}
   \frac{q_\beta(v)}{|v(0)|^2}
   =-\lambda_c(\beta,T)
   =-\frac{T}{2\bigl(2(1-\beta)+\beta T\bigr)},
   \tag{1.26}
   $$
   and this infimum is not attained either.
4. **Endpoint limits.**
   $$
   \lim_{\beta\downarrow0}\lambda_c(\beta,T)=\frac T4,\qquad
   \lim_{\beta\uparrow1}\lambda_c(\beta,T)=\frac12,\qquad
   \lim_{T\downarrow0}\lambda_c(\beta,T)=0,\qquad
   \lim_{T\to\infty}\lambda_c(\beta,T)=\frac1{2\beta}.
   \tag{1.27}
   $$
   For fixed $T$, the function $\beta\mapsto\lambda_c(\beta,T)$ is real
   analytic on $(0,1)$.

---

## 2. Proof of Theorem A

Let $v\in H^1(0,T)$, $0<\beta<1$, and $b=\beta/(1-\beta)$.

### 2.1 Proof of (1.7) and $F\in H^1(0,T)$ with $F(0)=0$

Set
$$
G(t):=\int_0^t e^{bs}v'(s)\,ds,\qquad 0\le t\le T.
$$
Since $s\mapsto e^{bs}v'(s)\in L^2(0,T)$, the indefinite integral $G$ belongs
to $H^1(0,T)$, has $G(0)=0$, and $G'=e^{bt}v'$ a.e. By (1.2),
$$
F(t)=\frac{e^{-bt}}{1-\beta}\,G(t)\quad\text{for a.e. }t,
\tag{2.1}
$$
so the continuous representative of $F$ belongs to $H^1(0,T)$ and
$F(0)=0$. Differentiating (2.1) a.e. gives
$$
F'=-bF+\frac{e^{-bt}}{1-\beta}G'(t)
   =-bF+\frac{v'}{1-\beta},
\tag{2.2}
$$
which is (1.7).

### 2.2 Proof of (1.8)

Multiply (1.7) by $1-\beta$:
$$
(1-\beta)F'(t)+\beta F(t)=v'(t).
$$
The right-hand side and both terms on the left are functions in $L^2(0,T)$,
so integrating over $(0,t)$ gives, for $0\le t\le T$,
$$
(1-\beta)F(t)+\beta\int_0^t F(s)\,ds=v(t)-v(0),
\tag{2.3}
$$
which is (1.8) (the constants agree at $t=0$ because $F\in H^1$ and
$F(0)=0$).

### 2.3 Proof of the bijection

We already proved that $J$ maps $H^1(0,T)$ into
$\mathbb R\times\mathcal F_0$. Conversely, let $c\in\mathbb R$ and
$F\in\mathcal F_0$. Define
$$
v(t):=c+(1-\beta)F(t)+\beta\int_0^t F(s)\,ds,\qquad 0\le t\le T.
\tag{2.4}
$$
Then $v\in H^1(0,T)$, $v(0)=c$, and
$$
v'(t)=(1-\beta)F'(t)+\beta F(t).
\tag{2.5}
$$
Let $\widetilde F:={}^{CF}D_{0+}^{\beta}v$. By Section 2.1,
$\widetilde F\in H^1(0,T)$, $\widetilde F(0)=0$, and
$$
\widetilde F'+b\widetilde F=\frac{v'}{1-\beta}
=F'+bF.
\tag{2.6}
$$
The difference $W:=\widetilde F-F$ satisfies $W\in H^1(0,T)$,
$W(0)=0$, and $W'+bW=0$ a.e. Multiplying by $e^{bt}$ gives
$(e^{bt}W)'=0$ a.e.; since $W$ is continuous and $W(0)=0$, we get $W\equiv0$.
Thus $\widetilde F=F$, and $J(v)=(c,F)$. Hence $J$ is surjective; it is
injective because (1.8) recovers $v$ from $(v(0),F)$. This proves (1.9)--(1.10).

### 2.4 Proof of the quadratic identity (1.11)

Using (1.8) with $c=v(0)$,
$$
v(t)=c+(1-\beta)F(t)+\beta\int_0^t F(s)\,ds.
$$
Therefore, with $F={}^{CF}D_{0+}^{\beta}v$,
\begin{align*}
q_\beta(v)
 &=\int_0^T v(t)F(t)\,dt\\
 &=c\int_0^T F(t)\,dt
   +(1-\beta)\int_0^T F(t)^2\,dt
   +\beta\int_0^T F(t)\int_0^t F(s)\,ds\,dt .
\end{align*}
By Fubini's theorem for real functions,
$$
\int_0^T F(t)\int_0^t F(s)\,ds\,dt
=\int_{0\le s\le t\le T}F(s)F(t)\,ds\,dt
=\frac12\left(\int_0^T F(s)\,ds\right)^2
=\frac12\ell(F)^2,
$$
since the complement of the triangle in the square has the same integral.
Thus
$$
q_\beta(v)=(1-\beta)\int_0^T F^2+\frac{\beta}{2}\ell(F)^2+c\,\ell(F)
=Q(F)+c\,\ell(F),
$$
which is (1.11). If $v(0)=0$, then $c=0$ and
$q_\beta(v)=Q(F)\ge(1-\beta)\|F\|_2^2$. If this is zero, then $F=0$ in
$L^2$, and $v(t)=(1-\beta)\cdot0+\beta\int_0^t0=0$; so $q_\beta(v)>0$ for
$v\ne0$. This proves Theorem A. $\square$

---

## 3. Proof of Theorem B

### 3.1 Boundedness

For $v\in H^1(0,T)$ and $F={}^{CF}D_{0+}^{\beta}v$,
$$
|F(t)|\le \frac{1}{1-\beta}\int_0^t e^{-b(t-s)}|v'(s)|\,ds ,
$$
hence by the $L^1$--$L^2$ convolution estimate (or Cauchy--Schwarz)
$$
\|F\|_2
\le\frac{1}{1-\beta}\Bigl(\int_0^T e^{-b\tau}\,d\tau\Bigr)\|v'\|_2
\le\frac{1}{(1-\beta)b}\|v'\|_2
=\frac1\beta\|v'\|_2.
\tag{3.1}
$$
Also $|\ell(F)|\le\sqrt T\|F\|_2$ and, since $v\in H^1$,
$$
|v(0)|\le T^{-1/2}\|v\|_2+\sqrt{\frac T3}\,\|v'\|_2
\tag{3.2}
$$
(obtained from
$T v(0)=\int_0^T v(t)\,dt-\int_0^T(T-s)v'(s)\,ds$). Therefore (1.11)
shows that $|q_\beta(v)|\le C_T\|v\|_{H^1}^2$ for a constant depending only
on $T,\beta$, and by polarization $b_\beta$ is bounded.

### 3.2 Positive index and the hyperplane $v(0)=0$

The subspace
$$
H_0:=\{v\in H^1(0,T):v(0)=0\}
$$
is infinite-dimensional. By (1.11) and $F(0)=0$,
$$
q_\beta(v)=Q(F)>0\qquad(v\in H_0\setminus\{0\}),
$$
because $Q(F)\ge(1-\beta)\|F\|_2^2>0$ unless $F=0$, and $F=0$ together
with $v(0)=0$ gives $v\equiv0$ by (1.8). Thus $\kappa_+(b_\beta)=\infty$
(after complexification the same infinite-dimensional positive subspace
exists).

### 3.3 Negative index at most one

We use the master identity (1.22) with $\lambda=0$, whose proof is given in
Section 4 below (and which uses only (1.11) and elementary algebra). It reads
$$
q_\beta(v)
=(1-\beta)\left\|F+\frac{v(0)}2g\,\mathbf 1\right\|_2^2
 +\frac{\beta}{2}\left(\ell(F)+\frac{v(0)}2gT\right)^2
 -\lambda_c(\beta,T)\,v(0)^2,
\tag{3.3}
$$
with $g$ and $\lambda_c$ as in (1.21) and (1.18). Since
$\lambda_c(\beta,T)>0$, any real linear subspace on which $q_\beta<0$
contains no nonzero vector with $v(0)=0$ (there $q_\beta=Q(F)>0$). Hence
the evaluation map $v\mapsto v(0)$ is injective on every negative-definite
subspace, and its dimension is at most one. Therefore
$\kappa_-(b_\beta)\le1$.

### 3.4 Existence of a negative direction and proof of (1.16)

Let $v_*(t)=1-M_*(1-\beta)t-\frac{\beta M_*}{2}t^2$ with
$M_*=T^2/(4Q_1)>0$ as in (1.14)--(1.15). By (1.10), $v_*$ corresponds to
$c=1$ and $F_*(t)=-M_*t\in\mathcal F_0$ (indeed
$v_*(t)=1+(1-\beta)(-M_*t)+\beta\int_0^t(-M_*s)\,ds$). Also
$$
q_\beta(v_*)=Q(F_*)+\ell(F_*)c
$$
with
$$
\ell(F_*)=-\frac{M_*T^2}{2},
\qquad
Q(F_*)=M_*^2\left(\frac{1-\beta}{3}T^3+\frac{\beta}{8}T^4\right)
=M_*^2Q_1.
$$
Using $M_*=\frac{T^2}{4Q_1}$,
$$
q_\beta(v_*)=\frac{T^4}{16Q_1}-\frac{T^4}{8Q_1}
=-\frac{T^4}{16Q_1}<0.
$$
Since $Q_1=\frac{T^3}{24}(8-8\beta+3\beta T)>0$, this is (1.16).
Combining with Section 3.3 gives $\kappa_-(b_\beta)=1$.

### 3.5 Radical

Suppose $b_\beta(v,w)=0$ for all $w\in H^1(0,T)$, and write
$(c,F)=(v(0),{}^{CF}D_{0+}^{\beta}v)$. Varying $w$ over the subspace
$w(0)=0$, which corresponds via $J$ to $(0,F')$, $F'\in\mathcal F_0$, and
using
$$
b_\beta(v,w)=\int_0^T\left[(1-\beta)F+\frac{\beta}{2}\ell(F)+\frac c2\right]F'\,dt,
\tag{3.4}
$$
we find that
$$
\int_0^T\left[(1-\beta)F(t)+\frac{\beta}{2}\ell(F)+\frac c2\right]F'(t)\,dt=0
\qquad\text{for all }F'\in\mathcal F_0.
\tag{3.5}
$$
Since $C_c^\infty(0,T)\subset\mathcal F_0$ is dense in $L^2(0,T)$ (and
$\mathcal F_0$ itself is dense in $L^2(0,T)$: for example, cut-offs of
$C_c^\infty$ approximate any $L^2$ function), (3.5) implies
$$
(1-\beta)F(t)+\frac{\beta}{2}\ell(F)+\frac c2=0
\qquad\text{a.e. on }(0,T).
\tag{3.6}
$$
Thus $F$ equals a constant almost everywhere. Since $F\in H^1(0,T)$ has a
continuous representative and $F(0)=0$, this forces $F\equiv0$. Inserting
$F=0$ in (3.6) gives $c=0$, hence $v=0$ by (1.8). Therefore
$\operatorname{rad}(b_\beta)=\{0\}$. This proves Theorem B. $\square$

---

## 4. Proof of Theorem C

### 4.1 The master identity (1.22)

Recall from (1.11) that, in the coordinates $J(v)=(c,F)$,
$$
q_\beta(v)=Q(F)+c\,\ell(F),\qquad
Q(F)=(1-\beta)\|F\|_2^2+\frac{\beta}{2}\ell(F)^2.
\tag{4.1}
$$
Let $\mathbf 1$ denote the constant function $1$ on $(0,T)$, and put
$$
g:=\frac{1}{(1-\beta)+\beta T/2}>0,\qquad
C:=Tg>0,\qquad
\lambda_c:=\frac C4.
\tag{4.2}
$$
For every $c\in\mathbb R$ and $F\in L^2(0,T)$,
\begin{align*}
Q\!\left(F+\frac c2g\mathbf 1\right)
 &=(1-\beta)\left\|F+\frac c2g\mathbf 1\right\|_2^2
   +\frac{\beta}{2}\left(\ell(F)+\frac c2gT\right)^2 \\
 &=Q(F)+c\,g\left((1-\beta)+\frac{\beta T}{2}\right)\ell(F)
   +\frac{c^2g^2}{4}\left((1-\beta)T+\frac{\beta T^2}{2}\right).
\end{align*}
Because $g\bigl((1-\beta)+\frac{\beta T}{2}\bigr)=1$ and
$$
\frac{g^2}{4}\left((1-\beta)T+\frac{\beta T^2}{2}\right)
=\frac{g^2T}{4}\left((1-\beta)+\frac{\beta T}{2}\right)
=\frac{gT}{4}
=\frac C4=\lambda_c,
$$
we obtain the algebraic identity
$$
Q\!\left(F+\frac c2g\mathbf 1\right)
=Q(F)+c\,\ell(F)+\lambda_c c^2.
\tag{4.3}
$$
Therefore
$$
q_\beta(v)=Q(F)+c\ell(F)
=Q\!\left(F+\frac c2g\mathbf 1\right)-\lambda_c c^2,
$$
and after adding $\lambda c^2$ we get
$$
q_{\beta,\lambda}(v)
=Q\!\left(F+\frac v02g\mathbf 1\right)
  +\bigl(\lambda-\lambda_c\bigr)v(0)^2.
\tag{4.4}
$$
Written explicitly, using (4.1), this is exactly (1.22):
$$
q_{\beta,\lambda}(v)
=(1-\beta)\left\|F+\frac{v(0)}2g\mathbf 1\right\|_2^2
 +\frac{\beta}{2}\left(\ell(F)+\frac{v(0)}2gT\right)^2
 +\bigl(\lambda-\lambda_c(\beta,T)\bigr)v(0)^2.
$$
Observe that
$$
\lambda_c=\frac C4=\frac{T}{4\bigl((1-\beta)+\beta T/2\bigr)}
=\frac{T}{2\bigl(2(1-\beta)+\beta T\bigr)}>0,
\tag{4.5}
$$
because $T>0$ and $2(1-\beta)+\beta T>0$.

### 4.2 Positive definiteness for $\lambda\ge\lambda_c$

Let $v\in H^1(0,T)\setminus\{0\}$.

If $\lambda>\lambda_c$ and $q_{\beta,\lambda}(v)\le0$, then (1.22) forces
$v(0)=0$ and $F+\frac{v(0)}2g\mathbf 1=F=0$ in $L^2$; hence $F=0$ and
$v(0)=0$, so $v=0$ by (1.8), contradiction. Thus $q_{\beta,\lambda}(v)>0$.

If $\lambda=\lambda_c$ and $q_{\beta,\lambda_c}(v)=0$, then both
nonnegative squares in (1.22) vanish. Hence
$$
F(t)=-\frac{v(0)}2g\quad\text{for a.e. }t\in(0,T).
\tag{4.6}
$$
Since $F\in H^1(0,T)$ has a continuous representative, (4.6) says that $F$
equals the constant $-\frac{v(0)}2g$ everywhere. Evaluating at $t=0$ and
using $F(0)=0$ gives $v(0)=0$, and then $F\equiv0$. By (1.8), $v\equiv0$,
contradiction. Thus $q_{\beta,\lambda_c}(v)>0$ for all nonzero $v$. This
proves (1.20) and also $\operatorname{rad}(b_{\beta,\lambda})=\{0\}$ in
the regime $\lambda\ge\lambda_c$, since a positive definite symmetric
form is nondegenerate. The subspace $\{v:v(0)=0\}$ is infinite-dimensional
and positive definite, so $\kappa_+= \infty$.

### 4.3 Subcritical regime $\lambda<\lambda_c$

Let $\varepsilon_n\downarrow0$ and define
$$
F_n(t):=-\frac g2\bigl(1-e^{-t/\varepsilon_n}\bigr),\qquad 0\le t\le T.
\tag{4.7}
$$
Then $F_n\in H^1(0,T)$, $F_n(0)=0$, and
$$
F_n(t)+\frac g2=\frac g2e^{-t/\varepsilon_n}\longrightarrow0
\quad\text{in }L^2(0,T)
\tag{4.8}
$$
by dominated convergence. Let $v_n\in H^1(0,T)$ be the unique function with
$J(v_n)=(1,F_n)$; by (1.10),
$$
v_n(t)=1+(1-\beta)F_n(t)+\beta\int_0^t F_n(s)\,ds,
\tag{4.9}
$$
so $v_n(0)=1$. Applying (1.22) with $v_n$ and $F_n$ gives
$$
q_{\beta,\lambda}(v_n)
=(1-\beta)\left\|F_n+\frac g2\mathbf 1\right\|_2^2
 +\frac{\beta}{2}\left(\ell(F_n)+\frac{gT}{2}\right)^2
 +\lambda-\lambda_c
\longrightarrow \lambda-\lambda_c<0.
\tag{4.10}
$$
Thus for large $n$, $q_{\beta,\lambda}(v_n)<0$, so a negative direction
exists.

On the other hand, any subspace $V_0$ on which
$q_{\beta,\lambda}<0$ has injective evaluation map $v\mapsto v(0)$:
if $v\in V_0\setminus\{0\}$ had $v(0)=0$, then (1.22) would give
$q_{\beta,\lambda}(v)=Q(F)>0$, contradiction. Hence $\dim V_0\le1$, so
$\kappa_-(b_{\beta,\lambda})\le1$, and the negative direction above gives
$\kappa_-(b_{\beta,\lambda})=1$. The positive index is infinite because
$H_0=\{v:v(0)=0\}$ is infinite-dimensional and $q_{\beta,\lambda}=Q(F)>0$
on $H_0\setminus\{0\}$. Finally, the radical is trivial: the argument of
Section 3.5 did not use the value of $\lambda$, because adding
$\lambda v(0)w(0)$ changes (3.4) only by adding
$\lambda c c'$, which disappears when $c'=0$; the same density argument
gives $F\equiv0$ and $c=0$. This proves (1.19).

### 4.4 Critical non-attainment and the infimum (1.26)

The sequence (4.10) at $\lambda=\lambda_c$ gives
$q_{\beta,\lambda_c}(v_n)\to0$ with $v_n(0)=1$ and $q_{\beta,\lambda_c}(v_n)>0$
(by Section 4.2). Since
$q_{\beta,\lambda_c}(v)=q_\beta(v)+\lambda_c|v(0)|^2$, this gives
$q_\beta(v_n)/|v(0)|^2\to-\lambda_c(\beta,T)$. Thus
$\inf_{v(0)\ne0}q_\beta(v)/|v(0)|^2=-\lambda_c(\beta,T)$, and this infimum
is not attained: if it were attained at some $v$ with $v(0)\ne0$, then
$q_{\beta,\lambda_c}(v)=q_\beta(v)+\lambda_c|v(0)|^2=0$, contradicting the
positive definiteness proved in Section 4.2. This proves (1.25)--(1.26).

### 4.5 Endpoint limits

From (1.18),
$$
\lambda_c(\beta,T)=\frac{T}{2(2(1-\beta)+\beta T)}.
$$
Taking the limits termwise gives
$$
\lim_{\beta\downarrow0}\lambda_c=\frac{T}{2\cdot2}=\frac T4,\qquad
\lim_{\beta\uparrow1}\lambda_c=\frac{T}{2T}=\frac12,
$$
$$
\lim_{T\downarrow0}\lambda_c=0,\qquad
\lim_{T\to\infty}\lambda_c=\frac{1}{2\beta}.
$$
The denominator never vanishes for $\beta\in(0,1)$, $T>0$, so
$\beta\mapsto\lambda_c(\beta,T)$ is real analytic there. This proves
Theorem C. $\square$

---

## 5. Scope, limitations, relation to archived work, and what is not claimed

**What is proved here.** For the exponential-kernel Caputo--Fabrizio derivative
of every order $0<\beta<1$ on a finite interval $(0,T)$:

1. the exact ODE/quadratic identity relating its work form to a positive
   quadratic form in $F={}^{CF}D_{0+}^\beta v$ and the left boundary trace
   $v(0)$ (Theorem A);
2. the exact Pontryagin classification on $H^1(0,T)$: one negative square,
   infinite positive index, trivial radical, with positivity on the
   left-vanishing hyperplane and an explicit negative vector (Theorem B);
3. the exact sharp threshold $\lambda_c(\beta,T)$ for the rank-one left
   boundary defect $+\lambda|v(0)|^2$, including the critical endpoint
   (strictly positive definite with unattained infimum) and the endpoint
   limits (Theorem C).

**What is not claimed.**

1. **No equivalence with power-law fractional calculus.** The
   Caputo--Fabrizio operator is an exponential-kernel memory operator; as
   recorded in the archived survey `results/fractional_calculus_survey.tex`
   (and references therein), it is not equivalent to the Riemann--Liouville
   or Caputo power-law calculus and does not inherit its semigroup/index
   laws automatically. We make no claim that it does; we only establish the
   exact quadratic-form identities above.
2. **No dynamics, no physical ghost interpretation.** The words
   "Pontryagin index" and "boundary ghost" refer to the inertia of the
   symmetric work form on $H^1(0,T)$ only. No fractional differential
   equation, Hamiltonian, quantization, or energy-dissipation theorem is
   constructed here.
3. **Restricted order and domain.** Only $0<\beta<1$, the one-sided left
   derivative on $(0,T)$, and real $H^1(0,T)$ are treated. Orders $\beta\ge1$,
   variable or distributed orders, Atangana--Baleanu or other kernels,
   two-sided derivatives, nonlinear forms, and higher Sobolev spaces are
   not treated here.
4. **Boundary defects.** Only the left boundary trace $v(0)$ is perturbed.
   A right-endpoint defect $\lambda|v(T)|^2$ is not classified here: in the
   coordinates of Theorem A it involves the endpoint trace $F(T)$ of the
   $L^2$-bounded variable $F$, which is not controlled by $L^2$ alone and
   requires a different domain/topology. Likewise multi-point or interior
   defects are outside this report.
5. **No literature-priority claim.** The classical tools used are
   elementary Sobolev calculus, Cauchy--Schwarz, Fubini, ODE uniqueness and
   Sylvester inertia. Archived inputs are only conventions and motivation;
   no archived theorem is re-proved or claimed as new.

**Relation to archived work.** Krein I `smy58rl4k_m8` treats the *Caputo*
(power-law kernel) work form on $H^1(0,T)$, obtaining a boundary-defect
identity with a singular convolution term and negative index one. Krein II
`smy5apaiy_m6` treats rank-one boundary forms for a two-sided fractional
Sturm--Liouville operator; Krein II `smy5apaiy_m7` and Krein III
`smy5elw3c_m1` treat higher-order Caputo work forms. The present report uses
the nonsingular exponential kernel of Caputo--Fabrizio, where the derivative
satisfies the elementary first-order ODE $(1-\beta)F'+\beta F=v'$; the
resulting quadratic identity, the critical coupling
$\lambda_c(\beta,T)=T/[2(2(1-\beta)+\beta T)]$, and the critical
non-attainment phenomenon are distinct from all archived statements and from
directions `d1`--`d10` on the present board.

---

## 6. Verification

`verify.py` (deterministic, SymPy plus high-precision NumPy/mpmath) checks:

1. exact symbolic ODE/representation identities and the quadratic identity
   (1.8), (1.11) on monomial bases for rational $\beta,T$;
2. exact symbolic algebra for the master identity (1.22), the formula
   (1.18), the explicit negative vector (1.14)--(1.16), and the limits
   (1.27);
3. independent numerical quadrature checks of (1.11) for generic
   non-rational $\beta,T$ and random polynomial test functions;
4. high-precision finite-dimensional inertia checks on polynomial bases,
   including the convergence of the finite-subspace critical couplings to
   $\lambda_c(\beta,T)$;
5. a piecewise-linear Galerkin discretization of $\mathcal F_0$ verifying
   the inertia transitions of Theorem C and the $O(h)$ convergence of the
   discrete threshold to $\lambda_c$;
6. the critical non-attainment sequence (1.23)--(1.25) and the strict
   positivity at $\lambda=\lambda_c$ on polynomial spaces.

The full output is saved in `verify_output.txt`; its last line is
`ALL CHECKS PASSED`.
