# Complete Pontryagin-index classification of the higher-order Caputo work form

**Member:** `m1` — **swarm:** `smy5elw3c` — **direction:** `d10`.

**Status.** Complete, self-contained proof of the classification below for every
order $\beta>0$ and every $T>0$, with explicit endpoint/radical statements,
deterministic symbolic and numerical verification in `verify.py`, and saved
output `verify_output.txt` ending in `ALL CHECKS PASSED`. No
literature-priority claim is made. Archived inputs and classical tools are
separated from the new material in §5 and in `sources.md`.

---

## 1. Setting and main theorem

### 1.1 The Caputo work form (archived setup)

Fix $T>0$ and $\beta>0$. Put
$$
n:=\lceil\beta\rceil\in\mathbb N,\qquad
\gamma:=n-\beta\in[0,1),
\tag{1.1}
$$
so that $\beta=n$ is allowed (then $\gamma=0$). For $v\in H^n(0,T)$ define the
Caputo derivative (exactly as in the archived report `smy5apaiy_m7`, eq. (1.1))
by
$$
{}^C D_{0+}^{\beta}v(t):=
\frac{1}{\Gamma(n-\beta)}\int_0^t (t-s)^{n-\beta-1}v^{(n)}(s)\,ds
\quad(\beta\notin\mathbb N),\qquad
{}^C D_{0+}^{n}v:=v^{(n)} .
\tag{1.2}
$$
The Caputo work form and its symmetric polarization are
$$
q_\beta(v):=\int_0^T v(t)\,{}^C D_{0+}^{\beta}v(t)\,dt,\qquad
b_\beta(v,w):=\tfrac12\bigl(q_\beta(v+w)-q_\beta(v)-q_\beta(w)\bigr),
\qquad v,w\in H^n(0,T).
\tag{1.3}
$$
As proved in the archived report, $b_\beta$ is a bounded symmetric bilinear form
on the real Hilbert space $H^n(0,T)$. Write
$$
\kappa_\pm(b_\beta):=\sup\bigl\{\dim V:\ V\subset H^n(0,T),\
\pm b_\beta(v,v)>0\ \text{for all }v\in V\setminus\{0\}\bigr\},
\qquad
\operatorname{rad}(b_\beta):=\{v:b_\beta(v,w)=0\ \forall w\in H^n(0,T)\}.
\tag{1.4}
$$
Here $\kappa_-$ is the Pontryagin (negative-square) index. We also use the
Riemann--Liouville fractional integral
$$
(I_{0+}^{\alpha}g)(t):=\frac{1}{\Gamma(\alpha)}\int_0^t (t-s)^{\alpha-1}g(s)\,ds
\quad(\alpha>0),\qquad I_{0+}^{0}g:=g,
\tag{1.5}
$$
and the Sobolev space $H_0^n(0,T)$, the closure of $C_c^\infty(0,T)$ in
$H^n(0,T)$, i.e.
$$
H_0^n(0,T)=\{v\in H^n(0,T):\ v^{(k)}(0)=v^{(k)}(T)=0,\ k=0,\dots,n-1\}.
\tag{1.6}
$$

### 1.2 Main theorem

**Theorem 1 (complete inertia and radical classification).**
Let $T>0$ and $\beta>0$, and put $n=\lceil\beta\rceil$. Then the following
trichotomy holds.

1. **Positive cosine range $\cos(\pi\beta/2)>0$**, equivalently
   $\beta\in(4k+3,\,4k+5)$ for some integer $k\ge -1$ (so $k=-1$ gives
   $0<\beta<1$ and $k=0$ gives $3<\beta<5$). Then
   $$
   \kappa_-(b_\beta)=n,\qquad
   \kappa_+(b_\beta)=\infty,\qquad
   \operatorname{rad}(b_\beta)=\{0\}.
   \tag{1.7}
   $$
   In particular $b_\beta$ is a nondegenerate Pontryagin form of index $n$.

2. **Negative cosine range $\cos(\pi\beta/2)<0$**, equivalently
   $\beta\in(4k+1,\,4k+3)$ for some integer $k\ge0$ (so $k=0$ gives
   $1<\beta<3$). Then
   $$
   \kappa_-(b_\beta)=\infty,\qquad
   \kappa_+(b_\beta)=n,\qquad
   \operatorname{rad}(b_\beta)=\{0\}.
   \tag{1.8}
   $$

3. **Odd-integer order $\beta=2m+1$**, $m\ge0$ (so $\cos(\pi\beta/2)=0$ and
   $n=\beta$). Then
   $$
   \kappa_+(b_\beta)=\kappa_-(b_\beta)=n=\beta,\qquad
   \operatorname{rad}(b_\beta)=H_0^{\beta}(0,T),
   \tag{1.9}
   $$
   which is infinite-dimensional of codimension $2\beta$ in
   $H^\beta(0,T)$, and the induced nondegenerate form on
   $H^\beta(0,T)/H_0^\beta(0,T)$ has signature $(\beta,\beta)$, i.e.
   $(\kappa_+,\kappa_-)=(\beta,\beta)$.

Equivalently, for every $\beta>0$,
$$
\boxed{\;
\kappa_-(b_\beta)=
\begin{cases}
\lceil\beta\rceil,&\cos(\pi\beta/2)\ge0,\\
\infty,&\cos(\pi\beta/2)<0,
\end{cases}
\qquad
\kappa_+(b_\beta)=
\begin{cases}
\lceil\beta\rceil,&\cos(\pi\beta/2)\le0,\\
\infty,&\cos(\pi\beta/2)>0,
\end{cases}
\;}
\tag{1.10}
$$
and $\operatorname{rad}(b_\beta)=H_0^n(0,T)$ if $\beta=n$ is odd, while
$\operatorname{rad}(b_\beta)=\{0\}$ in all other cases.

The theorem is invariant under the scaling $T$: replacing $v(t)$ by
$w(t/T)$ changes $b_\beta$ by the nonzero positive factor $T^{1-\beta}$ and
leaves inertia and radical unchanged. We keep $T>0$ throughout.

### 1.3 Consequences for the archived open problem

The Krein II report `smy5apaiy_m7` proved the Fourier sign law for
$q_\beta$ on $C_c^\infty(0,T)$ and left open the value of $\kappa_-(b_\beta)$
for $\beta\in(4k+3,4k+5)$; in particular, for $\beta\in(3,5)$ it wrote that
finite polynomial truncations were consistent with $4$ at $\beta=3.5$ and
$5$ at $\beta=4.5$ but no proof was claimed (§4.3 item 2 of that report).
Theorem 1 settles this completely:

* for $3<\beta\le4$ one has $\kappa_-(b_\beta)=4$;
* for $4<\beta<5$ one has $\kappa_-(b_\beta)=5$;
* at the odd endpoints $\beta=3$ and $\beta=5$ one has
  $\kappa_\pm(b_\beta)=\beta$ and $\operatorname{rad}(b_\beta)=H_0^\beta$;
* the same statement holds on every open interval $(4k+3,4k+5)$:
  $\kappa_-(b_\beta)=\lceil\beta\rceil$.

Theorem 1 also recovers, as special cases, the archived results: the range
$0<\beta<1$ gives $\kappa_-=1$, $\kappa_+=\infty$, radical $0$ (Krein I
report `smy58rl4k_m8`, Theorem B); the odd-integer radical contains
$C_c^\infty(0,T)$ and the endpoint $\beta=1$ has
$\kappa_\pm=1$, $\operatorname{rad}=H_0^1$ (Krein II report `smy5apaiy_m7`,
Theorem 1(4)--(5)). The positive-index values $\kappa_+$ on the remaining
ranges are also new.

---

## 2. Proof of Theorem 1

### 2.1 Coordinate decomposition

**Lemma 1 (coordinates $u=v^{(n)}$ and left jet).**
The map
$$
H^n(0,T)\longrightarrow L^2(0,T)\oplus\mathbb R^n,\qquad
v\longmapsto \bigl(u,a\bigr),\qquad
u:=v^{(n)},\quad a=(a_0,\dots,a_{n-1}),\quad a_k:=v^{(k)}(0),
\tag{2.1}
$$
is a linear isomorphism, with inverse
$$
v(t)=I_{0+}^{n}u(t)+\sum_{k=0}^{n-1}a_k\frac{t^k}{k!}.
\tag{2.2}
$$
Put $g:=I_{0+}^{\gamma}u\in L^2(0,T)$ (so $g=u$ when $\gamma=0$) and define
$$
A(u):=\int_0^T (I_{0+}^{n}u)(t)\,g(t)\,dt,\qquad
\ell_k(u):=\frac{1}{k!}\int_0^T t^k g(t)\,dt\quad (k=0,\dots,n-1).
\tag{2.3}
$$
Then
$$
q_\beta(v)=A(u)+\sum_{k=0}^{n-1}a_k\ell_k(u),
\tag{2.4}
$$
and $A(u)=Q_\beta(g)$, where
$$
Q_\beta(g):=\int_0^T g(t)\,(I_{0+}^{\beta}g)(t)\,dt
=\frac{1}{2\Gamma(\beta)}\int_0^T\int_0^T |t-s|^{\beta-1}g(t)g(s)\,dt\,ds.
\tag{2.5}
$$
Consequently, for $v=(u,a)$ and $v'=(u',a')$,
$$
b_\beta(v,v')=A_b(u,u')+\frac12\left(\sum_{k=0}^{n-1}a_k\ell_k(u')+
\sum_{k=0}^{n-1}a'_k\ell_k(u)\right),
\tag{2.6}
$$
where $A_b(u,u')=\tfrac12\bigl(A(u+u')-A(u)-A(u')\bigr)$.

**Proof.** Formula (2.2) is Taylor's formula with integral remainder for
$v\in H^n(0,T)$; it shows that (2.1) is bijective and gives the inverse
formula. Since
${}^C D_{0+}^{\beta}v=I_{0+}^{\gamma}v^{(n)}=I_{0+}^{\gamma}u$ for all
$\beta>0$ (with $I^0=\mathrm{id}$ when $\beta$ is an integer), we get
$$
q_\beta(v)=\int_0^T\Bigl(I_{0+}^{n}u(t)+\sum_{k=0}^{n-1}a_k\frac{t^k}{k!}\Bigr)g(t)\,dt,
$$
which is (2.4). Moreover, $I_{0+}^{\beta}g=I_{0+}^{\beta}I_{0+}^{\gamma}u
=I_{0+}^{n}u$ by the semigroup property of fractional integrals, hence
$A(u)=\int_0^T g(t)(I_{0+}^{\beta}g)(t)\,dt$. To symmetrize the kernel, write
$$
\int_0^T g(t)(I_{0+}^{\beta}g)(t)\,dt
=\frac{1}{\Gamma(\beta)}\int_{0<s<t<T}(t-s)^{\beta-1}g(t)g(s)\,ds\,dt.
$$
Swapping the names of $s$ and $t$ in the last integral and averaging gives
(2.5). Equation (2.6) is the polarization identity. $\square$

We also record that $\ell=(\ell_0,\dots,\ell_{n-1}):L^2(0,T)\to\mathbb R^n$
is surjective. Indeed, if $\sum_{k=0}^{n-1}c_k\ell_k(u)=0$ for every
$u\in L^2(0,T)$, then setting $p(t)=\sum_{k=0}^{n-1}c_k t^k/k!$ we have
$$
0=\sum_{k=0}^{n-1}c_k\ell_k(u)
=\int_0^T p(t)\,(I_{0+}^{\gamma}u)(t)\,dt\qquad\forall u\in L^2(0,T).
\tag{2.7}
$$
For $\gamma=0$ this gives $p=0$ a.e.; for $\gamma>0$, the range of
$I_{0+}^{\gamma}$ is dense in $L^2(0,T)$ because its adjoint
$I_{T-}^{\gamma}$ has trivial kernel. Hence $p=0$, so all $c_k=0$. Thus
$K:=\ker\ell$ has codimension exactly $n$ in $L^2(0,T)$.

### 2.2 The moment identity and sign of the symmetric fractional kernel

**Lemma 2 (restricted positivity of $|t-s|^{\beta-1}$).**
Let $n=\lceil\beta\rceil$ and let
$$
\mathcal M_n:=\Bigl\{g\in L^2(0,T):\ \int_0^T t^k g(t)\,dt=0
\quad\text{for }k=0,\dots,n-1\Bigr\}.
\tag{2.8}
$$
Define $Q_\beta(g)$ by (2.5) and set
$\widehat g(\xi):=\int_0^T e^{-i\xi t}g(t)\,dt$.

1. If $\beta$ is not an odd integer, then for every $g\in\mathcal M_n$,
   $$
   \boxed{\;
   Q_\beta(g)=\frac{\cos(\pi\beta/2)}{2\pi}
   \int_{\mathbb R}|\xi|^{-\beta}\,|\widehat g(\xi)|^2\,d\xi .
   \;}
   \tag{2.9}
   $$
   The integral converges absolutely for every $g\in\mathcal M_n$. If
   $\cos(\pi\beta/2)>0$ (respectively $<0$) and $g\ne0$, then the
   right-hand side is strictly positive (respectively strictly negative).
2. If $\beta$ is an odd integer, then $Q_\beta(g)=0$ for every
   $g\in\mathcal M_n$.

**Proof.**
*(a) The kernel expression.* Formula (2.5) was proved in Lemma 1 for
$g\in L^2(0,T)$: the kernel $(t-s)_+^{\beta-1}/\Gamma(\beta)$ belongs to
$L^1((0,T)^2)$ for every $\beta>0$ (and to $L^2((0,T)^2)$ when
$\beta>1/2$), so Fubini and the substitution $(t,s)\mapsto(s,t)$ are
legitimate.

*(b) Odd integer.* Let $\beta=n=2m+1$. Then $\beta-1=n-1$ is even, hence
$|t-s|^{n-1}=(t-s)^{n-1}$ is a polynomial of total degree $n-1$ in $(t,s)$.
Expanding $(t-s)^{n-1}=\sum_{j=0}^{n-1}\binom{n-1}{j}(-1)^{n-1-j}t^j s^{n-1-j}$
shows that $Q_n(g)$ is a linear combination of products
$m_j(g)m_{n-1-j}(g)$ with $m_j(g):=\int_0^T t^jg(t)\,dt$. If
$g\in\mathcal M_n$, all $m_0,\dots,m_{n-1}$ vanish, so $Q_n(g)=0$.

*(c) The Fourier identity for $g\in C_c^\infty(0,T)\cap\mathcal M_n$.* Let
$\lambda:=\beta-1$. Since $\beta$ is not an odd integer, $\lambda$ is not an
even nonnegative integer. The classical Fourier transform of the homogeneous
distribution $|x|^\lambda$ on $\mathbb R$ is
$$
\mathcal F\bigl(|x|^\lambda\bigr)(\xi)
=-2\Gamma(\lambda+1)\sin(\pi\lambda/2)\,|\xi|^{-\lambda-1}
=2\Gamma(\beta)\cos(\pi\beta/2)\,|\xi|^{-\beta},
\tag{2.10}
$$
where the right side is understood as the homogeneous (finite-part)
distribution when $\beta\ge1$. For $g\in C_c^\infty(0,T)\cap\mathcal M_n$
its Fourier transform is Schwartz and vanishes to order $n$ at $\xi=0$;
since $2n-\beta\ge\beta>0>-1$, the function
$|\xi|^{-\beta}|\widehat g(\xi)|^2$ is integrable at $0$ (and at infinity,
where $|\xi|^{-\beta}$ is bounded and $\widehat g\in L^2$). Because
$|\widehat g|^2$ vanishes to order $2n>\beta-1$ at the origin, the
finite-part pairing of the homogeneous distribution $|\xi|^{-\beta}$ with
$|\widehat g|^2$ coincides with this ordinary absolutely convergent
integral. By Plancherel and (2.10),
$$
Q_\beta(g)=\frac{1}{2\Gamma(\beta)}\int_{\mathbb R}\mathcal F(|x|^{\beta-1})(\xi)\,
|\widehat g(\xi)|^2\,d\xi
=\frac{\cos(\pi\beta/2)}{2\pi}\int_{\mathbb R}|\xi|^{-\beta}|\widehat g(\xi)|^2\,d\xi,
$$
which is (2.9). (This standard homogeneous-distribution Fourier formula is
listed among the classical inputs in `sources.md`.)

*(d) Extension to all $g\in\mathcal M_n$.* First, $C_c^\infty(0,T)\cap
\mathcal M_n$ is dense in $\mathcal M_n$ with respect to the $L^2$ norm.
Indeed, fix a nonzero $\chi\in C_c^\infty(0,T)$ with $\chi\ge0$; the functions
$\psi_j(t):=t^j\chi(t)$ ($j=0,\dots,n-1$) lie in $C_c^\infty(0,T)$ and their
moment matrix $\bigl(\int_0^T t^k\psi_j(t)dt\bigr)_{0\le k,j\le n-1}$ is
positive definite because
$\sum_{k,j}c_kc_j\int t^{k+j}\chi(t)dt=\int(\sum c_jt^j)^2\chi(t)dt>0$ for
$c\ne0$. Given $g\in\mathcal M_n$ and $h\in C_c^\infty(0,T)$ close to $g$ in
$L^2$, choose a linear combination of the $\psi_j$ whose moments cancel those
of $h$; the coefficients tend to $0$ as $h\to g$, so the corrected function
lies in $C_c^\infty(0,T)\cap\mathcal M_n$ and converges to $g$.

Second, the quadratic form on the right of (2.9) is bounded on
$\mathcal M_n$. By Taylor's formula with integral remainder and the moment
conditions,
$$
\widehat g(\xi)
=\frac{(-i\xi)^n}{(n-1)!}\int_0^1(1-s)^{n-1}
\left(\int_0^T t^n g(t)e^{-is\xi t}\,dt\right)ds,
\tag{2.11}
$$
hence $|\widehat g(\xi)|\le C_n|\xi|^n\|g\|_{L^2}$ for $|\xi|\le1$, with
$C_n=\|t^n\|_{L^2}/(n-1)!$. Therefore, for $|\xi|\le1$,
$$
|\xi|^{-\beta}|\widehat g(\xi)|^2\le C_n^2|\xi|^{2n-\beta}\|g\|^2,
$$
which is integrable because $2n-\beta\ge\beta>0$; for $|\xi|\ge1$,
$|\xi|^{-\beta}\le1$ and $\int|\widehat g|^2\le2\pi\|g\|^2$. Thus the
right-hand side of (2.9) is a bounded quadratic form on the closed subspace
$\mathcal M_n$. The left-hand side $Q_\beta$ is also continuous on $L^2$
because $\|I_{0+}^\beta\|_{L^2\to L^2}\le T^\beta/(\beta\Gamma(\beta))$.
Two continuous quadratic forms on $\mathcal M_n$ that agree on the dense
subspace $C_c^\infty(0,T)\cap\mathcal M_n$ agree everywhere, proving (2.9).

*(e) Strict sign.* If $\cos(\pi\beta/2)>0$ and $g\ne0$, then $\widehat g$ is
not identically zero (Fourier transform injectivity on $L^2$) and the
integrand is nonnegative and not a.e. zero, so the integral is strictly
positive; similarly for $\cos(\pi\beta/2)<0$. $\square$

### 2.3 The finite-dimensional lower bound

**Lemma 3 (block matrix on $\mathcal P_{2n-1}$ and signature $(n,n)$).**
Let $\mathcal P_{2n-1}$ be the space of real polynomials of degree at most
$2n-1$, viewed as a subspace of $H^n(0,T)$. Then for every $\beta>0$ the
restriction of $b_\beta$ to $\mathcal P_{2n-1}$ is nondegenerate and has
signature $(n,n)$:
$$
\kappa_+(b_\beta|_{\mathcal P_{2n-1}})=\kappa_-(b_\beta|_{\mathcal P_{2n-1}})=n.
\tag{2.12}
$$
In particular $\kappa_\pm(b_\beta)\ge n$ for every $\beta>0$.

**Proof.** Use the basis
$\{1,t,\dots,t^{n-1}\}\cup\{t^n,\dots,t^{2n-1}\}$. Since
${}^C D_{0+}^{\beta}t^m=0$ for $0\le m<n$, the Gram matrix of $b_\beta$ in
this basis has the block form
$$
G=\begin{pmatrix}0&B\\ B^T&C\end{pmatrix},
\tag{2.13}
$$
where $C$ is symmetric (its entries for powers $\ge n$ are irrelevant) and
$B$ is the $n\times n$ matrix with entries, for $0\le m,j\le n-1$,
$$
B_{m,j}=b_\beta(t^m,t^{n+j})
=\frac{1}{2}\int_0^T t^m\,{}^C D_{0+}^{\beta}t^{n+j}\,dt
=\frac{\Gamma(n+j+1)}{2\Gamma(n+j+1-\beta)}
\frac{T^{m+n+j+1-\beta}}{m+n+j+1-\beta}.
\tag{2.14}
$$
Here we used
${}^C D_{0+}^{\beta}t^k=\frac{\Gamma(k+1)}{\Gamma(k+1-\beta)}t^{k-\beta}$
for $k\ge n$. Note that $k+1-\beta\ge1$ and $m+k+1-\beta\ge1$ for
$k\ge n$, so all entries are finite and positive. Write
$$
B_{m,j}=\alpha_m\,\delta_j\,\frac{1}{x_m+y_j},\qquad
x_m:=m,\quad y_j:=n+j+1-\beta>0,
\tag{2.15}
$$
with $\alpha_m:=T^m$ and
$\delta_j:=\frac{\Gamma(n+j+1)}{2\Gamma(n+j+1-\beta)}T^{n+j+1-\beta}>0$.
The numbers $x_m$ are distinct and the numbers $y_j$ are distinct, so the
Cauchy determinant formula gives
$$
\det\left(\frac{1}{x_m+y_j}\right)_{0\le m,j\le n-1}
=
\frac{\prod_{0\le m<m'<n}(x_{m'}-x_m)\prod_{0\le j<j'<n}(y_{j'}-y_j)}
{\prod_{m,j}(x_m+y_j)}\ne0.
\tag{2.16}
$$
Hence $B$ is invertible.

Finally, for any symmetric $C\in M_n(\mathbb R)$ and invertible
$B\in M_n(\mathbb R)$, the symmetric block matrix
$\begin{pmatrix}0&B\\B^T&C\end{pmatrix}$ is congruent to
$\begin{pmatrix}0&B\\B^T&0\end{pmatrix}$: indeed the change
$x=x'-\frac12(B^T)^{-1}Cy$ in the quadratic form
$2x^TBy+y^TCy$ cancels the $C$-term. The latter matrix is nonsingular (its
determinant is $\pm(\det B)^2$), has trace zero, and its square is
$\operatorname{diag}(BB^T,B^TB)>0$; its eigenvalues therefore come in pairs
$\pm\lambda$ with $\lambda>0$, so it has exactly $n$ positive and $n$
negative eigenvalues. By Sylvester's law of inertia, (2.12) holds. $\square$

### 2.4 Proof of Theorem 1

We use the coordinates $v=(u,a)$ of Lemma 1 and $K=\ker\ell\subset L^2(0,T)$.
For $u\in K$ we have $g=I_{0+}^{\gamma}u\in\mathcal M_n$ (because
$\ell_k(u)=k!^{-1}\int_0^Tt^kg(t)dt=0$ for $k<n$), so Lemma 2 applies to
$A(u)=Q_\beta(g)$.

**Case 1: $\cos(\pi\beta/2)>0$ (and $\beta$ not an odd integer).**
By Lemma 2, $A(u)\ge0$ for all $u\in K$, with $A(u)>0$ whenever $u\ne0$
(since $I_{0+}^{\gamma}$ is injective). Consider the subspace
$$
V:=\{(u,a)\in L^2(0,T)\oplus\mathbb R^n:\ u\in K\}.
\tag{2.17}
$$
Since $\ell$ is surjective, $V$ has codimension $n$ in $H^n(0,T)$. On $V$,
formula (2.4) gives $q_\beta(v)=A(u)\ge0$. Therefore every subspace $W$ on
which $q_\beta$ is negative definite satisfies $W\cap V=\{0\}$, so
$\dim W\le\operatorname{codim}V=n$; hence $\kappa_-(b_\beta)\le n$. Lemma 3
gives the reverse inequality, so $\kappa_-(b_\beta)=n$.

The infinite-dimensional subspace $\{(u,0):u\in K\}$ lies in $V$ and has
$q_\beta=A(u)>0$ for every nonzero element, so
$\kappa_+(b_\beta)=\infty$.

To determine the radical, let $v=(u,a)\in\operatorname{rad}(b_\beta)$.
Testing (2.6) against $(0,a')$ for arbitrary $a'\in\mathbb R^n$ yields
$\ell(u)=0$, so $u\in K$. Testing against $(u,0)$ gives
$$
0=b_\beta(v,(u,0))=A_b(u,u)+\frac12\sum_k a_k\ell_k(u)=A(u).
$$
Since $A(u)>0$ for nonzero $u\in K$, we get $u=0$. Then testing against
$(u',0)$ gives $\frac12\sum_k a_k\ell_k(u')=0$ for all $u'$, and
surjectivity of $\ell$ yields $a=0$. Thus $\operatorname{rad}(b_\beta)=\{0\}$.

**Case 2: $\cos(\pi\beta/2)<0$ (and $\beta$ not an odd integer).**
Now Lemma 2 gives $A(u)\le0$ for $u\in K$, with $A(u)<0$ for $u\ne0$. On
the same codimension-$n$ subspace $V$ of (2.17) we have $q_\beta(v)=A(u)\le0$,
so every positive-definite subspace $W$ satisfies $W\cap V=\{0\}$ and
$\dim W\le n$. Hence $\kappa_+(b_\beta)\le n$, and Lemma 3 yields
$\kappa_+(b_\beta)=n$. The infinite-dimensional subspace
$\{(u,0):u\in K\}$ is negative definite, so $\kappa_-(b_\beta)=\infty$.
The radical is $\{0\}$ by the same argument as in Case 1, using $A(u)<0$
for $u\in K\setminus\{0\}$.

**Case 3: $\beta=n$ is an odd positive integer.**
Here $\gamma=0$, $g=u$, and Lemma 2(2) gives $A(u)=Q_n(u)=0$ for every
$u\in K$; moreover $A$ is a quadratic form in the moments $m_j(u)=j!\ell_j(u)$
alone, because $|t-s|^{n-1}=(t-s)^{n-1}$ is a polynomial of degree $n-1$.
Consequently the whole bilinear form $b_\beta$ depends on the coordinates
$(u,a)$ only through the $2n$ numbers $\bigl(a,\ell(u)\bigr)$, and the map
$(u,a)\mapsto(a,\ell(u))$ is surjective onto $\mathbb R^n\times\mathbb R^n$
because $\ell$ is surjective. Writing $Q(u,a)=\alpha(\ell(u))+a\cdot\ell(u)$
with a quadratic form $\alpha$ on $\mathbb R^n$, one checks that the induced
symmetric bilinear form on $\mathbb R^n\times\mathbb R^n$ is nondegenerate:
if $(a,\lambda)$ is in its radical, varying the second $a'$-argument gives
$\lambda=0$, and then varying the second $\lambda'$-argument (with $a'=0$)
gives $\frac12 a\cdot\lambda'=0$ for all $\lambda'$, hence $a=0$. Therefore
the radical is the kernel of this map:
$$
\operatorname{rad}(b_\beta)=\{(u,a):\ a=0,\ \ell(u)=0\}.
\tag{2.18}
$$
On the codimension-$n$ subspace $V$ of (2.17), $q_\beta=A(u)=0$; any
positive-definite (or negative-definite) subspace intersects $V$ trivially,
so $\kappa_\pm(b_\beta)\le n$. Lemma 3 gives $\kappa_\pm(b_\beta)\ge n$,
hence $\kappa_+(b_\beta)=\kappa_-(b_\beta)=n$.

It remains to identify (2.18) with $H_0^n(0,T)$. The coordinate vector $(u,a)$
has $a=0$ exactly when $v^{(k)}(0)=0$ for $k=0,\dots,n-1$. If $v\in H_0^n$,
then all left and right derivatives up to order $n-1$ vanish, so $a=0$ and
integration by parts gives
$$
\int_0^T t^j u(t)\,dt=\int_0^T t^j v^{(n)}(t)\,dt=0,\qquad j=0,\dots,n-1,
$$
hence $\ell(u)=0$. Conversely, assume $a=0$ and $\ell(u)=0$, i.e.
$\int_0^T t^j v^{(n)}(t)dt=0$ for $j=0,\dots,n-1$. Since all derivatives of
$v$ at $0$ vanish, repeated integration by parts gives for $0\le j\le n-1$
$$
\int_0^T t^j v^{(n)}(t)\,dt
=\sum_{r=0}^{j}(-1)^r\frac{j!}{(j-r)!}T^{j-r}\,v^{(n-1-r)}(T),
\qquad j=0,\dots,n-1.
\tag{2.19}
$$
This triangular linear system in the right derivatives
$(v^{(n-1)}(T),v^{(n-2)}(T),\dots,v(T))$ has diagonal entries
$(-1)^j j!\ne0$ (the $r=j$ term) and is therefore invertible; all right
derivatives vanish, so $v\in H_0^n(0,T)$. Hence
$\operatorname{rad}(b_\beta)=H_0^n(0,T)$.

Finally, $H_0^n(0,T)$ is the kernel of the surjective jet map
$v\mapsto(a(v),a(v,T))$ with values in $\mathbb R^{2n}$, so it has
codimension $2n$; the induced form on the quotient is nondegenerate of
dimension $2n$ and has $\kappa_+=\kappa_-=n$, hence signature $(n,n)$. This
completes the proof of Theorem 1. $\square$

---

## 3. Special cases, endpoints and the order table

The classification of Theorem 1 can be displayed as follows; $n=\lceil\beta\rceil$.

| order range | $n=\lceil\beta\rceil$ | $\kappa_-(b_\beta)$ | $\kappa_+(b_\beta)$ | $\operatorname{rad}(b_\beta)$ |
|---|---:|---:|---:|---|
| $4k+1<\beta<4k+3$, $k\ge0$ | $n$ | $\infty$ | $n$ | $\{0\}$ |
| $\beta=2m+1$ odd | $\beta$ | $\beta$ | $\beta$ | $H_0^\beta$, codim $2\beta$ |
| $4k+3<\beta<4k+5$, $k\ge-1$ | $n$ | $n$ | $\infty$ | $\{0\}$ |

Endpoints and consistency checks:

1. **Small order $0<\beta<1$.** $n=1$, $\cos(\pi\beta/2)>0$; Theorem 1 gives
   $\kappa_-=1$, $\kappa_+=\infty$, radical $0$, recovering archived Krein I
   report `smy58rl4k_m8` Theorem B.
2. **The barrier $\beta=1$.** From below: $\kappa_-=1,\kappa_+=\infty$.
   At $\beta=1$: $\kappa_\pm=1$, radical $H_0^1$ infinite-dimensional. From
   above ($1<\beta<3$): $\kappa_+=1,\kappa_-=\infty$. Thus the finite index
   switches from the negative to the positive side across the odd integer,
   with an infinite-dimensional radical exactly at the transition. At
   $\beta=1$ this also reproduces
   $q_1(v)=\frac12(v(T)^2-v(0)^2)$ and
   $\operatorname{rad}(b_1)=H_0^1$ from archived `smy5apaiy_m7`.
3. **Open range $3<\beta<5$.** $\cos(\pi\beta/2)>0$, and
   $\kappa_-(b_\beta)=\lceil\beta\rceil$ equals $4$ for $3<\beta\le4$ and
   $5$ for $4<\beta<5$; at $\beta=4$ (even integer, $\cos=1$) the form is
   nondegenerate with $\kappa_-=4$, $\kappa_+=\infty$. At the endpoints
   $\beta=3,5$ one has $\kappa_\pm=\beta$ and infinite radical $H_0^\beta$.
   This is the exact statement left open in `smy5apaiy_m7` §4.3 item 2.
4. **All higher windows.** On every $(4k+3,4k+5)$ the negative index is
   exactly $n=\lceil\beta\rceil$; on every $(4k+1,4k+3)$ the positive index
   is exactly $n$ and the negative index is infinite.
5. **Integer orders.** For even $\beta=2m$, $\cos(\pi\beta/2)=(-1)^m\ne0$:
   if $m$ is odd ($\beta\equiv2\pmod4$) the form is in Case 2
   ($\kappa_+=\beta,\kappa_-=\infty$); if $m$ is even
   ($\beta\equiv0\pmod4$) it is in Case 1
   ($\kappa_-=\beta,\kappa_+=\infty$). For odd $\beta=2m+1$ it is Case 3.
6. **Excluded endpoint.** $\beta=0$ is not part of the theorem (the space
   $H^0(0,T)=L^2(0,T)$ and the form $q_0(v)=\int_0^T v^2dt$ are positive
   definite); all statements concern $\beta>0$.
7. **Endpoint behavior at integers.** At an odd integer $\beta=2m+1$ the
   cosine vanishes, the form is nondegenerate on the $2\beta$-dimensional
   quotient by $H_0^\beta$ with signature $(\beta,\beta)$, and the finite
   index sits on both sides simultaneously; approaching from the left or the
   right, one of the two indices becomes infinite while the other stays
   finite (and the Sobolev order $n=\lceil\beta\rceil$ changes on one
   side). At an even integer $\beta=2m$ the cosine equals $(-1)^m\ne0$,
   so the form is nondegenerate (Theorem 1(1)--(2)) and the theorem applies
   verbatim; crossing an even integer changes $n$ by one and hence changes
   the finite index $\lceil\beta\rceil$ by one, with no radical. All
   constants in the table are exact integers, and the scaling $T$ affects
   only the overall nonzero factor $T^{1-\beta}$.

---

## 4. Verification

`verify.py` is deterministic (SymPy exact algebra, exact `Fraction`
arithmetic, fixed-precision mpmath quadrature; no randomness and no network).
Its saved output `verify_output.txt` ends in `ALL CHECKS PASSED`. It checks:

1. **Exact decomposition.** For rational $\beta\in\{1/3,1/2,1,3/2,2,5/2,3,
   7/2,4,9/2,5,15/2\}$ and a rational polynomial $v$, the Caputo integral
   $q_\beta(v)$ equals $A(u)+\sum a_k\ell_k(u)$ symbolically exactly; the
   monomial polarization formula is checked against the Caputo integrals.
2. **Exact rational inertia on polynomial spaces.** For rational orders
   covering every cosine window and odd/even integer cases
   ($\beta=1/3,2/3,4/3,5/3,7/3,10/3,1,2,3,4,5,6,7,7/2,9/2,11/2,13/2,
   15/2,17/2,19/2,23/2$) the exact rational Gram matrices on
   $\mathcal P_{2n-1}$ and $\mathcal P_{2n}$ are computed by exact
   congruence elimination and their inertia is shown to equal the theorem's
   prediction. This includes high-dimensional cases such as $\beta=23/2$
   ($n=12$, matrices of size $24$ and $25$).
3. **Cauchy block determinant.** The exact determinant of the rescaled Cauchy
   block $B$ of Lemma 3 is shown to be nonzero for
   $\beta=1/2,3/2,5/2,7/2,9/2,1,3,4,5$.
4. **Fourier moment identity.** For odd integer $\beta=1,3,5,7$ and an
   explicit rational moment-zero polynomial, $Q_\beta(g)=0$ is verified
   symbolically exactly. For non-odd
   $\beta=0.5,1.5,2.5,3.5,4.0,4.5,5.5,6.0,7.5,8.5$ the identity (2.9) is
   checked by high-precision mpmath quadrature (relative errors between
   $10^{-17}$ and $10^{-11}$ in the output), including the sign
   $\operatorname{sgn}Q_\beta(g)=\operatorname{sgn}\cos(\pi\beta/2)$.
5. **Odd-integer radical and $\beta=1$ form.** For $\beta=1,3,5,7$ the
   polynomials $t^n(1-t)^nt^j$ ($j=0,1,2$) are verified symbolically to lie
   in the radical, and the nullity of the polynomial Gram matrix matches
   $M+1-2n$; the identity $q_1(v)=\frac12(v(1)^2-v(0)^2)$ is verified
   exactly.
6. **Open range $(3,5)$ and endpoint switch.** Exact inertias on
   $\mathcal P_{12}$ / $\mathcal P_{14}$ for
   $\beta=16/5,7/2,39/10,4,41/10,9/2,49/10$ give
   $\kappa_-=\lceil\beta\rceil=4$ or $5$. At $\beta=9/10,1,11/10$ the
   exact inertias show the switch through the radical.

The numerical and exact checks corroborate the analytic proof; they are not
substitutes for it.

---

## 5. Scope, limitations, and relation to archived work

### 5.1 Archived inputs (quoted, not re-proved)

* **Krein II `smy5apaiy_m7` (`results/fractional_krein_space_findings_ii/swarm_smy5apaiy_m7/report.md`).**
  The definitions of the Caputo derivative (1.1), the work form $q_\beta$
  and its polarization $b_\beta$ (1.2)--(1.3), the Fourier sign law (its
  Theorem 1(1)--(3)) on $C_c^\infty(0,T)$, the odd-integer radical inclusion
  $C_c^\infty(0,T)\subset\operatorname{rad}(b_\beta)$, and the $\beta=1$
  boundary form and radical are archived there. Its §4.3 item 2 states:
  *“For $\beta\in(3,5)$ ... the value of $\kappa_-(b_\beta)$ in this range is
  not determined here; finite polynomial truncations in `verify.py` are
  consistent with a finite index (e.g. $4$ at $\beta=3.5$, $5$ at $\beta=4.5$
  for sufficiently large degree), but no proof of that is claimed. The same
  caution applies to all intervals $(4k+3,4k+5)$.”* Theorem 1 settles this
  with $\kappa_-(b_\beta)=\lceil\beta\rceil$ and additionally determines
  $\kappa_+$ and the exact radical.
* **Krein I `smy58rl4k_m8` (`results/fractional_krein_space_findings/swarm_smy58rl4k_m8/report.md`).**
  For $0<\beta<1$, its Theorem B proves $\kappa_-=1$, $\kappa_+=\infty$,
  empty radical and the boundary-defect identity. This is the $n=1$,
  positive-cosine case of Theorem 1; it is recovered as a consistency check,
  not claimed as new.
* The archived volumes on fractional QFT, relativistic mechanics and
  fractional operators were consulted only for context and overlap checking
  (as requested); no theorem from them is used as a premise except the
  definitions and statements explicitly cited above.

### 5.2 What is new here

1. The exact classification of Theorem 1 for all orders $\beta>0$:
   the exact values of both $\kappa_-$ and $\kappa_+$, including the
   previously open ranges $(4k+3,4k+5)$ and the positive-index values in
   $(4k+1,4k+3)$.
2. The exact radical description: $\operatorname{rad}(b_\beta)=H_0^\beta$
   (sharper than the archived inclusion $C_c^\infty\subset\operatorname{rad}$)
   at every odd integer, and $\{0\}$ otherwise, together with the quotient
   signature $(\beta,\beta)$.
3. Lemma 1 (coordinate decomposition and the formula
   $q_\beta(v)=A(u)+\sum a_k\ell_k(u)$) and Lemma 2 (the moment identity
   (2.9) giving the strict sign of the symmetric fractional kernel
   $|t-s|^{\beta-1}$ on the moment-zero subspace $\mathcal M_n$).
4. Lemma 3 (the exact Cauchy block on $\mathcal P_{2n-1}$ and the lower bound
   $\kappa_\pm\ge n$ for every $\beta>0$).

### 5.3 Scope and what is not claimed

* The result concerns the quadratic form $b_\beta$ on the real Sobolev space
  $H^n(0,T)$ of the **Caputo** derivative from the left endpoint, for
  $T>0$ and all real $\beta>0$. It does not treat complex orders, variable
  orders, Riemann--Liouville or two-sided derivatives, nonlinear
  functionals, or boundary conditions other than the natural $H^n(0,T)$
  domain.
* Following the convention of the archived reports, $\kappa_\pm$ and the
  radical are linear-algebraic inertia invariants of the bounded symmetric
  form; no Hamiltonian, symplectic form, energy functional or dynamical
  theorem for a nonlocal fractional equation is constructed. No physical
  ghost interpretation is claimed.
* At odd integers the form is degenerate (infinite-dimensional radical);
  the statements about a Pontryagin space refer to the nondegenerate form
  on $H^n/H_0^n$ or to the quotient by the radical. At the odd endpoints
  the finite index is $\kappa_\pm=\beta$ rather than infinite.
* No literature-priority claim is made; the classical tools used
  (homogeneous-distribution Fourier transform, Cauchy determinant, Sylvester
  inertia, fractional integral semigroup and Young inequality, Taylor
  remainder, density with moment correction) are standard and are listed
  in `sources.md`.

### 5.4 File map

* `report.md` — this report.
* `sources.md` — separation of archived, classical and new material.
* `verify.py` — deterministic verification script.
* `verify_output.txt` — saved output, ending in `ALL CHECKS PASSED`.
