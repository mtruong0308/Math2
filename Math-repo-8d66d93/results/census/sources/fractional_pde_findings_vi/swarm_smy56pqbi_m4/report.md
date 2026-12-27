# Complete next-term tail asymptotics for the space-fractional wave equation: the cancellation case and the general second-order term

**Member:** `m4` (swarm `smy56pqbi`), direction **d3**.
**Status:** complete proof of the main theorem and corollaries below; deterministic
numerical/symbolic verification in `verify.py` (saved output in `verify_output.txt`,
ending in `ALL CHECKS PASSED`). No literature-priority claim is made.

---

## 0. Result and relation to the archive

Let $d\ge 1$, $0<s<1$, $t\ne 0$, and consider the space-fractional wave equation
$$
\partial_t^2u+(-\Delta)^s u=0,\qquad u(0)=f,\qquad \partial_tu(0)=g,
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
In the accepted report `smy550zgn/m3` (settling archive Part V, Open Point 3) the
general $(d,s)$ leading tail was proved under the hypothesis that
$$
Q_{t,N}(\xi):=\frac{t^2}{2}P_{f,N}(\xi)+\frac{t^3}{6}P_{g,N}(\xi)
\tag{0.3}
$$
is not identically zero, where
$$
M_{f,\alpha}:=\int_{\mathbb R^d}x^\alpha f(x)\,dx,\qquad
P_{f,j}(\xi):=\int_{\mathbb R^d}(\xi\cdot x)^j f(x)\,dx
 =\sum_{|\alpha|=j}\frac{j!}{\alpha!}M_{f,\alpha}\xi^\alpha ,
\tag{0.4}
$$
and $P_{g,j}$ analogously. That report explicitly left open (i) the **cancellation
case** $Q_{t,N}\equiv0$, and (ii) the **general-$(d,s)$ second-order term**, noting
the competing degrees $N+1+2s$ and $N+4s$ together with resonances when $2ks$ is an
even integer. The present note settles both by determining the complete first
non-polynomial homogeneous term in every case, with explicit constants and all ties
summed.

### Main theorem (complete polyhomogeneous tail selection)

Let $d\ge1$, $0<s<1$, $t\ne0$, $f,g\in\mathcal S(\mathbb R^d)$, and let $N\in\mathbb N_0$
satisfy
$$
M_{f,\alpha}=M_{g,\alpha}=0\qquad\text{for every }|\alpha|<N.
\tag{0.5}
$$
For $j\ge N$ and $m\ge1$ define the homogeneous polynomial of degree $j$
$$
B_{j,m}(\xi):=(-1)^m\left(
 \frac{t^{2m}}{(2m)!}P_{f,j}(\xi)
 +\frac{t^{2m+1}}{(2m+1)!}P_{g,j}(\xi)\right).
\tag{0.6}
$$
Let $\mathbb N_0=\{0,1,2,\dots\}$ and set
$$
\Lambda_N:=\{j+2ms:\ j\ge N,\ m\ge1,\ 2ms\notin 2\mathbb N_0\}.
\tag{0.7}
$$
For $\lambda\in\Lambda_N$ define
$$
H_\lambda(\xi):=
\sum_{\substack{j\ge N,\ m\ge1\\ j+2ms=\lambda\\ 2ms\notin2\mathbb N_0}}
\frac{(-i)^j}{j!}\,B_{j,m}(\xi)\,|\xi|^{2ms},
\tag{0.8}
$$
a finite sum of homogeneous functions of degree $\lambda$, smooth on
$\mathbb R^d\setminus\{0\}$. Let
$$
\mathcal S_{f,g,t}:=\{\lambda\in\Lambda_N:\ H_\lambda\not\equiv0
 \text{ on }\mathbb R^d\setminus\{0\}\}.
\tag{0.9}
$$
Finally, for $\beta>0$, $\beta\notin2\mathbb N_0$, put
$$
c_{d,\beta}:=\frac{2^\beta}{\pi^{d/2}}\,
 \frac{\Gamma((d+\beta)/2)}{\Gamma(-\beta/2)},
\tag{0.10}
$$
and for $\lambda\in\Lambda_N$ define the homogeneous function on
$\mathbb R^d\setminus\{0\}$
$$
G_\lambda(x):=
\sum_{\substack{j\ge N,\ m\ge1\\ j+2ms=\lambda\\ 2ms\notin2\mathbb N_0}}
\frac{(-1)^j}{j!}\,c_{d,2ms}\,
 B_{j,m}(\nabla)\bigl(|x|^{-d-2ms}\bigr).
\tag{0.11}
$$

**Theorem 1.** Under (0.5), the following dichotomy holds.

(a) If $\mathcal S_{f,g,t}=\emptyset$, then
$$
u(t,x)=O(|x|^{-M})\qquad(|x|\to\infty)
\tag{0.12}
$$
for every $M>0$ (rapid decay).

(b) If $\mathcal S_{f,g,t}\ne\emptyset$, enumerate its elements in increasing order as
$\lambda_1<\lambda_2<\cdots$ (the set is locally finite and either finite or countably
infinite). Then for every $K\ge1$ with $\lambda_K$ present,
$$
\boxed{\;
u(t,x)=\sum_{k=1}^K G_{\lambda_k}(x)+o\bigl(|x|^{-d-\lambda_K}\bigr)
\quad (|x|\to\infty).
\;}
\tag{0.13}
$$
Every $G_{\lambda_k}$ is a nonzero real-analytic function on $\mathbb R^d\setminus\{0\}$,
homogeneous of degree $-(d+\lambda_k)$. If $\mathcal S_{f,g,t}$ is finite of
cardinality $K$, then after subtracting the $K$ terms the remainder is rapidly
decreasing (i.e. $O(|x|^{-M})$ for every $M$).

In particular, $G_{\lambda_1}$ is the sharp leading tail profile: $u(t,x)$ is
$O(|x|^{-d-\lambda_1})$, is not $O(|x|^{-d-\lambda_1-\varepsilon})$ for any
$\varepsilon>0$, and the absolute-moment threshold is shifted to $\lambda_1$ (Corollary 4).

---

## 1. Imported facts and notation

We use the Fourier convention of `smy550zgn/m3`:
$$
\widehat v(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}v(x)\,dx,\qquad
v(x)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot\xi}\widehat v(\xi)\,d\xi .
\tag{1.1}
$$

* **(F1) Riesz inverse Fourier transform** (archive Part V, Lemma 3.1; also
  `smy550zgn/m3`, (F1)). For $\beta>0$, $\beta\notin2\mathbb N_0$,
  $$
  \mathcal F^{-1}\bigl(|\xi|^\beta\bigr)(x)=c_{d,\beta}|x|^{-d-\beta},
  \tag{1.2}
  $$
  with $c_{d,\beta}$ given by (0.10). For $\beta=2s$ one has $c_{d,2s}=-A_{d,s}$,
  where
  $$
  A_{d,s}:=\frac{2^{2s}s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}>0.
  \tag{1.3}
  $$
* **(F2) Derivative rule** (classical). For a polynomial
  $B(\xi)=\sum_{|\alpha|=j}b_\alpha\xi^\alpha$ and a tempered distribution $h$,
  $$
  \mathcal F^{-1}\bigl(B(\xi)|\xi|^\beta\bigr)(x)
   =(-i)^j c_{d,\beta}B(\nabla)\bigl(|x|^{-d-\beta}\bigr)
   \quad(\beta>0,\ \beta\notin2\mathbb N_0).
  \tag{1.4}
  $$
* **(F3) Dyadic remainder estimate** (`smy550zgn/m3`, Lemma 2.1, with the
  summability condition $M>A+d$ and the natural punctured-neighborhood
  regularity stated explicitly). Let $A>0$ and let $r$ be supported in
  $|\xi|\le2$, continuous near $0$, smooth on $0<|\xi|\le2$, and satisfy
  $$
  |\partial_\xi^\beta r(\xi)|\le C_\beta|\xi|^{A-|\beta|}
  \qquad(0<|\xi|\le2,\ |\beta|\le M),
  \tag{1.5}
  $$
  where the integer $M>A+d$. Then there exists $C=C(A,M,d,\{C_\beta\})$ such that
  $$
  |\mathcal F^{-1}(r)(x)|\le C|x|^{-d-A}\qquad(|x|\ge2).
  \tag{1.6}
  $$
  (The dyadic proof of `smy550zgn/m3`, Lemma 2.1, differentiates only on dyadic
  annuli away from $0$; it therefore applies verbatim under this weaker
  regularity, even when $A-|\beta|<0$ for large $|\beta|$.)
* **(F4) Near-zero cutoff localization** (`smy550zgn/m3`, Lemma 2.2). If
  $H\in C^\infty(\mathbb R^d\setminus\{0\})$ is homogeneous of degree $\alpha\in\mathbb R$
  and $\chi\in C_c^\infty(\mathbb R^d)$ equals $1$ in a neighborhood of $0$, then for
  every $N\ge1$
  $$
  \mathcal F^{-1}(\chi H)(x)=\mathcal F^{-1}(H)(x)+O_N(|x|^{-N})
  \qquad(|x|\to\infty),
  \tag{1.7}
  $$
  in the sense of distributions away from $x=0$.
* **(F5) Taylor expansion of Schwartz Fourier transforms.** Since $f,g\in\mathcal S$,
  their Fourier transforms are in $\mathcal S$ and in particular $C^\infty$. For every
  integer $L>N$,
  $$
  \widehat f(\xi)=\sum_{j=N}^{L-1}\frac{(-i)^j}{j!}P_{f,j}(\xi)+R_{f,L}(\xi),
  \qquad
  |\partial_\xi^\beta R_{f,L}(\xi)|\le C_\beta|\xi|^{L-|\beta|}
  \tag{1.8}
  $$
  for $|\beta|\le L-1$, and analogously for $g$.
* **(F6) Multiplier expansions.** For every integer $K\ge1$,
  $$
  \cos(t|\xi|^s)=\sum_{m=0}^{K-1}\frac{(-1)^m t^{2m}}{(2m)!}|\xi|^{2ms}+R_c(\xi),
  \quad
  \frac{\sin(t|\xi|^s)}{|\xi|^s}
  =\sum_{m=0}^{K-1}\frac{(-1)^m t^{2m+1}}{(2m+1)!}|\xi|^{2ms}+R_s(\xi),
  \tag{1.9}
  $$
  with, on $|\xi|\le2$ and for $|\beta|\le M$,
  $$
  |\partial_\xi^\beta R_c(\xi)|+|\partial_\xi^\beta R_s(\xi)|
   \le C_{K,M,\beta,t}|\xi|^{2Ks-|\beta|},
  \tag{1.10}
  $$
  provided $2Ks>M$.

All other ingredients are proved below. In particular, (F1)--(F6) are classical or are
accepted archived lemmas; no new external input is used.

---

## 2. A new algebraic lemma: a nonzero $H_\lambda$ is never a polynomial

**Lemma 2.1.** Let $\lambda>0$, let $P_1,\dots,P_r$ be nonzero homogeneous polynomials
of degrees $j_\ell\in\mathbb N_0$, and let $\beta_\ell=\lambda-j_\ell\in(0,\infty)\setminus2\mathbb N_0$.
If
$$
H(\xi)=\sum_{\ell=1}^r P_\ell(\xi)|\xi|^{\beta_\ell}
\tag{2.1}
$$
does not vanish identically on $\mathbb R^d\setminus\{0\}$, then there is no polynomial
$Q$ such that $H(\xi)=Q(\xi)$ for all $\xi\ne0$.

*Proof.* Suppose such a $Q$ exists. Since $H$ is homogeneous of degree $\lambda$, so is
$Q$ on $\mathbb R^d\setminus\{0\}$. If $\lambda\notin\mathbb N_0$, a homogeneous polynomial
cannot have non-integer degree: comparing the top homogeneous part of $Q$ under
$\xi\mapsto r\xi$ gives an integer degree equal to $\lambda$, a contradiction. Hence
$\lambda\in\mathbb N_0$. Then every $\beta_\ell=\lambda-j_\ell$ is an integer; since
$0<\beta_\ell\notin2\mathbb N_0$, each $\beta_\ell$ is a positive odd integer, and
$j_\ell=\lambda-\beta_\ell\equiv\lambda-1\pmod2$.

Write $\xi=r\theta$ with $r>0$ and $|\theta|=1$. Because
$P_\ell(r\theta)|\xi|^{\beta_\ell}=r^{j_\ell+\beta_\ell}P_\ell(\theta)=r^\lambda P_\ell(\theta)$,
we get
$$
Q(\theta)=\sum_{\ell=1}^rP_\ell(\theta)\qquad(\theta\in S^{d-1}).
\tag{2.2}
$$
The right side changes sign under $\theta\mapsto-\theta$ with parity $(-1)^{\lambda-1}$,
while $Q(\theta)$ has parity $(-1)^\lambda$. Hence $Q(\theta)=0$ on $S^{d-1}$, and by
homogeneity $Q\equiv0$ and $H\equiv0$ on $\mathbb R^d\setminus\{0\}$, contradiction. $\square$

---

## 3. Proof of Theorem 1

### 3.1 Reduction to a finite expansion near $\xi=0$

Choose $\chi\in C_c^\infty(\mathbb R^d)$ with $\chi=1$ for $|\xi|\le\frac12$ and
$\chi=0$ for $|\xi|\ge1$, and write
$$
\widehat u=\chi\widehat u+(1-\chi)\widehat u.
\tag{3.1}
$$
On $|\xi|\ge\frac12$ the functions $\cos(t|\xi|^s)$ and
$\sin(t|\xi|^s)/|\xi|^s$ are $C^\infty$ with bounded derivatives, while
$\widehat f,\widehat g\in\mathcal S$; therefore $(1-\chi)\widehat u\in\mathcal S$ and
its inverse Fourier transform is rapidly decreasing.

On the support of $\chi$, choose integers $L>N$ and $K\ge1$ and multiply the expansions
(1.8) and (1.9). We obtain
$$
\chi\widehat u(\xi)
=\sum_{j=N}^{L-1}\sum_{m=0}^{K-1}
 \chi(\xi)\,\frac{(-i)^j}{j!}\,B_{j,m}(\xi)\,|\xi|^{2ms}+r(\xi),
\tag{3.2}
$$
where, for $|\beta|\le M$, the remainder satisfies
$$
|\partial_\xi^\beta r(\xi)|\le C_\beta|\xi|^{\rho-|\beta|},
\qquad
\rho:=\min\{L,\ N+2Ks\},
\tag{3.3}
$$
on $|\xi|\le1$, provided $L$ and $2Ks$ are chosen larger than $M$. (Indeed, the
remainder consists of products of $R_{f,L},R_{g,L}$ with bounded multiplier factors,
and of Taylor polynomials of degree $<L$ with $R_c,R_s$; the worst homogeneity is
$L$ in the first case and $N+2Ks$ in the second.)

In (3.2), all terms with $m=0$ or with $2ms\in2\mathbb N_0$ are $\chi$ times a
polynomial in $\xi$; they are compactly supported $C^\infty$ functions of $\xi$ and
their inverse Fourier transforms are Schwartz, hence negligible at every polynomial
order. Let us call these the polynomial terms. The remaining terms have
$\lambda:=j+2ms\in\Lambda_N$ and are precisely the summands of (0.8) multiplied by
$\chi$.

### 3.2 The case $\mathcal S_{f,g,t}=\emptyset$

Assume first that $H_\lambda\equiv0$ on $\mathbb R^d\setminus\{0\}$ for every
$\lambda\in\Lambda_N$. Fix any decay exponent $P>0$. Choose $L,K$ so large that
$\rho>P+d$ and every term with $\lambda\le P+d$ in (3.2) has $j<L$ and $m<K$ (this
only requires $L>P+d$ and $2Ks>P+d$). In the finite sum (3.2):

* all polynomial terms are Schwartz after multiplication by $\chi$;
* for every non-polynomial degree $\lambda\le P+d$, the sum of terms of that degree is
  $\chi H_\lambda\equiv0$ (each summand is continuous at $0$ since $2ms>0$, and
  $H_\lambda=0$ away from $0$; hence also at $0$);
* every remaining non-polynomial term has degree $>P+d$.

Consequently all terms of degree $\le P$ disappear (or are Schwartz), and the sum of
the remaining terms plus $r$ has, together with $r$, derivative bounds
$|\partial^\beta R(\xi)|\le C_\beta|\xi|^{P'-|\beta|}$ for some $P'>P+d$ and
$|\beta|\le M$ with $M>P'+d$. Applying (F3) to a cutoff extension of $R$ gives
$\mathcal F^{-1}(R)(x)=O(|x|^{-d-P'})$. Since $P>0$ is arbitrary, (0.12) follows.

### 3.3 The case $\mathcal S_{f,g,t}\ne\emptyset$

Enumerate
$\mathcal S_{f,g,t}=\{\lambda_1<\lambda_2<\cdots\}$. Fix $K\ge1$ and let
$\Lambda:=\lambda_K$. Choose $L,K_0$ so large that:
* all terms of (3.2) with $\lambda\le\Lambda$ have $j<L$ and $m<K_0$;
* the derivative bound (3.3) has exponent $\rho>\Lambda+d$.

In the finite sum (3.2), discard all polynomial terms (Schwartz error). Group the
remaining terms by their homogeneity $\lambda=j+2ms$:

* terms with $\lambda<\Lambda$ and $H_\lambda\equiv0$ sum to zero by definition of
  $\mathcal S_{f,g,t}$;
* terms with $\lambda=\lambda_k$ ($1\le k\le K$) sum to $\chi H_{\lambda_k}$;
* all remaining non-polynomial terms have degree $>\Lambda$, and there are finitely
  many of them (with $j<L,m<K_0$), so their degrees are at least $\Lambda+\delta$ for
  some $\delta>0$. Together with $r$ they form a function $R$ supported near $0$,
  satisfying
  $$
  |\partial_\xi^\beta R(\xi)|\le C_\beta|\xi|^{\Lambda+\delta-|\beta|}
  \qquad(|\beta|\le M)
  \tag{3.4}
  $$
  for some $\delta>0$ and all sufficiently large $M$. Applying (F3) yields
  $\mathcal F^{-1}(R)(x)=O(|x|^{-d-\Lambda-\delta})$, which is
  $o(|x|^{-d-\Lambda})$.

For each $1\le k\le K$, (F4) with $H=H_{\lambda_k}$ gives
$$
\mathcal F^{-1}\bigl(\chi H_{\lambda_k}\bigr)(x)
 =\mathcal F^{-1}\bigl(H_{\lambda_k}\bigr)(x)+O(|x|^{-N})
 \tag{3.5}
$$
for every $N$. Using (F1) and (F2) term by term on the summands of $H_{\lambda_k}$
gives exactly $\mathcal F^{-1}(H_{\lambda_k})=G_{\lambda_k}$ as defined in (0.11).
Combining these facts with the rapid decay of the $(1-\chi)$-part and of all discarded
polynomial terms proves (0.13).

### 3.4 Nonvanishing, smoothness and sharpness of $G_\lambda$

For $\lambda\in\mathcal S_{f,g,t}$, every summand of (0.11) is a derivative of order
$j$ of the homogeneous function $|x|^{-d-2ms}$, hence is real analytic on
$\mathbb R^d\setminus\{0\}$ and homogeneous of degree
$-d-2ms-j=-(d+\lambda)$. Thus $G_\lambda$ is real analytic and homogeneous of degree
$-(d+\lambda)$ on $\mathbb R^d\setminus\{0\}$.

Suppose $G_\lambda\equiv0$ on $\mathbb R^d\setminus\{0\}$. Viewed as a distribution on
$\mathbb R^d$, $G_\lambda$ is supported at $0$, hence its Fourier transform is a
polynomial. On the other hand, by (F1)--(F2) the distributional Fourier transform of
$G_\lambda$ is $H_\lambda$ (which is locally integrable near $0$ because every summand
is $O(|\xi|^\lambda)$ with $\lambda>0$). Therefore $H_\lambda$ agrees on
$\mathbb R^d\setminus\{0\}$ with a polynomial, contradicting Lemma 2.1. Hence
$G_\lambda\not\equiv0$.

Since $G_\lambda$ is real analytic and nonzero, it is nonzero on a nonempty open cone
in $\mathbb R^d\setminus\{0\}$. Together with (0.13) this gives the sharpness
statements after Theorem 1 and, if $\mathcal S_{f,g,t}$ is finite, the rapid-decay
assertion after subtracting all its terms by the argument of Section 3.2. This proves
Theorem 1. $\square$

---

## 4. Corollaries: archived leading term, second term, cancellation, moments

### Corollary 1 (recovery of `smy550zgn/m3`, Theorem 1)

If (0.5) holds and $Q_{t,N}\not\equiv0$, then the smallest element of
$\Lambda_N$ that can contribute is $N+2s$, attained uniquely by $(j,m)=(N,1)$. Since
$B_{N,1}=-Q_{t,N}$, one has $\lambda_1=N+2s$ and, using $c_{d,2s}=-A_{d,s}$,
$$
G_{\lambda_1}(x)=\frac{(-1)^N A_{d,s}}{N!}\,
 Q_{t,N}(\nabla)\bigl(|x|^{-d-2s}\bigr),
\tag{4.1}
$$
which is exactly the archived leading term. Thus Theorem 1 contains the accepted
result as the first term of the expansion.

### Corollary 2 (general second-order term when $Q_{t,N}\not\equiv0$)

Assume (0.5) and $Q_{t,N}\not\equiv0$, so $\lambda_1=N+2s$ and $G_{\lambda_1}$ is
(4.1).

(a) If $0<s<\frac12$ and
$$
B_{N,2}(\xi)=\frac{t^4}{24}P_{f,N}(\xi)+\frac{t^5}{120}P_{g,N}(\xi)\not\equiv0,
\tag{4.2}
$$
then $N+4s<N+1+2s$, the degree $N+4s$ is attained uniquely by $(j,m)=(N,2)$, and
$\lambda_2=N+4s$ with
$$
u(t,x)=G_{N+2s}(x)
 +\frac{(-1)^N}{N!}c_{d,4s}\,B_{N,2}(\nabla)\bigl(|x|^{-d-4s}\bigr)
 +o\bigl(|x|^{-d-N-4s}\bigr).
\tag{4.3}
$$
(If $B_{N,2}\equiv0$, Theorem 1 gives the next nonzero term; its degree need not be
$N+1+2s$.)

(b) If $\frac12\le s<1$ and $Q_{t,N+1}\not\equiv0$, then
$N+1+2s<N+4s$ (and at $s=\frac12$ the degree $N+4s=N+2$ comes only from the
polynomial term $(j,m)=(N,2)$ with $2ms=2$), so $\lambda_2=N+1+2s$ and
$$
u(t,x)=G_{N+2s}(x)
 +\frac{(-1)^{N+1}A_{d,s}}{(N+1)!}\,
 Q_{t,N+1}(\nabla)\bigl(|x|^{-d-2s}\bigr)
 +o\bigl(|x|^{-d-N-1-2s}\bigr).
\tag{4.4}
$$
In particular, for $d=1$, $s=\frac12$, $N=1$, (4.1)--(4.4) reproduce the archived
$d=1,s=\frac12$ expansion of `smy4zvbn2/m4`, Theorem 3, through order $|x|^{-5}$;
the symbolic verification is included in `verify.py`.

### Corollary 3 (cancellation case $Q_{t,N}\equiv0$ with nonzero top moments)

Assume (0.5), $Q_{t,N}\equiv0$, and
$(P_{f,N},P_{g,N})\not\equiv(0,0)$. Then
$$
P_{g,N}=-\frac3t\,P_{f,N},\qquad P_{f,N}\not\equiv0,
\tag{4.5}
$$
and, using $B_{N,2}=t^4P_{f,N}/60$ and
$B_{N,3}=-t^6P_{f,N}/1260$ under (4.5), the first tail term is as follows.

(a) $0<s<\frac12$: $\lambda_1=N+4s$ and
$$
G_{\lambda_1}(x)=\frac{(-1)^N}{N!}\,c_{d,4s}\,
 \frac{t^4}{60}P_{f,N}(\nabla)\bigl(|x|^{-d-4s}\bigr).
\tag{4.6}
$$
No higher moments need vanish for this conclusion.

(b) $\frac12<s<1$: if $Q_{t,N+1}\not\equiv0$, then $\lambda_1=N+1+2s$ and
$$
G_{\lambda_1}(x)=\frac{(-1)^{N+1}A_{d,s}}{(N+1)!}\,
 Q_{t,N+1}(\nabla)\bigl(|x|^{-d-2s}\bigr).
\tag{4.7}
$$
If $Q_{t,N+1}\equiv0$, then $\lambda_1=N+4s$ and (4.6) holds (again with no higher
moment hypothesis).

(c) $s=\frac12$: if $Q_{t,N+1}\not\equiv0$, then $\lambda_1=N+2$ and (4.7) with
$s=\frac12$ holds. If $Q_{t,N+1}\equiv0$, the next possible non-polynomial degree is
$N+3$, with two tied summands $(j,m)=(N+2,1)$ and $(N,3)$; the polynomial
$(N+1,2)$ is negligible. Put
$$
\mathcal R(\xi):=
\frac{(-i)^{N+2}}{(N+2)!}\bigl(-Q_{t,N+2}(\xi)\bigr)
+\frac{(-i)^N}{N!}\left(-\frac{t^6}{1260}P_{f,N}(\xi)\right)|\xi|^2 .
\tag{4.8}
$$
Then $H_{N+3}(\xi)=|\xi|\,\mathcal R(\xi)$. If $\mathcal R\not\equiv0$, then
$\lambda_1=N+3$ and
$$
\begin{aligned}
G_{\lambda_1}(x)={}&\frac{(-1)^{N+2}}{(N+2)!}\,c_{d,1}\,
 \bigl(-Q_{t,N+2}\bigr)(\nabla)\bigl(|x|^{-d-1}\bigr)\\
&+\frac{(-1)^N}{N!}\,c_{d,3}\,
 \left(-\frac{t^6}{1260}P_{f,N}\right)(\nabla)\bigl(|x|^{-d-3}\bigr).
\end{aligned}
\tag{4.9}
$$
If in addition $\mathcal R\equiv0$, the first term is the smallest
$\lambda\in\Lambda_N$ with $\lambda>N+3$ and $H_\lambda\not\equiv0$, given by
Theorem 1; the resonance tie at every later degree is summed by (0.8).

If $P_{f,N}=P_{g,N}=0$ as well, one simply applies the theorem with $N$ replaced by the
first $j\ge N$ for which $(P_{f,j},P_{g,j})\not\equiv(0,0)$. If no such $j$ exists,
then $\widehat f,\widehat g$ are flat at $0$ and the theorem gives rapid decay.

### Corollary 4 (sharp moment threshold)

Assume $\mathcal S_{f,g,t}\ne\emptyset$ and let $\lambda_1=\min\mathcal S_{f,g,t}$.
For every $p\ge0$,
$$
M_p[u(t)]:=\int_{\mathbb R^d}|x|^p|u(t,x)|\,dx<\infty
\quad\Longleftrightarrow\quad p<\lambda_1.
\tag{4.10}
$$
At $p=\lambda_1$ the integral diverges logarithmically, and for $p>\lambda_1$ as a
positive power of the cut-off.

*Proof.* Since $\widehat u$ is bounded near $0$ and belongs to $L^1(\mathbb R^d)$
(because $\widehat f,\widehat g\in\mathcal S$ and the two multipliers are bounded),
$u(t,\cdot)$ is bounded and continuous, hence locally integrable. By (0.13) with
$K=1$, $u=G_{\lambda_1}+o(|x|^{-d-\lambda_1})$, and $G_{\lambda_1}$ is homogeneous of
degree $-(d+\lambda_1)$ and nonzero on a nonempty cone. The same radial integral
argument as in `smy550zgn/m3`, proof of Corollary 3, gives (4.10) and the stated
divergences. $\square$

---

## 5. Consistency, new content, and scope

* **Classical/archived inputs:** the Fourier convention, Riesz inverse formula (F1),
  derivative rule (F2), Taylor theorem (F5), dyadic estimate (F3) and localization
  estimate (F4) (the last two are the accepted lemmas `smy550zgn/m3`, Lemmas 2.1 and
  2.2), and the archived leading term (4.1) from `smy550zgn/m3`, Theorem 1.
* **New material proved here:** (i) the algebraic non-polynomiality lemma 2.1;
  (ii) the complete polyhomogeneous expansion and the dichotomy rapid decay vs.
  explicit first nonzero homogeneous term (Theorem 1), valid for all $d\ge1$ and
  $0<s<1$, including every arithmetic resonance $2ms\in2\mathbb N_0$ and every tie
  $j_1+2m_1s=j_2+2m_2s$; (iii) the explicit second-order corollary 2 for general
  $(d,s)$; (iv) the complete cancellation corollary 3 when $Q_{t,N}=0$ and the top
  moments do not both vanish, including the $s=\frac12$ substantial resonance tie
  (4.8)--(4.9); (v) the sharp moment threshold corollary 4.
* **What is not claimed:** no literature-priority claim; no statement for
  non-smooth/finite-energy data, for $m>0$, for $t=0$, or for operators other than
  $(-\Delta)^s$; no claim that the expansion (0.13) converges as an infinite series
  (it is a finite asymptotic expansion for each fixed $K$); and when
  $\mathcal R\equiv0$ in Corollary 3(c), the explicit closed list of summands is not
  expanded beyond the algorithm (0.8), although Theorem 1 determines the first term
  uniquely. In the rare case $\mathcal S_{f,g,t}=\emptyset$, only rapid decay is
  claimed, not an exact rate.
* **Verification.** `verify.py` performs deterministic checks: symbolic identities
  (constants, cancellation coefficients $t^4/60$ and $-t^6/1260$, exact agreement with
  the archived $d=1,s=\frac12$ expansion through $|x|^{-5}$), and high-accuracy
  composite Gauss-Legendre Fourier quadrature tests for the archived leading term,
  cancellation for $s<\frac12$, $s>\frac12$, $s=\frac12$ (including the tie
  (4.8)--(4.9) and $N=1$ derivative profiles), a $d=2$ radial case, and the
  second-order terms (4.3)--(4.4). `verify_output.txt` ends in `ALL CHECKS PASSED`.
