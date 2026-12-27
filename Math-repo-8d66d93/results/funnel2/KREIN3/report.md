# Inertia of the fractional-derivative boundary Hankel form: exact Pontryagin indices and the positive-metric threshold

**Member `m3`, swarm `smy5apaiy`, direction `d8`.**

**Status.** This report proves one theorem (Theorem 1 below) with complete proof,
together with an independent elementary proof of its two main fractional ranges
(Theorem 2), the integer-endpoint classification (Theorem 3), and the sharp
positive-metric boundary at $\alpha=0$ (Proposition 4).  All statements are
deterministic; the symbolic/numerical checks in `verify.py` (saved output
`verify_output.txt`, ending in `ALL CHECKS PASSED`) corroborate them and are not
substitutes for the proofs.  No literature-priority claim is made.  Imported
archived inputs and classical formulas are separated in `sources.md`.

---

## 1. Definitions and main theorem

For real $\alpha$ and integers $k\ge 0$ define
$$
m_k(\alpha):=\frac{\Gamma(k+1)}{\Gamma(k+1-\alpha)},
\tag{1.1}
$$
with the convention $1/\Gamma(r)=0$ when $r\in\{0,-1,-2,\dots\}$ (this occurs at
integer $\alpha=M$ for $k<M$).  For non-integer $\alpha>0$ all $m_k(\alpha)$ are
finite and nonzero.  Let
$$
H_n(\alpha):=\bigl(m_{i+j}(\alpha)\bigr)_{0\le i,j\le n-1}\in\mathbb R^{n\times n},
\qquad n\ge1.
\tag{1.2}
$$
For a real symmetric matrix $A$ write
$$
\operatorname{In}(A)=(n_+(A),n_-(A),n_0(A))
$$
for the numbers of positive, negative and zero eigenvalues counted with
multiplicity.  If $A$ is nonsingular, $n_-(A)$ is the **Pontryagin index**
(number of negative squares) of the nondegenerate form on $\mathbb R^n$ defined
by $A$.  Put $M:=\lfloor\alpha\rfloor$ and $k:=\lfloor M/2\rfloor$.

### Theorem 1 (non-integer orders)

Let $\alpha>0$ be not an integer, $M=\lfloor\alpha\rfloor$, $k=\lfloor M/2\rfloor$,
and $n\ge1$.  Then $H_n(\alpha)$ is nonsingular and
$$
\boxed{\;
\operatorname{In}\bigl(H_n(\alpha)\bigr)
=
\begin{cases}
\bigl(\min(n,k+1),\; n-\min(n,k+1),\;0\bigr),& M\ \text{even},\\[2mm]
\bigl(n-\min(n,k+1),\;\min(n,k+1),\;0\bigr),& M\ \text{odd}.
\end{cases}
\;}
\tag{1.3}
$$
In particular:
$$
\begin{array}{c|c}
\alpha\text{-range} & \operatorname{In}(H_n(\alpha))\\ \hline
(0,1) & (1,\;n-1,\;0)\\
(1,2) & (n-1,\;1,\;0)\\
(2,3) & (\min(n,2),\;n-\min(n,2),\;0)\\
(3,4) & (n-\min(n,2),\;\min(n,2),\;0)\\
(4,5) & (\min(n,3),\;n-\min(n,3),\;0)\\
(5,6) & (n-\min(n,3),\;\min(n,3),\;0)
\end{array}
\tag{1.4}
$$
and so on.  Moreover the exact determinant is
$$
\boxed{\;
\det H_n(\alpha)
=
\Gamma(1-\alpha)^{-n}
\prod_{j=1}^{n-1}
\left(
\frac{j^2(\alpha-j+1)^2}
     {(\alpha-2j)(\alpha-2j+1)^2(\alpha-2j+2)}
\right)^{n-j}
\ne0 .
\;}
\tag{1.5}
$$
The empty product at $n=1$ is $1$, so (1.5) gives $\det H_1(\alpha)=1/\Gamma(1-\alpha)$.

### Theorem 2 (elementary core: $0<\alpha<2$, $\alpha\ne1$)

The parts $\alpha\in(0,1)$ and $\alpha\in(1,2)$ of (1.3) admit a proof using only
the Beta integral and Sylvester's law of inertia.  More precisely, for every
$n\ge2$, every $\alpha\in(0,2)\setminus\{1\}$ and every polynomial
$q(x)=\sum_{j=0}^{n-2}q_jx^j$,
$$
c(q)^{\mathsf T}H_n(\alpha)\,c(q)
=
\frac{\alpha(\alpha-1)}{\Gamma(2-\alpha)}
\int_0^1(1-x)^{1-\alpha}q(x)^2\,dx ,
\tag{1.6}
$$
where $c(q)$ is the coefficient vector of the polynomial $(1-x)q(x)$ of
degree $\le n-1$.  Consequently
$$
\operatorname{In}(H_n(\alpha))=
\begin{cases}
(1,n-1,0),&0<\alpha<1,\\
(n-1,1,0),&1<\alpha<2.
\end{cases}
\tag{1.7}
$$
In particular, for $1<\alpha<2$ the form has Pontryagin index exactly $1$ for
every $n\ge1$ (the whole family lies in the Krein class $\Pi_1$), while for
$0<\alpha<1$ it has positive index $1$ and Pontryagin index $n-1$.

### Theorem 3 (integer endpoints)

Let $M\in\mathbb Z_{\ge0}$ and $\alpha=M$.  Then
$$
m_k(M)=\frac{k!}{(k-M)!}=k(k-1)\cdots(k-M+1)\quad(k\ge M),\qquad m_k(M)=0\quad(k<M).
\tag{1.8}
$$
Let $M=2k$ be even.  Then
$$
\operatorname{In}\bigl(H_n(2k)\bigr)=
\begin{cases}
(0,0,n), & 1\le n\le k,\\[1mm]
(n-k,\;n-k-1,\;2k+1-n), & k+1\le n\le 2k+1,\\[1mm]
(k+1,\;k,\;n-2k-1), & n\ge 2k+1.
\end{cases}
\tag{1.9}
$$
Let $M=2k+1$ be odd.  Then
$$
\operatorname{In}\bigl(H_n(2k+1)\bigr)=
\begin{cases}
(0,0,n), & 1\le n\le k,\\[1mm]
(n-k-1,\;n-k-1,\;2k+2-n), & k+1\le n\le 2k+2,\\[1mm]
(k+1,\;k+1,\;n-2k-2), & n\ge 2k+2.
\end{cases}
\tag{1.10}
$$
In particular
$$
\operatorname{In}(H_n(0))=(1,0,n-1),\qquad
\operatorname{In}(H_n(1))=
\begin{cases}
(0,0,1),&n=1,\\
(1,1,n-2),&n\ge2,
\end{cases}
\tag{1.11}
$$
and
$$
\operatorname{In}(H_n(2))=
\begin{cases}
(0,0,1),&n=1,\\
(1,0,1),&n=2,\\
(2,1,n-3),&n\ge3.
\end{cases}
\tag{1.12}
$$

### Proposition 4 (positive-metric side and sharp threshold)

For $\alpha<0$ the matrix $H_n(\alpha)$ is positive definite for every $n\ge1$:
$$
\operatorname{In}(H_n(\alpha))=(n,0,0)\qquad(\alpha<0).
\tag{1.13}
$$
At $\alpha=0$, $\operatorname{In}(H_n(0))=(1,0,n-1)$ as in (1.11).  Conversely,
for every $\alpha>0$ the matrix $H_n(\alpha)$ has a negative eigenvalue for all
sufficiently large $n$ (with the explicit thresholds of Theorems 1 and 3).  Hence the fractional boundary
functional $L_\alpha$ of Section 2 is positive semidefinite on the space
$\mathcal P_{n-1}$ of polynomials of degree $\le n-1$ for every $n\ge1$ **if and
only if** $\alpha\le0$.

---

## 2. Fractional-calculus meaning of $H_n(\alpha)$

Let $D^\alpha$ denote the Riemann--Liouville fractional derivative of order
$\alpha>0$ on $(0,\infty)$,
$$
(D^\alpha f)(x)=\frac{d^m}{dx^m}\,I^{m-\alpha}f(x),
\qquad m=\lfloor\alpha\rfloor+1,
\qquad
(I^{\beta}f)(x)=\frac1{\Gamma(\beta)}\int_0^x (x-t)^{\beta-1}f(t)\,dt .
\tag{2.1}
$$
For every non-integer $\alpha>0$, every integer $k\ge0$ and every $x>0$,
$$
D^\alpha x^k
=
\frac{\Gamma(k+1)}{\Gamma(k+1-\alpha)}\,x^{k-\alpha},
\tag{2.2}
$$
which follows by inserting $t^k$ into (2.1) and using the Beta integral.
Evaluating (2.2) at $x=1$ gives
$$
m_k(\alpha)=\bigl[D^\alpha x^k\bigr]_{x=1}.
\tag{2.3}
$$
Define the **fractional boundary functional** on polynomials by
$$
L_\alpha(p):=\bigl[D^\alpha p\bigr]_{x=1},
\qquad
\mathcal P_{n-1}:=\{p\in\mathbb R[x]:\deg p\le n-1\},
\tag{2.4}
$$
and the symmetric bilinear form
$$
B_\alpha(p,q):=L_\alpha(pq)=\bigl[D^\alpha(pq)\bigr]_{x=1}.
\tag{2.5}
$$
In the monomial basis $(1,x,\dots,x^{n-1})$ of $\mathcal P_{n-1}$ the matrix of
$B_\alpha$ is exactly $H_n(\alpha)$:
$$
B_\alpha(p,q)=\sum_{i,j=0}^{n-1}p_iq_j\,m_{i+j}(\alpha).
\tag{2.6}
$$
Thus Theorems 1--3 give the exact Krein signature of the fractional-derivative
boundary form on polynomials.

Equivalently, by analytic continuation of the Beta integral (Hadamard finite
part at $x=1$),
$$
L_\alpha(p)=\frac{1}{\Gamma(-\alpha)}\operatorname{FP}\int_0^1(1-x)^{-1-\alpha}p(x)\,dx,
\tag{2.7}
$$
because $\operatorname{FP}\int_0^1x^k(1-x)^{-1-\alpha}dx
=B(k+1,-\alpha)=\Gamma(k+1)\Gamma(-\alpha)/\Gamma(k+1-\alpha)$.
Formula (2.7) exhibits $L_\alpha$ as a finite-part boundary distribution of
order $1+\alpha$ at $x=1$; its quadratic form on $\mathcal P_{n-1}$ is
nonsingular and has the inertia (1.3), (1.9)--(1.10).  For $\alpha\in(-1,0)$
the finite part coincides with an ordinary positive Beta integral, which is the
origin of Proposition 4.

A remark on terminology: $B_\alpha(p,p)=D^\alpha(p^2)(1)$ is the boundary value
of the fractional derivative of the square, not the Caputo work form
$\int_0^T v\,{}^CD^\alpha v\,dt$ of the archived report
`results/fractional_krein_space_findings/swarm_smy58rl4k_m8/report.md`; the two
objects are different (Section 7).

---

## 3. Elementary proof of Theorem 2

We use only Gamma/Beta identities and Sylvester's law of inertia.

### 3.1 A Beta-integral identity

For a fixed $\alpha\in(0,2)\setminus\{1\}$ and $k\ge0$, using
$\Gamma(k+2-\alpha)=(k+1-\alpha)\Gamma(k+1-\alpha)$ and
$\Gamma(k+3-\alpha)=(k+2-\alpha)(k+1-\alpha)\Gamma(k+1-\alpha)$,
$$
m_k(\alpha)-2m_{k+1}(\alpha)+m_{k+2}(\alpha)
=
\frac{\Gamma(k+1)}{\Gamma(k+1-\alpha)}
\left[
1-\frac{2(k+1)}{k+1-\alpha}
+\frac{(k+1)(k+2)}{(k+1-\alpha)(k+2-\alpha)}
\right].
$$
The bracket equals
$$
\frac{(k+1-\alpha)(k+2-\alpha)-2(k+1)(k+2-\alpha)+(k+1)(k+2)}
     {(k+1-\alpha)(k+2-\alpha)}
=
\frac{\alpha(\alpha-1)}{(k+1-\alpha)(k+2-\alpha)},
$$
hence
$$
m_k(\alpha)-2m_{k+1}(\alpha)+m_{k+2}(\alpha)
=
\frac{\alpha(\alpha-1)\,\Gamma(k+1)}{\Gamma(k+3-\alpha)}.
\tag{3.1}
$$
Put $s:=2-\alpha\in(0,1)\cup(1,2)$.  The Beta integral
$$
B(k+1,s)=\int_0^1x^k(1-x)^{s-1}\,dx
=\frac{\Gamma(k+1)\Gamma(s)}{\Gamma(k+1+s)}
$$
converges for $s>0$ and gives
$$
\frac{\Gamma(k+1)}{\Gamma(k+3-\alpha)}
=
\frac{\Gamma(k+1)}{\Gamma(k+1+s)}
=
\frac{1}{\Gamma(s)}\int_0^1x^k(1-x)^{s-1}\,dx .
\tag{3.2}
$$
Since $1-\alpha=s-1>-1$ and $\Gamma(2-\alpha)>0$, combining (3.1)--(3.2) yields
$$
m_k(\alpha)-2m_{k+1}(\alpha)+m_{k+2}(\alpha)
=
\frac{\alpha(\alpha-1)}{\Gamma(2-\alpha)}
\int_0^1 x^k(1-x)^{1-\alpha}\,dx .
\tag{3.3}
$$
Now let $q(x)=\sum_{j=0}^{n-2}q_jx^j$ and let $c$ be the coefficient vector of
$(1-x)q(x)$ in the basis $1,x,\dots,x^{n-1}$:
$$
(1-x)q(x)=\sum_{i=0}^{n-1}c_ix^i,\qquad
c_0=q_0,\quad c_i=q_i-q_{i-1}\ (1\le i\le n-2),\quad c_{n-1}=-q_{n-2}.
$$
Then
$$
c^{\mathsf T}H_n(\alpha)c
=\sum_{i,j=0}^{n-1}c_ic_jm_{i+j}(\alpha)
=\sum_{r,s=0}^{n-2}q_rq_s
\bigl(m_{r+s}-2m_{r+s+1}+m_{r+s+2}\bigr),
$$
because the coefficient of $x^{r+s}$ in $(1-x)^2$ is
$1$ for $r+s$ (from $1$), $-2$ for $r+s+1$, and $1$ for $r+s+2$.
Using (3.3),
$$
c^{\mathsf T}H_n(\alpha)c
=
\frac{\alpha(\alpha-1)}{\Gamma(2-\alpha)}
\int_0^1(1-x)^{1-\alpha}
\Bigl(\sum_{r=0}^{n-2}q_rx^r\Bigr)^2dx,
$$
which is (1.6).

### 3.2 The two subspaces

Let $n\ge1$.  For $n\ge2$ set
$$
W_n:=\{(1-x)q(x):\ q\in\mathcal P_{n-2}\}\subset\mathcal P_{n-1}.
$$
The map $q\mapsto(1-x)q$ is injective, so $\dim W_n=n-1$.

* If $0<\alpha<1$, then $\alpha(\alpha-1)<0$ and the integrand in (1.6) is
  $\ge0$ with $(1-x)^{1-\alpha}>0$ on $[0,1)$; hence $B_\alpha(p,p)<0$ for
  every nonzero $p\in W_n$.  Thus $W_n$ is negative definite of dimension
  $n-1$.  On the other hand $B_\alpha(1,1)=m_0(\alpha)=1/\Gamma(1-\alpha)>0$,
  so there is a vector with positive square.  If $V\subset\mathcal P_{n-1}$ is
  a subspace on which $B_\alpha$ is positive definite, then
  $V\cap W_n=\{0\}$ (otherwise $V$ would contain a nonzero vector with negative
  square), hence $\dim V\le n-(n-1)=1$.  Therefore $n_+\le1$, while $n_+\ge1$
  from $p=1$, so $n_+=1$.  Since $W_n$ is negative definite of dimension $n-1$,
  $n_-\ge n-1$; since $n_++n_-\le n$, we get $n_-=n-1$ and $n_0=0$.

* If $1<\alpha<2$, then $\alpha(\alpha-1)>0$, so $W_n$ is positive definite of
  dimension $n-1$.  Also $m_0(\alpha)=1/\Gamma(1-\alpha)<0$ because
  $1-\alpha\in(-1,0)$; thus $n_-\ge1$.  If $V$ is a subspace on which
  $B_\alpha$ is negative definite, then $V\cap W_n=\{0\}$, so
  $\dim V\le1$; hence $n_-\le1$ and $n_-=1$.  Then $n_+=n-1$ by dimension.

For $n=1$, $H_1(\alpha)=m_0(\alpha)$ has inertia $(1,0,0)$ for $\alpha\in(0,1)$
and $(0,1,0)$ for $\alpha\in(1,2)$, matching (1.7).  This proves Theorem 2. ∎

---

## 4. Proof of Theorem 1 for general non-integer $\alpha>0$

We use two classical theorems, quoted here exactly and recorded in `sources.md`:
Gauss's continued fraction for ${}_2F_1$, and the Stieltjes--Heilermann formula
for Hankel determinants of an $S$-fraction.

### 4.1 Gauss's continued fraction and its specialization

Gauss's continued fraction (classical; see `sources.md` for the reference) states
for parameters $a,b,c$ with $c\notin\mathbb Z_{\le0}$ and $|z|<1$ away
from poles of the denominator:
$$
\frac{{}_2F_1(a,b+1;c+1;z)}{{}_2F_1(a,b;c;z)}
=
\cfrac{1}{1-\cfrac{\dfrac{a(c-b)}{c(c+1)}\,z}
 {1-\cfrac{\dfrac{(b+1)(c-a+1)}{(c+1)(c+2)}\,z}
 {1-\cfrac{\dfrac{(a+1)(c-b+1)}{(c+2)(c+3)}\,z}{1-\cdots}}}} .
\tag{4.1}
$$
The general partial numerators are, for $m\ge1$,
$$
A_{2r-1}=\frac{(a+r-1)(c-b+r-1)}{(c+2r-2)(c+2r-1)},\qquad
A_{2r}=\frac{(b+r)(c-a+r)}{(c+2r-1)(c+2r)}.
\tag{4.2}
$$
Set $a=1$, $b=0$, $c=-\alpha$ (allowed since $\alpha>0$ is not an
integer).  Since ${}_2F_1(1,0;-\alpha;z)=1$, the left side of (4.1) is
${}_2F_1(1,1;1-\alpha;z)$.  The coefficients (4.2) become
$$
A_{2r-1}=\frac{r\,(r-1-\alpha)}{(2r-2-\alpha)(2r-1-\alpha)}, \qquad
A_{2r}=\frac{r\,(r-1-\alpha)}{(2r-1-\alpha)(2r-\alpha)} .
\tag{4.3}
$$
Both expressions equal the single formula
$$
a_m:=-\frac{\lceil m/2\rceil\,\bigl(\alpha-\lceil m/2\rceil+1\bigr)}
             {(\alpha-m)(\alpha-m+1)},\qquad m\ge1,
\tag{4.4}
$$
as is checked directly (for $m=2r-1$ and $m=2r$, with
$\lceil m/2\rceil=r$); for example
$a_1=-1/(\alpha-1)$,
$a_2=-\alpha/((\alpha-2)(\alpha-1))$,
$a_3=-2(\alpha-1)/((\alpha-3)(\alpha-2))$.
Therefore
$$
{}_2F_1(1,1;1-\alpha;z)
=
\cfrac{1}{1-\cfrac{a_1z}{1-\cfrac{a_2z}{1-\cfrac{a_3z}{1-\cdots}}}},
\qquad |z|<1 .
\tag{4.5}
$$

The Taylor coefficients of the left side of (4.5) at $z=0$ are
$$
\frac{(1)_k(1)_k}{(1-\alpha)_k\,k!}
=\frac{k!}{(1-\alpha)_k}
=\frac{\Gamma(k+1)\Gamma(1-\alpha)}{\Gamma(k+1-\alpha)}
=\frac{m_k(\alpha)}{m_0(\alpha)},\qquad k\ge0,
\tag{4.6}
$$
with $m_0(\alpha)=1/\Gamma(1-\alpha)$.  Set $\mu_k:=m_k(\alpha)/m_0(\alpha)$.
Then $\mu_0=1$ and
$$
{}_2F_1(1,1;1-\alpha;z)=\sum_{k=0}^{\infty}\mu_k z^k.
\tag{4.7}
$$

### 4.2 The Stieltjes--Heilermann formula

**Classical fact (Stieltjes--Heilermann).**  Let $a_1,a_2,\dots$ be real
numbers with $a_m\ne0$ and let
$$
\sum_{k=0}^{\infty}\mu_k z^k
=
\cfrac{1}{1-\cfrac{a_1z}{1-\cfrac{a_2z}{1-\cdots}}},
\qquad \mu_0=1 .
$$
Then, with $\Delta_1:=1$ and
$\Delta_n:=\det(\mu_{i+j})_{0\le i,j\le n-1}$,
$$
\Delta_n=\prod_{j=1}^{n-1}(a_{2j-1}a_{2j})^{n-j},
\qquad n\ge1.
\tag{4.8}
$$
A short derivation is as follows (the J-fraction moment correspondence is the
standard Stieltjes theorem).  Contracting the $S$-fraction gives the
$J$-fraction
$$
\sum_{k\ge0}\mu_kz^k
=
\frac{1}{1-\alpha_0z-\dfrac{\beta_1z^2}{1-\alpha_1z-\dfrac{\beta_2z^2}{\ddots}}},
\qquad
\alpha_0=a_1,\quad \beta_j=a_{2j-1}a_{2j},\quad \alpha_j=a_{2j}+a_{2j+1}.
\tag{4.9}
$$
Let $P_0=1$, $P_1(x)=x-\alpha_0$,
$P_{r+1}(x)=(x-\alpha_r)P_r(x)-\beta_rP_{r-1}(x)$ be the associated monic
orthogonal polynomials.  The standard J-fraction correspondence says that the
moment functional $L$ with $L(x^k)=\mu_k$ satisfies
$$
L(P_rP_s)=0\quad(r\ne s),\qquad
L(P_r^2)=\beta_1\beta_2\cdots\beta_r\quad(r\ge1),
\tag{4.10}
$$
with $L(P_0^2)=1$.  Since $(P_0,\dots,P_{n-1})$ is obtained from
$(1,x,\dots,x^{n-1})$ by a unitriangular change of basis,
$$
\Delta_n
=\prod_{r=0}^{n-1}L(P_r^2)
=\prod_{r=1}^{n-1}\prod_{j=1}^{r}\beta_j
=\prod_{j=1}^{n-1}\beta_j^{\,n-j}
=\prod_{j=1}^{n-1}(a_{2j-1}a_{2j})^{n-j}.
\tag{4.11}
$$
(In the classical Stieltjes theory this holds for the maximal Stieltjes
continued fraction; here only the finite identities (4.8) are needed, and they
are algebraic identities in the Taylor coefficients determined by the finite
convergents of (4.5).)

### 4.3 Signs of the coefficients

We keep $\alpha\in(M,M+1)$, $M\in\mathbb Z_{\ge0}$, $k=\lfloor M/2\rfloor$.
For $m\ge1$ put $c_m:=\lceil m/2\rceil$, so
$$
a_m=-\frac{c_m(\alpha-c_m+1)}{(\alpha-m)(\alpha-m+1)}.
\tag{4.12}
$$
We claim:
$$
\begin{array}{ll}
a_m<0,&1\le m\le M,\\[1mm]
a_{M+1}>0,\\[1mm]
a_m<0,&M+2\le m\le 2M+2,\\[1mm]
a_m>0,&m\ge 2M+3 .
\end{array}
\tag{4.13}
$$
Proof of (4.13):
* For $1\le m\le M$: $c_m\le M$ (for $M\ge1$; for $M=0$ the range is
  empty), so $\alpha-c_m+1>M-c_m+1\ge1>0$; also
  $(\alpha-m)(\alpha-m+1)>0$.  Hence $a_m<0$.
* For $m=M+1$: $\alpha-M-1<0<\alpha-M$, so the denominator is negative;
  $c_{M+1}\le M+1$ and $\alpha-c_{M+1}+1>M-(M+1)+1=0$ (with strictness
  because $\alpha>M$); hence the numerator is negative and $a_{M+1}>0$.
* For $M+2\le m\le 2M+2$: both factors of the denominator are negative, so
  it is positive; $c_m\le M+1$ and
  $\alpha-c_m+1>M-(M+1)+1=0$, so the numerator is negative; hence $a_m<0$.
* For $m\ge 2M+3$: both denominator factors are negative (since
  $\alpha-m+1\le\alpha-2M-2<M+1-2M-2=-M-1<0$); and
  $c_m\ge M+2>\alpha+1$, so $\alpha-c_m+1<0$, hence the numerator
  $-c_m(\alpha-c_m+1)>0$ and $a_m>0$.

This proves (4.13).  Consequently the sign sequence of $a_1,a_2,\dots$ has
one isolated positive term at position $M+1$ between two negative blocks, and
then is eventually positive.  In particular, for the pairs
$$
\beta_j:=a_{2j-1}a_{2j},
$$
the product is negative exactly for the pair containing the index $M+1$:
$$
\beta_j<0 \iff j=j_*:=\Bigl\lceil\frac{M+1}{2}\Bigr\rceil
=\Bigl\lfloor\frac M2\Bigr\rfloor+1=k+1 .
\tag{4.14}
$$
Indeed, all indices $m\ne M+1$ occur in equal-sign runs; the boundary between
the negative block ending at $2M+2$ (an even index) and the positive tail
starting at $2M+3$ (an odd index) falls between pairs, and likewise the
beginning of the sign sequence is negative from $m=1$.  The unique mixed pair
is the pair $(2j_*-1,2j_*)$ containing $M+1$.

Explicitly, from (4.4),
$$
\beta_j
=a_{2j-1}a_{2j}
=\frac{j^2(\alpha-j+1)^2}
       {(\alpha-2j)(\alpha-2j+1)^2(\alpha-2j+2)},
\tag{4.15}
$$
so $\operatorname{sgn}\beta_j=\operatorname{sgn}((\alpha-2j)(\alpha-2j+2))$,
which confirms (4.14) directly: negative iff $2j-2<\alpha<2j$, whose unique
integer solution is $j=\lfloor\alpha/2\rfloor+1=\lfloor M/2\rfloor+1$.

### 4.4 Leading principal minors and the inertia

By (4.6), (4.7) and (4.8),
$$
\Delta_n^{\mathrm G}:=\det\bigl(\mu_{i+j}\bigr)_{0\le i,j\le n-1}
=\prod_{j=1}^{n-1}\beta_j^{\,n-j}.
\tag{4.16}
$$
By (4.14), for $n\le k+1$ no negative $\beta_j$ occurs in (4.16), so
$\Delta_n^{\mathrm G}>0$.  For $n\ge k+1$, the factor
$\beta_{k+1}^{\,n-k-1}$ appears and occurs with exponent $n-k-1$; hence
$$
\operatorname{sgn}\Delta_n^{\mathrm G}
=(-1)^{n-k-1}\qquad(n\ge k+1),
\qquad
\Delta_n^{\mathrm G}>0\qquad(1\le n\le k+1).
\tag{4.17}
$$
By the leading-principal-minor criterion (Jacobi/Sylvester; see `sources.md`),
if all $\Delta_n^{\mathrm G}\ne0$, the numbers of positive and negative
eigenvalues of the nonsingular matrix $H_n^{\mathrm G}=(\mu_{i+j})$ are the
numbers of $r\in\{1,\dots,n\}$ for which
$$
\frac{\Delta_r^{\mathrm G}}{\Delta_{r-1}^{\mathrm G}}>0
\quad\text{or}\quad <0,
\qquad \Delta_0^{\mathrm G}:=1.
$$
From (4.17),
$$
\begin{aligned}
\frac{\Delta_r^{\mathrm G}}{\Delta_{r-1}^{\mathrm G}}
&=\prod_{j=1}^{r-1}\beta_j \\
&>0\quad\text{for }2\le r\le k+1,\\
&<0\quad\text{for }r\ge k+2,
\end{aligned}
\tag{4.18}
$$
and for $r=1$ the ratio is $\Delta_1^{\mathrm G}=1>0$.  Hence
$$
\operatorname{In}(H_n^{\mathrm G})
=
\bigl(\min(n,k+1),\; n-\min(n,k+1),\;0\bigr).
\tag{4.19}
$$

Now $H_n(\alpha)=m_0(\alpha)\,H_n^{\mathrm G}$ because
$m_{i+j}=m_0\,\mu_{i+j}$.  By the reflection formula
$\Gamma(1-\alpha)\Gamma(\alpha)=\pi/\sin(\pi\alpha)$ and
$\Gamma(\alpha)>0$,
$$
\operatorname{sgn}m_0(\alpha)
=\operatorname{sgn}\Gamma(1-\alpha)
=(-1)^M
\qquad(\alpha\in(M,M+1)).
\tag{4.20}
$$
Therefore multiplication by $m_0(\alpha)$ preserves the inertia when $M$ is
even and swaps $n_+$ and $n_-$ when $M$ is odd.  This gives (1.3).

Finally, (1.5) follows from
$$
\det H_n(\alpha)=m_0(\alpha)^n\,\Delta_n^{\mathrm G}
=\Gamma(1-\alpha)^{-n}\prod_{j=1}^{n-1}\beta_j^{\,n-j}
$$
and (4.15).  All $\beta_j\ne0$ for non-integer $\alpha$ (the factors
$\alpha-2j,\alpha-2j+1,\alpha-2j+2$ are nonzero), and
$\Gamma(1-\alpha)^{-1}\ne0$; hence $\det H_n(\alpha)\ne0$.  This completes
the proof of Theorem 1. ∎

---

## 5. Integer endpoints: proof of Theorem 3

Let $M\in\mathbb Z_{\ge0}$.  Then (1.8) follows from
$\Gamma(k+1-M)=(k-M)!$ for $k\ge M$ and $1/\Gamma(k+1-M)=0$ for $k<M$.
In particular $m_k(M)$ is a polynomial in $k$ of degree $M$, so $H_n(M)$
is the matrix of the bilinear form
$$
B_M(p,q):=D^M(pq)(1),\qquad D=\frac{d}{dx},
\tag{5.1}
$$
on $\mathcal P_{n-1}$, since $D^Mx^k|_{x=1}=k(k-1)\cdots(k-M+1)=m_k(M)$.

For $p,q\in\mathcal P_{n-1}$ put $u_a:=p^{(a)}(1)$, $v_b:=q^{(b)}(1)$
($0\le a,b\le M$).  Leibniz's rule gives
$$
B_M(p,q)
=\sum_{a=0}^{M}\binom{M}{a}p^{(a)}(1)\,q^{(M-a)}(1)
=\sum_{a+b=M}\binom{M}{a}u_a v_b .
\tag{5.2}
$$
Let $J_{n,M}:\mathcal P_{n-1}\to\mathbb R^{M+1}$,
$p\mapsto(u_0,\dots,u_M)$.  By Taylor's formula:
* if $n\le M+1$, $J_{n,M}$ is injective with image
  $U_n=\{u\in\mathbb R^{M+1}:u_a=0\text{ for }a\ge n\}$;
* if $n\ge M+1$, $J_{n,M}$ is surjective and
  $\dim\ker J_{n,M}=n-(M+1)$.

The form $B_M$ on $\mathbb R^{M+1}$ has matrix
$\bigl(\binom{M}{a}\delta_{a+b,M}\bigr)_{0\le a,b\le M}$, which is
nonsingular (its determinant is $\pm\prod_{a=0}^M\binom{M}{a}\ne0$).  Pairing
the coordinates $a$ and $M-a$:
* if $M=2k$, there are $k$ hyperbolic pairs $(a,2k-a)$, $0\le a\le k-1$,
  each contributing one positive and one negative square, and the middle
  coordinate $a=k$ contributes a positive square $\binom{2k}{k}u_k^2$;
  hence $B_{2k}$ has inertia $(k+1,k,0)$;
* if $M=2k+1$, there are $k+1$ hyperbolic pairs, each contributing one
  positive and one negative square; hence $B_{2k+1}$ has inertia
  $(k+1,k+1,0)$.

It remains to restrict to $U_n$ when $n\le M+1$.  A pair
$(a,M-a)$ with $0\le a<M-a$ contributes to $B_M|_{U_n}$ iff
$M-a\le n-1$, i.e.\ $a\ge M-n+1$.

* Let $M=2k$.  The off-diagonal pairs present are
  $a=2k-n+1,\dots,k-1$; their number is $n-k-1$ if $n\ge k+1$ (and $0$
  if $n\le k$), each giving one positive and one negative square.  The
  diagonal term $a=k$ is present iff $k\le n-1$, i.e.\ $n\ge k+1$, and is
  positive.  Hence for $n\le k$ the restriction is zero,
  $\operatorname{In}(H_n(2k))=(0,0,n)$; for $k+1\le n\le2k+1$,
  $$
  \operatorname{In}(H_n(2k))
  =\bigl((n-k-1)+1,\;n-k-1,\;n-2(n-k-1)-1\bigr)
  =(n-k,\;n-k-1,\;2k+1-n);
  $$
  and for $n\ge2k+1$, $J_{n,M}$ is onto, so the inertia is the full
  $(k+1,k)$ plus $n-(2k+1)$ zeros.  This is (1.9).

* Let $M=2k+1$.  The pairs present are
  $a=2k+2-n,\dots,k$; their number is $n-k-1$ if $n\ge k+1$ (and $0$ if
  $n\le k$).  There is no diagonal term.  Hence for $n\le k$ the restriction
  is zero, $(0,0,n)$; for $k+1\le n\le2k+2$,
  $$
  \operatorname{In}(H_n(2k+1))
  =\bigl(n-k-1,\;n-k-1,\;n-2(n-k-1)\bigr)
  =(n-k-1,\;n-k-1,\;2k+2-n);
  $$
  and for $n\ge2k+2$ the inertia is $(k+1,k+1)$ plus $n-(2k+2)$ zeros.
  This is (1.10).

The special cases (1.11) and (1.12) follow by inserting $M=0,1,2$. ∎

---

## 6. Proof of Proposition 4

Let $\alpha=-\beta<0$ with $\beta>0$.  Then
$$
m_k(\alpha)=\frac{\Gamma(k+1)}{\Gamma(k+1+\beta)}
=\frac{1}{\Gamma(\beta)}\int_0^1x^k(1-x)^{\beta-1}\,dx
=\int_0^1x^k\,w_\beta(x)\,dx,
\tag{6.1}
$$
with the positive weight
$w_\beta(x):=(1-x)^{\beta-1}/\Gamma(\beta)\in L^1(0,1)$.  Hence for
$p\in\mathcal P_{n-1}\setminus\{0\}$,
$$
p^{\mathsf T}H_n(\alpha)p
=\int_0^1p(x)^2w_\beta(x)\,dx>0,
\tag{6.2}
$$
because $p^2>0$ on a set of positive Lebesgue measure and $w_\beta>0$ on
$(0,1)$.  Thus $H_n(\alpha)$ is positive definite, giving (1.13).

At $\alpha=0$, $m_k(0)=1$ for all $k$, so $H_n(0)=\mathbf 1\mathbf 1^{\mathsf T}$
has rank $1$ and inertia $(1,0,n-1)$, which is also the limit of (1.9) at
$k=0$.  For $\alpha>0$, Theorems 1 and 3 give $n_-(H_n(\alpha))>0$ as soon
as $n$ is large enough: for non-integer $\alpha\in(M,M+1)$ this holds for
$n\ge2$ when $M=0$, for all $n\ge1$ when $M$ is odd, and for
$n\ge k+2$ when $M=2k\ge2$ is even; at integer $M=2k\ge1$ it holds for
$n\ge k+2$, and at $M=2k+1$ for $n\ge k+2$.  Hence
$$
H_n(\alpha)\succeq0\ \ \forall n\ge1
\quad\Longleftrightarrow\quad
\alpha\le0,
\tag{6.3}
$$
with positive definiteness for $\alpha<0$. ∎

---

## 7. Sharpness, endpoints and interpretation

1. **The positive-metric boundary is exactly $\alpha=0$.**  For $\alpha<0$ the
   functional is the ordinary positive Beta moment functional (6.1); at
   $\alpha=0$ it collapses to evaluation at $1$ ($m_k=1$); for every $\alpha>0$
   the boundary functional is not positive semidefinite on $\mathcal P_{n-1}$
   for all sufficiently large $n$.  This is a sharp positive-metric/Krein-space
   dichotomy for the fractional-derivative boundary form.

2. **Index jumps at integers.**  The inertia is not continuous in $\alpha$ at
   integer orders:
   * At $\alpha=1$, $B_1(p,q)=p'(1)q(1)+p(1)q'(1)$ is the classical first-order
     boundary form.  Its jet form on $\mathbb R^2$ has inertia $(1,1)$; on
     $\mathcal P_{n-1}$ it has rank $2$ and inertia $(1,1,n-2)$ for $n\ge2$.
     As $\alpha\uparrow1$ from below, (1.3) gives $(1,n-1,0)$ (Pontryagin
     index $n-1$); as $\alpha\downarrow1$ from above it gives $(n-1,1,0)$
     (Pontryagin index $1$).
   * More generally, at $\alpha=M$ the rank is at most $M+1$ (and equals $M+1$
     for $n\ge M+1$), whereas the non-integer orders have full rank $n$ and
     indices given by (1.3).

3. **Bounded vs growing Pontryagin index.**  In the fractional-derivative
   range $1<\alpha<2$ the negative index is exactly $1$ for every $n\ge1$: the
   boundary form is a Pontryagin form of index one, i.e.\ a Krein form with a
   single negative square.  In $0<\alpha<1$ the negative index is $n-1$, so
   the form is "almost negative" (one positive square, $n-1$ negative
   squares).  This is a sharp qualitative difference across $\alpha=1$ and
   across $\alpha=2$ (where $(\min(n,2),n-\min(n,2),0)$ has bounded positive
   index $2$ for $n\ge2$).

4. **Relation to the fractional derivative.**  By (2.3)--(2.6), the theorem
   computes the inertia of the sesquilinear form
   $B_\alpha(p,q)=[D^\alpha(pq)]_{x=1}$ of the Riemann--Liouville derivative
   on $\mathcal P_{n-1}$.  The equality $m_k(\alpha)=D^\alpha x^k|_{x=1}$ is
   exact for all non-integer $\alpha>0$; the finite-part representation (2.7)
   shows the same form as a Hadamard finite part of the singular boundary
   weight $(1-x)^{-1-\alpha}$.

5. **Why the integer formula differs.**  At integer order the jet map
   $J_{n,M}$ can have a kernel (polynomials with a zero of order $M+1$ at
   $x=1$) and the form is the finite-rank derivative form (5.2).  This is the
   exact mechanism of the nullity in (1.9)--(1.10), and it is also visible in
   the limit $\alpha\to M$ of (1.5): the Gamma zero
   $\Gamma(1-\alpha)^{-n}$ cancels the poles of the $\beta_j$'s and leaves
   a finite possibly nonzero determinant exactly when the formulas (1.9),
   (1.10) predict full rank.

6. **Krein-space reading.**  A real symmetric form of inertia
   $(p,q,0)$ on an $n$-dimensional space defines a Krein space with $p$
   positive and $q$ negative squares; $q$ is its Pontryagin index.  Thus
   Theorem 1 gives the exact Pontryagin index of the fractional boundary form:
   $$
   \kappa(H_n(\alpha))=
   \begin{cases}
   n-\min(n,k+1), & \lfloor\alpha\rfloor=2k\ \text{even},\\
   \min(n,k+1), & \lfloor\alpha\rfloor=2k+1\ \text{odd},
   \end{cases}
   \qquad \alpha>0\ \text{non-integer}.
   \tag{7.1}
   $$
   In particular the family is Pontryagin of index $1$ precisely on
   $1<\alpha<2$ (for every $n\ge1$), and has growing negative index
   $n-1$ on $0<\alpha<1$.

---

## 8. Scope, limitations, and what is not claimed

* **Finite-dimensional scope.**  The theorem concerns the finite-dimensional
  boundary form $B_\alpha$ on $\mathcal P_{n-1}$ (equivalently the $n\times n$
  Hankel matrix $H_n(\alpha)$).  It does not construct a closed operator in a
  Pontryagin space, a self-adjoint extension, or an infinite-dimensional Krein
  space completion whose boundary form this is.  In particular no statement
  about domains of $D^\alpha$ on $L^2(0,1)$ is made.
* **One functional, not the whole operator.**  $B_\alpha(p,q)=[D^\alpha(pq)]_{x=1}$
  is the boundary evaluation of the fractional derivative of a product.  It is
  not the quadratic form of $D^\alpha$ on $L^2(0,1)$, not a symmetrized
  operator, and not the Caputo work form of
  `results/fractional_krein_space_findings/swarm_smy58rl4k_m8/report.md`.
* **Order range.**  Non-integer $\alpha>0$ is covered for all orders; integer
  orders $M\ge0$ are covered separately.  Negative orders $\alpha<0$ are covered by Proposition 4, where the Beta
  measure (6.1) is positive and $H_n(\alpha)$ is positive definite for every
  $n\ge1$.  No claim is made for complex or variable-order $\alpha$.
* **Classical inputs.**  The proof of Theorem 1 uses Gauss's continued fraction
  and the Stieltjes--Heilermann formula (quoted exactly in `sources.md`); the
  proof of Theorem 2 is independent of them and uses only the Beta integral and
  Sylvester's law.  No literature-priority claim is made for the classical
  formulas or for the particular inertia classification.
* **No physical claims.**  The words "ghost", "Pontryagin index" and
  "positive-metric threshold" are used in their finite-dimensional linear
  algebraic/Krein-space sense.  No claim about unitarity, reflection positivity,
  Källén--Lehmann representations, or non-Gaussian fractional fields is made.
  In particular the report does not settle the general positive-metric/Krein
  boundary problem (Open problem 8 of `results/fractional_qft_string_findings.tex`
  or Open item 4 of `results/relativistic_mechanics_findings.tex`); it gives an
  exact finite-dimensional instance for the fractional-derivative boundary
  functional.
* **Verification is corroborative.**  `verify.py` checks exact algebraic
  identities and symbolic/numerical inertias; it is not a substitute for the
  analytic proofs.

---

## 9. Deterministic verification summary

`verify.py` runs deterministic symbolic (SymPy) and high-precision (mpmath)
checks:
1. the Beta identity (3.1)--(3.3) symbolically, at half-integer rational orders, and at high-precision sample orders;
2. exact symbolic verification of the Gauss-continued-fraction coefficient
   formula (4.3)--(4.4) and of $\beta_j=a_{2j-1}a_{2j}$ (4.15);
3. exact rational/integer inertia checks of $H_n(\alpha)$ for $\alpha=1/2$,
   $3/2$ and integer $\alpha=0,\dots,5$, and high-precision checks for a range of
   rational non-integer $\alpha$ and $n\le5$ against (1.3);
4. exact determinant checks of (1.5) at 80-digit precision for $n\le6$;
5. formal-series checks that the $S$/$J$-fraction with coefficients (4.4)
   reproduces $\mu_k=k!/(1-\alpha)_k$ for $k\le8$ at several rational
   $\alpha$;
6. checks of the positive Beta representation (6.1) and of the finite-part
   Gamma identity (2.7);
7. checks of the jet-form formula (5.2) and the rank/nullity statements at
   integer orders.

The saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`.

---

## References (classical tools; full quotations in `sources.md`)

* Euler Beta and Gamma integrals; $\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)$.
* Gauss's continued fraction for ${}_2F_1(a,b;c;z)$ (classical; MathWorld / Wikipedia
  formula, quoted in (4.1)--(4.2)).
* Stieltjes--Heilermann Hankel-determinant formula for $S$-fractions (quoted
  in (4.8)).
* Jacobi/Sylvester leading-principal-minor inertia criterion.
* Riemann--Liouville fractional derivative of monomials; Hadamard finite part
  of the Beta integral.
