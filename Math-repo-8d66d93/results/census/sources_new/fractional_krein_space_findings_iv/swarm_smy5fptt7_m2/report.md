# A finite-size Weyl law in every dimension $D\ge2$ for bandlimited Toeplitz compressions, with an exact boundary-layer family

**Member:** `m2` — **swarm:** `smy5fptt7` — **direction:** `d4`.

**Status.** Complete, self-contained proof of Theorem 1 below (the
$D$-dimensional bandlimited finite-size Weyl law), its sharp-order Theorem 2,
its separable-symbol and endpoint clauses, and its Fourier–Galerkin
corollary. The deterministic script `verify.py` (saved output
`verify_output.txt`, ending in `ALL CHECKS PASSED`) corroborates the
statements symbolically and numerically. No literature-priority claim is
made. Archived inputs, classical tools and new material are separated in
`sources.md`.

---

## 1. Setting and statement of results

Let $D\ge1$ and let $\mathbb T^D=(\mathbb R/2\pi\mathbb Z)^D$. For
$w\in L^1(\mathbb T^D)$ use the Fourier coefficients
$$
\widehat w(k):=\frac1{(2\pi)^D}\int_{[0,2\pi]^D}w(\theta)e^{-ik\cdot\theta}\,d\theta,
\qquad k=(k_1,\dots,k_D)\in\mathbb Z^D,
\tag{1.1}
$$
and write $\theta=(\theta_1,\dots,\theta_D)$, $d\theta=d\theta_1\cdots d\theta_D$.

Let $d\ge0$. A **real trigonometric polynomial of coordinate degree at most
$d$** is a real-valued function of the form
$$
w(\theta)=\sum_{\substack{k\in\mathbb Z^D\\ |k_i|\le d\ (1\le i\le D)}}
\widehat w(k)e^{ik\cdot\theta},
\qquad \overline{\widehat w(k)}=\widehat w(-k).
\tag{1.2}
$$
For $N\ge1$ define the $N^D\times N^D$ Hermitian Toeplitz matrix $T_N(w)$,
indexed by $j=(j_1,\dots,j_D)\in\{0,\dots,N-1\}^D$, by
$$
\bigl(T_N(w)\bigr)_{j,k}:=\widehat w(j-k),\qquad j,k\in\{0,\dots,N-1\}^D .
\tag{1.3}
$$
For a Hermitian matrix $A$ denote by $n_+(A),n_-(A),n_0(A)$ the numbers of
positive, negative and zero eigenvalues counted with multiplicity. Put
$$
\mu_\pm(w):=\frac1{(2\pi)^D}\bigl|\{\theta\in[0,2\pi]^D:\pm w(\theta)>0\}\bigr|,
\qquad
\mu_0(w):=\frac1{(2\pi)^D}\bigl|\{\theta\in[0,2\pi]^D:w(\theta)=0\}\bigr| .
\tag{1.4}
$$

### Theorem 1 ($D$-dimensional finite-size Weyl law)

Let $D\ge2$, $d\ge1$, and let $w\not\equiv0$ be a real trigonometric
polynomial of coordinate degree at most $d$. For $N\ge1$ put
$$
M:=N+d,\qquad c_D(N,d):=M^D-N^D .
\tag{1.5}
$$
Then
$$
\boxed{\;
\bigl|n_\pm\bigl(T_N(w)\bigr)-N^D\mu_\pm(w)\bigr|
 \le c_D(N,d)\bigl(1+\mu_\pm(w)\bigr)+(2D-1)d\,M^{D-1}
 \le 2c_D(N,d)+(2D-1)d\,M^{D-1}
\;}
\tag{1.6}
$$
and $\mu_0(w)=0$, with the zero-eigenvalue estimate
$$
\boxed{\;
\bigl|n_0\bigl(T_N(w)\bigr)-N^D\mu_0(w)\bigr|
 \le 3c_D(N,d)+2(2D-1)d\,M^{D-1}
\;}
\tag{1.7}
$$
(so $n_0(T_N(w))\le 3c_D(N,d)+2(2D-1)dM^{D-1}$). Moreover
$c_D\le DdM^{D-1}$, hence in particular
$$
\bigl|n_\pm(T_N(w))-N^D\mu_\pm(w)\bigr|\le (4D-1)d\,(N+d)^{D-1},
\tag{1.8}
$$
$$
n_0(T_N(w))\le (7D-2)d\,(N+d)^{D-1}.
\tag{1.9}
$$
In particular,
$$
\frac{n_\pm(T_N(w))}{N^D}\longrightarrow \mu_\pm(w)
\qquad(N\to\infty)
\tag{1.10}
$$
for every fixed bandlimited real symbol $w$.

For $D=3$ the exact polynomial forms of the displayed bounds are
$$
\bigl|n_\pm(T_N(w))-N^3\mu_\pm(w)\bigr|
 \le 11dN^2+16d^2N+7d^3,
\qquad
n_0(T_N(w))\le 19dN^2+29d^2N+13d^3 .
\tag{1.11}
$$
For $D=2$ the first bound of (1.6) gives the archived
$7dN+5d^2$ of [KIII-m6], and (1.7) gives the slightly sharper
$12dN+9d^2$ instead of $14dN+10d^2$. The cases $d=0$, $w\equiv0$, and
sign-definite symbols are settled exactly in Proposition 3 below.

### Theorem 2 (saturation of the $N^{D-1}$ boundary layer)

Let $D\ge2$, $d\ge1$ and $m\ge0$, and put $N:=d(2m+1)$.

(i) For the single-coordinate symbol $w_d^{(1)}(\theta)=\cos(d\theta_1)$,
$$
n_\pm\bigl(T_N(w_d^{(1)})\bigr)=\frac{N^{D-1}(N-d)}2,\qquad
n_0\bigl(T_N(w_d^{(1)})\bigr)=dN^{D-1},
\tag{1.12}
$$
so that, since $\mu_\pm(w_d^{(1)})=\frac12$,
$$
\bigl|n_\pm(T_N(w_d^{(1)}))-N^D/2\bigr|=\frac{dN^{D-1}}2,
\qquad
\bigl|n_0(T_N(w_d^{(1)}))\bigr|=dN^{D-1}.
\tag{1.13}
$$

(ii) For the product symbol
$w_d^{(D)}(\theta):=\prod_{i=1}^D\cos(d\theta_i)$ one has
$\mu_\pm(w_d^{(D)})=\frac12$, $\mu_0=0$, and
$$
n_\pm\bigl(T_N(w_d^{(D)})\bigr)=\frac{(N-d)^D}{2},\qquad
n_0\bigl(T_N(w_d^{(D)})\bigr)=N^D-(N-d)^D .
\tag{1.14}
$$
Consequently
$$
\bigl|n_\pm(T_N(w_d^{(D)}))-N^D\mu_\pm(w_d^{(D)})\bigr|
 =\frac{N^D-(N-d)^D}{2}
 =\frac D2\,dN^{D-1}-\frac{D(D-1)}4\,d^2N^{D-2}+\cdots+\frac{(-1)^{D+1}}2d^D,
\tag{1.15}
$$
$$
\bigl|n_0(T_N(w_d^{(D)}))\bigr|
 =N^D-(N-d)^D
 =DdN^{D-1}-\binom D2d^2N^{D-2}+\cdots+(-1)^{D+1}d^D .
\tag{1.16}
$$
Hence the error in (1.6) is $\Theta_d(N^{D-1})$: no uniform bound
$o(dN^{D-1})$ is possible. Any universal constant $C$ in a bound of the
form
$$
\bigl|n_\pm(T_N(w))-N^D\mu_\pm(w)\bigr|\le C\,dN^{D-1}+O_d(N^{D-2})
\tag{1.17}
$$
has to satisfy $C\ge D/2$; any universal constant $C_0$ in
$|n_0(T_N(w))|\le C_0\,dN^{D-1}+O_d(N^{D-2})$ has to satisfy $C_0\ge D$.
(For $D=2$, the product family improves the archived lower bound $\tfrac12$
on $C$ to $1$ and the bound $1$ on $C_0$ to $2$.)

### Proposition 2 (separable symbols: exact inertia)

Let $D\ge2$ and $w(\theta)=\prod_{i=1}^D w_i(\theta_i)$ with nonzero real
trigonometric polynomials $w_i$ on $\mathbb T$. Then
$$
T_N(w)=\bigotimes_{i=1}^D T_N(w_i)
\tag{1.18}
$$
in the lexicographic ordering of $\{0,\dots,N-1\}^D$. Writing
$a_i=n_+(T_N(w_i))$, $b_i=n_-(T_N(w_i))$, $c_i=n_0(T_N(w_i))$ and
$\sigma_i:=\mu_+(w_i)-\mu_-(w_i)$, one has
$$
n_\pm(T_N(w))=\frac12\left(\prod_{i=1}^D(a_i+b_i)\pm\prod_{i=1}^D(a_i-b_i)\right),
\qquad
n_0(T_N(w))=N^D-\prod_{i=1}^D(a_i+b_i),
\tag{1.19}
$$
and
$$
\mu_\pm(w)=\frac12\left(1\pm\prod_{i=1}^D\sigma_i\right),\qquad \mu_0(w)=0.
\tag{1.20}
$$

### Proposition 3 (exact endpoint cases)

Let $D\ge2$, $N\ge1$, and let $w$ be a real trigonometric polynomial of
coordinate degree at most $d$.

(a) If $w\equiv0$, then $T_N(w)=0$, $n_0(T_N(w))=N^D$ and
$n_\pm(T_N(w))=0$; if $d=0$ and $w\equiv c\ne0$, then
$T_N(w)=cI_{N^D}$ and $n_+(T_N)=N^D$ if $c>0$ (respectively $n_-(T_N)=N^D$
if $c<0$). In all these cases the corresponding sides of (1.6)–(1.7) are
exactly zero.

(b) If $w\ge0$ and $w\not\equiv0$, then $T_N(w)$ is positive definite for
every $N$: $n_+(T_N(w))=N^D$, $n_-(T_N(w))=n_0(T_N(w))=0$, and
$\mu_+=1$, $\mu_-=\mu_0=0$. Likewise, if $w\le0$ and $w\not\equiv0$, then
$T_N(w)$ is negative definite. This includes tangential zeros such as
$w(\theta)=\cos\theta_1+1$.

### Corollary 1 (Fourier–Galerkin fractional pencil in dimension $D$)

Let $D\ge2$, $s>0$, $m>0$, and on $L^2(\mathbb T^D)$ put
$$
e_k(\theta):=\frac{e^{ik\cdot\theta}}{(2\pi)^{D/2}}\quad(k\in\mathbb Z^D),
\qquad
A_s e_k:=\Bigl(\bigl(k_1^2+\cdots+k_D^2\bigr)^s+m^2\Bigr)e_k .
\tag{1.21}
$$
For $N\ge0$ let $V_N:=\operatorname{span}\{e_k:|k_i|\le N\ (1\le i\le D)\}$,
let $P_N$ be the orthogonal projection onto $V_N$, and for a real symbol $w$
as in (1.2) put $W_{w,N}:=P_NM_wP_N$. Then, with $n:=2N+1$,
$$
\bigl|n_\pm(W_{w,N})-n^D\mu_\pm(w)\bigr|
 \le 2c_D(n,d)+(2D-1)d\,(n+d)^{D-1},
\tag{1.22}
$$
$$
\bigl|n_0(W_{w,N})-n^D\mu_0(w)\bigr|
 \le 3c_D(n,d)+2(2D-1)d\,(n+d)^{D-1},
\qquad c_D(n,d):=(n+d)^D-n^D .
\tag{1.23}
$$
In particular $n_\pm(W_{w,N})/n^D\to\mu_\pm(w)$, uniformly in $s>0$ and
$m>0$. Moreover $n_-(W_{w,N})$ (respectively $n_+(W_{w,N})$) equals the
number of negative (respectively positive) finite generalized eigenvalues,
counted with multiplicity, of the truncated fractional pencil
$$
A_{s,N}u=\lambda\,W_{w,N}u,\qquad 0\ne u\in V_N,
\qquad A_{s,N}:=P_NA_sP_N .
\tag{1.24}
$$

---

## 2. Proofs

The one-dimensional sign-arc, grid-discrepancy and interlacing tools are
quoted from the archived one-dimensional report [KII-m8]; for completeness
their short proofs are recalled in §2.1. Everything in §§2.2–2.4 is new.

### 2.1 Recalled one-dimensional lemmas and elementary tools

**Lemma A (sign arcs, [KII-m8, Lemma 1]).**
*Let $d\ge1$ and let $g\not\equiv0$ be a real trigonometric polynomial on
$\mathbb T$ of degree at most $d$. Then $\{\theta:g(\theta)>0\}$ and
$\{\theta:g(\theta)<0\}$ are each finite unions of pairwise disjoint open
arcs, and the numbers $r_\pm(g)$ of these arcs satisfy $r_\pm(g)\le d$
(a full circle counts as one arc).*

**Proof.** Put $z=e^{i\theta}$; then $z^dg(\theta)$ is a polynomial in $z$
of degree at most $2d$, so $g$ has at most $2d$ zeros on $\mathbb T$
counted with multiplicity. Let $s$ be the number of sign-changing zeros and
$t_\pm$ the numbers of tangential zeros where $g$ is respectively
non-negative or non-positive nearby. Sign-changing zeros have multiplicity
at least $1$, tangential zeros at least $2$, and all zeros are of one of
these types because $g$ is real analytic when lifted to $\mathbb R$.
Hence $s+2t_-+2t_+\le2d$. If $s>0$, then $r_-(g)=s/2+t_-\le d$; if $s=0$
and $g$ is negative somewhere, then either $g<0$ everywhere ($r_-=1\le d$)
or $t_-\ge1$ and $r_-=t_-\le d$. The argument for $r_+$ is identical.
$\square$

**Lemma B (one-dimensional grid discrepancy, [KII-m8, Lemma 2]).**
*Let $\Theta_M=\{2\pi q/M:q=0,\dots,M-1\}\subset\mathbb T$. If
$E\subset\mathbb T$ is a union of $r$ pairwise disjoint open arcs, then
$$
\left|\#\bigl(\Theta_M\cap E\bigr)-M\frac{|E|}{2\pi}\right|\le r .
\tag{2.1}
$$
(The same holds with the right-hand side zero for $r=0$.)*

**Proof.** For one open arc $I$ of length $\ell<2\pi$ lift it to an interval
$(a,a+\ell)\subset\mathbb R$. The count $\#(\Theta_M\cap I)$ equals the
number of integers in an interval of length $M\ell/(2\pi)$ modulo $M$;
since $\ell<2\pi$ one may choose the lift between consecutive grid points,
so this number of integers differs from $M\ell/(2\pi)$ by at most $1$.
For a full circle the difference is $0$. Summing over the $r$ disjoint
arcs gives (2.1). $\square$

**Lemma C (Cauchy interlacing, [KII-m8, Lemma 4], arbitrary principal
submatrix).**
*Let $A$ be an $M\times M$ Hermitian matrix with eigenvalues
$\lambda_1\le\dots\le\lambda_M$, let $I\subset\{1,\dots,M\}$ have size
$n$, and let $B=A_{II}$ be the corresponding principal $n\times n$
submatrix with eigenvalues $\mu_1\le\dots\le\mu_n$. Put $c:=M-n$. Then
$$
\lambda_j(A)\le\mu_j(B)\le\lambda_{j+c}(A),\qquad j=1,\dots,n .
\tag{2.2}
$$
Consequently $|n_\pm(B)-n_\pm(A)|\le c$ and $|n_0(B)-n_0(A)|\le c$.*

**Proof.** The Rayleigh quotient of $B$ equals that of $A$ on the coordinate
subspace $E_I=\{x\in\mathbb C^M:x_i=0\text{ for }i\notin I\}$. The
Courant–Fischer min–max formula for $B$ over subspaces of $E_I$, compared
with the min–max formula for $A$ over all subspaces of $\mathbb C^M$, gives
the left inequality; the max–min form, using subspaces of dimension
$n-j+1$ inside $E_I$ and the $(j+c)$-th eigenvalue of $A$, gives the right
one. For the inertia consequences: if $\mu_j(B)<0$ then
$\lambda_j(A)\le\mu_j(B)<0$, so $n_-(B)\le n_-(A)$; if
$\lambda_{j+c}(A)<0$ then $\mu_j(B)\le\lambda_{j+c}(A)<0$, and as $j$ runs
over $\{1,\dots,n\}$ there are $\max\{0,n_-(A)-c\}$ such indices, so
$n_-(B)\ge n_-(A)-c$. Thus $|n_-(B)-n_-(A)|\le c$; applying the same to
$-A$ gives the positive index. Finally
$n_0(B)-n_0(A)=-c+\bigl(n_+(A)-n_+(B)\bigr)+\bigl(n_-(A)-n_-(B)\bigr)$,
a sum of three terms each in $[-c,c]$ whose total lies in $[-c,c]$, so
$|n_0(B)-n_0(A)|\le c$. $\square$

**Lemma D (quadrature for bounded cyclic variation).**
*Let $f:\mathbb T\to\mathbb R$ have finite cyclic total variation
$\operatorname{Var}_{\mathbb T}(f):=\sup\sum_i|f(s_{i+1})-f(s_i)|$, the
supremum over cyclic partitions $s_0<s_1<\dots<s_{m}=s_0+2\pi$. Then for
every $M\ge1$
$$
\left|\frac1M\sum_{q=0}^{M-1}f\!\left(\frac{2\pi q}{M}\right)
-\frac1{2\pi}\int_0^{2\pi}f(s)\,ds\right|
\le \frac{\operatorname{Var}_{\mathbb T}(f)}{M}.
\tag{2.3}
$$

**Proof.** On each interval
$I_q=[2\pi q/M,2\pi(q+1)/M]$ (with the last endpoint interpreted
cyclically, using $f(0)=f(2\pi)$) one has
$\bigl|\int_{I_q}(f(s)-f(2\pi q/M))\,ds\bigr|
\le |I_q|\,\operatorname{osc}_{I_q}(f)$, where
$\operatorname{osc}_{I_q}(f)=\sup_{I_q}f-\inf_{I_q}f$. The intervals
form a cyclic partition, so
$\sum_q\operatorname{osc}_{I_q}(f)\le\operatorname{Var}_{\mathbb T}(f)$.
Summing gives
$\bigl|\int_0^{2\pi}f-\frac{2\pi}{M}\sum_qf(2\pi q/M)\bigr|
\le\frac{2\pi}{M}\operatorname{Var}_{\mathbb T}(f)$, which is (2.3).
$\square$

**Lemma E (zero set of a nonzero trigonometric polynomial).**
*If $w$ is a nonzero trigonometric polynomial on $\mathbb T^D$, then
$\mu_0(w)=0$.*

**Proof.** By induction on $D$. For $D=1$, a nonzero trigonometric
polynomial has at most $2d$ zeros, a finite set. For $D>1$, write
$w=\sum_{k=-d}^d a_k(\theta_1,\dots,\theta_{D-1})e^{ik\theta_D}$ and
choose $k$ with $a_k\not\equiv0$. By the induction hypothesis
$Z=\{(\theta_1,\dots,\theta_{D-1}):a_k=0\}$ has $(D-1)$-dimensional
measure zero. For $\theta' \notin Z$ the slice
$\theta_D\mapsto w(\theta',\theta_D)$ is a nonzero trigonometric
polynomial, hence its zero set in $\mathbb T$ is finite and of measure
zero. Fubini's theorem yields that the zero set of $w$ in $\mathbb T^D$
has measure zero. $\square$

### 2.2 The new $D$-dimensional grid discrepancy estimate

For a grid size $M\ge1$ put
$$
\Theta_M^D:=\left\{\left(\frac{2\pi q_1}{M},\dots,\frac{2\pi q_D}{M}\right):
q_1,\dots,q_D\in\{0,\dots,M-1\}\right\}.
\tag{2.4}
$$

**Lemma 1 ($D$-dimensional grid discrepancy).**
*Let $D\ge1$, $d\ge1$, and let $w\not\equiv0$ be a real trigonometric
polynomial on $\mathbb T^D$ of coordinate degree at most $d$. Then for
every $M\ge1$ and each sign $\pm$,
$$
\left|\#\bigl(\Theta_M^D\cap\{\pm w>0\}\bigr)-M^D\mu_\pm(w)\right|
\le (2D-1)d\,M^{D-1}.
\tag{2.5}
$$
(For $D=1$ this is (2.1) with $r_\pm\le d$; for $D=2$ it is the archived
$3dM$ estimate of [KIII-m6, Lemma 1].)*

**Proof.** Induction on $D$. The case $D=1$ is Lemma A and Lemma B:
$E_\pm=\{\pm w>0\}$ is a union of $r_\pm\le d$ open arcs, and
$\#(\Theta_M\cap E_\pm)-M\mu_\pm(w)$ has absolute value at most
$r_\pm\le d=(2\cdot1-1)dM^0$.

Assume $D\ge2$ and the assertion holds in dimension $D-1$. For
$\theta_1\in\mathbb T$ define the slice
$w_{\theta_1}(\theta_2,\dots,\theta_D):=w(\theta_1,\theta_2,\dots,\theta_D)$,
the set
$$
E_\pm(\theta_1):=\{(\theta_2,\dots,\theta_D)\in\mathbb T^{D-1}:
\pm w(\theta_1,\theta_2,\dots,\theta_D)>0\},
$$
and its $(D-1)$-dimensional measure
$L_\pm(\theta_1):=|E_\pm(\theta_1)|$. If $w_{\theta_1}\equiv0$ then
$E_\pm(\theta_1)=\varnothing$ and $L_\pm(\theta_1)=0$. Otherwise the slice
is a nonzero real trigonometric polynomial on $\mathbb T^{D-1}$ of
coordinate degree at most $d$, so the induction hypothesis applied on the
grid $\Theta_M^{D-1}$ gives
$$
\left|
\#\bigl(\Theta_M^{D-1}\cap E_\pm(\theta_1)\bigr)
-\frac{M^{D-1}}{(2\pi)^{D-1}}L_\pm(\theta_1)
\right|
\le (2D-3)d\,M^{D-2}.
\tag{2.6}
$$
The same bound is trivially true when $w_{\theta_1}\equiv0$. Summing (2.6)
over the $M$ grid values $\theta_1=2\pi q/M$ yields
$$
\left|
\#\bigl(\Theta_M^D\cap\{\pm w>0\}\bigr)
-\frac{M^{D-1}}{(2\pi)^{D-1}}\sum_{q=0}^{M-1}L_\pm\!\left(\frac{2\pi q}{M}\right)
\right|
\le (2D-3)d\,M^{D-1}.
\tag{2.7}
$$

It remains to compare the Riemann sum of $L_\pm$ with its integral. We
claim that $L_\pm$ has bounded cyclic variation and
$$
\operatorname{Var}_{\mathbb T}(L_\pm)\le 2d\,(2\pi)^{D-1}.
\tag{2.8}
$$
Indeed, for any cyclic partition $s_0<s_1<\dots<s_m=s_0+2\pi$ of
$\mathbb T$,
$$
\begin{aligned}
\sum_{i=0}^{m-1}\bigl|L_\pm(s_{i+1})-L_\pm(s_i)\bigr|
&\le \int_{\mathbb T^{D-1}}\sum_{i=0}^{m-1}
 \bigl|\mathbf 1_{\{\pm w(s_{i+1},t)>0\}}-\mathbf 1_{\{\pm w(s_i,t)>0\}}\bigr|\,dt ,
\end{aligned}
\tag{2.9}
$$
where $t=(\theta_2,\dots,\theta_D)$. For each fixed $t$, the function
$s\mapsto w(s,t)$ is a trigonometric polynomial in $s$ of degree at most
$d$. If it is identically zero its indicator is zero and has variation
$0$; otherwise, by Lemma A, the set $\{s:\pm w(s,t)>0\}$ is a union of
$r\le d$ open arcs (with the full-circle case giving variation $0$), so
the indicator function on the circle has total variation at most $2r\le 2d$.
Integrating over $t\in\mathbb T^{D-1}$ gives
$\operatorname{Var}(L_\pm)\le 2d\,(2\pi)^{D-1}$, proving (2.8).

By Lemma D applied to $f=L_\pm$ on the uniform grid,
$$
\left|
\frac1M\sum_{q=0}^{M-1}L_\pm\!\left(\frac{2\pi q}{M}\right)
-\frac1{2\pi}\int_0^{2\pi}L_\pm(s)\,ds
\right|
\le \frac{2d(2\pi)^{D-1}}{M}.
\tag{2.10}
$$
Since $\int_0^{2\pi}L_\pm(s)\,ds=|E_\pm|=(2\pi)^D\mu_\pm(w)$,
multiplying (2.10) by $M^{D-1}/(2\pi)^{D-1}$ and then by $M$ gives
$$
\left|
\frac{M^{D-1}}{(2\pi)^{D-1}}\sum_{q=0}^{M-1}L_\pm\!\left(\frac{2\pi q}{M}\right)
-M^D\mu_\pm(w)
\right|
\le 2d\,M^{D-1}.
\tag{2.11}
$$
Combining (2.7) and (2.11) yields (2.5). $\square$

### 2.3 The $D$-dimensional circulant embedding

For $m\in(\mathbb Z/M\mathbb Z)^D$ define
$$
c^{(M)}_m:=\frac1{M^D}\sum_{q\in(\mathbb Z/M\mathbb Z)^D}
w\!\left(\frac{2\pi q_1}{M},\dots,\frac{2\pi q_D}{M}\right)
e^{-2\pi i\,q\cdot m/M},
\tag{2.12}
$$
and let $C_M$ be the $M^D\times M^D$ matrix indexed by
$r,s\in\{0,\dots,M-1\}^D$,
$$
(C_M)_{r,s}:=c^{(M)}_{r-s},
\tag{2.13}
$$
with each coordinate of $r-s$ taken modulo $M$.

**Lemma 2 ($D$-dimensional circulant eigenvalues and alias formula).**
*The matrix $C_M$ is Hermitian, its eigenvalues counted with multiplicity
are exactly the samples $w(2\pi q_1/M,\dots,2\pi q_D/M)$,
$q\in\{0,\dots,M-1\}^D$, and*
$$
c^{(M)}_m=\sum_{\substack{\ell\in\mathbb Z^D\\
 \ell\equiv m\pmod{M}\ \text{coordinatewise}}}\widehat w(\ell).
\tag{2.14}
$$

**Proof.** Since $w$ is real, $c^{(M)}_{-m}=\overline{c^{(M)}_m}$, hence
$C_M$ is Hermitian. For $q\in(\mathbb Z/M\mathbb Z)^D$ let
$v^{(q)}_r:=e^{-2\pi i q\cdot r/M}$. Then
$$
\begin{aligned}
(C_Mv^{(q)})_r
&=\sum_{s\in(\mathbb Z/M\mathbb Z)^D}c^{(M)}_{r-s}e^{-2\pi i q\cdot s/M}
 =e^{-2\pi i q\cdot r/M}\sum_{m\in(\mathbb Z/M\mathbb Z)^D}
   c^{(M)}_m e^{2\pi i q\cdot m/M}\\
&=e^{-2\pi i q\cdot r/M}\,
 w\!\left(\frac{2\pi q_1}{M},\dots,\frac{2\pi q_D}{M}\right).
\end{aligned}
\tag{2.15}
$$
The $M^D$ vectors $v^{(q)}$ form an orthogonal basis of
$\mathbb C^{M^D}$ (character orthogonality on the finite abelian group
$(\mathbb Z/M\mathbb Z)^D$), so the eigenvalues are the stated samples.
Inserting (1.2) into (2.12) and summing over $q$ gives
$$
\frac1{M^D}\sum_{q}e^{2\pi i q\cdot(\ell-m)/M}
=\mathbf 1_{\{\ell\equiv m\pmod{M}\ \text{coordinatewise}\}},
$$
which is (2.14). $\square$

**Lemma 3 (principal compression identity).**
*Let $M\ge N+d$ and let $I=\{0,\dots,N-1\}^D\subset\{0,\dots,M-1\}^D$.
Then the principal submatrix of $C_M$ on $I$ is exactly $T_N(w)$,
i.e. $(C_M)_{r,s}=(T_N(w))_{r,s}$ for all $r,s\in I$.*

**Proof.** Let $\ell\in[-d,d]^D$ satisfy $\ell\equiv r-s\pmod M$
coordinatewise. For each coordinate $i$ we have $|r_i-s_i|\le N-1$, so
$$
|\ell_i-(r_i-s_i)|\le d+(N-1)\le M-1<M .
$$
Since the difference is divisible by $M$, it must vanish; hence
$\ell_i=r_i-s_i$ for every $i$. By (2.14),
$(C_M)_{r,s}=c^{(M)}_{r-s}=\widehat w(r-s)=(T_N(w))_{r,s}$. $\square$

### 2.4 Proof of Theorem 1

Set $M:=N+d$. Let $A:=C_M$ (size $M^D$) and $B:=T_N(w)$ (size $N^D$);
by Lemma 3, $B$ is a principal submatrix of $A$ of codimension
$c:=M^D-N^D=c_D(N,d)$. By Lemma 2, the numbers of positive, negative and
zero eigenvalues of $A$ are the counts of grid samples in
$\{\pm w>0\}$ and $\{w=0\}$. By Lemma 1,
$$
\bigl|n_\pm(A)-M^D\mu_\pm(w)\bigr|\le (2D-1)d\,M^{D-1}.
\tag{2.16}
$$
By Lemma C,
$|n_\pm(B)-n_\pm(A)|\le c$. Therefore
$$
\begin{aligned}
\bigl|n_\pm(T_N(w))-N^D\mu_\pm(w)\bigr|
&\le |n_\pm(B)-n_\pm(A)|
  +\bigl|n_\pm(A)-M^D\mu_\pm(w)\bigr|
  +\bigl|M^D\mu_\pm(w)-N^D\mu_\pm(w)\bigr|\\
&\le c+(2D-1)dM^{D-1}+c\,\mu_\pm(w)\\
&=c\bigl(1+\mu_\pm(w)\bigr)+(2D-1)dM^{D-1},
\end{aligned}
\tag{2.17}
$$
which is (1.6) since $\mu_\pm\le1$. For the zero count, use
$n_0(B)=N^D-n_+(B)-n_-(B)$ and
$\mu_0=1-\mu_+-\mu_-$ (valid since the sets $\{w>0\},\{w<0\},\{w=0\}$
partition $\mathbb T^D$ up to boundaries; in fact $\mu_0=0$ by Lemma E):
$$
\begin{aligned}
\bigl|n_0(B)-N^D\mu_0\bigr|
&=\bigl|-(n_+(B)-N^D\mu_+)-(n_-(B)-N^D\mu_-)\bigr|\\
&\le \bigl|n_+(B)-N^D\mu_+\bigr|+\bigl|n_-(B)-N^D\mu_-\bigr|\\
&\le c(3-\mu_0)+2(2D-1)dM^{D-1}
\le 3c+2(2D-1)dM^{D-1},
\end{aligned}
\tag{2.18}
$$
proving (1.7). The mean-value inequality
$c=M^D-N^D=\int_N^{N+d}Dt^{D-1}\,dt\le DdM^{D-1}$ gives (1.8)–(1.9).
The explicit $D=3$ forms follow by expanding
$c=(N+d)^3-N^3=3dN^2+3d^2N+d^3$ and $M^2=N^2+2Nd+d^2$:
$2c+5dM^2=11dN^2+16d^2N+7d^3$ and
$3c+10dM^2=19dN^2+29d^2N+13d^3$. The $D=2$ statements follow similarly.
The limit (1.10) is immediate from (1.8). $\square$

### 2.5 Proof of Proposition 2 (separable symbols)

For $w(\theta)=\prod_{i=1}^Dw_i(\theta_i)$ one has
$\widehat w(k)=\prod_{i=1}^D\widehat w_i(k_i)$ (product of the
one-dimensional Fourier coefficients), hence
$$
(T_N(w))_{j,k}=\prod_{i=1}^D\widehat w_i(j_i-k_i)
=\prod_{i=1}^D(T_N(w_i))_{j_i,k_i}
=\bigl(\bigotimes_{i=1}^DT_N(w_i)\bigr)_{j,k},
$$
which is (1.18). The eigenvalues of a tensor product of Hermitian matrices
are all products of eigenvalues one taken from each factor. A product is
positive precisely when all factors are nonzero and the number of negative
factors is even, and negative when all are nonzero and that number is odd.
Writing $a_i,b_i,c_i$ for the positive, negative and zero counts of the
$i$-th factor, the number of nonzero products is
$$P:=\prod_i(a_i+b_i),$$
while the difference between the numbers of products with an even and with
an odd number of negative factors is
$$Q:=\prod_i(a_i-b_i).$$
Thus $n_+=(P+Q)/2$, $n_-=(P-Q)/2$ and $n_0=N^D-P$, which is (1.19).
For the measure, outside the union of the measure-zero zero sets of the
$w_i$ one has $\mathbf 1_{\{w>0\}}=\frac12\bigl(1+\prod_i\operatorname{sgn}w_i\bigr)$
pointwise, and integrating over the product torus gives
$$
\mu_+=\frac12\left(1+\prod_i\int_{\mathbb T}\operatorname{sgn}w_i\right)
=\frac12\left(1+\prod_i\sigma_i\right),
$$
with the sign replaced by minus for $\mu_-$; this is (1.20) and gives
$\mu_0=0$. $\square$

### 2.6 Proof of Theorem 2 and the path-eigenvalue lemma

We first record the one-dimensional inertia of $T_N(\cos d\theta)$ in the
special dimensions $N=d(2m+1)$.

**Lemma 4.** *Let $d\ge1$, $m\ge0$ and $N=d(2m+1)$. Then*
$$
T_N(\cos d\theta)\text{ has }n_\pm=dm=\frac{N-d}{2},\quad n_0=d.
\tag{2.19}
$$

**Proof.** The matrix $T_N(\cos d\theta)$ has entries $\frac12$ at
$|j-k|=d$ and $0$ otherwise. Hence it is the adjacency matrix, multiplied
by $\frac12$, of the graph on $\{0,\dots,N-1\}$ joining $j$ and $j+d$.
This graph is the disjoint union over the $d$ residue classes modulo $d$;
since $N=d(2m+1)$, each class has exactly $2m+1$ vertices and induces a
path $P_{2m+1}$. The eigenvalues of the adjacency matrix of the path
$P_L$ are $2\cos(\pi r/(L+1))$, $r=1,\dots,L$ (classical; verified
symbolically in `verify.py`). For $L=2m+1$, the matrix
$\frac12\operatorname{Adj}(P_{2m+1})$ has eigenvalues
$\cos(\pi r/(2m+2))$, $r=1,\dots,2m+1$. These are positive for
$1\le r\le m$, zero for $r=m+1$, and negative for $m+2\le r\le 2m+1$.
Thus each of the $d$ paths contributes $m$ positive, $m$ negative and one
zero eigenvalue, giving (2.19). $\square$

Now prove Theorem 2.

(i) Since $w_d^{(1)}(\theta)=\cos(d\theta_1)$ is independent of
$\theta_2,\dots,\theta_D$, its Toeplitz matrix is
$T_N(w_d^{(1)})=I_{N^{D-1}}\otimes T_N(\cos d\theta_1)$ in the
lexicographic ordering (this is the special case $w_i=1$ for $i\ge2$ of
(1.18)). Hence every eigenvalue of the one-dimensional matrix is repeated
$N^{D-1}$ times, and Lemma 4 gives
$$
n_\pm=\frac{N^{D-1}(N-d)}2,\qquad n_0=dN^{D-1}.
$$
Since $\cos(d\theta_1)>0$ on a half-circle, $\mu_\pm=\frac12$, and
(1.13) follows.

(ii) Let $w_d^{(D)}=\prod_{i=1}^D\cos(d\theta_i)$. Each factor has
$\mu_+=\mu_-=\frac12$, so $\sigma_i=0$ and (1.20) gives
$\mu_\pm(w_d^{(D)})=\frac12$, $\mu_0=0$. By Proposition 2 and Lemma 4,
for $N=d(2m+1)$ each factor has $a_i=b_i=(N-d)/2$ and
$a_i+b_i=N-d$, $a_i-b_i=0$; hence
$$
n_\pm(T_N(w_d^{(D)}))=\frac12\prod_{i=1}^D(N-d)=\frac{(N-d)^D}{2},
\qquad
n_0=N^D-(N-d)^D.
$$
The binomial expansion
$$
\frac{N^D-(N-d)^D}{2}
=\frac12\sum_{j=1}^D(-1)^{j+1}\binom Dj d^jN^{D-j}
=\frac D2dN^{D-1}-\frac{D(D-1)}4d^2N^{D-2}+\cdots
$$
gives (1.15); the expansion of $N^D-(N-d)^D$ gives (1.16).
Since $N=d(2m+1)\to\infty$ as $m\to\infty$,
$[N^D-(N-d)^D]/(dN^{D-1})\to D$. Thus (1.15)/(dN^{D-1}) tends to
$D/2$ and (1.16)/(dN^{D-1}) tends to $D$. In particular the error in
(1.6) is not $o(dN^{D-1})$ uniformly, and any bound of the form (1.17)
needs $C\ge D/2$; the analogous zero-count constant needs $C_0\ge D$.
This proves Theorem 2. $\square$

### 2.7 Proof of Proposition 3 and Corollary 1

**Proposition 3.** Part (a) is immediate from the definition (1.3):
if $w\equiv0$ all entries vanish; if $w\equiv c$ only $\widehat w(0)=c$
survives, so $T_N(w)=cI$. For (b), assume $w\ge0$ and $w\not\equiv0$.
For any coefficient vector $c=(c_j)_{j\in\{0,\dots,N-1\}^D}\in\mathbb C^{N^D}$
put $p_c(\theta):=\sum_{j\in\{0,\dots,N-1\}^D}c_j e^{ij\cdot\theta}$.
Then, using (1.1) and (1.3),
$$
\begin{aligned}
c^*T_N(w)c
&=\sum_{j,k}\overline{c_j}c_k\widehat w(j-k)\\
&=\frac1{(2\pi)^D}\int_{[0,2\pi]^D}
 \left(\sum_{j}\overline{c_j}e^{-ij\cdot\theta}\right)
 \left(\sum_{k}c_ke^{ik\cdot\theta}\right)w(\theta)\,d\theta\\
&=\frac1{(2\pi)^D}\int_{[0,2\pi]^D}|p_c(\theta)|^2w(\theta)\,d\theta\ge0 .
\end{aligned}
\tag{2.20}
$$
If $c\ne0$, then $p_c$ is a nonzero trigonometric polynomial; by Lemma E
its zero set has measure zero. Since $w\ge0$ and $w\not\equiv0$, the
nonnegative function $|p_c|^2w$ is not identically zero (the intersection
of the full-measure set $\{w>0\}$ with the full-measure complement of
$\{p_c=0\}$ is nonempty, indeed of full measure), so the integral in
(2.20) is strictly positive. Thus $T_N(w)$ is positive definite. By
Lemma E applied to $w$, $\{w=0\}$ has measure zero, so $w>0$ a.e. and
$\mu_+=1,\mu_-=\mu_0=0$. The case $w\le0$ follows by applying the result
to $-w$. $\square$

**Corollary 1.** The functions $e_k=(2\pi)^{-D/2}e^{ik\cdot\theta}$ form an
orthonormal basis of $L^2(\mathbb T^D)$. For $j,k$ with
$k_i,j_i\in\{-N,\dots,N\}$,
$$
\langle e_j,M_we_k\rangle
=\frac1{(2\pi)^D}\int_{[0,2\pi]^D}e^{-ij\cdot\theta}w(\theta)e^{ik\cdot\theta}\,d\theta
=\widehat w(j-k).
\tag{2.21}
$$
Relabelling $k\mapsto k+(N,\dots,N)\in\{0,\dots,2N\}^D$ identifies
$W_{w,N}$ unitarily with $T_{2N+1}(w)$ (the difference $j-k$ is unchanged
coordinatewise), so Theorem 1 with $N$ replaced by $n=2N+1$ gives
(1.22)–(1.23). The limit statement follows from (1.10). For the pencil,
$A_{s,N}$ is positive definite because its eigenvalues
$(k_1^2+\cdots+k_D^2)^s+m^2$ are at least $m^2>0$. By Sylvester's law of
inertia, the Hermitian matrix
$B_{s,N}:=A_{s,N}^{-1/2}W_{w,N}A_{s,N}^{-1/2}$ is congruent to $W_{w,N}$,
hence has the same positive, negative and zero indices. If
$B_{s,N}y=\mu y$ with $\mu\ne0$ and $u:=A_{s,N}^{-1/2}y\ne0$, then
$W_{w,N}u=\mu A_{s,N}u$, i.e. $A_{s,N}u=\mu^{-1}W_{w,N}u$; conversely
every finite generalized eigenvalue of (1.24) with nonzero $\lambda$
arises this way with $\mu=\lambda^{-1}$, and
$\operatorname{sign}\mu=\operatorname{sign}\lambda$. Thus the numbers of
negative and positive finite generalized eigenvalues equal
$n_-(W_{w,N})$ and $n_+(W_{w,N})$. $\square$

---

## 3. Remarks, endpoint cases and relation to archived work

1. **Recovery of the archived 2D theorem and open point addressed.**
   For $D=2$, the first bound of (1.6) becomes
   $c(1+\mu_\pm)+3d(N+d)\le 7dN+5d^2$, exactly the constant of
   [KIII-m6, Theorem 1], and the zero bound (1.7) becomes
   $3c+6d(N+d)=12dN+9d^2$, slightly sharper than the archived
   $14dN+10d^2$. The archived report [KIII-m6] stated explicitly in its
   scope item 2 that no dimension $D\ge3$ theorem was proved there and that
   the slicing argument "suggests an $m$-dimensional error of order
   $O_d(N^{m-1})$, but that extension is not proved in this report."
   Theorem 1 proves this for every $D\ge2$, with explicit constants and the
   sharp-order Theorem 2. The one-dimensional predecessor [KII-m8] is the
   direct model; only its elementary Lemmas 1, 2 and 4 are recalled here.
2. **New ingredients relative to the 2D proof.** The induction in Lemma 1
   uses a new slicing/variation bound in every dimension,
   $\operatorname{Var}_{\mathbb T}(L_\pm)\le 2d(2\pi)^{D-1}$, leading to
   the general discrepancy constant $(2D-1)dM^{D-1}$. The $D$-dimensional
   circulant embedding retains the principal-compression identity for
   $M=N+d$. The separable-symbol formula (1.19) and the product family
   (1.14)–(1.16) are new; they show that the sharp boundary-layer constant
   for the leading $dN^{D-1}$ term is at least $D/2$, increasing with
   dimension, and give exact finite-size inertia formulas, not only
   inequalities.
3. **Sharpness in order, not optimal constants.** The constants
   $2D-1$, $4D-1$ and $7D-2$ are explicit but not claimed optimal. The
   lower bounds $C\ge D/2$ and $C_0\ge D$ in Theorem 2 show that no
   $o(dN^{D-1})$ error is possible and quantify a dimension-dependent lower
   bound, but do not match the upper constants.
4. **Tangential zeros and sign-definite symbols.** Proposition 3(b) shows
   that if $w\ge0$ and $w\not\equiv0$ (including tangential zeros such as
   $\cos\theta_1+1$), then the error in (1.6) is exactly $0$ and there are
   no zero eigenvalues; the estimate (1.6) remains valid but is far from
   saturated in that case. Nonnegative symbols do not contradict the
   sharpness construction, since $w_d^{(D)}$ changes sign on a set of
   positive measure.
5. **The fractional order and mass.** As in [KII-m8, KIII-m6], the
   truncation inequalities (1.22)–(1.23) are independent of $s>0$ and
   $m>0$; the fractional parameters only affect the locations of the
   generalized eigenvalues, not their inertia.

---

## 4. Scope, limitations, and what is not claimed

* **Finite truncations only.** Theorem 1 and Corollary 1 concern the
  finite Toeplitz matrices $T_N(w)$ and Fourier–Galerkin compressions
  $P_NM_wP_N$. No quantitative infinite-dimensional Weyl law with an
  explicit error term is claimed for the untruncated weighted operator
  $A_su=\lambda wu$ on $L^2(\mathbb T^D)$.
* **Bandlimited real scalar symbols.** Only real trigonometric polynomial
  symbols of fixed coordinate degree $d$ are treated. No rate in $N$ is
  claimed for general non-bandlimited smooth weights beyond the qualitative
  limits already archived. No matrix-valued/block-Toeplitz symbol is
  claimed.
* **Not optimal constants.** The upper constants in Theorem 1 are
  explicit but not claimed optimal; Theorem 2 gives only lower bounds
  $D/2$ and $D$ for the leading universal constants.
* **No physical or Krein-space realization.** The finite-section inertia
  counts are the finite-dimensional ghost counts of the archived
  indefinite-weight setup; no infinite-dimensional Krein-space realization,
  reflection positivity, continuum spectral pollution theorem, or physical
  claim is made. No literature-priority claim is made.
* **Verification versus proof.** `verify.py` checks algebraic identities,
  grid-discrepancy estimates and finite-matrix inertias deterministically;
  it corroborates but does not replace the proofs of Section 2.

---

## 5. Deterministic verification summary

`verify.py` (deterministic; NumPy eigenvalues and SymPy rational algebra;
no randomness, no network) performs:

1. exact rational checks of the $D$-dimensional alias relation (2.14),
   Hermiticity and eigenvalue property of $C_M$ for $D=3$ symbols, and the
   principal-compression identity $C_M|_I=T_N(w)$ with $M=N+d$;
2. checks of the 3D grid-discrepancy bound (2.5) with constant
   $(2D-1)d=5d$ for a deterministic suite of symbols with exact
   $\mu_\pm$ (including slices vanishing identically, product symbols,
   tangential zeros, and $\cos\theta_1+\cos\theta_2+\cos\theta_3$);
3. exact checks of the variation identity
   $\operatorname{Var}_{\mathbb T}(L_\pm)=2d(2\pi)^{D-1}$ for
   $w=\cos\theta_1$ in $D=3$ and of the constancy of $L_\pm$ on arcs;
4. direct Hermitian inertia tests of Theorem 1 (the exact polynomial
   bounds $11dN^2+16d^2N+7d^3$ and $19dN^2+29d^2N+13d^3$) for $D=3$
   symbols and $N=1,\dots,4$;
5. checks of the zero-set lemma $\mu_0(w)=0$ numerically on the test suite;
6. exact sharpness checks of (1.12)–(1.16) for $D=3$ and several $(d,m)$,
   including direct matrix inertias for $N=3$ and $N=6$, and verification
   of the product/tensor formula (1.19)–(1.20) on separable symbols;
7. the endpoint cases of Proposition 3 (tangential zeros, constants,
   zero symbol) and the Fourier–Galerkin correspondence (1.21)–(1.24),
   including generalized-eigenvalue inertia for a truncated fractional
   pencil.

The complete output is saved in `verify_output.txt`; its last line is
`ALL CHECKS PASSED`.
