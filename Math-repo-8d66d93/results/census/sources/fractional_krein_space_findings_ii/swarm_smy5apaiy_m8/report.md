# A uniform $O(d)$ finite-size Weyl law for Fourier–Galerkin compressions of bandlimited indefinite weights

**Member:** `m8` — **swarm:** `smy5apaiy` — **direction:** `d5`.

**Status.** Complete, self-contained proofs of Theorems 1–3 below, with a
deterministic verification script `verify.py` and saved output
`verify_output.txt` ending in `ALL CHECKS PASSED`. No literature-priority
claim is made. Archived inputs, classical tools and new material are separated
in `sources.md`.

---

## 1. Summary of results

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ and use the Fourier coefficients
$$
\widehat w(k):=\frac1{2\pi}\int_0^{2\pi}w(\theta)e^{-ik\theta}\,d\theta
\qquad(k\in\mathbb Z)
\tag{1.1}
$$
of a $2\pi$-periodic function $w$. For $n\ge1$ let $T_n(w)$ be the $n\times n$
Hermitian Toeplitz matrix
$$
T_n(w)_{jk}:=\widehat w(j-k),\qquad 0\le j,k\le n-1.
\tag{1.2}
$$
For a real-valued symbol $w$ put
$$
\mu_\pm(w):=\frac1{2\pi}\bigl|\{\theta\in[0,2\pi):\pm w(\theta)>0\}\bigr|,
\qquad
\mu_0(w):=\frac1{2\pi}\bigl|\{\theta\in[0,2\pi):w(\theta)=0\}\bigr|.
\tag{1.3}
$$
For a Hermitian $n\times n$ matrix $A$ let $n_+(A),n_-(A),n_0(A)$ denote the
numbers of positive, negative and zero eigenvalues of $A$, counted with
multiplicity.

### Theorem 1 (uniform $O(d)$ index bound for bandlimited real symbols)

Let $d\ge0$ and let
$$
w(\theta)=\sum_{k=-d}^{d}\widehat w(k)e^{ik\theta}
\tag{1.4}
$$
be a real trigonometric polynomial of degree at most $d$ (that is,
$\overline{\widehat w(k)}=\widehat w(-k)$). Then for every $n\ge1$,
$$
\bigl|n_-(T_n(w))-n\mu_-(w)\bigr|\le 2d,
\qquad
\bigl|n_+(T_n(w))-n\mu_+(w)\bigr|\le 2d,
\tag{1.5}
$$
and
$$
\bigl|n_0(T_n(w))-n\mu_0(w)\bigr|\le 4d.
\tag{1.6}
$$
If $d=0$, the three quantities on the left of (1.5)–(1.6) are exactly zero.
For $d\ge1$ and $w\not\equiv0$, a sharper form of the proof gives
$$
\bigl|n_\mp(T_n(w))-n\mu_\mp(w)\bigr|
 \le r_\mp(w)+d\max\{\mu_\mp(w),1-\mu_\mp(w)\}\le 2d,
\tag{1.7}
$$
where $r_\mp(w)$ is the number of connected components (arcs) of
$\{\theta\in\mathbb T:\mp w(\theta)>0\}$; one has $r_\mp(w)\le d$.

### Theorem 2 (fractional Fourier–Galerkin ghost count with explicit error)

Fix $s>0$ and $m>0$. On $L^2(\mathbb T)$ let
$$
e_n(x)=\frac{e^{inx}}{\sqrt{2\pi}}\quad(n\in\mathbb Z),\qquad
A_s:=(-\Delta)^s+m^2,\qquad
A_s e_n=a_n e_n,\quad a_n:=|n|^{2s}+m^2,
\tag{1.8}
$$
as in the archived convention quoted in `sources.md`. For $N\ge0$ let
$V_N=\operatorname{span}\{e_n:|n|\le N\}$, let $P_N$ be the orthogonal
projection onto $V_N$, and define
$$
A_{s,N}:=P_NA_sP_N,\qquad W_{w,N}:=P_NM_wP_N,
\tag{1.9}
$$
where $M_w$ is multiplication by a real trigonometric polynomial $w$ of
degree at most $d$. Put
$$
q_N^\pm(w):=n_\pm(W_{w,N}),\qquad q_N^0(w):=n_0(W_{w,N}),
\qquad n:=2N+1.
\tag{1.10}
$$
Then
$$
\bigl|q_N^\pm(w)-(2N+1)\mu_\pm(w)\bigr|\le 2d,
\qquad
\bigl|q_N^0(w)-(2N+1)\mu_0(w)\bigr|\le 4d.
\tag{1.11}
$$
Consequently
$$
\left|\frac{q_N^\pm(w)}{2N+1}-\mu_\pm(w)\right|\le\frac{2d}{2N+1}
\longrightarrow0\qquad(N\to\infty),
\tag{1.12}
$$
and, if $w\not\equiv0$, then $\mu_0(w)=0$ and $q_N^0(w)\le4d$.
Moreover $q_N^-(w)$ (respectively $q_N^+(w)$) is exactly the number of
negative (respectively positive) finite generalized eigenvalues, counted with
multiplicity, of the truncated fractional pencil
$$
A_{s,N}u=\lambda\,W_{w,N}u,\qquad 0\ne u\in V_N.
\tag{1.13}
$$
All bounds in (1.11)–(1.12) are independent of $s>0$ and $m>0$.

### Theorem 3 (sharpness in the degree)

For every integer $d\ge1$ let $w(\theta)=\cos(d\theta)$. Then, with $n=d$,
$T_d(w)=0$, $n_\pm(T_d(w))=0$, $n_0(T_d(w))=d$, while
$\mu_\pm(w)=\tfrac12$ and $\mu_0(w)=0$. Hence
$$
\bigl|n_\pm(T_d(w))-d\mu_\pm(w)\bigr|=\frac d2,
\qquad
\bigl|n_0(T_d(w))-d\mu_0(w)\bigr|=d.
\tag{1.14}
$$
Thus no bound of the form $o(d)$ can hold uniformly over all degree-$d$
symbols; the linear-in-$d$ order in Theorem 1 is sharp and any universal
constant in (1.5) must be at least $\tfrac12$. The constant $2$ in (1.5) is
not optimized.

---

## 2. Proofs

All arguments in this section are self-contained; the classical ingredients
used are Cauchy interlacing (proved in Lemma 4), elementary circulant
diagonalization (Lemma 3), and the elementary counting estimate of Lemma 2.

### 2.1 Zero sets and components of trigonometric polynomials

**Lemma 1.** Let $d\ge1$ and let $w\not\equiv0$ be a real trigonometric
polynomial of degree at most $d$. Then $\{\theta\in\mathbb T:w(\theta)<0\}$
(respectively $\{\theta:w(\theta)>0\}$) is a finite union of pairwise
disjoint open arcs, and the number $r_\mp(w)$ of these arcs satisfies
$r_\mp(w)\le d$.

**Proof.** Write $z=e^{i\theta}$; then $P(z):=z^{d}w(\theta)$ is a polynomial
in $z$ of degree at most $2d$, not identically zero. Hence $w$ has at most
$2d$ zeros on $\mathbb T$, counted with multiplicity. Let $s$ be the number
of zeros at which $w$ changes sign, and let $t_-$ (respectively $t_+$) be the
number of zeros at which $w$ does not change sign and is non-positive
(respectively non-negative) in a neighborhood. Every zero of $w$ on
$\mathbb T$ is either sign-changing or tangential (even multiplicity),
because $w$ is a real analytic function of $\theta$; a sign-changing zero has
multiplicity at least $1$ and a tangential zero has multiplicity at least
$2$. Therefore
$$
s+2t_-+2t_+\le 2d.
\tag{2.1}
$$
Suppose $s>0$. The zero set splits the circle into sign-constant open arcs;
the number of negative arcs between consecutive sign-changing zeros is
$s/2$, and each tangential zero lying in the closure of the negative set
splits one negative arc into two components, so $r_-(w)=s/2+t_-$. By
$s+2t_-\le2d$ this gives $r_-(w)\le d$. If $s=0$, then $w$ has constant sign
away from its zero set; if it is negative somewhere, then either it is
negative everywhere and $r_-(w)=1\le d$, or it has $t_-\ge1$ tangential zeros
and the circle minus those $t_-$ points has $t_-$ components, so
$r_-(w)=t_-\le 2d/2=d$. The argument for $r_+(w)$ is identical (with $t_+$).
If the positive or negative set is empty, the corresponding $r$ is $0$.
$\square$

### 2.2 Grid discrepancy for finite unions of arcs

**Lemma 2.** For $M\ge1$ let
$\Theta_M=\{2\pi q/M:q=0,\dots,M-1\}$. If $E\subset\mathbb T$ is a union of
$r$ pairwise disjoint open arcs, then
$$
\left|\#\bigl(\Theta_M\cap E\bigr)-M\frac{|E|}{2\pi}\right|\le r.
\tag{2.2}
$$

**Proof.** For one open arc $I$ of length $\ell<2\pi$, lift it to an interval
$(a,a+\ell)\subset\mathbb R$. Since the grid is the projection of
$(2\pi/M)\mathbb Z$, the count $\#(\Theta_M\cap I)$ equals the number of
integers in an interval of length $M\ell/(2\pi)$ (modulo $M$; the projection
is injective because $\ell<2\pi$ and one may choose the lift between two
consecutive grid points). Any interval of length $L$ contains an integer
count differing from $L$ by at most $1$. Hence the estimate holds for one
arc (for a full-circle arc $\ell=2\pi$ the count is $M$ and the difference is
$0$). Summing over the $r$ disjoint arcs gives (2.2). $\square$

### 2.3 Circulant sampling and Toeplitz compression

**Lemma 3.** Let $w$ be as in (1.4) and let $n\ge1$. Put $M:=n+d$. Define
the $M\times M$ matrix $C_M$ by
$$
(C_M)_{rs}:=c^{(M)}_{r-s},\qquad
c^{(M)}_m:=\frac1M\sum_{q=0}^{M-1}w\!\left(\frac{2\pi q}{M}\right)
 e^{-2\pi i qm/M}\quad(m\in\mathbb Z/M\mathbb Z).
\tag{2.3}
$$
Then:

(i) $C_M$ is Hermitian, and its eigenvalues, counted with multiplicity, are
exactly the samples $w(2\pi q/M)$, $q=0,\dots,M-1$.

(ii) The leading principal $n\times n$ block of $C_M$ equals $T_n(w)$.

**Proof.** (i) The Fourier vectors $v^{(q)}_r:=e^{-2\pi iqr/M}$ satisfy
\begin{align*}
(C_Mv^{(q)})_r
 &=\sum_{s=0}^{M-1}c^{(M)}_{r-s}e^{-2\pi iqs/M}
 =e^{-2\pi iqr/M}\sum_{m=0}^{M-1}c^{(M)}_m e^{2\pi iqm/M}\\
 &=\frac1M\sum_{p=0}^{M-1}w\!\left(\frac{2\pi p}{M}\right)
   e^{-2\pi iqr/M}\sum_{m=0}^{M-1}e^{2\pi i(q-p)m/M}
 =w\!\left(\frac{2\pi q}{M}\right)e^{-2\pi iqr/M},
\end{align*}
which proves (i); Hermiticity follows from
$\overline{c^{(M)}_m}=c^{(M)}_{-m}$ because $w$ is real.

(ii) Since $w(\theta)=\sum_{|\ell|\le d}\widehat w(\ell)e^{i\ell\theta}$,
the discrete Fourier coefficient in (2.3) equals
$$
c^{(M)}_m=\sum_{\substack{\ell\in\mathbb Z\\ \ell\equiv m\;(\mathrm{mod}\;M)}}
 \widehat w(\ell).
\tag{2.4}
$$
For $0\le r,s\le n-1$ we have $|r-s|\le n-1$. If
$\ell\equiv r-s\pmod M$ and $|\ell|\le d$, then
$|\ell-(r-s)|\le d+n-1<M$, so $\ell=r-s$. Hence
$(C_M)_{rs}=c^{(M)}_{r-s}=\widehat w(r-s)=T_n(w)_{rs}$. $\square$

### 2.4 Cauchy interlacing

**Lemma 4.** Let $A$ be an $M\times M$ Hermitian matrix with eigenvalues
$\lambda_1\le\cdots\le\lambda_M$, and let $B$ be its leading principal
$n\times n$ submatrix with eigenvalues $\mu_1\le\cdots\le\mu_n$. Then
$$
\lambda_j(A)\le\mu_j(B)\le\lambda_{j+M-n}(A),\qquad j=1,\dots,n.
\tag{2.5}
$$

**Proof.** Let $R_A(x)=\langle x,Ax\rangle/\langle x,x\rangle$. The
Courant–Fischer principle for $B$ gives
$$
\mu_j(B)=\min_{\substack{S\subset\mathbb C^n\\ \dim S=j}}
 \max_{0\ne x\in S}R_B(x).
$$
Extending vectors of $S$ by zero to $\mathbb C^M$ gives $j$-dimensional
subspaces of $\mathbb C^M$ on which $R_A=R_B$, and the min–max formula for
$A$ therefore yields $\lambda_j(A)\le\mu_j(B)$. Similarly, using the
max–min form
$$
\mu_j(B)=\max_{\substack{T\subset\mathbb C^n\\ \dim T=n-j+1}}
 \min_{0\ne x\in T}R_B(x)
$$
and comparing with the $(j+M-n)$-th eigenvalue of $A$ (for which the
max–min formula runs over subspaces of dimension
$M-(j+M-n)+1=n-j+1$) gives $\mu_j(B)\le\lambda_{j+M-n}(A)$. $\square$

### 2.5 Proof of Theorem 1

The case $d=0$ is immediate: $w$ is constant, $T_n(w)=w I_n$, and the three
relations (1.5)–(1.6) are equalities with both sides zero. Assume $d\ge1$.
If $w\equiv0$ all quantities vanish. Assume $w\not\equiv0$.

Set $M:=n+d$ and let $C:=C_M$ be as in Lemma 3. Let
$$
x:=\#\{q: w(2\pi q/M)<0\}
=\#\{\text{negative eigenvalues of }C\},
\tag{2.6}
$$
where the equality uses Lemma 3(i). By Lemma 1 the open set
$E_-=\{\theta:w(\theta)<0\}$ is a union of $r_-:=r_-(w)\le d$ disjoint open
arcs. Lemma 2 gives
$$
|x-M\mu_-(w)|\le r_-\le d.
\tag{2.7}
$$
Let the eigenvalues of $C$ in increasing order be $\lambda_1\le\cdots\le
\lambda_M$; the negative ones are
$\lambda_1,\dots,\lambda_x$. Put $B:=T_n(w)$. By Lemma 3(ii) and Lemma 4,
$$
\lambda_j(C)\le\lambda_j(T_n)\le\lambda_{j+d}(C),
\qquad j=1,\dots,n.
\tag{2.8}
$$
If $n_-(T_n)$ eigenvalues of $T_n$ are negative, then for each such index
$j$ we have $\lambda_j(C)\le\lambda_j(T_n)<0$, so
$n_-(T_n)\le\min\{n,x\}=:a$. Conversely, if
$\lambda_{j+d}(C)<0$ for some $1\le j\le n$, then
$\lambda_j(T_n)\le\lambda_{j+d}(C)<0$; the number of such $j$ is
$\#\{k\in\{d+1,\dots,M\}:\lambda_k(C)<0\}=\max\{0,x-d\}=:b$. Thus
$$
b\le n_-(T_n(w))\le a.
\tag{2.9}
$$
We now compare $a,b$ with $n\mu:=n\mu_-(w)$. From (2.7),
$x\le M\mu+r_-\le(n+d)\mu+d$, hence
$$
n_-(T_n)-n\mu\le a-n\mu\le x-n\mu\le d\mu+d\le d+d=2d.
$$
For the lower bound, if $x\ge d$, then using $x\ge M\mu-r_-$,
$$
n\mu-n_-(T_n)\le n\mu-b=n\mu-(x-d)
 \le n\mu-\bigl(M\mu-r_-\bigr)+d
 =d(1-\mu)+r_-\le d+d=2d.
$$
If $x<d$, then $M\mu\le x+r_-<2d$, so $n\mu<2d$ and, since
$n_-(T_n)\ge0$,
$$
n\mu-n_-(T_n)\le n\mu<2d.
$$
This proves $|n_-(T_n)-n\mu_-(w)|\le2d$ and, keeping the sharper estimates,
also (1.7) for the negative side. Replacing $w$ by $-w$ gives
$n_+(T_n(w))=n_-(T_n(-w))$ and $\mu_+(w)=\mu_-(-w)$, hence the same bound
for the positive side. Finally
$n_0(T_n)=n-n_-(T_n)-n_+(T_n)$ and
$\mu_0(w)=1-\mu_-(w)-\mu_+(w)$, so
$$
|n_0(T_n)-n\mu_0(w)|\le |n_-(T_n)-n\mu_-(w)|
 +|n_+(T_n)-n\mu_+(w)|\le4d,
$$
which proves (1.6). $\square$

### 2.6 Proof of Theorem 2

In the orthonormal basis $\{e_n:|n|\le N\}$ of $V_N$ ordered as
$e_{-N},e_{-N+1},\dots,e_N$, the matrix entries of $W_{w,N}=P_NM_wP_N$ are
$$
\langle e_j,M_we_k\rangle
 =\frac1{2\pi}\int_0^{2\pi}e^{-ij\theta}w(\theta)e^{ik\theta}\,d\theta
 =\widehat w(j-k).
\tag{2.10}
$$
Here the basis indices are relabelled by $j,k\in\{0,\dots,2N\}$ after the
shift $n_{\mathrm{mode}}=j-N$, and the difference $j-k$ is unchanged.
Therefore $W_{w,N}$ is the $n\times n$ Toeplitz matrix $T_n(w)$ with
$n=2N+1$. Theorem 1 immediately gives the first assertion of (1.11).

The matrix $A_{s,N}=\operatorname{diag}(a_{n_{\mathrm{mode}}})$ is positive
definite because $a_n=|n|^{2s}+m^2>0$. Put
$$
B_{s,N}:=A_{s,N}^{-1/2}W_{w,N}A_{s,N}^{-1/2}.
\tag{2.11}
$$
By Sylvester's law of inertia (congruence by the invertible matrix
$A_{s,N}^{-1/2}$), $B_{s,N}$ has the same positive, negative and zero
indices as $W_{w,N}$. If $B_{s,N}y=\mu y$ with $\mu\ne0$ and
$u:=A_{s,N}^{-1/2}y\ne0$, then $W_{w,N}u=\mu A_{s,N}u$, i.e.
$A_{s,N}u=\mu^{-1}W_{w,N}u$, and conversely every finite generalized
eigenvalue $\lambda$ of (1.13) arises this way with $\mu=\lambda^{-1}$.
Since $\operatorname{sign}\mu=\operatorname{sign}\lambda$, the numbers of
negative and positive finite generalized eigenvalues of (1.13) equal
$n_-(B_{s,N})=n_-(W_{w,N})$ and $n_+(B_{s,N})=n_+(W_{w,N})$, respectively.
This proves the last assertion. Since a nonzero trigonometric polynomial has
finitely many zeros, its zero set has Lebesgue measure zero, so
$\mu_0(w)=0$ when $w\not\equiv0$, and (1.11) gives $q_N^0(w)\le4d$. The
limit (1.12) is immediate. $\square$

### 2.7 Proof of Theorem 3

For $w(\theta)=\cos(d\theta)=\frac12(e^{id\theta}+e^{-id\theta})$ the only
nonzero Fourier coefficients are
$\widehat w(d)=\widehat w(-d)=\frac12$. All entries of the $d\times d$
Toeplitz matrix $T_d(w)$ have indices $|j-k|\le d-1<d$, hence
$T_d(w)=0$. Therefore $n_\pm(T_d(w))=0$ and $n_0(T_d(w))=d$. On the other
hand $w$ is positive on a half-circle and negative on a half-circle, so
$\mu_\pm(w)=\frac12$ and $\mu_0(w)=0$. The equalities (1.14) follow. Any
universal bound $C d$ for the left-hand side of (1.5) must satisfy
$C d\ge d/2$ for every $d\ge1$, hence $C\ge\frac12$. $\square$

---

## 3. Remarks, endpoint cases and relation to archived work

1. **Recovery of the archived $d=1$ formula.** For
   $w_b(\theta)=\cos\theta+b$ with $b\in(-1,1)$ one has $d=1$ and
   $\mu_-(w_b)=\arccos(b)/\pi$. Theorem 2 gives
   $$
   \left|q_N^-(w_b)-(2N+1)\frac{\arccos b}{\pi}\right|\le2.
   $$
   The archived report `results/fractional_krein_space_findings/swarm_smy58rl4k_m4/report.md`,
   Theorem C(2), equation (1.27), proves the exact integer formula
   $q_N^-(w_b)=\bigl\lceil 2(N+1)\arccos(b)/\pi\bigr\rceil-1$ (its error is
   in fact $<1$). Our theorem is consistent with it and generalizes the
   bound to every degree $d$, with error $O(d)$ uniform in $N$.
2. **What is archived and what is new; the open point addressed.** The
   qualitative Toeplitz eigenvalue distribution theorem for continuous real
   symbols with absolutely summable Fourier coefficients is Lemma 3 of
   `results/fractional_krein_space_findings/swarm_smy58rl4k_m6/report.md`
   (equation (3.4)); it yields the limits
   $n_\pm(T_n(g))/n\to\mu_\pm(g)$ for every smooth symbol $g$, and in
   particular the qualitative limits in (1.12). The new content here is the
   uniform finite-size bound (1.5)–(1.7) for trigonometric polynomial symbols
   of arbitrary degree $d$, which is independent of $n$, together with its
   sharpness (Theorem 3) and the explicit fractional truncation statement
   (Theorem 2). Thus the open point in
   `results/fractional_krein_space_findings/swarm_smy58rl4k_m4/report.md`,
   §6 item 1 (quoted in `sources.md`), is answered here in the quantitative
   bandlimited form, while its qualitative smooth-weight form is already
   supplied by `m6` Lemma 3. No archived statement is re-proved or claimed as
   new.
3. **Endpoint/tangential zeros.** Theorem 1 makes no simplicity assumption
   on the zeros of $w$. In particular it covers $w(\theta)=\cos\theta+1\ge0$
   (a tangential zero at $\theta=\pi$), for which $\mu_-=0$ and
   $T_n(w)$ is positive definite; and $w(\theta)=\cos\theta-1\le0$, for
   which $\mu_-=1$ and $T_n(w)$ is negative definite. It also covers the
   zero symbol $w\equiv0$ trivially.
4. **Independence of $s$ and $m$.** As in the archived Theorem C, the signs
   and counts of the truncated fractional pencil (1.13) are independent of
   the fractional order $s>0$ and mass $m>0$; Theorem 2 makes the finite-$N$
   error explicit and independent of both parameters.

---

## 4. Scope, limitations, and what is not claimed

* **Finite truncations only.** The main result concerns the finite
  Fourier–Galerkin compressions $P_NM_wP_N$ and the truncated fractional
  pencil (1.13). No quantitative Weyl law with an explicit error term is
  claimed for the spectrum of the non-truncated weighted operator
  $A_su=\lambda wu$ in $L^2(\mathbb T)$; the present theorem does not
  construct or diagonalize that infinite-dimensional indefinite pencil.
* **Bandlimited symbols.** Theorem 1 gives a uniform $O(d)$ error for real
  trigonometric polynomials of fixed degree $d$. It does not give an
  explicit rate in $N$ for general non-bandlimited smooth weights. For
  smooth weights, the qualitative limits $n_\pm(T_n(w))/n\to\mu_\pm(w)$ are
  already provided by the archived Lemma 3 of `m6` (quoted in `sources.md`);
  no new claim is made there.
* **Not an optimal constant.** The universal constant $2$ in (1.5) is not
  claimed to be optimal. The sharpness result only shows that the order
  $O(d)$ cannot be improved to $o(d)$ and that the optimal constant is at
  least $1/2$.
* **No higher-dimensional or matrix-valued extension.** Only scalar
  Toeplitz matrices on the one-dimensional circle are treated; no
  multidimensional Toeplitz or block-Toeplitz analogue is claimed.
* **No physical claim.** The ghost-count interpretation of $q_N^-(w)$ is
  the finite-dimensional one from the archived indefinite-weight setup; no
  physical field, reflection positivity, or continuum Krein-space
  realization is constructed here. No literature-priority claim is made.
* **Verification versus proof.** `verify.py` checks algebraic identities and
  computes finite matrices deterministically; it is corroborative, not a
  substitute for the proofs of Section 2.

---

## 5. Verification summary

`verify.py` (deterministic; uses `sympy`, `numpy`, `mpmath`) performs:

1. exact rational/symbolic checks of the Fourier convention, of the
   circulant-to-Toeplitz compression identity (Lemma 3), and of the
   circulant eigenvalue identity;
2. checks of the interlacing bounds (2.9) on the circulant matrix and
   Toeplitz block for explicit symbols and dimensions;
3. checks of Theorem 1 for a deterministic suite of trigonometric
   polynomials (including $\cos(d\theta)$, $\cos\theta+b$,
   $\cos^2\theta-\tfrac14$, multi-harmonic and tangential-zero examples) and
   several values of $n$;
4. exact sharpness checks of Theorem 3 for $d=1,\dots,8$;
5. checks of Theorem 2 for several $s,m,N$ using the truncated fractional
   matrix $A_{s,N}$ and the inertia congruence, including comparison with the
   archived $d=1$ exact formula for $w_b$;
6. endpoint and nullity checks (including $w\equiv0$ and tangential zeros).

The complete output is saved in `verify_output.txt`; its last line is
`ALL CHECKS PASSED`.
