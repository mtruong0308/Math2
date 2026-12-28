# Exact Krein indices of diagonal Padé approximants to the fractional shift $(1+z)^\alpha$ for $0<\alpha<2$

**Member `m8`, swarm `smy5elw3c`, direction `d4`.**

**Status.** Complete proof of Theorem 1 (two fractional regimes $0<\alpha<1$ and $1<\alpha<2$), together with the endpoint analysis, explicit constants, and deterministic symbolic/high-precision verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). Archived inputs and classical ingredients are separated in `sources.md`; no literature-priority claim is made. No claim is made about Mittag–Leffler functions or about any order range other than the one stated below.

---

## 1. Setting, definitions, and main result

Let $\mathbb C_+=\{z\in\mathbb C:\operatorname{Im}z>0\}$. For a function $f$ holomorphic on $\mathbb C_+$ define its Hermitian Nevanlinna (Pick) kernel
$$
K_f(z,w):=\frac{f(z)-\overline{f(w)}}{z-\bar w},
\qquad z,w\in\mathbb C_+,
\tag{1.1}
$$
and for a tuple $Z=(z_1,\dots,z_m)\in\mathbb C_+^m$ of pairwise distinct points the Hermitian Pick matrix
$$
K_f(Z):=\bigl(K_f(z_a,z_b)\bigr)_{a,b=1}^m.
\tag{1.2}
$$
For a Hermitian matrix $A$, write $\operatorname{In}(A)=(n_+(A),n_-(A),n_0(A))$ for the numbers of positive, negative and zero eigenvalues counted with multiplicity. Following the archived definition (`results/fractional_krein_space_findings/swarm_smy58rl4k_m3/report.md`, eqs. (1.1)–(1.4)), put
$$
\kappa_+(f):=\sup_{m,\;Z} n_+\bigl(K_f(Z)\bigr),
\qquad
\kappa_-(f):=\sup_{m,\;Z} n_-\bigl(K_f(Z)\bigr),
\tag{1.3}
$$
where the suprema run over all $m\ge1$ and all pairwise distinct $Z\in\mathbb C_+^m$. We call $\kappa_-(f)$ the **Krein–Langer negative-squares index** of $f$ (tested on $\mathbb C_+$); for rational functions with real poles it coincides with the classical generalized Nevanlinna index. We use the same notation $\kappa_\pm(K)$ for a Hermitian kernel $K$ on $\mathbb C_+$.

Fix $\alpha\in(0,1)\cup(1,2)$ and an integer $n\ge1$. Put
$$
C_n:=\binom{2n}{n}
\tag{1.4}
$$
and define the polynomials
$$
Q_{n,\alpha}(z):=\frac1{C_n}\sum_{j=0}^{n}\binom{n-\alpha}{j}\binom{2n-j}{n}z^j,
\qquad
P_{n,\alpha}(z):=\frac1{C_n}\sum_{j=0}^{n}\binom{n+\alpha}{j}\binom{2n-j}{n}z^j.
\tag{1.5}
$$
Here and below $\binom{x}{j}=x(x-1)\cdots(x-j+1)/j!$ is the generalized binomial coefficient. Notice $Q_{n,\alpha}(0)=P_{n,\alpha}(0)=1$. Put
$$
R_{n,\alpha}(z):=\frac{P_{n,\alpha}(z)}{Q_{n,\alpha}(z)},
\qquad
c_\alpha:=\frac{|\sin(\pi\alpha)|}{\pi}>0,
\tag{1.6}
$$
and define the weight on $(0,1)$
$$
w_\alpha(s):=
\begin{cases}
s^{-\alpha}(1-s)^\alpha, & 0<\alpha<1,\\[1mm]
s^{1-\alpha}(1-s)^\alpha, & 1<\alpha<2.
\end{cases}
\tag{1.7}
$$
Both exponents are $>-1$ in the respective range, so $w_\alpha\in L^1(0,1)$ and $w_\alpha>0$ almost everywhere.

### Theorem 1 (diagonal Padé inertia dichotomy)

Let $\alpha\in(0,1)\cup(1,2)$ and $n\ge1$.

**(a) Padé interpolation.** The rational function $R_{n,\alpha}=P_{n,\alpha}/Q_{n,\alpha}$ is the unique $[n/n]$ Padé approximant to $(1+z)^\alpha$ at $z=0$:
$$
Q_{n,\alpha}(z)(1+z)^\alpha-P_{n,\alpha}(z)=O(z^{2n+1}),
\qquad z\to0.
\tag{1.8}
$$
Moreover $\deg P_{n,\alpha}=\deg Q_{n,\alpha}=n$ and
$$
\lim_{z\to\infty}R_{n,\alpha}(z)
=\frac{\binom{n+\alpha}{n}}{\binom{n-\alpha}{n}}
=:C_{n,\alpha}.
\tag{1.9}
$$

**(b) Transformed denominator and quadrature weights.** Define
$$
\mathcal Q_{n,\alpha}(s):=s^n Q_{n,\alpha}(-1/s),
\qquad s\in\mathbb C\setminus\{0\},
\tag{1.10}
$$
extended by $\mathcal Q_{n,\alpha}(0)=\binom{n-\alpha}{n}/C_n$. Then $\mathcal Q_{n,\alpha}$ is a monic polynomial of degree $n$. Let $s_j$ be its zeros (all simple and real, as detailed below) and let
$$
\lambda_j:=\int_0^1
\frac{\mathcal Q_{n,\alpha}(s)}
     {\mathcal Q'_{n,\alpha}(s_j)\,(s-s_j)}\,
w_\alpha(s)\,ds,
\qquad j\in J_n,
\tag{1.11}
$$
where $J_n:=\{1,\dots,n\}$ if $0<\alpha<1$ and $J_n:=\{0,1,\dots,n-1\}$ if $1<\alpha<2$. Then $\lambda_j>0$ for every $j$, and the nodes $z_j:=-1/s_j$ are the simple real poles of $R_{n,\alpha}$.

**(c) Exact partial fractions and indices.**

*If $0<\alpha<1$:* all zeros satisfy $0<s_1<\cdots<s_n<1$, hence all poles satisfy $z_1<\cdots<z_n<-1$, and
$$
R_{n,\alpha}(z)
=C_{n,\alpha}+\sum_{j=1}^{n}\frac{c_\alpha\,\lambda_j\,z_j^{\,2}}{z_j-z}.
\tag{1.12}
$$
Consequently
$$
\kappa_+\bigl(R_{n,\alpha}\bigr)=n,
\qquad
\kappa_-\bigl(R_{n,\alpha}\bigr)=0.
\tag{1.13}
$$

*If $1<\alpha<2$:* the zeros are
$$
s_0<0<s_1<\cdots<s_{n-1}<1,
$$
hence the poles are
$$
z_0>0,
\qquad
z_1<\cdots<z_{n-1}<-1,
$$
and
$$
R_{n,\alpha}(z)
=C_{n,\alpha}+\sum_{j=0}^{n-1}\frac{c_\alpha\,\lambda_j\,z_j^{\,3}}{z_j-z}.
\tag{1.14}
$$
Consequently the residue at $z_0>0$ is positive and the $n-1$ residues at $z_1,\dots,z_{n-1}<-1$ are negative, and
$$
\kappa_+\bigl(R_{n,\alpha}\bigr)=1,
\qquad
\kappa_-\bigl(R_{n,\alpha}\bigr)=n-1.
\tag{1.15}
$$

### Corollary 1 (explicit $n=1$ formulas)

For $n=1$, in both fractional regimes,
$$
Q_{1,\alpha}(z)=1+\frac{1-\alpha}{2}z,
\qquad
P_{1,\alpha}(z)=1+\frac{1+\alpha}{2}z,
\qquad
z_1=\frac{2}{\alpha-1},
\tag{1.16}
$$
and the single residue in the representation $R_{1,\alpha}(z)=C_{1,\alpha}+w_1/(z_1-z)$ is
$$
w_1=\frac{4\alpha}{(\alpha-1)^2}>0.
\tag{1.17}
$$
For $0<\alpha<1$, $z_1=-2/(1-\alpha)<-1$; for $1<\alpha<2$, $z_1=2/(\alpha-1)>0$. Thus (1.13) and (1.15) at $n=1$ read $\kappa_+=1,\kappa_-=0$ in both regimes.

### Corollary 2 (endpoints)

At the singular endpoints of the two regimes:

* $\alpha=0$: $P_{n,0}=Q_{n,0}$ and $R_{n,0}\equiv1$; all Pick kernels vanish and $\kappa_+=\kappa_-=0$.
* $\alpha=1$: $Q_{n,1}$ has degree $n-1$ and $P_{n,1}=(1+z)Q_{n,1}$; hence $R_{n,1}(z)=1+z$ and again $\kappa_+=\kappa_-=0$.
* $\alpha=2$: for $n\ge2$, $\deg Q_{n,2}=n-2$ and $P_{n,2}=(1+z)^2Q_{n,2}$, so $R_{n,2}(z)=(1+z)^2$ and $\kappa_+=\kappa_-=0$. For $n=1$, $R_{1,2}(z)=(1+\tfrac32 z)/(1-\tfrac12 z)$ has the single positive pole $z_1=2$ with positive residue $w_1=8$, hence $\kappa_+=1$, $\kappa_-=0$.

Thus, for every fixed $n\ge2$, the negative-squares index of the $[n/n]$ Padé approximant jumps from $0$ on $0<\alpha<1$ to $n-1$ on $1<\alpha<2$, while the positive index jumps from $n$ to $1$.

---

## 2. Proofs

The proof separates into seven steps: the explicit Padé formula (Section 2.1), two Stieltjes representations of $(1+z)^\alpha$ (Section 2.2), orthogonal-polynomial facts (Section 2.3), the identification of the transformed denominator (Section 2.4), its zero structure (Section 2.5), positivity of the quadrature weights (Section 2.6), and the partial-fraction/Pick-kernel computation (Section 2.7).

### 2.1 Explicit Padé formula via Pfaff–Saalschütz

We use the classical terminating Pfaff–Saalschütz balanced summation (DLMF 16.4.3): for $N\in\mathbb Z_{\ge0}$ and parameters for which the series terminates,
$$
{}_3F_2\!\left(\begin{matrix}-N,\,a,\,b\\ c,\,c-a-b-N+1\end{matrix};1\right)
=\frac{(c-a)_N\,(c-b)_N}{(c)_N\,(c-a-b)_N},
\tag{2.1}
$$
where $(x)_m:=x(x+1)\cdots(x+m-1)$ denotes the Pochhammer symbol (see `sources.md`).

**Lemma 2.1 (coefficient identity).** For every $\alpha\in\mathbb C\setminus\mathbb Z$ and integers $n\ge1$, $0\le k\le2n$,
$$
\sum_{j=0}^{\min(n,k)}
\binom{n-\alpha}{j}\binom{2n-j}{n}\binom{\alpha}{k-j}
=
\begin{cases}
\displaystyle \binom{n+\alpha}{k}\binom{2n-k}{n}, & 0\le k\le n,\\[2mm]
0, & n<k\le 2n.
\end{cases}
\tag{2.2}
$$

**Proof.** Fix $n,k$ and denote the left-hand side by $T_k$. For $0\le k\le n$, every $k-j\ge0$, and writing the binomial coefficients in Pochhammer/Gamma form gives
$$
T_k
=
\frac{4^n\,\Gamma(\alpha+1)\,\Gamma(n+\tfrac12)}
     {\sqrt\pi\,\Gamma(k+1)\,\Gamma(n+1)\,\Gamma(\alpha-k+1)}
\,
{}_3F_2\!\left(\begin{matrix}
-k,\,-n,\,\alpha-n\\[1mm]
-2n,\,\alpha-k+1
\end{matrix};1\right).
\tag{2.3}
$$
The parameters satisfy the balancing condition
$-2n+(\alpha-k+1)=(-k)+(-n)+1-k$ for the choice $N=k$, $a=-n$, $b=\alpha-n$, $c=-2n$. Applying (2.1) gives
$$
{}_3F_2(\cdots;1)
=
\frac{(-n)_k\,(-n-\alpha)_k}
     {(-2n)_k\,(-\alpha)_k}.
\tag{2.4}
$$
Substituting the Pochhammer expressions and using
$4^n\Gamma(n+\tfrac12)/\sqrt\pi=(2n)!/n!$ yields
$$
T_k=\binom{n+\alpha}{k}\binom{2n-k}{n}.
\tag{2.5}
$$

For $n<k\le2n$ write $k=n+r$ with $1\le r\le n$. Now all $k-j\ge r\ge0$ for $0\le j\le n$, so
$$
T_{n+r}
=
\frac{4^n\,\Gamma(\alpha+1)\,\Gamma(n+\tfrac12)}
     {\sqrt\pi\,\Gamma(n+r+1)\,\Gamma(n+1)\,\Gamma(\alpha-n-r+1)}
\,
{}_3F_2\!\left(\begin{matrix}
-n,\,\alpha-n,\,-n-r\\[1mm]
-2n,\,\alpha-n-r+1
\end{matrix};1\right).
\tag{2.6}
$$
Apply (2.1) with $N=n$, $a=\alpha-n$, $b=-n-r$, $c=-2n$ (the balancing condition again holds). In the numerator appears $(c-b)_n=(r-n)_n=(r-n)(r-n+1)\cdots(r-1)$; since $1\le r\le n$, this product contains the factor $0$. Hence $T_{n+r}=0$. $\square$

**Proof of Theorem 1(a).** By Lemma 2.1, the coefficient of $z^k$ in $Q_{n,\alpha}(z)(1+z)^\alpha$ equals the coefficient of $z^k$ in $P_{n,\alpha}(z)$ for $0\le k\le n$ and equals $0$ for $n<k\le2n$. This is exactly (1.8). Since $\alpha\notin\mathbb Z$, $\binom{n-\alpha}{n}$ and $\binom{n+\alpha}{n}$ are nonzero, so both polynomials have degree $n$ and (1.9) follows.

Uniqueness of the $[n/n]$ Padé approximant as a rational function: if $R_1=P_1/Q_1$ and $R_2=P_2/Q_2$ both satisfy $Q_i(1+z)^\alpha-P_i=O(z^{2n+1})$ with $\deg P_i,\deg Q_i\le n$ and $Q_i(0)\ne0$, then
$$
P_1Q_2-P_2Q_1=O(z^{2n+1}).
$$
The left side is a polynomial of degree at most $2n$, hence is identically zero; because $Q_1(0)Q_2(0)\ne0$, it follows that $R_1=R_2$ as rational functions. $\square$

### 2.2 Two Stieltjes representations

Let $D:=\mathbb C\setminus(-\infty,-1]$ and choose the principal branch of $\log(1+z)$ on $D$.

**Lemma 2.2 ($0<\alpha<1$).** Set
$$
h_0(z):=\frac{(1+z)^\alpha-1}{z},\qquad z\in D,
$$
extended at $z=0$ by $h_0(0)=\alpha$. Then
$$
h_0(z)
=c_\alpha\int_0^\infty \frac{u^\alpha}{(1+u)(u+1+z)}\,du
=c_\alpha\int_0^1\frac{s^{-\alpha}(1-s)^\alpha}{1+zs}\,ds,
\qquad c_\alpha=\frac{\sin(\pi\alpha)}{\pi}>0.
\tag{2.7}
$$

**Proof.** Put $w=1+z$ and $G_0(w):=(w^\alpha-1)/(w-1)$ on $\mathbb C\setminus(-\infty,0]$. Then $G_0$ is holomorphic there, $G_0$ is bounded near $w=0$ ($G_0(0)=1$), and $G_0(w)=O(|w|^{\alpha-1})$ at infinity because $0<\alpha<1$. On the upper side of the cut, $w=-u+i0$ with $u>0$,
$$
\operatorname{Im}G_0(-u+i0)
=\frac{u^\alpha\sin(\pi\alpha)}{-u-1}
=-\frac{u^\alpha\sin(\pi\alpha)}{u+1}<0.
$$
Set $\rho_0(u):=-\frac1\pi\operatorname{Im}G_0(-u+i0)=\frac{\sin(\pi\alpha)}{\pi}\frac{u^\alpha}{1+u}>0$. Applying Cauchy's theorem on a keyhole contour around $(-\infty,0]$ (the arc at infinity vanishes because $G_0(w)=O(|w|^{\alpha-1})$) gives
$$
G_0(w)=\int_0^\infty\frac{\rho_0(u)}{u+w}\,du,
\qquad w\in\mathbb C\setminus(-\infty,0].
\tag{2.8}
$$
Restoring $w=1+z$ gives the first equality in (2.7). For the second, substitute $u=(1-s)/s$ ($s\in(0,1)$); a direct computation gives
$$
\frac{u^\alpha}{(1+u)(u+1+z)}\,du
=
\frac{s^{-\alpha}(1-s)^\alpha}{1+zs}\,ds .
\tag{2.9}
$$
Both sides are integrable since $-\alpha>-1$ and $\alpha>-1$. $\square$

**Lemma 2.3 ($1<\alpha<2$).** Set
$$
h_1(z):=\frac{(1+z)^\alpha-1-\alpha z}{z^2},\qquad z\in D,
$$
extended at $z=0$ by $h_1(0)=\binom{\alpha}{2}$. Then
$$
h_1(z)
=c_\alpha\int_0^\infty \frac{u^\alpha}{(1+u)^2(u+1+z)}\,du
=c_\alpha\int_0^1\frac{s^{1-\alpha}(1-s)^\alpha}{1+zs}\,ds,
\qquad c_\alpha=-\frac{\sin(\pi\alpha)}{\pi}>0.
\tag{2.10}
$$

**Proof.** Put $w=1+z$ and
$$
G_1(w):=\frac{w^\alpha-1-\alpha(w-1)}{(w-1)^2}
=\frac{w^\alpha-1-\alpha w+\alpha}{(w-1)^2}.
$$
Then $G_1$ is holomorphic on $\mathbb C\setminus(-\infty,0]$ because the numerator vanishes to second order at $w=1$; $G_1(0)=\alpha-1$ is finite; and $G_1(w)=O(|w|^{\alpha-2})$ at infinity since $\alpha-2\in(-1,0)$. On the upper side of the cut $w=-u+i0$,
$$
\operatorname{Im}G_1(-u+i0)
=\frac{u^\alpha\sin(\pi\alpha)}{(-u-1)^2}
<0,
$$
so $\rho_1(u):=-\frac1\pi\operatorname{Im}G_1(-u+i0)=-\frac{\sin(\pi\alpha)}{\pi}\frac{u^\alpha}{(1+u)^2}>0$. The same keyhole Cauchy argument gives $G_1(w)=\int_0^\infty \rho_1(u)/(u+w)\,du$. Restoring $w=1+z$ and substituting $u=(1-s)/s$ yields (2.10); here
$$
\frac{u^\alpha}{(1+u)^2(u+1+z)}\,du
=
\frac{s^{1-\alpha}(1-s)^\alpha}{1+zs}\,ds .
\tag{2.11}
$$
Both sides are integrable because $1-\alpha\in(-1,0)$ and $\alpha\in(1,2)$. $\square$

**Remark 2.4.** Lemmas 2.2–2.3 give the two decompositions
$$
(1+z)^\alpha=
\begin{cases}
1+z\,h_0(z), & 0<\alpha<1,\\
1+\alpha z+z^2\,h_1(z), & 1<\alpha<2,
\end{cases}
\qquad z\in D.
\tag{2.12}
$$
They are the analytic mechanism behind the different ghost counts in the two regimes: the factor $z^2$ in the second line corresponds to the second-order subtraction of the Taylor polynomial and shifts the sign distribution of the Padé residues.

### 2.3 Classical orthogonal-polynomial facts

We record the standard facts that will be used. They are classical (Szegő; see `sources.md`), and short proofs are included where helpful.

**Lemma 2.5.** Let $p,q>-1$ and $w(s)=s^p(1-s)^q$ on $(0,1)$. For each $k\ge0$ let $\pi_k$ be the unique monic polynomial of degree $k$ orthogonal to $\mathcal P_{k-1}$ with respect to $w$. Put $h_k:=\int_0^1\pi_k(s)^2w(s)\,ds>0$. Then:

1. All zeros of $\pi_k$ are real, simple, and lie in $(0,1)$.
2. For $k\ge1$ the zeros interlace:
   $$
   r_1<t_1<r_2<t_2<\cdots<t_{k-1}<r_k,
   \tag{2.13}
   $$
   where $r_1<\cdots<r_k$ are the zeros of $\pi_k$ and $t_1<\cdots<t_{k-1}$ are the zeros of $\pi_{k-1}$.
3. The coefficient of $s^{k-1}$ in $\pi_k$ equals
   $$
   -\frac{k(k+p)}{2k+p+q}.
   \tag{2.14}
   $$
4. The Christoffel–Darboux identity holds:
   $$
   \sum_{j=0}^{k-1}\frac{\pi_j(s)\pi_j(t)}{h_j}
   =
   \frac{\pi_k(s)\pi_{k-1}(t)-\pi_{k-1}(s)\pi_k(t)}
        {h_{k-1}(s-t)},
   \qquad s\ne t.
   \tag{2.15}
   $$

**Proof sketch.** Existence and positivity of $h_k$ follow from Gram–Schmidt. For zero location, let $s_1<\cdots<s_m$ be the points in $(0,1)$ at which $\pi_k$ changes sign with odd multiplicity. If $m\le k-1$, then $q(s):=\prod_{j=1}^m(s-s_j)$ has degree $m\le k-1$ and the product $\pi_k(s)q(s)$ has one sign on $(0,1)$ and is not identically zero, contradicting $\int\pi_kq\,w=0$. Hence $m=k$ and all zeros are simple in $(0,1)$.

The monic three-term recurrence is $s\pi_j=\pi_{j+1}+\beta_j\pi_j+\gamma_j\pi_{j-1}$ with $\gamma_j=h_j/h_{j-1}>0$. In the orthonormal basis $p_j=\pi_j/\sqrt{h_j}$ multiplication by $s$ is represented on $\operatorname{span}\{p_0,\dots,p_{k-1}\}$ by the symmetric tridiagonal Jacobi matrix with positive off-diagonals; its characteristic polynomial is proportional to $\pi_k$. The eigenvalues of its leading principal $(k-1)\times(k-1)$ submatrix are the zeros of $\pi_{k-1}$, and Cauchy's interlacing theorem gives (2.13) (strict because the off-diagonals are nonzero).

The shifted Jacobi polynomial $P_k^{(p,q)}(1-2s)$ has the same orthogonality weight $s^p(1-s)^q$ on $(0,1)$ (up to a nonzero constant), hence $\pi_k$ is proportional to it. The Jacobi differential equation on $(-1,1)$,
$(1-x^2)y''+[q-p-(p+q+2)x]y'+k(k+p+q+1)y=0$, compared in its $x^{k-1}$ coefficient gives for the sum of roots in $x$ the value $k(q-p)/(2k+p+q)$; transforming by $s=(1-x)/2$ gives sum of the $s$-roots $=k(k+p)/(2k+p+q)$, proving (2.14).

The identity (2.15) follows from the recurrence by telescoping:
$h_{k-1}\sum_{j=0}^{k-1}\pi_j(s)\pi_j(t)/h_j = [\pi_k(s)\pi_{k-1}(t)-\pi_{k-1}(s)\pi_k(t)]/(s-t)$. $\square$

### 2.4 Identification of the transformed denominator

For notational simplicity set $\mathcal Q_n:=\mathcal Q_{n,\alpha}$ and $h:=h_0$ if $0<\alpha<1$, $h:=h_1$ if $1<\alpha<2$; in both cases
$$
h(z)=c_\alpha\int_0^1\frac{w_\alpha(s)}{1+zs}\,ds.
\tag{2.16}
$$

**Lemma 2.6 (moment identity).** For every integer $m\ge n$,
$$
[z^m]\bigl(Q_{n,\alpha}(z)h(z)\bigr)
=
c_\alpha(-1)^m\int_0^1 s^{m-n}\,\mathcal Q_{n,\alpha}(s)\,w_\alpha(s)\,ds.
\tag{2.17}
$$

**Proof.** Expand $(1+zs)^{-1}=\sum_{k\ge0}(-z)^k s^k$ and let $Q_{n,\alpha}(z)=\sum_{j=0}^n q_jz^j$. Then
$$
[z^m](Q_{n,\alpha}h)
=c_\alpha\sum_{j=0}^n q_j(-1)^{m-j}\int_0^1s^{m-j}w_\alpha(s)\,ds
=c_\alpha(-1)^m\sum_{j=0}^n q_j(-1)^j\int_0^1s^{m-j}w_\alpha(s)\,ds.
$$
On the other hand, $\mathcal Q_{n,\alpha}(s)=s^nQ_{n,\alpha}(-1/s)=\sum_{j=0}^n q_j(-1)^j s^{n-j}$, hence $s^{m-n}\mathcal Q_{n,\alpha}(s)=\sum_{j=0}^n q_j(-1)^j s^{m-j}$. Integration against $w_\alpha$ proves (2.17). $\square$

**Lemma 2.7 (orthogonality and quasi-orthogonality).**

1. If $0<\alpha<1$, then $\mathcal Q_{n,\alpha}=\pi_n$, the monic orthogonal polynomial of degree $n$ for the weight $w_\alpha(s)=s^{-\alpha}(1-s)^\alpha$.
2. If $1<\alpha<2$, then
   $$
   \mathcal Q_{n,\alpha}
   =\pi_n+c_{n,\alpha}\,\pi_{n-1},
   \qquad
   c_{n,\alpha}=\frac{n+\alpha}{2(2n+1)}>0,
   \tag{2.18}
   $$
   where $\pi_k$ is the monic orthogonal polynomial of degree $k$ for the weight $w_\alpha(s)=s^{1-\alpha}(1-s)^\alpha$.

In particular, for $1<\alpha<2$, $\mathcal Q_{n,\alpha}$ is orthogonal to $\mathcal P_{n-2}$ and, for $0<\alpha<1$, $\mathcal Q_{n,\alpha}$ is orthogonal to $\mathcal P_{n-1}$.

**Proof.** *Case $0<\alpha<1$.* By (2.12), (1.8) can be written as
$$
Q_{n,\alpha}(z)-P_{n,\alpha}(z)+z\,Q_{n,\alpha}(z)h(z)=O(z^{2n+1}).
\tag{2.19}
$$
Since $P_{n,\alpha}(0)=Q_{n,\alpha}(0)=1$, the polynomial $N(z):=(Q_{n,\alpha}(z)-P_{n,\alpha}(z))/z$ has degree at most $n-1$. Dividing (2.19) by $z$ gives
$$
N(z)+Q_{n,\alpha}(z)h(z)=O(z^{2n}).
$$
Hence $[z^m](Q_{n,\alpha}h)=0$ for $m=n,n+1,\dots,2n-1$ (because $[z^m]N=0$ for $m\ge n$). By Lemma 2.6 this says
$$
\int_0^1 s^{m-n}\mathcal Q_{n,\alpha}(s)w_\alpha(s)\,ds=0,
\qquad m=n,\dots,2n-1,
$$
i.e. $\mathcal Q_{n,\alpha}$ is monic degree $n$ and orthogonal to $\mathcal P_{n-1}$. By uniqueness of the monic orthogonal polynomial, $\mathcal Q_{n,\alpha}=\pi_n$.

*Case $1<\alpha<2$.* Equation (1.8) becomes, using (2.12),
$$
\bigl[Q_{n,\alpha}(z)(1+\alpha z)-P_{n,\alpha}(z)\bigr]
+z^2Q_{n,\alpha}(z)h(z)=O(z^{2n+1}).
\tag{2.20}
$$
The polynomial in square brackets has degree at most $n+1$ (because $\deg P_{n,\alpha}\le n$ and $\deg Q_{n,\alpha}=n$). For $m=n+2,\dots,2n$, its coefficient of $z^m$ is zero; hence $[z^{m-2}](Q_{n,\alpha}h)=0$, i.e. by Lemma 2.6,
$$
\int_0^1 s^{m-2-n}\mathcal Q_{n,\alpha}(s)w_\alpha(s)\,ds=0,
\qquad m=n+2,\dots,2n,
$$
which gives orthogonality to $s^0,\dots,s^{n-2}$, i.e. to $\mathcal P_{n-2}$. Since $\pi_n$ and $\pi_{n-1}$ form a basis of the monic degree-$n$ polynomials orthogonal to $\mathcal P_{n-2}$ (any difference of two such monic polynomials has degree at most $n-1$ and lies in $\mathcal P_{n-1}\cap\mathcal P_{n-2}^\perp=\operatorname{span}\{\pi_{n-1}\}$), we have $\mathcal Q_{n,\alpha}=\pi_n+c\pi_{n-1}$ for some $c\in\mathbb R$.

It remains to determine the sign and value of $c$. The coefficient of $s^{n-1}$ in $\mathcal Q_{n,\alpha}$ comes from the $j=1$ coefficient $q_1$ of $Q_{n,\alpha}$:
$$
q_1=\frac1{C_n}\binom{n-\alpha}{1}\binom{2n-1}{n}
=\frac{n-\alpha}{2},
\qquad
[s^{n-1}]\mathcal Q_{n,\alpha}=-q_1=\frac{\alpha-n}{2}.
$$
For $w_\alpha$ we have $p=1-\alpha$, $q=\alpha$, $p+q=1$; by (2.14), the coefficient of $s^{n-1}$ in $\pi_n$ is
$$
-\frac{n(n+p)}{2n+p+q}
=-\frac{n(n+1-\alpha)}{2n+1}.
$$
Equating coefficients gives
$$
\frac{\alpha-n}{2}
=-\frac{n(n+1-\alpha)}{2n+1}+c,
$$
so
$$
c=\frac{\alpha-n}{2}+\frac{n(n+1-\alpha)}{2n+1}
=\frac{(\alpha-n)(2n+1)+2n(n+1-\alpha)}{2(2n+1)}
=\frac{n+\alpha}{2(2n+1)}>0.
\tag{2.21}
$$
This proves (2.18). $\square$

### 2.5 Zero structure of $\mathcal Q_{n,\alpha}$

**Lemma 2.8.**

1. If $0<\alpha<1$, the zeros of $\mathcal Q_{n,\alpha}$ are $0<s_1<\cdots<s_n<1$ (simple).
2. If $1<\alpha<2$, the zeros of $\mathcal Q_{n,\alpha}$ are
   $$
   s_0<0<s_1<\cdots<s_{n-1}<1
   $$
   and all are simple. Moreover, if $t_1<\cdots<t_{n-1}$ are the zeros of $\pi_{n-1}$ for $w_\alpha$, then, with $t_n:=+\infty$,
   $$
   t_j<s_j<t_{j+1}\quad (1\le j\le n-1).
   \tag{2.22}
   $$
   In addition, with the ordering $s_0<0<s_1<\cdots<s_{n-1}$,
   $$
   \operatorname{sgn}\pi_{n-1}(s_j)
   =\operatorname{sgn}\mathcal Q'_{n,\alpha}(s_j)
   =(-1)^{n-1-j}\qquad (j=0,1,\dots,n-1).
   \tag{2.23}
   $$

**Proof.** Part 1 is Lemma 2.5(1) applied to $\pi_n=\mathcal Q_{n,\alpha}$.

For part 2, write for simplicity $Q=\mathcal Q_{n,\alpha}=\pi_n+c\pi_{n-1}$ with $c>0$ (Lemma 2.7). Let $r_1<\cdots<r_n$ be the zeros of $\pi_n$ and $t_1<\cdots<t_{n-1}$ those of $\pi_{n-1}$, with the interlacing (2.13). At $r_j$ we have $Q(r_j)=c\pi_{n-1}(r_j)$. From the interlacing, the number of $t$-zeros greater than $r_j$ is $n-j$, hence
$$
\operatorname{sgn}Q(r_j)=(-1)^{n-j},\qquad j=1,\dots,n.
\tag{2.24}
$$
Therefore $Q$ changes sign in each interval $(r_j,r_{j+1})$, $1\le j\le n-1$. Thus $Q$ has at least one zero in each of these $n-1$ disjoint intervals. Since $\deg Q=n$, it has at most $n$ zeros in total, so each interval contains exactly one simple zero $s_j\in(r_j,r_{j+1})$ and there is one remaining zero (with multiplicity one; complex zeros come in conjugate pairs and $n-1$ real zeros are already accounted for, so the remaining zero is real).

We now locate the remaining zero. From the explicit formula (1.5), the leading coefficient of $Q_{n,\alpha}$ is
$$
q_n=\frac1{C_n}\binom{n-\alpha}{n}.
$$
For $1<\alpha<2$, the factors $n-\alpha,n-\alpha-1,\dots,n-\alpha-(n-1)$ have exactly one negative factor (the last one, $1-\alpha<0$) and all other factors positive; hence $q_n<0$. Thus
$$
Q(0)=q_n(-1)^n,\qquad \operatorname{sgn}Q(0)=(-1)^{n+1}=(-1)^{n-1},
\tag{2.25}
$$
which equals $\operatorname{sgn}Q(r_1)$ by (2.24). Hence $Q$ has no zero in $(0,r_1)$ (the number of zeros there would be even, but $n-1$ zeros are already accounted for in $(r_1,r_n)$ and only one zero remains). Also, since $Q(r_n)>0$ and $Q$ is monic, $Q$ cannot have a simple zero in $(r_n,\infty)$: such a zero would force $Q(r_n)<0$. The remaining real zero is therefore negative; call it $s_0<0$. This proves the zero structure in part 2. The case $n=1$ is immediate from (1.16), or from the same sign argument: $Q=\pi_1+c$ is linear, $Q(0)>0$ and $Q(r_1)=c>0$, so its unique zero is negative.

It remains to prove (2.22). At $t_j$ we have $Q(t_j)=\pi_n(t_j)$. Since $t_j\in(r_j,r_{j+1})$, the number of $r$-zeros greater than $t_j$ is $n-j$, so
$$
\operatorname{sgn}Q(t_j)=(-1)^{n-j},
\qquad j=1,\dots,n-1.
\tag{2.26}
$$
This is the same sign as $Q(r_j)$ in (2.24). Since $Q$ has exactly one simple zero $s_j$ in $(r_j,r_{j+1})$ and changes sign there, the point $t_j$ must lie to the left of $s_j$; hence $t_j<s_j<r_{j+1}<t_{j+1}$ for $1\le j\le n-2$, and $t_{n-1}<s_{n-1}<r_n$ for $j=n-1$. This is (2.22).

Finally, (2.23) follows by sign counting. For $j\ge1$, $s_j\in(t_j,t_{j+1})$ (with $t_n=+\infty$) means that exactly $n-1-j$ zeros $t_{j+1},\dots,t_{n-1}$ are greater than $s_j$, so $\operatorname{sgn}\pi_{n-1}(s_j)=(-1)^{n-1-j}$. For $j=0$, all $n-1$ roots $t_k$ are greater than $s_0<0$, so the sign is $(-1)^{n-1}=(-1)^{n-1-0}$ as well. Since $Q$ is monic of degree $n$ with ordered zeros $s_0<0<s_1<\cdots<s_{n-1}$, at $s_j$ the number of greater zeros is $n-1-j$ for every $j=0,\dots,n-1$ (for $j=0$: $s_1,\dots,s_{n-1}$; for $j\ge1$: $s_{j+1},\dots,s_{n-1}$), so $\operatorname{sgn}Q'(s_j)=(-1)^{n-1-j}$. This proves (2.23). $\square$

### 2.6 Quadrature weights and positivity

Let $J_n$ be as in Theorem 1(b), and let $\mathcal Q_{n,\alpha}$ have roots $(s_j)_{j\in J_n}$ and Lagrange weights $\lambda_j$ defined by (1.11). Let $h_k$ denote the squared norms of the monic orthogonal polynomials $\pi_k$ for $w_\alpha$ (and $h_0=\int w_\alpha$).

**Lemma 2.9 (positive quadrature and Christoffel–Darboux formula).**

1. The quadrature formula
   $$
   \int_0^1 p(s)w_\alpha(s)\,ds=\sum_{j\in J_n}\lambda_j\,p(s_j)
   \tag{2.27}
   $$
   is exact for every polynomial $p$ with
   $$
   \deg p\le
   \begin{cases}
   2n-1, & 0<\alpha<1,\\
   2n-2, & 1<\alpha<2.
   \end{cases}
   \tag{2.28}
   $$
2. For every $j\in J_n$,
   $$
   \lambda_j>0.
   \tag{2.29}
   $$
3. In fact,
   $$
   \lambda_j=
   \frac{h_{n-1}}
        {\pi_{n-1}(s_j)\,\mathcal Q'_{n,\alpha}(s_j)}
   \qquad (j\in J_n),
   \tag{2.30}
   $$
   where $\pi_0\equiv1$ and $h_0=\int_0^1w_\alpha(s)\,ds$ when $n=1$.

**Proof.** *Exactness.* Let $p$ be a polynomial with the degree bound in (2.28). Write $p=u\mathcal Q_{n,\alpha}+v$ with $\deg v\le n-1$ (and $\deg u\le n-1$ in the first case, $\deg u\le n-2$ in the second). By Lemma 2.7, $\int u\mathcal Q_{n,\alpha}w_\alpha=0$ in both cases (in the first case because $\mathcal Q_{n,\alpha}\perp\mathcal P_{n-1}$, in the second because $\deg u\le n-2$ and $\mathcal Q_{n,\alpha}\perp\mathcal P_{n-2}$). Hence
$\int pw_\alpha=\int vw_\alpha$.
The Lagrange interpolation polynomial of $v$ at the $n$ nodes $(s_j)$ equals $v$ because $\deg v\le n-1$. By the definition (1.11) of $\lambda_j$, $\int vw_\alpha=\sum_j\lambda_jv(s_j)=\sum_j\lambda_jp(s_j)$. This proves (2.27)–(2.28).

*Formula (2.30).* Since $L_j(s)=\mathcal Q_{n,\alpha}(s)/[\mathcal Q'_{n,\alpha}(s_j)(s-s_j)]$,
$$
\lambda_j=\frac1{\mathcal Q'_{n,\alpha}(s_j)}
\int_0^1\frac{\mathcal Q_{n,\alpha}(s)}{s-s_j}w_\alpha(s)\,ds.
\tag{2.31}
$$
We evaluate the integral using the Christoffel–Darboux identity (2.15) with $k=n$, $t=s_j$. First suppose $1<\alpha<2$, so $\mathcal Q_{n,\alpha}=\pi_n+c\pi_{n-1}$; at $t=s_j$ we have $\mathcal Q_{n,\alpha}(s_j)=0$, hence $\pi_n(s_j)=-c\pi_{n-1}(s_j)$. Then (2.15) gives
$$
\sum_{k=0}^{n-1}\frac{\pi_k(s)\pi_k(s_j)}{h_k}
=
\frac{\pi_n(s)\pi_{n-1}(s_j)-\pi_{n-1}(s)\pi_n(s_j)}
     {h_{n-1}(s-s_j)}
=
\frac{\pi_{n-1}(s_j)\bigl(\pi_n(s)+c\pi_{n-1}(s)\bigr)}
     {h_{n-1}(s-s_j)}
=
\frac{\pi_{n-1}(s_j)\,\mathcal Q_{n,\alpha}(s)}
     {h_{n-1}(s-s_j)}.
$$
Integrating both sides against $w_\alpha(s)$ and using orthogonality ($\int\pi_k w_\alpha=0$ for $k\ge1$, $\pi_0=1$, $\int w_\alpha=h_0$), we get
$$
1
=\frac{\pi_{n-1}(s_j)}{h_{n-1}}
\int_0^1\frac{\mathcal Q_{n,\alpha}(s)}{s-s_j}w_\alpha(s)\,ds,
$$
so the integral equals $h_{n-1}/\pi_{n-1}(s_j)$. Substitution into (2.31) proves (2.30).

If $0<\alpha<1$, then $\mathcal Q_{n,\alpha}=\pi_n$; the same computation with $c=0$ (i.e. $\pi_n(s_j)=0$) gives the same formula (2.30), using $\pi_{n-1}(s_j)\pi_n(s)/(s-s_j)$ on the right.

*Positivity.* By Lemma 2.5 and (2.23), for $1<\alpha<2$ we have $\operatorname{sgn}\pi_{n-1}(s_j)=\operatorname{sgn}\mathcal Q'_{n,\alpha}(s_j)$ for every $j$, and $h_{n-1}>0$, so $\lambda_j>0$. For $0<\alpha<1$, both roots of $\pi_n$ and $\pi_{n-1}$ lie in $(0,1)$ and interlace; at a zero $s_j$ of $\pi_n$ (ordered $0<s_1<\cdots<s_n<1$), the $t$-zeros greater than $s_j$ are $t_j,\dots,t_{n-1}$ (count $n-j$), while $\pi_n$ has $n-j$ zeros greater than $s_j$ as well. Hence $\operatorname{sgn}\pi_{n-1}(s_j)=\operatorname{sgn}\pi'_n(s_j)=(-1)^{n-j}$, so again (2.30) gives $\lambda_j>0$. (For $n=1$, $\pi_0=1$ and $\mathcal Q'_{1,\alpha}=1$, so $\lambda_1=h_0>0$.) $\square$

### 2.7 Rational quadrature approximant, residues, and Pick indices

We now identify the rational function produced by the positive quadrature with $R_{n,\alpha}$.

**Lemma 2.10.** For $j\in J_n$ set $z_j:=-1/s_j$. Then
$$
Q_{n,\alpha}(z)=\prod_{j\in J_n}(1+zs_j).
\tag{2.32}
$$
Define
$$
H_n(z):=c_\alpha\sum_{j\in J_n}\frac{\lambda_j}{1+zs_j}.
\tag{2.33}
$$
Then
$$
H_n(z)=h(z)+
\begin{cases}
O(z^{2n}), & 0<\alpha<1,\\
O(z^{2n-1}), & 1<\alpha<2,
\end{cases}
\qquad z\to0,
\tag{2.34}
$$
and moreover
$$
R_{n,\alpha}(z)=
\begin{cases}
1+z\,H_n(z), & 0<\alpha<1,\\
1+\alpha z+z^2\,H_n(z), & 1<\alpha<2.
\end{cases}
\tag{2.35}
$$

**Proof.** Since $Q_{n,\alpha}(0)=1$ and its zeros are exactly $z_j=-1/s_j$ (simple), and $\prod_{j\in J_n}(1+zs_j)$ has the same zeros and value $1$ at $z=0$, the two degree-$n$ polynomials are equal, proving (2.32).

By the exactness (2.28), for every $k$ up to $2n-1$ (first case) or $2n-2$ (second case),
$$
\sum_{j\in J_n}\lambda_js_j^k=\int_0^1s^kw_\alpha(s)\,ds.
$$
Expanding $(1+zs_j)^{-1}=\sum_{k\ge0}(-z)^k s_j^k$ and integrating $h(z)=c_\alpha\int w_\alpha(s)/(1+zs)\,ds$, we obtain (2.34) by comparing the Taylor coefficients up to the exactness degree.

Now compare with the Padé approximant. If $0<\alpha<1$, (2.19) and the definition $N=(Q_{n,\alpha}-P_{n,\alpha})/z$ gave
$N(z)+Q_{n,\alpha}(z)h(z)=O(z^{2n})$ with $\deg N\le n-1$. Hence $H^{\mathrm{P}}:=-N/Q_{n,\alpha}$ satisfies $H^{\mathrm{P}}(z)-h(z)=O(z^{2n})$ because $Q_{n,\alpha}(0)=1$. Both $H_n$ and $H^{\mathrm{P}}$ have denominator $Q_{n,\alpha}$ (up to a nonzero constant), and both have numerators of degree at most $n-1$ by (2.32)–(2.33). Therefore
$$
H_n-H^{\mathrm{P}}=O(z^{2n}),
$$
but the left side is a rational function with denominator $Q_{n,\alpha}$ whose numerator has degree at most $n-1<2n$. Hence the numerator vanishes identically, so $H_n=H^{\mathrm{P}}$. Since $N=-H^{\mathrm{P}}Q_{n,\alpha}=-H_nQ_{n,\alpha}$ and $Q_{n,\alpha}-P_{n,\alpha}=zN$, we get $P_{n,\alpha}/Q_{n,\alpha}=1+zH_n(z)$.

If $1<\alpha<2$, let $N(z):=Q_{n,\alpha}(z)(1+\alpha z)-P_{n,\alpha}(z)$. From (2.20), $N(0)=0$; its $z$-coefficient vanishes because $P_{n,\alpha}(0)=Q_{n,\alpha}(0)=1$ and comparison of the $z^1$ coefficient in (1.8) gives $P'_{n,\alpha}(0)=Q'_{n,\alpha}(0)+\alpha Q_{n,\alpha}(0)$. Hence $N(z)=z^2M(z)$ with $\deg M\le n-1$. Equation (2.20) gives
$M(z)+Q_{n,\alpha}(z)h(z)=O(z^{2n-1})$, so $H^{\mathrm{P}}:=-M/Q_{n,\alpha}$ satisfies $H^{\mathrm{P}}-h=O(z^{2n-1})$. As above, $H_n-H^{\mathrm{P}}=O(z^{2n-1})$ has numerator degree $\le n-1$, and $2n-1>n-1$ for all $n\ge1$ (for $n=1$, $2n-1=1$ and the numerator has degree $\le0$), so $H_n=H^{\mathrm{P}}$. Then $N=z^2M=-z^2H^{\mathrm{P}}Q_{n,\alpha}$ gives $P_{n,\alpha}=Q_{n,\alpha}(1+\alpha z)+z^2H_nQ_{n,\alpha}$, i.e. the second line of (2.35). $\square$

**Proof of Theorem 1(c).** We use the elementary partial-fraction identities, valid for $z\ne z_j$:
$$
\frac{z}{1+zs_j}=\frac{z_j^2}{z_j-z}-z_j,
\qquad
\frac{z^2}{1+zs_j}
=-\frac{z_j^3}{z_j-z}-z_j^2-z_jz,
\qquad z_j=-\frac1{s_j}.
\tag{2.36}
$$
Let us verify the second identity: since $1+zs_j=(z_j-z)/z_j$,
$$
\frac{z^2}{1+zs_j}=\frac{z_jz^2}{z_j-z}
=\frac{z_j^3}{z_j-z}-z_j^2-z_jz,
$$
by polynomial division (multiply the right side by $z_j-z$ to get $z_j^3-(z_j^2+z_jz)(z_j-z)=z_j^3-(z_j^3-z_jz^2)=z_jz^2$).

For $0<\alpha<1$, inserting (2.36) into (2.35) gives
$$
R_{n,\alpha}(z)
=1+c_\alpha\sum_{j=1}^n\lambda_j\left(\frac{z_j^2}{z_j-z}-z_j\right)
=C_{n,\alpha}+\sum_{j=1}^n\frac{c_\alpha\lambda_jz_j^2}{z_j-z},
$$
where $C_{n,\alpha}=1-c_\alpha\sum_j\lambda_jz_j$ is a constant (it equals the limit in (1.9) by uniqueness of the partial fraction decomposition). Each $z_j=-1/s_j<-1$, and $z_j^2>0$, $\lambda_j>0$, so all residues $w_j=c_\alpha\lambda_jz_j^2$ are positive. By Lemma 2.11 below, $\kappa_+=n$ and $\kappa_-=0$.

For $1<\alpha<2$, inserting (2.36) into (2.35) gives
$$
R_{n,\alpha}(z)
=1+\alpha z+c_\alpha\sum_{j=0}^{n-1}\lambda_j
\left(-\frac{z_j^3}{z_j-z}-z_j^2-z_jz\right)
=C_{n,\alpha}+\sum_{j=0}^{n-1}\frac{c_\alpha\lambda_jz_j^3}{z_j-z},
$$
since the coefficient of $z$ vanishes (the rational function is proper; equivalently this is forced by comparison at infinity). Since $c_\alpha\lambda_j>0$, the residue sign equals $\operatorname{sgn}z_j$: the residue at $z_0>0$ is positive, and the $n-1$ residues at $z_j<-1$ are negative. Lemma 2.11 then gives $\kappa_+=1$ and $\kappa_-=n-1$. $\square$

### 2.8 The atomic rational kernel lemma

For completeness we record the elementary inertia statement for rational functions with real simple poles; it is essentially Lemma 1 of the archived Krein II m5 report, and we give a short proof.

**Lemma 2.11.** Let $m\ge1$, let $t_1,\dots,t_m\in\mathbb R$ be pairwise distinct, and let $w_1,\dots,w_m\in\mathbb R\setminus\{0\}$. Define
$$
R(z):=C+\sum_{j=1}^m\frac{w_j}{t_j-z}.
\tag{2.37}
$$
Then
$$
K_R(z,w)=\sum_{j=1}^m\frac{w_j}{(t_j-z)(t_j-\bar w)},
\tag{2.38}
$$
and
$$
\kappa_+(R)=\#\{j:w_j>0\},\qquad
\kappa_-(R)=\#\{j:w_j<0\}.
\tag{2.39}
$$

**Proof.** Formula (2.38) is a direct computation:
$$
\frac1{t_j-z}-\frac1{t_j-\bar w}
=\frac{z-\bar w}{(t_j-z)(t_j-\bar w)}.
$$
For a tuple $Z=(z_1,\dots,z_p)\in\mathbb C_+^p$ of distinct points, define the Cauchy matrix $U\in\mathbb C^{p\times m}$ by $U_{a,j}:=(t_j-z_a)^{-1}$. Then (2.38) says
$$
K_R(Z)=U\,\operatorname{diag}(w_1,\dots,w_m)\,U^*.
\tag{2.40}
$$
Let $m_+:=\#\{w_j>0\}$, $m_-:=\#\{w_j<0\}$. By Sylvester's law of inertia, $n_+(K_R(Z))\le m_+$ and $n_-(K_R(Z))\le m_-$ for every $p,Z$, so $\kappa_\pm(R)\le m_\pm$. Conversely, choose $p=m$ distinct points $z_a\in\mathbb C_+$; the Cauchy matrix $U$ is invertible (its determinant is $\prod_{a<b}(z_b-z_a)\prod_{a<b}(t_a-t_b)/\prod_{a,b}(t_j-z_a)\ne0$, since the $z_a$ are distinct in $\mathbb C_+$ and the $t_j$ are distinct real numbers). Hence $K_R(Z)$ is congruent to $\operatorname{diag}(w_1,\dots,w_m)$, and its inertia is $(m_+,m_-,0)$. Thus $\kappa_+(R)=m_+$ and $\kappa_-(R)=m_-$. $\square$

---

## 3. Endpoint and limiting discussion

### 3.1 Proof of Corollary 1

For $n=1$, (1.5) gives
$$
Q_{1,\alpha}(z)=1+\frac1{2}\binom{1-\alpha}{1}\binom{1}{1}z
=1+\frac{1-\alpha}{2}z,
$$
and
$$
P_{1,\alpha}(z)=1+\frac{1+\alpha}{2}z.
$$
The unique zero of $Q_{1,\alpha}$ is $z_1=2/(\alpha-1)$. The residue in the representation $R_{1,\alpha}(z)=C_{1,\alpha}+w_1/(z_1-z)$ is
$$
w_1=-\frac{P_{1,\alpha}(z_1)}{Q'_{1,\alpha}(z_1)}
=-\frac{1+\frac{1+\alpha}{2}\cdot\frac{2}{\alpha-1}}{(1-\alpha)/2}.
$$
Since $1+\frac{1+\alpha}{\alpha-1}=\frac{2\alpha}{\alpha-1}$ and $(1-\alpha)/2=-(\alpha-1)/2$, this equals
$$
w_1=-\frac{2\alpha/(\alpha-1)}{-(\alpha-1)/2}
=\frac{4\alpha}{(\alpha-1)^2}>0.
$$
This proves (1.16)–(1.17). The sign of $z_1$ is positive if $1<\alpha<2$ and negative with $|z_1|>1$ if $0<\alpha<1$, giving the last assertion. $\square$

### 3.2 Proof of Corollary 2

* $\alpha=0$: In (1.5), both sums have the same binomial coefficient $\binom{n}{j}$ and hence $P_{n,0}=Q_{n,0}$, so $R_{n,0}=1$; its Pick kernel is identically zero.
* $\alpha=1$: $\binom{n-1}{j}=0$ for $j>n-1$ when $n-1$ is a nonnegative integer, so $\deg Q_{n,1}\le n-1$. Lemma 2.1 remains valid as a polynomial identity in $\alpha$ by continuity (or direct substitution), so $Q_{n,1}(z)(1+z)-P_{n,1}(z)=O(z^{2n+1})$; the left side is a polynomial of degree at most $n$, hence is zero. Thus $P_{n,1}=(1+z)Q_{n,1}$ and $R_{n,1}=1+z$.
* $\alpha=2$: for $n\ge2$, $\binom{n-2}{j}=0$ for $j>n-2$, so $\deg Q_{n,2}\le n-2$. The same argument gives $Q_{n,2}(z)(1+z)^2-P_{n,2}(z)=O(z^{2n+1})$; the left side has degree at most $n$, hence is zero, so $R_{n,2}=(1+z)^2$. For $n=1$, (1.16) with $\alpha=2$ gives $Q_{1,2}=1-\frac12z$, $P_{1,2}=1+\frac32z$, root $z_1=2$, residue $w_1=4\cdot2/(1)^2=8>0$, and $\kappa_+=1,\kappa_-=0$.

This proves Corollary 2. $\square$

### 3.3 Behaviour as $\alpha\to1$ and $\alpha\to2$

For fixed $n\ge2$, as $\alpha\downarrow1$ the leading coefficient $q_n=\binom{n-\alpha}{n}/C_n\to\binom{n-1}{n}/C_n=0$, so one pole escapes to $+\infty$; simultaneously the Padé approximant tends (after cancellation of a common factor) to $1+z$. As $\alpha\uparrow2$, for fixed $n\ge2$ the denominator degree drops by $2$ and the approximant tends to the exact polynomial $(1+z)^2$. The index formula (1.15) therefore exhibits a genuine jump at $\alpha=1$ and a collapse of the ghost count at $\alpha=2$. At $n=1$, there is no jump at $\alpha=1$ in the indices (both sides give $\kappa_+=1,\kappa_-=0$), but the pole moves from $(-\infty,-1)$ through infinity to $(0,\infty)$; at $\alpha=2$ the $n=1$ approximant still has one positive pole and $\kappa_+=1$. These endpoint details are included in Theorem 1/Corollary 2 and are checked symbolically in `verify.py`.

---

## 4. Relation to archived work and scope

### 4.1 Relation to archived Krein I/II reports

* The archived Krein I m3 report (`results/fractional_krein_space_findings/swarm_smy58rl4k_m3/report.md`) computes the Pick-kernel indices of the principal branch $f_\alpha(z)=z^\alpha$ on $\mathbb C_+$: for $0<\alpha<1$, $\kappa_-=0,\kappa_+=\infty$; for $1<\alpha<2$, $\kappa_+=1,\kappa_-=\infty$; and at $\alpha=2$, $\kappa_+=\kappa_-=1$. The present theorem concerns *rational Padé approximants* to the shifted branch $(1+z)^\alpha$, not the branch-cut kernel itself. The rational approximants reproduce the finite wing of the archived index: $\kappa_-=0$ for $0<\alpha<1$ and $\kappa_+=1$ for $1<\alpha<2$, while the infinite wing is truncated to $n$ (for $0<\alpha<1$) or $n-1$ (for $1<\alpha<2$). No branch-cut assertion beyond the rational $R_{n,\alpha}$ is claimed.
* The archived Krein II m5 report (`results/fractional_krein_space_findings_ii/swarm_smy5apaiy_m5/report.md`) proves in its Lemma 1 that a finite atomic rational kernel has $\kappa_+=p$, $\kappa_-=q$ according to the signs of its residues; Lemma 2.11 above reproves this elementary fact for completeness. The new content here is the explicit determination and sign of the poles and residues of the diagonal Padé approximants (Theorems 1(b)–(c)), not the atomic inertia lemma.
* The question of Mittag–Leffler Weyl functions is not addressed here. In particular, no assertion is made about zeros or generalized Nevanlinna indices of $E_\alpha(-z)$ or $E_\alpha(-z)^{-1}$.

### 4.2 Scope and limitations

1. **Order range.** The theorem is complete for $0<\alpha<1$ and $1<\alpha<2$, with the singular endpoints $\alpha=0,1,2$ analyzed separately. No statement is made for $\alpha>2$ or for complex $\alpha$.
2. **Padé type.** Only diagonal $[n/n]$ Padé approximants at $z=0$ are treated. Off-diagonal $[m/n]$ approximants generally have nonreal poles (for $m\ne n$); their inertia is outside the scope. The rational function $R_{n,\alpha}$ is a meromorphic generalized Nevanlinna function with real poles off $\mathbb C_+$, so no branch-cut caveat is needed; the $z^\alpha$ branch cut is shifted to $(-\infty,-1]$ in $(1+z)^\alpha$.
3. **Proof versus verification.** The proof is analytic and relies only on the classical Pfaff–Saalschütz summation, Stieltjes inversion/Cauchy representation, and standard orthogonal polynomial facts (zeros, interlacing, Christoffel–Darboux). The script `verify.py` is a deterministic symbolic/high-precision consistency check, not a substitute for the proof.
4. **No operator realization.** No self-adjoint operator in a Pontryagin space, boundary triple, or physical ghost-state interpretation is constructed. The result is the exact Pick-kernel index computation for the rational Padé approximants.
5. **No literature-priority claim.** The explicit Padé formula for $(1+z)^\alpha$ is classical; the residue-sign/index computation for the rational approximants is proved here in a self-contained way.

---

## 5. Verification summary

`verify.py` performs deterministic symbolic checks in SymPy and high-precision checks in mpmath (60 decimal digits). It checks, for multiple rational and non-rational $\alpha$ in both regimes and several $n$:

1. The coefficient identity of Lemma 2.1 exactly (symbolic for symbolic $\alpha$ with small $n$, and rational $\alpha$ for larger $n$).
2. The polynomial interpolation condition $Q_{n,\alpha}(1+z)^\alpha-P_{n,\alpha}=O(z^{2n+1})$ by exact Taylor coefficient comparison.
3. The Stieltjes representations (2.7) and (2.10) at several complex/real points by high-precision quadrature.
4. Orthogonality of $\mathcal Q_{n,\alpha}$ to $\mathcal P_{n-1}$ ($\alpha<1$) and $\mathcal P_{n-2}$ ($\alpha>1$), and the decomposition (2.18) including $c_{n,\alpha}=(n+\alpha)/(2(2n+1))$.
5. The zero structure of $\mathcal Q_{n,\alpha}$ and $Q_{n,\alpha}$ (real simple roots, locations), and the sign identities (2.23).
6. The Christoffel–Darboux formula (2.30) for the quadrature weights and their positivity.
7. The residue formulas (1.12)/(1.14) and the identities (2.36).
8. Direct finite Pick-matrix inertia computation for $K_{R_{n,\alpha}}(Z)$ on sample tuples $Z\in\mathbb C_+^m$, recovering $(\kappa_+,\kappa_-)=(n,0)$ for $\alpha<1$ and $(1,n-1)$ for $\alpha>1$.
9. The endpoint identities in Corollary 2, including $R_{1,2}$ and its residue $8$.
10. Corollary 1 at $n=1$ for both regimes.

The last line of the saved output `verify_output.txt` is `ALL CHECKS PASSED`.
