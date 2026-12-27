# Fractional $q$-Sturm–Liouville Dirichlet problem: determinant, zero-free disk, and meromorphic continuation

**Swarm:** `smy57ytle`, member `m6` (direction `d7`).  
**Status:** unconditional under the stated hypotheses.  This report makes no literature-priority claim.

---

## 0. Summary

We study the Caputo fractional $q$-Sturm–Liouville Dirichlet problem of order
$1<\alpha\le 2$ on the $q$-lattice $(0,1]$,
$$
{}^{C}D_q^\alpha y=\mu y\quad(0<x\le1),\qquad y\in\mathcal S_\alpha,\qquad y(1)=0,
\tag{0.1}
$$
where $\mathcal S_\alpha$ is the space of absolutely convergent fractional power
series $y(x)=\sum_{n\ge0}c_nx^{1+\alpha n}$ on $[0,1]$.  Its characteristic
determinant is the $q$-Mittag–Leffler function
$$
E_{\alpha,2}^{(q)}(\mu)=\sum_{n=0}^\infty\frac{\mu^n}{\Gamma_q(\alpha n+2)}.
\tag{0.2}
$$
We prove three things.

1. **Exact spectral characterization.** For $0<\mu$ in the convergence disk
   $|\mu|<R_\alpha:=(1-q)^{-\alpha}$, problem (0.1) has a nonzero solution in
   $\mathcal S_\alpha$ if and only if $E_{\alpha,2}^{(q)}(\mu)=0$, and then the
   eigenspace is one-dimensional, spanned by
   $y_\mu(x)=xE_{\alpha,2}^{(q)}(\mu x^\alpha)$.  For $|\mu|\ge R_\alpha$ there
   is no nonzero solution in $\mathcal S_\alpha$.
2. **Explicit zero-free spectrum disk.** The determinant has no zeros in
   $|\mu|<\Gamma_q(\alpha+2)$; consequently (0.1) has no eigenvalues in the
   explicit disk $|\mu|<\Gamma_q(\alpha+2)$ (which lies inside
   $|\mu|<R_\alpha$).
3. **Meromorphic continuation and poles.** For all real $\alpha,\beta>0$ the
   series $E_{\alpha,\beta}^{(q)}(\lambda)$ continues meromorphically to
   $\mathbb C$ with simple poles
   $\lambda_k=(1-q)^{-\alpha}q^{-\alpha k}$ ($k\ge0$) and explicit residues;
   the continuation is given by a globally convergent partial-fraction series.
   An explicit resolvent formula for polynomial right-hand sides is also given
   (Corollary 2.2).

The proofs are self-contained from the archived definitions of the fractional
$q$-operators and from the product formula for $\Gamma_q$.  Deterministic
high-precision verification is recorded in `verify.py` and
`verify_output.txt`.

---

## 1. Definitions and imported elementary facts

Let $0<q<1$.  We use the definitions of the archived Volume I report
(`smy4v4gqj`, member `m3`), reproduced here for self-containedness:

$$
\Gamma_q(z)=\frac{(1-q)^{1-z}(q;q)_\infty}{(q^z;q)_\infty}
=(1-q)^{1-z}\prod_{k=0}^\infty\frac{1-q^{k+1}}{1-q^{k+z}},
\qquad
\frac1{\Gamma_q(z)}=(1-q)^{z-1}\frac{(q^z;q)_\infty}{(q;q)_\infty}.
\tag{1.1}
$$
We have $\Gamma_q(z+1)=[z]_q\Gamma_q(z)$, $[z]_q=(1-q^z)/(1-q)$, and
$\Gamma_q(1)=\Gamma_q(2)=1$.  For $n\in\mathbb N_0$, $1/\Gamma_q(-n)=0$.

The Jackson derivative and Al–Salam fractional $q$-integral act diagonally on
powers:
$$
D_qx^\beta=\frac{\Gamma_q(\beta+1)}{\Gamma_q(\beta)}x^{\beta-1},
\qquad
I_q^\alpha x^\beta=\frac{\Gamma_q(\beta+1)}{\Gamma_q(\beta+\alpha+1)}x^{\beta+\alpha}
\quad(\beta>-1,\ \alpha>0).
\tag{1.2}
$$
For $\alpha>0$, $\alpha\notin\mathbb N$, with $m=\lfloor\alpha\rfloor+1$, the
Riemann–Liouville and Caputo derivatives are
$$
D_q^\alpha f=D_q^mI_q^{m-\alpha}f,\qquad
{}^{C}D_q^\alpha f=I_q^{m-\alpha}D_q^m f;
\tag{1.3}
$$
for $\alpha\in\mathbb N$ one has $m=\alpha$ and ${}^{C}D_q^\alpha=D_q^\alpha$.
In particular, for $1<\alpha\le2$ and $\beta>1$,
$$
{}^{C}D_q^\alpha x^\beta
=\frac{\Gamma_q(\beta+1)}{\Gamma_q(\beta+1-\alpha)}x^{\beta-\alpha},
\qquad
{}^{C}D_q^\alpha x=0.
\tag{1.4}
$$
For $\beta>1$, formula (1.4) follows from the diagonal Riemann–Liouville
formula (1.2) and the fact that the two Caputo boundary subtractions at $0$
vanish; at $\beta=1$, the subtraction cancels the diagonal term.  We also use
the standard Euler expansion
$$
(z;q)_\infty=\sum_{k=0}^\infty\frac{(-1)^kq^{k(k-1)/2}}{(q;q)_k}z^k
\qquad(z\in\mathbb C),
\tag{1.5}
$$
which is the $a=0$ case of the $q$-binomial theorem (equivalently Euler's
identity; cited in the archived report).

For real $\alpha,\beta>0$ put
$$
E_{\alpha,\beta}^{(q)}(\lambda):=\sum_{n=0}^\infty
\frac{\lambda^n}{\Gamma_q(\alpha n+\beta)}.
\tag{1.6}
$$
This is the same normalization as in the archived Volume I report.  We record
that its power-series radius is
$$
R_\alpha=(1-q)^{-\alpha}.
\tag{1.7}
$$
Indeed, by (1.1) and
$(a;q)_\alpha=(a;q)_\infty/(aq^\alpha;q)_\infty$,
$$
\frac{1/\Gamma_q(\alpha(n+1)+\beta)}{1/\Gamma_q(\alpha n+\beta)}
=\frac{(1-q)^\alpha}{(q^{\alpha n+\beta};q)_\alpha}
\longrightarrow (1-q)^\alpha,
\tag{1.8}
$$
which is the archived radius lemma (`smy4yp98g`, member `m3`, Lemma 3).  We
shall also obtain the zero-free disk below from the same product formula.

---

## 2. Main results

### Theorem 2.1 ($q$-Mittag–Leffler determinant)

Let $0<q<1$ and $\alpha,\beta>0$ be real.

1. **Analytic disk.** $E_{\alpha,\beta}^{(q)}$ is holomorphic in
   $|\lambda|<R_\alpha=(1-q)^{-\alpha}$ and is represented there by (1.6).
2. **Zero-free disk.** $E_{\alpha,\beta}^{(q)}$ has no zeros in
   $$
   |\lambda|<r_{\alpha,\beta}:=\frac{\Gamma_q(\alpha+\beta)}{\Gamma_q(\beta)}.
   \tag{2.1}
   $$
   Moreover $0<r_{\alpha,\beta}\le R_\alpha$.  For $\beta=2$ one has
   $r_{\alpha,2}=\Gamma_q(\alpha+2)$.
3. **Meromorphic continuation.** The function extends meromorphically to
   $\mathbb C$ by
   $$
   E_{\alpha,\beta}^{(q)}(\lambda)
   =\frac{(1-q)^{\beta-1}}{(q;q)_\infty}
   \sum_{k=0}^{\infty}
   \frac{(-1)^kq^{\frac{k(k-1)}2+\beta k}}{(q;q)_k}\,
   \frac{1}{1-\lambda(1-q)^\alpha q^{\alpha k}},
   \tag{2.2}
   $$
   which converges locally uniformly on $\mathbb C\setminus\Lambda$, where
   $$
   \Lambda=\{\lambda_k:=(1-q)^{-\alpha}q^{-\alpha k}:k\in\mathbb N_0\}.
   \tag{2.3}
   $$
   Every $\lambda_k$ is a simple pole with residue
   $$
   \operatorname*{Res}_{\lambda=\lambda_k}E_{\alpha,\beta}^{(q)}
   =-\frac{(1-q)^{\beta-1-\alpha}}{(q;q)_\infty}
   \frac{(-1)^kq^{\frac{k(k-1)}2+(\beta-\alpha)k}}{(q;q)_k}.
   \tag{2.4}
   $$
   There are no other poles.

### Theorem 2.2 (fractional $q$-Sturm–Liouville Dirichlet problem)

Let $0<q<1$ and $1<\alpha\le2$.  Define the coefficient space
$$
\mathcal S_\alpha
=\left\{y(x)=\sum_{n=0}^\infty c_nx^{1+\alpha n}:
\sum_{n=0}^\infty|c_n|<\infty\right\}.
\tag{2.5}
$$
For $\mu\in\mathbb C$ consider (0.1): ${}^{C}D_q^\alpha y=\mu y$ on $(0,1]$,
$y\in\mathcal S_\alpha$, $y(1)=0$.  (The condition $y(0^+)=0$ is automatic
from (2.5).)

1. If $|\mu|<R_\alpha=(1-q)^{-\alpha}$, then every solution of
   ${}^{C}D_q^\alpha y=\mu y$ in $\mathcal S_\alpha$ has the form
   $$
   y(x)=c\,xE_{\alpha,2}^{(q)}(\mu x^\alpha),\qquad c\in\mathbb C.
   \tag{2.7}
   $$
   Hence (0.1) has a nonzero solution in $\mathcal S_\alpha$ if and only if
   $$
   E_{\alpha,2}^{(q)}(\mu)=0,
   \tag{2.6}
   $$
   and in that case the solution space is one-dimensional.2. If $|\mu|\ge R_\alpha$, then (0.1) has only the zero solution in
   $\mathcal S_\alpha$.
3. In particular, (0.1) has no nonzero eigenvalue in
   $$
   |\mu|<\Gamma_q(\alpha+2).
   \tag{2.8}
   $$

Equivalently, for the operator $-{}^{C}D_q^\alpha$ with Dirichlet condition
$y(1)=0$, the eigenvalues in $|\lambda|<\Gamma_q(\alpha+2)$ are absent, and
the full eigenvalue set in the class $\mathcal S_\alpha$ is contained in
$\{|\mu|<R_\alpha\}$ and equals the zero set of $E_{\alpha,2}^{(q)}$ there
(with $\lambda=-\mu$).

### Corollary 2.3 (explicit resolvent for polynomial data)

Let $0<q<1$, $1<\alpha\le2$, $|\mu|<\Gamma_q(\alpha+2)$, and let
$f(x)=\sum_{m=0}^M f_mx^m$ be a polynomial.  Put
$$
y_{p}(x;\mu)=\sum_{m=0}^M f_m\Gamma_q(m+1)\sum_{n=0}^{\infty}
\frac{\mu^n x^{m+\alpha(n+1)}}{\Gamma_q(m+\alpha(n+1)+1)}.
\tag{2.9}
$$
Then the series converges absolutely on $[0,1]$, and
$$
y(x)=y_p(x;\mu)-\frac{y_p(1;\mu)}{E_{\alpha,2}^{(q)}(\mu)}
\,xE_{\alpha,2}^{(q)}(\mu x^\alpha)
\tag{2.10}
$$
is the unique solution among functions of the form
$y_p(x;\mu)+\sum_{n\ge0}d_nx^{1+\alpha n}$ with $\sum_{n\ge0}|d_n|<\infty$ of
$$
{}^{C}D_q^\alpha y-\mu y=f,\qquad y(0^+)=y(1)=0.
\tag{2.11}
$$

---

## 3. Proofs

### 3.1 Lemma (log-convexity of $\Gamma_q$ and monotone ratio)

For $0<q<1$, $\Gamma_q$ is positive and strictly log-convex on $(0,\infty)$:
$$
(\log\Gamma_q)''(z)
=\sum_{k=0}^{\infty}
\frac{(\log q)^2q^{z+k}}{(1-q^{z+k})^2}>0.
\tag{3.1}
$$
Consequently, for every $\alpha,\beta>0$ the sequence
$$
\rho_n:=\frac{\Gamma_q(\alpha n+\alpha+\beta)}{\Gamma_q(\alpha n+\beta)},
\qquad n\ge0,
\tag{3.2}
$$
is strictly increasing, and
$$
\lim_{n\to\infty}\rho_n=(1-q)^{-\alpha}=R_\alpha,
\qquad
\inf_{n\ge0}\rho_n=\rho_0=\frac{\Gamma_q(\alpha+\beta)}{\Gamma_q(\beta)}.
\tag{3.3}
$$

*Proof.*  From (1.1),
$$
\log\Gamma_q(z)=(1-z)\log(1-q)+\log(q;q)_\infty
-\sum_{k=0}^\infty\log(1-q^{z+k}),
$$
and differentiating twice gives (3.1); the series is locally uniformly
convergent on $(0,\infty)$.  Strict convexity implies that
$z\mapsto\log\Gamma_q(z+\alpha)-\log\Gamma_q(z)$ is strictly increasing
(indeed its derivative is
$\int_z^{z+\alpha}(\log\Gamma_q)''(u)\,du>0$).  Taking
$z=\alpha n+\beta$ shows that $\rho_n$ is strictly increasing.  Finally,
$$
\frac{\Gamma_q(z+\alpha)}{\Gamma_q(z)}
=(1-q)^{-\alpha}\frac{(q^z;q)_\infty}{(q^{z+\alpha};q)_\infty}
\longrightarrow(1-q)^{-\alpha}\qquad(z\to+\infty),
$$
because $(q^z;q)_\infty\to1$.  This proves (3.3). $\square$

### 3.2 Lemma (zero-free disk for positive-coefficient power series)

Let $f(\lambda)=\sum_{n=0}^\infty c_n\lambda^n$ with $c_n>0$ and radius of
convergence $R>0$.  Put $r=\inf_{n\ge0}c_n/c_{n+1}>0$.  Then $f$ has no zero
in $|\lambda|<r$.

*Proof.*  For $N\ge1$ let $P_N(\lambda)=\sum_{n=0}^Nc_n\lambda^n$.  We first
recall Eneström–Kakeya for $P_N$.  Let
$r_N=\min_{0\le n\le N-1}c_n/c_{n+1}\ge r$, put $w=\lambda/r_N$, and
$d_n=c_nr_N^n$.  Then $d_n/d_{n+1}=(c_n/c_{n+1})/r_N\ge1$, so
$d_0\ge d_1\ge\cdots\ge d_N>0$.  For $|w|<1$,
$$
(1-w)P_N(r_Nw)
=d_0+\sum_{n=1}^N(d_n-d_{n-1})w^n-d_Nw^{N+1}.
$$
All coefficients except $d_0$ are non-positive, hence for $|w|<1$
$$
\left|(1-w)P_N(r_Nw)-d_0\right|
\le\sum_{n=1}^N(d_{n-1}-d_n)|w|^n+d_N|w|^{N+1}
<d_0.
$$
Thus $(1-w)P_N(r_Nw)\ne0$, and since $w\ne1$, $P_N$ has no zero in
$|\lambda|<r_N$; a fortiori no zero in $|\lambda|<r$.

Now suppose $f(\lambda_0)=0$ with $|\lambda_0|<r$.  Since $f(0)=c_0>0$, the
zero has finite order $m\ge1$.  Choose $\varepsilon>0$ such that
$\overline{D(\lambda_0,\varepsilon)}\subset\{|\lambda|<r\}$ and $f$ has no
other zeros on the boundary circle $C=\partial D(\lambda_0,\varepsilon)$.
Let $m_0=\min_C|f|>0$.  The Taylor partial sums $P_N$ converge uniformly to
$f$ on $C$ (since $C$ lies inside the disk of convergence), so for large $N$,
$|P_N-f|<m_0$ on $C$.  By Rouché's theorem, $P_N$ and $f$ have the same
number of zeros inside $D(\lambda_0,\varepsilon)$, at least one.  This
contradicts the Eneström–Kakeya property of $P_N$ because
$D(\lambda_0,\varepsilon)\subset\{|\lambda|<r\}$. $\square$

### 3.3 Proof of Theorem 2.1

**1.**  Analyticity in $|\lambda|<R_\alpha$ and the radius (1.7) follow from
(1.8) (archived Lemma 3; also immediate from (1.1)).

**2.**  Here $c_n=1/\Gamma_q(\alpha n+\beta)>0$ for real $\alpha,\beta>0$ and
$n\ge0$.  By Lemma 3.1 applied with $z=\alpha n+\beta$,
$$
\frac{c_n}{c_{n+1}}
=\frac{\Gamma_q(\alpha n+\alpha+\beta)}{\Gamma_q(\alpha n+\beta)}
=\rho_n
\ge\rho_0=\frac{\Gamma_q(\alpha+\beta)}{\Gamma_q(\beta)}
=r_{\alpha,\beta}>0.
$$
Thus Lemma 3.2 gives the zero-free disk $|\lambda|<r_{\alpha,\beta}$.  Since
$\rho_0\le\lim\rho_n=R_\alpha$, we have $r_{\alpha,\beta}\le R_\alpha$.
For $\beta=2$, (1.1) gives
$\Gamma_q(2)=(1-q)^{-1}(q;q)_\infty/(q^2;q)_\infty=(1-q)^{-1}/(1-q)=1$,
hence $r_{\alpha,2}=\Gamma_q(\alpha+2)$.

**3.**  Start from the identity
$1/\Gamma_q(\alpha n+\beta)
=(1-q)^{\alpha n+\beta-1}(q^{\alpha n+\beta};q)_\infty/(q;q)_\infty$
from (1.1).  Insert (1.5) with $z=q^{\alpha n+\beta}$:
$$
\frac1{\Gamma_q(\alpha n+\beta)}
=\frac{(1-q)^{\alpha n+\beta-1}}{(q;q)_\infty}
\sum_{k=0}^{\infty}
\frac{(-1)^kq^{k(k-1)/2}}{(q;q)_k}q^{k(\alpha n+\beta)}.
\tag{3.4}
$$
For $|\lambda|<R_\alpha$ we multiply by $\lambda^n$ and sum over $n$.  The
double series is absolutely convergent, because for every fixed $n$ the
$k$-series is absolutely convergent (the factor $q^{k(k-1)/2}$ dominates) and
for every fixed $k$ the $n$-series is geometric with ratio
$\lambda(1-q)^\alpha q^{\alpha k}$ of modulus at most
$|\lambda|(1-q)^\alpha<1$.  Fubini gives
$$
E_{\alpha,\beta}^{(q)}(\lambda)
=\frac{(1-q)^{\beta-1}}{(q;q)_\infty}
\sum_{k=0}^{\infty}
\frac{(-1)^kq^{k(k-1)/2+\beta k}}{(q;q)_k}
\sum_{n=0}^{\infty}
\big(\lambda(1-q)^\alpha q^{\alpha k}\big)^n,
$$
and summing the geometric series yields (2.2).

For local uniform convergence on compact subsets of
$\mathbb C\setminus\Lambda$, fix such a compact set $K$.  Only finitely many
of the poles $\lambda_k$ can lie in a given bounded set, and none lies in
$K$, so for all $k$ in the finite exceptional range the denominators are
bounded away from $0$; for large $k$, $\lambda_k\to\infty$ uniformly on $K$
and $|\lambda(1-q)^\alpha q^{\alpha k}|\le\tfrac12$.  The coefficients
$(-1)^kq^{k(k-1)/2+\beta k}/(q;q)_k$ decay faster than any geometric
sequence, so the series (2.2) converges locally uniformly.  Thus (2.2)
defines a meromorphic continuation with at most the poles $\lambda_k$.  At
$\lambda_k$ exactly one term has a simple pole and all others are holomorphic
there; the residue of $A_k/(1-\lambda(1-q)^\alpha q^{\alpha k})$ at
$\lambda=\lambda_k$ is $-A_k\lambda_k$, where
$$
A_k=\frac{(1-q)^{\beta-1}}{(q;q)_\infty}
\frac{(-1)^kq^{k(k-1)/2+\beta k}}{(q;q)_k}.
$$
This gives (2.4).  There are no other poles. $\square$

### 3.4 Proof of Theorem 2.2

Let $y(x)=\sum_{n\ge0}c_nx^{1+\alpha n}\in\mathcal S_\alpha$.  We claim
$$
{}^{C}D_q^\alpha y(x)
=\sum_{n=1}^{\infty}c_n\,
\frac{\Gamma_q(\alpha n+2)}{\Gamma_q(\alpha n+2-\alpha)}
\,x^{1+\alpha(n-1)}.
\tag{3.5}
$$
Indeed, for $n=0$ the term $x$ satisfies ${}^{C}D_q^\alpha x=0$ by (1.4); for
$n\ge1$ the exponent $1+\alpha n>1$, so (1.4) applies and yields (3.5).  The
series on the right converges absolutely on $(0,1]$ because, by (1.8)-type
asymptotics of $\Gamma_q$ ratios, the multipliers
$\Gamma_q(\alpha n+2)/\Gamma_q(\alpha n+2-\alpha)$ tend to
$(1-q)^{-\alpha}$ and are bounded, and $\sum|c_n|<\infty$.

Equating the coefficients of like powers $x^{1+\alpha m}$ in
${}^{C}D_q^\alpha y=\mu y$ (the powers are distinct, so uniqueness of
coefficients follows by comparing the leading asymptotic as $x\to0^+$) gives
for every $m\ge0$
$$
c_{m+1}\frac{\Gamma_q(\alpha m+\alpha+2)}{\Gamma_q(\alpha m+2)}
=\mu c_m.
\tag{3.6}
$$
Since $\Gamma_q(2)=1$, induction yields
$$
c_n=c_0\,\frac{\mu^n}{\Gamma_q(\alpha n+2)}\qquad(n\ge0).
\tag{3.7}
$$

If $|\mu|<R_\alpha=(1-q)^{-\alpha}$, then by (1.1),
$$
|c_n|=|c_0|\,|\mu|^n\frac{(1-q)^{\alpha n+1}(q^{\alpha n+2};q)_\infty}{(q;q)_\infty}.
$$
Since $(q^{\alpha n+2};q)_\infty\to1$, there is $C>0$ such that
$|c_n|\le C|c_0|(|\mu|(1-q)^\alpha)^n$, so $\sum|c_n|<\infty$.  Thus
$y\in\mathcal S_\alpha$ and
$$
y(1)=\sum_{n=0}^\infty c_n
=c_0\sum_{n=0}^\infty\frac{\mu^n}{\Gamma_q(\alpha n+2)}
=c_0E_{\alpha,2}^{(q)}(\mu).
$$
The boundary condition $y(1)=0$ therefore gives: either $c_0=0$ (and then
(3.7) gives $c_n=0$ for all $n$, so $y=0$), or $c_0\ne0$ and
$E_{\alpha,2}^{(q)}(\mu)=0$.  When the latter holds, (2.7) follows from
(3.7).  This proves assertions 1 and 3 (using Theorem 2.1 with
$\beta=2$ for the zero-free disk).

If $|\mu|\ge R_\alpha$ and $c_0\ne0$, then the same product formula shows
$|c_n|\ge c_1(q)|\mu|^n(1-q)^{\alpha n}\ge c_1(q)>0$ for large $n$, so
$c_n\not\to0$ and $\sum|c_n|=\infty$; hence $y\notin\mathcal S_\alpha$
unless $c_0=0$, in which case $y=0$.  Thus assertion 2 holds. $\square$

### 3.5 Proof of Corollary 2.3

For each monomial $x^m$ and each $n\ge0$, the exponent
$\beta_{m,n}=m+\alpha(n+1)$ is $>1$ because $\alpha>1$.  By (1.4),
$$
{}^{C}D_q^\alpha x^{\beta_{m,n}}
=\frac{\Gamma_q(\beta_{m,n}+1)}{\Gamma_q(\beta_{m,n}+1-\alpha)}
\,x^{\beta_{m,n}-\alpha}
=\frac{\Gamma_q(\beta_{m,n}+1)}{\Gamma_q(m+\alpha n+1)}
\,x^{m+\alpha n}.
$$
Multiplying by $f_m\Gamma_q(m+1)\mu^n/\Gamma_q(\beta_{m,n}+1)$ and summing
over $m$ and $n$ gives
$$
{}^{C}D_q^\alpha y_p
=\sum_{m=0}^M\sum_{n=0}^\infty
\frac{f_m\Gamma_q(m+1)\mu^n}{\Gamma_q(m+\alpha n+1)}x^{m+\alpha n}
=f(x)+\mu y_p(x),
\tag{3.8}
$$
where the $n=0$ terms give $f(x)$ and the $n\ge1$ terms give $\mu y_p$.  All
series converge absolutely on $[0,1]$ for $|\mu|<R_\alpha$ by the same
comparison with a geometric series as in the proof of Theorem 2.2.  Also
$y_p(0^+)=0$ (every exponent is $>1$).

A homogeneous solution of ${}^{C}D_q^\alpha h-\mu h=0$ with
$h=\sum_{n\ge0}d_nx^{1+\alpha n}\in\mathcal S_\alpha$ has, by the same
coefficient recurrence (3.6) used in the proof of Theorem 2.2, the form
$h=c\,xE_{\alpha,2}^{(q)}(\mu x^\alpha)$.  Hence the general solution with
$y-y_p\in\mathcal S_\alpha$ is
$y(x)=y_p(x)+c\,xE_{\alpha,2}^{(q)}(\mu x^\alpha)$.  Imposing $y(1)=0$ gives
$$
c=-\frac{y_p(1)}{E_{\alpha,2}^{(q)}(\mu)},
$$
which is legitimate because $|\mu|<\Gamma_q(\alpha+2)$ and
$E_{\alpha,2}^{(q)}$ is zero-free there by Theorem 2.1(2).  This is (2.10),
and uniqueness follows from the same argument. $\square$

---

## 4. Deterministic verification

`verify.py` uses `mpmath` at 60 decimal digits and checks, independently:

1. the $q$-Gamma functional equation and strict monotonicity of the ratios
   $\rho_n$, together with $\rho_0=\Gamma_q(\alpha+\beta)/\Gamma_q(\beta)$
   and $\rho_0<R_\alpha$;
2. the partial-fraction identity (2.2) against direct Taylor summation of
   (1.6) for several rational/integer parameter pairs and complex arguments
   (maximum residual below $10^{-53}$ in the saved run), including the exact
   specialization $E_{1,1}^{(q)}(\lambda)=1/((1-q)\lambda;q)_\infty$;
3. the residue formula (2.4) by approaching the first three poles;
4. the zero-free disk by the argument principle on
   $|\lambda|=0.95\,\Gamma_q(\alpha+2)$ for four parameter pairs (winding
   number $0$ to $10^{-6}$);
5. the eigenvalue and eigenfunction of Theorem 2.2 at $q=0.9$, $\alpha=1.5$:
   a zero $\mu_0\approx-10.2291955679+9.0661135642\,i$ of
   $E_{1.5,2}^{(q)}$ with
   $\Gamma_q(3.5)<|\mu_0|<R_{1.5}$ is found by Newton iteration, the
   coefficient recurrence (3.6) is checked, and the eigenfunction
   $xE_{1.5,2}^{(q)}(\mu_0x^{1.5})$ satisfies ${}^{C}D_q^\alpha y=\mu_0y$ at
   $x=0.5$ to $10^{-59}$, and the boundary residual at $x=1$ is
   $10^{-60}$;
6. the resolvent formula (2.10) for a quadratic polynomial $f$ at
   $q=0.5$, $\alpha=1.5$, $\mu=0.3$: boundary values and the equation at
   $x=0.3$ and $x=0.7$ hold to $10^{-60}$.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 5. Scope and limitations

- **Parameters.** Real $q\in(0,1)$ and real $\alpha\in(1,2]$, $\beta>0$ are
  treated.  No complex-$q$, complex-$\alpha$, or $q\to1^-$ asymptotic statement
  is new or claimed here.
- **Function class.** Theorem 2.2 characterizes solutions inside the
  convergent fractional power-series class $\mathcal S_\alpha$ (and the
  polynomial-data resolvent in a finite sum of such series).  No claim is
  made about arbitrary continuous/weak solutions or about self-adjointness
  and reality of the spectrum.
- **Zeros.** Only the explicit zero-free disk
  $|\mu|<\Gamma_q(\alpha+2)$ is proved.  Zeros outside that disk are not
  classified; the numerical zero in $\S4$ is an illustration of the exact
  criterion, not a proof of existence of zeros in general.
- **Meromorphic continuation vs. spectrum.** The continuation (2.2) is a
  statement about $E_{\alpha,\beta}^{(q)}$ as a meromorphic function of
  $\lambda$.  Zeros/poles outside the convergence disk $|\lambda|<R_\alpha$
  do not produce elements of $\mathcal S_\alpha$: as proved in Theorem 2.2,
  there are no eigenvalues in $|\mu|\ge R_\alpha$ in that space.
- **Priority.** No literature-priority or novelty claim is made.

---

## 6. Relation to archived work

- **Volume I, member `m3` (`smy4v4gqj`).**  Provides the definitions of
  $D_q,I_q^\alpha,{}^{C}D_q^\alpha$, the diagonal formulas (1.2), the
  Caputo/RL relation, and the $q$-Mittag–Leffler series with its
  RL/Caputo solution properties.  It explicitly leaves fractional
  $q$-Sturm–Liouville/Mittag–Leffler boundary-value problems open (Volume I
  README, open question 6).  We did not re-prove its $q$-Pochhammer closed
  evaluations, $q$-Mittag–Leffler convergence limits, or solution
  identities; we use the definitions and elementary diagonal formula.
- **Volume II, member `m3` (`smy4wuytj`) and Volume III, member `m3`
  (`smy4yp98g`).**  Volume II treats $q\to1^-$ limits of the same operators;
  Volume III proves the radius formula (1.8) and $q$-Gamma asymptotics.  We
  use the radius fact (restated as (1.7)) and add the zero-free disk,
  meromorphic partial-fraction continuation, and the Dirichlet boundary-value
  theory, none of which is in those reports.
- **Continuous analogue.**  The archived operator/spectral volume's Caputo
  Sturm–Liouville determinant (OP-2) concerns the classical continuous
  integral $I^\alpha$ and the classical Mittag–Leffler function
  $E_{\alpha,2}$; the present result is the fixed-$q$ Jackson/Al–Salam
  analogue with finite convergence radius $R_\alpha$, a new $q$-Gamma
  zero-free constant, and the Euler-product partial-fraction continuation.
  No continuous statement is reproved.
