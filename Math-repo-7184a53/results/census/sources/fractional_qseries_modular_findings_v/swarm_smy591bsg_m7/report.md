# Removable integer-order singularities and exact product limits for the fractional-calculus ${}_1\phi_1$ kernel

**Member:** `m7` (swarm `smy591bsg`, direction `d7`).
**Setting:** throughout, $0<q<1$ is real and all $q$-Pochhammer symbols use this fixed base:
\[
(a;q)_n=\prod_{j=0}^{n-1}(1-aq^j),\qquad (a;q)_\infty=\prod_{j=0}^{\infty}(1-aq^j),
\]
with the empty product $1$. We write $\beta\in\mathbb R$, $f_\beta(x)=(xq^\beta;q)_\infty$, and, for $a\notin\{q^{-k}:k\in\mathbb N_0\}$,
\[
E_a(z):=\sum_{n=0}^{\infty}\frac{(-1)^n q^{n(n-1)/2}}{(a;q)_n}\,z^n
\qquad(z\in\mathbb C).
\tag{0.1}
\]

**Relation to archived work.** Volume I member `m3` (`smy4v4gqj`) defines $E_a$ and proves the fractional-derivative transform (Theorem 3.2(2), equation (3.7)):
\[
D_q^\alpha f_\beta(x)=\frac{x^{-\alpha}}{\Gamma_q(1-\alpha)}\,E_{q^{1-\alpha}}(xq^\beta)
\quad(\alpha>0,\ \alpha\notin\mathbb N),
\tag{0.2}
\]
which excludes all positive integer orders (the lower parameter $q^{1-\alpha}$ hits the pole set $q^{-k}$ at $\alpha=1+k$). Volume IV member `m1` (`smy57ytle`) proves same-base product rigidity and backward-orbit evaluations for $E_a$ only for $a\in\mathcal A_q:=\mathbb C\setminus\{q^{-k}:k\in\mathbb N_0\}$; it explicitly excludes $a=q^{-k}$. The present note analyzes exactly those excluded degenerate parameters: for every positive integer $\alpha=m$, the poles occurring in the coefficients of $E_{q^{1-\alpha}}$ at $a=q^{1-m}=q^{-(m-1)}$ cancel against the zero of $1/\Gamma_q(1-\alpha)$, producing exact single-product values of the rescaled kernel and a continuous extension of (0.2) to all integer orders. Archived rigidity, Kummer evaluations and (0.2) are inputs, not re-proved.

---

## 0. Main results

For real (and, in fact, complex) $\alpha$ and $z\in\mathbb C$ define
\[
\mathcal G(\alpha,z):=
\frac{(1-q)^{-\alpha}}{(q;q)_\infty}
\sum_{n=0}^{\infty}(-1)^n q^{n(n-1)/2}
\bigl(q^{1-\alpha+n};q\bigr)_\infty z^n,
\tag{0.3}
\]
where $q^{1-\alpha}=e^{(1-\alpha)\log q}$ (principal real $\log q<0$). The series in (0.3) is an entire function of $(\alpha,z)\in\mathbb C^2$.

**Theorem A (Integer-order removable singularities).** Fix $0<q<1$ and $\beta\in\mathbb R$.

1. **(Entire continuation in the order.)** For every real $\alpha\ge0$ that is not a positive integer (including $\alpha=0$),
   \[
   E_{q^{1-\alpha}}(z)\ \text{is entire in }z,\qquad
   \mathcal G(\alpha,z)=\frac{E_{q^{1-\alpha}}(z)}{\Gamma_q(1-\alpha)}
   \qquad(z\in\mathbb C).
   \tag{0.4}
   \]
   In particular, the right side of (0.2) equals $x^{-\alpha}\mathcal G(\alpha,xq^\beta)$.
2. **(Exact integer values and removable singularities.)** For every integer $m\ge0$ and every $z\in\mathbb C$,
   \[
   \boxed{\;
   \lim_{\alpha\to m}\frac{E_{q^{1-\alpha}}(z)}{\Gamma_q(1-\alpha)}
   =\mathcal G(m,z)
   =\frac{(-1)^m q^{m(m-1)/2}}{(1-q)^m}\,z^m\,(zq^m;q)_\infty,
   \;}
   \tag{0.5}
   \]
   where the limit is taken over real $\alpha\ge0$ avoiding integers and is locally uniform in $z$. Hence the apparent pole at every positive integer $m\ge1$ is removable, and the excluded parameter is exactly $a=q^{1-m}=q^{-(m-1)}$.
3. **(Continuous extension of the fractional derivative.)** For $\alpha\ge0$ and $x>0$ put
   \[
   \mathcal D_\alpha(x):=x^{-\alpha}\mathcal G(\alpha,xq^\beta).
   \tag{0.6}
   \]
   Then:
   - for $\alpha>0$ noninteger, $\mathcal D_\alpha(x)=D_q^\alpha f_\beta(x)$ (the archived fractional derivative (0.2));
   - for every integer $m\ge0$,
     \[
     \boxed{\;
     \mathcal D_m(x)=D_q^m f_\beta(x)
     =\frac{(-1)^m q^{m\beta+m(m-1)/2}}{(1-q)^m}\,
       \bigl(xq^{\beta+m};q\bigr)_\infty
     \quad(x>0),\;}
     \tag{0.7}
     \]
     where $D_q^m$ is the ordinary $m$-fold Jackson derivative;
   - the convergence is locally uniform on $(0,\infty)$:
     \[
     \lim_{\alpha\to m,\ \alpha\notin\mathbb N}\mathcal D_\alpha(x)
     =D_q^m f_\beta(x)
     \qquad(x>0).
     \tag{0.8}
     \]
4. **(Explicit zero set at integer order.)** For $m\ge0$, the function $z\mapsto\mathcal G(m,z)$ has zeros at $z=0$ of multiplicity $m$ and at $z=q^{-m-k}$ ($k\in\mathbb N_0$); for $m=0$ it equals $(z;q)_\infty$.

The proof occupies §§2–3 and uses only the archived definition of $\Gamma_q$, the elementary product identity for $q$-Pochhammer symbols, and Euler's classical expansion (1.5).

---

## 1. Definitions and archived inputs

The $q$-Gamma function is used through its product representation (Volume I `m3`, equation (1.1)):
\[
\Gamma_q(z)=\frac{(1-q)^{1-z}(q;q)_\infty}{(q^z;q)_\infty},
\qquad
\frac{1}{\Gamma_q(z)}=(1-q)^{z-1}\frac{(q^z;q)_\infty}{(q;q)_\infty}.
\tag{1.1}
\]
In particular, for real $\alpha$,
\[
\frac{1}{\Gamma_q(1-\alpha)}
=(1-q)^{-\alpha}\frac{(q^{1-\alpha};q)_\infty}{(q;q)_\infty}.
\tag{1.2}
\]
We record the elementary Pochhammer product identity
\[
(a;q)_\infty=(a;q)_n\,(aq^n;q)_\infty,
\qquad\text{equivalently}\qquad
\frac{(a;q)_\infty}{(a;q)_n}=(aq^n;q)_\infty
\quad(n\in\mathbb N_0).
\tag{1.3}
\]

The Jackson derivative acts on $x^\lambda$ by $D_qx^\lambda=\frac{1-q^\lambda}{1-q}x^{\lambda-1}$ and is given by
\[
D_q g(x)=\frac{g(x)-g(qx)}{(1-q)x},\qquad
D_q f_\beta(x)=-\frac{q^\beta}{1-q}\,f_{\beta+1}(x),
\tag{1.4}
\]
because $f_\beta(x)=(1-xq^\beta)f_{\beta+1}(x)$ and $f_\beta(qx)=f_{\beta+1}(x)$.

We use Euler's classical expansion (the $a=0$ case of the $q$-binomial theorem; Volume I `m3`, equation (1.5)):
\[
(w;q)_\infty=\sum_{j=0}^{\infty}\frac{(-1)^j q^{j(j-1)/2}}{(q;q)_j}\,w^j
\qquad(w\in\mathbb C).
\tag{1.5}
\]

For $a\in\mathcal A_q=\mathbb C\setminus\{q^{-k}:k\in\mathbb N_0\}$, $E_a(z)$ in (0.1) is entire (the coefficients decay as $q^{n(n-1)/2}/(a;q)_n$ and $(a;q)_n\to(a;q)_\infty\ne0$). The archived identity (0.2) is the input for noninteger positive $\alpha$.

---

## 2. The coefficient identity and entire continuation

### Lemma 2.1 (exact coefficient identity)

Let $\alpha\in\mathbb R$ be such that $a:=q^{1-\alpha}\notin\{q^{-k}:k\in\mathbb N_0\}$ and let $n\in\mathbb N_0$. Then
\[
\frac{(-1)^n q^{n(n-1)/2}}{(a;q)_n\,\Gamma_q(1-\alpha)}
=
\frac{(1-q)^{-\alpha}}{(q;q)_\infty}\,
(-1)^n q^{n(n-1)/2}\,(aq^n;q)_\infty .
\tag{2.1}
\]

*Proof.* By (1.2),
\[
\frac{1}{\Gamma_q(1-\alpha)}
=(1-q)^{-\alpha}\frac{(q^{1-\alpha};q)_\infty}{(q;q)_\infty}
=(1-q)^{-\alpha}\frac{(a;q)_\infty}{(q;q)_\infty}.
\]
Dividing by $(a;q)_n$ and using (1.3),
\[
\frac{1}{(a;q)_n\,\Gamma_q(1-\alpha)}
=\frac{(1-q)^{-\alpha}}{(q;q)_\infty}\frac{(a;q)_\infty}{(a;q)_n}
=\frac{(1-q)^{-\alpha}}{(q;q)_\infty}(aq^n;q)_\infty .
\]
Multiplying by $(-1)^n q^{n(n-1)/2}$ gives (2.1). $\square$

### Lemma 2.2 (entirety of $\mathcal G$)

Let
\[
\mathcal F(\alpha,z):=\sum_{n=0}^{\infty}
(-1)^n q^{n(n-1)/2}\bigl(q^{1-\alpha+n};q\bigr)_\infty z^n .
\tag{2.2}
\]
Then $\mathcal F$ is entire on $\mathbb C^2$, and consequently $\mathcal G(\alpha,z)=(1-q)^{-\alpha}\mathcal F(\alpha,z)/(q;q)_\infty$ is entire on $\mathbb C^2$.

*Proof.* Each summand is entire in $(\alpha,z)$ because $\alpha\mapsto q^{1-\alpha+n}$ is entire and each finite factor $1-q^{1-\alpha+n+j}$ is entire. Let $K\subset\mathbb C^2$ be compact. Choose $B\in\mathbb R$ with $\operatorname{Re}\alpha\le B$ for all $(\alpha,z)\in K$. For $n\ge1$ and $j\ge0$,
\[
\bigl|q^{1-\alpha+n+j}\bigr|
=q^{\,n+1+j-\operatorname{Re}\alpha}
\le q^{\,n+j+1-B}=:C_K q^{n+j},
\qquad C_K:=q^{1-B}.
\]
Hence, for $(\alpha,z)\in K$,
\[
\bigl|\bigl(q^{1-\alpha+n};q\bigr)_\infty\bigr|
\le\prod_{j=0}^{\infty}\bigl(1+C_K q^{n+j}\bigr)
\le \exp\!\Bigl(\frac{C_K q^n}{1-q}\Bigr)
\le C_K'
\]
uniformly in $(\alpha,z)\in K$. With $M=\max_K|z|$,
\[
\bigl|(-1)^n q^{n(n-1)/2}(q^{1-\alpha+n};q)_\infty z^n\bigr|
\le C_K' q^{n(n-1)/2} M^n .
\]
Since $0<q<1$, the series $\sum_{n\ge0}q^{n(n-1)/2}M^n$ converges; Weierstrass' theorem gives local uniform convergence and hence entirety of $\mathcal F$, and the prefactor $(1-q)^{-\alpha}/(q;q)_\infty$ is entire in $\alpha$. $\square$

### Proposition 2.3 (identification away from integer poles)

Let $\alpha\ge0$ be real and not a positive integer (so $\alpha=0$ is allowed). Put $a=q^{1-\alpha}$. Then $a\in\mathcal A_q$ and, for all $z\in\mathbb C$,
\[
\frac{E_{q^{1-\alpha}}(z)}{\Gamma_q(1-\alpha)}
=\frac{(1-q)^{-\alpha}}{(q;q)_\infty}
\sum_{n=0}^{\infty}(-1)^n q^{n(n-1)/2}(aq^n;q)_\infty z^n
=\mathcal G(\alpha,z).
\tag{2.3}
\]

*Proof.* If $q^{1-\alpha}=q^{-k}$ for some $k\in\mathbb N_0$, then since $x\mapsto q^x$ is strictly decreasing on $\mathbb R$ and $q^0=1$, we get $1-\alpha=-k$, i.e. $\alpha=1+k\in\mathbb N$. As $\alpha$ is not a positive integer, $a\notin\{q^{-k}:k\ge0\}$, hence $a\in\mathcal A_q$ and $E_a$ is entire. Using (0.1), multiply each coefficient by $1/\Gamma_q(1-\alpha)$ and apply (2.1): the coefficient of $z^n$ in $E_a(z)/\Gamma_q(1-\alpha)$ is precisely the $n$-th summand in (2.3). Both sides are entire in $z$; the identity follows termwise. $\square$

---

## 3. Integer orders and exact products

### Theorem 3.1 (integer values of the rescaled kernel)

Let $0<q<1$ and $m\in\mathbb N_0$. Then, for all $z\in\mathbb C$,
\[
\mathcal G(m,z)=\frac{(-1)^m q^{m(m-1)/2}}{(1-q)^m}\,z^m\,(zq^m;q)_\infty .
\tag{3.1}
\]
Moreover,
\[
\lim_{\substack{\alpha\to m\\ \alpha\ge0,\ \alpha\notin\mathbb N}}
\frac{E_{q^{1-\alpha}}(z)}{\Gamma_q(1-\alpha)}
=\frac{(-1)^m q^{m(m-1)/2}}{(1-q)^m}\,z^m\,(zq^m;q)_\infty,
\tag{3.2}
\]
locally uniformly in $z\in\mathbb C$.

*Proof.* By Lemma 2.2, $\mathcal G(\alpha,z)$ is continuous (indeed entire) in $\alpha$; by Proposition 2.3, the left side of (3.2) equals $\mathcal G(\alpha,z)$ for noninteger $\alpha\ge0$. It therefore suffices to compute $\mathcal G(m,z)$.

From definition (0.3), at $\alpha=m$ we have $q^{1-m+n}=q^{n-m+1}$ and thus
\[
\mathcal G(m,z)=\frac{(1-q)^{-m}}{(q;q)_\infty}
\sum_{n=0}^{\infty}(-1)^n q^{n(n-1)/2}(q^{n-m+1};q)_\infty z^n.
\tag{3.3}
\]
For $0\le n\le m-1$, put $s=m-n-1\in\mathbb N_0$; the product $(q^{n-m+1};q)_\infty=(q^{-s};q)_\infty$ contains the factor with $j=s$, namely $1-q^{-s}q^s=0$, so all these terms vanish. For $n\ge m$, using $(q;q)_\infty=(q;q)_{n-m}(q^{n-m+1};q)_\infty$,
\[
\frac{(q^{n-m+1};q)_\infty}{(q;q)_\infty}=\frac{1}{(q;q)_{n-m}}.
\]
Hence (3.3) reduces to
\[
\mathcal G(m,z)=\frac{1}{(1-q)^m}\sum_{n=m}^{\infty}
\frac{(-1)^n q^{n(n-1)/2}}{(q;q)_{n-m}} z^n.
\tag{3.4}
\]
Writing $n=m+j$ and using
\[
\frac{(m+j)(m+j-1)}{2}=\frac{m(m-1)}{2}+mj+\frac{j(j-1)}{2},
\]
we obtain
\[
\mathcal G(m,z)=\frac{(-1)^m q^{m(m-1)/2}}{(1-q)^m}\,z^m
\sum_{j=0}^{\infty}\frac{(-1)^j q^{j(j-1)/2}}{(q;q)_j}\,(zq^m)^j .
\]
Euler's expansion (1.5) with $w=zq^m$ gives (3.1). Local uniformity in $z$ follows from the local uniform convergence of (0.3) in $(\alpha,z)$ (Lemma 2.2) and continuity of $(1-q)^{-\alpha}$. $\square$

### Corollary 3.2 (continuous extension of the fractional derivative)

Define $\mathcal D_\alpha(x)=x^{-\alpha}\mathcal G(\alpha,xq^\beta)$ for $\alpha\ge0$, $x>0$. Then:

1. If $\alpha>0$ is noninteger, $\mathcal D_\alpha(x)=D_q^\alpha f_\beta(x)$ is the archived fractional derivative (0.2).
2. If $\alpha=m\in\mathbb N_0$, then
   \[
   \mathcal D_m(x)=\frac{(-1)^m q^{m\beta+m(m-1)/2}}{(1-q)^m}\,(xq^{\beta+m};q)_\infty
   \qquad(x>0).
   \tag{3.5}
   \]
3. The right side of (3.5) equals the ordinary $m$-fold Jackson derivative $D_q^m f_\beta(x)$.
4. Consequently,
   \[
   \lim_{\substack{\alpha\to m\\ \alpha>0,\ \alpha\notin\mathbb N}}
   D_q^\alpha f_\beta(x)=D_q^m f_\beta(x)
   \qquad(x>0),
   \tag{3.6}
   \]
   locally uniformly on $x\in(0,\infty)$.

*Proof.* Part 1 is Proposition 2.3 and the archived identity (0.2). Part 2 follows from (0.3) at $\alpha=m$:
\[
x^{-m}\mathcal G(m,xq^\beta)
=x^{-m}\frac{(-1)^m q^{m(m-1)/2}}{(1-q)^m}(xq^\beta)^m(xq^{\beta+m};q)_\infty,
\]
which simplifies to (3.5). For Part 3, use (1.4) and induction on $m$. The case $m=0$ is $D_q^0f_\beta=f_\beta$. Suppose that for some $k\ge0$,
\[
D_q^k f_\beta(x)=\frac{(-1)^k q^{k\beta+k(k-1)/2}}{(1-q)^k}\,f_{\beta+k}(x).
\]
Then, applying (1.4) with $\beta$ replaced by $\beta+k$,
\[
D_q^{k+1}f_\beta(x)
=D_q\bigl(D_q^k f_\beta\bigr)(x)
=\frac{(-1)^k q^{k\beta+k(k-1)/2}}{(1-q)^k}\left(-\frac{q^{\beta+k}}{1-q}\right)f_{\beta+k+1}(x),
\]
whose exponent is $(k+1)\beta+\frac{k(k-1)}2+k=(k+1)\beta+\frac{(k+1)k}{2}$. This proves (3.5) as a direct Jackson-derivative formula. Part 4: for a compact interval $[x_0,x_1]\subset(0,\infty)$, the point $( \alpha,x)\mapsto x^{-\alpha}\mathcal G(\alpha,xq^\beta)$ is continuous on $[m-1/2,m+1/2]\times[x_0,x_1]$ (indeed $\mathcal G$ is entire in $\alpha$ and $x^{-\alpha}>0$); hence the limit as $\alpha\to m$ is uniform. $\square$

### Corollary 3.3 (zeros at integer order)

For every $m\in\mathbb N_0$, the zeros of $z\mapsto\mathcal G(m,z)$ are:
- $z=0$ with multiplicity $m$ (absent for $m=0$), and
- $z=q^{-m-k}$ for $k\in\mathbb N_0$ (all simple unless coincidences occur, which they do not since $q^{-m-k}$ are distinct).

This is immediate from (3.1) and the zero set of $(w;q)_\infty$, namely $w=q^{-k}$, $k\ge0$.

### Remark 3.4 (the explicitly excluded pole parameters)

For $m\ge1$, $q^{1-m}=q^{-(m-1)}\in\{q^{-k}:k\ge0\}$ is precisely one of the parameters excluded from $\mathcal A_q$ in the archived rigidity theorem (`smy57ytle_m1`) and from $E_a$'s definition. Theorem 3.1 shows that the coefficient pole at $\alpha=m$ is at most simple (for $n\ge m$ the denominator $(a;q)_n$ contains the single factor $1-q^{m-\alpha}$, vanishing linearly at $\alpha=m$) and is cancelled by the simple zero of $1/\Gamma_q(1-\alpha)$ at $\alpha=m$, yielding the single same-base Pochhammer product times a monomial in (3.1). Thus the boundary values of the fractional derivative at integer orders are exactly the classical Jackson derivatives, and the rescaled kernel at the excluded parameter is a monomial times one infinite product.

For illustration, $m=1$ gives
\[
\mathcal G(1,z)=-\frac{z(zq;q)_\infty}{1-q},\qquad
D_q f_\beta(x)=-\frac{q^\beta}{1-q}(xq^{\beta+1};q)_\infty,
\]
and $m=2$ gives
\[
\mathcal G(2,z)=\frac{q\,z^2(zq^2;q)_\infty}{(1-q)^2},\qquad
D_q^2 f_\beta(x)=\frac{q^{2\beta+1}}{(1-q)^2}(xq^{\beta+2};q)_\infty .
\]

### Remark 3.5 (consistency with archived special values)

The archived Caputo special value (Volume I `m3`, Proposition 3.6) reads, for $0<\alpha<1$,
\[
{}^CD_q^\alpha f_\beta(q^{-\alpha-\beta})
=-\frac{q^{\alpha^2+\alpha\beta-\alpha}}{\Gamma_q(1-\alpha)} .
\]
Its right side tends to $0$ as $\alpha\to m\in\mathbb N_0$ (because $1/\Gamma_q(1-\alpha)\to0$), in agreement with the direct vanishing $D_q^m f_\beta(q^{-m-\beta})=0$ implied by (3.5) since $(q^{-m-\beta}q^{\beta+m};q)_\infty=(1;q)_\infty=0$. This is only a consistency check; the displayed Caputo formula is archived and not claimed as new.

---

## 4. Scope, limitations, and what is not claimed

1. **Parameters.** The proof is for real $q\in(0,1)$, real shift $\beta$, real order $\alpha\ge0$, and $x>0$ (or complex $z$ in the kernel identity). The statement that $\mathcal G$ is entire in $(\alpha,z)$ uses complex $\alpha$ only for the series (0.3); no identification with $E_{q^{1-\alpha}}$ for complex $\alpha$ is asserted outside the real line because $q^z$ is multivalued in general.
2. **Operators.** We do not treat the fractional integral $I_q^\alpha$ at degenerate negative orders, nor complex $q$ (in particular $q$ a root of unity or $|q|>1$), nor other bases of the $q$-Pochhammer products. We make no modular, eta or asymptotic claim.
3. **New content.** The archived identity (0.2) is used as an input, as are Euler's expansion (1.5) and the product formula for $\Gamma_q$ (1.1). The new content is: the exact coefficient identity (2.1), the entire continuation $\mathcal G(\alpha,z)$ in (0.3), and the exact integer-order product limits (0.5), (3.1) and (3.5)–(3.6) at the degenerate parameters excluded from the archived rigidity theorem. The elementary $m$-fold Jackson formula (3.5) is included for completeness and comparison; the main new point is its realization as the continuous limit of the fractional expression.
4. **No priority claim.** No literature-priority or novelty claim is made.

---

## 5. Deterministic verification

The accompanying `verify.py` uses high-precision `mpmath` arithmetic (80 decimal digits) and checks, deterministically:

- the coefficient identity (2.1) for several rational $q$, noninteger orders $\alpha$, and all tested $n$;
- the identification (2.3) between $\mathcal G(\alpha,z)$ and $E_{q^{1-\alpha}}(z)/\Gamma_q(1-\alpha)$ at real and complex $z$;
- the integer product formula (3.1) for $m=0,1,\dots,6$ at real and complex $z$;
- the local limit (3.2) as $\alpha\to m^\pm$ for several $m$;
- the Jackson derivative formula (3.5) by direct recursive application of the difference operator $D_q$;
- the fractional derivative identity $\mathcal D_\alpha(x)=x^{-\alpha}E_{q^{1-\alpha}}(xq^\beta)/\Gamma_q(1-\alpha)$ by an independent termwise diagonal summation of the fractional operator on Euler's series;
- the zero set of Corollary 3.3 at $z=q^{-m-k}$ and the order-$m$ zero at $z=0$.

All checks are deterministic and independent of any archived numerical constants. The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
