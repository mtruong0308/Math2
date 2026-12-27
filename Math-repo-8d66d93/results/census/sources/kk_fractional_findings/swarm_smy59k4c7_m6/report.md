# Fractional–p-adic Kaluza–Klein dictionary and obstruction theorems

**Member m6, swarm `smy59k4c7`, direction d2.**
Working report, complete proof and deterministic verification in `verify.py`
(saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`).

No literature-priority claim is made. Archived inputs and new material are
separated in `sources.md`; the relation to the archives is summarised in §7.

---

## 0. Summary

Let $\alpha,\beta>0$ be fractional orders, $R>0$ an archimedean radius and
$L\in\mathbb Q_p^\times$ a $p$-adic scale. The two local KK towers compared here are

* the **archimedean fractional circle tower** of order $\beta$:
  $$A_{\beta,R}e_n=\frac{|n|^\beta}{R^\beta}\,e_n,\qquad n\in\mathbb Z,$$
  on $L^2(\mathbb R/2\pi\mathbb Z,d\theta/(2\pi))$ (the KK masses are
  $m_n=|n|^{\beta/2}/R^{\beta/2}$; every nonzero eigenvalue has multiplicity $2$);
* the **compact $p$-adic Vladimirov tower** of order $\alpha$:
  $$D_{\alpha,L}\chi_\xi=|L|_p^{-\alpha}|\xi|_p^\alpha\,\chi_\xi
  \quad\text{on }L^2(L\mathbb Z_p),$$
  with nonzero eigenvalues $|L|_p^{-\alpha}p^{\alpha n}$ of multiplicity
  $\varphi(p^n)=(p-1)p^{n-1}$, $n\ge1$ [smxvenfuf m2].

The results proved below are the following.

**A. Exact all-place dictionary and rigidity (Theorem 1).**
For $\Re s>2/\alpha$,
$$\boxed{\;
\zeta_{\infty}(s;\alpha,R)\prod_{p}\bigl(1+\zeta_{p,1}(s)\bigr)
   =2R^{\alpha s}\zeta_{\mathbb R}(\alpha s-1)
   =2\sum_{m\ge1}m\Bigl(\frac mR\Bigr)^{-\alpha s},
\;}
\tag{0.1}$$
where $\zeta_\infty(s;\beta,R)=2R^{\beta s}\zeta_{\mathbb R}(\beta s)$
and $\zeta_{p,L}(s)=|L|_p^{\alpha s}(p-1)/(p^{\alpha s}-p)$.
With different orders $\beta$ (archimedean) and $\alpha$ (p-adic), the
all-place product is $G_{\alpha,\beta,R}(s)=2R^{\beta s}\zeta_{\mathbb R}(\beta s)
\,\zeta_{\mathbb R}(\alpha s-1)/\zeta_{\mathbb R}(\alpha s)$; it is a single
shifted fractional-circle zeta $C R'^{\gamma s}\zeta_{\mathbb R}(\gamma s+d)$
if and only if $\alpha=\beta$ (then $G=2R^{\alpha s}\zeta_{\mathbb R}(\alpha s-1)$,
i.e. $\gamma=\alpha$, $d=-1$, $C=2$, $R'=R$). For every $\alpha\ne\beta$ it
has two distinct simple poles (or a double pole when $\beta=\alpha/2$), which
no shifted zeta can have. Thus the exact fractional–p-adic product dictionary
exists precisely at equality of the spectral exponents.

**B. Sharp spectral obstructions (Theorem 2).**
Even at matching order $\alpha=\beta$:

* no affine relation $\zeta_{p,L}=a\zeta_\infty+b$ exists, nor does any
  relation $\zeta_{p,L}=e^{h}\zeta_\infty$ with $h$ entire, because
  $\zeta_\infty$ has zeros ($s=-2k/\beta$) while $\zeta_{p,L}$ has none, and
  $\zeta_{p,L}$ has infinitely many poles while $\zeta_\infty$ has only one;
* the multiplicity sets are incompatible: the archimedean nonzero spectrum has
  constant multiplicity $2$, the $p$-adic shell multiplicities are
  $\varphi(p^n)=(p-1)p^{n-1}$, equal to $2$ for at most one $n$;
* the eigenvalue counting functions satisfy $N_\infty(T)=1+2\lfloor R T^{1/\beta}\rfloor$,
  $N_p(T)=p^{\lfloor \frac1\alpha\log_p(|L|_p^\alpha T)\rfloor}$ (for
  $|L|_p^\alpha T\ge1$), and
  $$\frac{N_p(T)}{N_\infty(T)}\longrightarrow
  \begin{cases}
  0,&\alpha>\beta,\\
  \infty,&\alpha<\beta,
  \end{cases}
  \qquad
  \operatorname{Lim}_{T\to\infty}\frac{N_p(T)}{N_\infty(T)}
  =\Bigl[\frac{|L|_p}{2Rp},\,\frac{|L|_p}{2R}\Bigr]\quad(\alpha=\beta),
  \tag{0.2}$$
  where the notation means the set of limit points;
* the heat traces satisfy, for all $t>0$,
  $$\Theta_\infty(t):=1+2\sum_{n\ge1}e^{-t|n|^\beta/R^\beta}
   =\frac{2R\,\Gamma(1/\beta)}{\beta}\,t^{-1/\beta}+E_\infty(t),
   \qquad |E_\infty(t)|\le1,
  \tag{0.3}$$
  and
  $$\Bigl|t^{1/\alpha}\Theta_p(t)
   -|L|_p\frac{p-1}{p}F_\alpha\Bigl(\frac1\alpha\log_p(t|L|_p^{-\alpha})\Bigr)\Bigr|
   \le2t^{1/\alpha},
  \tag{0.4}$$
  where $\Theta_p(t)=1+\sum_{n\ge1}\varphi(p^n)e^{-t|L|_p^{-\alpha}p^{\alpha n}}$ and
  $F_\alpha(y)=\sum_{m\in\mathbb Z}p^{m+y}e^{-p^{\alpha(m+y)}}$ is smooth,
  positive, $1$-periodic, nonconstant, with mean $\Gamma(1/\alpha)/(\alpha\log p)$
  and nonzero Fourier coefficients
  $\Gamma\!\left(\frac1\alpha-\frac{2\pi ik}{\alpha\log p}\right)/(\alpha\log p)$.
  Consequently, if $m_{\alpha,p}=\min F_\alpha$ and $M_{\alpha,p}=\max F_\alpha$
  (both positive), then as $t\to0^+$ the ratio $\Theta_p(t)/\Theta_\infty(t)$
  tends to $0$ for $\alpha>\beta$, to $\infty$ for $\alpha<\beta$, and for
  $\alpha=\beta$ has the exact limit-point interval
  $$\Bigl[\frac{|L|_p(p-1)\,m_{\alpha,p}}{p\,C_{\alpha,R}},\;
        \frac{|L|_p(p-1)\,M_{\alpha,p}}{p\,C_{\alpha,R}}\Bigr],
  \qquad C_{\alpha,R}=\frac{2R\,\Gamma(1/\alpha)}{\alpha}.
  \tag{0.5}$$
  In particular no asymptotic proportionality can hold between the two heat
  traces at matching spectral exponent.

**C. All-order fractional renormalized additive adelic operator (Theorem 3).**
For every fractional order $\gamma>0$ define on the rational characters of
$\mathbb A_{\mathbb Q}/\mathbb Q$
$$E_\gamma(q):=\sum_{v\in\{\infty\}\cup\mathcal P}\bigl(|q|_v^\gamma-1\bigr),
\qquad q\in\mathbb Q^\times,\qquad E_\gamma(0)=0 .$$
Then:

1. $E_\gamma(q)\ge0$ for all $q\in\mathbb Q$, with $E_\gamma(q)=0$ iff
   $q\in\{0,\pm1\}$ (Jensen's inequality on the valuation vector, whose
   coordinate sum is zero by the product formula). This settles the
   all-$\gamma$ positivity left open in `smxvenfuf m5` Remark 4.4.
2. Explicit properness and spectral gap: for $q=\pm a/b$ reduced with
   $a,b\ge1$ and $q\ne\pm1$,
   $$\boxed{\;E_\gamma(q)\ \ge\ \frac{\gamma^2\ln2}{4}\,\log\max(a,b)\ \ge\
   \frac{\gamma^2(\ln2)^2}{4}>0.\;} \tag{0.6}$$
3. The multiplication operator $\Delta_{E_\gamma}$ on $L^2(C_{\mathbb A})$
   (Fourier dual to $\ell^2(\mathbb Q)$) is self-adjoint, nonnegative, has
   compact resolvent, three-dimensional kernel and finite heat trace
   $\Theta_{E_\gamma}(t)=\sum_{q\in\mathbb Q}e^{-tE_\gamma(q)}$ for every $t>0$.
4. For every $\gamma>0$ the positive counting function grows faster than any
   power: there exist $T_\gamma,c_\gamma>0$ with
   $$N^+_{E_\gamma}(T):=\#\{q\in\mathbb Q:0<E_\gamma(q)\le T\}
   \ \ge\ \exp\!\bigl(c_\gamma (T\log T)^{1/(\gamma+1)}\bigr)
   \qquad(T\ge T_\gamma). \tag{0.7}$$
   Hence the spectral zeta
   $\zeta_{E_\gamma}(s)=\sum_{E_\gamma(q)>0}E_\gamma(q)^{-s}$ diverges for
   every $s\in\mathbb C$ (as does the Mellin transform), and
   $t^N\Theta_{E_\gamma}(t)\to\infty$ as $t\to0^+$ for every $N>0$.

Part C extends the $\gamma=2$ theorems of `smxvenfuf m5` to all fractional
orders and answers its Remark 4.4.

---

## 1. Definitions and imported exact inputs

### 1.1 Archimedean fractional circle

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ with measure $d\theta/(2\pi)$,
orthonormal basis $e_n(\theta)=e^{in\theta}$. For $\beta>0$ the spectral
fractional Laplacian is
$$A_{\beta,R}e_n=\frac{|n|^\beta}{R^\beta}e_n,\qquad n\in\mathbb Z,\qquad
A_{\beta,R}e_0=0 .$$
Its reduced spectral zeta is, for $\Re s>1/\beta$,
$$\zeta_\infty(s;\beta,R):=\sum_{n\in\mathbb Z\setminus\{0\}}
\Bigl(\frac{|n|^\beta}{R^\beta}\Bigr)^{-s}
=2R^{\beta s}\sum_{n\ge1}n^{-\beta s}=2R^{\beta s}\zeta_{\mathbb R}(\beta s).
\tag{1.1}$$
Formula (1.1) is elementary. Its meromorphic continuation has a unique simple
pole at $s=1/\beta$ with residue $2R/\beta$, trivial zeros at
$s=-2k/\beta$ ($k\ge1$), and with
$$\Lambda(s):=\frac12 R^{-\beta s}\pi^{-\beta s/2}\Gamma(\beta s/2)\,
\zeta_\infty(s;\beta,R)$$
one has $\Lambda(s)=\xi_{\mathbb R}(\beta s)$ where
$\xi_{\mathbb R}(w)=\pi^{-w/2}\Gamma(w/2)\zeta_{\mathbb R}(w)$ is the completed
Riemann zeta; hence $\Lambda(s)=\Lambda(1/\beta-s)$ and $\Lambda$ is entire.

### 1.2 Compact $p$-adic Vladimirov circle

Let $p$ be prime, $L\in\mathbb Q_p^\times$, $S^1_p(L)=L\mathbb Z_p$ with
probability Haar measure, and $D_{\alpha,L}$ the compact-group Vladimirov
operator of order $\alpha>0$ with Fourier multiplier $|\xi|_p^\alpha$ on
$\widehat{L\mathbb Z_p}=\mathbb Q_p/L^{-1}\mathbb Z_p$. The following exact
facts are archived inputs (`smxvenfuf m2`, Theorems 1--5):

* spectrum: $0$ (simple) and $|L|_p^{-\alpha}p^{\alpha n}$ with multiplicity
  $\varphi(p^n)=(p-1)p^{n-1}$, $n\ge1$;
* reduced spectral zeta, for $\Re(\alpha s)>1$,
  $$\zeta_{p,L}(s)=\sum_{n\ge1}\varphi(p^n)
   \bigl(|L|_p^{-\alpha}p^{\alpha n}\bigr)^{-s}
   =|L|_p^{\alpha s}\frac{p-1}{p^{\alpha s}-p},\tag{1.2}$$
  meromorphic on $\mathbb C$ with simple poles
  $s_k=\frac{1}{\alpha}\bigl(1+\frac{2\pi i k}{\log p}\bigr)$, $k\in\mathbb Z$,
  all of residue $|L|_p(p-1)/(\alpha p\log p)$, no zeros, and
  $$\zeta_{p,L}\Bigl(\frac2\alpha-s\Bigr)
   =-|L|_p^{2-2\alpha s}p^{\alpha s-1}\zeta_{p,L}(s);\tag{1.3}$$
* heat trace:
  $\Theta_p(t)=1+\sum_{n\ge1}\varphi(p^n)e^{-t|L|_p^{-\alpha}p^{\alpha n}}$,
  and the counting function is
  $N_p(T)=p^{\lfloor\frac1\alpha\log_p(|L|_p^\alpha T)\rfloor}$ for
  $|L|_p^\alpha T\ge1$ (including the zero mode).

### 1.3 Imported Euler product (archived)

For the unit-scale circles ($L=1$) and $\Re(\alpha s)>2$, `smxvgo1ze m3`
Theorem 4.1(1),(3) gives the local identity
$$1+\zeta_{p,1}(s)
 =\frac{1-p^{-\alpha s}}{1-p^{1-\alpha s}}
 =\frac{\zeta_p(\alpha s-1)}{\zeta_p(\alpha s)}
\tag{1.4}$$
and the absolutely convergent Euler product
$$\prod_p\bigl(1+\zeta_{p,1}(s)\bigr)
 =\frac{\zeta_{\mathbb R}(\alpha s-1)}{\zeta_{\mathbb R}(\alpha s)}.
\tag{1.5}$$

---

## 2. Theorem 1: exact dictionary and rigidity

**Theorem 1.** Let $\alpha,\beta>0$, $R>0$.

1. *(Matched-order dictionary).* For $\Re s>2/\alpha$,
   $$\zeta_\infty(s;\alpha,R)\prod_p(1+\zeta_{p,1}(s))
   =2R^{\alpha s}\zeta_{\mathbb R}(\alpha s-1)
   =2\sum_{m\ge1}m\Bigl(\frac mR\Bigr)^{-\alpha s}.\tag{2.1}$$
   In particular, the all-place combination of the unit compact $p$-adic
   circles at order $\alpha$ and the archimedean fractional circle at the same
   order is exactly the spectral zeta of the effective tower
   $\lambda_m=(m/R)^\alpha$ with multiplicity $2m$. It has a unique simple
   pole at $s=2/\alpha$ (residue $2R^2/\alpha$) and is regular at
   $s=1/\alpha$, where it takes the value $-R$ by analytic continuation
   (the zero of $\prod_p(1+\zeta_{p,1})$ cancels the pole of
   $\zeta_\infty$). At $s=0$ it takes the value $2\zeta_{\mathbb R}(-1)=-1/6$.
2. *(Rigidity).* Define
   $$G_{\alpha,\beta,R}(s):=2R^{\beta s}\zeta_{\mathbb R}(\beta s)\,
   \frac{\zeta_{\mathbb R}(\alpha s-1)}{\zeta_{\mathbb R}(\alpha s)}.$$
   Then $G_{\alpha,\beta,R}$ is of the single-shifted-zeta form
   $C R'^{\gamma s}\zeta_{\mathbb R}(\gamma s+d)$ (for some
   $C\ne0$, $R'>0$, $\gamma>0$, $d\in\mathbb C$) if and only if
   $\alpha=\beta$; when $\alpha=\beta$ one has
   $G_{\alpha,\alpha,R}(s)=2R^{\alpha s}\zeta_{\mathbb R}(\alpha s-1)$,
   i.e. the parameters $\gamma=\alpha$, $d=-1$, $C=2$, $R'=R$ work.
   For $\alpha\ne\beta$, $G_{\alpha,\beta,R}$ has either two distinct simple
   poles, at $s=1/\beta$ and $s=2/\alpha$ (when $\beta\ne\alpha/2$), or a
   double pole at $s=2/\alpha$ (when $\beta=\alpha/2$). In particular no
   archimedean order $\beta$ different from the p-adic order $\alpha$ can be
   absorbed into a single shifted fractional-circle zeta.

*Proof.* Part 1 follows by multiplying (1.1) and (1.5):
$2R^{\alpha s}\zeta_{\mathbb R}(\alpha s)\cdot
\zeta_{\mathbb R}(\alpha s-1)/\zeta_{\mathbb R}(\alpha s)
=2R^{\alpha s}\zeta_{\mathbb R}(\alpha s-1)
=2\sum_{m\ge1}m(m/R)^{-\alpha s}$. The pole at $s=2/\alpha$ has residue
$2R^2/\alpha$ (since $\operatorname*{Res}_{w=1}\zeta_{\mathbb R}(w)=1$ and
$w=\alpha s-1$ has derivative $\alpha$). At
$s=1/\alpha$, $\zeta_{\mathbb R}(\alpha s)$ has a simple pole while
$\zeta_{\mathbb R}(\alpha s-1)=\zeta_{\mathbb R}(0)=-1/2$; the meromorphic
product has value $2R\cdot(-1/2)=-R$. At $s=0$, the right side is
$2\zeta_{\mathbb R}(-1)=-1/6$.

For part 2, the identity $G_{\alpha,\beta,R}=\zeta_\infty(s;\beta,R)
\prod_p(1+\zeta_{p,1}(s))$ holds in the common half-plane
$\Re s>\max(2/\alpha,1/\beta)$ by (1.1) and (1.5), hence meromorphically on
$\mathbb C$. If $\beta=\alpha$, (1.5) cancels $\zeta_{\mathbb R}(\alpha s)$
and $G=2R^{\alpha s}\zeta_{\mathbb R}(\alpha s-1)$, a shifted zeta with
$\gamma=\alpha$, $d=-1$, $C=2$, $R'=R$.

Now assume $\beta\ne\alpha$. We examine the two candidate pole locations.

* At $s=1/\beta$: $\zeta_{\mathbb R}(\beta s)$ has a simple pole. The factor
  $1/\zeta_{\mathbb R}(\alpha s)$ is finite and nonzero unless
  $\zeta_{\mathbb R}(\alpha/\beta)$ is a pole or zero. Being a positive real
  argument, it is neither a pole (only at $1$) nor a zero: $\zeta_{\mathbb R}$
  has no positive real zeros (its only real zeros are the trivial ones
  $-2,-4,\dots$, and $\zeta_{\mathbb R}>1$ for $>1$, $\zeta_{\mathbb R}<0$ on
  $(0,1)$). Since $\beta\ne\alpha$, $\alpha/\beta\ne1$. The numerator factor
  $\zeta_{\mathbb R}(\alpha/\beta-1)$ has argument $>-1$, hence is finite and
  nonzero unless it equals $1$ (the pole), i.e. unless $\alpha/\beta=2$, i.e.
  $\beta=\alpha/2$. These are all real arguments, so no nontrivial zeros can
  occur.
* At $s=2/\alpha$: $\zeta_{\mathbb R}(\alpha s-1)$ has a simple pole
  (argument $1$) and $1/\zeta_{\mathbb R}(2)$ is finite nonzero. The factor
  $\zeta_{\mathbb R}(2\beta/\alpha)$ has positive real argument and is finite
  nonzero unless $2\beta/\alpha=1$, i.e. $\beta=\alpha/2$.

If $\beta\ne\alpha$, $\beta\ne\alpha/2$, both $s=1/\beta$ and $s=2/\alpha$ are
distinct poles; no zero/pole cancellation between the two factors can occur
because each location has exactly one singular numerator factor and otherwise
finite nonzero factors. If $\beta=\alpha/2$, the two locations coincide and
both numerator factors have simple poles while the denominator is finite, so
$G$ has a double pole at $2/\alpha$. A function
$C R'^{\gamma s}\zeta_{\mathbb R}(\gamma s+d)$ has exactly one pole, simple
(because $\zeta_{\mathbb R}$ has a single simple pole), never two poles or a
double pole. This proves the rigidity assertion. $\square$

**Remark 1.1** (dictionary reading). Equation (2.1) says that the finite-place
product $\prod_p(1+\zeta_{p,1}(s))=\zeta_{\mathbb R}(\alpha s-1)/\zeta_{\mathbb R}(\alpha s)$
is precisely the factor that turns the archimedean fractional circle zeta
$2R^{\alpha s}\zeta_{\mathbb R}(\alpha s)$ into the shifted zeta
$2R^{\alpha s}\zeta_{\mathbb R}(\alpha s-1)$, i.e. into the zeta of an
effective tower with growing multiplicity $2m$. The cancellation is exact only
when the archimedean and $p$-adic fractional orders agree; Theorem 1(2) is the
sharp obstruction to extending it to unequal orders.

---

## 3. Theorem 2: sharp spectral obstructions

**Theorem 2.** Fix $\alpha,\beta>0$, $R>0$, $L\in\mathbb Q_p^\times$.

1. *(No zeta identity.)* There are no constants $a,b\in\mathbb C$ with
   $\zeta_{p,L}=a\zeta_\infty+b$. There is no entire function $h$ with
   $\zeta_{p,L}=e^h\zeta_\infty$ or with $\zeta_\infty=e^h\zeta_{p,L}$.
2. *(No multiplicity-preserving bijection.)* The nonzero eigenvalues of
   $A_{\beta,R}$ all have multiplicity $2$; the nonzero eigenvalues of
   $D_{\alpha,L}$ have multiplicities $\varphi(p^n)=(p-1)p^{n-1}$, which
   equal $2$ for at most one $n$. Hence there is no bijection between the
   nonzero spectra preserving multiplicities (for any $\alpha,\beta,R,L$).
3. *(Weyl-counting obstruction, exact limit set).*
   Let $N_\infty(T)=\#\{\lambda\in\sigma(A_{\beta,R}):\lambda\le T\}$ and
   $N_p(T)=\#\{\lambda\in\sigma(D_{\alpha,L}):\lambda\le T\}$, counted with
   multiplicity. Then for $T>0$,
   $$N_\infty(T)=1+2\bigl\lfloor R T^{1/\beta}\bigr\rfloor,\qquad
   N_p(T)=
   \begin{cases}
   1,&|L|_p^\alpha T<1,\\
   p^{\lfloor\frac1\alpha\log_p(|L|_p^\alpha T)\rfloor},&|L|_p^\alpha T\ge1.
   \end{cases}\tag{3.1}$$
   Consequently,
   $$\lim_{T\to\infty}\frac{N_\infty(T)}{2R\,T^{1/\beta}}=1,\qquad
   \operatorname{Lim}_{T\to\infty}\frac{N_p(T)}{T^{1/\alpha}}
    =\Bigl[\frac{|L|_p}{p},|L|_p\Bigr],\tag{3.2}$$
   and the ratio $N_p(T)/N_\infty(T)$ tends to $0$ if $\alpha>\beta$, to
   $\infty$ if $\alpha<\beta$, and for $\alpha=\beta$ has the exact
   limit-point set $[\,|L|_p/(2Rp),\,|L|_p/(2R)\,]$.
4. *(Heat-trace obstruction, exact limit interval).* With
   $\Theta_\infty,\Theta_p$ as above, (0.3)--(0.5) hold. In particular:
   *$\Theta_\infty(t)=C_{\beta,R}t^{-1/\beta}+O(1)$ with
   $C_{\beta,R}=2R\Gamma(1/\beta)/\beta$ and $|O(1)|\le1$;
   *if $F_\alpha$ is as in (0.4), then $F_\alpha$ is smooth, positive,
   $1$-periodic, nonconstant, with mean $\Gamma(1/\alpha)/(\alpha\log p)$,
   and
   $$\operatorname{Lim}_{t\to0^+}t^{1/\alpha}\Theta_p(t)
    =\Bigl[\frac{|L|_p(p-1)}{p}\,m_{\alpha,p},
           \frac{|L|_p(p-1)}{p}\,M_{\alpha,p}\Bigr];\tag{3.3}$$
   *the ratio $\Theta_p(t)/\Theta_\infty(t)$ tends to $0$ for $\alpha>\beta$,
   to $\infty$ for $\alpha<\beta$, and for $\alpha=\beta$ has the exact
   limit-point interval (0.5).*

*Proof.* Part 1: the pole set of $\zeta_{p,L}$ is the infinite arithmetic
progression $\{s_k\}_{k\in\mathbb Z}$ on $\Re s=1/\alpha$ (Theorem 1.2 above),
whereas an affine function $a\zeta_\infty+b$ has at most one pole, at
$s=1/\beta$, when $a\ne0$, and none when $a=0$; this is impossible. If
$\zeta_{p,L}=e^h\zeta_\infty$ with $h$ entire, then every zero of
$\zeta_\infty$, in particular each trivial zero $s=-2k/\beta$ ($k\ge1$), would
be a zero of $\zeta_{p,L}$, which has none; contradiction. The reverse
equality is impossible for the same reason (or by pole sets).

Part 2: the archimedean nonzero eigenvalues are $n^\beta/R^\beta$ for
$n\in\mathbb Z\setminus\{0\}$, each with multiplicity $2$. The p-adic
multiplicities are $\varphi(p^n)=(p-1)p^{n-1}$; the equation
$(p-1)p^{n-1}=2$ has at most one solution $n\ge1$ (for $p=2$, $n=2$; for
$p=3$, $n=1$; none for $p\ge5$). Since the archimedean side has infinitely
many multiplicity-$2$ eigenvalues, no multiplicity-preserving bijection can
exist.

Part 3: $N_\infty(T)=1+2\lfloor R T^{1/\beta}\rfloor$ is immediate from
$|n|^\beta/R^\beta\le T\iff |n|\le R T^{1/\beta}$. For $N_p$, the eigenvalues
are $0$ and $|L|_p^{-\alpha}p^{\alpha n}$; the number of nonzero eigenvalues
$\le T$ equals $p^m-1$ where $m=\lfloor\frac1\alpha\log_p(|L|_p^\alpha T)\rfloor$
if $m\ge0$ (because $1+\sum_{n=1}^m\varphi(p^n)=p^m$), and $0$ if
$|L|_p^\alpha T<1$. This proves (3.1). The first limit in (3.2) is elementary.
For the second, write $y=\log_p(|L|_p T^{1/\alpha})$; then
$N_p(T)/(|L|_pT^{1/\alpha})=p^{\lfloor y\rfloor-y}=p^{-\{y\}}\in(1/p,1]$,
and as $T\to\infty$, $y\to+\infty$ with fractional part dense in $[0,1)$
indeed every value in $[0,1)$ is attained by suitable $T$; the closure of the
range is $[1/p,1]$. For the ratio, use
$N_p/N_\infty=(N_p/(|L|_pT^{1/\alpha}))(|L|_p/(2R))T^{1/\alpha-1/\beta}(1+o(1))$,
which gives the three cases.

Part 4: put $f(x)=e^{-t(x/R)^\beta}$, nonincreasing on $[0,\infty)$. For a
nonincreasing $f\ge0$,
$$\int_0^\infty f(x)\,dx\ \ge\ \sum_{n\ge1}f(n)\ \ge\
\int_0^\infty f(x)\,dx-f(0),$$
because $f(n)\le\int_{n-1}^n f\le f(n-1)$ summed over $n\ge1$. Thus
$0\le\int_0^\infty f-\sum_{n\ge1}f(n)\le1$. Since
$\int_0^\infty f(x)\,dx=\frac R\beta\Gamma(1/\beta)t^{-1/\beta}$ and
$\Theta_\infty=1+2\sum_{n\ge1}f(n)$, we get (0.3) with
$C_{\beta,R}=2R\Gamma(1/\beta)/\beta$ and the error bounded in absolute value
by $1$.

For $\Theta_p$, let $u=t|L|_p^{-\alpha}$ and
$y=\frac1\alpha\log_p u$. Using
$(p-1)p^{n-1}=\frac{p-1}{p}p^n$ and $t^{1/\alpha}=|L|_p\,u^{1/\alpha}
=|L|_p\,p^y$,
$$t^{1/\alpha}\Theta_p(t)=t^{1/\alpha}
 +|L|_p\frac{p-1}{p}\sum_{n\ge1}p^{n+y}e^{-p^{\alpha(n+y)}}.$$
Comparing with the bilateral sum $F_\alpha(y)=\sum_{m\in\mathbb Z}p^{m+y}e^{-p^{\alpha(m+y)}}$,
the missing terms are
$T_-(y):=\sum_{m\le0}p^{m+y}e^{-p^{\alpha(m+y)}}$.
Writing $x_j=p^{y-j}$ ($j=-m\ge0$), this is $\sum_{j\ge0}x_je^{-x_j^\alpha}
\le\sum_{j\ge0}x_j=p^y/(1-p^{-1})=p^{y+1}/(p-1)$. Hence
$$\Bigl|t^{1/\alpha}\Theta_p(t)-|L|_p\frac{p-1}{p}F_\alpha(y)\Bigr|
\le t^{1/\alpha}+|L|_p\frac{p-1}{p}T_-(y)
\le t^{1/\alpha}+|L|_p p^y
=2t^{1/\alpha},$$
which is (0.4). (Here $|L|_p p^{y}=t^{1/\alpha}$.)

The series defining $F_\alpha$ converges absolutely and locally uniformly on
$\mathbb R$ because $p^{s}e^{-p^{\alpha s}}\to0$ exponentially as
$s\to\pm\infty$ for $\alpha>0$; hence $F_\alpha\in C^\infty$. Positivity is
clear termwise; $1$-periodicity follows by shifting $m\mapsto m+1$. Its mean
is computed by the substitution $v=p^{\alpha(m+y)}$:
$$\int_0^1F_\alpha(y)\,dy
 =\int_{-\infty}^{\infty}p^s e^{-p^{\alpha s}}\,ds
 =\frac{1}{\alpha\log p}\int_0^\infty v^{1/\alpha-1}e^{-v}\,dv
 =\frac{\Gamma(1/\alpha)}{\alpha\log p}.$$
For $k\in\mathbb Z$, the Fourier coefficient is
$$\widehat F_\alpha(k)
 =\int_0^1F_\alpha(y)e^{-2\pi iky}\,dy
 =\frac{1}{\alpha\log p}\,
  \Gamma\!\Bigl(\frac1\alpha-\frac{2\pi ik}{\alpha\log p}\Bigr),$$
which is nonzero because the Gamma function has no zeros. Hence $F_\alpha$ is
not constant. As a continuous periodic nonconstant function it has positive
minimum $m_{\alpha,p}>0$ and maximum $M_{\alpha,p}>m_{\alpha,p}$.

Now let $t\to0^+$. Then $y(t)=\frac1\alpha\log_p(t|L|_p^{-\alpha})\to-\infty$,
and by (0.4), $t^{1/\alpha}\Theta_p(t)=|L|_p\frac{p-1}{p}F_\alpha(y(t))+o(1)$.
For every $y_0\mathbb R$ choose $t_j$ with $y(t_j)=y_0-j$; by periodicity the
sequence of values converges to $|L|_p\frac{p-1}{p}F_\alpha(y_0)$. Conversely
every such sequence has $y(t)\bmod1$ in the compact circle, so its limit
points are contained in the range of $F_\alpha$. Hence the limit-point set is
the interval in (3.3). Dividing by
$t^{1/\alpha}\Theta_\infty(t)\to C_{\beta,R}$ gives (0.5) when $\alpha=\beta$;
if $\alpha\ne\beta$, the factor $t^{1/\alpha-1/\beta}$ makes the ratio tend to
$0$ ($\alpha>\beta$) or $\infty$ ($\alpha<\beta$), as stated. $\square$

**Remark 2.1** (sharpness of the matching). The exponents of the Weyl and
heat-trace asymptotics agree iff $\alpha=\beta$: both counting functions grow
like $T^{1/\alpha}$, both heat traces like $t^{-1/\alpha}$. Theorem 2 shows
that even on this matching locus the ratio does not have a limit; its exact
range of oscillations is the interval determined by $[m_{\alpha,p},M_{\alpha,p}]$.
This is a quantitative version of the log-periodic Weyl coefficient of
`smxvenfuf m2`, now compared with the fractional archimedean tower of
arbitrary order.

---

## 4. Theorem 3: the fractional additive adelic operator for all orders

Let $\mathcal P$ be the set of primes, $\{|q|_v\}_{v\in\{\infty\}\cup\mathcal P}$
the normalised absolute values on $\mathbb Q$ ($|p|_p=p^{-1}$,
$|q|_\infty$ the usual one), so the product formula
$\prod_v|q|_v=1$ holds. For $\gamma>0$ and $q\in\mathbb Q^\times$ put
$$E_\gamma(q)=\sum_{v\in\{\infty\}\cup\mathcal P}\bigl(|q|_v^\gamma-1\bigr);$$
the sum is finite because $|q|_v=1$ for almost all $v$. Set
$E_\gamma(0)=0$. This is exactly the family left open in `smxvenfuf m5`
Remark 4.4 (there proved for $\gamma=2$ with different methods).

**Theorem 3.** For every $\gamma>0$:

1. $E_\gamma(q)\ge0$ for all $q\in\mathbb Q$; moreover the set of zeros is
   exactly $\{0,1,-1\}$.
2. For $q=\pm a/b$ with $a,b\ge1$, $(a,b)=1$, $q\ne\pm1$:
   $$E_\gamma(q)\ \ge\ \frac{\gamma^2\ln2}{4}\,\log\max(a,b)
   \ \ge\ \frac{\gamma^2(\ln2)^2}{4}.\tag{4.1}$$
   In particular $E_\gamma$ is proper and has a spectral gap above the
   three-dimensional kernel.
3. The operator $\Delta_{E_\gamma}$ defined by
   $\Delta_{E_\gamma}\chi_q=E_\gamma(q)\chi_q$ on the character basis of
   $L^2(\mathbb A_{\mathbb Q}/\mathbb Q)\cong\ell^2(\mathbb Q)$ (as in
   `smxvenfuf m5` §4) is self-adjoint, nonnegative, has compact resolvent,
   kernel of dimension $3$, and $\Theta_{E_\gamma}(t)=\sum_{q\in\mathbb Q}
   e^{-tE_\gamma(q)}<\infty$ for every $t>0$.
4. For every $T>0$
   $$N^+_{E_\gamma}(T):=\#\{q\in\mathbb Q:0<E_\gamma(q)\le T\}\ge
   \Bigl\lfloor\Bigl(\frac T2+1\Bigr)^{1/\gamma}\Bigr\rfloor
   \prod_{p\le P}p-1 \tag{4.2}$$
   whenever $P\ge2$ satisfies
   $S_\gamma(P):=\sum_{p\le P}(p^\gamma-1)\le T/2$. Consequently there are
   $T_\gamma,c_\gamma>0$ with
   $$N^+_{E_\gamma}(T)\ge\exp\!\bigl(c_\gamma (T\log T)^{1/(\gamma+1)}\bigr)
   \qquad(T\ge T_\gamma),\tag{4.3}$$
   explicitly one may take for large $T$
   $P(T)=\lfloor(T\log T/(16(\gamma+1)))^{1/(\gamma+1)}\rfloor$ and
   $c_\gamma=\frac1{16}(16(\gamma+1))^{-1/(\gamma+1)}$.
   Therefore the spectral zeta $\zeta_{E_\gamma}(s)=\sum_{E_\gamma(q)>0}
   E_\gamma(q)^{-s}$ diverges for every $s\in\mathbb C$, the Mellin integral
   $\int_0^\infty t^{s-1}(\Theta_{E_\gamma}(t)-3)\,dt$ diverges for every
   $s$, and $t^N\Theta_{E_\gamma}(t)\to\infty$ as $t\to0^+$ for every $N>0$.

*Proof.* (1) For $q\ne0$, let $S$ be the finite nonempty set of places with
$\log|q|_v\ne0$ (empty exactly when $|q|_v=1$ for all $v$, i.e. $q=\pm1$ by
the product formula). By the product formula $\sum_{v\in S}\log|q|_v=0$.
Applying finite Jensen to the strictly convex function $x\mapsto e^{\gamma x}$,
$$\frac1{|S|}\sum_{v\in S}e^{\gamma\log|q|_v}
 \ \ge\ \exp\Bigl(\frac{\gamma}{|S|}\sum_{v\in S}\log|q|_v\Bigr)=1,$$
so $E_\gamma(q)=\sum_{v\in S}(e^{\gamma\log|q|_v}-1)\ge0$. Equality would
force all $\log|q|_v$ equal, hence all zero, hence $q=\pm1$. $q=0$ was set to
$0$.

(2) Write $x_v=\log|q|_v$, and let $S_+=\{v:x_v>0\}$,
$P:=\sum_{v\in S_+}x_v$. For $q=\pm a/b$, the positive places are the
archimedean place (if $a>b$) together with the primes dividing $b$. Hence
$P=\log\max(a,b)$ if $q\ne\pm1$ (for $a>b$:
$\log(a/b)+\sum_{p|b}v_p(b)\log p=\log a$; for $a<b$: $\sum_{p|b}v_p(b)\log p=\log b$).
Let $m_+=|S_+|$. Then $m_+\le1+\omega(b)$, where $\omega(b)$ is the number of
distinct prime divisors of $b$. Since $b\ge2^{\omega(b)}$,
$\omega(b)\le\log_2 b\le P/\ln2$. Therefore $m_+\le1+P/\ln2$ and, by
Cauchy--Schwarz,
$$\sum_{v\in S_+}x_v^2\ \ge\ \frac{P^2}{m_+}\ \ge\
\frac{P^2}{1+P/\ln2}.$$
Since $P\ge\ln2$ for $(\max(a,b))\ge2$ and $P\mapsto P/(1+P/\ln2)$ is
increasing on $(0,\infty)$,
$$\frac{P^2}{1+P/\ln2}=P\cdot\frac{P}{1+P/\ln2}\ \ge\ P\cdot\frac{\ln2}{2}.$$
Now for real $x$: if $x\ge0$, $e^{\gamma x}-1\ge\gamma x+\frac{\gamma^2x^2}{2}$
(Taylor series with nonnegative terms); if $x<0$, $e^{\gamma x}-1\ge\gamma x$
(since $e^y\ge1+y$ for all real $y$). Summing over all places and using
$\sum_{v\in S}x_v=0$,
$$E_\gamma(q)=\sum_{v\in S}(e^{\gamma x_v}-1)
 \ \ge\ \gamma\sum_{v\in S}x_v
 +\frac{\gamma^2}{2}\sum_{v\in S_+}x_v^2
 \ =\frac{\gamma^2}{2}\sum_{v\in S_+}x_v^2
 \ \ge\ \frac{\gamma^2\ln2}{4}\,P.$$
This proves (4.1). Properness and the spectral gap follow at once.

(3) The diagonal operator on $\ell^2(\mathbb Q)$ with eigenvalues
$E_\gamma(q)$ is self-adjoint; properness makes its resolvent compact and the
multiplicities finite. The kernel is spanned by $q=0,\pm1$. Since
$E_\gamma(q)\to\infty$ as $|q|\to\infty$ in the proper sense, for fixed
$t>0$ only finitely many eigenvalues are $\le T$ and
$\sum_q e^{-tE_\gamma(q)}<\infty$; real-analyticity on $(0,\infty)$ follows
from local uniform convergence.

(4) Fix $P\ge2$ with $S_\gamma(P)\le T/2$. Let $\mathcal B_P$ be the set of
squarefree $b\ge1$ all of whose prime factors are $\le P$. For
$b\in\mathcal B_P$,
$$\sum_{p\mid b}(p^\gamma-1)\le S_\gamma(P)\le T/2.$$
Choose any $a\ge1$ with $(a,b)=1$ and
$a\le b\,(T/2+1)^{1/\gamma}$. Since
$|q|_p^\gamma-1\le0$ for $p\mid a$, we have
$$E_\gamma(a/b)=(a/b)^\gamma-1+\sum_{p\mid b}(p^\gamma-1)
 +\sum_{p\mid a}(p^{-\gamma v_p(a)}-1)
 \le \frac T2+\frac T2+0=T.$$
For fixed $b$, the number of integers $1\le a\le b\lfloor (T/2+1)^{1/\gamma}\rfloor$
coprime to $b$ is $\varphi(b)\lfloor(T/2+1)^{1/\gamma}\rfloor$ (each block of
length $b$ contains $\varphi(b)$ residues coprime to $b$). Different $b$'s
give different reduced fractions. Summing over $\mathcal B_P$,
$$\sum_{b\in\mathcal B_P}\varphi(b)=\prod_{p\le P}(1+\varphi(p))
 =\prod_{p\le P}p,$$
which gives (4.2) after discarding the single fraction $a/b=1$ (which
contributes $E_\gamma=0$).

For (4.3), choose $P=\lfloor(T\log T/(16(\gamma+1)))^{1/(\gamma+1)}\rfloor$.
For $T\ge T_\gamma$ sufficiently large, $P\ge2$ and
$\log P\ge\log T/(2(\gamma+1))$ (the floor and lower-order terms are
absorbed). Using the elementary Chebyshev bound $\pi(P)\le2P/\log P$,
$$S_\gamma(P)=\sum_{p\le P}(p^\gamma-1)\le\pi(P)P^\gamma
 \le\frac{2P^{\gamma+1}}{\log P}
 \le 4(\gamma+1)\frac{T\log T}{16(\gamma+1)}
 =\frac T4\le\frac T2.$$
Also $P\ge\frac12(T\log T/(16(\gamma+1)))^{1/(\gamma+1)}$ for large $T$. By
the elementary Chebyshev lower bound $\theta(P):=\sum_{p\le P}\log p\ge P/4$
and $\prod_{p\le P}p=e^{\theta(P)}$,
$$\prod_{p\le P}p\ge e^{P/4}\ge
 \exp\!\Bigl(\frac18\Bigl(\frac{T\log T}{16(\gamma+1)}\Bigr)^{1/(\gamma+1)}\Bigr).$$
The floor factor in (4.2) is at least $(T/4)^{1/\gamma}$ for large $T$,
and this polynomial-in-$T$ factor is absorbed into the exponential, giving
(4.3) with, say,
$c_\gamma=\frac1{16}(16(\gamma+1))^{-1/(\gamma+1)}$ for $T$ large enough.

For the zeta divergence, first let $s=\sigma>0$ be real. By (4.3),
$$\sum_{0<E_\gamma(q)\le T}E_\gamma(q)^{-\sigma}
 \ge N^+_{E_\gamma}(T)\,T^{-\sigma}
 \ge \exp\!\bigl(c_\gamma(T\log T)^{1/(\gamma+1)}-\sigma\log T\bigr)
 \longrightarrow\infty.$$
Hence the Dirichlet series with nonnegative coefficients diverges for every
real $\sigma>0$. For complex $s$ with $\Re s>0$, convergence of
$\sum_qE_\gamma(q)^{-s}$ would imply, by the standard theorem that a
generalized Dirichlet series with nonnegative coefficients has equal
abscissae of convergence and absolute convergence, absolute convergence for
every larger real part, contradicting the divergence just proved. For
$\Re s\le0$ the terms do not tend to $0$ because $|E_\gamma(q)^{-s}|=
E_\gamma(q)^{-\Re s}\ge1$ for infinitely many $q$.

Finally, taking $T=t^{-(\gamma+1)/\gamma}$ in (4.3) gives
$$\Theta_{E_\gamma}(t)\ge e^{-tT}N^+_{E_\gamma}(T)
 \ge\exp\!\bigl(c_\gamma (T\log T)^{1/(\gamma+1)}-tT\bigr)
 =\exp\!\bigl(c_\gamma t^{-1/\gamma}(\log(1/t))^{1/(\gamma+1)}+O(t^{-1/\gamma})\bigr),$$
because $tT=t^{-1/\gamma}$ and
$(T\log T)^{1/(\gamma+1)}=(t^{-(\gamma+1)/\gamma})^{\frac1{\gamma+1}}
(\log T)^{\frac1{\gamma+1}}
=t^{-1/\gamma}(\log T)^{1/(\gamma+1)}$ with
$\log T=\frac{\gamma+1}{\gamma}\log(1/t)$. Since
$t^{-1/\gamma}(\log(1/t))^{1/(\gamma+1)}$ dominates $t^{-1/\gamma}$ and any
fixed power $t^{-N}$ as $t\to0^+$, $t^N\Theta_{E_\gamma}(t)\to\infty$ for
every $N>0$. Consequently the Mellin integral diverges for every $s$. $\square$

**Remark 3.1** (logarithmic limit). Since $\sum_v\log|q|_v=0$ by the product
formula, Taylor expansion to second order gives
$E_\gamma(q)=\frac{\gamma^2}{2}\sum_v(\log|q|_v)^2+O(\gamma^3)$ as
$\gamma\to0^+$ for fixed $q$; this is the logarithmic quadratic energy used in
the small-$\gamma$ part of the argument of `smxvenfuf m5` Remark 4.4. The
proof above is uniform in $\gamma>0$ and requires no smallness assumption.

---

## 5. Deterministic verification

`verify.py` runs with `python3` (mpmath and sympy) and checks every algebraic
identity, residue, functional equation, limit formula and inequality quoted in
Theorems 1--3. Its saved output is `verify_output.txt`, ending in
`ALL CHECKS PASSED` (the saved run performs 253 individual checks). The checks include:

1. symbolic verification of the local $p$-adic zeta factorization, reflection
   law and residue formula;
2. high-precision direct-sum comparison for $\zeta_{p,L}$, $\zeta_\infty$,
   the heat traces and the error bounds (0.3)--(0.4);
3. exact count formulas (3.1) and numerical sampling of the limit-point
   intervals (3.2), (3.3);
4. numerical verification of the Euler product (1.5) and of the dictionary
   identity (2.1), including the analytic-continuation values at $s=0$ and
   $s=1/\alpha$;
5. symbolic pole-count verification of the rigidity theorem;
6. exhaustive rational checks of positivity and of the properness bound (4.1)
   for several orders $\gamma$, plus exact construction counts verifying
   (4.2) and the growth bound (4.3).

---

## 6. Scope, limitations, and what is not claimed

* The two operators compared here are defined spectrally by their Fourier
  multipliers. The archimedean operator is the **spectral** fractional power
  of the circle Laplacian (the nonlocal operator with symbol $|n|^\beta$),
  not the restricted regional fractional Laplacian; the $p$-adic operator is
  the compact-group Vladimirov operator on $L\mathbb Z_p$ of `smxvenfuf m2`.
* No claim is made that either operator is derived from a gravitational
  action or from a consistent truncation of KK gravity. The results are exact
  spectral/analytic statements about the stated towers.
* The product dictionary (2.1) is stated for the unit-scale compact $p$-adic
  circles $L=1$ at all finite places; a single finite scale $L$ enters
  $\zeta_{p,L}$ by the elementary factor $|L|_p^{\alpha s}$ and the
  zero-mode-included local factor then does not telescope. No canonical
  all-scale adelic product is constructed.
* The operator $\Delta_{E_\gamma}$ is the renormalised additive adelic model of
  `smxvenfuf m5` (Fourier dual to a multiplication operator on
  $\ell^2(\mathbb Q)$). Its spectral zeta diverges for every $s$; no
  meromorphic continuation, functional equation, or trace formula for it is
  claimed.
* No literature-priority claim is made; standard facts used are the
  meromorphic continuation and functional equation of the Riemann zeta
  function, the product formula, Jensen's inequality, and the elementary
  Chebyshev bounds $\pi(x)\le2x/\log x$, $\theta(x)\ge x/4$ (as also used in
  `smxvenfuf m5`).
* The numerical checks are deterministic consistency checks of exact
  identities; they do not replace the proofs.

---

## 7. Relation to archived work

* `smxvenfuf m2` (compact $p$-adic circle) proved the spectrum, the zeta
  formula, the reflection identity, the heat-trace series and the log-periodic
  Weyl law used as inputs here, and gave an $\alpha=2$ comparison table with
  the ordinary real circle. The present report uses those results as inputs
  and does not reprove them.
* `smxvgo1ze m3` Theorem 4.1 proved the local identity
  $1+\zeta_{p,1}=\zeta_p(\alpha s-1)/\zeta_p(\alpha s)$ and the Euler product
  (1.5). The new step here is to combine it with the **fractional**
  archimedean circle zeta $2R^{\beta s}\zeta_{\mathbb R}(\beta s)$, to
  prove the exact cancellation dictionary (2.1), and to prove that it is
  rigid: no unequal order pair $(\alpha,\beta)$ produces a single shifted
  zeta.
* `smxvenfuf m5` introduced $E_2$, proved its positivity, properness,
  super-polynomial counting and zeta divergence, and left the extension to
  general exponents open in Remark 4.4. Theorem 3 settles that open item for
  all $\gamma>0$, sharpening the properness statement to the explicit bound
  (4.1).
* The fractional circle spectral zeta $2R^{\beta s}\zeta_{\mathbb R}(\beta s)$
  is elementary and is also the object of the parallel direction d1 (member
  m7). Here it is used only as the archimedean side of the comparison and no
  Casimir/vacuum or mass-gap threshold result of d1 is claimed or duplicated.
* No other archived result is re-proved; the obstruction statements of
  Theorem 2 are new, as are the limit-point intervals (0.2), (0.5), (3.3) and
  the rigidity statement of Theorem 1(2).
