# Fractional quantum modularity and cocycles for $Z_{\chi,h/k}(s)$

**Member:** m1 (swarm `smy4wuytj`, direction `d1`, `cocycle-Zchi`).
**Files:** `report.md`, `verify.py`, `verify_output.txt`, `sources.md`.

## 0. Result in one paragraph

Let $\chi$ be a primitive odd Dirichlet character modulo $f$, let
\[
 g_\chi(\tau)=\sum_{n\in\mathbb Z} n\chi(n)e^{2\pi i n^2\tau},
 \qquad
 F_s(\tau)=\sum_{n\ge1}\chi(n)n^{-2s}e^{2\pi i n^2\tau},
\]
and let $Z_{\chi,h/k}(s)=M^{-2s}\sum_{j=1}^M\chi(j)e^{2\pi i h j^2/k}\zeta(2s,j/M)$,
$M=\operatorname{lcm}(f,k)$, be the archived root-of-unity value. The unary theta
series $g_\chi$ is a cusp form of weight $3/2$ with a finite-order multiplier
system $\chi_{\rm Sh}$ (Shimura). We prove that for every fixed $s$ with
$\operatorname{Re}s>-\tfrac34$, the boundary function $h/k\mapsto Z_{\chi,h/k}(s)$
is a **quantum modular form of weight**
\[
 \kappa=\frac12-2s
\]
on the congruence subgroup $\Gamma_\chi$, with multiplier
$\overline{\chi_{\rm Sh}}$ and an explicit period integral. More precisely, for
$\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\Gamma_\chi$ with $c\ge0$ and
all rational $x=h/k$ outside the cusp $-d/c$,
\[
 r_\gamma(x;s):=Z_{\chi,x}(s)
 -\overline{\chi_{\rm Sh}(\gamma)}(cx+d)^{-\kappa}
 Z_{\chi,\gamma x}(s)
\tag{0.1}
\]
equals the convergent integral (3.4) below. It extends continuously to
$\mathbb R\setminus\{-d/c\}$, and is $C^m$ whenever $\operatorname{Re}s>m-\tfrac34$.
For $s=0$ it is real-analytic (a general-$\chi$ version of the
Goswami--Osburn period). The periods satisfy the exact $1$-cocycle identity
(3.10). For $m\ge0$ and $s=-m-\tfrac12$, all the boundary values vanish
identically on $\mathbb Q$ (Proposition 3.6), so the law is trivial at those
points. For $s\ne0$ the period has a lacunary Fourier expansion whose
coefficients decay only like $n^{-2s-2}$; the construction is therefore a
continuous/$C^m$ quantum-modular cocycle (real-analytic at $s=0$), and no
real-analyticity is asserted for $s\ne0$.

We also explain how the finite-index statement induces a vector-valued
$SL_2(\mathbb Z)$ cocycle (Section 3.4), and record numerical evidence that
outside the half-plane $\operatorname{Re}s>-\tfrac34$ the natural-weight defect
fails to extend (Section 4.3).

---

## 1. Setting and notation

Let $\mathbb H=\{\tau:\operatorname{Im}\tau>0\}$, $q=e^{2\pi i\tau}$. Let $\chi$
be a primitive odd character modulo $f$ (so $\chi(-1)=-1$). For rational
$x=h/k$ in lowest terms, $k\ge1$, put
\[
 M=\operatorname{lcm}(f,k),\qquad
 a_j(x)=\chi(j)e^{2\pi i h j^2/k}\quad(1\le j\le M),
\]
\[
 Z_{\chi,x}(s)=M^{-2s}\sum_{j=1}^{M}a_j(x)\,
 \zeta\!\left(2s,\frac jM\right).
\tag{1.1}
\]
This is exactly the entire function of $s$ constructed in the archive
`results/fractional_qseries_modular_findings/swarm_smy4v4gqj_m1/` (there
denoted $Z_{\chi,h/k}(s)$). For odd $\chi$ the possible pole at $s=\tfrac12$
cancels because $a_{M-j}(x)=-a_j(x)$ and the fixed points have $a=0$; thus
$Z_{\chi,x}$ is entire in $s$. Its radial meaning is
\[
 \lim_{r\to1^-}F_s(r\omega)=\lim_{\tau\to x\ \mathrm{vertically}}F_s(\tau)
 =Z_{\chi,x}(s),
 \qquad \omega=e^{2\pi i x},
\tag{1.2}
\]
which is the archived radial-limit theorem (Theorem 3.1 and Theorem 4.1(c) of
the m1 archive). We shall use (1.2) as an imported result of the first volume.

We write
\[
 g(\tau):=g_\chi(\tau)
 =\sum_{n\in\mathbb Z}n\chi(n)e^{2\pi i n^2\tau}
 =2\sum_{n\ge1}n\chi(n)e^{2\pi i n^2\tau}.
\tag{1.3}
\]
Because $n\chi(n)$ is even in $n$, the bilateral sum does not vanish. Note
also that $n^{-2s}\chi(n)$ is even in $n$ only when $s$ is half-integral; the
one-sided series $F_s$ is a false theta for general $s$.

### 1.1 Imported Shimura lemma

We use the following classical fact.

**Lemma 1.1 (unary theta, Shimura).** *Let $\chi$ be a primitive odd Dirichlet
character modulo $f$. Then $g_\chi$ is a cusp form of weight $3/2$ for
$\Gamma_0(4f^2)$ with a multiplier system $\chi_{\rm Sh}$ of finite order:
\[
 g_\chi(\gamma\tau)=\chi_{\rm Sh}(\gamma)\,
 (c\tau+d)^{3/2}g_\chi(\tau),
 \qquad \gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\Gamma_0(4f^2),
\tag{1.4}
\]
where for $c>0$ the power is defined by the principal logarithm on $\mathbb H$
($\operatorname{Im}(c\tau+d)>0$, hence $\arg(c\tau+d)\in(0,\pi)$), and the
multiplier is extended by the usual cocycle relation. In particular, there is
a finite-index congruence subgroup*
\[
 \Gamma_\chi\subseteq\Gamma_0(4f^2)\cap\ker\chi_{\rm Sh}
\tag{1.5}
\]
*containing $T=(1\,1;0\,1)$, such that $g_\chi(\gamma\tau)=
(c\tau+d)^{3/2}g_\chi(\tau)$ on $\Gamma_\chi$.*

This is the unary-theta case of Shimura's construction of half-integral weight
forms; $\Gamma_\chi$ can be taken as a principal congruence subgroup
$\Gamma(N)$ with $N$ divisible by a fixed power of $2$ and $f$. For
$\chi=\chi_4$ one may take $\Gamma_\chi=\Gamma_1(64)$; this is checked
numerically on the generator used below and is consistent with Shimura's
level $4f^2=64$. The exact multiplier is not needed for the period formula,
because it cancels from the difference (0.1); it is needed only to state the
homogeneous transformation law. (See `sources.md`.)

---

## 2. Fractional integral representation and change of variables

Put
\[
 \beta=s+\frac12,\qquad \kappa:=\frac12-2s=\frac32-2\beta,
 \qquad \lambda:=1+\beta-\frac32=s.
\tag{2.1}
\]
Thus $\kappa=3/2-2\beta$ is the weight obtained from $3/2$ by fractional
integration of order $\beta$.

**Lemma 2.1 (vertical fractional integral).** *For $\operatorname{Re}\beta>0$
and $\tau\in\mathbb H$,*
\[
 F_s(\tau)=C_\beta\int_0^\infty u^{\beta-1}g(\tau+iu)\,du,
 \qquad C_\beta=\frac{(2\pi)^\beta}{2\Gamma(\beta)}.
\tag{2.2}
\]
*Equivalently, with the branch $(w-\tau)^{\beta-1}$ principal on the vertical
ray,*
\[
 F_s(\tau)=C_\beta\,i^{-\beta}\int_\tau^{i\infty}
 g(w)(w-\tau)^{\beta-1}\,dw.
\tag{2.3}
\]
*Both sides are entire in $\beta$ after the substitution $w=\tau+iu$ and the
series expansion.*

*Proof.* Insert the absolutely convergent Fourier series
$g(\tau+iu)=2\sum_{n\ge1}n\chi(n)e^{2\pi i n^2\tau}e^{-2\pi n^2u}$ and use
$\int_0^\infty u^{\beta-1}e^{-2\pi n^2u}\,du
=\Gamma(\beta)(2\pi n^2)^{-\beta}$. This gives
\[
 C_\beta\int_0^\infty u^{\beta-1}g(\tau+iu)\,du
 =\frac{(2\pi)^\beta}{2\Gamma(\beta)}\cdot
 2\Gamma(\beta)\sum_{n\ge1}\chi(n)n^{1-2\beta}e^{2\pi i n^2\tau}
 =F_s(\tau),
\]
since $1-2\beta=-2s$. The passage to (2.3) is $w=\tau+iu$,
$dw=i\,du$, $(w-\tau)^{\beta-1}=i^{\beta-1}u^{\beta-1}$, hence
$u^{\beta-1}du=i^{-\beta}(w-\tau)^{\beta-1}dw$. $\square$

Note that (2.2) is precisely a fractional Riemann--Liouville integral in
$\tau$; in the $q$-variable it is the Hadamard integral $J^s$ of the first
archive, because $(q\frac d{dq})q^{n^2}=n^2q^{n^2}$ and
$(2\pi i)^{-s}\partial_\tau^{-s}$ acts by $n^{-2s}$.

**Lemma 2.2 (modular change of variables).** *Let
$\gamma=(a\,b;c\,d)\in\Gamma_\chi$ with $c>0$ (or $c=0,d=1$). For
$\operatorname{Re}\beta>0$ and $\tau\in\mathbb H$, with branches chosen by
analytic continuation from the vertical ray,*
\[
 F_s(\gamma\tau)
 =C_\beta i^{-\beta}\chi_{\rm Sh}(\gamma)(c\tau+d)^{\kappa}
 \int_{\tau}^{\gamma^{-1}i\infty}
 g(z)(z-\tau)^{\beta-1}
 \left(\frac{c\tau+d}{cz+d}\right)^{\!s}dz.
\tag{2.4}
\]
*Equivalently, defining $R_\gamma(\tau)$ by*
\[
 F_s(\gamma\tau)-\chi_{\rm Sh}(\gamma)(c\tau+d)^\kappa F_s(\tau)
 =:R_\gamma(\tau),
\tag{2.5}
\]
*one has*
\[
\begin{aligned}
 R_\gamma(\tau)=C_\beta i^{-\beta}\chi_{\rm Sh}(\gamma)(c\tau+d)^\kappa
 \Big[&\int_{\tau}^{i\infty}g(z)(z-\tau)^{\beta-1}
 \left(\left(\frac{c\tau+d}{cz+d}\right)^{\!s}-1\right)dz\\
 &+(c\tau+d)^s\int_{i\infty}^{\gamma^{-1}i\infty}
 g(z)(z-\tau)^{\beta-1}(cz+d)^{-s}\,dz\Big].
\end{aligned}
\tag{2.6}
\]

*Proof.* Start from (2.2) at $\gamma\tau$:
\[
 F_s(\gamma\tau)=C_\beta\int_0^\infty u^{\beta-1}g(\gamma\tau+iu)\,du.
\]
Change variables $w=\gamma z$, so $w-\gamma\tau=iu$; the path is
$z:\tau\to\gamma^{-1}i\infty$ (oriented). We have
\[
 g(\gamma z)=\chi_{\rm Sh}(\gamma)(cz+d)^{3/2}g(z),\qquad
 dw=\frac{dz}{(cz+d)^2},
\]
and
\[
 \gamma z-\gamma\tau
 =\frac{z-\tau}{(cz+d)(c\tau+d)}.
\]
Since $w-\gamma\tau=iu$, raising to the power $\beta-1$ and continuing the
branch along the path gives
\[
 u^{\beta-1}du
 =i^{-\beta}(w-\gamma\tau)^{\beta-1}dw
 =i^{-\beta}(z-\tau)^{\beta-1}(cz+d)^{-(\beta-1)-2}(c\tau+d)^{-(\beta-1)}dz.
\]
Multiplying by $(cz+d)^{3/2}$ gives the exponent
$3/2-(\beta-1)-2=1/2-\beta=-(1+\beta-3/2)=-s$ by (2.1). Thus
\[
 F_s(\gamma\tau)
 =C_\beta i^{-\beta}\chi_{\rm Sh}(\gamma)(c\tau+d)^{1-\beta}
 \int_\tau^{\gamma^{-1}i\infty}
 g(z)(z-\tau)^{\beta-1}(cz+d)^{-s}\,dz.
\]
Now $1-\beta=(\frac32-2\beta)+(1+\beta-\frac32)=\kappa+s$. This is
(2.4). To get (2.6), split the integral from $\tau$ to
$\gamma^{-1}i\infty$ at $i\infty$:
\[
 \int_\tau^{\gamma^{-1}i\infty}
 =\int_\tau^{i\infty}+\int_{i\infty}^{\gamma^{-1}i\infty}.
\]
In the first term write
$(c\tau+d)^{-s}(cz+d)^{-s}(c\tau+d)^\kappa
=(c\tau+d)^\kappa\big((c\tau+d)/(cz+d)\big)^s$ and subtract the
$s$-th-power-free term $\int_\tau^{i\infty}$, which is
$F_s(\tau)/(C_\beta i^{-\beta})$ by (2.3). $\square$

The path from $i\infty$ to $\gamma^{-1}i\infty$ in (2.6) is any path in
$\mathbb H$ ending at the cusp; since $g$ is a cusp form it decays
exponentially at both cusps, so the integral converges absolutely for all
$s\in\mathbb C$ (the polynomial factor $(cz+d)^{-s}$ is dominated by the
exponential decay).

**Remark 2.3.** When $s=0$, the first term of (2.6) vanishes identically:
the bracket is $(c\tau+d)^0/(cz+d)^0-1=0$. Thus
\[
 R_\gamma(\tau)=C_{1/2}i^{-1/2}\chi_{\rm Sh}(\gamma)(c\tau+d)^{1/2}
 \int_{i\infty}^{\gamma^{-1}i\infty}
 g(z)(z-\tau)^{-1/2}\,dz
 \qquad(s=0),
\tag{2.7}
\]
a fixed-path integral which is visibly real-analytic in $\tau$ off the
cusp. For general $s$ the first term is the genuinely fractional correction;
it is the source of the regularity threshold in Section 3.3.

---

## 3. Main theorem: fractional quantum modularity and the cocycle

### 3.1 Boundary values and the period formula

Let $x=h/k\in\mathbb Q$ (lowest terms), $x\neq -d/c$. Let $\tau\to x$
vertically. By (1.2),
\[
 F_s(\tau)\longrightarrow Z_{\chi,x}(s),\qquad
 F_s(\gamma\tau)\longrightarrow Z_{\chi,\gamma x}(s),
\]
because $\gamma\tau$ also approaches the rational $\gamma x$ vertically
($\gamma'(x)=(cx+d)^{-2}>0$ when $cx+d$ is real). In (2.6), put
$\tau=x+iy$ and let $y\to0^+$. The second integral is over the fixed path
$i\infty\to\gamma^{-1}i\infty$ in $\mathbb H$; its limit is
\[
 (cx+d)^s\int_{i\infty}^{\gamma^{-1}i\infty}
 g(z)(z-x)^{\beta-1}(cz+d)^{-s}\,dz,
\tag{3.1}
\]
with the principal branch (since $z\in\mathbb H$, $x\in\mathbb R$, so
$\arg(z-x)\in(0,\pi)$). In the first integral substitute $z=\tau+iu$ and let
$y\downarrow0$. Since $g(x+iu)$ is bounded by $C u^{-3/4}$ (Lemma 3.1 below),
the bracket is $O(u)$ and the modulus is
$u^{\operatorname{Re}\beta-1}\cdot u\cdot u^{-3/4}
=u^{\operatorname{Re}\beta-3/4}$, which is integrable near $0$ for
$\operatorname{Re}\beta>-\tfrac14$. In particular it is integrable for our
standing hypothesis $\operatorname{Re}s>-\tfrac12$ (i.e.
$\operatorname{Re}\beta>0$), and dominated convergence gives
\[
 \int_0^\infty g(x+iu)(iu)^{\beta-1}
 \left[\left(\frac{cx+d}{c(x+iu)+d}\right)^s-1\right]i\,du.
\tag{3.2}
\]
Therefore, with
\[
 \kappa=\frac12-2s,\qquad \beta=s+\frac12,\qquad
 C_\beta=\frac{(2\pi)^\beta}{2\Gamma(\beta)},
\tag{3.3}
\]
we obtain for all rational $x$ with $cx+d\neq0$:
\[
\begin{aligned}
 r_\gamma(x;s)
 &:=Z_{\chi,x}(s)-\overline{\chi_{\rm Sh}(\gamma)}(cx+d)^{-\kappa}
   Z_{\chi,\gamma x}(s)\\
 &=-C_\beta i^{-\beta}\Big\{
  \int_0^\infty g(x+iu)(iu)^{\beta-1}
   \left[\left(\frac{cx+d}{c(x+iu)+d}\right)^s-1\right]i\,du\\
 &\hspace{3.2em}
 +(cx+d)^s\int_{i\infty}^{\gamma^{-1}i\infty}
   g(z)(z-x)^{\beta-1}(cz+d)^{-s}\,dz
 \Big\}.
\end{aligned}
\tag{3.4}
\]
This is the exact period formula. It is independent of the explicit multiplier
of $g$ (the multiplier has cancelled); the character $\chi$ enters only via
$g$ and via the boundary values $Z_{\chi,x}$.

**Entire continuation at rational points.** Formula (3.4) was derived under
$\operatorname{Re}s>-\tfrac12$, but at any fixed rational $x$ both sides are
entire in $s$. Indeed, as a consequence of the archived radial expansion and
Proposition 3.6 below, $g(x+iu)=O_N(u^N)$ as $u\to0^+$ for every $N$ at every
rational $x$ (all Taylor coefficients $Z_{\chi,x}(-m-\tfrac12)$ vanish).
Hence both integrals in (3.4) converge absolutely for every $s\in\mathbb C$
at rational $x$, and define entire functions of $s$; the left-hand side is
entire by (1.1). Thus (3.4) gives an exact formula for $r_\gamma(x;s)$ for
all $s\in\mathbb C$ and all rational $x\ne -d/c$; the continuous extension
proved below uses $\operatorname{Re}s>-\tfrac34$ and is not available from
this argument when $\operatorname{Re}s\le-\tfrac34$ (see Section 4).

### 3.2 Growth bound for $g$

**Lemma 3.1.** *There is a constant $C>0$ such that for all $\tau\in\mathbb H$*
\[
 |g(\tau)|\le C(\operatorname{Im}\tau)^{-3/4}.
\tag{3.5}
\]
*Moreover, for every $j\ge0$ there is $C_j$ with
$|g^{(j)}(\tau)|\le C_j(\operatorname{Im}\tau)^{-3/4-j}$.*

*Proof.* Since $g$ is a cusp form of weight $3/2$ on a finite-index subgroup,
it is bounded on a fundamental domain $\mathcal F$. For $\tau\in\mathbb H$
choose $\gamma\in\Gamma_\chi$ with $\gamma\tau\in\mathcal F$. By (1.4),
\[
 g(\tau)=\chi_{\rm Sh}(\gamma)^{-1}(c\tau+d)^{-3/2}g(\gamma\tau),
 \qquad
 |c\tau+d|^2=\frac{\operatorname{Im}\tau}{\operatorname{Im}\gamma\tau}
 \ge \frac{\operatorname{Im}\tau}{C_0}.
\]
Thus $|g(\tau)|\le C(\operatorname{Im}\tau)^{-3/4}$. The derivative bounds
follow by Cauchy's estimates on disks of radius $\operatorname{Im}\tau/2$.
$\square$

### 3.3 Continuity and regularity of the period

**Proposition 3.2 (first integral).** *Fix $\gamma$ with $c>0$ and a compact
real interval $I$ on which $A(x):=cx+d$ is bounded away from $0$. Let
$I_1(x)$ denote the first integral in (3.4). If
$\operatorname{Re}s>m-\tfrac34$ with $m\in\mathbb Z_{\ge0}$, then
$I_1\in C^m(I)$. In particular $I_1$ is continuous on $I$ for
$\operatorname{Re}s>-\tfrac34$.*

*Proof.* By Lemma 3.1, for every $j\ge0$ and all $x\in I$, $u>0$,
\[
 |g^{(j)}(x+iu)|\le C_j u^{-3/4-j}.
\]
The factor
\[
 B(x,u):=\left(\frac{cx+d}{c(x+iu)+d}\right)^s-1
\]
satisfies, uniformly for $x\in I$ and $u>0$,
\[
 \left|\partial_x^a B(x,u)\right|\le C_a\min(1,u)
 \qquad(a=0,1,2,\ldots),
\]
because $B(x,u)=-s\,icu/A(x)+O(u^2)$ for small $u$ and $B$ is bounded for
large $u$, while all $x$-derivatives keep the factor $u$. Moreover
$|(iu)^{\beta-1}|=u^{\operatorname{Re}\beta-1}$ and $g(x+iu)$ decays
exponentially as $u\to\infty$. After $m$ differentiations under the integral,
every term is bounded by
\[
 C\,u^{\operatorname{Re}\beta-1}\,\min(1,u)\,u^{-3/4-m}
 \le C' u^{\operatorname{Re}\beta-3/4-m}
\]
near $0$. This is integrable when
$\operatorname{Re}\beta-3/4-m>-1$, i.e.
$\operatorname{Re}s>m-\tfrac34$. Uniform domination on $I$ gives continuity
of all derivatives up to order $m$. $\square$

For $\operatorname{Re}s>-\tfrac12$ (so that the termwise integral below is
absolutely convergent) one also has the following Fourier refinement. For
$x\in I$ and $u>0$,
\[
 g(x+iu)=2\sum_{n\ge1}n\chi(n)e^{2\pi i n^2x}e^{-2\pi n^2u}.
\]
Inserting in (3.2) and integrating termwise gives
\[
 I_1(x)=\sum_{n\in\mathbb Z}J_n(x)e^{2\pi i n^2x},
\tag{3.6}
\]
with (for $n\ge1$; the oddness of $\chi$ gives the same formula for $n<0$)
\[
 J_n(x)=2n\chi(n)i\int_0^\infty u^{\beta-1}e^{-2\pi n^2u}
 \left[\left(\frac{A(x)}{A(x)+icu}\right)^s-1\right]du.
\tag{3.7}
\]
For $x\in I$, $|A(x)|\asymp1$, the bracket is bounded by
$C\min(1,u)$ and vanishes to first order at $u=0$. Scaling
$v=2\pi n^2u$ gives
\[
 |J_n(x)|\le C_0\, n^{1-2\operatorname{Re}\beta-2}
 =C_0\, n^{-2\operatorname{Re}s-2}.
\tag{3.8}
\]
The same estimate holds for every $x$-derivative of $J_n$ (the derivatives
act on $A(x)$ and its rational functions, never producing powers of $n$).
Hence the series (3.6) and its termwise $x$-derivatives of order $\le m$
converge absolutely and uniformly on $I$ whenever
$2\operatorname{Re}s+2-2m>1$, i.e. $\operatorname{Re}s>m-\tfrac12$. This
also justifies the termwise integration.

In fact the leading asymptotic of $J_n$ as $n\to\infty$ is
\[
 J_n(x)=\frac{2sc}{A(x)}\,\chi(n)\,
 \Gamma(\beta+1)(2\pi)^{-(\beta+1)}n^{-2s-2}
 \bigl(1+O(n^{-2})\bigr),
\tag{3.9}
\]
obtained by expanding the bracket as $-s\,icu/A(x)+O(u^2)$ and integrating
(the factor $e^{2\pi in^2x}$ has been factored out in (3.6)). The modulus of
the coefficients is therefore $\asymp n^{-2\operatorname{Re}s-2}$ for generic
$x$; this is the exact sense in which the period has only finite smoothness
for finite $s$ and is not real-analytic for $s\ne0$ (the frequencies $n^2$
are lacunary; at $s=0$ the whole integral $I_1$ vanishes). We state only the
proved $C^m$ conclusion; the asymptotic (3.9) is verified numerically in
`verify.py`.

**Proposition 3.3 (second integral).** *The second integral in (3.4), call it
$I_2(x)$, extends to a real-analytic function of $x$ on
$\mathbb R\setminus\{-d/c\}$.*

*Proof.* Choose a fixed piecewise smooth path $\mathcal C$ in $\mathbb H$
from $i\infty$ to $\gamma^{-1}\infty$. On compact subsets of
$\mathbb R\setminus\{-d/c\}$, the kernel
$(z-x)^{\beta-1}(cz+d)^{-s}$ is smooth in $x$, and $g(z)$ decays
exponentially at both ends of $\mathcal C$; differentiation under the
integral gives convergence of all $x$-derivatives. $\square$

Combining Propositions 3.2 and 3.3 with (3.4) gives the continuity statement
for $\operatorname{Re}s>-\tfrac12$. To cover the larger range
$-\tfrac34<\operatorname{Re}s\le-\tfrac12$ as well, we use the entire
continuation of (3.4) at rational points established in Section 3.1:
the right-hand side of (3.4) is well-defined and continuous in the real
variable $x$ for every $\operatorname{Re}s>-\tfrac34$ by Propositions 3.2
and 3.3, and on the dense set $\mathbb Q\setminus\{-d/c\}$ it equals
$r_\gamma(x;s)$. Hence it is the unique continuous extension of
$r_\gamma(\cdot;s)$ from the rationals to $\mathbb R\setminus\{-d/c\}$.

**Theorem 3.4 (fractional quantum modularity).** *Let $\chi$ be primitive odd
modulo $f$, let $\Gamma_\chi$ be as in Lemma 1.1, and let
$\kappa=\tfrac12-2s$. Assume $\operatorname{Re}s>-\tfrac34$. For every
$\gamma=(a\,b;c\,d)\in\Gamma_\chi$ with $c>0$ (or $c=0,d=1$); for $c<0$
use the opposite branch of $(c\tau+d)^\alpha$, which only changes the
multiplier by a root of unity and does not change the period formula (3.4):*
1. *For every $x=h/k\in\mathbb Q$ with $cx+d\ne0$, the defect (0.1) exists
   and is given by the convergent integral (3.4).*
2. *$x\mapsto r_\gamma(x;s)$ extends continuously to
   $\mathbb R\setminus\{-d/c\}$, and belongs to $C^m$ whenever
   $\operatorname{Re}s>m-\tfrac34$ ($m\ge0$).*
3. *For $s=0$ it is real-analytic on $\mathbb R\setminus\{-d/c\}$.*
4. *For $\gamma=T$ (and any cusp stabilizer in $\Gamma_\chi$),
   $r_T(x;s)=0$; hence $r$ is a parabolic cocycle.*

*Moreover* the following cocycle identity holds for $\gamma,\delta\in\Gamma_\chi$
wherever the branches are defined:
\[
 r_{\gamma\delta}(x;s)
 =r_\gamma(x;s)
 +\overline{\chi_{\rm Sh}(\gamma)}(cx+d)^{-\kappa}
  r_\delta(\gamma x;s).
\tag{3.10}
\]

*Proof.* Parts 1–3 were proved above. The identity (3.10) is the standard
coboundary calculation from the definition (0.1):
\[
 Z(x)-\mu(\gamma\delta)j(\gamma\delta,x)^{-\kappa}Z(\gamma\delta x)
 =\big[Z(x)-\mu(\gamma)j(\gamma,x)^{-\kappa}Z(\gamma x)\big]
 +\mu(\gamma)j(\gamma,x)^{-\kappa}
 \big[Z(\gamma x)-\mu(\delta)j(\delta,\gamma x)^{-\kappa}Z(\delta\gamma x)\big],
\]
with $\mu=\overline{\chi_{\rm Sh}}$ and
$j(\gamma,x)=cx+d$, using
$j(\gamma\delta,x)=j(\gamma,\delta x)j(\delta,x)$ and
$\mu(\gamma\delta)=\mu(\gamma)\mu(\delta)$. For $T$, $j(T,x)=1$ and
$Z_{\chi,x+n}(s)=Z_{\chi,x}(s)$ by periodicity (or (3.4), where the bracket
vanishes and the path from $i\infty$ to $\gamma^{-1}i\infty=i\infty$ is
closed). $\square$

**Remark 3.5 (parabolicity).** Since $r_T=0$ (and similarly for every
parabolic element fixing a cusp of $\Gamma_\chi$: at $x$ fixed by
$\gamma$, the slash factor is $1$ and $Z_{\chi,\gamma x}=Z_{\chi,x}$), the
cocycle (3.10) is a parabolic $1$-cocycle. This is the standard Eichler
condition; we do not need any non-coboundary assertion below.

**Example ($\chi_4$).** For $\chi=\chi_4$, $f=4$, the group
$\Gamma_1(64)$ has trivial multiplier for $g_{\chi_4}$ and contains
$M=\begin{pmatrix}1&1\\64&65\end{pmatrix}$. For this matrix,
$\gamma x=(x+1)/(64x+65)$ and $\kappa=\tfrac12-2s$, so Theorem 3.4 gives
\[
 Z_{\chi_4,h/k}(s)-(64h/k+65)^{-\kappa}
 Z_{\chi_4,(h+k)/(64h+65k)}(s)
\]
as the explicit integral (3.4) with $c=64,d=65$; `verify.py` checks this
identity at the cusp $x=-65/64$ for eight values of $s$ to $10^{-12}$ or
better. This is also the numerical setting of Section 4.3.

### 3.4 Vector-valued full $SL_2(\mathbb Z)$ cocycle

The scalar subgroup $\Gamma_\chi$ has finite index in $SL_2(\mathbb Z)$. Let
$\alpha_1,\ldots,\alpha_r$ be coset representatives. The right translates
$g_{\chi,j}(\tau):=(g_\chi|_{3/2}\alpha_j)(\tau)$ span a finite-dimensional
space of unary theta series (additive twists), stable under $SL_2(\mathbb Z)$;
hence there is a finite-dimensional representation $\rho$ such that the column
vector $\mathbf G(\tau)=(g_{\chi,1}(\tau),\ldots,g_{\chi,r}(\tau))^T$
satisfies
\[
 \mathbf G(\gamma\tau)=\rho(\gamma)(c\tau+d)^{3/2}\mathbf G(\tau),
 \qquad \gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in SL_2(\mathbb Z).
\tag{3.11}
\]
Applying the fractional integral (2.2) componentwise (order $\beta=s+\tfrac12$)
gives a vector $\mathbf F_s(\tau)$ of holomorphic functions on $\mathbb H$,
each satisfying the same change-of-variables identity (2.6) with
$\chi_{\rm Sh}$ replaced by $\rho$. Consequently, for
$\operatorname{Re}s>-\tfrac34$, the boundary vector
$\mathbf Z_s(x)=(Z_{\chi,x}^{(j)}(s))$ satisfies
\[
 \mathbf r_\gamma(x;s)
 =\mathbf Z_s(x)-\rho(\gamma)^* (cx+d)^{-\kappa}\mathbf Z_s(\gamma x)
\]
(for the contragredient multiplier; after transposing $\rho$ and using the
convention (3.11) this is the standard Petersson slash action), and
$\mathbf r_\gamma$ extends continuously componentwise to
$\mathbb R\setminus\{-d/c\}$ with the same regularity as in Theorem 3.4.
For the first component $\alpha_1=1$, this is the scalar cocycle above. Thus:
* a scalar cocycle with multiplier exists on the finite-index congruence
  subgroup $\Gamma_\chi$, and
* a vector-valued $SL_2(\mathbb Z)$ cocycle with finite-dimensional multiplier
  representation $\rho$ always exists for $\operatorname{Re}s>-\tfrac34$.

For $\chi=\chi_4$, the subgroup $\Gamma_1(64)$ already has trivial multiplier
and $\rho$ is the permutation representation on the theta components; the
matrix $M=(1\,1;64\,65)$ used in the numerical checks lies in
$\Gamma_1(64)$.

### 3.5 Comparison with the archived $s=0$ theory

At $s=0$, (3.4) reduces to
\[
 r_\gamma(x;0)=-C_{1/2}i^{-1/2}
 \int_{i\infty}^{\gamma^{-1}i\infty}
 g(z)(z-x)^{-1/2}\,dz,\qquad C_{1/2}=2^{-1/2},
\tag{3.12}
\]
which is a real-analytic function of $x$ on $\mathbb R\setminus\{-d/c\}$.
Since $g=2\sum n\chi(n)q^{n^2}$, (3.12) is the half-integral Eichler period
of the weight-$3/2$ theta function; at the special points $q=\pm1$ and
$q=e^{2\pi i/3}$ for $\chi_4$ it reproduces the archived values
(Theorem 3.1 and §6 of the m1 archive). For $\chi$ with two-point support
this is the Goswami--Osburn theorem [GO21]; our proof, using only modularity
of the unary theta $g$, removes their support restriction.

### 3.6 The case $s=-m-\frac12$

For $m\ge0$, put $s=-m-\tfrac12$. Then $-2s=2m+1$, and
\[
 F_{-m-1/2}(\tau)=\sum_{n\ge1}\chi(n)n^{2m+1}e^{2\pi i n^2\tau}.
\]
This is a boundary-type derivative of the theta form; however, its values at
all rationals vanish for a simple Bernoulli reason.

**Proposition 3.6.** *For every $m\ge0$ and every rational $x=h/k$,*
\[
 Z_{\chi,x}\!\left(-m-\frac12\right)=0.
\tag{3.13}
\]
*Consequently, at these points $Z_{\chi,x}(s)\equiv0$ on $\mathbb Q$, and the
transformation law is the trivial identity $0=0$ for any multiplier and any
weight.*

*Proof.* From (1.1) with $2s=-(2m+1)$ and the Bernoulli formula
$\zeta(-(2m+1),a)=-B_{2m+2}(a)/(2m+2)$,
\[
 Z_{\chi,x}\!\left(-m-\frac12\right)
 =-\frac{M^{2m+1}}{2m+2}\sum_{j=1}^{M}a_j(x)B_{2m+2}\!\left(\frac jM\right).
\]
As in the archived Proposition 2.1, $a_{M-j}=-a_j$ for $1\le j<M$, the
fixed points $j=M$ and (if $M$ even) $j=M/2$ have $a=0$, and
$B_{2m+2}(1-y)=B_{2m+2}(y)$. Pairing $j$ with $M-j$ cancels every term.
$\square$

For $m=0$ this also says that the unary theta boundary values vanish at every
rational; for $m\ge1$ it shows that the negative half-integer points are
trivial and explains why the numerical defect vanishes there (we checked
$s=-\tfrac12,-\tfrac32,-\tfrac52$ in `verify.py`).

---

## 4. Outside the range $\operatorname{Re}s>-\tfrac34$, and obstructions

### 4.1 The threshold of the boundary-integral argument

For $\operatorname{Re}\beta\le0$, the fractional integral (2.2) diverges at
$u=0$ for fixed $\tau\in\mathbb H$ because $g(\tau+iu)\to g(\tau)\ne0$.
Thus the interior integral representation holds only for
$\operatorname{Re}s>-\tfrac12$. At the real boundary, however, the modular
bound $|g(x+iu)|\le C u^{-3/4}$ still makes the boundary integral (3.4)
convergent and continuous for $\operatorname{Re}\beta>-\tfrac14$, i.e. for
$\operatorname{Re}s>-\tfrac34$, which gives the improved Theorem 3.4. The
bound is sharp for a generic (badly approximable) irrational $x$; below
$-\tfrac34$ this absolute boundary-integral argument breaks down. (A finer
oscillatory analysis could conceivably extend the range slightly; we do not
attempt it here.)

### 4.2 What happens at the boundary and at half-integers

At $s=-\tfrac12$, $\beta=0$: (2.2) is not an integral, but
$F_{-1/2}(\tau)=\frac12 g(\tau)$ is a genuine modular form of weight $3/2$.
Its boundary values at rationals are $Z_{\chi,x}(-\tfrac12)=0$ by
Proposition 3.6; the modular transformation law of $g$ is consistent with
(0.1) and gives $r\equiv0$. At $s=-m-\tfrac12$ the same vanishing holds.
At negative **integers** $s=-1,-2,\dots$, the Bernoulli values are generally
nonzero (for $\chi_4$, $Z_{\chi,1}(-1)=\beta(-2)=-\tfrac12$, $Z_{\chi,1}(-2)=
\beta(-4)=\tfrac52$ from the archive), and the natural-weight defect is
observed numerically to diverge; see Section 4.3.

### 4.3 Numerical evidence for failure below the threshold (not a theorem)

For $\chi_4$ and the matrix $M=(1\,1;64\,65)\in\Gamma_1(64)$, with
$\kappa=\tfrac12-2s$, define
\[
 r_M(h/k;s)=Z_{\chi_4,h/k}(s)-(64h/k+65)^{-\kappa}
 Z_{\chi_4,(h+k)/(64h+65k)}(s).
\]
Along convergents $h/k\to 1/3$, the values at $s=0,\tfrac14,\tfrac34,-\tfrac14,
-\tfrac4{10}$ stabilize (within the truncation error and quadrature checks),
in agreement with Theorem 3.4. At $s=-1$ and $s=-2$ they grow without bound:

| $k$ | $r_M(1/3;-1)$ | $|r_M(1/3;-2)|$ |
|---:|---:|---:|
| $3$ | $-0.0521-0.0584i$ | $2.9$ |
| $100$ | $0.0364-0.2535i$ | $5.9\times10^2$ |
| $1000$ | $-0.3811-0.0589i$ | $3.1\times10^4$ |
| $10000$ | $-0.7895+0.6790i$ | $9.8\times10^6$ |

(The values are computed in `verify.py` from the Hurwitz formula; the $s=-1$
magnitudes grow slowly, $\sim k^{0.3}$, while $s=-2$ grows like $k^{1.5}$.)
We do **not** claim a general no-go theorem for all
$\operatorname{Re}s\le-\tfrac34$; the table is evidence and a guide to the
exact range of the integral construction. At the half-integers the law is
trivial by Proposition 3.6.

### 4.4 Regularity of the period for general $s$

The asymptotic (3.9) shows that for $s\ne0$ the period contains the lacunary
quadratic Fourier series
\[
 \sum_{n\ge1}\frac{2sc}{A(x)}\chi(n)\Gamma(\beta+1)(2\pi)^{-(\beta+1)}
 n^{-2s-2}e^{2\pi i n^2x}.
\]
For $\operatorname{Re}s>-\tfrac12$ it is continuous by (3.8); the extension
to $\operatorname{Re}s>-\tfrac34$ follows from Proposition 3.2. For
$\operatorname{Re}s>0$ the coefficient of the $n$-th term is
$\asymp n^{-2\operatorname{Re}s-2}$; if $s$ is not an integer, this is not
exponentially small, so the standard Fourier criterion for real-analyticity
fails. The exact smoothness statement we prove is the $C^m$ threshold of
Theorem 3.4: $r_\gamma\in C^m$ whenever $\operatorname{Re}s>m-\tfrac34$.
The case $s=0$ is exceptional because (3.9) has the factor $s$ and the whole
lacunary series disappears; then (3.12) is real-analytic.

---

## 5. Verification and proof status

### 5.1 What `verify.py` checks

`verify.py` is deterministic, uses `mpmath` at fixed precision (25 decimal
digits), and verifies:

1. periodicity and the exact cancellation of the pole at $s=\tfrac12$ for
   $\chi_4$ at several roots;
2. modularity of $g_{\chi_4}$ under $M=(1\,1;64\,65)\in\Gamma_1(64)$ at an
   interior point to $<10^{-20}$;
3. the exact period formula (3.4) against the Hurwitz value (1.1) at the cusp
   $x=-65/64$ for $s=0,\tfrac14,\tfrac12,\tfrac34,-\tfrac4{10},-\tfrac{49}{100},
   -\tfrac35,-\tfrac7{10}$,
   with $\gamma=(1\,2;64\,129)\in\Gamma_1(64)$;
4. Proposition 3.6 ($Z(-m-\tfrac12)=0$) for several rationals and $m=0,1,2$;
5. the Fourier coefficient asymptotic (3.9) for $n=41$ and several $s$;
6. the values of the archived theorem at $q=\pm1$ and at $q=e^{2\pi i/3}$,
   and the exact negative-integer values of the Dirichlet beta function;
7. the numerical table of Section 4.3 (negative integers).

The output ends with `ALL CHECKS PASSED`.

### 5.2 Proof status

* **Proved unconditionally** (assuming the classical Shimura transformation
  Lemma 1.1 and the archived radial-limit formula (1.2) of the first volume):
  Lemma 2.1, Lemma 2.2, Theorem 3.4 (including the exact period integral
  (3.4), continuity, the $C^m$ threshold, the cocycle identity (3.10), and the
  $s=0$ real-analytic statement), the vector-valued extension (3.11), and
  Proposition 3.6.
* **Imported classical facts** are listed explicitly in `sources.md`:
  Shimura's unary theta transformation, the Hurwitz zeta Laurent expansion and
  Bernoulli formula, and the archived m1 radial limit theorem. No other
  unproved analytic number theory is used.
* **Not proved / explicitly left open:** a no-go theorem for all
  $\operatorname{Re}s\le-\tfrac34$ outside the trivial negative
  half-integers; a proof that the period is not real-analytic for every
  $s\notin\{0\}\cup\{-m-\tfrac12\}$ (we prove only the $C^m$ threshold and
  record the polynomial lacunary coefficients); and the analogous cocycle
  question for the Weyl--Lambert expansions of m6, which is not addressed
  here. The numerical table in Section 4.3 is empirical evidence only.
