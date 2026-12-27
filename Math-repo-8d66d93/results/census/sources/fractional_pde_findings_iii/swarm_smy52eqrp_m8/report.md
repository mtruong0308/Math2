# Exact fractional heat trace on a flat two-torus for general order $s\in(0,1)$

**Member** `m8`, swarm `smy52eqrp`, direction `d1` (target **P5**).
**Files of this directory.** `report.md` (this file, complete proofs), `sources.md`
(separated archived and classical inputs), `verify.py` (deterministic verification),
`verify_output.txt` (saved output ending with `ALL CHECKS PASSED`).

**Scope.** This report treats the spectral fractional Laplacian
$B_s:=(-\Delta_\tau)^s=A_\tau^{2s}$ of arbitrary order $s\in(0,1)$ on the flat
two-torus $T_\tau=\mathbb C/(\mathbb Z+\tau\mathbb Z)$ of the archived Part V
(`.ultramath/smy4zvbn2/m8/report.md`).  The archived report derived the exact
closed form of the heat trace only at $s=\tfrac12$; its "Not claimed / open here"
list explicitly leaves the general order $s\neq\tfrac12$ open.  Here we derive,
for every $s\in(0,1)$:

1. an **exact all-$a$ Poisson lattice representation** of the heat trace
   $K_s(a;\tau)=\operatorname{Tr}'e^{-aB_s}$ in terms of an explicit radial
   Fourier integral $\Phi_s$ (Theorem 1), which reduces to the archived formula
   at $s=\tfrac12$;
2. an **exact Mellin--Barnes integral representation** (Theorem 2);
3. the **complete small-$a$ asymptotic expansion**, with every coefficient
   explicitly given by a convergent lattice sum, its exact vanishing criterion,
   the resulting rational/irrational power-support dichotomy, and a rigorous
   remainder $O(a^{N+1/2})$; in particular no logarithmic terms occur
   (Theorem 3);
4. the **exact modular/time-rescaling law**
   $K_s(a;\gamma\tau)=K_s(a|c\tau+d|^{2s};\tau)$ and the large-$a$ spectral-gap
   asymptotic (Theorem 4).

No literature-priority claim is made.  All archived statements are used only as
listed black boxes; everything else is proved below.

---

## 0. Setting and archived inputs

Let $\tau=\sigma+i\rho\in\mathbb H$ ($\rho>0$), $\Lambda_\tau=\mathbb Z+\tau\mathbb Z$,
and $T_\tau=\mathbb C/\Lambda_\tau$ with area $\rho$.  The eigenvalues of
$-\Delta_\tau$ and of $A_\tau=(-\Delta_\tau)^{1/2}$ are (archived Lemma 0.1)
$$
-\Delta_\tau:\ \lambda_{m,n}=\mu_{m,n}^{2},\qquad
A_\tau:\ \mu_{m,n}=\frac{2\pi|m+n\tau|}{\rho},
\qquad (m,n)\in\mathbb Z^2\setminus\{(0,0)\}.
\tag{0.1}
$$
Hence the order-$s$ operator $B_s:=(-\Delta_\tau)^s=A_\tau^{2s}$ has eigenvalues
$\lambda_{m,n}^{s}=\mu_{m,n}^{2s}$.  We write
$$
K_s(a;\tau):=\sum_{(m,n)\in\mathbb Z^2\setminus\{(0,0)\}}
   e^{-a\mu_{m,n}^{2s}},\qquad a>0,\quad 0<s<1,
\tag{0.2}
$$
for the trace over the non-constant modes (the constant mode has eigenvalue $0$
and contributes $1$ to the full trace).  For $s=\tfrac12$ this is the $K(a;\tau)$
of the archived report.

**Archived inputs (black boxes, exact statements in `sources.md`).**

* **A1** (archived Theorem 1).  For $\operatorname{Re}z>2$,
  $$
  \zeta(z;\tau):=\sum_{(m,n)\ne(0,0)}\mu_{m,n}^{-z}
   =\Big(\frac{\rho}{2\pi}\Big)^z Z_\tau(z/2)
   =2(2\pi)^{-z}\zeta_R(z)\rho^{z/2}E(\tau,z/2),
  \qquad
  Z_\tau(w):=\sum_{(m,n)\ne(0,0)}|m+n\tau|^{-2w}.
  \tag{0.3}
  $$
  The function $\zeta(\cdot;\tau)$ continues meromorphically to $\mathbb C$,
  with its only pole at $z=2$, simple, of residue $\rho/(2\pi)$; it satisfies
  $\zeta(0;\tau)=-1$, and has simple zeros at $z=-2k$ for every integer $k\ge1$.
  It obeys the functional equation
  $$
  \zeta(z;\tau)=2^{\,2-2z}\pi^{\,1-z}\rho^{\,z-1}
   \frac{\Gamma(1-z/2)}{\Gamma(z/2)}\,\zeta(2-z;\tau).
  \tag{0.4}
  $$
  Its continuation is given explicitly by archived (1.5):
  $$
  \Gamma(w)Z_\tau(w)=-\frac{t_0^{w}}{w(1-w)}+I(w)
     +\pi^{2w-1}\rho^{1-2w}I(1-w),\qquad
  t_0=\frac{\pi}{\rho},\quad
  I(w)=\int_{t_0}^{\infty}t^{w-1}\big(\Theta_\tau(t)-1\big)\,dt,
  \tag{0.5}
  $$
  where $I$ is entire.
* **A2** (archived Theorem 2 proof, eq. (2.4)).  For
  $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)$,
  $Z_{\gamma\tau}(w)=|c\tau+d|^{2w}Z_\tau(w)$; and
  $\rho(\gamma\tau)=\rho|c\tau+d|^{-2}$.
* **A3** (archived Theorem 5, $s=\tfrac12$ only; used solely as a consistency
  check, never as an input to the general-$s$ proofs).  At $s=\tfrac12$,
  $$
  K_{1/2}(a;\tau)+1=\frac{\rho}{2\pi a^2}
   \sum_{(m,n)\in\mathbb Z^2}\Big(1+\frac{|m+n\tau|^2}{a^2}\Big)^{-3/2}.
  \tag{0.6}
  $$
* **A4** (archived proof of Theorem 5(3), corrected boundary wording).  For
  $\tau$ in the standard fundamental domain ($|\sigma|\le\frac12$, $|\tau|\ge1$),
  $|m+n\tau|^2\ge1$; if additionally $|\tau|>1$ then equality holds iff
  $(m,n)=\pm(1,0)$ (on the boundary $|\tau|=1$ there can be additional shortest
  vectors, e.g. $\pm(0,1)$, so we state the gap result for $|\tau|>1$).

**Imported classical facts** are listed with references in `sources.md`:
Poisson summation on a lattice; Mellin inversion and Stirling asymptotics of
$\Gamma$; the $\mathbb R^2$ Fourier transform of the homogeneous distribution
$|x|^\beta$; Fourier decay of compactly supported $C^M$ functions; the reflection
formula for $\Gamma$; and (for the $s=\tfrac12$ consistency check only) the
elementary two-dimensional Fourier transform of $e^{-a|x|}$.

---

## 1. Exact all-$a$ Poisson representation for general $s$

For $s\in(0,1)$ and $a>0$, define for $r\ge0$
$$
\Phi_s(a;r):=\int_{\mathbb R^2}e^{-a|\eta|^{2s}}
   e^{-i r\eta_1}\,d\eta
 =2\pi\int_0^\infty e^{-a t^{2s}}J_0(rt)\,t\,dt .
\tag{1.1}
$$
The second form uses polar coordinates; the integral converges absolutely for
every $r\ge0$ because $0<2s<2$ and $J_0$ is bounded.

### Lemma 1.1 (tail bound and leading tail of $\Phi_s$)

Let $\alpha:=2s\in(0,2)$.  Then $\Phi_s(a;\cdot)$ is continuous and bounded on
$[0,\infty)$, and there is a constant $C_{a,s}$ such that
$$
|\Phi_s(a;r)|\le C_{a,s}\,r^{-2-\alpha}\qquad(r\ge1).
\tag{1.2}
$$
Moreover,
$$
\lim_{r\to\infty}r^{2+2s}\Phi_s(a;r)
 =a\,\frac{2^{\,2+2s}\pi\,\Gamma(1+s)}{|\Gamma(-s)|}
 =:a\,C_s^{*} >0 .
\tag{1.3}
$$

#### Proof

Set $g(\eta)=e^{-a|\eta|^\alpha}$.  Fix integers $M>2+\alpha$ and $K\ge1$ with
$\alpha(K+1)>M$, and choose a radial $\chi\in C_c^\infty(\mathbb R^2)$ equal to
$1$ in a neighbourhood of $0$.  Write
$$
g(\eta)=\sum_{k=0}^{K}\frac{(-a)^k}{k!}\,\chi(\eta)|\eta|^{\alpha k}+h(\eta).
\tag{1.4}
$$
Because $\chi\equiv1$ near $0$, Taylor expansion of $e^z$ gives
$h(\eta)=O(|\eta|^{\alpha(K+1)})$ as $\eta\to0$, so $h\in C^M(\mathbb R^2)$
in view of $\alpha(K+1)>M$; at infinity $h$ and its derivatives up to order $M$
decay rapidly because $g$ does.  Hence integration by parts $M$ times gives
$|\widehat h(\lambda)|\le C(1+|\lambda|)^{-M}$.

For each $k\ge1$ put $\beta=\alpha k$.  Because $\chi$ is smooth and equals $1$
near $0$, the only singularity of the compactly supported function
$\chi(\eta)|\eta|^{\beta}$ is the homogeneous one at $\eta=0$; the standard
localized Fourier asymptotics (classical fact C3 in `sources.md`, a direct
consequence of the homogeneous-distribution formula by convolution with
$\widehat\chi$, or by integration by parts away from $0$) give, for every
$M$,
$$
\mathcal F\big(\chi|\cdot|^{\beta}\big)(\lambda)
 =\frac{2^{\,2+\beta}\pi\,\Gamma(1+\beta/2)}{\Gamma(-\beta/2)}
   \,|\lambda|^{-2-\beta}+O\big((1+|\lambda|)^{-M}\big),
 \qquad \lambda\ne0,
\tag{1.5}
$$
when $\beta\notin2\mathbb Z_{\ge0}$; when $\beta\in2\mathbb Z_{\ge0}$,
$\chi|\eta|^{\beta}\in C_c^\infty$ and its Fourier transform is
$O((1+|\lambda|)^{-M})$.  For $k=0$, $\chi\in C_c^\infty$ contributes a
Schwartz function.  Consequently, for $r=|\lambda|\ge1$, every $k\ge1$ term
is $O(r^{-2-\alpha k})$, and the $k=0$ term and $\widehat h$ are
$O(r^{-M})$.  Since $M>2+\alpha$, (1.2) follows.  Continuity and boundedness on
all of $[0,\infty)$ are immediate from dominated convergence.

For the leading tail, multiply (1.4) by $r^{2+\alpha}$ and let $r\to\infty$.
All terms with $k=0$ or $k\ge2$ tend to $0$ (their decay is at least
$r^{-2-\alpha k}$ or Schwartz; for $k\ge2$, the extra factor gives
$r^{-\alpha(k-1)}\to0$), and $\widehat h$ also tends to $0$ because
$M>2+\alpha$.  Only $k=1$ survives, with coefficient $(-a)$ times (1.5) at
$\beta=\alpha$:
$$
\lim_{r\to\infty}r^{2+\alpha}\Phi_s(a;r)
 =-a\,\frac{2^{\,2+\alpha}\pi\,\Gamma(1+\alpha/2)}{\Gamma(-\alpha/2)}.
$$
Since $\Gamma(-\alpha/2)<0$ for $0<\alpha<2$, this equals
$a\,2^{2+\alpha}\pi\Gamma(1+\alpha/2)/|\Gamma(-\alpha/2)|$, which is (1.3)
with $\alpha=2s$. $\square$

### Theorem 1 (exact Poisson lattice representation)

For every $s\in(0,1)$, $\tau\in\mathbb H$ and $a>0$,
$$
\boxed{\;
K_s(a;\tau)+1
 =\frac{\rho}{4\pi^2}\sum_{(m,n)\in\mathbb Z^2}
   \Phi_s\big(a;|m+n\tau|\big).
\;}
\tag{1.6}
$$
The series converges absolutely.  The $(m,n)=(0,0)$ term is explicit:
$$
\Phi_s(a;0)=\int_{\mathbb R^2}e^{-a|\eta|^{2s}}d\eta
 =\frac{\pi\,\Gamma(1/s)}{s}\,a^{-1/s}.
\tag{1.7}
$$
In particular,
$$
K_s(a;\tau)
 =-\!1+\frac{\rho\,\Gamma(1/s)}{4\pi s}\,a^{-1/s}
 +\frac{\rho}{4\pi^2}\sum_{(m,n)\ne(0,0)}
   \Phi_s\big(a;|m+n\tau|\big).
\tag{1.8}
$$

#### Proof

Put $f(\xi):=e^{-a(2\pi|\xi|)^{2s}}$.  Then $f\in C_b(\mathbb R^2)\cap L^1$,
and after the substitution $\eta=2\pi\xi$,
$$
\widehat f(\lambda):=\int_{\mathbb R^2}f(\xi)e^{-2\pi i\,\xi\cdot\lambda}\,d\xi
 =\frac{1}{4\pi^2}\int_{\mathbb R^2}e^{-a|\eta|^{2s}}
   e^{-i\eta\cdot\lambda}\,d\eta
 =\frac{1}{4\pi^2}\Phi_s(a;|\lambda|).
\tag{1.9}
$$
By Lemma 1.1, $\widehat f\in L^1(\mathbb R^2)$ because
$\int_1^\infty r^{-2-2s}\,r\,dr<\infty$ for $s>0$.  Poisson summation
(`sources.md` C1) on the dual pair $\Lambda_\tau^*,\Lambda_\tau$, with
$|\Lambda_\tau^*|=1/\rho$, gives
$$
\sum_{\xi\in\Lambda_\tau^*}f(\xi)
 =\rho\sum_{\lambda\in\Lambda_\tau}\widehat f(\lambda).
\tag{1.10}
$$
The left side is $\sum_{\xi\in\Lambda_\tau^*}e^{-a(2\pi|\xi|)^{2s}}$, which by
archived Lemma 0.1 equals $K_s(a;\tau)+1$ (the zero character contributes $1$).
The right side is (1.6) by (1.9).  Absolute convergence follows from (1.2) and
the convergence of $\sum_{\lambda\in\Lambda_\tau}(1+|\lambda|)^{-2-2s}$.
Finally (1.7) follows by polar coordinates and $u=at^{2s}$:
$2\pi\int_0^\infty e^{-at^{2s}}t\,dt
 =\pi\int_0^\infty e^{-au^s}du
 =\pi s^{-1}a^{-1/s}\Gamma(1/s)$. $\square$

**Consistency with the archived $s=\tfrac12$ formula.**  At $s=\tfrac12$,
$2s=1$ and the classical two-dimensional Fourier transform gives
$\Phi_{1/2}(a;r)=2\pi a(a^2+r^2)^{-3/2}$.  Inserting this into (1.6) yields
exactly archived (0.6): the identity (1.6) is the general-order Poisson
representation of which the archived formula is the elementary special case.
We do not re-prove or re-claim the archived $s=\tfrac12$ statement; this check is
made to fix normalisations.

---

## 2. Exact Mellin--Barnes representation

### Lemma 2.1 (vertical growth of the archived zeta function)

Let $0<s<1$.  On every vertical strip $A\le\operatorname{Re}z\le B$ there exist
constants $C,M>0$ such that
$$
\big|\Gamma(z)\,\zeta(2sz;\tau)\big|
 \le C\,(1+|\operatorname{Im}z|)^{M}
   e^{-\frac{\pi}{2}(1-s)|\operatorname{Im}z|}.
\tag{2.1}
$$
In particular the integrand decays exponentially along vertical lines and all
vertical-line integrals below converge absolutely.

#### Proof

Let $w$ range in the strip $A'\le\operatorname{Re}w\le B'$ (we shall take
$w=sz$).  Since $\Theta_\tau(t)-1=O(e^{-ct})$ for $t\ge t_0$ for some
$c=c(\tau)>0$ (the lattice is discrete and $t_0>0$), the integral defining
$I(w)$ in archived (0.5) is bounded uniformly for $w$ in this vertical strip:
$$
|I(w)|\le \int_{t_0}^\infty t^{\operatorname{Re}w-1}
  |\Theta_\tau(t)-1|\,dt<\infty
\tag{2.2}
$$
(the modulus of $t^{w-1}$ does not depend on $\operatorname{Im}w$).  Hence
archived (0.5) gives $|\Gamma(w)Z_\tau(w)|\le C(1+|\operatorname{Im}w|)^2$,
so
$$
|Z_\tau(w)|\le \frac{C(1+|\operatorname{Im}w|)^2}{|\Gamma(w)|}.
\tag{2.3}
$$
Now take $w=sz$ and use archived (0.3),
$\zeta(2sz;\tau)=(\rho/2\pi)^{2sz}Z_\tau(sz)$, whose prefactor has modulus
bounded on the strip.  By Stirling's formula (classical fact C2), uniformly for
$\operatorname{Re}u$ in a compact set and $|t|\to\infty$,
$$
|\Gamma(\sigma+it)|\asymp |t|^{\sigma-1/2}e^{-\pi|t|/2}.
\tag{2.4}
$$
Applying the lower bound to $u=sz$ gives
$1/|\Gamma(sz)|\le C'(1+|\operatorname{Im}z|)^{M'}e^{\pi s|\operatorname{Im}z|/2}$,
while the upper bound for $\Gamma(z)$ gives
$|\Gamma(z)|\le C''(1+|\operatorname{Im}z|)^{M''}e^{-\pi|\operatorname{Im}z|/2}$.
Multiplying yields (2.1). $\square$

### Theorem 2 (Mellin--Barnes representation)

For every $s\in(0,1)$, $a>0$ and every $c>1/s$,
$$
\boxed{\;
K_s(a;\tau)=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
 \Gamma(z)\,\zeta(2sz;\tau)\,a^{-z}\,dz .
\;}
\tag{2.5}
$$
The integral is absolutely convergent and independent of $c>1/s$.

#### Proof

For $x>0$, Mellin inversion gives
$e^{-x}=\frac{1}{2\pi i}\int_{\operatorname{Re}z=c}\Gamma(z)x^{-z}dz$
(classical fact C2).  Apply this to $x=\lambda_{m,n}^{s}=\mu_{m,n}^{2s}$ and sum
over $(m,n)\ne(0,0)$.  Since $\operatorname{Re}z=c>1/s$, we have
$2sc>2$, so
$$
\sum_{(m,n)\ne(0,0)}\int_{c-i\infty}^{c+i\infty}
 \big|\Gamma(z)\mu_{m,n}^{-2sz}a^{-z}\big|\,|dz|
 \le C(a,c)\sum_{(m,n)\ne(0,0)}\mu_{m,n}^{-2sc}<\infty
\tag{2.6}
$$
(archived convergence for $\operatorname{Re}w>2$).  Fubini therefore justifies
interchanging sum and integral, and
$\sum_{(m,n)\ne0}\mu_{m,n}^{-2sz}=\zeta(2sz;\tau)$ by definition, giving
(2.5).  Independence of $c$ follows from Cauchy's theorem and the decay (2.1).
$\square$

---

## 3. Complete small-$a$ expansion, exact coefficients and arithmetic support

### Theorem 3 (exact coefficient law)

Let $0<s<1$, $\tau\in\mathbb H$, and let $Z_\tau$ be as in (0.3).  For every
integer $N\ge0$, as $a\downarrow0$,
$$
\boxed{\;
K_s(a;\tau)
 =\frac{\rho\,\Gamma(1/s)}{4\pi s}\,a^{-1/s}-1
  +\sum_{n=1}^{N}c_n(s;\tau)\,a^{n}
  +O_{N,s,\tau}\big(a^{N+1/2}\big),
\;}
\tag{3.1}
$$
where
$$
c_n(s;\tau)=\frac{(-1)^n}{n!}\,\zeta(-2sn;\tau)
\tag{3.2}
$$
and, equivalently,
$$
c_n(s;\tau)=
\begin{cases}
0,&\text{if }sn\in\mathbb Z_{\ge1},\\[1mm]
\dfrac{(-1)^{n+1}\,2^{\,2sn}\,\rho\,\Gamma(1+sn)^2\sin(\pi sn)}
       {\pi^2\,n!}\,Z_\tau(1+sn),&\text{if }sn\notin\mathbb Z_{\ge1}.
\end{cases}
\tag{3.3}
$$
Since $Z_\tau(1+sn)>0$ for $sn>0$ (absolutely convergent positive series), the
coefficient satisfies
$$
c_n(s;\tau)\neq0\quad\Longleftrightarrow\quad sn\notin\mathbb Z_{\ge1}.
\tag{3.4}
$$
All poles of the Mellin integrand are simple or removable, so **no logarithmic
terms occur** in (3.1).  The set of exponents in the asymptotic expansion is
exactly
$$
\Big\{-\frac1s,\ 0\Big\}\ \cup\ \big\{\,n\in\mathbb Z_{\ge1}:sn\notin\mathbb Z_{\ge1}\,\big\}.
\tag{3.5}
$$

#### Proof

Start from (2.5), with any $c>1/s$, and shift the contour left to
$\operatorname{Re}z=-N-\tfrac12$.  By Lemma 2.1 all horizontal segments vanish
as $|\operatorname{Im}z|\to\infty$, and the vertical integral on the new line is
bounded by
$$
\frac{1}{2\pi}\int_{-\infty}^{\infty}
 |\Gamma(-N-\tfrac12+it)\,\zeta(2s(-N-\tfrac12+it);\tau)|\,
 a^{N+1/2}\,dt=O(a^{N+1/2}).
\tag{3.6}
$$
All poles of the integrand lie at $z=1/s$ (simple pole of $\zeta(2sz;\tau)$),
at $z=0$ (from $\Gamma$), and at $z=-n$ ($n\ge1$, from $\Gamma$); zeros of
$\zeta(2sz;\tau)$ are not poles.  The residues are:
* at $z=1/s$: by archived A1 the residue of $\zeta(w;\tau)$ at $w=2$ is
  $\rho/(2\pi)$, so the residue of $\zeta(2sz;\tau)$ at $z=1/s$ is
  $\rho/(4\pi s)$.  Multiplying by $\Gamma(1/s)a^{-1/s}$ gives the leading term
  $\rho\Gamma(1/s)a^{-1/s}/(4\pi s)$;
* at $z=0$: $\Gamma(z)\sim1/z$ and $\zeta(0;\tau)=-1$, giving residue $-1$;
* at $z=-n$, $n\ge1$: if $\zeta(2s(-n);\tau)\neq0$ the residue is
  $\frac{(-1)^n}{n!}\zeta(-2sn;\tau)\,a^{n}$ because
  $\Gamma(z)\sim(-1)^n/(n!(z+n))$ and $a^{-z}=a^n$ at $z=-n$.  If
  $\zeta(-2sn;\tau)=0$, the zero of $\zeta$ is simple by A1 (when $sn\in\mathbb
  Z_{\ge1}$), so it cancels the simple pole of $\Gamma$ and the residue is $0$.

This proves (3.1) with (3.2) and also shows there are no double poles, hence no
logarithms.  To obtain (3.3) and (3.4), use the archived functional equation
(0.4) at $z=-2sn$, $n\ge1$:
$$
\zeta(-2sn;\tau)
 =2^{2+4sn}\pi^{1+2sn}\rho^{-2sn-1}
   \frac{\Gamma(1+sn)}{\Gamma(-sn)}\,\zeta(2+2sn;\tau).
\tag{3.7}
$$
By archived (0.3) at real argument $2+2sn$,
$$
\zeta(2+2sn;\tau)=\Big(\frac{\rho}{2\pi}\Big)^{2+2sn}Z_\tau(1+sn).
\tag{3.8}
$$
Using $\Gamma(-sn)\Gamma(1+sn)=\pi/\sin(-\pi sn)=-\pi/\sin(\pi sn)$
(reflection formula, classical fact C5), we have
$1/\Gamma(-sn)=-\Gamma(1+sn)\sin(\pi sn)/\pi$.  Substituting into (3.7) yields
$$
\zeta(-2sn;\tau)
 =-2^{2sn}\rho\,\frac{\Gamma(1+sn)^2\sin(\pi sn)}{\pi^2}\,Z_\tau(1+sn).
\tag{3.9}
$$
Inserting (3.9) into (3.2) gives (3.3).  If $sn=k\in\mathbb Z_{\ge1}$, the
factor $\sin(\pi sn)$ vanishes; this agrees with the archived zero
$\zeta(-2k;\tau)=0$.  If $sn\notin\mathbb Z$, then $\sin(\pi sn)\ne0$,
$\Gamma(1+sn)>0$, $\rho>0$ and $Z_\tau(1+sn)>0$ because $1+sn>1$ makes the
series of positive terms converge absolutely.  Thus $c_n\ne0$ exactly in that
case, proving (3.4) and (3.5). $\square$

### Corollary 3.1 (rational/irrational dichotomy and $s=\tfrac12$)

1. If $s=p/q\in(0,1)$ in lowest terms, then $c_n(s;\tau)=0$ iff $q\mid n$;
   otherwise $c_n(s;\tau)\ne0$.  In particular, for $s=1/m$ the terms with
   $m\mid n$ vanish.
2. If $s$ is irrational, then $c_n(s;\tau)\ne0$ for every $n\ge1$.
3. At $s=\tfrac12$, the even positive powers vanish and the odd ones survive:
   the exponent set is $\{-2,0,1,3,5,\ldots\}$, with constant term $-1$ and
   $c_1(\tfrac12;\tau)=\frac{\rho}{2\pi}Z_\tau(\tfrac32)$, reproducing the
   archived $s=\tfrac12$ expansion (and giving a conceptual proof of its
   exponent set).  Moreover the coefficient formula (3.3) at $s=\tfrac12$,
   $n=1$ coincides with the archived coefficient because
   $2^{1}\rho\Gamma(\tfrac32)^2\sin(\tfrac\pi2)/\pi^2=\rho/(2\pi)$.

#### Proof

For (1), write $s=p/q$ with $\gcd(p,q)=1$.  Then $sn=pn/q\in\mathbb Z$ iff
$q\mid n$; and $sn>0$.  Items (2) and (3) are immediate from (3.4) and (3.3).
$\square$

---

## 4. Modular law and large-$a$ asymptotic

### Theorem 4 (modular/time law, positivity, gap)

Let $0<s<1$, $a>0$, $\tau\in\mathbb H$.

1. For every $\gamma=\begin{pmatrix}a_\gamma&b_\gamma\\c_\gamma&d_\gamma\end{pmatrix}
   \in\mathrm{SL}_2(\mathbb Z)$,
   $$
   \boxed{\;
   K_s(a;\gamma\tau)=K_s\Big(a\,|c_\gamma\tau+d_\gamma|^{2s};\tau\Big).
   \;}
   \tag{4.1}
   $$
   Thus the conformal factor $\lambda=|c_\gamma\tau+d_\gamma|$ rescales the
   fractional time $a$ by $\lambda^{2s}$.
2. $K_s(a;\tau)>0$ for every $a>0$; $a\mapsto K_s(a;\tau)$ is strictly
   decreasing; and $K_s(a;\tau)\to0$ as $a\to\infty$.
3. If $\tau$ lies in the standard fundamental domain ($|\operatorname{Re}\tau|
   \le\frac12$) and $|\tau|>1$, then with
   $\mu_1^{2s}=(2\pi/\rho)^{2s}$,
   $$
   K_s(a;\tau)=2e^{-a(2\pi/\rho)^{2s}}\big(1+O(e^{-\delta a})\big),
   \qquad a\to\infty,
   \tag{4.2}
   $$
   for some $\delta=\delta(\tau,s)>0$.  In particular the first spectral gap
   exponent is $\mu_1^{2s}=(2\pi/\rho)^{2s}$ with multiplicity $2$.

#### Proof

(1) By archived A2 (or directly by the lattice change of variables in the proof
of archived Theorem 2), the multiset $\{\mu_{m,n}(\gamma\tau)\}$ equals
$\{|c_\gamma\tau+d_\gamma|\,\mu_{m',n'}(\tau)\}$ (the permutation of
$\mathbb Z^2\setminus\{0\}$ is the one used there).  Raising to the $2s$-th
power gives $\{\mu(\gamma\tau)^{2s}\}
 =\{|c_\gamma\tau+d_\gamma|^{2s}\mu(\tau)^{2s}\}$, and summing $-a$ times
these eigenvalues yields (4.1).

(2) Every term of (0.2) is strictly positive and strictly decreasing in $a$;
the series converges for every $a>0$ because the number of lattice points with
$\mu_{m,n}\le R$ is $O(R^2)$ and $\mu_{m,n}^{-z}$ is summable for
$\operatorname{Re}z>2$.  For monotonicity, for $0<a_1<a_2$,
$e^{-a_2\mu^{2s}}<e^{-a_1\mu^{2s}}$ for every mode, so summing gives
$K_s(a_2)<K_s(a_1)$ (the sum is finite and nonzero).  For $a\to\infty$, fix
$a_0=1$; for $a\ge1$, $0\le e^{-a\mu^{2s}}\le e^{-\mu^{2s}}$ and
$\sum'e^{-\mu^{2s}}<\infty$ (indeed $\sum'\mu^{-z}<\infty$ for $\operatorname{Re}z>2$
implies convergence of the exponential sum), so dominated convergence and term
limits $e^{-a\mu^{2s}}\to0$ give $K_s(a)\to0$.

(3) By archived A4, for $|\sigma|\le\frac12$ and $|\tau|>1$ one has
$|m+n\tau|^2\ge1$ with equality iff $(m,n)=\pm(1,0)$ (at $|\tau|=1$ additional
shortest vectors may occur, which is why this item assumes $|\tau|>1$).  Hence
$\mu_{m,n}=(2\pi/\rho)|m+n\tau|\ge2\pi/\rho$, with equality exactly for the two
modes $\pm(1,0)$, while all other modes satisfy
$|m+n\tau|^2\ge1+\delta_0$ for some $\delta_0>0$ (in fact the next values are
bounded away from $1$; discreteness of the lattice gives this).  Therefore
$$
K_s(a;\tau)=2e^{-a(2\pi/\rho)^{2s}}
 +\sum_{\text{other modes}}e^{-a\mu^{2s}},
$$
and the remaining sum is $O(e^{-a( (2\pi/\rho)^{2s}+\delta)})$ for some
$\delta>0$ because all other eigenvalues are at least
$((2\pi/\rho)\sqrt{1+\delta_0})^{2s}=(2\pi/\rho)^{2s}(1+\delta_0)^s$.
This proves (4.2). $\square$

---

## 5. What is new, what is imported, and limitations

**New statements proved here (general $s\in(0,1)$).**

1. The exact all-$a$ Poisson lattice representation (1.6) with the explicit
   radial kernel $\Phi_s$ and its rigorous tail bound/leading coefficient
   (Lemma 1.1).  At $s=\tfrac12$ it reduces to the archived formula, but for
   $s\ne\tfrac12$ it is new in this archive.
2. The exact Mellin--Barnes representation (2.5) and its vertical-decay
   justification (Lemma 2.1).
3. The complete small-$a$ coefficient law (Theorem 3): explicit coefficients
   (3.2)/(3.3), exact cancellation criterion (3.4), remainder
   $O(a^{N+1/2})$, absence of logarithms, the rational/irrational dichotomy
   (Corollary 3.1), and the power-support set (3.5).
4. The general-order modular/time law (4.1), positivity/monotonicity and the
   large-$a$ spectral-gap asymptotic (4.2).

**Imported/archived.**  The spectral zeta representation, analytic
continuation (0.5), functional equation, zeros and residue of $\zeta(z;\tau)$,
the lattice scaling law, and the eigenvalue gap bound are archived Part V
inputs (A1--A4).  Poisson summation, Mellin inversion, Stirling bounds, the
Fourier transform (1.5) of $|x|^\beta$, compactly supported Fourier decay and
the Gamma reflection formula are classical facts listed in `sources.md`.
The $s=\tfrac12$ closed form (0.6) is imported from the archive only for the
consistency check and is not reproved as a result of this report.

**Not claimed / open after this report.**

* No higher-dimensional flat tori, genus $\ge2$ surfaces, or twisted/metaplectic
  bundles are treated.
* For general $s\ne\tfrac12$ the kernel $\Phi_s(a;r)$ is left as the
  absolutely convergent Bessel integral (1.1); no elementary evaluation is
  claimed (and none is expected: at $s=\tfrac12$ it collapses to the
  elementary rational kernel of the archive).
* The expansion (3.1) is an asymptotic expansion with rigorous remainder, not
  a convergent Taylor series; indeed the coefficients (3.3) grow with $n$ for
  generic $s,\tau$.
* No claim of literature priority is made.

---

## 6. Numerical verification summary

`verify.py` is deterministic (fixed precision and fixed truncation windows,
no randomness) and its output is saved verbatim in `verify_output.txt`.  It
checks:

| check | statement verified | result |
|---|---|---|
| C1 | tail coefficient of $\Phi_s$ by quadrature, $s=\frac23,\frac34,\frac12$ | ratios approach $1$ as predicted by (1.3) |
| C2 | elementary evaluation $\Phi_{1/2}(a;r)=2\pi a(a^2+r^2)^{-3/2}$ | high precision |
| C3 | coefficient identity (3.2)$=$(3.3) against archived continuation, several $s,n$ | absolute error $\lesssim10^{-31}$ (for tested set) |
| C4 | exact vanishing $c_n=0$ when $sn\in\mathbb Z$ and non-vanishing otherwise | verified |
| C5 | small-$a$ expansion (3.1) against direct lattice sums, $s=\frac23,\frac34$ | remainder ratios converge to $c_3,c_4$ or $c_4$ as predicted |
| C6 | modular scaling law (4.1), several $\gamma\in\mathrm{SL}_2(\mathbb Z)$ | relative error $<10^{-14}$ |
| C7 | positivity, strict decrease and large-$a$ gap for general $s$ | verified numerically |
| C8 | $s=\frac12$ reduction to archived (0.6) | verified |

All checks are corroborative only; the proofs above are the mathematical
content.
