# Euler products and second quantisation of prime-restricted towers

This is the report for direction 4 (member `m2`) of swarm `smxut12bf`.  It is a
self-contained treatment of the Euler product, the primon/Fock gas, the Hagedorn
singularity, the canonical (fixed particle number) sectors, bounded-occupancy
variants, and the comparison with Kaluza–Klein (KK) momentum towers.  Every
displayed constant and asymptotic is reproduced by `kk_primon.py` or `kk_gas.py`
in this directory; the complete printed outputs are `kk_primon_output.txt` and
`kk_gas_output.txt`.  The notation is collected in §0; numbered results are
`Rk.l`.  Existing notes `results/kk-primes.md`, `results/kk-rh.md`,
`results/kk-modular.md` and `results/kk-sum.md` are cited where they contain
related material; this report does not modify them.

---

## 0. Notation, conventions, and status

* Primes are denoted $p,q$ (sometimes $p_j$ is the $j$-th prime: $p_1=2$,
  $p_2=3$, $p_3=5,\dots$).  $v_p(n)$ is the $p$-adic valuation,
  $\Omega(n)=\sum_p v_p(n)$ (number of prime factors with multiplicity),
  $\omega(n)=\#\{p:v_p(n)>0\}$, $\mu$ is the Möbius function, $\Lambda$ is the
  von Mangoldt function, $\gamma$ is Euler's constant, $\{x\}=x-\lfloor x\rfloor$.
* The **prime zeta function** and the Riemann zeta function are
  $$P(s)=\sum_p p^{-s}\quad(\Re s>1),\qquad \zeta(s)=\sum_{n\ge1}n^{-s}\quad(\Re s>1).$$
* $\beta$ denotes inverse temperature (or a general complex variable in the
  same role); energies are measured in units in which the primon single-particle
  energies are $\log p$.  The **Hagedorn temperature** is the reciprocal of the
  rightmost singularity $\beta_H$ of the partition function; in these units
  $\beta_H=1$.
* $z$ is a fugacity; $N$ is the particle-number operator; $\Omega(n)$ is the
  eigenvalue of $N$ on the state labelled by $n$.
* Standing constants: $S=\sum_{k\ge2}P(k)/k$, $C_N=\sum_{k\ge2}P(k)$,
  $C_p(\beta)=\prod_{q\ne p}(1-(p/q)^\beta)^{-1}$.

Status of results (details in §8): R1.1–R1.4, R2.1–R2.5, R3.1–R3.3, R4.1–R4.4,
R5.2, R6.2–R6.4 are proved here (some are re-derivations of standard facts, as
noted).  R1.5 (natural boundary), R5.1 (functional equation) and the modular
identity in R6.1 are classical results stated with their
standard proofs/sketch and checked numerically; they are not claimed as new.
The numerical checks all have explicit tolerances or exact error bounds in the
scripts.

---

## 1. The primon Fock space and its Euler product

### 1.1 The Fock space

Let $\mathfrak h=\ell^2(\mathcal P)$ be the one-particle Hilbert space with
orthonormal basis $e_p$, $p$ prime.  The bosonic Fock space is
$$\mathcal H=\bigoplus_{N\ge0}\operatorname{Sym}^N\mathfrak h.$$
An occupation vector $\mathbf n=(n_p)_{p}$ with $n_p\in\mathbb Z_{\ge0}$ and
finitely many $n_p\ne0$ gives the basis vector $| (n_p)\rangle$ with particle
number $N(\mathbf n)=\sum_p n_p$.  Define the Hamiltonian by
$$H| (n_p)\rangle=\Big(\sum_p n_p\log p\Big)| (n_p)\rangle,\qquad
N| (n_p)\rangle=\Big(\sum_p n_p\Big)| (n_p)\rangle .$$
By unique factorisation, the map
$$| (n_p)\rangle\longmapsto n:=\prod_p p^{n_p}$$
is a bijection between occupation vectors and positive integers, and under
this identification
$$H|n\rangle=(\log n)|n\rangle,\qquad N|n\rangle=\Omega(n)|n\rangle. \tag{1.1}$$
The vacuum is $n=1$ (energy $0$).  This is the **primon gas** of Julia and
Spector (references in §8): its one-particle spectrum is $\{\log p\}$.

### 1.2 The grand canonical trace

**R1.1 (Trace formula).** For $\Re\beta>1$ and $|z|<2^{\Re\beta}$,
$$\Xi(\beta,z):=\operatorname{Tr}_{\mathcal H}\big(z^N e^{-\beta H}\big)
 =\prod_p\big(1-z p^{-\beta}\big)^{-1}
 =\sum_{n\ge1} z^{\Omega(n)} n^{-\beta}. \tag{1.2}$$
The product converges absolutely and locally uniformly in
$\{(\beta,z):\Re\beta>1,\ |z|<2^{\Re\beta}\}$, and the equality is absolute.
For $z=1$ and $\Re\beta>1$,
$$\Xi(\beta,1)=\zeta(\beta). \tag{1.3}$$
The series has radius of convergence exactly $2^{\Re\beta}$ in $z$, and
$\Xi(\beta,z)$ has a simple pole at $z=2^\beta$.

*Proof.*  Expand the trace in the occupation basis, using (1.1):
$$\operatorname{Tr}(z^N e^{-\beta H})
 =\sum_{(n_p)}\prod_p (z p^{-\beta})^{n_p}
 =\prod_p\sum_{n_p\ge0}(z p^{-\beta})^{n_p}
 =\prod_p\frac1{1-zp^{-\beta}}.$$
For $\Re\beta=\sigma>1$ and $|z|<2^\sigma$ we have $|z|p^{-\sigma}\le |z|2^{-\sigma}<1$
and $\sum_p |z|p^{-\sigma}<\infty$, so Tonelli's theorem justifies the
interchange and the product converges.  Grouping the occupation vectors by
$n=\prod p^{n_p}$ gives the last series.  The term $n=2^N$ gives
$Z_N(\beta):=\sum_{\Omega(n)=N}n^{-\beta}\ge 2^{-N\beta}$, so the radius is at
most $2^{\Re\beta}$; the product converges for $|z|<2^{\Re\beta}$ and the
$p=2$ factor has a simple pole at $z=2^\beta$.  $\square$

### 1.3 The Euler transform (Witt identity)

**R1.2 (Witt identity).** For $\Re\beta>1$ and $|z|<2^{\Re\beta}$,
$$\log\Xi(\beta,z)=\sum_{k\ge1}\frac{P(k\beta)}{k}\,z^k . \tag{1.4}$$
In particular at $z=1$,
$$\log\zeta(\beta)=\sum_{k\ge1}\frac{P(k\beta)}{k}\qquad(\Re\beta>1). \tag{1.5}$$

*Proof.*  Take the logarithm of the absolutely convergent product (1.2) and
expand $\log(1-x)^{-1}=\sum_{k\ge1}x^k/k$:
$$\log\Xi(\beta,z)=\sum_p\sum_{k\ge1}\frac{(z p^{-\beta})^k}{k}
 =\sum_{k\ge1}\frac{z^k}{k}\sum_p p^{-k\beta}.$$
Absolute convergence follows from
$\sum_p\sum_k |z|^k p^{-k\sigma}/k\le\sum_p-\log(1-|z|p^{-\sigma})<\infty$.
$\square$

**R1.3 (Möbius inversion).** For $\Re s>1$,
$$P(s)=\sum_{k\ge1}\frac{\mu(k)}{k}\log\zeta(ks). \tag{1.6}$$
More generally, (1.2) and (1.4) are inverse under the Euler transform: the
coefficients $Z_N(\beta)=[z^N]\Xi(\beta,z)$ satisfy the Newton recursion
$$Z_0=1,\qquad N Z_N(\beta)=\sum_{k=1}^N P(k\beta)Z_{N-k}(\beta)\quad(N\ge1). \tag{1.7}$$

*Proof.*  Insert (1.5) into the right-hand side of (1.6):
$$\sum_{k\ge1}\frac{\mu(k)}{k}\log\zeta(ks)
 =\sum_{k,m\ge1}\frac{\mu(k)}{km}P(mks)
 =\sum_{n\ge1}\frac{P(ns)}{n}\sum_{d\mid n}\mu(d)=P(s),$$
since $\sum_{d\mid n}\mu(d)=\delta_{n,1}$.  Absolute convergence for
$\Re s>1$ follows from $|P(t)|\le \sum_{n\ge2}n^{-\Re t}<\infty$ and
$\sum_{k,m}|\mu(k)|/(km)|P(mks)|<\infty$ (use
$|P(mks)|\le \sum_{n\ge2}n^{-mk\sigma}$).
For (1.7), differentiate (1.4) with respect to $z$:
$z\partial_z\log\Xi(\beta,z)=\sum_{k\ge1}P(k\beta)z^k$; comparing coefficients
of $z^N$ gives $N Z_N=\sum_{k=1}^N P(k\beta)Z_{N-k}$.  $\square$

### 1.4 Analytic continuation and singularities

Formula (1.6) is a bonafide analytic continuation: for every compact subset of
$\{\Re s>0\}$ avoiding the points below, only finitely many terms of the sum
have $k\Re s\le 1$, and the remaining tail converges uniformly because
$|\log\zeta(ks)|\le C\,2^{-k\Re s}$ for $k\Re s\ge2$.  Hence:

**R1.4 (Singularities of $P$).** $P(s)$ continues analytically from
$\{\Re s>1\}$ to $\{\Re s>0\}$ outside the set
$$\mathcal S=\Big\{\frac1k:\ k\ge1,\ \mu(k)\ne0\Big\}
 \ \cup\ \Big\{\frac{\rho}{k}:\ \zeta(\rho)=0,\ \Re\rho>0,\ k\ge1,\ \mu(k)\ne0\Big\}. \tag{1.8}$$
At $s=1/k$ (respectively $s=\rho/k$) the term $\frac{\mu(k)}{k}\log\zeta(ks)$
has a logarithmic singularity, with the usual caveat that coincidences of
singularities can combine (they add).  In the strip $1/2<\Re s<1$,
$$P(s)=\log\zeta(s)+\sum_{k\ge2}\frac{\mu(k)}{k}\log\zeta(ks), \tag{1.9}$$
where the sum is analytic.  Consequently:
$$\text{RH}\iff P\text{ is analytic on } \tfrac12<\Re s<1, \tag{1.10}$$
and, classically,
$$\text{PNT}\iff P\text{ is analytic on }\Re s=1\text{ except }s=1. \tag{1.11}$$

*Proof.*  The continuation statement was proved in the paragraph before.
For (1.9), if $1/2<\sigma<1$ then $\Re(ks)\ge2\sigma>1$ for $k\ge2$, so
every term with $k\ge2$ is analytic and the sum is locally uniformly
convergent.  Thus a singularity of $P$ in the strip is a singularity of
$\log\zeta(s)$, i.e. a zero $\rho$ of $\zeta$ with $1/2<\Re\rho<1$ (a pole at
$s=1$ is outside the strip).  This proves (1.10).  The equivalence (1.11) is
the classical equivalence between the prime number theorem and the
zero-freeness of $\zeta$ on $\Re s=1$; see `results/kk-rh.md` for the
elementary direction.  $\square$

**R1.5 (Natural boundary; classical).**  $P(s)$ has a natural boundary at
$\Re s=0$.  This is Estermann's classical theorem; we do not reprove it here.
The mechanism is the set $\{\rho/k\}$ in (1.8): by the Riemann–von Mangoldt
formula the zeros $\rho$ become dense enough at large height that the scaled
points $\rho/k$ approach every point of the imaginary axis, and the
logarithmic singularities at $\rho/k$ prevent continuation across $\Re s=0$.
The reader is referred to `results/kk-rh.md` and to the analytic-continuation
literature listed in MathWorld's *Prime Zeta Function* entry (Dahlquist 1951;
Landau–Walfisz 1920).  We use only the elementary facts R1.1–R1.4 below; the
natural boundary is recorded to delimit what the Euler product does and does
not give.

**Remark 1.6 (RH-conditional finite-prime error).**  Under RH, the von Koch
form gives $\pi(x)-\operatorname{Li}(x)=O(x^{1/2}\log x)$.  Partial summation
then gives, for every fixed $\beta>1$,
$$\sum_{p>y}p^{-\beta}=E_1((\beta-1)\log y)
  +O_\beta\big(y^{1/2-\beta}\log y\big),\qquad y\to\infty, \tag{1.12}$$
where $E_1(u)=\int_u^\infty e^{-v}v^{-1}dv$.  This is a conditional
RH refinement of the PNT asymptotic in R6.4 below; we do not use it in the
unconditional numerical tables.

---

## 2. Hagedorn temperature and exact microcanonical asymptotics

### 2.1 A fractional-part identity for $\zeta(\beta)$

**R2.1 (Fractional-part identity).**  For $\Re\beta>1$,
$$\zeta(\beta)=\frac{\beta}{\beta-1}
 -\beta\int_0^\infty e^{-\beta E}\{e^E\}\,dE
 =\frac{\beta}{\beta-1}
 -\beta\int_1^\infty \{x\}\,x^{-\beta-1}\,dx. \tag{2.1}$$

*Proof.*  Put $M(E)=\lfloor e^E\rfloor$ ($E\ge0$), the number of integers
$n\ge1$ with $\log n\le E$.  As a Stieltjes measure on $[0,\infty)$,
$dM=\sum_{n\ge1}\delta_{\log n}$, and
$$\zeta(\beta)=\sum_{n\ge1}n^{-\beta}
 =\int_{[0,\infty)}e^{-\beta E}\,dM(E).$$
For $R>0$, integration by parts on $[0,R]$ (with $M(0-)=0$) gives
$$\int_{[0,R]}e^{-\beta E}\,dM(E)
 =e^{-\beta R}M(R)+\beta\int_0^R e^{-\beta E}M(E)\,dE.$$
Since $M(R)=e^R-\{e^R\}=e^R+O(1)$ and $\Re\beta>1$, the boundary term tends
to $0$ as $R\to\infty$, so
$$\zeta(\beta)=\beta\int_0^\infty e^{-\beta E}\big(e^E-\{e^E\}\big)\,dE
 =\frac{\beta}{\beta-1}-\beta\int_0^\infty e^{-\beta E}\{e^E\}\,dE.$$
The substitution $x=e^E$ gives the second form.  $\square$

**R2.2 (Hagedorn pole and residue).**  As $\beta\downarrow1$ (in fact for
complex $\beta\to1$ in a sector),
$$\zeta(\beta)=\frac1{\beta-1}+\gamma+O(\beta-1). \tag{2.2}$$
Thus the primon gas has a simple Hagedorn pole at $\beta_H=1$ with residue
$1$.

*Proof.*  By (2.1),
$$\zeta(\beta)-\frac{\beta}{\beta-1}=-\beta I(\beta),\qquad
I(\beta):=\int_1^\infty \{x\}\,x^{-\beta-1}\,dx. \tag{2.3}$$
For $\beta$ near $1$, $I(\beta)$ is continuous by dominated convergence
($0\le\{x\}\le1$ and $\int_1^\infty x^{-\Re\beta-1}dx<\infty$).  At
$\beta=1$,
$$I(1)=\sum_{n\ge1}\int_n^{n+1}\frac{x-n}{x^2}\,dx
 =\sum_{n\ge1}\Big(\log\Big(1+\frac1n\Big)-\frac1{n+1}\Big)
 =1-\gamma, \tag{2.4}$$
since the partial sum equals $\log(N+1)-H_{N+1}+1\to1-\gamma$.  Therefore
$\zeta(\beta)-\beta/(\beta-1)\to-(1-\gamma)=\gamma-1$; since
$\beta/(\beta-1)=1+1/(\beta-1)$, (2.2) follows.  $\square$

**R2.3 (Microcanonical density of states).**  The number of many-body states
with energy $\le E$ is
$$M(E)=\#\{n\ge1:\log n\le E\}=\lfloor e^E\rfloor=e^E-\{e^E\}
 =e^E+O(1). \tag{2.5}$$
Hence the microcanonical entropy is $S(E)=\log M(E)=E+O(e^{-E})$, the
exponential growth rate is $1$, and the Hagedorn temperature is $T_H=1$.
Moreover, as measures on $[0,\infty)$,
$$dM(E)=\delta_0+\sum_{n\ge2}\delta(E-\log n)\,dE,
 \qquad
\int_{[0,\infty)} e^{-\beta E}\,dM(E)=\zeta(\beta)\quad(\Re\beta>1), \tag{2.6}$$
and, distributionally on $(0,\infty)$,
$dM(E)=e^E\,dE-d\{e^E\}$ plus the atom $\delta_0$ at the origin.  The
smooth density $e^E$ has Laplace transform
$\int_0^\infty e^{-\beta E}e^E\,dE=1/(\beta-1)$; the atom at $0$ gives the
constant $1$ in $\beta/(\beta-1)=1+1/(\beta-1)$, and the bounded
fractional-part term $-\beta I(\beta)$ tends to $\gamma-1$ as
$\beta\downarrow1$, giving (2.2).

*Proof.*  Immediate from $M(E)=\lfloor e^E\rfloor$ and the definition of the
Stieltjes measure; the Laplace transform is (2.1).  $\square$

### 2.2 The second-quantisation multiplier of the Hagedorn residue

Define
$$S:=\sum_{k\ge2}\frac{P(k)}{k},\qquad
C_N:=\sum_{k\ge2}P(k). \tag{2.7}$$
Both converge absolutely: for $k\ge2$,
$P(k)\le \sum_{n\ge2}n^{-k}\le 2^{-k}(1+2/(k-1))$, so
$\sum_{k\ge2}P(k)/k<\infty$ and $\sum_{k\ge2}P(k)<\infty$.

**R2.4 (Residue multiplier).**  As $\beta\downarrow1$,
$$P(\beta)+\log(\beta-1)\longrightarrow -S, \tag{2.8}$$
and therefore
$$\exp(P(\beta))\sim \frac{e^{-S}}{\beta-1},\qquad
\zeta(\beta)\sim\frac1{\beta-1},\qquad
\lim_{\beta\downarrow1}\frac{\zeta(\beta)}{\exp(P(\beta))}=e^S. \tag{2.9}$$
Numerically (from `kk_primon.py`, 80 dps)
$$S=0.31571845205389007685108525147370657199059268767411\ldots, \tag{2.10}$$
$$e^S=1.3712441303036953814505734681051840222029571964017\ldots,\qquad
e^{-S}=0.72926474425711901885361531693130012817754597104121\ldots. \tag{2.11}$$
Thus the one-particle Boltzmann gas $\exp(P(\beta))$ has Hagedorn residue
$e^{-S}=0.7292647\ldots$, while the full bosonic second-quantised gas
$\zeta(\beta)$ has residue $1$; second quantisation multiplies the residue by
$e^S=1.3712441\ldots$.

*Proof.*  By R1.2, $P(\beta)=\log\zeta(\beta)-\sum_{k\ge2}P(k\beta)/k$.
From (2.2), $\log\zeta(\beta)=-\log(\beta-1)+O(\beta-1)$.  For $k\ge2$,
$P(k\beta)\to P(k)$ as $\beta\downarrow1$, and
$P(k\beta)\le P(k)$ for $\beta\ge1$; dominated convergence gives
$\sum_{k\ge2}P(k\beta)/k\to S$.  Hence (2.8).  Exponentiating and using
(2.2) gives (2.9).  The numerical values follow from (1.6); the tail bound
$\sum_{k>K}P(k)/k\le 3\cdot2^{-K}/K$ at $K=150$ is $1.4\times10^{-47}$.
$\square$

### 2.3 Thermodynamics

Let
$$n(\beta):=\langle N\rangle=\sum_p\frac1{p^\beta-1}=\sum_{k\ge1}P(k\beta),\qquad
u(\beta):=-\frac{\zeta'(\beta)}{\zeta(\beta)}=\sum_p\frac{\log p}{p^\beta-1}, \tag{2.12}$$
and $s(\beta)=\log\zeta(\beta)+\beta u(\beta)$ (entropy).

**R2.5 (Thermodynamic limits at Hagedorn).**  As $\beta\downarrow1$,
$$n(\beta)=\log\frac1{\beta-1}+C_N-S+o(1), \tag{2.13}$$
$$u(\beta)=\frac1{\beta-1}-\gamma+o(1), \tag{2.14}$$
$$s(\beta)=\frac1{\beta-1}+\log\frac1{\beta-1}+1-\gamma+o(1). \tag{2.15}$$
The constants are
$$C_N=\sum_{k\ge2}P(k)=\sum_p\frac1{p(p-1)}
 =0.77315666904979512786436745985594239561874133538254\ldots, \tag{2.16}$$
$$C_N-S=0.45743821699590505101328220838223582362814864770842\ldots. \tag{2.17}$$

*Proof.*  For $n(\beta)$ use $n=P(\beta)+\sum_{k\ge2}P(k\beta)$,
(2.8), and dominated convergence for $\sum_{k\ge2}P(k\beta)\to C_N$; the
identity $C_N=\sum_p\sum_{k\ge2}p^{-k}=\sum_p1/(p(p-1))$ is absolute
convergence.  For $u(\beta)$, (2.2) gives
$\zeta'/\zeta=-1/(\beta-1)+\gamma+O(\beta-1)$, hence (2.14).  Adding
$\log\zeta= -\log(\beta-1)+\gamma(\beta-1)+O((\beta-1)^2)$ and
$\beta u=1/(\beta-1)+1-\gamma+O(\beta-1)$ gives (2.15).  $\square$

The numerical certificate for R2.5 is in `kk_primon.py` §1; e.g. at
$\varepsilon=\beta-1=10^{-8}$ one finds
$n-\log(1/\varepsilon)=0.4574382105$, $u-1/\varepsilon=-0.5772156630$,
$s-[1/\varepsilon+\log(1/\varepsilon)+1-\gamma]=1.875\times10^{-9}$,
with errors $O(\varepsilon)$.

---

## 3. Canonical sectors at fixed particle number

Define, for $\beta>1$,
$$Z_N(\beta):=\sum_{\Omega(n)=N}n^{-\beta}\quad(N\ge0),\qquad
\Xi(\beta,z)=\sum_{N\ge0}Z_N(\beta)z^N. \tag{3.1}$$
By R1.1, $Z_N(\beta)\le P(\beta)^N<\infty$ (ordered $N$-tuples of primes
dominate multisets), so the definition is legitimate.

**R3.1 (Analytic structure and Newton recursion).**  For $\beta>1$,
$\Xi(\beta,z)$ is analytic in $|z|<2^\beta$ with a simple pole at $z=2^\beta$,
and
$$N Z_N(\beta)=\sum_{k=1}^N P(k\beta)Z_{N-k}(\beta). \tag{3.2}$$
The coefficients $Z_N(\beta)>0$ are given by (3.2) with $Z_0=1$.

*Proof.*  This repeats R1.1 and R1.3 in the present notation.  $\square$

### 3.1 The asymptotic expansion over primes

For a prime $p$, put
$$C_p(\beta):=\prod_{q\ne p}\Big(1-\Big(\frac pq\Big)^\beta\Big)^{-1},
 \qquad \beta>1. \tag{3.3}$$
The product converges absolutely: for $q>p$,
$\sum_{q>p}(p/q)^\beta<\infty$; factors with $q<p$ are finite in number.
For $p=2$ all factors are positive, so $C_2(\beta)>0$; for $p>2$,
$C_p(\beta)$ has sign $(-1)^{\pi(p)-1}$.

**R3.2 (Canonical asymptotic expansion).**  Let $\beta>1$ and let
$S=\{p_1<\cdots<p_r\}$ be a finite initial segment of the primes, with
$q$ the next prime.  Then, as $N\to\infty$,
$$Z_N(\beta)=\sum_{j=1}^r C_{p_j}(\beta)\,p_j^{-N\beta}
   +O_{S,\beta}\big(q^{-N\beta}\big). \tag{3.4}$$
In particular, with $q=3,5,7,\dots$:
$$Z_N(\beta)=2^{-N\beta}C_2(\beta)+O(3^{-N\beta}), \tag{3.5}$$
$$Z_N(\beta)=2^{-N\beta}C_2(\beta)+3^{-N\beta}C_3(\beta)+O(5^{-N\beta}), \tag{3.6}$$
and similarly for any finite initial segment.  These finite truncations form
an asymptotic expansion in the sense that the error is of the order of the
first omitted prime; we do not claim convergence of the sum over all primes
$p$ (indeed the constants $C_p(\beta)$ grow sub-exponentially in $p$, so for
small $\beta$ the individual terms eventually increase).

*Proof.*  Write $\Xi=A_SG_S$ with
$A_S(z)=\prod_{p\in S}(1-z/p^\beta)^{-1}$,
$G_S(z)=\prod_{q\notin S}(1-z/q^\beta)^{-1}$.  The product $G_S$ is analytic
in $|z|<q^\beta$.  The rational function $A_S$ decays at infinity and has
simple poles at $z=p^\beta$ ($p\in S$), so
$$A_S(z)=\sum_{p\in S}\frac{R_p}{z-p^\beta},\qquad
R_p=-p^\beta\prod_{\substack{q\in S\\q\ne p}}\Big(1-\Big(\frac pq\Big)^\beta\Big)^{-1}.$$
Hence
$$\Xi(z)=\sum_{p\in S}\frac{R_pG_S(p^\beta)}{z-p^\beta}
 +\sum_{p\in S}R_p\,\frac{G_S(z)-G_S(p^\beta)}{z-p^\beta}.$$
The first sum has residue $-p^\beta C_p(\beta)$ at $z=p^\beta$, and
(the coefficient of $(1-z/p^\beta)^{-1}$ is $C_p(\beta)$, so) its
coefficient of $z^N$ is exactly $\sum_{p\in S}C_p(\beta)p^{-N\beta}$.
The second sum is analytic in $|z|<q^\beta$ up to a simple pole at $z=q^\beta$;
hence its $N$-th coefficient is $O(q^{-N\beta})$ (the next singularity after
$q^\beta$ is at the next prime, so one even gets a full expansion by
repeating).  $\square$

### 3.2 The numbers

For $\beta=2$ (80 dps; `kk_primon.py` §2):
$$C_2(2)=2.64131423323926296718694675369\ldots,\quad
C_3(2)=-2.03024770020132920504318335937\ldots,$$
$$C_5(2)=0.493817634955762514802212221148\ldots,\quad
C_7(2)=-0.1150417484346580902908385808\ldots. \tag{3.7}$$
The table below gives $Z_N(2)$ and the relative errors of truncations at
$p\le2,3,5,7$ (i.e. RHS of (3.5), (3.6), and the next two analogous
truncations).

| $N$ | $Z_N(2)$ | rel. err. $p\le2$ | rel. err. $p\le3$ | rel. err. $p\le5$ | rel. err. $p\le7$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 0.452247420041065 | $-3.151\times10^{-1}$ | $4.026\times10^{-2}$ | $-4.952\times10^{-3}$ | $2.146\times10^{-4}$ |
| 2 | 0.140760434349023 | $-1.473\times10^{-1}$ | $5.307\times10^{-3}$ | $-3.340\times10^{-4}$ | $6.302\times10^{-6}$ |
| 3 | 0.0385161929826946 | $-6.674\times10^{-2}$ | $7.960\times10^{-4}$ | $-2.518\times10^{-5}$ | $2.043\times10^{-7}$ |
| 5 | 0.0025450761680693 | $-1.331\times10^{-2}$ | $1.971\times10^{-5}$ | $-1.598\times10^{-7}$ | $2.297\times10^{-10}$ |
| 8 | $4.02560961479365\times10^{-5}$ | $-1.170\times10^{-3}$ | $8.031\times10^{-8}$ | $-8.598\times10^{-11}$ | $8.655\times10^{-15}$ |
| 10 | $2.51837128162131\times10^{-6}$ | $-2.312\times10^{-4}$ | $2.056\times10^{-9}$ | $-5.725\times10^{-13}$ | $9.593\times10^{-18}$ |
| 15 | $2.45990571128679\times10^{-9}$ | $-4.009\times10^{-6}$ | $2.155\times10^{-13}$ | $-2.075\times10^{-18}$ | $3.835\times10^{-25}$ |
| 20 | $2.40226113385531\times10^{-12}$ | $-6.952\times10^{-8}$ | $2.260\times10^{-17}$ | $-7.522\times10^{-24}$ | $1.518\times10^{-32}$ |
| 30 | $2.29097490386802\times10^{-18}$ | $-2.091\times10^{-11}$ | $2.485\times10^{-25}$ | $-9.884\times10^{-35}$ | $2.367\times10^{-47}$ |

The same script prints the tables for $\beta=1.5$ and $\beta=3$; e.g.
$C_2(1.5)=5.49479870114399938406549\ldots$,
$C_2(3)=1.57719181694062907073896\ldots$, and the $p\le7$ relative error at
$N=30$ is $2.55\times10^{-34}$ for $\beta=1.5$ and $3.11\times10^{-53}$ for
$\beta=3$ (at the 80-dps rounding floor).

**R3.3 (Bose condensation in the lowest mode).**  For fixed $\beta>1$,
$$\lim_{N\to\infty}\Big(-\frac1{\beta N}\log Z_N(\beta)\Big)=\log2, \tag{3.8}$$
$$\lim_{N\to\infty}\Big(-\frac1\beta\partial_N\log Z_N(\beta)\Big)=\log2, \tag{3.9}$$
and, writing $U_N=-\partial_\beta\log Z_N$ and $S_N=\log Z_N+\beta U_N$,
$$U_N=N\log2-\partial_\beta\log C_2(\beta)+o(1),\qquad
S_N=\log C_2(\beta)-\beta\,\partial_\beta\log C_2(\beta)+o(1). \tag{3.10}$$
Thus the fixed-$N$ canonical ensemble is completely condensed in the
one-particle ground mode $p=2$: the free energy per particle is $\log2$, the
chemical potential saturates at $\log2$, and the entropy is $O(1)$ (entropy
per particle $\to0$).

*Proof.*  By (3.5),
$\log Z_N=-N\beta\log2+\log C_2(\beta)+O((2/3)^{N\beta})$.  Differentiating
in $\beta$ (the $O$-constant is uniform in a compact $\beta$-interval by the
proof of R3.2) gives the result.  $\square$

**Remark 3.4 (Canonical vs grand canonical).**  In the grand canonical
ensemble at $z=1$, the occupation of mode $p$ is
$\langle n_p\rangle=1/(p^\beta-1)$; in particular the ground mode has finite
occupation $1/(2^\beta-1)$ as long as $\beta>1$.  As $z\uparrow2^\beta$ the
ground-mode occupation $z2^{-\beta}/(1-z2^{-\beta})$ diverges while all
excited modes remain finite.  The fixed-$N$ canonical saddle point sits at
$z=2^\beta$ (eq. (3.5)), hence the condensation (3.8)–(3.10).  Therefore the
canonical $N\to\infty$ limit at fixed $\beta$ is not the grand canonical
$\beta$-ensemble: the primon gas has no volume factor, and the canonical
ensemble at fixed $N$ is frozen for every $\beta>1$.  The Hagedorn
temperature is a limiting temperature of the grand canonical ensemble
($\langle E\rangle\sim1/(\beta-1)$ as $\beta\downarrow1$), not a phase
transition of the fixed-$N$ canonical ensemble.

---

## 4. Bounded occupancy, exclusion, and the general Euler transform

### 4.1 The $q$-bounded primon gas

For an integer $q\ge1$, restrict the occupation numbers by $0\le n_p\le q$
(hard-core bosons; $q=1$ is fermionic exclusion).

**R4.1 ($q$-bounded gas).**  For $\beta>1$,
$$\Xi_q(\beta):=\prod_p\big(1+p^{-\beta}+\cdots+p^{-q\beta}\big)
 =\frac{\zeta(\beta)}{\zeta((q+1)\beta)}. \tag{4.1}$$
The Hagedorn singularity is again at $\beta=1$, simple, with residue
$$\lim_{\beta\downarrow1}(\beta-1)\Xi_q(\beta)=\frac1{\zeta(q+1)}. \tag{4.2}$$
The corresponding integer states are the $(q+1)$-free integers
$\mathcal Q_{q+1}=\{n\ge1:p^{q+1}\nmid n\ \forall p\}$; their counting
function satisfies
$$M_q(E):=\#\{n\in\mathcal Q_{q+1}:\log n\le E\}
 =\frac{e^E}{\zeta(q+1)}+O\big(e^{E/(q+1)}\big), \tag{4.3}$$
and its Laplace transform is $\Xi_q(\beta)$.

*Proof.*  The geometric sum gives
$\prod_p\frac{1-p^{-(q+1)\beta}}{1-p^{-\beta}}=\zeta(\beta)/\zeta((q+1)\beta)$;
(4.2) follows from the simple pole of $\zeta(\beta)$ at $\beta=1$ and
$\zeta(q+1)\ne0$.  For (4.3), inclusion–exclusion over $d^{q+1}\mid n$ gives
$$M_q(\log X)=\sum_{d\le X^{1/(q+1)}}\mu(d)\Big\lfloor\frac{X}{d^{q+1}}\Big\rfloor
 =X\sum_{d\le X^{1/(q+1)}}\frac{\mu(d)}{d^{q+1}}
  +O(X^{1/(q+1)})
 =\frac{X}{\zeta(q+1)}+O(X^{1/(q+1)}),$$
since the tail of $\sum_d\mu(d)d^{-(q+1)}$ is
$O(X^{-q/(q+1)})$.  $\square$

Numerically, `kk_primon.py` §3 verifies (4.2) for $q=1,2,3,5,10$ (errors
$O(10^{-6})$ at $\varepsilon=10^{-6}$) and counts $\mathcal Q_{q+1}$ up to
$X=10^6,10^7$; e.g. for $X=10^7$,
$\#\mathcal Q_2=6079291$ vs $X/\zeta(2)=6079271.02$,
$\#\mathcal Q_3=8319081$ vs $X/\zeta(3)=8319073.73$,
$\#\mathcal Q_4=9239385$ vs $X/\zeta(4)=9239384.03$.  Special cases:
$q=1$ (squarefree/fermionic) has residue $1/\zeta(2)=6/\pi^2
=0.6079271018540266\ldots$; $q\to\infty$ recovers $\zeta(\beta)$ with residue
$1$.

**R4.2 (Fermionic fixed-$N$ bounds).**  For $q=1$,
$$Z_N^{(F)}(\beta):=\sum_{\substack{\Omega(n)=N\\ n\ \mathrm{squarefree}}}n^{-\beta}
 =e_N(p^{-\beta}), \tag{4.4}$$
where $e_N$ is the $N$-th elementary symmetric function of
$\{p^{-\beta}\}$.  It satisfies
$$(p_1p_2\cdots p_N)^{-\beta}\le Z_N^{(F)}(\beta)
 \le\frac{P(\beta)^N}{N!}. \tag{4.5}$$
Both bounds are super-exponentially small in $N$: the lower bound is
$(p_1\cdots p_N)^{-\beta}=e^{-\beta\theta(p_N)}$, and the upper bound
satisfies $\log(P(\beta)^N/N!)=-N\log N+O(N)$.  We make no sharper
asymptotic claim for $Z_N^{(F)}$ here.

*Proof.*  The lower bound is the single term $p_1\cdots p_N$; the upper bound
is the standard inequality $e_N(x_1,x_2,\dots)\le(\sum x_i)^N/N!$ for
nonnegative $x_i$.  $\square$

### 4.2 The general Euler transform and the precise sense of "second quantisation repairs the prime restriction"

**R4.3 (General Euler transform).**  Let $\{\varepsilon_j\}_{j\ge1}$ be a
sequence of positive energies and suppose $\sum_j e^{-\beta_0\varepsilon_j}<\infty$
for some $\beta_0>0$.  Then for $\Re\beta>\beta_0$ and $|z|$ small enough,
$$\Xi(\beta,z):=\prod_j\big(1-z e^{-\beta\varepsilon_j}\big)^{-1}
 =\exp\Big(\sum_{k\ge1}\frac{z^k}{k}\sum_j e^{-k\beta\varepsilon_j}\Big). \tag{4.6}$$
For the primon spectrum $\varepsilon_p=\log p$, the single-particle
partition function is $\sum_j e^{-\beta\varepsilon_j}=P(\beta)$ and (4.6)
becomes (1.4); the Fock space is (1.1).

*Proof.*  Identical to R1.2: expand each geometric series absolute
convergence follows from $\sum_j |z|e^{-\Re\beta\varepsilon_j}<\infty$ for
$|z|$ small.  $\square$

**R4.4 (What is and is not repaired).**
1. *What is repaired.*  The one-particle prime spectrum has partition function
   $P(\beta)$ and no Euler product in $\beta$ beyond its definition; its
   bosonic second quantisation has partition function
   $\Xi(\beta,1)=\prod_p(1-p^{-\beta})^{-1}=\zeta(\beta)$ and completed
   function $\xi(\beta)=\frac12\beta(\beta-1)\pi^{-\beta/2}\Gamma(\beta/2)\zeta(\beta)$
   with the functional equation $\xi(\beta)=\xi(1-\beta)$ (R5.1).  The
   many-body spectrum is $\{\log n:n\ge1\}$, the full integer lattice: unique
   factorisation turns multisets of primes into all positive integers.  The
   Witt identity (1.5) is the statement that the one-particle sector
   generates the whole gas.
2. *What is not repaired.*  The completion is nonlinear in the one-particle
   sector: $\Xi(\beta,z)=1+P(\beta)z+\sum_{N\ge2}Z_N(\beta)z^N$.  There is no
   completely multiplicative weight $a_n$ with $a_p=1$ for every prime except
   $a_n=1$ for all $n$; hence no Euler-product Dirichlet series can be
   exactly the prime tower and yet have a functional equation in the same
   variable.  This is a no-go: if $a$ is completely multiplicative and
   $a_p=1$ for all primes, then $a_n=\prod_p a_p^{v_p(n)}=1$ for all $n$.
   (Compare `results/kk-modular.md` §2.)
3. *No T-duality in a radius.*  The primon spectrum $\{\log p\}$ contains no
   length parameter and is not a lattice: its nonzero differences accumulate
   at $0$ (for example $\log(p_{n+1}/p_n)\to0$), so it has no discrete dual
   group or covolume.  The underlying prime set itself is not scale-invariant:
   if $\lambda>0$ and $\lambda\mathcal P\subset\mathcal P$, then
   $\lambda\cdot2=p_0$, $\lambda\cdot3=p_1$, $\lambda\cdot5=p_2$ for primes
   $p_0,p_1,p_2$; $3p_0=2p_1$ forces $p_0=2$, $p_1=3$, and then $p_2=5$, so
   $\lambda=1$.  Thus the functional equation $\xi(\beta)=\xi(1-\beta)$
   acts on the temperature variable $\beta$ only, not on a compactification
   radius $L$.  The KK momentum lattice, by contrast, is scale-covariant and
   has the modular symmetry of R6.1.

---

## 5. Functional equation, zeros, and the Riemann hypothesis

**R5.1 (Completed primon partition function; classical).**  Define
$$\xi(\beta):=\frac12\beta(\beta-1)\pi^{-\beta/2}\Gamma(\beta/2)\zeta(\beta)
 =\frac12\beta(\beta-1)\Lambda(\beta),\qquad
\Lambda(\beta):=\pi^{-\beta/2}\Gamma(\beta/2)\zeta(\beta). \tag{5.1}$$
Then $\xi$ extends to an entire function of order $1$ satisfying
$$\xi(\beta)=\xi(1-\beta),\qquad \xi(\beta)\ (\beta\in\mathbb R)\in\mathbb R, \tag{5.2}$$
and its zeros are exactly the nontrivial zeros of $\zeta$ (the trivial zeros
at negative even integers are cancelled by $\Gamma(\beta/2)$).  Equivalently,
the analytically continued grand canonical partition function $\zeta(\beta)$
has its nontrivial zeros on the critical line $\Re\beta=1/2$ iff RH holds.

*Proof (standard).*  For $\Re\beta>1$,
$\Lambda(\beta)=\int_0^\infty t^{\beta/2-1}(\theta(t)-1)/2\,dt$,
where $\theta(t)=\sum_{n\in\mathbb Z}e^{-\pi n^2t}$ satisfies the Jacobi
theta identity $\theta(1/t)=\sqrt t\,\theta(t)$ (Poisson summation).  Splitting
the integral at $t=1$ and substituting $t\mapsto1/t$ in the lower part gives
the meromorphic continuation of $\Lambda$ with only simple poles at
$\beta=0,1$; multiplying by $\frac12\beta(\beta-1)$ removes them.  The
substitution $\beta\mapsto1-\beta$ recombines the two halves of the split
integral (after the polynomial prefactor $\frac12\beta(\beta-1)$ is restored),
yielding (5.2).  We use this only as
the classical functional equation; `kk_primon.py` §5 checks
$|\xi(\beta)-\xi(1-\beta)|/|\xi(\beta)|<10^{-80}$ at several real and
complex points and checks $|\zeta(\rho_1)|<10^{-80}$ at
$\rho_1=\frac12+14.13472514173469379\ldots i$.  $\square$

**R5.2 (RH equivalences).**  The following are equivalent: (a) RH; (b) the
prime zeta $P(s)$ extends analytically to $1/2<\Re s<1$; (c) all zeros of
the completed primon partition function $\xi(\beta)$ have $\Re\beta=1/2$.
The equivalence (a)$\Leftrightarrow$(b) is proved in R1.4;
(a)$\Leftrightarrow$(c) is the definition of RH for $\zeta$.  PNT is equivalent to $P$ analytic on
$\Re s=1$ apart from $s=1$; the natural boundary $\Re s=0$ (R1.5) is
independent of RH.

**Remark 5.3 (Bost–Connes).**  The same partition function $\zeta(\beta)$ is
the partition function of the Bost–Connes quantum statistical system
(Bost–Connes 1995); its phase transition at $\beta=1$ is the Hagedorn pole
(2.2), and the KMS symmetry group is $\mathbb Q_+^\times$.  We do not use the
operator-algebraic structure here; the observation is included only to place
the Hagedorn pole in its standard mathematical-physics context (see §8).

---

## 6. Kaluza–Klein momentum towers: full vs prime-restricted

Let $S^1_L$ be a circle of circumference $L$.  In the Kaluza–Klein
reduction of a free massless scalar on $M_4\times S^1_L$ (the matter sector
of the KK reduction; the metric/dilaton reduction is the subject of the
direction-5 report and of `results/kk-sum.md`), the 4D tower has masses
$m_n=2\pi|n|/L$ ($n\in\mathbb Z$), i.e. one-particle momenta
$k_n=2\pi n/L$ and energies $\varepsilon_n=2\pi|n|/L$.  The bosonic Fock
space of these modes is the momentum KK tower; restricting $|n|$ to primes
gives the prime-restricted tower studied below.  (The zero mode $n=0$ is
omitted; it contributes the usual volume factor.)

### 6.1 The full KK tower and its modular identity

**R6.1 (Dedekind eta identity; classical).**  Put $t=2\pi\beta/L$.  Then
$$\Xi_{\rm KK}(t):=\prod_{n\in\mathbb Z\setminus\{0\}}\big(1-e^{-\beta\varepsilon_n}\big)^{-1}
 =\prod_{n\ge1}(1-e^{-tn})^{-2}. \tag{6.1}$$
With $\eta(\tau)=e^{\pi i\tau/12}\prod_{n\ge1}(1-e^{2\pi i n\tau})$,
$$\Xi_{\rm KK}(t)=e^{-t/12}\eta\Big(\frac{it}{2\pi}\Big)^{-2}
 =e^{-t/12}\frac{t}{2\pi}\,\eta\Big(\frac{2\pi i}{t}\Big)^{-2}. \tag{6.2}$$
The modular transformation $\eta(-1/\tau)=\sqrt{-i\tau}\,\eta(\tau)$ gives
the exact large/small-$t$ relation
$$\log\Xi_{\rm KK}(t)=\frac{\pi^2}{3t}+\log\frac{t}{2\pi}-\frac{t}{12}
 +O\big(e^{-4\pi^2/t}\big),\qquad t\downarrow0. \tag{6.3}$$
Equivalently, in terms of $\beta,L$,
$\Xi_{\rm KK}(\beta,L)$ is a modular function of $\tau=i\beta/L$ and is
symmetric (up to the standard exponential prefactor) under interchange of the
two circles; `kk_gas.py` §A checks (6.1)–(6.3) numerically: the direct
product and the modular formula agree to $5.7\times10^{-14}$ for
$t=0.01,\dots,0.5$.

*Proof.*  Expand the geometric product in (6.1); the definition of $\eta$
gives $\prod_{n\ge1}(1-e^{-tn})=e^{-t/24}\eta(it/(2\pi))$, so squaring and
inverting gives (6.2); the modular transformation is the classical Jacobi
transformation.  The $O$-term in (6.3) is
$-2\sum_{n\ge1}\log(1-e^{-4\pi^2n/t})$.  $\square$

### 6.2 The prime-restricted momentum tower

Now restrict the momentum quantum number $|n|$ to primes: $n=\pm p$.
The single-particle energies are $2\pi p/L$ ($p$ prime), and the
prime-restricted KK partition function is
$$\Xi_{\rm KK}^{P}(t):=\prod_{p}\big(1-e^{-tp}\big)^{-2}
 =\exp\big(2F_1(t)\big),\qquad
 F_\alpha(t):=\sum_p-\log\big(1-e^{-tp^\alpha}\big). \tag{6.4}$$
(If one takes one mode per prime rather than the pair $\pm p$, the exponent
$2$ is replaced by $1$; all constants below are quoted for (6.4).)

**R6.2 (Prime-restricted KK tower asymptotics; PNT).**  For every fixed
$\alpha>0$,
$$F_\alpha(t):=\sum_p-\log\big(1-e^{-tp^\alpha}\big)
 \sim \frac{\Gamma(1/\alpha)\zeta(1+1/\alpha)}{t^{1/\alpha}\log(1/t)},
 \qquad t\downarrow0. \tag{6.5}$$
In particular,
$$F_1(t)\sim\frac{\pi^2/6}{t\log(1/t)},\qquad
F_2(t)\sim\frac{\sqrt\pi\,\zeta(3/2)}{\sqrt t\,\log(1/t)}. \tag{6.6}$$
Consequently,
$$\log\Xi_{\rm KK}^{P}(t)\sim\frac{\pi^2}{3\,t\log(1/t)}
 \qquad(t\downarrow0). \tag{6.7}$$

*Proof.*  $F_\alpha(t)=\int_2^\infty g_t(x)\,d\pi(x)$ with
$g_t(x)=-\log(1-e^{-tx^\alpha})$, a positive decreasing function.  By PNT,
$\pi(x)=\operatorname{Li}(x)+E(x)$ with $E(x)=o(x/\log x)$.  Integration by
parts gives
$$\int_2^\infty g_t\,dE
 =-g_t(2)E(2)+\int_2^\infty E(x)(-g_t'(x))\,dx.$$
The boundary term is $O(\log(1/t))$, negligible compared with the main term
below.  For the integral, $x(-g_t'(x))=t\alpha x^\alpha/(e^{tx^\alpha}-1)$;
after substituting $u=tx^\alpha$,
$\int_2^\infty x(-g_t'(x))\,dx=t^{-1/\alpha}\int_{2^\alpha t}^\infty u^{1/\alpha}(e^u-1)^{-1}du
=O(t^{-1/\alpha})$, and with the extra $1/\log x$ factor it is
$O(t^{-1/\alpha}/\log(1/t))$.  Hence the $E$-contribution is
$o(t^{-1/\alpha}/\log(1/t))$.  For the main term,
$$\int_2^\infty\frac{g_t(x)}{\log x}\,dx
 =t^{-1/\alpha}\int_{2^\alpha t}^\infty
 \frac{-\log(1-e^{-u})\,u^{1/\alpha-1}}{L+\log u}\,du,\qquad L=\log(1/t).$$
As $t\downarrow0$, $L\to\infty$; splitting at a fixed small $\delta$ and
using dominated convergence on $[\delta,\infty)$ gives
$$\int_2^\infty\frac{g_t(x)}{\log x}\,dx
 \sim\frac{t^{-1/\alpha}}{L}\int_0^\infty-\log(1-e^{-u})u^{1/\alpha-1}\,du.$$
Finally,
$$\int_0^\infty-\log(1-e^{-u})u^{1/\alpha-1}\,du
 =\sum_{k\ge1}\frac1k\int_0^\infty e^{-ku}u^{1/\alpha-1}\,du
 =\Gamma(1/\alpha)\zeta(1+1/\alpha).$$
This proves (6.5).  $\square$

The convergence in (6.5) is logarithmically slow because the next term in the
expansion is $O(1/L)$ relative.  `kk_gas.py` §B–C gives numerical evidence:
for $\alpha=1$, $F_1(t)/[\pi^2/(6t\log(1/t))]=1.240,1.237,1.182,1.139,1.123$
at $t=10^{-2},10^{-3},10^{-4},10^{-5},3\times10^{-6}$; for $\alpha=2$, the ratio
$F_2(t)/[\sqrt\pi\zeta(3/2)/(\sqrt t\log(1/t))]$ decreases from $1.379$ at
$t=10^{-4}$ to $1.310$ at $t=10^{-7}$.

**Corollary 6.3 (Prime restriction vs the full tower).**  With the same
convention (6.4),
$$\frac{\log\Xi_{\rm KK}^{P}(t)}{\log\Xi_{\rm KK}(t)}
 \sim\frac1{\log(1/t)}\qquad(t\downarrow0). \tag{6.8}$$
Thus second quantisation of the prime momentum tower has logarithmic
suppression compared with the full KK tower: the full tower has the
exponential Cardy growth $\exp(\pi^2/(3t))$, while the prime-restricted one
has $\exp(\pi^2/(3t\log(1/t)))$.  Neither has a finite-$\beta$ Hagedorn pole
(the products converge for every $t>0$); the prime restriction makes the
small-$t$ singularity of the free energy a factor $1/\log(1/t)$ weaker.
This is consistent with `results/kk-primes.md`: differentiating
$\log\Xi_{\rm KK}^{P}(t)\sim\pi^2/(3t\log(1/t))$ with respect to $\beta$
gives the energy sum behaving as $1/(\beta^2\log(1/\beta))$, the
$\varepsilon^{-2}/\log(1/\varepsilon)$ divergence found there for prime
momenta.  (For $\alpha=2$, the corresponding derivative behaves as
$\beta^{-3/2}/\log(1/\beta)$.)

**R6.4 (Finite prime truncation of the Euler product).**  For $\beta>1$ and
$y\ge2$,
$$\log\zeta(\beta)-\log\Xi_y(\beta)
 =\sum_{p>y}-\log(1-p^{-\beta})
 =\sum_{p>y}p^{-\beta}+O_\beta\big(y^{1-2\beta}\big), \tag{6.9}$$
where $\Xi_y(\beta)=\prod_{p\le y}(1-p^{-\beta})^{-1}$.  By PNT and partial
summation,
$$\sum_{p>y}p^{-\beta}
 =E_1\big((\beta-1)\log y\big)\,(1+o(1))
 \sim\frac{y^{1-\beta}}{(\beta-1)\log y},\qquad y\to\infty. \tag{6.10}$$
*Proof.*  Since $0<p^{-\beta}<1/2$, $-\log(1-x)=x+O(x^2)$; summing
$O(p^{-2\beta})$ over $p>y$ gives $O(y^{1-2\beta})$ (elementary comparison with
$\sum_{n>y}n^{-2\beta}$).  For the main term, write
$\sum_{p>y}p^{-\beta}=\int_y^\infty x^{-\beta}d\pi(x)$ and insert
$\pi(x)=\operatorname{Li}(x)(1+o(1))$; integration by parts and the
substitution $u=(\beta-1)\log x$ give $\int_y^\infty x^{-\beta}dx/\log x
=E_1((\beta-1)\log y)\sim y^{1-\beta}/((\beta-1)\log y)$.  $\square$

**Remark 6.5 (The dictionary).**

| single-particle spectrum | one-particle zeta | Fock partition function | Hagedorn singularity | modular symmetry |
|---|---|---|---|---|
| $\log p$ (primons) | $P(\beta)$ | $\zeta(\beta)$ | $\beta=1$, residue $1$ | $\xi(\beta)=\xi(1-\beta)$ (R5.1) |
| $p$ (prime KK momenta, $\pm$) | $2\sum_p e^{-\beta p}$ | $\Xi_{\rm KK}^P$ (6.4) | none; log grows as $1/(\beta\log(1/\beta))$ | none |
| $p^2$ (prime squared momenta, $\pm$) | $2\sum_p e^{-\beta p^2}$ | $\prod_p(1-e^{-\beta p^2})^{-2}$ | none; log grows as $\beta^{-1/2}/\log(1/\beta)$ | none |
| $n\in\mathbb Z\setminus\{0\}$ (full KK) | $\sum_{n\ne0}e^{-2\pi\beta|n|/L}$ | Dedekind eta (6.2) | none; log grows as $1/\beta$ | $\tau=i\beta/L\mapsto-1/\tau$ |

The table makes precise what second quantisation does and does not repair:
it replaces the prime set by the multiplicative monoid it generates
(all positive integers in the primon case, or all momenta in the KK case),
which restores a functional equation in the temperature variable but changes
the one-particle spectrum; it never restores a geometric T-duality in $L$ for
the prime-restricted tower.

---

## 7. Reproducible numerical certificates

All numbers in this report are produced by the two scripts in this directory.

### 7.1 `kk_primon.py`

`python3 results/kk_primon.py` (mpmath 1.3.0, `mp.dps=80`; numpy for the arrays) prints:

* §1: $P(1.5),P(2),P(3),P(4)$ to 50 digits; $S,C_N,e^{\pm S}$ with the
  rigorous tail bound $3\cdot2^{-K}/K$; the Hagedorn approach table for
  $\beta=1+10^{-2},10^{-4},10^{-6},10^{-8}$; the thermodynamic limits of
  R2.5.
* §2: $C_p(\beta)$ for $p=2,3,5,7$ and $\beta=1.5,2,3$, and the tables of
  $Z_N(\beta)$ with relative errors of the four truncations (3.5),(3.6).
  Sample output (β=2) is in §3.2 above; the table for $\beta=2$ is reproduced
  there.
* §3: the $q$-bounded residues (4.2) for $q=1,2,3,5,10$ at
  $\varepsilon=10^{-4},10^{-6}$, and the exact counts (4.3) for
  $X=10^6,10^7$ and $q=1,2,3$.
* §4: the fractional-part identity (2.1) truncated at $N$ with the rigorous
  bound $|\zeta(\beta)-[\beta/(\beta-1)-\beta I_N]|\le N^{-\beta}$; at
  $\beta=2,N=10^5$, the measured difference is $5.000\times10^{-11}$ against
  the bound $1.000\times10^{-10}$; at $\beta=3,N=10^4$ it is
  $4.998\times10^{-13}$ against $1.000\times10^{-12}$; at
  $\beta=1.5,N=10^6$ it is $5.000\times10^{-10}$ against $1.000\times10^{-9}$.
* §5: the functional equation (5.2) at real/complex points (relative error
  $<5\times10^{-81}$) and the first zero $\rho_1$ with
  $|\zeta(\rho_1)|=5.3\times10^{-81}$.
* §6: the Witt identity (1.5) truncated at $K=40$ for $\beta=1.5,2,3$; the
  differences are below the displayed crude tail bounds (e.g.
  $-6.7\times10^{-27}$ vs $1.3\times10^{-26}$ at $\beta=2$).
* §7: finite prime truncation (R6.4/PNT): the tail
  $\sum_{p>y}p^{-2}$ compared with $E_1(\log y)$ for
  $y=10^2,\dots,10^7$; ratios $0.9939,0.9909,0.9940,0.9982,1.000048,1.000034$.
  (The sum is done in float64; at $y=10^7$ the tail is $5.86\times10^{-9}$
  and the rounding error is $<10^{-15}$.)

### 7.2 `kk_gas.py`

`python3 results/kk_gas.py` (sieve of primes up to $10^7$) prints:

* §A: the full KK identity (6.1)–(6.3); direct product vs modular formula for
  $t=0.5,0.2,0.1,0.05,0.02,0.01$, maximum difference $5.7\times10^{-14}$.
* §B–C: the prime-restricted asymptotics (6.5)–(6.6) for $\alpha=1$ and
  $\alpha=2$ (tables quoted in §6.2).
* §D: the ratio $\log\Xi_{\rm KK}^P/\log\Xi_{\rm KK}$ against
  $1/\log(1/t)$ for $t=10^{-2},\dots,3\times10^{-6}$; the ratio tracks
  $1/\log(1/t)$ with the same $O(1/\log)$ relative correction as in §B.

### 7.3 Tolerances

Unless a rigorous bound is stated (as in §4 of `kk_primon.py`), the decimal
comparisons are computed at 80 decimal digits (`mp.dps=80`); errors of order
$10^{-47}$ in the canonical tables and $10^{-81}$ in the functional-equation
checks are at the rounding floor of that precision.  The sieve computations
in float64 have absolute rounding error of order $10^{-15}$; for the
finite-prime tail at $y=10^7$ (which equals $5.86\times10^{-9}$) this is a
relative error of order $10^{-7}$, well below the six displayed digits, and
at smaller $y$ the relative error is smaller still.

---

## 8. What is new, what is re-derived, and literature status

### 8.1 Status table

| result | status |
|---|---|
| R1.1 Fock trace $\Xi=\prod_p(1-zp^{-\beta})^{-1}=\sum_n z^{\Omega(n)}n^{-\beta}$ | standard/re-derived with proof |
| R1.2 Witt identity $\log\zeta(\beta)=\sum_{k\ge1}P(k\beta)/k$ | standard/re-derived with proof |
| R1.3 Möbius inversion $P(s)=\sum_k\mu(k)\log\zeta(ks)/k$; Newton recursion | standard/re-derived with proof |
| R1.4 singularities at $1/k,\rho/k$; RH $\Leftrightarrow$ $P$ analytic in $1/2<\Re s<1$ | proof here; equivalence folklore (cf. `results/kk-rh.md`) |
| R1.5 natural boundary $\Re s=0$ | classical (Estermann); cited, not reproved |
| R2.1 fractional-part identity for $\zeta(\beta)$ | elementary proof here |
| R2.2 Hagedorn pole at $\beta=1$, residue $1$; elementary proof | re-derivation |
| R2.3 microcanonical $M(E)=\lfloor e^E\rfloor$ | trivial/re-derivation |
| R2.4 $S=\sum_{k\ge2}P(k)/k$; residue multiplier $e^S$ | derived here; constants certified |
| R2.5 thermodynamic limits at $\beta\downarrow1$ | derived here; certified |
| R3.1–R3.2 canonical asymptotics $\sum_{p\le P}C_p p^{-N\beta}+O((P')^{-N\beta})$ | proved here; certified |
| R3.3 Bose condensation in $p=2$ | derived here from R3.2; certified |
| R4.1 $q$-bounded gas $\zeta(\beta)/\zeta((q+1)\beta)$, residue $1/\zeta(q+1)$ | elementary re-derivation; certified |
| R4.2 fermionic fixed-$N$ bounds | elementary proof; no sharp asymptotic claimed |
| R4.3 general Euler transform | standard/re-derived |
| R4.4 no-go and no T-duality | elementary proof here |
| R5.1 functional equation $\xi(\beta)=\xi(1-\beta)$ | classical (Riemann theta proof); numerically certified |
| R5.2 RH equivalences | R1.4 + definition; cf. `results/kk-rh.md` |
| R6.1 Dedekind eta identity for the full KK tower | classical; numerically certified |
| R6.2 PNT asymptotic for prime-restricted KK gas | proved here; certified |
| R6.3 comparison with full KK tower | corollary; certified |
| R6.4 finite prime truncation (6.9)–(6.10) | elementary proof + PNT; certified |

### 8.2 Literature (only items actually checked)

* **Primon gas / quantum number theory.**  B. Julia, *Statistical Theory of
  Numbers*, in *Number Theory and Physics*, Springer Proc. Phys. **47**
  (1990), 276–293, DOI `10.1007/978-3-642-75405-0_30` (Crossref metadata
  checked; the chapter cites Julia, *J. Phys.* **50** (1989) 1371, and
  Spector's Utrecht preprint THU-88/41).  D. Spector, *Supersymmetry and the
  Möbius inversion function*, Comm. Math. Phys. **127** (1990), 239–252,
  DOI `10.1007/BF02096755`; D. Spector, *Duality, partial supersymmetry, and
  arithmetic number theory*, J. Math. Phys. **39** (1998), 1919–1927,
  DOI `10.1063/1.532269` (Crossref metadata checked).  R. Hagedorn,
  *Statistical thermodynamics of strong interactions at high energies*,
  Nuovo Cimento Suppl. **3** (1965), 147 (cited in Julia 1990).
* **Bost–Connes system.**  J.-B. Bost and A. Connes, *Hecke algebras, type
  III factors and phase transitions with spontaneous symmetry breaking in
  number theory*, Selecta Math. (N.S.) **1** (1995), 411–457,
  DOI `10.1007/BF01589495` (bibliographic data checked; the partition
  function is $\zeta(\beta)$ and the phase transition is at $\beta=1$).
* **Prime zeta analytic structure.**  The Möbius/log-$\zeta$ representation
  and the natural boundary $\Re s=0$ are classical; see E. Landau and
  A. Walfisz (1920) and G. Dahlquist, *On the analytic continuation of
  Eulerian products*, Ark. Mat. **1** (1951), 533–554, as listed in
  MathWorld's *Prime Zeta Function* entry (fetched; the entry also lists
  Fröberg 1968 and Cohen 2000).  We have not reproved Estermann's natural
  boundary theorem here; the elementary singularities at $1/k$ and $\rho/k$
  are proved in R1.4.
* **Functional equation / theta modularity.**  Classical Riemann–Jacobi
  theory (theta transformation, Dedekind eta); used in R5.1 and R6.1 and
  checked numerically.

### 8.3 Honest novelty statement

The ingredients R1.1–R1.3 and R4.1 are standard primon-gas/Euler-product
material (Julia, Spector, Bost–Connes); the analytic structure in R1.4 is
standard and appears in `results/kk-rh.md`.  The sharp forms that we have not
found in the existing notes and that are proved here are:

1. the explicit fixed-$N$ canonical expansion (3.4) with constants
   $C_p(\beta)$ and the geometric error $O((P')^{-N\beta})$;
2. the exact Hagedorn residue multiplier $e^S$ in (2.9), with
   $S=\sum_{k\ge2}P(k)/k=0.31571845\ldots$;
3. the elementary fractional-part identity (2.1) and its use to make the
   Hagedorn pole and the constant $\gamma$ explicit;
4. the $q$-bounded gas identity and residue $1/\zeta(q+1)$ (4.1)–(4.3);
5. the PNT asymptotic (6.5) for the prime-restricted KK momentum tower and
   its comparison (6.8) with the full Dedekind-eta tower.

These are modest, self-contained additions; the numerical certificates in §7
are reproducible and all constants quoted in the text are printed by the two
scripts.

---

## Appendix A. Rigorous tail bounds used in the numerics

* $\sum_{k>K}P(k)/k\le 3\cdot2^{-K}/K$: for $k\ge2$,
  $P(k)\le\sum_{n\ge2}n^{-k}\le2^{-k}+\int_2^\infty x^{-k}dx
  =2^{-k}(1+2/(k-1))\le3\cdot2^{-k}$.
* Fractional-part truncation: for $N\ge1$, $\beta>1$,
  $$0\le\int_N^\infty\{x\}x^{-\beta-1}dx\le\int_N^\infty x^{-\beta-1}dx
   =\frac{N^{-\beta}}{\beta},$$
  hence $|\zeta(\beta)-[\beta/(\beta-1)-\beta I_N]|\le N^{-\beta}$.
* Finite-prime truncation: under PNT and partial summation, for $\beta>1$
  and $y\ge2$,
  $$\sum_{p>y}p^{-\beta}
   =\int_y^\infty\frac{x^{-\beta}}{\log x}\,dx\,(1+o(1))
   =E_1((\beta-1)\log y)\,(1+o(1)),$$
  with $E_1(u)=\int_u^\infty e^{-v}v^{-1}dv$ obtained by
  $u=(\beta-1)\log x$; this is the comparison used in `kk_primon.py` §7.
* The inclusion–exclusion error in (4.3) is
  $O(X^{1/(q+1)})$ because
  $\sum_{d>X^{1/(q+1)}}d^{-(q+1)}=O(X^{-q/(q+1)})$ and
  $\sum_{d\le X^{1/(q+1)}}1=O(X^{1/(q+1)})$.

