# Value distribution of the prime zeta function on vertical lines

**Member m1, swarm `smxut12bf`.**  This report studies the *values* taken by the
prime zeta function

$$P(s)=\sum_{p\ \text{prime}} p^{-s}$$

on the vertical lines $\Re s=\sigma>1$ where the Dirichlet series converges
absolutely: how large $|P|$ can be, how the values are distributed as $t$
varies, and what that implies for the zeros of $P$ in $\Re s>1$.

**Files** (all in `results/`):

| file | content |
|---|---|
| `results/kk-prime-zeta-value-distribution.md` | this report |
| `vd_certificates.py` | the numerical certificates C1–C9 (run: `python3 results/vd_certificates.py`, ≈ 190 s) |
| `vd_zeros.py` | zeros of $P$ in $\Re s>1$, Newton refinement + argument principle |
| `vd_fast.py` | vectorised evaluator of $P(\sigma+it)$ (Euler–Maclaurin $\zeta$, prime tails) |
| `vd_lib.py` | 30-digit $P(s)$ from the Möbius–$\log\zeta$ series; Möbius sieve |
| `vd_moments_symbolic.py` | symbolic moments of the Steinhaus series (sympy) |
| `kk_vd_certificates_output.txt` | the printed output of `vd_certificates.py` |

Nothing in `results/` (the repository's notes) was modified.  Where this report
uses earlier notes it says so; every number quoted below is reproduced by the
scripts in this directory.

---

## 0. Summary of results

| # | statement (precise form in §2) | status |
|---|---|---|
| **R1** | $\{\log p\}$ is $\mathbb Q$-linearly independent; the flow $t\mapsto (p^{-it})_{p}$ is dense in $\mathbb T=\prod_p S^1$ | proved |
| **R2** | $t\mapsto P(\sigma+it)$ is Bohr almost periodic with spectrum $\{\log p\}$; exact finite-$T$ mean square $\frac1T\int_0^T|P(\sigma+it)|^2dt=P(2\sigma)+2\sum_{p<q}(pq)^{-\sigma}\frac{\sin(T\log(q/p))}{T\log(q/p)}$ | proved |
| **R3** | $\overline{\{P(\sigma+it):t\in\mathbb R\}}=\{z\in\mathbb C:\ r_\sigma\le |z|\le P(\sigma)\}$ with $r_\sigma=\max(0,\,2^{1-\sigma}-P(\sigma))$ | proved |
| **R4** | value distribution of $P(\sigma+i\cdot)$ $=$ law of the Steinhaus series $Z_\sigma=\sum_p p^{-\sigma}e^{i\theta_p}$, $\theta_p$ iid uniform; support $=$ the annulus of R3; rotation invariant, $\arg$ uniform and independent of the modulus | proved |
| **R5** | moments: $E|Z_\sigma|^{2k}=\sum_{n\ge1}a_k(n)^2 n^{-2\sigma}$, generating function $\sum_k E|Z_\sigma|^{2k}u^k/(k!)^2=\prod_p I_0(2\sqrt u\,p^{-\sigma})$, characteristic function $E\,e^{i\Re(\bar\xi Z_\sigma)}=\prod_p J_0(|\xi|p^{-\sigma})$; $E|Z|^2=P(2\sigma)$, $E|Z|^4=2P(2\sigma)^2-P(4\sigma)$, $E|Z|^6=6P(2\sigma)^3-9P(2\sigma)P(4\sigma)+4P(6\sigma)$ | proved (sympy in `vd_moments_symbolic.py`) |
| **R6** | $\nu_\sigma$ has a $C^\infty$ density on $\mathbb C$; in particular no atoms | proved |
| **R7** | spikes: $|P(\sigma+it)|\le P(\sigma)$ with equality iff $t=0$; $\nu_\sigma(|z|\ge V)\le P(2\sigma)/V^2$; $P(\sigma)=\log\frac1{\sigma-1}+B+o(1)$ while $P(2\sigma)\to P(2)=0.4522474200\ldots$; limit law $\nu_\sigma\Rightarrow\nu_1$ as $\sigma\downarrow1$ with characteristic function $\prod_pJ_0(|\xi|/p)$ and $\operatorname{supp}\nu_1=\mathbb C$ | proved |
| **R8** | $P$ is zero-free in $\Re s\ge\sigma_*=1.77954465354699411644589878696\ldots$, the unique root of $P(\sigma)=2^{1-\sigma}$; $P$ **has** zeros in $1<\Re s<\sigma_*$: exactly four in $1.005\le\Re s\le 1.78,\ 0<\Im s\le80$, all simple | proved + certified |
| **R9** | $\lim_T\frac1{2T}\int_{-T}^TP(\sigma+i(t+\tau))\overline{P(\sigma+it)}\,dt=P(2\sigma+i\tau)$; the spectral measure of $t\mapsto P(\sigma+it)$ is the atomic measure $\sum_p p^{-2\sigma}\delta_{\log p}$ | proved |
| **R10** | numerical certificates C1–C9, reproducible | §3 |

---

## 1. Setting, notation, and the Kaluza–Klein reading

Let $P(s)=\sum_p p^{-s}$ ($p$ runs over the primes).  The series converges
absolutely and uniformly on compact subsets of $\{\Re s>1\}$ and defines a
holomorphic function there.  We write

$$\sigma=\Re s,\qquad t=\Im s,\qquad \lambda_p=\log p,\qquad a_p=p^{-\sigma},$$

so that, for $\sigma>1$,

$$P(\sigma+it)\;=\;\sum_p a_p\,e^{-it\lambda_p}. \tag{1.1}$$

Two identities from `results/kk-rh.md` (eq. (1) there) will be used:

$$\log\zeta(s)=\sum_{k\ge1}\frac{P(ks)}{k},\qquad
P(s)=\log\zeta(s)-\sum_{k\ge2}\frac{P(ks)}{k}\qquad(\Re s>1). \tag{1.2}$$

Also $P(\sigma)>0$ for real $\sigma>1$ and (certificate C2b; `results/kk-rh.md` §2)

$$P(\sigma)=-\log(\sigma-1)+B+o(1)\quad(\sigma\downarrow1),\qquad
B=-\sum_{k\ge2}\frac{P(k)}{k}=-0.31571845205389007682\ldots\;=\;B_1-\gamma, \tag{1.3}$$

with $B_1=0.2614972128\ldots$ the Meissel–Mertens constant.

**KK reading.** In the notation of the problem statement (and
`results/kk-primes.md`, §2–3) the prime-restricted Kaluza–Klein tower on a
circle has spectral zeta $P(2s)$ and "energies" $E_p=\log p$ (the primon
energies of `results/kk-modular.md`).  The
function (1.1) is the Laplace–Fourier transform of the prime energy-level
measure with complex inverse temperature $s=\sigma+it$:

$$P(\sigma+it)=\sum_p e^{-\sigma E_p}e^{-itE_p}.$$

The question studied here is: *as the chemical potential $t$ varies at fixed
inverse temperature $\sigma>1$, what is the distribution of the partition
function $P(\sigma+it)$?*  The answer (R3, R4) is a completely explicit law: it
is the law of the random Euler product $\sum_p p^{-\sigma}e^{i\theta_p}$ with
independent uniform phases.  The phases are "independent" precisely because
unique factorisation makes the frequencies $\log p$ rationally independent
(R1).

What is *not* in the earlier notes: the notes analyse the continuation of $P$
to $\Re s\le1$ and its singularities; the vertical-line statistics studied
here (R1–R9) are independent of that and hold entirely inside the region of
absolute convergence.

---

## 2. Proofs

### R1 (rational independence and Kronecker density)

**Lemma R1.** (i) The numbers $\{\lambda_p=\log p\}$ are $\mathbb Q$-linearly
independent.  (ii) Let $p_1,\dots,p_m$ be distinct primes and
$\theta_1,\dots,\theta_m\in\mathbb R$.  For every $\varepsilon>0$ there is
$t\in\mathbb R$ with $\operatorname{dist}(t\log p_j-\theta_j,2\pi\mathbb Z)<\varepsilon$
for $j=1,\dots,m$.  (iii) The curve $t\mapsto(p^{-it})_{p}$ is dense in
$\mathbb T:=\prod_p S^1$ (product topology).

*Proof.* (i) If $\sum_{p\in S}n_p\log p=0$ with $n_p\in\mathbb Z$ and $S$
finite, then $\prod_{p\in S}p^{n_p}=1$, hence all $n_p=0$ by unique
factorisation of $\mathbb Z$.  (ii) is Kronecker's theorem, whose hypothesis is
exactly (i) applied to the finitely many $\log p_j$.  (iii) A basic open set
of $\mathbb T$ prescribes the coordinates of finitely many primes; (ii)
produces $t$ meeting the prescription. $\square$

### R2 (Bohr almost periodicity, spectrum, and the exact mean square)

**Theorem R2.** Fix $\sigma>1$.  (a) $f_\sigma(t):=P(\sigma+it)$ is a Bohr
almost periodic function on $\mathbb R$: for every $\varepsilon>0$ there is a
trigonometric polynomial $T$ with $\sup_t|f_\sigma(t)-T(t)|<\varepsilon$.
(b) The Bohr spectrum of $f_\sigma$ (the set of frequencies with non-zero Bohr
coefficient $\lim_T\frac1{2T}\int_{-T}^Tf_\sigma(t)e^{-i\lambda t}dt$) is
exactly $\{\lambda_p:p\ \text{prime}\}$, with coefficients $a_p=p^{-\sigma}$;
the constant term is $0$ (in particular $1$ is not prime).
(c) For every $T>0$,

$$\frac1T\int_0^T|P(\sigma+it)|^2\,dt
=P(2\sigma)+2\sum_{p<q}(pq)^{-\sigma}\,\frac{\sin\bigl(T\log(q/p)\bigr)}{T\log(q/p)}. \tag{2.1}$$

Consequently $\lim_T\frac1T\int_0^T|P(\sigma+it)|^2dt=P(2\sigma)$.

*Proof.* (a) With $P_X(t)=\sum_{p\le X}p^{-\sigma}e^{-it\lambda_p}$ one has
$\sup_t|f_\sigma(t)-P_X(t)|\le\sum_{p>X}p^{-\sigma}\to0$ as $X\to\infty$, and
$P_X$ is a trigonometric polynomial.  (b) For a single frequency
$\lambda=\sum_j n_j\lambda_{p_j}$ ($n_j\in\mathbb Z$, finite),
$$\lim_{T}\frac1{2T}\int_{-T}^T e^{-it\lambda}\,dt=\delta_{\lambda,0},$$
and $\lambda=0$ forces all $n_j=0$ by Lemma R1, so the Bohr coefficient at
$\lambda_p$ is $a_p$ and every other non-zero coefficient vanishes; the
constant term is the coefficient of $1$, which is absent from (1.1).
(c) $|P(\sigma+it)|^2=\sum_{p,q}(pq)^{-\sigma}e^{-it\log(p/q)}$ converges
uniformly in $t$ (its terms are summable with sum $P(\sigma)^2$), so termwise
integration is legitimate:

$$\frac1T\int_0^T e^{-it\log(p/q)}dt=
\begin{cases}1,&p=q,\\[2mm] \dfrac{1-e^{-iT\log(p/q)}}{i\log(p/q)},&p\ne q.\end{cases}$$

Pairing $(p,q)$ with $(q,p)$ and writing $p<q$: with $\mu=\log(q/p)>0$ the two
terms give $(pq)^{-\sigma}\bigl[\frac{e^{iT\mu}-1}{i\mu}+\frac{e^{-iT\mu}-1}{-i\mu}\bigr]
=2(pq)^{-\sigma}\frac{\sin(T\mu)}{\mu}$; dividing by $T$ gives (2.1). $\square$

### R3 (the closure of the range is an annulus)

**Theorem R3.** For $\sigma>1$, put $r_\sigma:=\max\bigl(0,\,2^{1-\sigma}-P(\sigma)\bigr)$.
Then

$$\overline{\{P(\sigma+it):t\in\mathbb R\}}\;=\;A_\sigma:=\{z\in\mathbb C:\ r_\sigma\le|z|\le P(\sigma)\}. \tag{2.2}$$

In particular $\sup_t|P(\sigma+it)|=P(\sigma)$, and the supremum is attained
only at $t=0$.

*Proof.* Define $\Phi:\mathbb T\to\mathbb C$, $\Phi(w)=\sum_p p^{-\sigma}w_p$;
the series converges uniformly (its terms have sum $P(\sigma)$), so $\Phi$ is
continuous.  By Lemma R1(iii) and continuity, the closure of the range is
$\Phi(\mathbb T)$.

$\Phi(\mathbb T)$ is compact and rotation invariant in the sense
$\Phi(e^{i\theta}w)=e^{i\theta}\Phi(w)$ for $(e^{i\theta}w)_p:=e^{i\theta}w_p$.
$\mathbb T$ is connected (a product of circles), hence so is $\Phi(\mathbb T)$.
A compact connected rotation-invariant subset of $\mathbb C$ is a closed
annulus $\{z:r\le|z|\le R\}$ (the moduli form a compact interval, and every
circle of that modulus is wholly in the set).  Here $R=\max_{w\in\mathbb T}|\Phi(w)|\le\sum_p p^{-\sigma}=P(\sigma)$,
with equality at $w\equiv1$, so $R=P(\sigma)$.

For the inner radius, the triangle inequality gives, for every $w\in\mathbb T$,

$$|\Phi(w)|\ \ge\ |2^{-\sigma}w_2|-\Bigl|\sum_{p\ge3}p^{-\sigma}w_p\Bigr|\ \ge\ 2^{-\sigma}-\sum_{p\ge3}p^{-\sigma}=2^{1-\sigma}-P(\sigma).$$

If $2^{1-\sigma}\ge P(\sigma)$, the choices $w_2=1$, $w_p=-1\ (p\ge3)$ give
$\Phi(w)=2^{1-\sigma}-P(\sigma)$, so $r=2^{1-\sigma}-P(\sigma)$.  If
$2^{1-\sigma}<P(\sigma)$, then $\Phi$ takes a positive value at $w\equiv1$ and
a negative value at $w_2=1,\,w_p=-1$, so by connectedness $0\in\Phi(\mathbb T)$
and $r=0$.

Finally, $|\Phi(w)|\le P(\sigma)$ with equality iff all phases $w_p$ coincide
with $\arg \Phi(w)$; for a point of the curve, $w_p=p^{-it}$, so equality at
$t$ forces $t(\log p-\log q)\in2\pi\mathbb Z$ for all primes $p,q$; by Lemma
R1(i) this gives $t=0$. $\square$

### R4 (the value distribution is the Steinhaus law)

Let $\theta_p$ ($p$ prime) be independent random variables, each uniform on
$[-\pi,\pi]$.  Since $\sum_p p^{-2\sigma}=P(2\sigma)<\infty$, the series
$Z_\sigma:=\sum_p p^{-\sigma}e^{i\theta_p}$ converges almost surely and in
$L^2$ (Kolmogorov).  Let $\nu_\sigma$ be its law on $\mathbb C$.

**Theorem R4.** Fix $\sigma>1$.  For every bounded continuous
$F:\mathbb C\to\mathbb C$,

$$\lim_{T\to\infty}\frac1{2T}\int_{-T}^{T}F\bigl(P(\sigma+it)\bigr)\,dt
\;=\;\mathbb E\,F(Z_\sigma). \tag{2.3}$$

In particular the empirical measures $\nu_\sigma^{(T)}:=\frac1{2T}\int_{-T}^TF\ \delta_{P(\sigma+it)}\,dt$
converge weakly to $\nu_\sigma$, and
$\operatorname{supp}\nu_\sigma=A_\sigma$ with $A_\sigma$ from (2.2).

*Proof.* (i) *Finite truncation.*  Fix $X>0$ and let $p_1,\dots,p_m$ be the
primes $\le X$; write $\Phi_X(w)=\sum_{j=1}^mp_j^{-\sigma}w_j$.  Weyl's
criterion for the flow $t\mapsto(p_1^{-it},\dots,p_m^{-it})$ on $\mathbb T^m$
says that it is uniformly distributed, i.e.
$\frac1{2T}\int_{-T}^TG(p_1^{-it},\dots,p_m^{-it})dt\to\int_{\mathbb T^m}G\,dw$
for every continuous $G$; by Weyl's criterion this follows from
$\lim_T\frac1T\int_{-T}^Te^{-it\sum n_j\lambda_{p_j}}dt=\delta_{\sum n_j\lambda_{p_j},0}$,
which is Lemma R1(i).  Applying this to $G=F\circ\Phi_X$ gives

$$\lim_{T\to\infty}\frac1{2T}\int_{-T}^TF(P_X(t))\,dt
=\int_{\mathbb T^m}F\Bigl(\sum_{j\le m}a_{p_j}w_j\Bigr)dw
=\mathbb E\,F\Bigl(\sum_{p\le X}a_pe^{i\theta_p}\Bigr). \tag{2.4}$$

(ii) *Tail.*  $\sup_t|P(\sigma+it)-P_X(t)|\le\sum_{p>X}a_p=:\varepsilon_X\to0$.
For bounded uniformly continuous $F$ with modulus $\omega_F$:
$|F(P)-F(P_X)|\le\omega_F(\varepsilon_X)$ pointwise, so
$\bigl|\frac1{2T}\int_{-T}^TF(P)-\frac1{2T}\int_{-T}^TF(P_X)\bigr|\le\omega_F(\varepsilon_X)$
uniformly in $T$.

(iii) *Limit of the random sums.*
$\sum_{p\le X}a_pe^{i\theta_p}\to Z_\sigma$ a.s. and $F$ is bounded and
continuous, so $\mathbb E F(\sum_{p\le X}a_pe^{i\theta_p})\to\mathbb E F(Z_\sigma)$
by dominated convergence.

Combining (i)–(iii): first $T\to\infty$, then $X\to\infty$, gives (2.3) after
$\omega_F(\varepsilon_X)\to0$.  Arbitrary bounded continuous $F$ are handled
by approximating from above and below by uniformly continuous functions
(standard).  Finally the support of $\nu_\sigma$ is the closure of the range:
by (2.3) with $F$ supported off $A_\sigma$ one gets $\nu_\sigma(A_\sigma)=1$
from R3, and every open set meeting $A_\sigma$ has positive $\nu_\sigma$-measure
by (2.4) plus R3: if $U$ is open and meets $A_\sigma$, then $U$ meets
$\Phi_X(\mathbb T^m)$ for all large $X$ (since $\Phi_X\to\Phi$ uniformly on
$\mathbb T$), and for such $X$ the law $\nu^{(X)}$ of $\sum_{p\le X}a_pe^{i\theta_p}$
has support $\Phi_X(\mathbb T^m)$ and hence gives $U$ positive mass; by the
portmanteau theorem (for the weak convergence $\nu^{(X)}\Rightarrow\nu_\sigma$
which follows from $Z^{(X)}\to Z_\sigma$ in $L^2$) we get
$\nu_\sigma(U)\ge\limsup_X\nu^{(X)}(U)>0$. $\square$

**Corollary R4' (rotation invariance).**  $\nu_\sigma$ is invariant under
$z\mapsto e^{i\vartheta}z$, hence in polar coordinates
$\nu_\sigma=\frac{d\vartheta}{2\pi}\otimes\mathrm{law}(|Z_\sigma|)$:
asymptotically $\arg P(\sigma+it)$ is uniform on the circle and independent of
$|P(\sigma+it)|$.

*Proof.*  Adding a common $\vartheta$ to all phases $\theta_p$ does not change
the law of $Z_\sigma$, so $e^{i\vartheta}Z_\sigma$ has law $\nu_\sigma$; a
rotation invariant finite measure on $\mathbb C$ is of the form
$\frac{d\vartheta}{2\pi}\otimes\rho$, where $\rho$ is the law of
$|Z_\sigma|$. $\square$

### R5 (moments, generating function, characteristic function)

For $k\ge1$ let $a_k(n)$ be the number of ordered factorisations of $n$ into
exactly $k$ primes, counted with multiplicity: $a_k(n)=k!/\prod_p m_p(n)!$ if
$\Omega(n)=\sum_p m_p(n)=k$, and $a_k(n)=0$ otherwise.

**Theorem R5.** Let $\sigma>1$.  (i) $\mathbb E[Z_\sigma^m\bar Z_\sigma^n]=0$
unless $m=n$; in particular $\mathbb E Z_\sigma^m=0$ for $m\ge1$.
(ii) For $k\ge1$

$$\mathbb E|Z_\sigma|^{2k}=\sum_{\substack{(m_p)_p\ge0\\ \sum_p m_p=k}}
\Bigl(\frac{k!}{\prod_p m_p!}\Bigr)^2\prod_p p^{-2\sigma m_p}
\;=\;\sum_{n\ge1}a_k(n)^2\,n^{-2\sigma}. \tag{2.5}$$

(iii) As formal power series in $u$,

$$\sum_{k\ge0}\frac{\mathbb E|Z_\sigma|^{2k}}{(k!)^2}u^k
=\prod_p I_0\bigl(2\sqrt u\,p^{-\sigma}\bigr)
=\exp\Bigl(\sum_{j\ge1}c_jP(2j\sigma)u^j\Bigr),\qquad
\log I_0(2\sqrt u)=\sum_{j\ge1}c_ju^j, \tag{2.6}$$

with $c_1=1,\ c_2=-\tfrac14,\ c_3=\tfrac19,\ c_4=-\tfrac{11}{192},\dots$
(iv) $\mathbb E|Z_\sigma|^2=P(2\sigma)$,
$\mathbb E|Z_\sigma|^4=2P(2\sigma)^2-P(4\sigma)$,
$\mathbb E|Z_\sigma|^6=6P(2\sigma)^3-9P(2\sigma)P(4\sigma)+4P(6\sigma)$.
In particular
$\operatorname{Var}(|Z_\sigma|^2)=\mathbb E|Z_\sigma|^4-(\mathbb E|Z_\sigma|^2)^2
=P(2\sigma)^2-P(4\sigma)=\sum_{p\ne q}(pq)^{-2\sigma}$.
(v) For $\xi\in\mathbb C$,

$$\mathbb E\,e^{\,i\Re(\bar\xi Z_\sigma)}\;=\;\prod_p J_0\bigl(|\xi|\,p^{-\sigma}\bigr). \tag{2.7}$$

(vi) (Numerical form of (2.3) for $F(z)=z^m\bar z^n$.)  The identities
$\lim_T\frac1{2T}\int_{-T}^{T}|P(\sigma+it)|^{2}dt=P(2\sigma)$ and the
corresponding fourth- and sixth-moment limits hold.

*Proof.* (i) Expanding both factors, $\mathbb E[Z_\sigma^m\bar Z_\sigma^n]$
is the sum over multiplicity vectors $(m_p),(n_p)$ with $\sum_pm_p=m$,
$\sum_pn_p=n$ of $\prod_p a_p^{m_p+n_p}\,\mathbb E\,e^{i\sum_p(m_p-n_p)\theta_p}$.
The expectation is $1$ if $m_p=n_p$ for every $p$ and $0$ otherwise (the
$\theta_p$ are independent uniform); the constraint $m_p=n_p$ forces
$m=\sum_pm_p=\sum_pn_p=n$.  Hence $\mathbb E[Z^m\bar Z^n]=0$ for $m\ne n$,
and for $m=n\ge1$ it equals $\mathbb E|Z|^{2n}$, computed in (ii).  In
particular $\mathbb E Z^m=\mathbb E[Z^m\bar Z^0]=0$ for $m\ge1$.
(ii) Expanding $|Z_\sigma|^{2k}=\sum_{p_1,\dots,p_k}\sum_{q_1,\dots,q_k}\prod_i a_{p_i}a_{q_i}e^{i(\sum_i\theta_{p_i}-\sum_i\theta_{q_i})}$
and taking expectations leaves exactly the pairs whose multiplicity
functions agree, $(m_p)_p$ with $\sum_pm_p=k$; for a fixed multiplicity
vector the number of ordered $k$-tuples realising it is $k!/\prod_pm_p!$,
and both the $p$-tuple and the $q$-tuple range over these, giving (2.5).  The
second form in (2.5) follows since $\prod_p p^{-2\sigma m_p}=n^{-2\sigma}$
with $n=\prod_pp^{m_p}$ and $a_k(n)=k!/\prod_pm_p!$.
(iii) $\sum_k\frac{u^k}{(k!)^2}\sum_{\sum m_p=k}(\frac{k!}{\prod m_p!})^2\prod_px_p^{m_p}
=\sum_{(m_p)}\prod_p\frac{(ux_p)^{m_p}}{(m_p!)^2}=\prod_p\sum_{m\ge0}\frac{(ux_p)^m}{(m!)^2}
=\prod_pI_0(2\sqrt{ux_p})$ with $x_p=p^{-2\sigma}$, using
$I_0(2\sqrt y)=\sum_{m\ge0}y^m/(m!)^2$.  Taking logarithms gives the second
form.  (iv) Expand $\exp(\sum_jc_jP(2j\sigma)u^j)$ to order $u^k$ and multiply
by $(k!)^2$; this is done symbolically in `vd_moments_symbolic.py`.
(v) The phases are independent, so the expectation factorises:
$\mathbb E\,e^{i\Re(\bar\xi p^{-\sigma}e^{i\theta_p})}=\frac1{2\pi}\int_0^{2\pi}e^{i|\xi|p^{-\sigma}\cos\theta}d\theta=J_0(|\xi|p^{-\sigma})$.
(vi) is the specialisation of (2.3) to $F(z)=|z|^{2k}$, cf. certificate C4. $\square$

### R6 (the value distribution has a $C^\infty$ density)

**Theorem R6.** For every $\sigma>1$ the measure $\nu_\sigma$ is absolutely
continuous with respect to planar Lebesgue measure, with a $C^\infty$ density
$f_\sigma$; in particular $\nu_\sigma$ has no atoms.

*Proof.* By (2.7) the characteristic function of $\nu_\sigma$ is
$\varphi_\sigma(\xi)=\prod_pJ_0(|\xi|p^{-\sigma})$.  Use the standard bound
$|J_0(x)|\le\min(1,\,C x^{-1/2})$ ($x>0$, e.g. $C=\sqrt{2/\pi}$).  Fix
$|\xi|=R$ large and put $Y=R^{1/(2\sigma)}$, so that $|J_0(Rp^{-\sigma})|\le CR^{-1/4}$
for every prime $p\le Y$ (indeed $Rp^{-\sigma}\ge R^{1/2}$ there).  Hence

$$|\varphi_\sigma(\xi)|\ \le\ \prod_{p\le Y}C R^{-1/4}\ \le\ \bigl(CR^{-1/4}\bigr)^{\pi(Y)}
\;=\;\exp\Bigl(-\tfrac14\pi(Y)\log R+O(\pi(Y))\Bigr), \tag{2.8}$$

and $\pi(Y)\sim Y/\log Y=R^{1/(2\sigma)}/(2\sigma\log R)\to\infty$.  Thus
$|\varphi_\sigma(\xi)|=O(|\xi|^{-N})$ for every $N$, so $\varphi_\sigma\in L^1(\mathbb R^2)$
and $\xi\mapsto|\xi|^k\varphi_\sigma(\xi)$ is integrable for every $k$.  Fourier
inversion gives a density

$$f_\sigma(z)=\frac1{(2\pi)^2}\int_{\mathbb R^2}e^{-i\langle\xi,z\rangle}\varphi_\sigma(\xi)\,d\xi
\in C^\infty(\mathbb C). \qquad\square$$

*Remark.* By R4, $\operatorname{supp}\nu_\sigma=A_\sigma$; hence
$\nu_\sigma(\{|z|\le r\})>0\iff r>r_\sigma$.  Because $\nu_\sigma$ has a
density, $\nu_\sigma(\{|z|=r\})=0$, so the portmanteau theorem upgrades
(2.3) to: for $\sigma\le\sigma_*$ (where $0\in A_\sigma$) and every $r>0$,
the set $\{t\in\mathbb R:|P(\sigma+it)|<r\}$ has asymptotic density
$\nu_\sigma(\{|z|<r\})>0$.  Combined with R6 this says: for
$\sigma\le\sigma_*$ (see R8) $f_\sigma$ is positive somewhere in every
neighbourhood of $0$, i.e. $P(\sigma+it)$ comes arbitrarily close to $0$ on a
set of positive density; the density has a zero-free disc $|z|<r_\sigma$ when
$\sigma>\sigma_*$.

### R7 (spikes: maximal size versus variance)

**Theorem R7.** Let $\sigma>1$.

(a) $|P(\sigma+it)|\le P(\sigma)$ for all $t$, with equality iff $t\in\{0\}$.

(b) For every $V>0$,
$$\nu_\sigma(\{z:|z|\ge V\})\le\frac{P(2\sigma)}{V^2}=\frac{\mathbb E|Z_\sigma|^2}{V^2};$$
and for $0<V<P(\sigma)$ the left-hand side is $>0$.

(c) $\sup_{t\in\mathbb R}|P(\sigma+it)|=P(\sigma)=\log\frac1{\sigma-1}+B+o(1)$
as $\sigma\downarrow1$, whereas $\mathbb E|Z_\sigma|^2=P(2\sigma)\to P(2)=0.4522474200\ldots$
stays bounded.  So the extreme values escape to $+\infty$ while the variance
stays bounded; quantitatively (Chebyshev) the asymptotic frequency of spikes
of height $\ge V$ is $O(V^{-2})$, uniformly in $\sigma>1$.

(d) (Limit law as $\sigma\downarrow1$.)  The family $\{\nu_\sigma\}_{\sigma>1}$
is tight and $\nu_\sigma\Rightarrow\nu_1$ weakly, where $\nu_1$ is the law
of the almost-surely convergent random series
$Z_1=\sum_p p^{-1}e^{i\theta_p}$; equivalently
$$\int e^{i\Re(\bar\xi z)}\,d\nu_1(z)=\prod_pJ_0\bigl(|\xi|/p\bigr),\qquad \xi\in\mathbb C . \tag{2.7'}$$
Moreover $\operatorname{supp}\nu_1=\mathbb C$: the limit law is spread over
the whole plane, although every single $\nu_\sigma$ has bounded support.

*Proof.* (a) is contained in the proof of R3 (triangle inequality and Lemma
R1(i)).  (b) is Chebyshev's inequality applied to $|Z_\sigma|^2$ using
$\mathbb E|Z_\sigma|^2=P(2\sigma)$ from R5(iv); the strict positivity follows
from R4/R3 because the open set $\{|z|>V\}$ meets $A_\sigma$ whenever
$V<P(\sigma)$ — indeed $P(\sigma)\in A_\sigma$ — and $\operatorname{supp}\nu_\sigma=A_\sigma$.
(c) is (1.3) together with $P(2\sigma)\le P(2)$ (monotonicity of $P$ on the
real axis).  (d) By R5(v) the characteristic function of $\nu_\sigma$ is
$\varphi_\sigma(\xi)=\prod_pJ_0(|\xi|p^{-\sigma})\to\prod_pJ_0(|\xi|/p)$
for each fixed $\xi$, because $|1-J_0(x)|\le x^2/4$ gives
$\sum_p|1-J_0(|\xi|p^{-\sigma})|\le\frac{|\xi|^2}{4}P(2\sigma)<\infty$
while $p^{-\sigma}\to p^{-1}$; the limit is continuous at $\xi=0$ with value
$1$, so by Lévy's continuity theorem it is the characteristic function of a
probability measure $\nu_1$, and $\nu_\sigma\Rightarrow\nu_1$.  Tightness
follows from Chebyshev as in (b) (the second moments are bounded by $P(2)$).
Finally $\operatorname{supp}\nu_1=\mathbb C$: by the portmanteau theorem
$\nu_1(U)\ge\limsup_{\sigma\downarrow1}\nu_\sigma(U)>0$ for every open
$U$ that meets $A_\sigma$ for all $\sigma$ close to $1$, i.e. for every
non-empty open set (take $\sigma<\sigma_*$ so that $A_\sigma$ contains
$\{|z|\le2\}$). $\square$

*Numerical content.* Certificate C9 compares the empirical frequency
$\frac1T\operatorname{meas}\{t\in[0,T]:|P(\sigma+it)|\ge V\}$ with the bound
$P(2\sigma)/V^2$: at $\sigma=1.5$, $V=0.75$: frequency $0.00028$ against bound
$0.31069$; at $\sigma=2$, $V=0.4$: $0.02253$ against $0.48121$.

### R8 (zero-free half-plane, and zeros in $\Re s>1$)

**Theorem R8.** (a) Let $\sigma_*\in(1,\infty)$ be the unique solution of
$P(\sigma)=2^{1-\sigma}$.  Then $P(s)\ne0$ for every $s$ with $\Re s\ge\sigma_*$.
Numerically

$$\sigma_*=1.77954465354699411644589878696\ldots,\qquad P(\sigma_*)=0.5825506300803089687\ldots$$

(b) $P$ has zeros in $1<\Re s<\sigma_*$.  More precisely, $P$ has exactly four
zeros in the rectangle $1.005\le\Re s\le1.78$, $0<\Im s\le80$, all simple:

$$\begin{aligned}
\rho_1&=1.06192417592207076085 + 23.71733039185105166928\,i,\\
\rho_2&=1.44721093994742873292 + 38.10821210756862971463\,i,\\
\rho_3&=1.16156143605784078083 + 52.71994968167458226352\,i,\\
\rho_4&=1.28212460421434945229 + 71.68062564936467727381\,i,
\end{aligned}$$

with $|P(\rho_j)|<10^{-30}$ and $|P'(\rho_j)|\in[0.268,0.470]$.  Together with
the complex conjugates this gives four conjugate pairs in $1<\Re s<\sigma_*$,
$|\Im s|\le80$.

*Proof.* (a) For $\sigma=\Re s$,

$$|P(s)|\ \ge\ |2^{-s}|-\Bigl|\sum_{p\ge3}p^{-s}\Bigr|\ \ge\ 2^{-\sigma}-\sum_{p\ge3}p^{-\sigma}=2^{1-\sigma}-P(\sigma).$$

Let $h(\sigma)=2^{\sigma-1}P(\sigma)=\frac12\sum_p(2/p)^\sigma
=\frac12\bigl(1+\sum_{p\ge3}(2/p)^\sigma\bigr)$.  Each term $(2/p)^\sigma$
with $p\ge3$ is strictly decreasing in $\sigma$, so $h$ is strictly
decreasing; $h(1^+)=+\infty$ (because $\sum_p1/p$ diverges) and
$h(\infty)=\frac12$.  Hence $h$ has a unique fixed point $\sigma_*$ with
$h(\sigma_*)=1$, i.e. $P(\sigma_*)=2^{1-\sigma_*}$, and $P(\sigma)<2^{1-\sigma}$
for $\sigma>\sigma_*$, $P(\sigma)>2^{1-\sigma}$ for $1<\sigma<\sigma_*$.
Thus $|P(s)|\ge2^{1-\sigma}-P(\sigma)>0$ for $\sigma>\sigma_*$.  At
$\sigma=\sigma_*$ equality in the triangle inequality would force
$p^{-it}2^{it}=-1$ for every prime $p\ge3$, hence $t\log(p/q)\in2\pi\mathbb Z$
for all primes $p,q\ge3$, hence $t=0$ by Lemma R1(i); but $P(\sigma_*)>0$.
So $P(s)\ne0$ for $\Re s\ge\sigma_*$.

(b) is a numerical certificate: the argument principle is applied to the
boundary of the rectangle (certificate C8, `vd_zeros.py`).  On that boundary
$|P|\ge0.0167$ (measured), and the values of $P$ are computed from
$P(s)=\sum_{k\le K}\frac{\mu(k)}{k}\log\zeta(ks)$ with $K=60$: the truncation
error is at most $\sum_{k>K}\frac{\zeta(k\sigma)-1}{k}\le\sum_{k>K}\frac{2^{-k\sigma}}{k}<10^{-18}$
for $\sigma\ge1$, and the evaluation is done in 20–30-digit arithmetic, so the
winding number is determined exactly.  One finds winding number $4$ around
$[1.005,1.78]\times[0,80]$ (and $2+2$ around the halves $[0,40]$, $[40,80]$),
which equals the number of zeros found by Newton iteration from the four
seeds; the Newton iteration converges quadratically to $|P(\rho_j)|<10^{-30}$.
Since $P$ is holomorphic in $\Re s>1$ (absolute convergence), there are no
other zeros in that rectangle, counted with multiplicity. $\square$

*Remark.* $\sigma_*$ is *not* the abscissa of the first zero; zeros already
occur at $\Re s=1.0619\ldots$ So the elementary bound (a) is far from sharp
for the *vertical* location of zeros, but it is sharp as a *half-plane*
statement of the "trivial" type: the factor $2^{-s}$ dominates precisely for
$\sigma>\sigma_*$.  Note that $\sigma_*$ is also exactly the threshold at
which the annulus $A_\sigma$ of R3 develops a hole.

### R9 (autocorrelation and spectral measure)

**Theorem R9.** For $\sigma>1$ and $\tau\in\mathbb R$,

$$\lim_{T\to\infty}\frac1{2T}\int_{-T}^{T}P(\sigma+i(t+\tau))\overline{P(\sigma+it)}\,dt
\;=\;\sum_p p^{-2\sigma}e^{-i\tau\log p}\;=\;P(2\sigma+i\tau). \tag{2.9}$$

Equivalently, the spectral measure of the almost periodic function
$t\mapsto P(\sigma+it)$ is the purely atomic measure
$\mu_\sigma=\sum_p p^{-2\sigma}\delta_{\log p}$ on $\mathbb R$, of total mass
$P(2\sigma)$.

*Proof.* Expanding both factors, the integrand is
$\sum_{p,q}p^{-\sigma}q^{-\sigma}e^{-it(\log p-\log q)}e^{-i\tau\log p}$,
and the series converges uniformly in $t$.  Termwise integration gives
$\delta_{pq}$, hence $\sum_pp^{-2\sigma}e^{-i\tau\log p}=P(2\sigma+i\tau)$
(absolutely convergent since $2\sigma>1$). $\square$

---

## 3. Numerical certificates

All certificates are produced by `python3 results/vd_certificates.py`
(output saved in `kk_vd_certificates_output.txt`; total runtime ≈ 190 s; and
`python3 results/vd_moments_symbolic.py` for the symbolic moments).

**C1 (evaluator).** The vectorised evaluator $P_{\text{vec}}$ (Euler–Maclaurin
$\zeta$ with $N\ge|t|/\pi+20$ nodes and 14 Bernoulli terms, plus the
Möbius–$\log\zeta$ series) agrees with 30-digit mpmath evaluation from
$P(s)=\sum_{k\le80}\frac{\mu(k)}k\log\zeta(ks)$ at six sample points to
$4.7\times10^{-11}$ ($\sigma=1.1$), $1.2\times10^{-13}$ ($\sigma=1.5$) and
$3.1\times10^{-15}$ ($\sigma=2$).

**C2 (threshold and annulus radii).** $\sigma_*=1.77954465354699411644589878696$,
$P(\sigma_*)=2^{1-\sigma_*}=0.58255063008030896871935670269$; table of
$P(\sigma)$, $2^{1-\sigma}$ and $r_\sigma=\max(0,2^{1-\sigma}-P(\sigma))$ for
$\sigma=1.1,\dots,3$; e.g. $r_2=0.0477525799589$, $r_{2.5}=0.0798726526$.

**C2b (constant at $s=1$).** $P(\sigma)+\log(\sigma-1)$ equals
$-0.3155852066$, $-0.3157171195$, $-0.3157184387$ at $\sigma-1=10^{-4},10^{-6},10^{-8}$,
and $-\sum_{k\ge2}P(k)/k=-0.31571845205389007682$; this confirms (1.3) and
`results/kk-rh.md` §2.

**C3 (annulus).** For $\sigma=1.5,\,1.8,\,2.0,\,2.5$ and grids of length
$T=400$ (resp. $1600$ at $\sigma=2$): $\max|P|=P(\sigma)$ exactly (attained at
$t=0$), and $\min|P|\ge r_\sigma$, e.g. at $\sigma=2$, $T=1600$:
$\min|P|=0.06807>r_2=0.04775$; at $\sigma=2.5$: $0.08669>0.07987$.

**C4 (moments).** For $\sigma=1.5$ and $T=100,200,400,800$: empirical
$\frac1T\int_0^T|P|^{2k}dt$ versus the exact predictions of R5(iv). At
$T=800$: $|P|^2$: $0.1743899$ vs $P(3)=0.1747626$; $|P|^4$: $0.0438777$ vs
$0.0440139$; $|P|^6$: $0.0131283$ vs $0.0131945$; and $|\text{mean}|\le9.5\times10^{-4}$.
At $\sigma=2$, $T=800$: $0.0768482$ vs $0.0769931$; $0.0077746$ vs
$0.0077945$; $0.0009053$ vs $0.0009083$.  (The residual is the boundary
oscillation of (2.1), of size $\approx0.3/T$.)

**C5 (exact finite-$T$ mean square).** (2.1) is checked directly: at
$\sigma=1.5$, $T=200$: empirical $0.1743259945$ vs the truncated
off-diagonal sum $0.1742902435$ (difference $3.6\times10^{-5}$ = tail
$p>20000$ of the absolutely convergent sum); at $\sigma=2$, $T=400$:
$0.0767055783$ vs $0.0767024110$ (difference $3.2\times10^{-6}$).

**C6 (characteristic function and autocorrelation).** At $\sigma=1.5$,
$T=800$: $\frac1T\int_0^Te^{i\Re(\xi P(\sigma+it))}dt$ versus
$\prod_{p\le2\cdot10^4}J_0(|\xi|p^{-\sigma})$: $\xi=0.5$: $0.989139$ vs
$0.989120$; $\xi=1$: $0.957066$ vs $0.956991$; $\xi=2$: $0.836172$ vs
$0.835882$; $\xi=5$: $0.259997$ vs $0.258742$.  Autocorrelation (2.9):
$\tau=1$: $0.109860-0.123728i$ vs $P(3+i)=0.110137-0.124325i$; $\tau=2.5$:
$-0.057111-0.128412i$ vs $-0.057721-0.128801i$.

**C7 (value distribution vs Steinhaus).** $\sigma=1.5$, $32\,001$ values
$P(1.5+it)$ ($t\in[0,1600]$, step $0.05$) against $40\,000$ Monte-Carlo
samples of $Z_{1.5}$ (primes $\le10^4$).  Sup-distance of the distribution
functions of $|P|$: $0.0062$.  Quantiles ($0.1,0.25,0.5,0.75,0.9$):
empirical $0.1821,0.2759,0.4004,0.5093,0.5855$; Steinhaus
$0.1828,0.2731,0.4000,0.5084,0.5824$.  Monte-Carlo moments: $E|Z|^2=0.17443$
vs $P(3)=0.17476$; $E|Z|^4=0.04382$ vs $0.04401$; $E|Z|^6=0.01309$ vs
$0.01319$.  Frequencies of small values: $\Pr(|P(1.5+it)|\le0.05)=0.0042$,
$\le0.1$: $0.0217$, $\le0.2$: $0.1248$, $\le0.4$: $0.4993$.
Rotation invariance (Corollary R4'): $|\text{mean}\,e^{i\arg P}|=0.00227$,
$|\text{mean}\,|P|^2e^{i\arg P}|=0.00051$,
$|\text{mean}\,e^{2i\arg P}|=0.00243$ (all tend to $0$).

**C8 (zeros).** Newton refinement, branch check ($P=\log\zeta-g$ with
$g=\sum_{k\ge2}P(ks)/k$; at each $\rho_j$ one has $\operatorname{Im}g(\rho_j)\in[-0.16,0.11]\subset(-\pi,\pi)$
and $|e^{g(\rho_j)}-\zeta(\rho_j)|\le1.2\cdot10^{-8}$, the latter limited only by
the prime truncation of the auxiliary sum, so the principal branch of
$\log\zeta$ is the correct one), and argument-principle counts, see R8(b):
four simple zeros, listed, with $|P'(\rho_j)|=0.2687,0.2893,0.4693,0.4364$;
winding numbers $4$ on $[1.005,1.78]\times[0,80]$ at step $h=0.1$ and at
step $h=0.05$ (max per-step change of $\arg P$: $1.37$ resp. $0.87$, both
$<\pi$), and $2+2$ on the halves $[1.005,1.78]\times[0,40]$ and
$[1.005,1.78]\times[40,80]$; $\min|P|=0.0167$ on the boundary of the largest
rectangle.

**C9 (Chebyshev bound).** See the table quoted after Theorem R7.

---

## 4. What is new, what is a re-derivation, what is only numerical

**Proved here (new, elementary, self-contained).**  R1–R7, R9.  The
ingredients are classical (Bohr's theory of almost periodic functions, Weyl's
criterion, Kronecker's theorem, Chebyshev), but I have not found these
statements for $P$ in the literature (see §5), and in particular:
* the exact closure of the range (R3) with the annulus radius
  $r_\sigma=\max(0,2^{1-\sigma}-P(\sigma))$, and the coincidence of its
  vanishing with the zero-free threshold;
* the identification of the value distribution with the Steinhaus series and
  the moment generating function $\prod_pI_0(2\sqrt u p^{-\sigma})$ (R5);
* the $C^\infty$ density (R6) via the Bessel-product decay;
* the exact finite-$T$ mean-square identity (2.1) and the autocorrelation
  identity (2.9) with spectral measure $\sum_pp^{-2\sigma}\delta_{\log p}$.

**Re-derivation / confirmation of the existing notes.**  The identity (1.2),
the natural boundary statement, the singularity catalogue at $1/k$ and
$\rho/k$, and the constant $B=-0.31571845\ldots$ are in `results/kk-rh.md`
(and `results/kk-primes.md`); C2b re-derives $B$ from scratch to 20 digits and
confirms the sign and value quoted there.  The "KK reading" of §1 is the
dictionary of `results/kk-primes.md`/`kk-modular.md` (primon energies
$E_p=\log p$).

**Numerical only.**  (i) The four zeros in R8(b) are located numerically
(30-digit Newton) and *certified* by the argument principle with explicit
truncation bounds, but no closed-form statement about them is claimed.
(ii) The exact number of zeros in $1<\Re s<\sigma_*$ up to height 80 is
certified only in the rectangle $1.005\le\Re s\le1.78$; the strip
$1<\Re s<1.005$ was not examined, and no statement is made about heights
$>80$.  (iii) The moment and distribution checks C4–C7 are finite-$T$ checks
with the residuals quoted above.

---

## 5. Literature status (only what was actually checked)

A web search was attempted but the search providers returned HTTP 402
(payment required) from this machine; the arXiv API was reachable and was
queried (`export.arxiv.org/api/query`).  Results of that check:

* **Verified via arXiv API**: the natural boundary of $P$ on the imaginary
  axis is treated as established in Krapivsky–Luck, arXiv:2606.24536 ("the
  prime zeta function has a natural boundary along the imaginary axis") and in
  Alvarez Cruz–Alvarez Gutierrez, arXiv:2608.06297; the "Möbius
  regularization" of $\prod_p p$ to $4\pi^2$ is attributed there to Muñoz
  García–Pérez-Marco.
* **Verified via arXiv API**: statistics of $P$ on the *critical line*
  (continuation) are studied by Chavez–Allawala, arXiv:2102.02280 ("the prime
  zeta function on the critical line is asymptotically normally distributed
  with a covariance function ..."); the present report is about the
  *convergent* half-plane $\Re s>1$ and uses different (elementary) methods.
* **Verified via arXiv API**: the series expansion of $P(s)$ about $s=1$ and
  its coefficients are studied by Kawalec, arXiv:2603.21535; the analytic
  continuation of $P$ for $\Re s>\frac12$ under RH by Kawalec, arXiv:2603.25076.
* **Not verified** (trained knowledge, no online access today): Estermann's
  attribution of the natural boundary at $\Re s=0$ (Estermann 1928); the
  classical Bohr–Jessen theory of value distribution of almost periodic
  functions (Bohr 1915/1922, Jessen–Tornehave); the non-vanishing
  $\zeta(1+it)\ne0$ (Hadamard, de la Vallée Poussin 1896).  These are used as
  standard facts; the proofs in §2 are written so that only the
  non-vanishing on $\Re s=1$ is quoted (and it is not needed for R1–R7, R9).
* **Not found**: no paper stating the value-distribution results R3–R7 or the
  zeros in $\Re s>1$ (R8) in this form.  This is reported as "not found in the
  arXiv query above", not as a novelty claim.

---

## 6. Open problems

1. **Zeros in $\Re s>1$.** Are there infinitely many? What is the number
   $N_P(T)$ of zeros of $P$ in $1<\Re s<\sigma_*$, $0<\Im s\le T$, and is
   $N_P(T)\sim c\,T\log T$ for some explicit $c$?  (R8(b) gives $N_P(80)=4$.)
   In particular: is $\inf\{\Re\rho:\rho\ \text{zero of }P,\ \Re\rho>1\}=1$?
2. **Sharpness of $\sigma_*$.**  Theorem R8(a) is sharp for the method
   "$|2^{-s}|$ dominates": is there a larger half-plane free of zeros, i.e. a
   proof that $P$ has no zeros in $1<\Re s<\sigma_0$ for some $\sigma_0>1$?
   Equivalently, can one lower $\operatorname{sup}_{\Re s>1}\ldots$: what is
   $\sup\{\Re\rho>1\}$?  (The zeros found have $\Re\rho=1.0619,1.1616,1.2821,1.4472$,
   so any bound must allow those.)
3. **Density of the value distribution at $0$.**  R6 gives a $C^\infty$
   density $f_\sigma$; is $f_\sigma(0)>0$ for $\sigma\le\sigma_*$?  The
   numerics of C7 ($\nu_{1.5}(|z|\le r)\approx 2.1r^2$) are consistent with
   $f_\sigma(0)>0$ but do not prove it.
4. **Zero-free disk radius.** For $\sigma>\sigma_*$ the support is the
   annulus with inner radius $r_\sigma=2^{1-\sigma}-P(\sigma)$; is the
   infimum of $|P(\sigma+it)|$ equal to $r_\sigma$ (R3 says the closure
   contains a point of modulus $r_\sigma$), i.e. is the infimum attained in
   the closure but never by a finite $t$?  (Analogous to R7(a): the maximum
   is attained only at $t=0$.)
5. **Joint value distribution.**  The pair $(P(s),P(2s),\dots,P(ks))$ has a
   joint value distribution on $\mathbb T$ (the image of
   $w\mapsto(\sum_p p^{-\sigma m}w_p^m)_{m\le k}$); its image is a
   semi-algebraic-ish compact set whose description for $k\ge2$ is open.
   (R3 is the case $k=1$.)

---

## 7. Reproducing the numbers

```
cd results
python3 results/vd_certificates.py      # prints C1..C9, ~160 s
python3 results/vd_moments_symbolic.py  # prints the moments E|Z|^{2k}, k<=6
python3 results/vd_zeros.py             # zeros + argument principle, ~50 s
```

Sample output is in `kk_vd_certificates_output.txt`.
