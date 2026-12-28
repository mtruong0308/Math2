# Sharp Källén–Lehmann threshold and Pauli–Villars no-go for fractional mass-shell boundary values

**Swarm `smy5apaiy`, member `m1`, direction `d2`.**

**Status.** Complete proofs of Theorems 1–3 and Corollaries 1–3 below, for the
spacetime dimension $1+3$ and orders $0<\alpha<2$. The deterministic script
`verify.py` (symbolic SymPy identities plus high-precision mpmath checks, no
randomness) ends in `ALL CHECKS PASSED`; its saved output is
`verify_output.txt`. Archived inputs are quoted by exact path/formula and
separated from the new material in `sources.md`. No literature-priority
claim is made.

---

## 1. Setting, definitions, and the results

Let $p=(p^0,\mathbf p)\in\mathbb R^{1,3}$ be a Minkowski covector and
$p^2=(p^0)^2-|\mathbf p|^2$. Fix $m>0$ and put
\[
w:=m^2-p^2 .
\tag{1.1}
\]
The function $w^{-\alpha}$ (equivalently the inverse power of the branch
point of $(p^2-m^2)^\alpha$ at the mass shell, up to the branch phase) is
the momentum-space Green-symbol form of the branch-point problem in open
item 5 of `results/relativistic_mechanics_findings.tex`.
Write $\Log$ for the principal logarithm on
$\mathbb C\setminus(-\infty,0]$ with $\Arg\in(-\pi,\pi)$, and
$z^{-\alpha}:=\exp(-\alpha\Log z)$ for $z\notin(-\infty,0]$. For
$0<\alpha<2$ define the Euclidean-normalized Feynman-type boundary value
\[
G_\alpha(p):=(m^2-p^2-i0)^{-\alpha},
\qquad
G_\alpha^{\mathrm{conj}}(p):=(m^2-p^2+i0)^{-\alpha}.
\tag{1.2}
\]
These are the two boundary values of the principal branch of $w^{-\alpha}$
across the timelike cut $w<0$; equivalent boundary values for the other
branches of $w^{-\alpha}$ are classified in Theorem 2. At $\alpha=1$,
$G_1(p)=(m^2-p^2-i0)^{-1}$ is the usual scalar pole propagator up to the
conventional overall sign (see Remark 1.1).

The **Källén–Lehmann (KL) representation with a signed Radon measure** of a
Lorentz-invariant distribution $G$ on momentum space, supported on
$[m_0^2,\infty)$, is the identity
\[
G(p)=\int_{m_0^2}^{\infty}\frac{\mu(ds)}{s-p^2-i0}
\qquad\text{in }\mathcal D'(\mathbb R^{1,3}),
\tag{1.3}
\]
where $\mu$ is a locally finite signed Borel measure on $[m_0^2,\infty)$
(finite total variation on every compact subset of $[m_0^2,\infty)$).
For a nonnegative measure we speak of a positive KL measure. On the open
timelike region $p^2=s>m^2$, a function of $p^2$ has the KL density
\[
\rho_G(s):=\frac1\pi\,\Im G(p)\Big|_{p^2=s},
\tag{1.4}
\]
whenever this imaginary part is a distribution; for a KL measure
$\mu$ with density $f(s)\,ds$ on that open region, (1.3) gives
$\Im G(s+i0)=\pi f(s)$ because
$\frac1{s-t-i0}=\operatorname{PV}\frac1{s-t}+i\pi\delta(s-t)$.

> **Remark 1.1 (sign convention).** On Euclidean momenta $p^2=-Q^2<0$ one has
> $w=m^2+Q^2>0$ and $G_\alpha=(Q^2+m^2)^{-\alpha}>0$. For $m=0$, $G_\alpha$
> reduces to $(-p^2-i0)^{-\alpha}$, the negative of the Feynman convention
> used in `results/fractional_qft_string_findings.tex` Part II
> (Theorem `p2:thm:KL`). The factor $-1$ does not affect the sign of the KL
> measure in the convention (1.3): the massless limit of $\rho_\alpha$ below
> is exactly the archived weight $\sin(\pi\alpha)s^{-\alpha}/\pi$ with its
> archived positive/ghost dichotomy.

### 1.1 Main statements

**Theorem 1 (sharp KL threshold for one fractional mass-shell power).**
Let $m>0$, $0<\alpha<2$, and let $G_\alpha$ be as in (1.2). On the open
timelike region $p^2=s=m^2+u>m^2$ one has, for $\alpha\ne1$,
\[
G_\alpha(p)=u^{-\alpha}e^{i\pi\alpha},
\qquad
\rho_\alpha(s):=\frac1\pi\Im G_\alpha(p)
=\frac{\sin(\pi\alpha)}{\pi}\,(s-m^2)^{-\alpha},
\tag{1.5}
\]
and $G_\alpha^{\mathrm{conj}}$ has density $-\rho_\alpha(s)$. Then:

1. **(Positive continuum, $0<\alpha<1$.)**
   $\rho_\alpha(s)>0$ on $(m^2,\infty)$ and is locally integrable on
   $[m^2,\infty)$. For every $0<\alpha<1$,
   \[
   (m^2-p^2-i0)^{-\alpha}
   =\frac{\sin(\pi\alpha)}{\pi}
     \int_{m^2}^{\infty}
     \frac{(s-m^2)^{-\alpha}}{s-p^2-i0}\,ds
   \qquad\text{in }\mathcal D'(\mathbb R^{1,3}).
   \tag{1.6}
   \]
   Thus $G_\alpha$ admits a positive KL representation with the continuous
   Radon measure
   \[
   \mu_\alpha(ds)=\rho_\alpha(s)\,ds .
   \tag{1.7}
   \]
   Moreover, for fixed $L>0$,
   \[
   \int_{m^2}^{m^2+L}\rho_\alpha(s)\,ds
   =\frac{\sin(\pi\alpha)}{\pi(1-\alpha)}\,L^{1-\alpha},
   \qquad
   \lim_{\alpha\uparrow1}\int_{m^2}^{m^2+L}\rho_\alpha(s)\,ds=1,
   \tag{1.8}
   \]
   and $\mu_\alpha\to\delta_{m^2}$ weakly on $C_c^\infty([m^2,\infty))$
   as $\alpha\uparrow1$.

2. **(Atomic positive measure, $\alpha=1$.)**
   $G_1(p)=1/(m^2-p^2-i0)$ admits the positive KL representation
   \[
   G_1(p)=\frac{1}{m^2-p^2-i0}
   =\int_{m^2}^{\infty}\frac{\delta_{m^2}(ds)}{s-p^2-i0},
   \tag{1.9}
   \]
   i.e. the KL measure is the single positive atom $\delta_{m^2}$.

3. **(Sharp failure, $1<\alpha<2$.)**
   On $(m^2,\infty)$ one has $\rho_\alpha(s)<0$, and for every $L>0$
   \[
   \int_{m^2}^{m^2+L}|\rho_\alpha(s)|\,ds=+\infty,
   \qquad
   \int_{m^2+\eta}^{m^2+L}\rho_\alpha(s)\,ds
   =\frac{\sin(\pi\alpha)}{\pi(1-\alpha)}
     \bigl(L^{1-\alpha}-\eta^{1-\alpha}\bigr)
   \longrightarrow-\infty\quad(\eta\downarrow0).
   \tag{1.10}
   \]
   There is **no** signed Radon measure $\mu$ on $[m^2,\infty)$ (hence, a
   fortiori, no nonnegative one) satisfying (1.3) for $G_\alpha$; the same
   holds for $G_\alpha^{\mathrm{conj}}$ and for every nonzero real scalar
   multiple of either. The obstruction is not merely the sign of the density:
   the would-be density $(s-m^2)^{-\alpha}$ is not integrable at the
   threshold, and the scaling of threshold test functions proves that no
   Radon measure can have it as its boundary density.

4. **(Endpoint $\alpha=2$.)** $G_2=(m^2-p^2-i0)^{-2}$ has no open-region
   imaginary part ($\sin2\pi=0$), but its mass-shell jump is a derivative of
   a delta distribution (equation (2.8) below), which is not a Radon
   measure. Hence $G_2$ admits no signed Radon KL measure either.

**Theorem 2 (classification of branches and parity-even prescriptions).**
Let $0<\alpha<2$, $\alpha\ne1$.

1. **(Real branches.)** On the universal cover of
   $\mathbb C\setminus\{0\}$ the branches of $w^{-\alpha}$ are
   $w^{-\alpha}_{(n)}=e^{2\pi in\alpha}w^{-\alpha}_{\mathrm{pr}}$,
   $n\in\mathbb Z$. If $\alpha=p/q$ in lowest terms, the number of branches
   taking real values on the spacelike ray $w>0$ is $1$ for $q$ odd and $2$
   for $q$ even; in the even case the two real branches are the principal
   one and its negative (because $p$ is odd). For irrational $\alpha$ only
   the principal branch is real on $w>0$. If an arbitrary overall constant is
   allowed, it can absorb the branch phase, so no additional sign pattern or
   threshold exponent is produced by changing branches.

2. **(Euclidean-real parity-even prescriptions.)** Suppose a Lorentz-invariant
   distribution $G$ depends only on $p^2$ away from the mass hyperboloid
   (equivalently $G(-p)=G(p)$), restricts on the spacelike component
   $\{p^2<m^2\}$ to a scalar multiple of a branch of $w^{-\alpha}$, and is
   real there. Then, for some real $c\ne0$ and a choice of lip
   $\varepsilon\in\{+,-\}$,
   \[
   G(p)\big|_{p^2<m^2}=c\,(m^2-p^2)^{-\alpha},
   \qquad
   G(p)\big|_{p^2=m^2+u>m^2}
   =c\,u^{-\alpha}e^{\varepsilon i\pi\alpha}.
   \tag{1.11}
   \]
   Its candidate KL density on the timelike open region is
   \[
   \rho_G(s)=\varepsilon\,\frac{c\sin(\pi\alpha)}{\pi}
   (s-m^2)^{-\alpha}.
   \tag{1.12}
   \]
   Consequently:
   - for $0<\alpha<1$, exactly the sign $\varepsilon c>0$ gives a positive
     Radon KL measure, namely (1.7) times the positive normalization;
   - for $\alpha=1$, exactly the lip/sign giving a positive atom yields the
     positive measure $|c|\delta_{m^2}$, the other sign yields its negative;
   - for $1<\alpha<2$, **no** choice of branch, lip, sign or nonzero real
     normalization gives a KL representation by a signed Radon measure,
     because $|\rho_G(s)|$ has the non-integrable threshold behavior
     $(s-m^2)^{-\alpha}$ and Theorem 1(3) applies.

3. **(Sharpness.)** Thus the threshold $\alpha=1$ is intrinsic to the branch
   point at the mass shell; it is not a convention depending on the choice of
   sheet, lip or overall normalization.

**Theorem 3 (finite fractional combinations; Pauli–Villars no-go).**
Let $N\ge1$, $0<m_1<\dots<m_N$, $0<\alpha_j<2$, and
$c=(c_1,\dots,c_N)\in\mathbb R^N\setminus\{0\}$. Define
\[
G(p)=\sum_{j=1}^{N}c_j\,(m_j^2-p^2-i0)^{-\alpha_j}.
\tag{1.13}
\]
Then:

1. **(Any order $>1$ destroys the measure.)**
   If $c_j\ne0$ for some $j$ with $\alpha_j>1$, then $G$ admits **no** KL
   representation by any signed Radon measure on $[m_1^2,\infty)$.

2. **(All orders $\le1$: exact positivity criterion.)**
   If $\alpha_j\le1$ for all $j$, then $G$ admits a nonnegative KL measure
   on $[m_1^2,\infty)$ if and only if
   \[
   c_j\ge0\qquad\text{for every }j=1,\dots,N.
   \tag{1.14}
   \]
   In that case the measure is uniquely
   \[
   \mu_G=
   \sum_{\substack{j:\alpha_j<1}}
     c_j\,\frac{\sin(\pi\alpha_j)}{\pi}
     (s-m_j^2)^{-\alpha_j}\mathbf 1_{(m_j^2,\infty)}(s)\,ds
   \;+\;
   \sum_{\substack{j:\alpha_j=1}}c_j\,\delta_{m_j^2}.
   \tag{1.15}
   \]
   If some $c_j<0$, no nonnegative KL measure exists, even if all other
   coefficients are positive.

In particular, the equal-order case $\alpha_1=\dots=\alpha_N=\alpha$ is
covered, and so is the standard Pauli–Villars subtraction pattern.

**Corollary 1 (Pauli–Villars no-go).** Let $0<\alpha_j<2$ and
$c\in\mathbb R^N\setminus\{0\}$. If the combination (1.13) satisfies the
UV-cancellation condition $\sum_j c_j=0$ (or, more generally, has at least
one negative coefficient), then it admits no nonnegative KL measure on
$[m_1^2,\infty)$. Indeed, if some $\alpha_j>1$ with $c_j\ne0$, Theorem 3(1)
rules out any signed measure; otherwise all $\alpha_j\le1$, and Theorem
3(2) requires all $c_j\ge0$, which is incompatible with a negative
coefficient or with $\sum_j c_j=0$ unless $c=0$.

**Corollary 2 (infinite negative index from a negative coefficient).**
Let $0<\alpha_j<1$ for all $j$, and suppose $c_j<0$ for some $j$. Then the
signed density $\rho_G$ of (1.15) (without the positivity hypothesis) is
strictly negative on a one-sided interval $(m_j^2,m_j^2+\varepsilon_j)$.
Consequently the quadratic form
\[
Q_G(f):=\int_{m_1^2}^{\infty}|f(s)|^2\,
   \rho_G(s)\,ds
\]
on $C_c^\infty(m_1^2,\infty)$ has infinite negative index: there are
infinitely many mutually disjoint open subintervals of
$(m_j^2,m_j^2+\varepsilon_j)$ carrying nonnegative test functions on which
$Q_G$ is negative definite. In particular no finite-dimensional Pontryagin
space (and no finite negative-squares index) can carry the full form of such
a combination.

**Corollary 3 (endpoint $1<\alpha<2$ has no finite Pontryagin measure).**
For a single power $G_\alpha$ with $1<\alpha<2$, the formal negative
spectral density is strictly negative on $(m^2,\infty)$ and has infinite
negative mass near the threshold:
$\int_{m^2}^{m^2+L}|\rho_\alpha|\,ds=+\infty$ for every $L>0$. Since
Theorem 1(3) proves that no Radon measure (positive or signed) represents
$G_\alpha$, a Pontryagin-space KL representation with a finite negative
measure index does not exist; the natural spectral object is the
order-one distribution $(s-m^2)_+^{-\alpha}$, not a measure.

---

## 2. Proofs

### 2.1 One-power boundary values and the positive-measure range

**Lemma 2.1 (boundary values of the power).**
For $u>0$ and noninteger $\alpha$,
\[
(-u-i0)^{-\alpha}=u^{-\alpha}e^{i\pi\alpha},
\qquad
(-u+i0)^{-\alpha}=u^{-\alpha}e^{-i\pi\alpha}.
\tag{2.1}
\]
Indeed $\Arg(-u-i0)=-\pi$ and $\Arg(-u+i0)=+\pi$; inserting
$z^{-\alpha}=|z|^{-\alpha}e^{-i\alpha\Arg z}$ gives (2.1). $\square$

For $p^2=s>m^2$ put $u=s-m^2>0$; then $w=m^2-p^2=-u$, and the
principal branch with the Feynman prescription approaches the cut from
$\Arg w=-\pi$, so
$G_\alpha(p)=(-u-i0)^{-\alpha}=u^{-\alpha}e^{i\pi\alpha}$ and (1.5)
follows. The conjugate value gives $u^{-\alpha}e^{-i\pi\alpha}$ and hence
$-\rho_\alpha$. This proves the formulas preceding (1.5) and the
open-region imaginary parts.

**Lemma 2.2 (Beta/Stieltjes identity).**
For $0<\alpha<1$, $m>0$, and all $p\in\mathbb R^{1,3}$ away from the cut
(with boundary values understood in the distributional sense),
\[
(m^2-p^2-i0)^{-\alpha}
=\frac{\sin(\pi\alpha)}{\pi}\int_{m^2}^{\infty}
\frac{(s-m^2)^{-\alpha}}{s-p^2-i0}\,ds.
\tag{2.2}
\]
Proof. Set $A=m^2-p^2$ and $u=s-m^2$. The right side equals
\[
\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty
\frac{u^{-\alpha}}{u+A-i0}\,du.
\]
For $|\Arg A|<\pi$ the classical Beta integral gives
\[
\int_0^\infty\frac{u^{-\alpha}}{u+A}\,du
=A^{-\alpha}\int_0^\infty\frac{t^{-\alpha}}{1+t}\,dt
=A^{-\alpha}\,\frac{\pi}{\sin(\pi(1-\alpha))}
=\frac{\pi A^{-\alpha}}{\sin(\pi\alpha)},
\tag{2.3}
\]
where the substitution $u=At$ (with the ray rotated to the positive real
axis, justified by Cauchy's theorem since $|\Arg A|<\pi$ and
$0<\alpha<1$) was used. Taking the boundary value $A\to m^2-s-i0$
(for $p^2\to s+i0$) and using Lemma 2.1 gives the principal boundary
value $G_\alpha$. For nonreal $p^2$ both sides are analytic in the
appropriate cut plane, and the identity extends by continuity to
distributions. $\square$

The right side of (2.2) is absolutely convergent in $u$ at $u=0$ exactly
when $\alpha<1$, and for $\alpha<1$ it is the Cauchy transform of the
positive measure (1.7). This proves (1.6)–(1.7) and the first statement of
Theorem 1(1).

The atomic case $\alpha=1$ in (1.9) is immediate from
$(m^2-p^2-i0)^{-1}=\int\delta_{m^2}(ds)/(s-p^2-i0)$.

For (1.8), integrate (1.5):
\[
\int_{m^2}^{m^2+L}\rho_\alpha(s)\,ds
=\frac{\sin(\pi\alpha)}{\pi}\int_0^L u^{-\alpha}\,du
=\frac{\sin(\pi\alpha)}{\pi(1-\alpha)}L^{1-\alpha},
\]
and as $\alpha\uparrow1$,
$\sin(\pi\alpha)/(1-\alpha)\to\pi$ and $L^{1-\alpha}\to1$.
To see the weak delta limit, for $\varphi\in C_c^\infty([m^2,\infty))$
write $s=m^2+u$; then
\[
\int_{m^2}^\infty\rho_\alpha(s)\varphi(s)\,ds
=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty u^{-\alpha}
   \varphi(m^2+u)\,du.
\]
For a fixed compact support and $0<\alpha<1$, split
$\varphi(m^2+u)=\varphi(m^2)+(\varphi(m^2+u)-\varphi(m^2))$; the first
term contributes
$\frac{\sin(\pi\alpha)}{\pi(1-\alpha)}\varphi(m^2)L^{1-\alpha}\to
\varphi(m^2)$ for any fixed $L$ larger than the support, and the second
term is $o(1)$ by dominated convergence (or the estimate
$|\varphi(m^2+u)-\varphi(m^2)|\le C\min(u,1)$ and
$\int_0^1 u^{1-\alpha}du\to0$). Hence
$\mu_\alpha\to\varphi(m^2)=\int\varphi\,d\delta_{m^2}$. $\square$

### 2.2 The non-measure theorem for $1<\alpha<2$

For $1<\alpha<2$, (1.5) gives $\sin(\pi\alpha)<0$, so
$\rho_\alpha(s)<0$ on $(m^2,\infty)$, and
\[
\int_{m^2}^{m^2+L}|\rho_\alpha(s)|\,ds
=\frac{|\sin(\pi\alpha)|}{\pi}\int_0^L u^{-\alpha}\,du
=+\infty
\quad(L>0),
\]
which is (1.10) (the second formula follows by ordinary integration over
$[\eta,L]$). Thus the open-region density is not locally integrable at
the endpoint $m^2$.

We must still prove the stronger assertion that no signed Radon KL measure
exists (an atom at the threshold or a singular term could not simply be
excluded from the open-region formula alone). Assume, for contradiction,
that a signed Radon measure $\mu$ on $[m^2,\infty)$ satisfies (1.3) for
$G_\alpha$. Since both sides are Lorentz invariant and functions of the
single complex variable $t=p^2$ away from the cut, (1.3) is the
Stieltjes-transform identity
$(t\mapsto G_\alpha(t))=\int\mu(ds)/(s-t)$ on the cut plane; boundary
values on the open interval $K\subset(m^2,\infty)$ are obtained from
Stieltjes inversion. On any such compact $K$, the
identity (1.3) and the distribution formula
$\frac1{s-t-i0}=\operatorname{PV}\frac1{s-t}+i\pi\delta(s-t)$ imply
that the restriction of $\mu$ to $K$ is absolutely continuous with density
$\frac1\pi\Im G_\alpha=\rho_\alpha$ (since $G_\alpha$ is a smooth
function on the open timelike region for $\alpha\ne1$). Hence on
$(m^2,m^2+1)$,
\[
\mu\big|_{(m^2,m^2+1)}=\rho_\alpha(s)\,ds.
\tag{2.4}
\]
Choose a nonzero nonnegative $\chi\in C_c^\infty(0,1)$ and set
$\chi_n(u):=\chi(nu)$ for $n\ge1$. Its support is a compact subset of
$(0,1/n)\subset(0,1)$, hence of $(m^2,m^2+1)$ after the change
$u=s-m^2$. Then, by (2.4) and the substitution $v=nu$,
\[
\mu(\chi_n)
=\int_0^\infty\frac{\sin(\pi\alpha)}{\pi}u^{-\alpha}\chi(nu)\,du
=\frac{\sin(\pi\alpha)}{\pi}\,n^{\alpha-1}
  \int_0^\infty v^{-\alpha}\chi(v)\,dv.
\tag{2.5}
\]
The integral $I_\chi:=\int v^{-\alpha}\chi(v)\,dv$ is finite and nonzero
for a suitable $\chi$ (its support is away from $0$, where
$v^{-\alpha}$ is smooth and finite). Since $1<\alpha<2$, the factor
$n^{\alpha-1}\to+\infty$, while
$\sin(\pi\alpha)/\pi\ne0$. Therefore
\[
|\mu(\chi_n)|\longrightarrow+\infty .
\tag{2.6}
\]
On the other hand, because $\mu$ is a finite signed Radon measure on the
compact interval $[m^2,m^2+1]$,
\[
|\mu(\chi_n)|
\le |\mu|([m^2,m^2+1])\,\|\chi_n\|_\infty
=|\mu|([m^2,m^2+1])\,\|\chi\|_\infty,
\tag{2.7}
\]
which is bounded independently of $n$, contradicting (2.6). This proves
that no signed Radon measure satisfies (1.3). $\square$

The same argument applies to $G_\alpha^{\mathrm{conj}}$ because its
open-region density is $-\rho_\alpha$, whose magnitude has the identical
$u^{-\alpha}$ non-integrability; and to any nonzero real multiple
$cG_\alpha$ because the scaling factor is $c\sin(\pi\alpha)/\pi\ne0$.
This completes the proof of Theorem 1(3).

### 2.3 Endpoint $\alpha=2$

For $\alpha=2$, on the timelike open region
$G_2(p)=u^{-2}e^{2\pi i}=u^{-2}$ is real, so its open-region imaginary
part vanishes. However, as distributions in the variable $w$,
\[
(w-i0)^{-2}-(w+i0)^{-2}=-2\pi i\,\delta'(w).
\tag{2.8}
\]
Indeed, differentiating the standard identity
$(w-i0)^{-1}-(w+i0)^{-1}=2\pi i\,\delta(w)$ with respect to $w$ yields
\[
-\,(w-i0)^{-2}+(w+i0)^{-2}=2\pi i\,\delta'(w),
\]
which is (2.8) after multiplying by $-1$. A derivative of a delta
distribution is not a Radon measure. Since any KL measure on
$[m^2,\infty)$ can have at most a delta atom at the threshold (a measure
has no derivative-of-delta component), $G_2$ admits no signed Radon KL
measure. $\square$

### 2.4 Branch classification (Theorem 2)

The multivalued function $w^{-\alpha}$ has monodromy
$e^{-2\pi i\alpha}$ around $w=0$; hence all branches on the universal
cover are obtained from the principal branch on
$\mathbb C\setminus(-\infty,0]$ by
\[
w^{-\alpha}_{(n)}(w)=e^{2\pi in\alpha}w^{-\alpha}_{\mathrm{pr}}(w),
\qquad n\in\mathbb Z .
\tag{2.9}
\]
On the spacelike ray $w>0$, $w^{-\alpha}_{(n)}(w)=e^{2\pi in\alpha}w^{-\alpha}$.
This is real for all $w>0$ exactly when $\sin(2\pi n\alpha)=0$, i.e.
$2n\alpha\in\mathbb Z$.

If $\alpha=p/q$ is written in lowest terms, the distinct branches are
indexed by $n\bmod q$, and the condition is $q\mid 2n$. Since
$\gcd(p,q)=1$, there is one solution modulo $q$ if
$q$ is odd (namely $n=0$), and two if $q$ is even (namely $n=0$ and
$n=q/2$). In the even case $p$ is odd and
\[
e^{2\pi i(q/2)p/q}=e^{\pi ip}=-1,
\]
so the two real branches are the principal branch and its negative. If
$\alpha$ is irrational, $2n\alpha\in\mathbb Z$ forces $n=0$. This proves
Theorem 2(1).

For Theorem 2(2), let $G$ satisfy the stated parity-even Euclidean-real
conditions. On $p^2<m^2$, $w=m^2-p^2>0$. Replacing a branch by an
overall nonzero constant multiplies all its values by the same constant;
requiring reality on $w>0$ therefore leaves
\[
G(p)\big|_{p^2<m^2}=c\,w^{-\alpha},\qquad c\in\mathbb R\setminus\{0\}.
\tag{2.10}
\]
On the timelike region $p^2=m^2+u$, $w=-u<0$, and the two boundary
values of the principal branch are $u^{-\alpha}e^{\pm i\pi\alpha}$ by
Lemma 2.1. Because $G$ is even in $p$, the same choice holds on both the
future and past timelike cones; hence for some lip sign
$\varepsilon\in\{+,-\}$,
\[
G(p)\big|_{p^2=m^2+u>m^2}=c\,u^{-\alpha}e^{\varepsilon i\pi\alpha}.
\]
Taking the imaginary part and using (1.4) gives (1.12). For
$0<\alpha<1$, $\sin(\pi\alpha)>0$ and the sign $\varepsilon c>0$ makes
$\rho_G>0$; Lemma 2.2 then gives the positive measure representation (and
the opposite sign gives a negative measure). For $\alpha=1$, the
boundary value has a simple pole at $u=0$ and the KL measure is the atom
$+c\delta_{m^2}$ or $-c\delta_{m^2}$ according to the lip. For
$1<\alpha<2$, $|\rho_G(s)|=|c\sin(\pi\alpha)|/\pi\,(s-m^2)^{-\alpha}$
has the non-integrable behavior of Theorem 1(3), so the scaling argument
(2.5)–(2.7) applies verbatim and excludes every signed Radon measure.
This proves Theorem 2(2), and Theorem 2(3) is the summary of these
dichotomies. $\square$

### 2.5 Finite combinations and Pauli–Villars no-go (Theorem 3)

We use the following elementary dominance lemma.

**Lemma 2.3 (threshold dominance).** Let $0<\beta_1,\dots,\beta_r\le1$,
let $0<a_1<\dots<a_r$, $\gamma_k\in\mathbb R$, and consider the distribution
\[
h(s)=\sum_{\substack{1\le k\le r\\ \beta_k<1}}
  \gamma_k\,\mathbf 1_{(a_k^2,\infty)}(s)\,(s-a_k^2)^{-\beta_k}
  \;+\;
  \sum_{\substack{1\le k\le r\\ \beta_k=1}}\gamma_k\,\delta_{a_k^2}.
\]
Fix $j$ and choose
$\varepsilon>0$ with $a_j^2+\varepsilon<a_{j+1}^2$ (or any
$\varepsilon>0$ if $j=r$). On $(a_j^2,a_j^2+\varepsilon)$ the terms
with $k>j$ vanish (their support starts above $a_j^2+\varepsilon$), and
all terms with $k<j$ are bounded (if $\beta_k<1$ they are continuous at
$a_j^2$; if $\beta_k=1$ their atoms are supported at the distinct
point $a_k^2<a_j^2$).

(i) If $\beta_j<1$ and $\gamma_j<0$, then for all sufficiently small
$\varepsilon>0$,
\[
\int_{a_j^2}^{a_j^2+\varepsilon}h(s)\,ds
=\frac{\gamma_j}{1-\beta_j}
  \varepsilon^{1-\beta_j}+O(\varepsilon)<0,
\tag{2.11}
\]
because $1-\beta_j\in(0,1)$ and
$\varepsilon^{1-\beta_j}/\varepsilon=\varepsilon^{-\beta_j}\to\infty$.

(ii) If $\beta_j=1$ and $\gamma_j<0$, then for any nonnegative
$\varphi\in C_c^\infty$ supported in
$(a_j^2-\varepsilon,a_j^2+\varepsilon)$ with $\varphi(a_j^2)=1$,
\[
\langle h,\varphi\rangle=\gamma_j+O(\varepsilon)<0
\]
for small $\varepsilon$.

Proof. Immediate from the stated supports and boundedness; for (i)
integrate the single singular term explicitly and bound the finitely many
other terms by a constant times $\varepsilon$. $\square$

Now prove Theorem 3.

**Part (1): some $\alpha_j>1$ with $c_j\ne0$.**
Fix such a $j$ and choose a small interval
$I=(m_j^2,m_j^2+\varepsilon)$ with
$\varepsilon<m_{j+1}^2-m_j^2$ (if $j<N$; arbitrary small if $j=N$).
On $I$, all terms with $k>j$ are inactive, and terms with $k<j$ are
smooth bounded functions (their thresholds are strictly below $m_j^2$
by the distinct-mass assumption, so $s-m_k^2\ge m_j^2-m_k^2>0$ on
$I$). The jump/distribution $\rho_G$ on $I$ therefore has the form
\[
\rho_G(s)=\frac{c_j\sin(\pi\alpha_j)}{\pi}(s-m_j^2)^{-\alpha_j}
          +h_j(s),
\qquad h_j\in L^\infty(I).
\tag{2.12}
\]
If a signed Radon measure $\mu$ represented $G$, then on the open
interval $I$ its density would equal $\rho_G$ by the same imaginary-part
argument used in (2.4). Choose $\chi\in C_c^\infty(0,1)$ nonzero and set
$\chi_n(u)=\chi(nu)$ with $u=s-m_j^2$, supported in
$(0,1/n)\subset I$ for large $n$. Then
\[
\mu(\chi_n)
=\frac{c_j\sin(\pi\alpha_j)}{\pi}\,n^{\alpha_j-1}I_\chi
   +\int_I h_j(s)\chi(n(s-m_j^2))\,ds .
\tag{2.13}
\]
The first term has magnitude comparable to
$n^{\alpha_j-1}|c_j\sin(\pi\alpha_j)I_\chi|/\pi$, which tends to
$+\infty$ because $\alpha_j>1$, $c_j\ne0$ and
$\sin(\pi\alpha_j)\ne0$ (as $1<\alpha_j<2$). The second term is bounded
by $\|h_j\|_\infty\|\chi\|_1/n\to0$. Hence
$|\mu(\chi_n)|\to\infty$, contradicting the boundedness (2.7) for a
finite signed Radon measure on compact $[m_1^2,m_N^2+1]$. Thus no signed
Radon KL measure exists. $\square$

**Part (2): all $\alpha_j\le1$.**

*Sufficiency.* If all $c_j\ge0$, then for each $j$ with $\alpha_j<1$,
Lemma 2.2 gives the positive continuous measure
$c_j\sin(\pi\alpha_j)(s-m_j^2)^{-\alpha_j}\mathbf 1_{(m_j^2,\infty)}ds/\pi$;
for $\alpha_j=1$, (1.9) gives $c_j\delta_{m_j^2}$. Linearity of the
Cauchy transform
$\mu\mapsto\int\mu(ds)/(s-p^2-i0)$ gives (1.15), and a finite sum of
nonnegative locally finite measures is a nonnegative locally finite
measure on $[m_1^2,\infty)$ (at infinity each density decays like
$s^{-\alpha_j}$ with $\alpha_j>0$, so it is locally finite on every
compact interval; near each threshold it is integrable because
$\alpha_j<1$ or an atom). Thus $G$ has a positive KL representation.

*Necessity.* Assume $G$ has a nonnegative KL measure $\mu$ and suppose
$c_j<0$ for some $j$. We use the same interval
$I=(m_j^2,m_j^2+\varepsilon)$ disjoint from the next mass. By the
open-region imaginary-part formula, on $I$ the measure $\mu$ has
density $\rho_G$ given by the finite sum of the terms with $k\le j$:
\[
\rho_G(s)=\frac{c_j\sin(\pi\alpha_j)}{\pi}(s-m_j^2)^{-\alpha_j}
+\text{(bounded terms from $k<j$)}
\tag{2.14}
\]
if $\alpha_j<1$, while if $\alpha_j=1$ it has an atom $c_j\delta_{m_j^2}$
plus a bounded density from the $k<j$ terms with $\alpha_k<1$.
If $\alpha_j<1$, then $\sin(\pi\alpha_j)>0$ and $c_j<0$, so
Lemma 2.3(i) shows that the integral of $\rho_G$ over
$(m_j^2,m_j^2+\varepsilon)$ is strictly negative for small
$\varepsilon$, contradicting $\mu\ge0$ (and in fact contradicting any
nonnegative measure with density $\rho_G$ there). If $\alpha_j=1$,
Lemma 2.3(ii) gives a nonnegative test $\varphi$ with
$\mu(\varphi)<0$, again a contradiction. Hence $c_j\ge0$ for all $j$,
proving necessity and (1.14). Note that if some $c_j<0$ but all other
coefficients positive, the same local threshold argument applies because
the term $j$ dominates near its own threshold; this is the precise
threshold obstruction to a negative-residue Pauli–Villars subtraction.
$\square$

Corollary 1 is immediate from Theorem 3 as explained in §1.1.
For Corollary 2, if all $\alpha_j<1$ and $c_j<0$, Lemma 2.3(i) actually
gives $\rho_G<0$ on an entire interval $(0,\varepsilon)$ (the leading
term dominates the bounded remainder uniformly for $u<\varepsilon$,
after shrinking $\varepsilon$). Choose pairwise disjoint nonempty open
subintervals $J_n\subset(m_j^2,m_j^2+\varepsilon)$ and nonzero
$f_n\in C_c^\infty(J_n)$; then
$Q_G(\sum_{n=1}^N a_n f_n)=\sum_{n=1}^N|a_n|^2 Q_G(f_n)<0$ for all
$(a_n)\ne0$, because the supports are disjoint and each
$Q_G(f_n)=\int|f_n|^2\rho_G<0$. This gives an infinite-dimensional
negative subspace, hence infinite negative index. Corollary 3 is the
summary of (1.10) and Theorem 1(3). $\square$

---

## 3. Sharpness, endpoint discussion, and consequences

1. **Sharpness at $\alpha=1$.** The threshold is exact in three
   independent senses:
   - *Measure integrability:* $\int_0^L u^{-\alpha}du$ is finite iff
     $\alpha<1$; at $\alpha=1$ the boundary value develops the atom
     $\delta_{m^2}$; for $1<\alpha<2$ it is non-integrable.
   - *Scaling of threshold test functions:* with $\chi_n(u)=\chi(nu)$,
     $\int u^{-\alpha}\chi_n(u)du=n^{\alpha-1}I_\chi$. The exponent
     $\alpha-1$ is negative for $\alpha<1$ (mass concentrates to zero
     at the threshold, compatible with an $L^1$ density), zero at
     $\alpha=1$ (finite delta mass), and positive for $\alpha>1$
     (unbounded action on bounded test functions, incompatible with a
     Radon measure).
   - *Branch/sign:* $\sin(\pi\alpha)$ changes sign at $\alpha=1$; the
     branch point at the mass shell simultaneously changes the sign of
     the would-be density (for a fixed lip) and destroys the measure
     property at the threshold.

2. **Massless limit.** Letting $m\downarrow0$ in (1.5) gives
   $\rho_\alpha(s)=\sin(\pi\alpha)s^{-\alpha}/\pi$, recovering exactly
   the archived fractional Källén–Lehmann weight of
   `results/fractional_qft_string_findings.tex` Part II (Theorems
   `p2:thm:KL`, `p2:thm:ghost`) up to the overall Feynman sign convention
   noted in Remark 1.1. The massive result is the threshold-shifted
   version $\rho_\alpha(s-m^2)$; the new content here is the global
   measure/no-measure classification at the endpoint and the finite
   combination theorem, not the boundary-value formula itself (which was
   already used locally in archived
   `results/fractional_krein_space_findings/swarm_smy58rl4k_m7/report.md`,
   eq. (2.1), on a
   compact window away from threshold).

3. **Ghost/negative spectral weight.** For $1<\alpha<2$ the formal
   density satisfies $\rho_\alpha(s)<0$ on all of $(m^2,\infty)$ and its
   negative mass diverges as
   $\int_{m^2+\eta}^{m^2+L}\rho_\alpha(s)ds\to-\infty$: the ghost is not
   a single negative-residue pole and cannot be assigned a finite
   negative spectral mass. Theorem 1(3) upgrades the sign statement to
   non-existence of any signed Radon KL measure; Corollary 2 shows that
   when a finite combination at $\alpha<1$ does contain a negative term,
   the resulting negative spectral form has infinite negative index, not
   a finite Pontryagin index.

4. **Pauli–Villars interpretation.** A finite Pauli–Villars subtraction
   of equal or unequal fractional orders with distinct masses must
   introduce either a negative coefficient or (for UV improvement)
   $\sum c_j=0$, and hence by Corollary 1 cannot have a nonnegative KL
   spectral measure. For $1<\alpha<2$ even a signed measure is impossible;
   for $0<\alpha\le1$ positivity fails at the threshold of the negative
   coefficient (Theorem 3(2)). Thus Pauli–Villars subtraction cannot cure
   the fractional ghost while preserving a KL spectral measure in this
   finite-order class.

---

## 4. Scope, limitations, and what is not claimed

- **Parity-even boundary values.** Theorems 1–2 treat the Feynman/anti-Feynman
  parity-even boundary-value class $G_\alpha(p)=G_\alpha(-p)$ (dependent
  only on $p^2$ away from the mass shell). Retarded and advanced
  prescriptions distinguish the future and past timelike cones; they are
  not of this form and are not classified here. Theorem 2 does not claim
  a no-go for retarded representations.
- **No interpolating/interacting fields.** The statements concern the
  free fractional-power boundary values and finite linear combinations
  of their massive propagators. No interacting theory, renormalization,
  reflection-positivity theorem in Euclidean signature, or full
  Osterwalder–Schrader reconstruction is proved here; only the KL
  spectral-measure obstruction is established.
- **Dimension and order range.** We work in $1+3$ dimensions and
  $0<\alpha<2$ (with the endpoint $\alpha=2$ noted separately). The
  local threshold proofs are dimension-independent, but we do not claim
  the full analytic distribution construction in other dimensions or for
  $\alpha\ge2$.
- **Branches vs. arbitrary multipliers.** The classification covers
  branches of the pure power $w^{-\alpha}$ and real normalizations. It
  does not classify arbitrary Lorentz-invariant multipliers that are not
  branches of $w^{-\alpha}$ (e.g. sums of powers with different
  exponents at the same mass, or functions with different threshold
  exponents); Theorem 3 assumes distinct masses. It also does not claim
  uniqueness of an analytic continuation prescription beyond the stated
  class.
- **What is new.** The new material is the global sharp KL threshold
  classification (Theorem 1, especially the non-measure theorem and
  scaling proof for $1<\alpha<2$), the branch/lip/sign classification
  (Theorem 2), and the finite-combination/Pauli–Villars no-go (Theorem 3
  and Corollaries). The boundary-value formula (1.5) on the open timelike
  region was already used locally in archived
  `results/fractional_krein_space_findings/swarm_smy58rl4k_m7/report.md`
  eq. (2.1);
  the massless weight and its sign dichotomy are archived in
  `fractional_qft_string_findings.tex` Part II. No literature-priority
  claim is made.

---

## 5. Verification summary

`verify.py` performs deterministic symbolic and high-precision checks:
boundary values and branch phases; the Beta/Stieltjes identity (1.6);
the cumulative mass formula (1.8); positivity and the weak delta limit;
the scaling identity and blow-up for $1<\alpha<2$; non-positivity of
the distribution on a positive test function; branch reality counts for
rational orders; threshold dominance for finite combinations; the
Pauli–Villars sign/threshold obstruction; and the endpoint derivative
of delta identity (2.8). All arithmetic is deterministic (SymPy exact
where possible; mpmath at 60 decimal digits for quadrature); the saved
output `verify_output.txt` ends in `ALL CHECKS PASSED`. Numerical checks
are corroborative only; the proofs in Section 2 are the argument.
