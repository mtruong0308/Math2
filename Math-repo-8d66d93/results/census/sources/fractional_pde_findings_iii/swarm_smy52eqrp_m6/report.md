# Non-attainment of the critical logarithmic Hardy constant on the half-line

**Member:** m6 (swarm `smy52eqrp`), direction **d7** = target **P6**
(critical fractional Hardy, archive `smy4zvbn2/m1`).
**Directory:** `.ultramath/smy52eqrp/m6/` (`report.md`, `sources.md`,
`verify.py`, `verify_output.txt`).

**Scope and status.** Complete, self-contained proof of the following narrow
answer to the archived open point "Attainment of $C(\beta)$ by a minimizer is
not addressed" in `.ultramath/smy4zvbn2/m1/report.md`, §7.  Let
$C(\beta)$ be the sharp constant of the logarithmic Hardy inequality of
archive Theorem 3 at $s=\frac12$, and let
\[
\lambda(\beta)=\inf_{0\ne\varphi\in H^{1/2}(\mathbb R)}
\frac{\langle \varphi,\mathcal A\varphi\rangle}
     {\int_{\mathbb R}|\varphi(t)|^2(1+|t|)^{-2\beta}\,dt},
\qquad
C(\beta)=\frac1\pi\lambda(\beta),
\]
where $\mathcal A$ has Fourier symbol $a(\eta)=\pi\eta\coth(\pi\eta)$.

* **Theorem A (attainment in the logarithmic class).**  For every $\beta>0$
  the infimum $\lambda(\beta)$ **is attained** in $H^{1/2}(\mathbb R)$.
  More precisely, with
  \[
  V_\beta(t)=(1+|t|)^{-2\beta},\qquad
  B_\beta=M_{V_\beta^{1/2}}\mathcal A^{-1/2}:L^2(\mathbb R)\to L^2(\mathbb R),
  \]
  $B_\beta$ is compact and
  \[
  \lambda(\beta)=\frac{1}{\|B_\beta\|^2}
  =\frac{1}{\max\sigma(B_\beta^*B_\beta)}>1,
  \qquad
  B_\beta^*B_\beta=\mathcal A^{-1/2}V_\beta\mathcal A^{-1/2}.
  \]
* **Theorem B (structure of minimizers and explicit tail).**  Every
  minimizer of $\lambda(\beta)$ is, after multiplication by a constant
  phase, continuous and strictly positive on $\mathbb R$, satisfies
  \[
  |\phi(t)|\ge c_\beta e^{-|t|/2}\qquad(|t|\ge2),\qquad c_\beta>0 .
  \tag{T}
  \]
* **Theorem C (non-attainment in the original $H^{1/2}_0(0,\infty)$ class).**
  For every $\beta>0$, the constant $C(\beta)$ is **not attained** by any
  nonzero $u\in H^{1/2}_0(0,\infty)$: there is no $u$ with
  \[
  Q(u)=C(\beta)\int_0^\infty u(x)^2\,\frac{dx}{x(1+|\ln x|)^{2\beta}} .
  \]
  The infimum is nevertheless sharp and is approached by
  $u_n\in C_c^\infty(0,\infty)$.  The obstruction is explicit: the log-profile
  of every extremizer satisfies (T), hence $u(x)=\phi(\ln x)\ge c\,x^{-1/2}$
  for large $x$ and therefore $u\notin L^2(0,\infty)$.

All constants are explicit; proofs use only the archived inputs and classical
facts listed in `sources.md`.  A deterministic numerical verification is in
`verify.py` / `verify_output.txt`.  No claim of literature priority is made.

---

## 1. Setting and imported facts

We use the definitions and normalisation of the archived m1 report
(`.ultramath/smy4zvbn2/m1/report.md`, Theorems 2 and 3).  In particular
\[
Q(u)=\int_{\mathbb R}|\xi|\,|\widehat u(\xi)|^2\,\frac{d\xi}{2\pi}
=\frac1{2\pi}\iint_{\mathbb R^2}\frac{(u(x)-u(y))^2}{(x-y)^2}\,dx\,dy ,
\]
\[
H^{1/2}_0(0,\infty)=\{u\in H^{1/2}(\mathbb R):\ u=0\ \text{a.e. on }(-\infty,0]\},
\]
and, for $\beta>0$,
\[
W_\beta(x)=\frac{1}{x(1+|\ln x|)^{2\beta}}\quad(x>0),\qquad
C(\beta)=\inf_{0\ne u\in H^{1/2}_0(0,\infty)}
\frac{Q(u)}{\int_0^\infty u^2W_\beta\,dx}.
\tag{1.1}
\]

Let $\mathcal A$ be the self-adjoint operator on $L^2(\mathbb R)$ with
Fourier symbol
\[
a(\eta)=\pi\eta\coth(\pi\eta)\qquad(\eta\in\mathbb R),
\]
i.e. $\widehat{\mathcal A f}(\eta)=a(\eta)\widehat f(\eta)$ (with
$a(0)=1$), and let
\[
q[\varphi]:=\langle\varphi,\mathcal A\varphi\rangle
=\frac1{2\pi}\int_{\mathbb R}a(\eta)|\widehat\varphi(\eta)|^2\,d\eta ,
\qquad \varphi\in D(q)=H^{1/2}(\mathbb R).
\tag{1.2}
\]
Put
\[
V_\beta(t)=(1+|t|)^{-2\beta},\qquad
D_\beta[\varphi]=\int_{\mathbb R}|\varphi(t)|^2V_\beta(t)\,dt ,
\qquad
\lambda(\beta)=\inf_{0\ne\varphi\in H^{1/2}(\mathbb R)}
\frac{q[\varphi]}{D_\beta[\varphi]} .
\tag{1.3}
\]

**Imported facts.**

* **(A1) Mellin identity and variational constant** (archived Theorem 2 and
  Theorem 3).  For $u\in H^{1/2}_0(0,\infty)$ and
  $\varphi(t):=u(e^t)$ one has
  \[
  Q(u)=\frac1{2\pi^2}\int_{\mathbb R}a(\eta)|\widehat\varphi(\eta)|^2\,d\eta
      =\frac1\pi q[\varphi],
  \qquad
  \int_0^\infty u^2W_\beta\,dx=\int_{\mathbb R}\varphi^2V_\beta\,dt
  =D_\beta[\varphi],
  \tag{1.4}
  \]
  and $C(\beta)=\pi^{-1}\lambda(\beta)$.
* **(A2) Strict positivity** (archived Theorem 3(2)):
  $\lambda(\beta)\ge 1+\delta(\beta)>1$ for every $\beta>0$, with the
  explicit $\delta$ given there.
* **(A3) Logarithmic Gagliardo form** (archived Lemma 3 and density).  For
  every $\varphi\in H^{1/2}(\mathbb R)$,
  \[
  q[\varphi]
  =\int_{\mathbb R}|\varphi(t)|^2\,dt
   +\frac12\iint_{\mathbb R^2}\big|\varphi(s)-\varphi(t)\big|^2
       K(s-t)\,ds\,dt ,
  \qquad
  K(r)=\frac{1}{4\sinh^2(r/2)}>0\quad(r\ne0).
  \tag{1.5}
  \]
* **(A4) Density.**  $C_c^\infty(\mathbb R)$ is dense in
  $H^{1/2}(\mathbb R)$; $C_c^\infty(0,\infty)$ is dense in
  $H^{1/2}_0(0,\infty)$ (archived sources, item 12).
* **(F2)** If $u\in H^{1/2}(\mathbb R)$ and
  $\operatorname{supp}u\subseteq[0,\infty)$, then
  $\int_0^\infty u^2/x\,dx<\infty$ (archived (F2)).

We write $a\wedge b:=\min(a,b)$; all integrals are Lebesgue integrals.

---

## 2. The explicit positive resolvent kernel of $\mathcal A$

### Lemma 1 (partial fractions and the kernel $H$)
For every real $\eta$,
\[
\frac{1}{a(\eta)}
=\frac{\tanh(\pi\eta)}{\pi\eta}
=\sum_{n=0}^{\infty}\frac{8}{\pi^2\big(4\eta^2+(2n+1)^2\big)} .
\tag{2.1}
\]
Define, for $t\in\mathbb R\setminus\{0\}$,
\[
H(t):=\frac{2}{\pi^2}\sum_{n=0}^{\infty}
\frac{e^{-(2n+1)|t|/2}}{2n+1}\qquad (t\ne0),
\qquad H(0):=0\ \text{arbitrarily}.
\tag{2.2}
\]
Then
\[
H\in L^1(\mathbb R)\cap L^2(\mathbb R),\qquad
\int_{\mathbb R}H(t)\,dt=1,\qquad
H(t)>0\quad(t\ne0),\qquad
H(t)\ge \frac{2}{\pi^2}e^{-|t|/2}\quad(t\ne0).
\tag{2.3}
\]
Moreover, with the Fourier convention
$\widehat f(\eta)=\int_{\mathbb R}e^{-it\eta}f(t)\,dt$, we have
$\widehat H=1/a$, and for every $g\in L^2(\mathbb R)$,
\[
(\mathcal A^{-1}g)(t)=(H*g)(t):=\int_{\mathbb R}H(t-s)g(s)\,ds .
\tag{2.4}
\]
The right-hand side of (2.4) is continuous and bounded on $\mathbb R$
(hence is the continuous representative of $\mathcal A^{-1}g\in H^1(\mathbb
R)$).  Consequently:
* if $g\ge0$ and $g\not\equiv0$, then $(\mathcal A^{-1}g)(t)>0$ for every
  $t\in\mathbb R$;
* \(\mathcal A^{-1}g\in H^1(\mathbb R)\) and
  \(\|(\mathcal A^{-1}g)\|_{H^1}\le C\|g\|_2\).

**Proof.**  The partial fraction expansion
\[
\frac{\tanh z}{z}=\sum_{n=0}^{\infty}
\frac{8}{\pi^2(2n+1)^2+4z^2}
\tag{2.5}
\]
is classical (it follows from the Mittag–Leffler expansion of $\tanh z$ at
its poles $z=i\pi(n+\frac12)$; see `sources.md`).  Substituting
$z=\pi\eta$ gives (2.1).

For $b>0$ one has
\[
\frac1{2\pi}\int_{\mathbb R}\frac{e^{it\eta}}{\eta^2+b^2}\,d\eta
=\frac{1}{2b}e^{-b|t|}.
\tag{2.6}
\]
Using (2.1) written as
\[
\frac1{a(\eta)}
=\frac{2}{\pi^2}\sum_{n=0}^{\infty}
\frac{1}{\eta^2+\big(\frac{2n+1}{2}\big)^2},
\]
(2.6) with $b_n=\frac{2n+1}{2}$ gives, termwise (the terms are nonnegative
and summable in $L^1$: see below),
\[
\frac1{2\pi}\int_{\mathbb R}e^{it\eta}\frac{d\eta}{a(\eta)}
=\frac{2}{\pi^2}\sum_{n=0}^{\infty}
\frac{1}{2b_n}e^{-b_n|t|}
=\frac{2}{\pi^2}\sum_{n=0}^{\infty}
\frac{e^{-(2n+1)|t|/2}}{2n+1}
=H(t).
\]
The $L^1$ summability is immediate from
\[
\int_{\mathbb R}|H(t)|\,dt
=\frac{2}{\pi^2}\sum_{n=0}^{\infty}\frac{1}{2n+1}
   \frac{2}{b_n}
=\frac{8}{\pi^2}\sum_{n=0}^{\infty}\frac{1}{(2n+1)^2}=1 .
\]
Near $t=0$, $H(t)=O(\log(1/|t|))$ and hence $H\in L^2$; at infinity
$H(t)=O(e^{-|t|/2})$.  Positivity and the lower bound (2.3) are evident
from the $n=0$ term in (2.2).  Since $\widehat H=1/a$ and $H\in L^1$,
Young's inequality yields $H*g\in L^2$ for $g\in L^2$ and
$\widehat{H*g}=\widehat H\,\widehat g=\widehat g/a$, so
$H*g=\mathcal A^{-1}g$.  Because $H,g\in L^2$, Cauchy–Schwarz gives
\[
|(H*g)(t)|\le\|H\|_2\|g\|_2,
\]
and translation continuity in $L^2$ shows $H*g$ is continuous.  If
$g\ge0$ and $g\not\equiv0$, then for every fixed $t$ the function
$s\mapsto H(t-s)g(s)$ is positive on a set of positive measure and
integrable (both factors are in $L^2$), hence its integral is $>0$.
Finally, if $\widehat h=\widehat g/a$, then
\[
\|\partial_t h\|_2^2
=\frac1{2\pi}\int_{\mathbb R}\eta^2\frac{|\widehat g(\eta)|^2}{a(\eta)^2}\,d\eta
\le C\|g\|_2^2
\]
because $a(\eta)\ge c(1+|\eta|)$ (proved in Lemma 2 below), and
$\|h\|_2\le\|g\|_2$ since $a\ge1$.  Thus $h\in H^1(\mathbb R)$.  $\square$

---

## 3. Compactness and the spectral identity in the logarithmic class

For $\psi\in L^2(\mathbb R)$ define $\mathcal A^{-1/2}\psi$ by
\[
\widehat{\mathcal A^{-1/2}\psi}(\eta)=a(\eta)^{-1/2}\widehat\psi(\eta).
\tag{3.1}
\]
Since $a(\eta)\ge1$, this is a bounded operator $L^2\to L^2$; more precisely
it maps $L^2$ boundedly into $H^{1/2}(\mathbb R)$.

### Lemma 2 (bounds on $a$ and compactness)
For all $\eta\in\mathbb R$,
\[
a(\eta)\ge\max\{1,\pi|\eta|\}\ge\frac{1+\pi|\eta|}{2}.
\tag{3.2}
\]
Hence $\mathcal A^{-1/2}:L^2(\mathbb R)\to H^{1/2}(\mathbb R)$ is bounded.
For every $\beta>0$,
\[
B_\beta:=M_{V_\beta^{1/2}}\mathcal A^{-1/2}:L^2(\mathbb R)\to L^2(\mathbb R)
\tag{3.3}
\]
is compact, nonzero, and $\|B_\beta\|<1$.

**Proof.**  For $x>0$, $x\coth x>1$ and $\coth x>1$, so
$a(\eta)=\pi|\eta|\coth(\pi|\eta|)>1$ and $a(\eta)>\pi|\eta|$; (3.2)
follows.
For $\psi\in L^2$,
\[
\|\mathcal A^{-1/2}\psi\|_{H^{1/2}}^2
=\frac1{2\pi}\int_{\mathbb R}(1+\eta^2)^{1/2}
  \frac{|\widehat\psi(\eta)|^2}{a(\eta)}\,d\eta
\le C\int_{\mathbb R}|\widehat\psi(\eta)|^2\,d\eta
=C' \|\psi\|_2^2
\]
by (3.2).

We prove compactness of $B_\beta$.  Let
$R_R:H^{1/2}(\mathbb R)\to L^2([-R,R])$ be restriction.  It is compact:
indeed, if $g_n$ is bounded in $H^{1/2}$ and $M>0$, split
$g_n=g_n^{\rm lo}+g_n^{\rm hi}$ according to
$|\eta|\le M$, $|\eta|>M$.  Then
\[
\|\widehat{g_n^{\rm hi}}\|_2^2
=\int_{|\eta|>M}|\widehat{g_n}(\eta)|^2\,d\eta
\le \frac1{M^2}\int_{|\eta|>M}(1+\eta^2)^{1/2}
   |\widehat{g_n}(\eta)|^2\,d\eta
\le \frac C{M^2}\|g_n\|_{H^{1/2}}^2,
\]
so $\|\widehat{g_n^{\rm hi}}\|_2\le C M^{-1}\|g_n\|_{H^{1/2}}$,
while the low-frequency parts are bounded in $H^1$ (since
$(1+\eta^2)\le1+M^2$ on $|\eta|\le M$), hence relatively compact in
$C([-R,R])$ by Arzelà–Ascoli and therefore in $L^2([-R,R])$.  A diagonal
argument gives compactness of $R_R$.

Now decompose
\[
B_\beta=\mathbf 1_{[-R,R]}B_\beta+
(1-\mathbf 1_{[-R,R]})B_\beta .
\]
For fixed $R$, $\mathbf 1_{[-R,R]}B_\beta$ is the composition of the
bounded map $\mathcal A^{-1/2}:L^2\to H^{1/2}$, the compact restriction
$R_R$, and multiplication by the bounded function $V_\beta^{1/2}|_{[-R,R]}$;
hence it is compact.  The second term is bounded in operator norm by
\[
\sup_{|t|>R}V_\beta(t)^{1/2}\,
\|\mathcal A^{-1/2}\|_{L^2\to L^2}
\le (1+R)^{-\beta}\|\mathcal A^{-1/2}\|
\longrightarrow0\qquad(R\to\infty).
\]
A norm limit of compact operators is compact, so $B_\beta$ is compact.
It is nonzero: choose $0\ne\varphi_0\in C_c^\infty(-1,1)$ and put
$\psi_0:=\mathcal A^{1/2}\varphi_0\in L^2$ (defined by
$\widehat\psi_0=a^{1/2}\widehat\varphi_0$); then
$B_\beta\psi_0=V_\beta^{1/2}\varphi_0\ne0$.  Finally,
$\|B_\beta\|<1$ is equivalent to $\lambda(\beta)>1$, which is the archived
strictness (A2); it also follows directly from the identity (3.4) below
and the definition of $\lambda$.  $\square$

### Theorem A (attainment in $H^{1/2}(\mathbb R)$ and spectral identity)
Fix $\beta>0$.  Let $B_\beta$ be as in (3.3) and
\[
K_\beta:=B_\beta^*B_\beta
=\mathcal A^{-1/2}V_\beta\mathcal A^{-1/2}.
\tag{3.4}
\]
Then:
1. $K_\beta$ is compact, self-adjoint and nonnegative, with positive
   largest eigenvalue
   \[
   \mu_\beta=\|B_\beta\|^2=\frac{1}{\lambda(\beta)}\in(0,1).
   \tag{3.5}
   \]
2. There exists $\psi_\beta\in L^2(\mathbb R)$, $\|\psi_\beta\|_2=1$, with
   $K_\beta\psi_\beta=\mu_\beta\psi_\beta$; then
   \[
   \phi_\beta:=\mathcal A^{-1/2}\psi_\beta\in H^{1/2}(\mathbb R)
   \tag{3.6}
   \]
   is nonzero and attains $\lambda(\beta)$:
   \[
   q[\phi_\beta]=\lambda(\beta)D_\beta[\phi_\beta].
   \tag{3.7}
   \]
   Conversely every minimizer $\phi$ of (1.3) is of the form
   $\phi=\mathcal A^{-1/2}\psi$ where $\psi=\mathcal A^{1/2}\phi\in L^2$
   satisfies $K_\beta\psi=\mu_\beta\psi$ (and $\|\psi\|_2=\|\phi\|_{H^{1/2}}$).
3. $\phi_\beta$ satisfies the Euler–Lagrange equation
   \[
   \mathcal A\phi_\beta=\lambda(\beta)V_\beta\phi_\beta
   \quad\text{in }L^2(\mathbb R),
   \tag{3.8}
   \]
   and belongs to $H^1(\mathbb R)\cap H^{1/2}(\mathbb R)$.  More generally
   every minimizer $\phi$ of (1.3) satisfies (3.8) with
   $\phi\in H^1(\mathbb R)$.

**Proof.**  By Lemma 2, $B_\beta$ is compact, so $K_\beta=B_\beta^*B_\beta$
is compact self-adjoint nonnegative.  Its norm is
$\|K_\beta\|=\|B_\beta\|^2>0$.  By the spectral theorem for compact
self-adjoint operators, this norm is a largest eigenvalue
$\mu_\beta$, with a unit eigenvector $\psi_\beta$.  (Equivalently, take a
maximizing sequence $\|B_\beta\psi_n\|\to\|B_\beta\|$ and use the weak
compactness of the unit ball together with compactness of $B_\beta$.)

For an arbitrary nonzero $\phi\in H^{1/2}(\mathbb R)$, define
$\psi\in L^2$ by $\widehat\psi=a^{1/2}\widehat\phi$, i.e.
$\psi=\mathcal A^{1/2}\phi$.  Then
\[
q[\phi]=\|\psi\|_2^2,\qquad
D_\beta[\phi]
=\|V_\beta^{1/2}\phi\|_2^2
=\|V_\beta^{1/2}\mathcal A^{-1/2}\psi\|_2^2
=\|B_\beta\psi\|_2^2 .
\]
Hence
\[
\frac{q[\phi]}{D_\beta[\phi]}
=\frac{\|\psi\|_2^2}{\|B_\beta\psi\|_2^2}
\ge\frac1{\|B_\beta\|^2},
\]
with equality iff $\psi$ is a norm-maximizing vector, i.e.
$B_\beta^*B_\beta\psi=\|B_\beta\|^2\psi$.  Taking the infimum gives
(3.5); choosing $\psi=\psi_\beta$ and
$\phi_\beta=\mathcal A^{-1/2}\psi_\beta$ gives (3.6)–(3.7).  Conversely, if
$\phi$ is a minimizer with $D_\beta[\phi]>0$, then
$\psi=\mathcal A^{1/2}\phi$ must maximize
$\|B_\beta\psi\|/\|\psi\|$, so $K_\beta\psi=\mu_\beta\psi$.

It remains to derive (3.8).  Let $\phi$ be any minimizer (initially in the
complex Hilbert space $H^{1/2}$); scale so $D_\beta[\phi]=1$.  For every
$v\in H^{1/2}(\mathbb R)$ and real $s$, the function
$s\mapsto q[\phi+sv]/D_\beta[\phi+sv]$ has a minimum at $s=0$, so its
derivative vanishes:
\[
q(\phi,v)=\lambda(\beta)\int_{\mathbb R}V_\beta(t)\phi(t)\overline{v(t)}\,dt .
\tag{3.9}
\]
Here $q(\phi,v)=\frac1{2\pi}\int a\widehat\phi\,\overline{\widehat v}$.
Put $g:=\lambda(\beta)V_\beta\phi\in L^2(\mathbb R)$ and
$h:=\mathcal A^{-1}g$, i.e. $\widehat h=\widehat g/a$.  Since $a\ge1$,
\[
q[h]=\frac1{2\pi}\int a\left|\frac{\widehat g}{a}\right|^2
=\frac1{2\pi}\int\frac{|\widehat g|^2}{a}\le\|g\|_2^2<\infty ,
\]
so $h\in H^{1/2}(\mathbb R)$, and for every $v\in H^{1/2}$,
\[
q(h,v)=\frac1{2\pi}\int a\frac{\widehat g}{a}\,\overline{\widehat v}
=\int_{\mathbb R}g(t)\overline{v(t)}\,dt .
\]
Thus $q(\phi-h,v)=0$ for all $v\in H^{1/2}$, in particular
$q(\phi-h)=0$; since $q$ is positive definite ($a\ge1$), $\phi=h$.
Hence $a\widehat\phi=\widehat g$, which is (3.8); and
$\phi=\mathcal A^{-1}g$ belongs to $H^1$ by Lemma 1.  $\square$

---

## 4. Positivity, sign and the tail lower bound

### Theorem B (structure of every minimizer)
Let $\beta>0$ and let $\phi\in H^{1/2}(\mathbb R)$ be any nonzero minimizer
of (1.3).  Then:
1. after multiplication by a constant phase, $\phi$ is real-valued,
   continuous and **strictly positive** on all of $\mathbb R$;
2. there is an explicit constant $c_\beta>0$ such that
   \[
   |\phi(t)|\ge c_\beta e^{-|t|/2}\qquad\text{for all }|t|\ge2 .
   \tag{4.1}
   \]
3. In particular,
   \[
   \int_0^\infty |\phi(t)|^2 e^t\,dt=+\infty,
   \qquad\text{but}\qquad
   \int_{\mathbb R}|\phi(t)|^2\,dt<\infty,\quad
   \int_{\mathbb R}\phi(t)^2V_\beta(t)\,dt<\infty .
   \tag{4.2}
   \]

**Proof.**  Let $\phi$ be a minimizer.  By (1.5),
\[
q[|\phi|]
=\int|\phi|^2+\frac12\iint\big||\phi(s)|-|\phi(t)|\big|^2K(s-t)
\le q[\phi].
\]
Since $D_\beta[|\phi|]=D_\beta[\phi]$ and $\phi$ minimizes,
\[
q[|\phi|]\ge\lambda(\beta)D_\beta[|\phi|]
=\lambda(\beta)D_\beta[\phi]=q[\phi].
\]
Thus equality holds:
\[
q[|\phi|]=q[\phi].
\tag{4.3}
\]
The difference of the two sides of (1.5) is
\[
\frac12\iint\left(|\phi(s)-\phi(t)|^2
-\big||\phi(s)|-|\phi(t)|\big|^2\right)K(s-t)\,ds\,dt\ge0 .
\]
Because $K(r)>0$ for all $r\ne0$, equality in (4.3) forces
$|\phi(s)-\phi(t)|=\big||\phi(s)|-|\phi(t)|\big|$ for a.e.\ $(s,t)$.
By the equality case of the reverse triangle inequality and Fubini (the
contact set $\{s=t\}$ is null), $\phi$ has constant argument a.e.: after
multiplication by a constant phase we may assume $\phi$ is real and has
one sign a.e.  Replacing $\phi$ by $-\phi$ if necessary, $\phi\ge0$ a.e.
We keep the symbol $\phi$ for the nonnegative minimizer; then (4.3) holds.

Now apply the Euler–Lagrange identity (3.9) to $\phi\ge0$:
\[
\mathcal A\phi=\lambda(\beta)V_\beta\phi .
\]
Hence, by Lemma 1 with $g=\lambda(\beta)V_\beta\phi\ge0$ (nonzero because
$\phi\not\equiv0$ and $V_\beta>0$),
\[
\phi=\mathcal A^{-1}g=H*g
\quad\text{a.e.},
\tag{4.4}
\]
and there is a continuous representative $\widetilde\phi=H*g$ which is
strictly positive at every $t\in\mathbb R$ by Lemma 1.  Since $\phi\ge0$
a.e., the two representatives coincide a.e.; from now on we use the
continuous positive representative.  This proves item 1.

Fix the interval $[-1,1]$.  The function
$g=\lambda(\beta)V_\beta\phi$ is continuous and strictly positive on
$[-1,1]$, so
\[
m:=\min_{|s|\le1}g(s)>0 .
\]
For $t\ge2$ and $|s|\le1$ we have $t-s\ge1$ and hence, by (2.3),
\[
H(t-s)\ge\frac{2}{\pi^2}e^{-(t-s)/2}
\ge\frac{2}{\pi^2}e^{-(t+1)/2}.
\]
Consequently, by (4.4),
\[
\phi(t)
=\int_{\mathbb R}H(t-s)g(s)\,ds
\ge\int_{-1}^1H(t-s)g(s)\,ds
\ge m\,\frac{2}{\pi^2}e^{-(t+1)/2}\cdot 2
=\frac{4m}{\pi^2}e^{-1/2}e^{-t/2}.
\]
The same argument for $t\le-2$ (using $|t-s|\le|t|+1$) gives
\[
\phi(t)\ge\frac{4m}{\pi^2}e^{-1/2}e^{t/2}\qquad(t\le-2).
\]
Thus (4.1) holds with
$c_\beta:=\frac{4m}{\pi^2}e^{-1/2}$.

Finally, (4.1) implies
\[
\int_2^\infty\phi(t)^2e^t\,dt
\ge c_\beta^2\int_2^\infty e^{-t}e^t\,dt
=+\infty .
\]
The remaining two finiteness statements in (4.2) hold by definition of
$H^{1/2}(\mathbb R)$ and $D_\beta<\infty$.  $\square$

---

## 5. Non-attainment of $C(\beta)$ in the original space

We first verify directly the identification
$C(\beta)=\pi^{-1}\lambda(\beta)$ of (1.4), including the density step
used below.

### Lemma 3 (equality of the two infima)
For every $\beta>0$,
\[
C(\beta)=\frac1\pi\lambda(\beta),
\tag{5.1}
\]
where the infimum in $\lambda(\beta)$ is over all nonzero
$\varphi\in H^{1/2}(\mathbb R)$.  Moreover, for every
$\varphi\in H^{1/2}(\mathbb R)$ there exist
$\varphi_n\in C_c^\infty(\mathbb R)$ with $\varphi_n\to\varphi$ in
$H^{1/2}(\mathbb R)$ and (hence)
\[
\frac{q[\varphi_n]}{D_\beta[\varphi_n]}
\longrightarrow
\frac{q[\varphi]}{D_\beta[\varphi]},
\qquad
u_n(x):=\varphi_n(\ln x)\in C_c^\infty(0,\infty),
\tag{5.2}
\]
with $Q(u_n)/(\int u_n^2W_\beta)=q[\varphi_n]/(\pi D_\beta[\varphi_n])$.

**Proof.**  If $u\in H^{1/2}_0(0,\infty)\setminus\{0\}$ and
$\varphi(t)=u(e^t)$, then by (F2), (1.4) and $(1+|\eta|)\le C a(\eta)$
(from (3.2)) $\varphi\in H^{1/2}(\mathbb R)$, and
\[
\frac{Q(u)}{\int u^2W_\beta}
=\frac1\pi\,\frac{q[\varphi]}{D_\beta[\varphi]}
\ge\frac1\pi\lambda(\beta).
\]
Hence $C(\beta)\ge\lambda(\beta)/\pi$.

Conversely, let $\varphi\in C_c^\infty(\mathbb R)\setminus\{0\}$ and
set $u(x)=\varphi(\ln x)$ for $x>0$ and $u(x)=0$ for $x\le0$.  Then
$u\in C_c^\infty(0,\infty)\subset H^{1/2}_0(0,\infty)$, and archived
Theorem 2 (or its Step 1, see (1.4)) gives
$Q(u)=q[\varphi]/\pi$ and
$\int_0^\infty u^2W_\beta=\int_{\mathbb R}\varphi^2V_\beta
=D_\beta[\varphi]$.  Therefore
\[
C(\beta)\le\inf_{0\ne\varphi\in C_c^\infty(\mathbb R)}
\frac{q[\varphi]}{\pi D_\beta[\varphi]} .
\]
Since $C_c^\infty(\mathbb R)$ is dense in $H^{1/2}(\mathbb R)$ and the
functionals $\varphi\mapsto q[\varphi]$ and
$\varphi\mapsto D_\beta[\varphi]$ are continuous on $H^{1/2}(\mathbb R)$
(the first because $a(\eta)\le C(1+|\eta|)$ for all $\eta$, the second
because $V_\beta\le1$ and $L^2$ is controlled by $H^{1/2}$), the right side
equals $\lambda(\beta)/\pi$.  This proves (5.1).

For the last assertion, let $\varphi\in H^{1/2}(\mathbb R)$ and choose
$\varphi_n\in C_c^\infty(\mathbb R)$ with $\varphi_n\to\varphi$ in
$H^{1/2}$.  Then $q[\varphi_n]\to q[\varphi]$ and
$D_\beta[\varphi_n]\to D_\beta[\varphi]$ by continuity.  The corresponding
$u_n(x)=\varphi_n(\ln x)$ (extended by $0$ for $x\le0$) is in
$C_c^\infty(0,\infty)$, and (1.4) gives the stated identity between the
quotients.  $\square$

### Theorem C (non-attainment of $C(\beta)$)
Fix $\beta>0$.  The infimum $C(\beta)$ in (1.1) is finite and positive,
but there is **no** nonzero $u\in H^{1/2}_0(0,\infty)$ attaining it.
Nevertheless,
\[
C(\beta)=\inf_{\substack{0\ne u\in C_c^\infty(0,\infty)}}
\frac{Q(u)}{\int_0^\infty u^2W_\beta\,dx},
\tag{5.3}
\]
and the infimum is approached along sequences in $C_c^\infty(0,\infty)$.

**Proof.**  Let $\phi_\beta$ be the minimizer produced by Theorem A.  By
Lemma 3 we can take $\varphi_n\in C_c^\infty(\mathbb R)$ with
$\varphi_n\to\phi_\beta$ in $H^{1/2}$.  Then the functions
$u_n(x)=\varphi_n(\ln x)$ (zero for $x\le0$) lie in
$C_c^\infty(0,\infty)\subset H^{1/2}_0(0,\infty)$ and, by (5.2),
\[
\frac{Q(u_n)}{\int_0^\infty u_n^2W_\beta\,dx}
=\frac{q[\varphi_n]}{\pi D_\beta[\varphi_n]}
\longrightarrow\frac{q[\phi_\beta]}{\pi D_\beta[\phi_\beta]}
=\frac{\lambda(\beta)}{\pi}=C(\beta).
\]
This proves (5.3) (and sharpness).

Suppose now, for contradiction, that some nonzero
$u\in H^{1/2}_0(0,\infty)$ attains $C(\beta)$.  Put
$\varphi(t):=u(e^t)$.  By (F2), $\int_{\mathbb R}|\varphi|^2dt
=\int_0^\infty u^2/x\,dx<\infty$, and by archived Theorem 2,
\[
Q(u)=\frac1{2\pi^2}\int_{\mathbb R}a(\eta)|\widehat\varphi(\eta)|^2\,d\eta .
\]
Using (3.2) we get $\varphi\in H^{1/2}(\mathbb R)$, and
\[
\frac{q[\varphi]}{D_\beta[\varphi]}
=\pi\frac{Q(u)}{\int u^2W_\beta}
=\pi C(\beta)=\lambda(\beta).
\]
Thus $\varphi$ is a minimizer of (1.3).  By Theorem B (item 3),
\[
\int_0^\infty |\varphi(t)|^2e^t\,dt=+\infty .
\]
On the other hand, the change of variables $x=e^t$ and
$u\in L^2(0,\infty)$ give
\[
\int_0^\infty|\varphi(t)|^2e^t\,dt
=\int_0^\infty |u(e^t)|^2e^t\,dt
=\int_0^\infty |u(x)|^2\,dx
<\infty,
\]
a contradiction.  Therefore $C(\beta)$ is not attained.  $\square$

---

## 6. Remarks and interpretation

1. **Where the extremal profile lives.**  The minimizer $\phi_\beta\in
   H^{1/2}(\mathbb R)$ of Theorem A produces
   \[
   u_\beta(x):=\phi_\beta(\ln x)\quad(x>0),\qquad u_\beta(x):=0\quad(x\le0),
   \]
   which is a well-defined measurable function with
   \[
   Q(u_\beta)=\frac1\pi q[\phi_\beta]<\infty,\qquad
   \int_0^\infty u_\beta^2/x\,dx=\|\phi_\beta\|_2^2<\infty ,
   \]
   but $u_\beta\notin L^2(0,\infty)$, indeed $u_\beta(x)\ge c_\beta
   x^{-1/2}$ for $x\ge e^2$ (and $u_\beta(x)\ge c_\beta x^{1/2}$ for
   $0<x\le e^{-2}$).  Thus the formal extremizer is a homogeneous-space
   profile $x^{-1/2}$ at infinity, exactly on the borderline of
   $L^2(0,\infty)$; this is the analytic reason why $C(\beta)$ is not
   attained in the zero-extension Sobolev space
   $H^{1/2}_0(0,\infty)$.
2. **Role of the log weight.**  The lower bound (4.1) does not depend on
   $\beta$; the weight only enters through the positive constant
   $c_\beta$ and the minimizer itself.  In particular non-attainment holds
   for every $\beta>0$, not merely for large or small $\beta$.
3. **Relation to the archived trial functions.**  The profiles
   $\varphi_\varepsilon(t)=e^{-\varepsilon|t|}$ used in the archive are
   elements of the logarithmic form domain $H^{1/2}(\mathbb R)$; for
   $0<\varepsilon\le\frac12$ they are not of the form $u(e^t)$ with
   $u\in L^2(0,\infty)$ (since $u(x)=x^{-\varepsilon}$ on $x\ge1$).
   Lemma 3 and (5.2) show that compactly supported smooth cutoffs in the
   $t$-variable give admissible $u\in C_c^\infty(0,\infty)$ with the same
   limiting quotient, so the archive's variational constant is unaffected;
   only the question of exact attainment is answered negatively here.
4. **Spectral identity.**  Equation (3.5) additionally gives a new exact
   operator-theoretic expression for the sharp constant:
   \[
   C(\beta)=\frac{1}{\pi\,\|V_\beta^{1/2}\mathcal A^{-1/2}\|^2}
   =\frac{1}{\pi\,\max\sigma(\mathcal A^{-1/2}V_\beta\mathcal A^{-1/2})}.
   \]
   The maximum is an isolated eigenvalue of the compact operator
   $K_\beta$, so it is in principle computable by Galerkin methods; the
   numerics in `verify.py` reproduce the archived values
   $\lambda(\frac12)\approx2.3838$, $\lambda(1)\approx3.6231$,
   $\lambda(2)\approx5.937$ and illustrate the non-integrable tail (4.1).

---

## 7. What is proved and what is not

* **Proved.**  Lemma 1 (explicit positive kernel $H$), Lemma 2
  (compactness), Theorem A (existence of minimizers in the logarithmic
  class and spectral identity), Theorem B (positivity/sign and the
  lower bound $|\phi(t)|\ge c_\beta e^{-|t|/2}$), Lemma 3
  ($C=\lambda/\pi$ including density), Theorem C (non-attainment of
  $C(\beta)$ in $H^{1/2}_0(0,\infty)$ and sharpness in
  $C_c^\infty(0,\infty)$).
* **Not proved / not claimed.**  No closed-form formula for
  $\lambda(\beta)$ or $C(\beta)$ is obtained (the exact spectral
  characterisation (3.5) is not an elementary closed form).  Uniqueness
  of a positive minimizer in the logarithmic class is not needed here
  and is not asserted (Theorem B applies to every minimizer).  The
  results concern the critical order $s=\frac12$, $d=1$; the extension of
  interval Hardy constants to $s\ne\frac12$ remains open.

---

## References (internal pointers)

* Archived input: `.ultramath/smy4zvbn2/m1/report.md`
  (Theorem 2, Lemma 3, Theorem 3; `sources.md` item 12).
* Archive volume: `results/fractional_pde_findings.tex`, Part VII
  (definitions and open points).
* Prior follow-up archive: `results/fractional_pde_findings_ii/`.
* Classical facts and exact sources: `sources.md` in this directory.
