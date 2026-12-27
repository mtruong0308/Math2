# Global strict modulus bound for the Mittag-Leffler mode $E_\alpha(-iy)$

**Member:** m8 (swarm `smy530777`)  
**Target:** Part I (time-fractional dynamics), open point 1 of the archived report `m1` of swarm `smy3ieoz7`, consolidated in `results/fractional_quantum_mechanics_findings.tex`.  
**Status:** complete analytic proof, with deterministic numerical verification in `verify.py` / `verify_output.txt`. No physical replacement claim and no literature-priority claim is made.

---

## 0. Scope and statement of the open point

For $\alpha>0$ let

$$
E_\alpha(z)=\sum_{k=0}^{\infty}\frac{z^k}{\Gamma(\alpha k+1)},\qquad E_\alpha:=E_{\alpha,1}.
\tag{0.1}
$$

The archived report `m1` proved that for every nonzero energy eigenstate of the dimensionally consistent Caputo time-fractional Schrödinger model

$$
i\,\frac{\hbar}{\tau^{1-\alpha}}\,{}^{C}D_{0+}^{\alpha}\psi(t)=H\psi(t),
\qquad 0<\alpha\le 2,
\tag{0.2}
$$

the scalar mode is $E_\alpha(-i\Omega_E t^\alpha)$ with $\Omega_E=\tau^{1-\alpha}E/\hbar$ (`m1`, Proposition 2.1 and Corollary 2.6). It established the small-$t$ sign law from the coefficient

$$
\kappa(\alpha)=\frac{1}{\Gamma(\alpha+1)^2}-\frac{2}{\Gamma(2\alpha+1)}<0
\quad(0<\alpha<1),
\tag{0.3}
$$

and the large-$y$ asymptotic

$$
E_\alpha(-iy)=-\frac{i}{y\,\Gamma(1-\alpha)}+O(y^{-2})\longrightarrow 0
\qquad(y\to\infty,\ 0<\alpha<1),
\tag{0.4}
$$

which is the classical contour-integral asymptotic (Gorenflo–Kilbas–Mainardi–Rogosin). Numerical evaluation suggested the global strict bound $|E_\alpha(-iy)|<1$ for all $y>0$ when $0<\alpha<1$, but `m1` listed this as open point 1: the only missing statement was a global proof (or a full extremum classification).

This report proves the global strict bound. More precisely, we construct explicitly a **non-atomic** probability measure $\nu_\alpha$ on $(0,\infty)$ for which $E_\alpha(-z)$ is the Laplace transform on the closed right half-plane. Consequently $E_\alpha(-iy)$ is the characteristic function of a non-atomic probability measure, so equality $|E_\alpha(-iy)|=1$ would force that measure to be concentrated on a countable arithmetic progression, which is impossible.

---

## 1. Main results

### Theorem 1.1 (Pollard–Feller measure and strict imaginary-axis bound)

Let $0<\alpha<1$. There exists a probability measure $\nu_\alpha$ on $(0,\infty)$ with the following properties.

1. **Laplace representation on the closed right half-plane.** For every complex $z$ with $\operatorname{Re}z\ge 0$,
   $$
   E_\alpha(-z)=\int_0^\infty e^{-zt}\,d\nu_\alpha(t).
   \tag{1.1}
   $$
   In particular, for every $y\in\mathbb R$,
   $$
   E_\alpha(-iy)=\int_0^\infty e^{-iyt}\,d\nu_\alpha(t)
   \tag{1.2}
   $$
   is the characteristic function of $\nu_\alpha$.

2. **Non-atomic support.** The distribution function of $\nu_\alpha$ is continuous; equivalently $\nu_\alpha(\{t\})=0$ for every $t\in\mathbb R$.

3. **Strict modulus bound.** For every $y>0$,
   $$
   \boxed{\ |E_\alpha(-iy)|<1\ }.
   \tag{1.3}
   $$
   At $y=0$, $E_\alpha(0)=1$. Hence $y=0$ is the unique global maximizer of $y\mapsto |E_\alpha(-iy)|$ on $[0,\infty)$, and
   $$
   \sup_{y>0}|E_\alpha(-iy)|=1
   $$
   is not attained.

### Corollary 1.2 (strict Born-mass loss for every positive time)

In the time-fractional Schrödinger model (0.2) of `m1`, let $H\phi_E=E\phi_E$ with $E\ne 0$ and let $\Omega_E=\tau^{1-\alpha}E/\hbar$. Then for every $t>0$,
$$
\frac{\|\psi_E(t)\|^2}{\|\phi_E\|^2}
=\left|E_\alpha(-i\Omega_E t^\alpha)\right|^2<1.
\tag{1.4}
$$
Thus the Born mass of every nonzero-energy eigenstate is strictly lost for **all** $t>0$, not merely for sufficiently small $t$. If $E=0$, then the mode is constant and the ratio equals $1$ for all $t$.

### Corollary 1.3 (sharpness of the endpoint $\alpha=1$)

At $\alpha=1$, $E_1(-iy)=e^{-iy}$ and $|E_1(-iy)|=1$ for every $y\in\mathbb R$. For $1<\alpha\le2$, the archived asymptotic (`m1`, Lemma 2.5) gives exponential growth:
$$
|E_\alpha(-iy)|\sim \frac1\alpha\exp\!\left(y^{1/\alpha}\cos\frac{\pi}{2\alpha}\right)\to\infty
\qquad(y\to\infty).
\tag{1.5}
$$
Hence $0<\alpha<1$ is exactly the order range in which the global strict bound (1.3) holds on the whole imaginary axis.

### Corollary 1.4 (strict contractivity in the closed right half-plane)

For every complex $z$ with $\operatorname{Re}z\ge0$ and $z\ne0$,
$$
|E_\alpha(-z)|<1,
\qquad
E_\alpha(0)=1.
\tag{1.6}
$$
In particular, $0<E_\alpha(-x)<1$ for every $x>0$.

*Proof.* This is immediate from (1.1) and the fact that $\nu_\alpha$ is a probability measure supported on $(0,\infty)$: for $\operatorname{Re}z>0$,
$$
|E_\alpha(-z)|\le\int_0^\infty e^{-(\operatorname{Re}z)t}\,d\nu_\alpha(t)<1,
$$
because $e^{-(\operatorname{Re}z)t}<1$ for every $t>0$ and $\nu_\alpha$ has no atom at $0$. For $\operatorname{Re}z=0$ and $z\ne0$, this is Theorem 1.1(3). $\square$

---

## 2. Proof of Theorem 1.1

The proof has four steps:

1. construct a probability measure $\sigma_\alpha$ on $[0,\infty)$ whose characteristic function is $\exp(-(-iy)^\alpha)$, and prove that $\sigma_\alpha$ is atomless;
2. apply the Feller–Pollard transformation $T=v^{-\alpha}$ to obtain the probability measure $\nu_\alpha$ on $(0,\infty)$;
3. prove the Laplace representation (1.1) by a two-dimensional Laplace-transform computation;
4. extend to the boundary $\operatorname{Re}z=0$ and use non-atomicity to exclude equality in the triangle inequality.

Throughout, all powers $s^\alpha$ with complex $s$ use the principal branch, $\arg s\in(-\pi,\pi]$. The only external analytic facts used are the classical Hankel contour representation (2.3) and Lévy's continuity theorem for characteristic functions; all other lemmas are proved below.

### 2.1 A negative-real-axis bound for $E_\alpha$

We first record a classical Hankel representation and an elementary consequence that will be used in the Laplace-uniqueness step.

**Lemma 2.1.** Let $0<\alpha<1$. For every $s>0$,
$$
E_\alpha(-s)=\frac{\sin(\pi\alpha)}{\pi}
\int_0^\infty e^{-r}\,
\frac{s\,r^{\alpha-1}}{r^{2\alpha}+2s r^\alpha\cos(\pi\alpha)+s^2}\,dr.
\tag{2.1}
$$
Consequently there exists a constant $M_\alpha<\infty$ (depending only on $\alpha$) such that
$$
0<E_\alpha(-s)\le M_\alpha\qquad\text{for all }s\ge 0.
\tag{2.2}
$$

*Proof.* The standard Hankel contour representation for $0<\alpha<1$ is
$$
E_\alpha(z)=\frac{1}{2\pi i}\int_{\mathcal H}
\frac{e^{\zeta}\zeta^{\alpha-1}}{\zeta^\alpha-z}\,d\zeta,
\tag{2.3}
$$
where $\mathcal H$ starts at $-\infty$ along the lower edge of the negative real axis, encircles the origin counterclockwise, and returns to $-\infty$ along the upper edge (Gorenflo–Kilbas–Mainardi–Rogosin; Podlubny). For $z=-s<0$ the denominator $\zeta^\alpha+s$ does not vanish on the principal sheet because $\zeta^\alpha$ has argument in $(-\pi\alpha,\pi\alpha)$ while $-s$ has argument $\pm\pi$. Deforming $\mathcal H$ to the two edges $\zeta=r e^{\pm i\pi}$, $r>0$, and noting that the small-circle contribution is $O(\varepsilon^\alpha)\to0$, we obtain
$$
E_\alpha(-s)=\frac{1}{2\pi i}\int_0^\infty e^{-r}r^{\alpha-1}
\left[
\frac{e^{-i\pi(\alpha-1)}}{r^\alpha e^{-i\pi\alpha}+s}
-\frac{e^{i\pi(\alpha-1)}}{r^\alpha e^{i\pi\alpha}+s}
\right]dr .
\tag{2.4}
$$
Writing $\varphi=\pi\alpha$ and using $e^{-i\pi(\alpha-1)}=-e^{-i\varphi}$, $e^{i\pi(\alpha-1)}=-e^{i\varphi}$, the bracket equals
$$
\frac{2i\,s\sin\varphi}
{r^{2\alpha}+2sr^\alpha\cos\varphi+s^2}.
\tag{2.5}
$$
Inserting (2.5) into (2.4) gives (2.1). The integrand in (2.1) is strictly positive for $s>0$, so $E_\alpha(-s)>0$.

For $0\le s\le1$, the power series gives the crude bound
$|E_\alpha(-s)|\le \sum_{k=0}^\infty 1/\Gamma(\alpha k+1)<\infty$
(the series converges because $\Gamma(\alpha k+1)$ grows faster than any exponential in $k$).
For $s\ge1$, put $c=|\cos(\pi\alpha)|<1$. The denominator $D$ satisfies
$$
\begin{aligned}
D&=s^2+2sr^\alpha\cos(\pi\alpha)+r^{2\alpha}
\ge s^2+r^{2\alpha}-2c\,s r^\alpha\\
&=(1-c)(s^2+r^{2\alpha})+c(s-r^\alpha)^2
\ge (1-c)(s^2+r^{2\alpha}).
\end{aligned}
\tag{2.6}
$$
Since $s/(s^2+r^{2\alpha})\le s/s^2=1/s\le1$ for $s\ge1$, (2.1) gives
$$
0<E_\alpha(-s)\le
\frac{\sin(\pi\alpha)}{\pi(1-c)}
\int_0^\infty e^{-r}r^{\alpha-1}\,dr
=\frac{\sin(\pi\alpha)\,\Gamma(\alpha)}{\pi(1-c)}.
\tag{2.7}
$$
Combining the two ranges yields (2.2). $\square$

### 2.2 Construction of the positive stable measure $\sigma_\alpha$

**Lemma 2.2 (Bernstein exponent integral).** For $0<\alpha<1$ and every complex $s$ with $\operatorname{Re}s\ge0$,
$$
C_\alpha\int_0^\infty (1-e^{-st})\,t^{-1-\alpha}\,dt=s^\alpha,
\qquad
C_\alpha:=\frac{\alpha}{\Gamma(1-\alpha)}.
\tag{2.8}
$$

*Proof.* For $\operatorname{Re}s>0$, integration by parts with $u=1-e^{-st}$, $dv=t^{-1-\alpha}dt$ gives
$$
\int_0^\infty(1-e^{-st})t^{-1-\alpha}dt
=\frac{s}{\alpha}\int_0^\infty e^{-st}t^{-\alpha}\,dt
=\frac{s}{\alpha}\,s^{\alpha-1}\Gamma(1-\alpha)
=\frac{\Gamma(1-\alpha)}{\alpha}s^\alpha.
\tag{2.9}
$$
The boundary terms vanish because $|1-e^{-st}|\le |s|t e^{|s|t}$ near $0$ and $|1-e^{-st}|\le2$ at infinity, while $\alpha\in(0,1)$. For $\operatorname{Re}s=0$, both sides of (2.8) are continuous in $s$ on the closed half-plane: the integrand is dominated by $C|s|t^{-\alpha}\mathbf 1_{(0,1)}+2t^{-1-\alpha}\mathbf 1_{(1,\infty)}$ for $s$ in a compact set, and dominated convergence applies. Hence the identity extends to $\operatorname{Re}s=0$. $\square$

**Proposition 2.3 (existence and atomlessness of $\sigma_\alpha$).** For every $0<\alpha<1$ there exists a Borel probability measure $\sigma_\alpha$ on $[0,\infty)$ such that

$$
\widehat{\sigma_\alpha}(y):=\int_0^\infty e^{iyt}\,d\sigma_\alpha(t)
=\exp\!\bigl(-(-iy)^\alpha\bigr),
\qquad y\in\mathbb R,
\tag{2.10}
$$
and
$$
\int_0^\infty e^{-st}\,d\sigma_\alpha(t)
=\exp(-s^\alpha),
\qquad s\ge0.
\tag{2.11}
$$
Moreover,
$$
|\widehat{\sigma_\alpha}(y)|
=\exp\!\bigl(-|y|^\alpha\cos(\pi\alpha/2)\bigr)\longrightarrow0
\qquad (|y|\to\infty),
\tag{2.12}
$$
and $\sigma_\alpha$ has no atoms.

*Proof.*

**Construction.** Fix $\varepsilon>0$ and define the finite measure
$$
\rho_\varepsilon(dt)=C_\alpha\,t^{-1-\alpha}\mathbf 1_{[\varepsilon,\infty)}(t)\,dt,
\qquad
m_\varepsilon:=\rho_\varepsilon([0,\infty))=\frac{\varepsilon^{-\alpha}}{\Gamma(1-\alpha)}<\infty.
\tag{2.13}
$$
Let
$$
\sigma_{\alpha,\varepsilon}
=e^{-m_\varepsilon}\sum_{k=0}^\infty\frac{\rho_\varepsilon^{*k}}{k!}
\tag{2.14}
$$
be the compound Poisson probability measure on $[0,\infty)$ with Lévy measure $\rho_\varepsilon$. Its characteristic function is
$$
\widehat{\sigma_{\alpha,\varepsilon}}(y)
=\exp\!\left(\int_{[0,\infty)}(e^{iyt}-1)\,\rho_\varepsilon(dt)\right)
=\exp\!\left(-\int_\varepsilon^\infty (1-e^{iyt})\,\rho(dt)\right),
\tag{2.15}
$$
where $\rho(dt)=C_\alpha t^{-1-\alpha}dt$ is the (infinite) Lévy measure. By Lemma 2.2 with $s=-iy$ and dominated convergence,
$$
\lim_{\varepsilon\downarrow0}\widehat{\sigma_{\alpha,\varepsilon}}(y)
=\exp\!\bigl(-(-iy)^\alpha\bigr).
\tag{2.16}
$$
The limit is continuous at $y=0$ (it equals $1$ there), so Lévy's continuity theorem yields a probability measure $\sigma_\alpha$ supported on $[0,\infty)$ with characteristic function (2.10). For $s>0$,
$$
\int_0^\infty e^{-st}\,d\sigma_{\alpha,\varepsilon}(t)
=\exp\!\left(-\int_\varepsilon^\infty(1-e^{-st})\,\rho(dt)\right)
\xrightarrow[\varepsilon\downarrow0]{} e^{-s^\alpha}
\tag{2.17}
$$
by (2.8). Since $e^{-st}$ is bounded and continuous and weak convergence preserves integrals of bounded continuous functions, (2.11) follows. In particular $\sigma_\alpha(\{0\})=0$ because $\int e^{-st}d\sigma_\alpha(t)\to0$ as $s\to\infty$ by dominated convergence.

**Decay of the characteristic function.** For $y>0$, the principal value is $(-iy)^\alpha=|y|^\alpha e^{-i\pi\alpha/2}$, whose real part is $|y|^\alpha\cos(\pi\alpha/2)>0$. For $y<0$ the real part is the same. Hence (2.12) holds.

**Atomlessness (Wiener's lemma).** We use the following standard fact, and include a proof for completeness.

*Claim (Wiener).* Let $\mu$ be a finite positive Borel measure on $\mathbb R$ with Fourier transform $\widehat\mu(\xi)=\int_{\mathbb R}e^{i\xi t}\,d\mu(t)$. Then
$$
\lim_{T\to\infty}\frac{1}{2T}\int_{-T}^{T}
\left(1-\frac{|\xi|}{T}\right)|\widehat\mu(\xi)|^2\,d\xi
=\frac12\sum_{x\in\mathbb R}\mu(\{x\})^2.
\tag{2.18}
$$
If $\widehat\mu(\xi)\to0$ as $|\xi|\to\infty$, then $\mu$ has no atoms.

Indeed, with $\operatorname{sinc}u=(\sin u)/u$ and $\operatorname{sinc}0=1$, the elementary triangular Fourier integral gives
$$
\frac{1}{2T}\int_{-T}^{T}\left(1-\frac{|\xi|}{T}\right)e^{i\xi u}\,d\xi
=\frac12\operatorname{sinc}^2\!\left(\frac{Tu}{2}\right)=:K_T(u)\ge0.
\tag{2.19}
$$
Therefore the left side of (2.18) equals
$A_T:=\iint_{\mathbb R^2}K_T(t-s)\,d\mu(t)d\mu(s)$.
Decompose $\mu=\mu_a+\mu_c$, where $\mu_a=\sum_x a_x\delta_x$ is the atomic part and $\mu_c$ is non-atomic. Expanding $A_T$ into four terms:

- the atomic-atomic term tends to $\frac12\sum_x a_x^2$, because $K_T(0)=\frac12$ and $K_T(u)\to0$ for $u\ne0$, with the double series dominated by $\frac12(\sum_x a_x)^2$;
- each cross term tends to $0$: for fixed $x$, $K_T(x-y)\to0$ for $y\ne x$ and is bounded by $\frac12$, while $\mu_c(\{x\})=0$; dominated convergence and then the sum over $x$ give the claim;
- for $\mu_c\times\mu_c$, split $|t-s|<\delta$ and $|t-s|\ge\delta$. On $|t-s|\ge\delta$ one has $K_T(t-s)\le 2/(T^2\delta^2)$. On $|t-s|<\delta$ one has $K_T\le\frac12$ and
  $$
  \iint_{|t-s|<\delta}d\mu_c(t)d\mu_c(s)
  =\int_{\mathbb R}\mu_c((t-\delta,t+\delta))\,d\mu_c(t)\longrightarrow0
  \tag{2.20}
  $$
  as $\delta\downarrow0$ by dominated convergence and $\mu_c(\{t\})=0$.
  Letting first $T\to\infty$ and then $\delta\downarrow0$ gives zero contribution.

This proves (2.18). If $\widehat\mu(\xi)\to0$ as $|\xi|\to\infty$, then $|\widehat\mu|^2\le1$ and dominated convergence (split $|\xi|\le M$ and $|\xi|\ge M$) gives $A_T\to0$. Then (2.18) forces $\sum_x\mu(\{x\})^2=0$, hence $\mu$ is atomless.

Applying the claim to $\mu=\sigma_\alpha$, whose Fourier transform tends to $0$ by (2.12), shows that $\sigma_\alpha$ is atomless. $\square$

### 2.3 The Feller–Pollard probability measure $\nu_\alpha$

Let
$$
F_\alpha(u):=\sigma_\alpha((0,u])\qquad(u>0).
\tag{2.21}
$$
By Proposition 2.3, $F_\alpha$ is continuous on $[0,\infty)$, nondecreasing, with $F_\alpha(0)=0$ and $F_\alpha(\infty)=1$. Define
$$
P_\alpha(t):=
\begin{cases}
1-F_\alpha(t^{-1/\alpha}), & t>0,\\[1mm]
0, & t\le0.
\end{cases}
\tag{2.22}
$$
Because $t\mapsto t^{-1/\alpha}$ is strictly decreasing and maps $(0,\infty)$ onto itself, $P_\alpha$ is continuous and nondecreasing on $[0,\infty)$, with $P_\alpha(0)=0$ and $P_\alpha(\infty)=1$. Therefore $P_\alpha$ is the cumulative distribution function of a unique probability measure $\nu_\alpha$ on $(0,\infty)$ (the law of $V^{-\alpha}$ when $V\sim\sigma_\alpha$). Since $P_\alpha$ is continuous, $\nu_\alpha$ has no atoms.

**Lemma 2.4 (Feller–Pollard Laplace representation).** For every $x>0$,
$$
E_\alpha(-x)=\int_0^\infty e^{-xt}\,d\nu_\alpha(t)
=x\int_0^\infty e^{-xt}P_\alpha(t)\,dt.
\tag{2.23}
$$

*Proof.* For $y>0$ define
$$
U(y):=\int_0^\infty e^{-t}\Bigl(1-F_\alpha\bigl(y\,t^{-1/\alpha}\bigr)\Bigr)\,dt.
\tag{2.24}
$$
Since $0\le1-F_\alpha\le1$, we have $0\le U(y)\le1$ and $U$ is continuous on $(0,\infty)$. We compute its Laplace transform in $y$. By Tonelli (all integrands are nonnegative),
$$
\begin{aligned}
\int_0^\infty e^{-sy}U(y)\,dy
&=\int_0^\infty e^{-t}\left[
\int_0^\infty e^{-sy}\Bigl(1-F_\alpha\bigl(y\,t^{-1/\alpha}\bigr)\Bigr)\,dy
\right]dt\\
&=\int_0^\infty e^{-t}\,t^{1/\alpha}
\left[\int_0^\infty e^{-s t^{1/\alpha}u}(1-F_\alpha(u))\,du\right]dt .
\end{aligned}
\tag{2.25}
$$
Since $1-F_\alpha(u)=\sigma_\alpha((u,\infty))$ (because $\sigma_\alpha(\{0\})=0$), Tonelli gives, for every $q>0$,
$$
\int_0^\infty e^{-qu}(1-F_\alpha(u))\,du
=\int_0^\infty\left(\int_0^v e^{-qu}\,du\right)d\sigma_\alpha(v)
=\frac{1-\int_0^\infty e^{-qv}\,d\sigma_\alpha(v)}{q}
=\frac{1-e^{-q^\alpha}}{q},
\tag{2.26}
$$
where we used (2.11) at $s=q$ (note $\int_0^\infty e^{-qv}d\sigma_\alpha(v)=e^{-q^\alpha}$). Putting $q=s t^{1/\alpha}$ in (2.26), the bracket in (2.25) equals
$\bigl(1-e^{-s^\alpha t}\bigr)/(s t^{1/\alpha})$. Hence
$$
\begin{aligned}
\int_0^\infty e^{-sy}U(y)\,dy
&=\frac1s\int_0^\infty e^{-t}(1-e^{-s^\alpha t})\,dt\\
&=\frac1s\left(1-\frac1{1+s^\alpha}\right)
=\frac{s^{\alpha-1}}{1+s^\alpha}.
\end{aligned}
\tag{2.27}
$$
On the other hand, for $s>1$ we may integrate the entire power series term by term:
$$
\begin{aligned}
\int_0^\infty e^{-sy}E_\alpha(-y^\alpha)\,dy
&=\sum_{k=0}^\infty\frac{(-1)^k}{\Gamma(\alpha k+1)}
\int_0^\infty e^{-sy}y^{\alpha k}\,dy\\
&=\sum_{k=0}^\infty\frac{(-1)^k}{s^{\alpha k+1}}
=\frac{s^{\alpha-1}}{1+s^\alpha}.
\end{aligned}
\tag{2.28}
$$
Termwise integration is justified by absolute convergence for $s>1$:
$\sum_k\int_0^\infty e^{-sy}y^{\alpha k}/\Gamma(\alpha k+1)\,dy
=\sum_k s^{-\alpha k-1}<\infty$.

We now use uniqueness of Laplace transforms for bounded continuous functions. Indeed, if $h$ is bounded and continuous on $(0,\infty)$ and $\int_0^\infty e^{-sy}h(y)dy=0$ for all $s>1$, then for any fixed $s_1>1$ the function $y\mapsto e^{-s_1y}h(y)$ belongs to $L^1(0,\infty)$. Its Fourier transform at frequency $\tau\in\mathbb R$ is the Laplace transform of $h$ at $s_1-i\tau$, which vanishes by analytic continuation from the real interval $(1,\infty)$ to the half-plane $\operatorname{Re}s>1$. Hence $e^{-s_1 y}h(y)=0$ a.e., and by continuity $h\equiv0$.

Both $U(y)$ and $E_\alpha(-y^\alpha)$ are bounded and continuous on $(0,\infty)$: the first because $0\le U\le1$, the second by Lemma 2.1 applied to $s=y^\alpha\ge0$ (so $|E_\alpha(-y^\alpha)|\le M_\alpha$). Since their Laplace transforms agree for all $s>1$ by (2.27)–(2.28), we obtain
$$
U(y)=E_\alpha(-y^\alpha)\qquad(y>0).
\tag{2.29}
$$
Putting $y=x^{1/\alpha}$ and then substituting $t=xu$ in (2.24) gives
$$
E_\alpha(-x)
=\int_0^\infty e^{-t}\Bigl(1-F_\alpha\bigl(x^{1/\alpha}t^{-1/\alpha}\bigr)\Bigr)\,dt
=x\int_0^\infty e^{-xu}\Bigl(1-F_\alpha\bigl(u^{-1/\alpha}\bigr)\Bigr)\,du
=x\int_0^\infty e^{-xu}P_\alpha(u)\,du.
\tag{2.30}
$$
Finally, since $P_\alpha$ is a continuous cumulative distribution function with $P_\alpha(0)=0$ and $P_\alpha(\infty)=1$, Stieltjes integration by parts on $[0,R]$ and letting $R\to\infty$ gives
$$
x\int_0^\infty e^{-xu}P_\alpha(u)\,du
=\int_0^\infty e^{-xu}\,d\nu_\alpha(u).
\tag{2.31}
$$
This proves (2.23). $\square$

### 2.4 Boundary extension and proof of strictness

We now extend (2.23) from positive real $x$ to the closed right half-plane.

**Lemma 2.5 (boundary values).** For every complex $z$ with $\operatorname{Re}z\ge0$,
$$
E_\alpha(-z)=\int_0^\infty e^{-zt}\,d\nu_\alpha(t).
\tag{2.32}
$$

*Proof.* Define
$$
G(z):=\int_0^\infty e^{-zt}\,d\nu_\alpha(t),
\qquad \operatorname{Re}z\ge0.
\tag{2.33}
$$
Because $\nu_\alpha$ is a probability measure and $|e^{-zt}|\le1$ for $\operatorname{Re}z\ge0$, the integral converges absolutely and is continuous on the closed half-plane by dominated convergence. It is holomorphic on the open half-plane $\operatorname{Re}z>0$ (differentiation under the integral is justified by the bound $|t e^{-zt}|\le t e^{-(\operatorname{Re}z)t}$, which is integrable against the finite measure $\nu_\alpha$; or by Morera plus Fubini). For real $x>0$, Lemma 2.4 gives $G(x)=E_\alpha(-x)$. The function $z\mapsto E_\alpha(-z)$ is entire, since $E_\alpha$ is entire. By the identity theorem, $G(z)=E_\alpha(-z)$ for all $\operatorname{Re}z>0$. For $z=iy$ on the boundary, take $z_n=\frac1n+iy$; continuity of both sides gives
$$
E_\alpha(-iy)=G(iy)=\int_0^\infty e^{-iyt}\,d\nu_\alpha(t).
\tag{2.34}
$$
$\square$

**Proof of Theorem 1.1.** Part 1 is Lemma 2.5, and part 2 is the continuity of $P_\alpha$ established before Lemma 2.4. For part 3, let $y>0$ and suppose for contradiction that $|E_\alpha(-iy)|=1$. By (2.34),
$$
1=\left|\int_0^\infty e^{-iyt}\,d\nu_\alpha(t)\right|,
\qquad \nu_\alpha(\mathbb R)=1,\qquad |e^{-iyt}|=1.
\tag{2.35}
$$
Equality in the triangle inequality for the probability measure $\nu_\alpha$ and the unit-modulus function $t\mapsto e^{-iyt}$ implies that there exists $\lambda\in\mathbb C$ with $|\lambda|=1$ such that
$$
e^{-iyt}=\lambda\qquad \nu_\alpha\text{-a.e.}
\tag{2.36}
$$
(Indeed, with $\lambda=\int e^{-iyt}\,d\nu_\alpha$, one has
$0\le\int|e^{-iyt}-\lambda|^2\,d\nu_\alpha
=2-2\operatorname{Re}\bigl(\bar\lambda\int e^{-iyt}\,d\nu_\alpha\bigr)=0$.)
Hence $\nu_\alpha$ is concentrated on the countable set
$$
\Lambda_{y,\lambda}:=
\{t\in\mathbb R:\ yt+\arg\lambda\in 2\pi\mathbb Z\}.
\tag{2.37}
$$
But $P_\alpha$ is continuous, so $\nu_\alpha$ has no atoms and therefore $\nu_\alpha(\Lambda_{y,\lambda})=0$ for every countable set $\Lambda_{y,\lambda}$, contradicting $\nu_\alpha(\mathbb R)=1$. Thus $|E_\alpha(-iy)|<1$ for every $y>0$. At $y=0$, $E_\alpha(0)=1$. This completes the proof of Theorem 1.1. $\square$

---

## 3. Consequences and remarks

### 3.1 Proof of Corollary 1.2

Let $H\phi_E=E\phi_E$ with $E\ne0$. In the spectral notation of `m1` (Corollary 2.6),
$$
\psi_E(t)=E_\alpha(-i\Omega_E t^\alpha)\phi_E,
\qquad \Omega_E=\frac{\tau^{1-\alpha}E}{\hbar}\in\mathbb R\setminus\{0\}.
\tag{3.1}
$$
At any $t>0$, set $y:=|\Omega_E|t^\alpha>0$. If $\Omega_E>0$, the argument is $-iy$; if $\Omega_E<0$, the argument is $+iy$. Since $E_\alpha(\bar z)=\overline{E_\alpha(z)}$ (the series has real coefficients),
$$
|E_\alpha(+iy)|=|E_\alpha(-iy)|.
\tag{3.2}
$$
Therefore Theorem 1.1(3) gives
$$
\frac{\|\psi_E(t)\|^2}{\|\phi_E\|^2}
=|E_\alpha(-i\Omega_E t^\alpha)|^2
=|E_\alpha(-iy)|^2<1
\qquad(t>0).
\tag{3.3}
$$
If $E=0$, then $\Omega_E=0$ and $E_\alpha(0)=1$. This proves Corollary 1.2.

### 3.2 Relation to the archived results

- The representation (1.1) recovers the Pollard–Bernstein representation used in `m1` (4.6)–(4.7) and makes the passage to the imaginary axis rigorous via boundary continuity (Lemma 2.5).
- The strictness statement (1.3) is the missing global argument in `m1`, open point 1. The key additional point is the explicit atomlessness of the representing measure, proved here from the positive stable subordinator measure $\sigma_\alpha$ and Wiener's lemma.
- The asymptotic (0.4) of `m1` is not needed for the strict inequality; it is consistent with it and describes the endpoint at infinity.
- No statement here about $\alpha=1$ or $\alpha>1$ is new: these endpoints are in `m1` Corollary 2.6 and are recalled only to indicate sharpness.

### 3.3 Equivalent equality-case reformulation

The proof gives a useful general criterion: for $0<\alpha<1$ and $y>0$,
$$
|E_\alpha(-iy)|=1
\quad\Longleftrightarrow\quad
\nu_\alpha\text{ is supported on an arithmetic progression of spacing }2\pi/y.
\tag{3.4}
$$
Since $\nu_\alpha$ is non-atomic, the right-hand side never occurs. This is exactly the obstruction that makes the inequality strict for every finite positive $y$.

---

## 4. Numerical corroboration

The deterministic script `verify.py` (output saved in `verify_output.txt`) performs the following checks, all using high-precision arithmetic (`mpmath`):

1. **Exact $\alpha=1/2$ model.** The measure $\nu_{1/2}$ has the explicit probability density
   $$
   p_{1/2}(t)=\frac{1}{\sqrt\pi}e^{-t^2/4},\qquad t>0,
   \tag{4.1}
   $$
   (because $E_{1/2}(-z)=e^{z^2}\operatorname{erfc}(z)$). The script verifies $\int_0^\infty p_{1/2}=1$, the Laplace identity $E_{1/2}(-x)=\int_0^\infty e^{-xt}p_{1/2}(t)\,dt$, the characteristic identity $E_{1/2}(-iy)=\int_0^\infty e^{-iyt}p_{1/2}(t)\,dt$, and the closed modulus formula
   $$
   |E_{1/2}(-iy)|^2
   =e^{-2y^2}\left[1+\frac4\pi\left(\int_0^y e^{u^2}\,du\right)^2\right]<1
   \qquad(y>0).
   \tag{4.2}
   $$
2. **Strict bound grid.** For a grid of $\alpha\in(0,1)$ and $y>0$, the defining series of $E_\alpha(-iy)$ is summed at 200-digit precision; every value satisfies $|E_\alpha(-iy)|^2<1$ with an explicit positive margin, and the small-$y$ coefficient $\kappa(\alpha)$ of (0.3) is negative.
3. **Hankel formula and Laplace-transform identity.** The real-axis Hankel formula (2.1) is compared with the power series for several $(\alpha,s)$; the identity
   $\int_0^\infty e^{-sy}E_\alpha(-y^\alpha)\,dy=s^{\alpha-1}/(1+s^\alpha)$
   is checked numerically at $\alpha=1/2$ (where $E_{1/2}(-y^{1/2})=e^y\operatorname{erfc}(\sqrt y)$).
4. **Feller–Pollard transform at $\alpha=1/2$.** With $P_{1/2}(t)=\operatorname{erf}(t/2)$, the identity $E_{1/2}(-x)=x\int_0^\infty e^{-xt}P_{1/2}(t)\,dt$ is verified.
5. **Endpoint sharpness.** At $\alpha=1$, $|E_1(-iy)|=1$ is checked; at $\alpha=3/2$ and moderate $y$, $|E_\alpha(-iy)|>1$ is checked, consistent with (1.5).

All numerical checks corroborate the analytic proof; none is used as a substitute for a proof.

---

## 5. Summary of the result

For every $0<\alpha<1$,
$$
|E_\alpha(-iy)|<1\quad\text{for all }y>0,
\qquad
E_\alpha(0)=1,
\qquad
\lim_{y\to\infty}|E_\alpha(-iy)|=0.
$$
The strict inequality is global and exact; its proof rests on the non-atomicity of the Pollard–Feller probability measure $\nu_\alpha$ constructed in Theorem 1.1 (equality at any $y>0$ would force $\nu_\alpha$ onto a countable arithmetic progression of spacing $2\pi/y$). This settles open point 1 of archived report `m1` in the affirmative.
