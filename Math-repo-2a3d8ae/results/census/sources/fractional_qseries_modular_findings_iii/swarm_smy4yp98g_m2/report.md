# Reciprocity of twisted Epstein zeta functions, simple trivial zeros, and rational-twist Dirichlet series

**Member m2, swarm smy4yp98g, direction d5 (D4: twisted Epstein zeta arithmetic and higher-dimensional torus kernels).**

This report continues volume II, archive `swarm_smy4wuytj_m2`. All results below are unconditional and self-contained apart from the classical facts listed in §7 and `sources.md`. Numerical checks are in `verify.py`; `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 0. What is new, and what is imported

Let $d\ge1$, $\alpha\in(\mathbb R/\mathbb Z)^d$, $\alpha\notin\mathbb Z^d$, and put
\[
  E_\alpha(w):=\sum_{m\in\mathbb Z^d\setminus\{0\}}\frac{e^{2\pi i\,\alpha\cdot m}}{|m|^w},
  \qquad
  Z_\alpha(s):=\sum_{n\in\mathbb Z^d}\frac{1}{|n-\alpha|^s}.
\tag{0.1}
\]
Here $E_\alpha$ is the additive-twist Epstein zeta of volume II (entire for $\alpha\notin\mathbb Z^d$, with $E_\alpha(0)=-1$ and $E_\alpha(-2k)=0$ for $k\ge1$), and $Z_\alpha$ is the shifted (inhomogeneous) Epstein zeta; $Z_\alpha(s)$ converges absolutely for $\operatorname{Re}s>d$. For $d=1$, $\alpha=r/N$ with $1\le r<N$ and $\operatorname{Re}w>1$,
\[
  E_{r/N}(w)=2C_{r/N}(w),\qquad
  C_{r/N}(w)=\sum_{m\ge1}\frac{\cos(2\pi mr/N)}{m^w}.
\tag{0.2}
\]

**Imported archived facts** (volume II, `swarm_smy4wuytj_m2/report.md`; not proved again):
Theorem 1.3 (entire continuation of $E_\alpha$ via $I_\alpha$, its values at $0$ and at $-2k$, and vertical bounds);
the rational-twist representation and integer value table (Theorem 3.1);
the trace formula (Theorem 3.3(1)) and the character/Gauss-sum decomposition (Theorem 3.4, Example 3.6);
the rational-point evaluation (1.9) of the periodic Riesz kernel
\[
  K_s^{(d)}(r/N)=\sum_{\substack{a\in\mathbb Z^d\\ a\equiv r\pmod N}}\left|\frac aN\right|^{-d-s}
  \qquad(\operatorname{Re}s>0,\ r\not\equiv0\pmod N).
\tag{0.3}
\]

**New results proved here.**

1. **Higher-dimensional reciprocity (Theorem 2.1).** For every $d\ge1$, every real $\alpha\notin\mathbb Z^d$ and all $s\in\mathbb C$,
   \[
     \pi^{-s/2}\Gamma(s/2)\,Z_\alpha(s)
       =\pi^{-(d-s)/2}\Gamma\!\Big(\frac{d-s}{2}\Big)\,
          E_\alpha(d-s),
   \]
   equivalently $E_\alpha(w)=\pi^{w-d/2}\Gamma\big(\frac{d-w}{2}\big)/\Gamma(w/2)\,Z_\alpha(d-w)$. This is the $d$-dimensional form of Hurwitz's formula and applies to rational and irrational real twists alike.
2. **Simple trivial zeros and exact derivatives (Corollary 2.3).** For every real $\alpha\notin\mathbb Z^d$ and every $k\ge1$, the zero of $E_\alpha$ at $w=-2k$ is **simple**, with
   \[
     E_\alpha'(-2k)=(-1)^k\frac{k!}{2}\,\pi^{-2k-d/2}\Gamma\!\Big(k+\frac d2\Big)Z_\alpha(d+2k)\ne0.
   \]
   In particular higher-order vanishing at $w=-2k$ is impossible. Exact values at all negative odd integers are also obtained (Corollary 2.3(3)).
3. **Rational twists in every dimension and torus kernels (Corollary 2.4).** For $\alpha=r/N$ one has the congruence-restricted Epstein formula; moreover the periodic Riesz kernel at a rational point satisfies
   \[
     K_s^{(d)}(r/N)=\pi^{s+d/2}\frac{\Gamma(-s/2)}{\Gamma((d+s)/2)}\,E_{r/N}(-s).
   \]
   Hence $s\mapsto K_s^{(d)}(r/N)$ extends meromorphically to $\mathbb C$ with a single simple pole at $s=0$ of residue $\omega_{d-1}=2\pi^{d/2}/\Gamma(d/2)$ and zeros at $s=-d-2k$ ($k\ge0$), of order $1+\operatorname{ord}_{w=d+2k}E_{r/N}(w)$ (in particular simple whenever $E_{r/N}(d+2k)\ne0$); the apparent poles at $s=2,4,\dots$ are cancelled by the simple zeros of Corollary 2.3.
4. **A trace identity in dimension $d$ (Corollary 2.5).**
   $\sum_{a\in(\mathbb Z/N)^d,\,a\ne0}E_{a/N}(w)=(N^{d-w}-1)Z_0^{(d)}(w)$, where $Z_0^{(d)}$ is the unshifted Epstein zeta.
5. **The 1D rational-twist series (Theorems 3.1–3.3).**
   - Exact Hurwitz reciprocity for $C_{r/N}(w)$ at all $w$.
   - **Settles the open question on the order of vanishing:** $w=-2k$ is a simple zero for every $N\ge2$, $1\le r<N$, $k\ge1$, with
     \[
       C_{r/N}'(-2k)=(-1)^k\frac{(2k)!}{4(2\pi)^{2k}}
         \left[\zeta\!\Big(2k+1,\frac rN\Big)+\zeta\!\Big(2k+1,1-\frac rN\Big)\right]\ne0.
     \]
   - Exact positive-odd formula
     \[
       C_{r/N}(2j+1)=(-1)^j\frac{(2\pi)^{2j}}{(2j)!}
       \left[\zeta'\!\Big(-2j,\frac rN\Big)+\zeta'\!\Big(-2j,1-\frac rN\Big)\right].
     \]
6. **Arithmetic consequences (Theorem 3.4).** For $N\in\{2,3,4,6\}$ all $C_{r/N}(2j+1)$ are explicit nonzero rational multiples of $\zeta(2j+1)$; at $j=1$ they are irrational by Apéry's theorem. For every $N\ge2$, at least one of $C_{1/N}(3),\dots,C_{(N-1)/N}(3)$ is irrational. For $N=5$ the exact decomposition into $\zeta(3)$ and $L(3,\chi_5)$ is given, with $C_{1/5}(3)+C_{2/5}(3)=-\frac{12}{25}\zeta(3)$. Individual transcendence for even nonprincipal characters remains open; we state precisely what is and is not proved.
7. **Complex-twist no-go (Proposition 4.1).** If $\operatorname{Im}\alpha\ne0$, the additive-twist Dirichlet series $\sum' e^{2\pi i\alpha\cdot m}|m|^{-w}$ diverges for every $w\in\mathbb C$ because its terms are unbounded. Thus the real-twist reciprocity of Theorem 2.1 is the natural maximal domain; no naive complex additive twist exists.

**Not claimed / still open.** Closed elementary formulas for the spectral fractional Green kernel of $(-\Delta_{S^d})^{s/2}$ on $S^d$ for noninteger $s$ (and all $d\ge4$) are not treated here (we only settle the torus/Riesz rational-point kernel and its exact meromorphic structure). The transcendence of individual $C_{r/N}(2j+1)$ for $N$ with even nonprincipal characters is not decided; it is reduced to the corresponding Dirichlet $L$-values.

---

## 1. Setup and the two Epstein zeta functions

For $\alpha\in\mathbb R^d$, let
\[
  \theta_\alpha(t):=\sum_{m\in\mathbb Z^d}e^{2\pi i\,\alpha\cdot m}e^{-\pi t|m|^2},
  \qquad
  \psi_\alpha(t):=\sum_{n\in\mathbb Z^d}e^{-\pi t|n-\alpha|^2}
  \qquad(t>0).
\tag{1.1}
\]
The $d$-dimensional Poisson summation formula for the Gaussian gives
\[
  \theta_\alpha(t)=t^{-d/2}\psi_\alpha(1/t),
  \qquad
  \psi_\alpha(t)=t^{-d/2}\theta_\alpha(1/t)
  \qquad(t>0).
\tag{1.2}
\]
If $\alpha\notin\mathbb Z^d$, then $|\theta_\alpha(t)-1|=O(e^{-\pi t})$ as $t\to\infty$ (first series) and $\theta_\alpha(t)=O(t^{-d/2}e^{-c/t})$ as $t\to0^+$ (second series); similarly $\psi_\alpha(t)=O(t^{-d/2})$ as $t\to0^+$ and $\psi_\alpha(t)=O(e^{-\pi\delta^2 t})$ as $t\to\infty$, where $\delta=\operatorname{dist}(\alpha,\mathbb Z^d)>0$.

For $\operatorname{Re}s>d$,
\[
  \int_0^\infty t^{s/2-1}\psi_\alpha(t)\,dt
  =\Gamma(s/2)\pi^{-s/2}Z_\alpha(s).
\tag{1.3}
\]
By splitting at $t=1$ and using (1.2) we now obtain the analytic continuation and the reciprocity law.

**Lemma 1.1 (split form and continuation of $Z_\alpha$).** For $\alpha\notin\mathbb Z^d$ and all $s\in\mathbb C$,
\[
  \pi^{-s/2}\Gamma(s/2)Z_\alpha(s)
   =\frac{2}{s-d}
    +\int_1^\infty u^{\frac{d-s}{2}-1}\big(\theta_\alpha(u)-1\big)\,du
    +\int_1^\infty t^{\frac s2-1}\psi_\alpha(t)\,dt .
\tag{1.4}
\]
Both integrals converge absolutely and locally uniformly in $s$; thus $Z_\alpha$ is meromorphic on $\mathbb C$ with a single simple pole at $s=d$ of residue
\[
  \operatorname*{Res}_{s=d}Z_\alpha(s)
   =\frac{2\pi^{d/2}}{\Gamma(d/2)}=\omega_{d-1}=|S^{d-1}|.
\tag{1.5}
\]

**Proof.** For $\operatorname{Re}s>d$ we have, by (1.3),
\[
  \Lambda_Z(s):=\pi^{-s/2}\Gamma(s/2)Z_\alpha(s)
   =\int_0^1 t^{\frac s2-1}\psi_\alpha(t)\,dt
    +\int_1^\infty t^{\frac s2-1}\psi_\alpha(t)\,dt .
\]
In the first integral use $\psi_\alpha(t)=t^{-d/2}\theta_\alpha(1/t)$ and substitute $u=1/t$:
\[
  \int_0^1 t^{\frac s2-1}\psi_\alpha(t)\,dt
   =\int_1^\infty u^{\frac{d-s}{2}-1}\theta_\alpha(u)\,du
   =\int_1^\infty u^{\frac{d-s}{2}-1}\big(\theta_\alpha(u)-1\big)\,du
    +\int_1^\infty u^{\frac{d-s}{2}-1}\,du ,
\]
where the last integral equals $2/(s-d)$ for $\operatorname{Re}s>d$. This gives (1.4). Because $\theta_\alpha(u)-1$ decays exponentially at $u=\infty$ and $\psi_\alpha(t)$ decays exponentially at $t=\infty$, the two integrals in (1.4) are entire in $s$. The only singularity is the explicit pole at $s=d$ with residue $2$; multiplying by $\pi^{s/2}/\Gamma(s/2)$ gives (1.5). $\square$

---

## 2. Reciprocity, simple zeros, and higher-dimensional rational twists

We recall from volume II (Theorem 1.3) the entire function
\[
  \Phi_\alpha(w):=\pi^{-w/2}\Gamma(w/2)E_\alpha(w)
   =I_\alpha(w)-\frac2w,
\tag{2.1}
\]
where
\[
  I_\alpha(w)=\int_0^1 t^{\frac w2-1}\theta_\alpha(t)\,dt
   +\int_1^\infty t^{\frac w2-1}\big(\theta_\alpha(t)-1\big)\,dt
\tag{2.2}
\]
is entire in $w$; hence $\Phi_\alpha$ is holomorphic except for a simple pole at $w=0$ with residue $-2$, and $\Phi_\alpha(0)$ finite part equals $I_\alpha(0)$. (Formula (2.1) is the archived identity (1.17); we use it as starting point.)

**Theorem 2.1 ($d$-dimensional reciprocity).** Let $d\ge1$, $\alpha\in\mathbb R^d\setminus\mathbb Z^d$. For all $s\in\mathbb C$, as an identity of meromorphic functions,
\[
  \boxed{\;
  \pi^{-s/2}\Gamma(s/2)\,Z_\alpha(s)
    =\pi^{-(d-s)/2}\Gamma\!\Big(\frac{d-s}{2}\Big)\,E_\alpha(d-s).
  \;}
\tag{2.3}
\]
Equivalently, for all $w\in\mathbb C$,
\[
  E_\alpha(w)=\pi^{w-d/2}\,
   \frac{\Gamma\big(\frac{d-w}{2}\big)}{\Gamma(w/2)}\,Z_\alpha(d-w).
\tag{2.4}
\]
In particular $Z_\alpha(s)$ is holomorphic away from $s=d$, where it has the simple pole (1.5).

**Proof.** Put $s=d-w$ in (2.2):
\[
  \Phi_\alpha(d-s)
   =\int_0^1 u^{\frac{d-s}{2}-1}\theta_\alpha(u)\,du
    +\int_1^\infty u^{\frac{d-s}{2}-1}\big(\theta_\alpha(u)-1\big)\,du
    -\frac{2}{d-s}.
\tag{2.5}
\]
In the first integral substitute $u=1/t$ and use $\theta_\alpha(1/t)=t^{d/2}\psi_\alpha(t)$:
\[
  \int_0^1 u^{\frac{d-s}{2}-1}\theta_\alpha(u)\,du
   =\int_1^\infty t^{\frac{s}{2}-1}\psi_\alpha(t)\,dt.
\]
Comparing (2.5) with (1.4) gives $\Phi_\alpha(d-s)=\pi^{-s/2}\Gamma(s/2)Z_\alpha(s)$ for the region where both were derived ($\operatorname{Re}s>d$), hence everywhere by analytic continuation. Since $\Phi_\alpha(w)=\pi^{-w/2}\Gamma(w/2)E_\alpha(w)$, this is (2.3), and (2.4) follows by replacing $s$ by $d-w$. $\square$

**Proposition 2.2 (rapidly convergent incomplete-gamma representation).** For all $w\in\mathbb C$ with $w\ne0$, and with $\Gamma(a,x)$ the upper incomplete gamma function (analytic in $a$ for $x>0$),
\[
 \Phi_\alpha(w)=
  \sum_{n\in\mathbb Z^d}
    (\pi|n-\alpha|^2)^{-\frac{d-w}{2}}
    \Gamma\!\Big(\frac{d-w}{2},\pi|n-\alpha|^2\Big)
  +\sum_{m\in\mathbb Z^d\setminus\{0\}}
    e^{2\pi i\,\alpha\cdot m}
    (\pi|m|^2)^{-\frac w2}\Gamma\!\Big(\frac w2,\pi|m|^2\Big)
  -\frac2w.
\tag{2.6}
\]
Both series converge absolutely and locally uniformly in $w$. The same two sums (without the pole term) give $\pi^{-s/2}\Gamma(s/2)Z_\alpha(s)$ at $s=d-w$.

**Proof.** In (2.2), split $\int_0^1$ and replace $\theta_\alpha(t)$ by $t^{-d/2}\psi_\alpha(1/t)$; substituting $u=1/t$ and using the definition of $\psi_\alpha$ yields
\[
  \int_0^1 t^{\frac w2-1}\theta_\alpha(t)\,dt
   =\sum_{n\in\mathbb Z^d}\int_1^\infty u^{\frac{d-w}{2}-1}e^{-\pi u|n-\alpha|^2}\,du,
\]
and the remaining integral in (2.2) is
\[
  \int_1^\infty t^{\frac w2-1}(\theta_\alpha(t)-1)\,dt
   =\sum_{m\ne0}e^{2\pi i\,\alpha\cdot m}
      \int_1^\infty t^{\frac w2-1}e^{-\pi t|m|^2}\,dt.
\]
The elementary Gaussian integral $\int_1^\infty t^{a-1}e^{-xt}\,dt=x^{-a}\Gamma(a,x)$ ($x>0$) gives (2.6). Uniform convergence follows from the large-$x$ estimate $\Gamma(a,x)\sim x^{a-1}e^{-x}$. $\square$

**Corollary 2.3 (simple trivial zeros and exact derivatives in dimension $d$).** Let $d\ge1$ and let $\alpha\in\mathbb R^d\setminus\mathbb Z^d$. Then:
1. For every $k\ge1$, $E_\alpha$ has a **simple** zero at $w=-2k$, and
   \[
     \boxed{\;
     E_\alpha'(-2k)=(-1)^k\frac{k!}{2}\,
       \pi^{-2k-d/2}\Gamma\!\Big(k+\frac d2\Big)\,Z_\alpha(d+2k).
     \;}
   \tag{2.7}
   \]
   The right side is nonzero because $Z_\alpha(d+2k)=\sum_n|n-\alpha|^{-d-2k}\in(0,\infty)$; in particular the sign of $E_\alpha'(-2k)$ is $(-1)^k$ and no higher-order vanishing at $w=-2k$ occurs.
2. $E_\alpha(0)=-1$ (recovered as the $w\to0$ limit of (2.4)).
3. For every $j\ge0$,
   \[
     E_\alpha(-(2j+1))
      =(-1)^{j+1}\pi^{-(2j+2)-d/2}
        \Gamma\!\Big(j+\frac{d+1}{2}\Big)\Gamma\!\Big(j+\frac32\Big)
        Z_\alpha(d+2j+1)\ne0.
   \tag{2.8}
   \]
   For $d=1$ and $\alpha=r/N$ this recovers volume II (3.5).

**Proof.** In (2.4) set $w=-2k$. By the standard expansion $1/\Gamma(-k+\varepsilon)=(-1)^k k!\varepsilon+O(\varepsilon^2)$ ($\varepsilon\to0$) applied at $\varepsilon=w/2+k=(w+2k)/2$,
\[
  E_\alpha(w)=\pi^{w-d/2}\Gamma\!\Big(\frac{d-w}{2}\Big)Z_\alpha(d-w)
   \cdot\frac{(-1)^k k!}{2}(w+2k)+O((w+2k)^2).
\]
Evaluating at $w=-2k$ gives (2.7) because $Z_\alpha(d-w)=Z_\alpha(d+2k)+O(w+2k)$. The positivity of each summand gives $Z_\alpha(d+2k)>0$ (and finiteness since $d+2k>d$). At $w=0$ write $w=d-s$ in (2.3): near $s=d$, $\pi^{-s/2}\Gamma(s/2)Z_\alpha(s)=2/(s-d)+O(1)$ by Lemma 1.1, while $\pi^{-(d-s)/2}\Gamma((d-s)/2)E_\alpha(d-s)$ has the same polar part forcing $E_\alpha(0)=-1$. For (2.8), use (2.4) at $w=-(2j+1)$, the reflection formula $1/\Gamma(-j-\tfrac12)=(-1)^{j+1}\Gamma(j+\tfrac32)/\pi$, and $Z_\alpha(d+2j+1)>0$. $\square$

**Corollary 2.4 (rational twists and periodic Riesz kernels in dimension $d$).** Let $N\ge2$, $a\in\mathbb Z^d$ with $a\not\equiv0\pmod N$, and set $\alpha=a/N$.
1. For all $w\in\mathbb C$,
   \[
     E_{a/N}(w)=\pi^{w-d/2}\frac{\Gamma\big(\frac{d-w}{2}\big)}{\Gamma(w/2)}
       \,N^{d-w}\!\!\sum_{\substack{k\in\mathbb Z^d\\ k\equiv -a\pmod N}}|k|^{-(d-w)}.
   \tag{2.9}
   \]
   In particular, for $k\ge1$,
   \[
     E_{a/N}'(-2k)=(-1)^k\frac{k!}{2}\pi^{-2k-d/2}\Gamma\!\Big(k+\frac d2\Big)
       N^{d+2k}\!\!\sum_{\substack{k'\in\mathbb Z^d\\ k'\equiv -a\pmod N}}|k'|^{-(d+2k)}.
   \tag{2.10}
   \]
2. Let $K_s^{(d)}(r/N)$ be the periodic Riesz kernel at a rational point defined in (0.3) (volume II (1.9)), with $r\not\equiv0\pmod N$. Then
   \[
     \boxed{\;
     K_s^{(d)}(r/N)=\pi^{s+d/2}\frac{\Gamma(-s/2)}{\Gamma((d+s)/2)}\,E_{r/N}(-s)
     \qquad(s\in\mathbb C).
     \;}
   \tag{2.11}
   \]
   Consequently $s\mapsto K_s^{(d)}(r/N)$ extends meromorphically to all of $\mathbb C$, has a single simple pole at $s=0$ with residue $\omega_{d-1}=2\pi^{d/2}/\Gamma(d/2)$, and vanishes at $s=-d-2k$ ($k\ge0$) with order $1+\operatorname{ord}_{w=d+2k}E_{r/N}(w)$: indeed $\Gamma((d+s)/2)$ has a simple pole there and $E_{r/N}$ is entire. (The zero is simple whenever $E_{r/N}(d+2k)\ne0$; e.g. for $d=1$ and $N\in\{2,3,4,6\}$ by (3.6).) In particular the apparent poles of the right side at $s=2,4,\dots$ are cancelled by the simple zeros (2.7), so $K_s^{(d)}(r/N)$ is holomorphic on $\{s:\operatorname{Re}s>0\}$, as the convergent series (0.3) requires.

**Proof.** (1) For $\alpha=a/N$,
\[
  Z_{a/N}(s)=\sum_{n\in\mathbb Z^d}\Big|n-\frac aN\Big|^{-s}
   =N^s\sum_{n\in\mathbb Z^d}|Nn-a|^{-s}
   =N^s\sum_{\substack{k\in\mathbb Z^d\\ k\equiv-a\pmod N}}|k|^{-s}.
\]
Substitute into (2.4). (2) The change of variables $a=r+Nn$ in (0.3) gives
\[
  K_s^{(d)}(r/N)=N^{d+s}\sum_{\substack{a\in\mathbb Z^d\\ a\equiv r\pmod N}}|a|^{-d-s}
   =N^{d+s}\sum_{\substack{k\in\mathbb Z^d\\ k\equiv -r\pmod N}}|k|^{-d-s}
   =Z_{r/N}(d+s),
\]
using the symmetry $a\mapsto-a$. Hence (2.4) at $w=-s$ gives (2.11). The pole at $s=0$ comes from $\Gamma(-s/2)\sim-2/s$ times $E_{r/N}(0)=-1$ and $\pi^{d/2}/\Gamma(d/2)$; the zeros at $s=-d-2k$ come from the simple poles of $\Gamma((d+s)/2)$ in the denominator. At $s=2k$ ($k\ge1$), $\Gamma(-s/2)$ has a simple pole while $E_{r/N}(-s)$ has the simple zero at $w=-2k$ from (2.7); their quotient is holomorphic. $\square$

**Corollary 2.5 (trace identity in dimension $d$).** Let $N\ge2$ and let
\[
  Z_0^{(d)}(w):=\sum_{m\in\mathbb Z^d\setminus\{0\}}|m|^{-w}
\]
be the unshifted Epstein zeta (meromorphic, pole at $w=d$). Then for all $w\in\mathbb C$,
\[
  \boxed{\;
  \sum_{\substack{a\in(\mathbb Z/N\mathbb Z)^d\\ a\ne0}}E_{a/N}(w)
    =\big(N^{d-w}-1\big)Z_0^{(d)}(w).
  \;}
\tag{2.12}
\]
In particular, for $d=1$ this is $\sum_{r=1}^{N-1}E_{r/N}(w)=2(N^{1-w}-1)\zeta(w)$, i.e. volume II (3.11) for $C_{r/N}=E_{r/N}/2$.

**Proof.** For $\operatorname{Re}w>d$, summing the absolutely convergent defining series over $a\in(\mathbb Z/N)^d$ gives
\[
  \sum_{a\in(\mathbb Z/N)^d}E_{a/N}(w)
   =\sum_{m\ne0}|m|^{-w}\sum_{a\in(\mathbb Z/N)^d}e^{2\pi i\,a\cdot m/N}
   =N^d\sum_{m\ne0,\ N\mid m}|m|^{-w}
   =N^{d-w}Z_0^{(d)}(w).
\]
The $a=0$ term is $E_0(w)=Z_0^{(d)}(w)$; subtracting gives (2.12). Both sides are meromorphic in $w$ (the factor $N^{d-w}-1$ cancels the pole of $Z_0^{(d)}$ at $w=d$), so the identity extends to all $w$ by analytic continuation. $\square$

---

## 3. The rational-twist Dirichlet series $C_{r/N}$ in dimension one

Throughout this section $N\ge2$, $1\le r<N$, $a:=r/N$.

### 3.1 Hurwitz reciprocity

**Theorem 3.1 (reciprocity for $C_{r/N}$).** For all $w\in\mathbb C$ (with removable singularities interpreted by continuity),
\[
  \boxed{\;
  C_{r/N}(w)=\frac{(2\pi)^w}{4\,\Gamma(w)\cos(\pi w/2)}
    \left[\zeta\!\Big(1-w,\frac rN\Big)
         +\zeta\!\Big(1-w,1-\frac rN\Big)\right].
  \;}
\tag{3.1}
\]
Equivalently,
\[
  C_{r/N}(w)=\frac{\pi^{w-1/2}}{2}\,
    \frac{\Gamma\big(\frac{1-w}{2}\big)}{\Gamma(w/2)}
    \left[\zeta\!\Big(1-w,\frac rN\Big)
         +\zeta\!\Big(1-w,1-\frac rN\Big)\right].
\tag{3.2}
\]

**Proof.** Take $d=1$, $\alpha=r/N$ in Theorem 2.1. Then $E_\alpha(w)=2C_{r/N}(w)$ and
\[
  Z_{r/N}(s)=\sum_{n\in\mathbb Z}\Big|n-\frac rN\Big|^{-s}
   =\zeta\!\Big(s,\frac rN\Big)+\zeta\!\Big(s,1-\frac rN\Big)
   \qquad(\operatorname{Re}s>1).
\tag{3.3}
\]
Thus (2.4) gives (3.2). To pass to (3.1), use the duplication formula
$\Gamma(w)=2^{w-1}\pi^{-1/2}\Gamma(w/2)\Gamma((w+1)/2)$ and the reflection formula
$\Gamma((1-w)/2)\Gamma((1+w)/2)=\pi/\cos(\pi w/2)$:
\[
  \frac{(2\pi)^w}{4\Gamma(w)\cos(\pi w/2)}
   =\frac{2^w\pi^w}{4\cdot 2^{w-1}\pi^{-1/2}\Gamma(w/2)\Gamma((w+1)/2)\cos(\pi w/2)}
   =\frac{\pi^{w+1/2}}{2\,\Gamma(w/2)\cos(\pi w/2)\Gamma((w+1)/2)}
   =\frac{\pi^{w-1/2}\Gamma((1-w)/2)}{2\,\Gamma(w/2)}.
\]
$\square$

### 3.2 Simple zeros at $w=-2k$ and the exact derivative

**Theorem 3.2 (order of vanishing at negative even integers).** Let $N\ge2$, $1\le r<N$, $k\ge1$. Then $C_{r/N}$ has a **simple zero** at $w=-2k$, and
\[
  \boxed{\;
  C_{r/N}'(-2k)=(-1)^k\frac{(2k)!}{4(2\pi)^{2k}}
    \left[\zeta\!\Big(2k+1,\frac rN\Big)
         +\zeta\!\Big(2k+1,1-\frac rN\Big)\right]\ne0.
  \;}
\tag{3.4}
\]
The bracket is positive, so the sign of $C_{r/N}'(-2k)$ is $(-1)^k$ and the zero is simple for every $N,r,k$. This answers the open question on the order of vanishing of $C_{r/N}$ at $w=-2k$.

**Proof.** This is Corollary 2.3(1) with $d=1$, $E_{r/N}=2C_{r/N}$, using (3.3) for $Z_{r/N}(2k+1)$. Explicitly, from (3.1), at $w=-2k$ the cosine factor equals $(-1)^k\ne0$, while the standard Gamma expansion gives $1/\Gamma(-2k+\varepsilon)=(-1)^{2k}(2k)!\,\varepsilon+O(\varepsilon^2)=(2k)!\,\varepsilon+O(\varepsilon^2)$; hence
\[
  C_{r/N}(w)=\frac{(2\pi)^{-2k}(2k)!}{4(-1)^k}
   \left[\zeta\!\Big(2k+1,\frac rN\Big)+\zeta\!\Big(2k+1,1-\frac rN\Big)\right](w+2k)+O((w+2k)^2),
\]
which is (3.4). Positivity of $\zeta(s,a)$ for $s>1$, $a>0$, gives nonvanishing. $\square$

### 3.3 Values at positive odd integers

**Theorem 3.3 (positive odd values via Hurwitz derivatives).** For every $j\ge0$,
\[
  \boxed{\;
  C_{r/N}(2j+1)=(-1)^j\frac{(2\pi)^{2j}}{(2j)!}
   \left[\zeta'\!\Big(-2j,\frac rN\Big)
        +\zeta'\!\Big(-2j,1-\frac rN\Big)\right].
  \;}
\tag{3.5}
\]
For $j=0$ this is $C_{r/N}(1)=-\log(2\sin(\pi r/N))$, in agreement with volume II Theorem 3.1(5). For $j\ge1$ this gives an exact expression for the positive odd values, complementary to the Bernoulli formula of volume II (3.3) at positive even integers.

**Proof.** Put $a=r/N$, $w_0=2j+1$, and
\[
  S(w):=\zeta(1-w,a)+\zeta(1-w,1-a).
\]
By the standard Hurwitz value $\zeta(-n,a)=-B_{n+1}(a)/(n+1)$ and the symmetry $B_{2j+1}(1-a)=-B_{2j+1}(a)$,
\[
  S(w_0)=\zeta(-2j,a)+\zeta(-2j,1-a)
   =-\frac{B_{2j+1}(a)+B_{2j+1}(1-a)}{2j+1}=0.
\]
Moreover $S'(w)=-[\zeta'(1-w,a)+\zeta'(1-w,1-a)]$, so
$S'(w_0)=-[\zeta'(-2j,a)+\zeta'(-2j,1-a)]$. Also
$\cos(\pi w/2)=-\frac{\pi}{2}\sin(\pi w_0/2)(w-w_0)+O((w-w_0)^2)
=-\frac{\pi}{2}(-1)^j(w-w_0)+O((w-w_0)^2)$.
Taking the limit $w\to w_0$ in (3.1) (L'Hôpital) yields
\[
  C_{r/N}(w_0)
   =\frac{(2\pi)^{w_0}}{4\Gamma(w_0)}
     \frac{S'(w_0)}{-\frac{\pi}{2}(-1)^j}
   =(-1)^j\frac{(2\pi)^{2j}}{(2j)!}
     \left[\zeta'(-2j,a)+\zeta'(-2j,1-a)\right].
\]
At $j=0$ the same computation with $\zeta'(0,a)=\log\Gamma(a)-\frac12\log(2\pi)$ gives
$-[\log\Gamma(a)+\log\Gamma(1-a)-\log(2\pi)]=-\log(2\sin\pi a)$. $\square$

### 3.4 Arithmetic consequences at positive odd integers

**Theorem 3.4 (arithmetic of $C_{r/N}(2j+1)$).**
Complementing the character decomposition of volume II (Theorem 3.4, Example 3.6):

1. **Conductors $N\in\{2,3,4,6\}$: all even characters are principal.** For $j\ge1$ and $1\le r<N$ reduced:
   \[
   \begin{aligned}
     C_{1/2}(2j+1)&=(2^{-2j}-1)\zeta(2j+1),\\
     C_{r/3}(2j+1)&=\frac{3^{-2j}-1}{2}\,\zeta(2j+1)\quad(r=1,2),\\
     C_{r/4}(2j+1)&=2^{-(2j+1)}(2^{-2j}-1)\zeta(2j+1)\quad(r=1,3),\\
     C_{1/6}(2j+1)&=\frac{6^{2j+1}+6-3\cdot2^{2j+1}-2\cdot3^{2j+1}}
        {2\cdot 6^{2j+1}}\,\zeta(2j+1)
        \quad(r=1,5),
   \end{aligned}
   \tag{3.6}
   \]
   (and $C_{2/6}=C_{1/3}$, $C_{3/6}=C_{1/2}$, $C_{4/6}=C_{2/3}$). All coefficients are nonzero rational numbers. Hence at $j=1$ these values are nonzero rational multiples of $\zeta(3)$ and therefore **irrational** by Apéry's theorem. For $j\ge2$, each is irrational if and only if $\zeta(2j+1)$ is irrational (unconditionally open for individual odd zeta values).
2. **Every modulus.** For every $N\ge2$, by the trace identity (2.12) with $d=1$ at $w=3$,
   \[
     \sum_{r=1}^{N-1}C_{r/N}(3)=(N^{-2}-1)\zeta(3)=-\frac{N^2-1}{N^2}\zeta(3),
   \]
   which is irrational by Apéry. Hence at least one of $C_{1/N}(3),\dots,C_{(N-1)/N}(3)$ is irrational; more generally, if $\zeta(2j+1)$ is irrational, at least one of $C_{1/N}(2j+1),\dots,C_{(N-1)/N}(2j+1)$ is irrational.
3. **The first even nonprincipal case $N=5$.** Let $\chi_5$ be the Legendre character modulo $5$, $L(w,\chi_5)=\sum_{n\ge1}\chi_5(n)n^{-w}$. Volume II Example 3.6 gives
   \[
     C_{1/5}(w)=\Big(-\frac14+\frac{5^{1-w}}4\Big)\zeta(w)+\frac{\sqrt5}{4}L(w,\chi_5),
     \qquad
     C_{2/5}(w)=\Big(-\frac14+\frac{5^{1-w}}4\Big)\zeta(w)-\frac{\sqrt5}{4}L(w,\chi_5).
   \tag{3.7}
   \]
   At $w=3$,
   \[
     C_{1/5}(3)=-\frac{6}{25}\zeta(3)+\frac{\sqrt5}{4}L(3,\chi_5),
     \qquad
     C_{2/5}(3)=-\frac{6}{25}\zeta(3)-\frac{\sqrt5}{4}L(3,\chi_5),
   \tag{3.8}
   \]
   so
   \[
     C_{1/5}(3)+C_{2/5}(3)=-\frac{12}{25}\zeta(3)
     \quad\text{(irrational by Apéry)},\qquad
     C_{1/5}(3)-C_{2/5}(3)=\frac{\sqrt5}{2}L(3,\chi_5)\ne0.
   \]
   Here $L(3,\chi_5)\ne0$ by the absolutely convergent Euler product. Thus at least one of $C_{1/5}(3),C_{2/5}(3)$ is irrational; the question whether $L(3,\chi_5)/\zeta(3)\in\mathbb Q$ (equivalently, whether both are rational multiples of $\zeta(3)$) is open. The individual algebraic/transcendence nature of $C_{1/5}(2j+1)$ and $C_{2/5}(2j+1)$ for $j\ge1$ is equivalent to that of $L(2j+1,\chi_5)/\zeta(2j+1)$ and is not decided here.

**Proof.** (1) Substituting $w=2j+1$ in volume II (3.10) for $N=6$, in the elementary formulas $C_{1/2},C_{1/3},C_{1/4}$ of volume II Remark 3.2, and noting the reductions $C_{r/N}=C_{r'/N'}$ when $r/N=r'/N'$ is reduced to lowest terms (the cosine series depends only on the rational number $r/N$), gives (3.6). Nonvanishing of the coefficients is immediate; for $N=6$ and $w\ge3$, $6^w+6-3\cdot2^w-2\cdot3^w>6^w(1-3/3^w-2/2^w)>0$. Apéry's theorem gives irrationality of $\zeta(3)$.
(2) This is (2.12) at $d=1$, $w=3$, with $E_{r/N}=2C_{r/N}$ and $Z_0^{(1)}(3)=2\zeta(3)$.
(3) Formula (3.7) is volume II Example 3.6; substitution $w=3$ gives (3.8). $L(3,\chi_5)\ne0$ because its Euler product converges absolutely for $\operatorname{Re}s>1$ and no factor vanishes. Apéry gives irrationality of the sum; hence not both terms are rational. $\square$

**Remark 3.5 (what remains open in the arithmetic of positive odd values).** The reduction (3.7)–(3.8) shows that deciding algebraicity/transcendence of $C_{r/N}(2j+1)$ for $N$ with even nonprincipal characters is at least as hard as deciding that of $L(2j+1,\chi)$ for even nonprincipal $\chi$ and $\zeta(2j+1)$. No unconditional transcendence statement is claimed. The only unconditional arithmetic conclusions proved here are the irrationality statements of Theorem 3.4 (via Apéry) and the structural reduction to $L$-values.

---

## 4. Complex additive twists: a no-go proposition

**Proposition 4.1 (no complex additive twist).** Let $\alpha\in\mathbb C^d\setminus\mathbb R^d$ (so $b:=\operatorname{Im}\alpha\ne0$). Then for every $w\in\mathbb C$ the terms
\[
  a_m:=e^{2\pi i\,\alpha\cdot m}|m|^{-w}\qquad(m\in\mathbb Z^d\setminus\{0\})
\]
are unbounded. Consequently the additive-twist Dirichlet series $\sum_{m\ne0}e^{2\pi i\alpha\cdot m}|m|^{-w}$ diverges for every $w\in\mathbb C$, and no domain of convergence (absolute or conditional) exists.

**Proof.** Choose $v\in\mathbb Z^d$ with $b\cdot v>0$ (take $v=\pm e_j$ for a coordinate $b_j\ne0$). For $m=-nv$, $n\to+\infty$,
\[
  |a_m|=e^{-2\pi\,\operatorname{Im}\alpha\cdot m}|m|^{-\operatorname{Re}w}
        =e^{2\pi n\,b\cdot v}(n|v|)^{-\operatorname{Re}w}\longrightarrow+\infty.
\]
Hence the general term does not tend to $0$, so the series diverges for every $w$. $\square$

Thus "complex twist" in the additive sense is obstructed by exponential growth of the coefficients; Theorem 2.1 treats all real twists, rational and irrational. (One may of course consider other regularizations, but they are not the additive Dirichlet series of volume II.)

---

## 5. Relation to the open questions of volume II (summary)

- **Order of vanishing of $C_{r/N}$ at $w=-2k$** (volume II, open question): completely settled in Theorem 3.2: the zero is simple for all $N\ge2$, $1\le r<N$, $k\ge1$, and the exact derivative is given.
- **General rational/complex twists in $d\ge2$**: for every real twist (rational or irrational) Theorem 2.1 gives the exact reciprocity with the shifted Epstein zeta $Z_\alpha$; for rational twists Corollary 2.4 gives the congruence-restricted formula (2.9)–(2.10); for non-real twists Proposition 4.1 gives the no-go. The periodic Riesz kernel at rational points is identified as $Z_{r/N}(d+s)$ and its full meromorphic structure is obtained in Corollary 2.4(2).
- **Higher-dimensional torus kernels**: the rational-point Riesz kernel and its meromorphic continuation/zeros are settled by Corollary 2.4; the trace identity (2.12) extends volume II's 1D trace formula to all $d$.
- **Arithmetic at positive odd $w\ge3$ for even nonprincipal characters**: the exact formula (3.5) and the reduction (3.7)–(3.8) are proved; unconditional irrationality of at least one value for every modulus at $w=3$ (and for $N=2,3,4,6$ individually) follows from Apéry. Individual transcendence remains open (Remark 3.5).
- **Closed elementary fractional Green kernels on $S^d$ for $d\ge4$ and noninteger $s$**: not addressed; remains open. (The order-2 sphere kernels were treated in volume II for $S^2,S^3$; a uniform radial ODE formula in all $d$ at order $2$ is elementary, but the noninteger-$s$ case is a different problem.)

---

## 6. Proof status

All statements in §§1–4 are proved unconditionally in this report. The proof uses only:
- the archived results of volume II listed in §0;
- Poisson summation for Gaussians (1.2);
- standard Gamma and Hurwitz-zeta identities (reflection, duplication, residues of $1/\Gamma$, $\zeta(-n,a)=-B_{n+1}(a)/(n+1)$, Bernoulli symmetry);
- the upper incomplete gamma integral representation;
- Apéry's irrationality of $\zeta(3)$;
- the Euler product for $L(s,\chi_5)$ at $s=3$;
- the character decomposition (3.7) quoted from volume II.

No unproved conjecture is used. Numerical checks in `verify.py` are consistency checks only; they are not used as hypotheses of any proof.

---

## 7. Imported classical facts and sources

See `sources.md` for full bibliographic details. The imported facts are:

1. Poisson summation in $\mathbb R^d$ and the Gaussian Fourier transform: $\sum_{m\in\mathbb Z^d}e^{-\pi t|m|^2}=\sum_{n\in\mathbb Z^d}t^{-d/2}e^{-\pi|n|^2/t}$ (Stein–Weiss, or any harmonic analysis text).
2. Standard properties of the Gamma function: $\Gamma(z+1)=z\Gamma(z)$, duplication and reflection formulas, residue of $\Gamma$ at negative integers, and $1/\Gamma(-k+\varepsilon)=(-1)^k k!\varepsilon+O(\varepsilon^2)$ (DLMF 5.5, 5.15).
3. Hurwitz zeta function: definition, analytic continuation, special values $\zeta(-n,a)=-B_{n+1}(a)/(n+1)$, and $B_{2j+1}(1-a)=-B_{2j+1}(a)$ (DLMF 25.11).
4. The upper incomplete gamma function $\Gamma(a,x)=\int_x^\infty t^{a-1}e^{-t}dt$ and its analyticity in $a$ for $x>0$ (DLMF 8.2).
5. Bernoulli polynomials at rational arguments and the Fourier expansion of Bernoulli polynomials (DLMF 24.8, 25.6), used in volume II and cited there; not reproved here.
6. Apéry's theorem: $\zeta(3)$ is irrational (Apéry 1978; see also van der Poorten).
7. Euler product of Dirichlet $L$-functions for $\operatorname{Re}s>1$ (Davenport; used to see $L(3,\chi_5)\ne0$).
8. Volume II archive results listed in §0 (`results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m2/report.md`).

---

## 8. Numerical verification

`verify.py` uses `mpmath` at fixed precision (40 decimal digits) and fixed loops; no randomness. It checks:
1. the reciprocity (2.3)–(2.4) in dimensions $d=1,2,3$ for rational and irrational real twists via the incomplete-gamma representation (2.6) and its $Z$-counterpart, to $<10^{-20}$;
2. the archived values $E_\alpha(0)=-1$ and $E_\alpha(-2k)=0$, the simple-zero derivative formula (2.7)/(2.10) in $d=1,2$ against numerical differentiation of (2.4), and the negative-odd value formula (2.8);
3. the Hurwitz reciprocity (3.1) for $C_{r/N}$ against the Hurwitz-series representation (volume II (3.2)) at real and complex $w$;
4. the derivative formula (3.4) and the positive-odd formula (3.5) for several $N,r,j$;
5. the arithmetic formulas (3.6)–(3.8) and the trace identity (2.12) (including $d=2$);
6. the periodic Riesz kernel identity (2.11) and the meromorphic structure (zeros at negative $s$, residue at $s=0$) numerically;
7. the no-go statement of Proposition 4.1 by checking unboundedness of individual terms for a complex $\alpha$ (a finite deterministic table).

The output file `verify_output.txt` ends with `ALL CHECKS PASSED`.
