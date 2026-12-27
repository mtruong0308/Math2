# Hadamard fractional calculus of false theta functions at roots of unity

**Member:** m1 (direction d4, packet P5).  
**Files in this directory:** `report.md`, `verify.py`, `verify_output.txt`, `sources.md`.

## 0. Scope

Let $\chi$ be an odd Dirichlet character modulo $f$ ($\chi(-1)=-1$, with the usual convention $\chi(n)=0$ when $(n,f)>1$), and put
\[
 \psi_\chi(q)=\sum_{n=1}^{\infty}\chi(n)q^{n^2},\qquad |q|<1.
\]
This is a standard **false theta function**: the bilateral series
$\sum_{n\in\mathbb Z}\chi(n)q^{n^2}$ vanishes identically since $\chi$ is odd, while the one-sided series is not half of a nonzero full theta series.

We study the lower-endpoint-zero **Hadamard fractional integral** $J^s$ acting on $\psi_\chi$ in the multiplicative variable $q$, and its inverse $D_H^s=J^{-s}$. The main exact statements are:

1. $J^s$ acts termwise by $q^m\mapsto m^{-s}q^m$; hence
   $J^s\psi_\chi(q)=\sum_{n\ge1}\chi(n)n^{-2s}q^{n^2}$.
2. At every root of unity $\omega=e^{2\pi i h/k}$, the radial limit of $J^s\psi_\chi$ is given by a finite Hurwitz-zeta combination
   $M^{-2s}\sum_{j=1}^M \chi(j)\omega^{j^2}\zeta(2s,j/M)$,
   $M=\operatorname{lcm}(f,k)$. The pole at $s=\tfrac12$ cancels automatically for odd $\chi$; the resulting function is entire in the fractional order.
3. The radial variable $t=-\log r$ gives an asymptotic expansion to all orders whose coefficients are values of the same entire function at shifted arguments; the remainder is $O(t^N)$ for every $N$.
4. For $\chi=\chi_4$ and $q\to\pm1$, the fractional integral of order $1/2$ tends to $\pm\pi/4$ and the integral of order $1$ tends to $\pm G_{\rm Cat}$ (Catalan's constant). All half-integer Hadamard derivatives at $q=1$ are flat as $q\to1^-$.

No full $SL_2(\mathbb Z)$ cocycle or quantum-modular transformation law is claimed here; the exact root-of-unity values and radial expansions established below are the arithmetic (quantum) values on which such laws act.

---

## 1. Hadamard operators and monomial eigenfunctions

For $f$ holomorphic at $q=0$ with $f(0)=0$ and $\operatorname{Re}s>0$, define
\[
 (J^s f)(q)
 :=\frac{1}{\Gamma(s)}\int_0^q
 \left(-\log\frac qt\right)^{s-1}f(t)\,\frac{dt}{t}.
 \tag{1.1}
\]
The path is the radial segment $t=uq$, $0<u<1$. Since $dt/t=du/u$ and $-\log(q/t)=-\log u$, (1.1) is
\[
 (J^s f)(q)
 =\frac{1}{\Gamma(s)}\int_0^1(-\log u)^{s-1}f(uq)\,\frac{du}{u}.
 \tag{1.2}
\]
This is the Hadamard fractional integral with lower limit $0$ in the multiplicative variable $q$ (cf. Kilbas--Srivastava--Trujillo [KST], Ch. 2).

**Lemma 1.1 (monomial action).** For $m\ge 1$ and $\operatorname{Re}s>0$,
\[
 J^s(q^m)=m^{-s}q^m,\qquad D_H^s(q^m):=J^{-s}(q^m)=m^s q^m,
 \tag{1.3}
\]
where $m^s=\exp(s\log m)$ with $\log m\in\mathbb R$. Moreover
$J^{s_1}J^{s_2}=J^{s_1+s_2}$ for $\operatorname{Re}s_i>0$.

*Proof.* Substitute $u=e^{-v}$ in (1.2):
\[
 J^s(q^m)
 =\frac{q^m}{\Gamma(s)}
   \int_0^\infty e^{-mv}v^{s-1}\,dv
 =q^m\,\frac{\Gamma(s)/m^s}{\Gamma(s)}
 =m^{-s}q^m.
\]
The semigroup follows from uniqueness of power-series coefficients (or from the Beta integral). For $\operatorname{Re}s\le 0$, $D_H^s$ may be defined by the same multiplier $m^s$; equivalently, for $m_0>\operatorname{Re}s$,
$D_H^s=(q\frac d{dq})^{m_0}J^{m_0-s}$ on analytic germs vanishing at $0$. $\square$

Because $\sum_{n\ge1}|\chi(n)|\,|q|^{n^2}$ converges on every compact subset of $|q|<1$, and because $|n^{-2s}q^{n^2}|\le n^{-2\operatorname{Re}s}\rho^{n^2}$ is summable on $|q|\le\rho<1$ for every $s\in\mathbb C$, termwise integration and analytic continuation in $s$ give
\[
 J^s\psi_\chi(q)
 =\sum_{n=1}^\infty \chi(n)n^{-2s}q^{n^2},
 \qquad |q|<1,\quad \operatorname{Re}s>0,
 \tag{1.4}
\]
and
\[
 D_H^s\psi_\chi(q)
 =\sum_{n=1}^\infty \chi(n)n^{2s}q^{n^2},
 \qquad |q|<1,\quad s\in\mathbb C.
 \tag{1.5}
\]
For integer $k\ge0$, $D_H^k=(q\frac d{dq})^k$, since $q\frac d{dq}q^{n^2}=n^2q^{n^2}$.

---

## 2. Root-of-unity periods and the Hurwitz-zeta function

Let
\[
 \omega=e^{2\pi i h/k},\qquad M=\operatorname{lcm}(f,k),
 \qquad a_n=\chi(n)\omega^{n^2}.
 \tag{2.1}
\]
Then $a_n$ is $M$-periodic: $\chi(n+M)=\chi(n)$ because $f\mid M$, and
\[
 (n+M)^2-n^2=M(2n+M)
\]
is divisible by $k$ because $k\mid M$. Also $a_M=\chi(M)\omega^{M^2}=0$.

Define, for $j=1,\dots,M$, the weights $a_j=\chi(j)\omega^{j^2}$ and
\[
 Z(p)=Z_{\chi,h/k}(p)
 :=M^{-2p}\sum_{j=1}^{M}a_j\,\zeta\!\left(2p,\frac jM\right),
 \tag{2.2}
\]
where $\zeta(s,\alpha)$ is the Hurwitz zeta function.

**Proposition 2.1.** The function $Z(p)$ is the analytic continuation of the Dirichlet series
\[
 \sum_{n=1}^{\infty}a_n n^{-2p},\qquad \operatorname{Re}p>\frac12,
 \tag{2.3}
\]
and is meromorphic in $p$ with at most a simple pole at $p=\tfrac12$. Its residue there is $A/2$, where
\[
 A:=\frac1M\sum_{j=1}^{M}a_j.
 \tag{2.4}
\]
If $\chi$ is odd, then $A=0$ and $Z$ is entire.

*Proof.* For $\operatorname{Re}p>\frac12$, absolute convergence permits grouping $n=rM+j$ ($r\ge0$, $1\le j\le M$):
\[
 \sum_{n\ge1}a_n n^{-2p}
 =\sum_{j=1}^M a_j\sum_{r=0}^\infty (rM+j)^{-2p}
 =M^{-2p}\sum_{j=1}^M a_j\zeta\!\left(2p,\frac jM\right).
\]
Hurwitz zeta is meromorphic with its only finite pole at $s=1$, so the right-hand side has at most a simple pole at $p=\frac12$. Using
\[
 \zeta(s,\alpha)=\frac1{s-1}-\psi_0(\alpha)+O(s-1)
 \quad(s\to1)
 \tag{2.5}
\]
with $s=2p$, one finds
\[
 \operatorname*{Res}_{p=1/2} Z(p)=\frac{1}{2M}\sum_{j=1}^M a_j=\frac A2,
 \tag{2.6}
\]
and the finite part (constant term at $p=\frac12$) is
\[
 B:=-\frac1M\left[
   \sum_{j=1}^M a_j\psi_0\!\left(\frac jM\right)
   +\Big(\sum_{j=1}^M a_j\Big)\log M
 \right],
 \tag{2.7}
\]
where $\psi_0=\Gamma'/\Gamma$ is the digamma function.

It remains to prove $A=0$ for odd $\chi$. We pair the residue classes $j$ and $M-j$, $1\le j\le M-1$. Since $f\mid M$ and $\chi$ is odd,
\[
 \chi(M-j)=\chi(-j)=-\chi(j),\qquad
 \omega^{(M-j)^2}=\omega^{j^2},
\]
because $(M-j)^2-j^2=M^2-2Mj$ is divisible by $k$. Thus $a_{M-j}=-a_j$.

This pairing leaves only $j=M$ and, when $M$ is even, the fixed point $j=M/2$. We have $a_M=0$. If $M$ is even and $M/f$ is even, then $f\mid M/2$, so $\chi(M/2)=0$. If $M/f$ is odd, then $f$ is even; since an odd character has $f\ge3$, one checks $\gcd(M/2,f)>1$ (if $4\mid f$ then $2\mid M/2$, while if $f\equiv2\pmod4$, write $f=2f'$ with odd $f'>1$ and then $f'\mid M/2$), so again $\chi(M/2)=0$. Hence $a_{M/2}=0$ and all remaining terms cancel in pairs:
\[
 \sum_{j=1}^M a_j=0.
 \tag{2.8}
\]
Therefore the pole at $p=\frac12$ in (2.2) cancels, and $Z$ is entire. $\square$

When $\operatorname{Re}p>0$ the series (2.3) still converges (conditionally), and its sum equals the entire function $Z(p)$. Indeed, the partial sums of $a_n$ are bounded by (2.8), and $n^{-2p}$ has bounded variation for $\operatorname{Re}p>0$, so summation by parts gives convergence; the resulting analytic function agrees with $Z$ on $\operatorname{Re}p>\frac12$ and hence everywhere by analytic continuation. For real/complex $p$ with $\operatorname{Re}p>0$, Abel's theorem also gives
\[
 \lim_{r\to1^-}\sum_{n\ge1}a_n n^{-2p}r^{n^2}
 =\sum_{n\ge1}a_n n^{-2p}=Z(p).
 \tag{2.9}
\]

At $p=\frac12$, when $A=0$, (2.2) and (2.5) give the useful value
\[
 Z\!\left(\frac12\right)
 =-\frac1M\sum_{j=1}^M a_j\,\psi_0\!\left(\frac jM\right).
 \tag{2.10}
\]
At integer nonpositive $p=-k$ ($k\ge0$), the Bernoulli formula
$\zeta(-m,\alpha)=-B_{m+1}(\alpha)/(m+1)$ gives
\[
 Z(-k)
 =-\frac{M^{2k}}{2k+1}\sum_{j=1}^M a_j\,B_{2k+1}\!\left(\frac jM\right).
 \tag{2.11}
\]
In particular $Z(0)=\sum_{j=1}^M a_j(\frac12-\frac jM)=-\frac1M\sum_{j=1}^M j\,a_j$.

---

## 3. Exact root-of-unity formula for the fractional integral

**Theorem 3.1.** Let $\chi$ be odd modulo $f$, let $\omega=e^{2\pi ih/k}$, and let $M=\operatorname{lcm}(f,k)$. For every $s$ with $\operatorname{Re}s>0$,
\[
 \lim_{r\to1^-}(J^s\psi_\chi)(r\omega)
 =\sum_{n=1}^\infty \chi(n)\omega^{n^2}n^{-2s}
 =Z(s)
 =M^{-2s}\sum_{j=1}^M\chi(j)\omega^{j^2}
   \zeta\!\left(2s,\frac jM\right).
 \tag{3.1}
\]
The right-hand side is entire in $s$; in particular the apparent pole at $s=\frac12$ cancels.

*Proof.* By (1.4) and putting $a_n=\chi(n)\omega^{n^2}$,
\[
 (J^s\psi_\chi)(r\omega)=\sum_{n=1}^\infty a_n n^{-2s}r^{n^2}.
\]
Apply (2.9) with $p=s$, and then (2.2) and Proposition 2.1. $\square$

For any $s\in\mathbb C$, (1.5) equally yields an Abel/analytic-continuation regularization of the fractional derivative at roots of unity; this is stated in Theorem 4.2 below.

---

## 4. Radial expansion in $t=-\log r$

For $t>0$ put
\[
 r=e^{-t},\qquad
 F_p(t):=\sum_{n=1}^{\infty}a_n n^{-2p}e^{-t n^2}
 =(J^p\psi_\chi)(e^{-t}\omega)\quad(\operatorname{Re}p>0).
 \tag{4.1}
\]
We first record the general periodic-sequence form, which shows precisely where the odd-character cancellation acts.

**Theorem 4.1 (general periodic expansion).** Let $a_n$ be $M$-periodic, let $Z(p)$ be defined by (2.2), and let $A,B$ be as in (2.4) and (2.7).

(a) If $p\ne m+\frac12$ for every integer $m\ge0$, then for each $N$ sufficiently large,
\[
 F_p(t)
 =\Gamma\!\left(\frac12-p\right)\frac A2\,t^{p-1/2}
  +\sum_{m=0}^{N-1}\frac{(-1)^m}{m!}Z(p-m)\,t^m
  +O_{p,N}(t^N),\qquad t\to0^+.
 \tag{4.2}
\]
(b) If $p=m_0+\frac12$ with $m_0\in\mathbb Z_{\ge0}$, then (when $A\ne0$) the two poles coalesce and
\[
 F_p(t)
 =\sum_{\substack{0\le m<N\\ m\ne m_0}}
   \frac{(-1)^m}{m!}Z(p-m)t^m
 +\frac{(-1)^{m_0}}{m_0!}t^{m_0}
 \left[
 -\frac A2\log t
 +\frac A2\psi_0(m_0+1)+B
 \right]
 +O_{p,N}(t^N).
 \tag{4.3}
\]
(c) If $A=0$ and $Z$ is entire, then for every $p\in\mathbb C$ and every $N\ge1$,
\[
 F_p(t)
 =\sum_{m=0}^{N-1}\frac{(-1)^m}{m!}Z(p-m)\,t^m+O_{p,N}(t^N).
 \tag{4.4}
\]
In particular, for odd $\chi$ the fractional-power boundary term in (4.2) is absent; (4.4) holds for all $p\in\mathbb C$, and
\[
 \lim_{t\to0^+}F_p(t)=Z(p).
 \tag{4.5}
\]

*Proof (Mellin contour shift).* For $t>0$ the defining series converges absolutely. For $\operatorname{Re}z>0$ and $\operatorname{Re}(p+z)>\frac12$,
\[
 \int_0^\infty F_p(t)t^{z-1}\,dt
 =\Gamma(z)\sum_{n\ge1}a_n n^{-2(p+z)}
 =\Gamma(z)Z(p+z).
 \tag{4.6}
\]
Mellin inversion gives
\[
 F_p(t)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
 \Gamma(z)Z(p+z)\,t^{-z}\,dz,
 \qquad c>\max\!\left(0,\frac12-\operatorname{Re}p\right).
 \tag{4.7}
\]
The integrand has simple poles from $\Gamma$ at $z=-m$ ($m\ge0$) with residue $(-1)^m/m!$, and (if $A\ne0$) a simple pole from $Z(p+z)$ at $z=\frac12-p$ with residue $A/2$. Shifting the vertical contour left crosses these poles. Since
\[
 \Gamma(-m+\varepsilon)
 =\frac{(-1)^m}{m!\,\varepsilon}\bigl(1+\psi_0(m+1)\varepsilon+O(\varepsilon^2)\bigr)
 \tag{4.8}
\]
and, from (2.5),
\[
 Z\!\left(\frac12+\varepsilon\right)
 =\frac{A}{2\varepsilon}+B+O(\varepsilon),
 \tag{4.9}
\]
one obtains (4.2) in the nonresonant case and the double-pole residue (4.3) in the resonant case.

For the remainder estimate, shift to $\operatorname{Re}z=-N-\frac12$ (or farther left if the pole $\frac12-p$ lies there). On a fixed vertical line, the functional equation of the Hurwitz zeta function gives polynomial growth of $Z(p+z)$ in $|\operatorname{Im}z|$, while $|\Gamma(z)|$ decays like
$e^{-\pi|\operatorname{Im}z|/2}$. Thus the shifted integral is
$O(t^{N+1/2})$ after including the residues up to $m\le N$; absorbing the next term gives (4.2)--(4.4) with $O(t^N)$. This is the standard Mellin--Barnes argument (cf. [PK], Ch. 2--3). When $\chi$ is odd, (2.8) gives $A=0$ and $Z$ is entire, leaving only the Gamma poles, which yields (4.4). $\square$

**Theorem 4.2 (Hadamard fractional derivatives at roots of unity).** Under the hypotheses of Theorem 3.1, for every $s\in\mathbb C$ and every $N\ge1$,
\[
 (D_H^s\psi_\chi)(e^{-t}\omega)
 =\sum_{m=0}^{N-1}\frac{(-1)^m}{m!}Z(-s-m)t^m+O_{s,N}(t^N).
 \tag{4.10}
\]
Consequently the radial limit exists and
\[
 \lim_{r\to1^-}(D_H^s\psi_\chi)(r\omega)=Z(-s),
 \qquad s\in\mathbb C.
 \tag{4.11}
\]
For integer $k\ge1$, this gives the regularized value of
$(q\frac d{dq})^k\psi_\chi$ at $\omega$ in the form
\[
 \lim_{r\to1^-}(q\tfrac d{dq})^k\psi_\chi(r\omega)
 =Z(-k)
 =-\frac{M^{2k}}{2k+1}\sum_{j=1}^M a_j
 B_{2k+1}\!\left(\frac jM\right).
 \tag{4.12}
\]
Moreover, when $\chi$ is odd and $\operatorname{Re}s>0$, the analogue for $J^s$ is
\[
 (J^s\psi_\chi)(e^{-t}\omega)
 =\sum_{m=0}^{N-1}\frac{(-1)^m}{m!}Z(s-m)t^m+O(t^N).
 \tag{4.13}
\]

*Proof.* Use (1.5), so $(D_H^s\psi_\chi)(e^{-t}\omega)=F_{-s}(t)$ with $p=-s$, and apply (4.4). Formula (4.12) is (2.11). Formula (4.13) uses $p=s$ in (4.4). $\square$

---

## 5. Exact special values for $\chi_4$ at $q=\pm1$

Take the primitive odd character modulo $4$:
\[
 \chi_4(n)=
 \begin{cases}
 1,&n\equiv1\pmod4,\\
 -1,&n\equiv3\pmod4,\\
 0,&n\ \text{even},
 \end{cases}
 \qquad
 \psi_4(q)=\sum_{n=1}^{\infty}\chi_4(n)q^{n^2}.
 \tag{5.1}
\]
Let $\beta(s)=\sum_{m=0}^{\infty}(-1)^m/(2m+1)^s$ denote the Dirichlet beta function (analytic continuation understood for $s\le1$).

### 5.1 The root $\omega=1$

Here $k=1$, $M=4$, $a_j=\chi_4(j)$, and
\[
 Z(p)=4^{-2p}\left[
 \zeta\!\left(2p,\tfrac14\right)-\zeta\!\left(2p,\tfrac34\right)
 \right]=\beta(2p).
 \tag{5.2}
\]
Equation (5.2) follows by writing $\beta(2p)=\sum_{r\ge0}[(4r+1)^{-2p}-(4r+3)^{-2p}]$ for $\operatorname{Re}p>0$ and continuing.

### 5.2 The root $\omega=-1$

Now $k=2$, $M=4$, $a_j=\chi_4(j)(-1)^{j^2}=-\chi_4(j)$ for odd $j$ (and $0$ for even $j$). Hence
\[
 Z(p)=-\beta(2p).
 \tag{5.3}
\]

### 5.3 Fractional integrals and derivatives

Recall the classical values
\[
 \beta(0)=\frac12,\qquad
 \beta(1)=\frac{\pi}{4},\qquad
 \beta(2)=G_{\rm Cat}:=0.915965594177219015\ldots,
 \tag{5.4}
\]
where $G_{\rm Cat}$ is Catalan's constant, and the negative-integer values
\[
 \beta(-1)=0,\qquad
 \beta(-2)=-\frac12,\qquad
 \beta(-4)=\frac52.
 \tag{5.5}
\]
More generally, $\beta(-2m-1)=0$ for $m\ge0$: using
$\zeta(-2m-1,\alpha)=-B_{2m+2}(\alpha)/(2m+2)$ and
$B_{2m+2}(3/4)=B_{2m+2}(1/4)$ (from $B_{2r}(1-x)=B_{2r}(x)$), we get
\[
 \beta(-2m-1)=4^{2m+1}\bigl[\zeta(-2m-1,\tfrac14)-\zeta(-2m-1,\tfrac34)\bigr]=0.
 \tag{5.6}
\]
Values (5.5) follow directly from $\zeta(-2,\alpha)=-B_3(\alpha)/3$ and $\zeta(-4,\alpha)=-B_5(\alpha)/5$ (or from the functional equation of $\beta$).

Theorems 3.1 and 4.2 give, for $r\to1^-$ ($t=-\log r\to0^+$),
\[
 (J^s\psi_4)(r)\longrightarrow \beta(2s),\qquad
 (J^s\psi_4)(-r)\longrightarrow -\beta(2s)
 \quad(\operatorname{Re}s>0),
 \tag{5.7}
\]
and, for every $s\in\mathbb C$,
\[
 (D_H^s\psi_4)(r)\longrightarrow \beta(-2s),\qquad
 (D_H^s\psi_4)(-r)\longrightarrow -\beta(-2s).
 \tag{5.8}
\]
In particular:
\[
 \boxed{\ \lim_{r\to1^-}(J^{1/2}\psi_4)(r)=\frac{\pi}{4},\qquad
        \lim_{r\to1^-}(J^{1/2}\psi_4)(-r)=-\frac{\pi}{4}\ }
 \tag{5.9}
\]
and
\[
 \boxed{\ \lim_{r\to1^-}(J^{1}\psi_4)(r)=G_{\rm Cat},\qquad
        \lim_{r\to1^-}(J^{1}\psi_4)(-r)=-G_{\rm Cat}.\ }
 \tag{5.10}
\]
Also, as an Abel/quantum value of the original false theta,
\[
 \lim_{r\to1^-}\psi_4(r)=\frac12,\qquad
 \lim_{r\to1^-}\psi_4(-r)=-\frac12.
 \tag{5.11}
\]
For derivatives,
\[
 \lim_{r\to1^-}(D_H^{1}\psi_4)(r)=-\frac12,\quad
 \lim_{r\to1^-}(D_H^{2}\psi_4)(r)=\frac52,
 \tag{5.12}
\]
with the opposite signs at $-r$. Finally, for $s=\frac12,\frac32,\frac52,\ldots$,
\[
 (D_H^{k+1/2}\psi_4)(e^{-t})
 =\sum_{m\ge0}\frac{(-1)^m}{m!}\beta(-2k-1-2m)t^m
 \quad\text{has all coefficients }0.
\]
By (5.6) every coefficient vanishes; hence
\[
 \boxed{\ (D_H^{k+1/2}\psi_4)(e^{-t})=O(t^N)
   \quad\text{for every }N\ge1,\ k=0,1,2,\ldots\ }
 \tag{5.13}
\]
as $t\to0^+$. Thus all half-integer Hadamard derivatives of $\psi_4$ are flat (beyond all orders) at the root $q=1$; the value at $-e^{-t}$ is the negative. The functions are not identically zero for $t>0$; for example $(D_H^{1/2}\psi_4)(e^{-t})\sim \chi_4(1)e^{-t}=e^{-t}$ as $t\to+\infty$.

---

## 6. A non-elementary root: $\omega=e^{2\pi i/3}$

Let $\omega=e^{2\pi i/3}=-\frac12+\frac{\sqrt3}{2}i$, still with $\chi=\chi_4$. Then $M=\operatorname{lcm}(4,3)=12$. Formula (2.11) at $k=0$ gives
\[
 Z(0)=-\frac1{12}\sum_{j=1}^{12}j\,\chi_4(j)\omega^{j^2}.
\]
Only odd $j$ occur. Using $j^2\equiv0\pmod3$ when $3\mid j$ and $j^2\equiv1\pmod3$ otherwise, one obtains
\[
 \sum_{j=1}^{12}j\chi_4(j)\omega^{j^2}=6-12\omega,
\]
and hence
\[
 Z(0)=\omega-\frac12=-1+\frac{\sqrt3}{2}i.
 \tag{6.1}
\]
Likewise, using (2.11) with $k=1$ and $B_3(x)=x^3-\frac32x^2+\frac12x$ gives
\[
 Z(-1)=7-\frac{5\sqrt3}{2}i.
 \tag{6.2}
\]
For instance, Theorem 4.1(c) predicts
\[
 \sum_{n\ge1}\chi_4(n)\omega^{n^2}e^{-t n^2}
 =Z(0)-Z(-1)t+\frac12 Z(-2)t^2+\cdots,
 \tag{6.3}
\]
which is checked numerically in `verify.py`. At this root the coefficient of $t^0$ is nonrational complex, showing that the root-of-unity Hurwitz values genuinely depend on the root, not merely on $\chi$.

---

## 7. On the quantum-modular interpretation

For a false theta series the boundary values at rational points $\tau=h/k$ (where $q=e^{2\pi i h/k}$) are the natural analogues of modular values at cusps. Our results give them in closed form:

* The regularized Abel value of the false theta itself is the weight-one quadratic Gauss sum
  \[
  Z_{\chi,h/k}(0)=\sum_{j=1}^M a_j\left(\frac12-\frac jM\right)
  =-\frac1M\sum_{j=1}^M j\,a_j,
  \tag{7.1}
  \]
  a finite complex number because the mean over every period is zero.
* The Hadamard fractional integral of order $s$ gives the entire family $Z_{\chi,h/k}(s)$; fractional derivatives give $Z_{\chi,h/k}(-s)$.
* The asymptotic expansion (4.13) has no fractional boundary term; all its terms are values of the same entire Hurwitz function, and the remainder is flat to all algebraic orders. This is the exact radial/transseries statement for the false theta at a root of unity.

We emphasize that (7.1) and the full expansion (4.13) are unconditional. We do not assert here a specific $SL_2(\mathbb Z)$ cocycle relating the functions $Z_{\chi,h/k}(s)$; that would require a separate Poisson/Mordell-integral argument and a choice of multiplier system. The computations above therefore separate what is proved (exact root values and radial expansions) from what is a standard framework (quantum modularity of false theta functions, cf. [Zag], [BFOR]).

---

## 8. Verification and numerical checks

The file `verify.py` is deterministic and uses `mpmath` at precision 60 (plus `sympy` for exact Bernoulli values). It checks:

1. the monomial formula (1.3) by numerical quadrature;
2. periodicity and exact cancellation $\sum_{j=1}^M a_j=0$ for $\omega=1,-1,e^{2\pi i/3}$;
3. equality of the convergent series (2.3) and the Hurwitz expression (2.2) at $\operatorname{Re}p=2$;
4. the interior Hadamard identity (1.4) by quadrature;
5. the special values (5.2)--(5.5), the digamma formula (2.10), and the Bernoulli formula (2.11) for $\omega=e^{2\pi i/3}$ including (6.1)--(6.2);
6. the radial limits and expansions (4.4), (4.10), (4.13) at several $p$ and roots;
7. the flatness (5.13);
8. the general resonance/logarithmic formula (4.3) on the test sequence $a_n=1$ ($M=1$).

The saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.

---

## References

See `sources.md` for bibliographic details. Standard imported facts are: the Hadamard integral formula [KST], the analytic continuation and Laurent expansion of the Hurwitz zeta function and Bernoulli formula [DLMF, §§25.11--25.12], Mellin--Barnes asymptotics [PK], standard values of the Dirichlet beta function, and the definition/framework of false theta functions and quantum modular forms [Zag], [BFOR].
