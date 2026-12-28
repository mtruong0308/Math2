# Supercritical spectrum, eta invariant and absolute zeta determinant of the conformal fractional Laplacian $P_s$ on round spheres

**Swarm `smy550znf`, member `m8`, direction `d11` (target QFT4, supercritical regime).**

**Status.** This report contains complete proofs of Theorems 1–3 and Corollaries 4–5 below, together with a deterministic numerical verification in `verify.py` (saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). Imported classical and archived inputs are separated in §1 and `sources.md`. No literature-priority claim is made.

---

## 0. Summary

Let $S^d\subset\mathbb R^{d+1}$ be the unit round sphere, $d\ge2$, and let
\[
\lambda_l(s):=\frac{\Gamma(l+\frac d2+s)}{\Gamma(l+\frac d2-s)},\qquad l\in\mathbb Z_{\ge0},
\tag{0.1}
\]
be the spectrum of the Branson–Graham–Zworski conformal fractional Laplacian $P_s=P_s^{S^d}$ (order $2s$), with multiplicity
\[
m_l:=\dim\mathcal H_l(S^d)=\frac{(2l+d-1)(l+d-2)!}{l!\,(d-1)!}.
\tag{0.2}
\]
The archived report `swarm_smy53ro7n` m4 proved the exact value of $\zeta_{P_s}(0)$ for $0<s<d/2$ and the exact determinant on $S^2$ for $0<s<1$, and explicitly left open all orders $s\ge d/2$ and all general-$d$ determinants. This report settles the **supercritical regime $s>d/2$** (and gives the general-$d$ absolute-value determinant formula that contains it).

The main new results are:

1. **Exact supercritical spectrum (Theorem 1).** Put $\alpha:=s-\frac d2>0$.
   * If $\alpha\notin\mathbb Z$, then all $\lambda_l(s)\ne0$, and $\lambda_l(s)<0$ exactly for the harmonic degrees
     \[
     0\le l\le \lfloor\alpha\rfloor,\qquad l\equiv \lfloor\alpha\rfloor\pmod 2,
     \]
     each with multiplicity $m_l$. All remaining eigenvalues are strictly positive. Hence
     \[
     N_-(d,s)=\sum_{j=0}^{\lfloor\lfloor\alpha\rfloor/2\rfloor}m_{\lfloor\alpha\rfloor-2j}.
     \tag{0.3}
     \]
   * If $\alpha=m\in\mathbb Z_{\ge0}$, then $\lambda_l(s)=0$ exactly for $0\le l\le m$ and $\lambda_l(s)>0$ for $l\ge m+1$. The zero multiplicity is
     \[
     N_0(d,m)=\sum_{l=0}^m m_l=\frac{2m+d}{d}\binom{m+d-1}{d-1}.
     \tag{0.4}
     \]

2. **Eta invariant and absolute zeta value at zero (Theorem 2).** Let $\zeta_{|P_s|}(w):=\sum_{\lambda_l\ne0}|\lambda_l(s)|^{-w}$ and $\eta_{P_s}(w):=\sum_{\lambda_l\ne0}\operatorname{sgn}(\lambda_l(s))|\lambda_l(s)|^{-w}$ (analytic continuations). For every $s>0$ with $s-\frac d2\notin\mathbb Z_{\ge0}$,
   \[
   \zeta_{|P_s|}(0)=Q_d(s),\qquad
   \eta_{P_s}(0)=Q_d(s)-2N_-(d,s),
   \tag{0.5}
   \]
   where $N_-=0$ for $0<s<d/2$, and (extending the archived formula beyond $0<s<d/2$)
   \[
   Q_d(s)=\sum_{r=0}^{d-1}p_r\,\zeta_H\!\left(-r,\frac{d-1}{2}\right)
   -\frac1{2s}\sum_{\substack{m\ge1\\2m-1\le d-1}}p_{2m-1}\,c_m(s),
   \tag{0.6}
   \]
   with $m_d(x)=\sum_{r=0}^{d-1}p_r x^r$ the multiplicity polynomial (1.2) and
   \[
   c_m(s):=-\frac{2\,B_{2m+1}(\frac12+s)}{2m(2m+1)}.
   \tag{0.7}
   \]
   For odd $d$ one has $Q_d(s)\equiv0$; for even $d$, $Q_d$ is the archived polynomial in $s^2$ ($Q_2=s^2/3$, $Q_4=s^2(3s^2-5)/180$, $Q_6=s^2(3s^4-21s^2+28)/7560$, $Q_8=s^2(5s^6-90s^4+441s^2-540)/907200$). At critical orders $s=d/2+m$, $m\in\mathbb Z_{\ge0}$,
   \[
   \zeta_{|P_s|}'(0)=\eta_{P_s}(0)=Q_d(s)-N_0(d,m).
   \tag{0.8}
   \]
   Here a prime denotes omission of the zero modes.

3. **Exact absolute-value zeta determinant for every noncritical $s>0$ (Theorem 3), in particular for every $s>d/2$.** With
   \[
   a:=\frac{d-1}{2},\qquad x_l:=l+a,\qquad
   \lambda(s,x):=\frac{\Gamma(x+\frac12+s)}{\Gamma(x+\frac12-s)},
   \tag{0.9}
   \]
   let $M$ be any integer with $2M>d$. Then
   \[
   \boxed{
   \begin{aligned}
   \log\det\nolimits_\zeta |P_s^{S^d}|
   ={}&-2s\sum_{r=0}^{d-1}p_r\,\zeta_H'(-r,a)
     +\sum_{m=1}^{M-1}c_m(s)\sum_{r=0}^{d-1}p_r\,\mathrm{FP}\,\zeta_H(2m-r,a) \\
   &-\frac{1}{4s}\sum_{\substack{m_1,m_2\ge1\\ 2(m_1+m_2)-1\le d-1}}
      p_{2m_1+2m_2-1}\,c_{m_1}(s)c_{m_2}(s)\\
   &+\sum_{l=0}^{\infty}m_d(x_l)\Bigl[
      \log|\lambda_l(s)|-2s\log x_l-\sum_{m=1}^{M-1}c_m(s)x_l^{-2m}\Bigr],
   \end{aligned}}
   \tag{0.10}
   \]
   where $p_r=0$ outside $\{0,\dots,d-1\}$, and the finite part of the simple Hurwitz pole is
   \[
   \mathrm{FP}\,\zeta_H(1,a):=-\psi(a)
   \qquad\bigl(\zeta_H(1+\varepsilon,a)=\varepsilon^{-1}-\psi(a)+O(\varepsilon)\bigr).
   \tag{0.11}
   \]
   The series in (0.10) converges absolutely, like $\sum_l l^{d-1-2M}$, and (0.10) is independent of $M$. For $0<s<d/2$ all $|\lambda_l|=\lambda_l$ and (0.10) is the general-$d$ extension of the archived $S^2$ formula; for $s>d/2$ it is the absolute-value determinant, since $P_s$ has finitely many negative eigenvalues counted by (0.3). The last finite sum in (0.10), with the $-1/(4s)$ factor, is the residue of a double-pole contribution at $k=2$; it is absent in dimensions with only even powers $p_r$ (e.g. $d=2,3,5$) and is nonzero for $d\ge4$ even (e.g. $d=4$).

4. **Critical primed determinant (Corollary 4)** and **spectral-cut phase (Corollary 5).** At $\alpha=m\in\mathbb Z_{\ge0}$ a primed formula is obtained by omitting the finite degree set $Z=\{0,\dots,m\}$; for $d=4,s=2$ it reproduces the archived Paneitz determinant $\det'P_4=1.072783481296432621\ldots$ to high precision. In the first supercritical window $d/2<s<d/2+1$ one has $N_-=1$ (only $l=0$), and with the spectral cut along the negative axis the branch-cut determinant satisfies $\det_{\rm cut}P_s=-\det_\zeta|P_s|$ ($\theta=\pi$); in a general window the phase is $e^{i\theta N_-(d,s)}$.

5. **Explicit new data.** For example (all verified to high precision in `verify.py`):
   \[
   \begin{array}{c|c|c}
   (d,s)&\log\det_\zeta|P_s^{S^d}|&\eta_{P_s}(0)\\ \hline
   (2,\frac54)&-0.114896467411269587297472390928902223\ldots&-\frac{71}{48}\\
   (2,\frac74)&-0.733300475182923027904539799791561270\ldots&-\frac{47}{48}\\
   (3,2)&1.641522580224683461202325712231977094\ldots&-2\\
   (4,\frac52)&2.048924999775097791213171437431903141\ldots&-\frac{877}{576}
   \end{array}
   \tag{0.12}
   \]
   together with the exact subcritical check $\log\det P_{1/2}^{S^3}=\zeta_R(3)/(4\pi^2)$ and the critical primed values $\log\det'P_{3/2}^{S^3}=1.236075257024579986484181942766\ldots$ and $\log\det'P_2^{S^4}=0.070256655119239156215480646027\ldots$.

---

## 1. Definitions and imported inputs

### 1.1 The operator and its spectrum (archived)

For $d\ge2$ and $s>0$, $P_s^{S^d}$ is the spectral multiplier (0.1); its spectrum, positivity for $0<s<d/2$, conformal covariance, and multiplicities (0.2) are imported from archived `swarm_smy45encj` m5, `swarm_smy50crzj` m2, `swarm_smy52f1ow` m2/m7 and `swarm_smy53ro7n` m4. We use only (0.1)–(0.2); no geometric property of $P_s$ beyond its spectrum is needed below.

Introduce $a=(d-1)/2$, $x=l+a$. The multiplicity is the polynomial
\[
m_d(x)=\frac{2x}{(d-1)!}\prod_{j=1}^{d-2}\Bigl(x-\frac{d-1}{2}+j\Bigr)
=\frac{2x}{(d-1)!}\prod_{j=1}^{d-2}(x-a+j)
=\sum_{r=0}^{d-1}p_r x^r .
\tag{1.1}
\]
Examples:
\[
\begin{aligned}
d=2:\quad&m_2(x)=2x,\qquad (p_1=2);\\
d=3:\quad&m_3(x)=x^2,\qquad (p_2=1);\\
d=4:\quad&m_4(x)=\frac{x^3}{3}-\frac{x}{12},\qquad (p_3=\tfrac13,\ p_1=-\tfrac1{12});\\
d=5:\quad&m_5(x)=\frac{x^4}{12}-\frac{x^2}{12},\qquad (p_4=\tfrac1{12},\ p_2=-\tfrac1{12});\\
d=6:\quad&m_6(x)=\frac{x^5}{60}-\frac{x^3}{24}+\frac{3x}{320},\qquad
(p_5=\tfrac1{60},\ p_3=-\tfrac1{24},\ p_1=\tfrac3{320}).
\end{aligned}
\tag{1.2}
\]
The archived rectangle formula is
\[
Q_d(s)=\sum_{r=0}^{d-1}p_r\zeta_H(-r,a)
-\frac1{2s}\sum_{\substack{m\ge1\\2m-1\le d-1}}p_{2m-1}\,d_m(s),
\qquad d_m(s)=c_m(s),
\tag{1.3}
\]
for $0<s<d/2$; §3 below re-derives it as the value at $w=0$ for every noncritical $s>0$.

### 1.2 Classical special-function inputs

We use the following standard facts; they are classical and not re-proved.

**(C1) Gamma function.** $\Gamma$ is meromorphic with simple poles at $0,-1,-2,\dots$, no zeros, $\Gamma(x)>0$ for $x>0$, and the recurrence $\Gamma(x+k)=\Gamma(x)\prod_{j=0}^{k-1}(x+j)$.

**(C2) Stirling expansion.** For fixed real $u,v$ and every integer $N\ge1$, as $x\to+\infty$,
\[
\log\Gamma(x+u)-\log\Gamma(x+v)
=(u-v)\log x+\sum_{k=1}^{N}\frac{(-1)^{k+1}\bigl[B_{k+1}(u)-B_{k+1}(v)\bigr]}{k(k+1)\,x^k}
+O_{N,u,v}(x^{-N-1}).
\tag{1.4}
\]
Here $B_n(t)$ are the Bernoulli polynomials. We shall apply (1.4) with $u=\frac12+s$, $v=\frac12-s$; since $B_n(1-t)=(-1)^nB_n(t)$, we have $B_{k+1}(\frac12+s)-B_{k+1}(\frac12-s)=0$ for $k+1$ even, and for $k+1=2m+1$,
\[
\frac{(-1)^{2m+1+1}}{2m(2m+1)}\bigl[B_{2m+1}(\tfrac12+s)-B_{2m+1}(\tfrac12-s)\bigr]
=\frac{-2B_{2m+1}(\frac12+s)}{2m(2m+1)}=c_m(s).
\tag{1.5}
\]
Thus
\[
\log\lambda_l(s)=2s\log x_l+\sum_{m=1}^{N}c_m(s)x_l^{-2m}+O_s(x_l^{-2N-2}).
\tag{1.6}
\]
The first coefficients are
\[
c_1(s)=-\frac{s(4s^2-1)}{12},\qquad
c_2(s)=-\frac{s(4s^2-1)(12s^2-7)}{480},
\tag{1.7}
\]
\[
c_3(s)=-\frac{s(4s^2-1)(48s^4-72s^2+31)}{4032}.
\tag{1.8}
\]

**(C3) Hurwitz zeta.** $\zeta_H(w,a)=\sum_{n\ge0}(n+a)^{-w}$ is meromorphic with a single simple pole at $w=1$,
\[
\zeta_H(1+\varepsilon,a)=\varepsilon^{-1}-\psi(a)+O(\varepsilon),
\tag{1.9}
\]
and is regular at $w=0,-1,-2,\dots$; $\zeta_H(w,1)=\zeta_R(w)$. We shall use the finite part $\mathrm{FP}\,\zeta_H(1,a)=-\psi(a)$.

---

## 2. The supercritical spectrum: proof of Theorem 1

Write $\alpha:=s-d/2>0$. Then
\[
\lambda_l(s)=\frac{\Gamma(l+d+\alpha)}{\Gamma(l-\alpha)}.
\tag{2.1}
\]
The numerator is finite and strictly positive for every $l\ge0$ because $l+d+\alpha>0$.

**Lemma 2.1 (Gamma sign).** Let $x<0$ be noninteger and write $x=-k+\theta$ with $k\in\mathbb Z_{\ge1}$ and $\theta\in(0,1)$. Then
\[
\operatorname{sgn}\Gamma(x)=(-1)^k.
\tag{2.2}
\]
*Proof.* Choose $k$ as above; then $x+k=\theta>0$, and the recurrence gives
$\Gamma(x+k)=\Gamma(x)\prod_{j=0}^{k-1}(x+j)$. Every factor $x+j=-(k-j)+\theta$ is negative (there are $k$ of them), while $\Gamma(x+k)>0$. Hence the sign is $(-1)^k$. $\square$

**Proof of Theorem 1.**

*(i) Integer $\alpha=m\in\mathbb Z_{\ge0}$.* The denominator $\Gamma(l-m)$ has poles exactly when $l-m\in\{0,-1,-2,\dots\}$, i.e. $l=0,1,\dots,m$. At these $l$ the ratio (2.1) is zero (the numerator is finite nonzero). For $l\ge m+1$, $l-m>0$, so $\Gamma(l-m)>0$ and $\lambda_l>0$. This proves the zero-mode statement and
\[
N_0(d,m)=\sum_{l=0}^m m_l
=\sum_{l=0}^m\left[\binom{l+d}{d}-\binom{l+d-2}{d}\right]\quad\text{(with }\tbinom{\cdot}{d}=0\text{ if smaller)}
=\binom{m+d}{d}+\binom{m+d-1}{d}
=\frac{2m+d}{d}\binom{m+d-1}{d-1}.
\]
(The dimension of $\oplus_{l=0}^m\mathcal H_l(S^d)$ equals the number of polynomials on $\mathbb R^{d+1}$ of degree $\le m$ minus those divisible by the squared radius; the hockey-stick identity gives the displayed sum.)

*(ii) Noninteger $\alpha>0$.* Put $n:=\lfloor\alpha\rfloor\ge0$, $\alpha=n+\theta$ with $\theta\in(0,1)$.
For $l\ge n+1$, $l-\alpha>0$, so $\Gamma(l-\alpha)>0$ and $\lambda_l>0$.
For $0\le l\le n$ set $k:=n-l+1\ge1$; then
\[
l-\alpha=l-n-\theta=-(n-l+1)+(1-\theta)=-k+(1-\theta),\qquad 1-\theta\in(0,1).
\]
By Lemma 2.1, $\operatorname{sgn}\lambda_l(s)=\operatorname{sgn}\Gamma(l-\alpha)=(-1)^k=(-1)^{n-l+1}$. This is negative iff $n-l+1$ is odd, i.e. iff $n-l$ is even, i.e. iff $l\equiv n\pmod 2$. Therefore the negative degrees are exactly $l=n,n-2,n-4,\dots\ge0$, and
\[
N_-(d,s)=\sum_{j=0}^{\lfloor n/2\rfloor}m_{n-2j}.
\]
This proves Theorem 1. $\square$

**Examples.** In the first supercritical window $d/2<s<d/2+1$ one has $0<\alpha<1$, $n=0$, hence $N_-=m_0=1$: only the constant spherical harmonic is negative. In the next interval $d/2+1<s<d/2+2$ (noninteger $\alpha\in(1,2)$), $n=1$, hence the negative degrees are $l=1$ with multiplicity $m_1=d+1$ (the first spherical harmonics); at $\alpha=1$ itself the zero modes are $l=0,1$ with total multiplicity $1+(d+1)=d+2$. For $d=2$: $m_l=2l+1$, and (0.3) equals $(r+1)(2r+1)$ if $n=2r$, $(r+1)(2r+3)$ if $n=2r+1$.

---

## 3. Zeta value at zero and eta invariant: proof of Theorem 2

Let $s>0$ be **noncritical**, i.e. $s-\frac d2\notin\mathbb Z_{\ge0}$. By Theorem 1 all $\lambda_l(s)\ne0$. For $\operatorname{Re}w>d/(2s)$ define
\[
\zeta_{|P_s|}(w)=\sum_{l=0}^\infty m_d(x_l)|\lambda_l(s)|^{-w},
\qquad
\eta_{P_s}(w)=\sum_{l=0}^\infty \operatorname{sgn}(\lambda_l(s))\,|\lambda_l(s)|^{-w}.
\tag{3.1}
\]
Both continue meromorphically to $\mathbb C$ by the splitting below.

**Lemma 3.1 (value at zero).** For every noncritical $s>0$, both $\zeta_{|P_s|}$ and $\eta_{P_s}$ are regular at $w=0$, and
\[
\zeta_{|P_s|}(0)
=\sum_{r=0}^{d-1}p_r\,\zeta_H(-r,a)
-\frac1{2s}\sum_{\substack{m\ge1\\2m-r=1}}p_r\,c_m(s)
=Q_d(s).
\tag{3.2}
\]
*Proof.* For $\alpha_l:=\log|\lambda_l(s)|-2s\log x_l$ we have, by (1.6), $\alpha_l=\sum_{m\ge1}c_m(s)x_l^{-2m}+O(x_l^{-2N})$ for every $N$. Fix $M$ with $2M>d$, put $\sigma^{(M)}(x)=\sum_{m=1}^{M-1}c_m(s)x^{-2m}$ and $\rho_l=\alpha_l-\sigma^{(M)}(x_l)=O(x_l^{-2M})$. Then
\[
\zeta_{|P_s|}(w)=\sum_{l}m_d(x_l)x_l^{-2sw}e^{-w\sigma^{(M)}(x_l)}
+\sum_{l}m_d(x_l)x_l^{-2sw}e^{-w\sigma^{(M)}(x_l)}\bigl(e^{-w\rho_l}-1\bigr).
\tag{3.3}
\]
The second series is holomorphic near $w=0$ and vanishes at $w=0$ because $2M>d$ implies absolute convergence of $\sum m_d(x_l)\rho_l$; more precisely, $e^{-w\rho_l}-1=O(w x_l^{-2M})$ and $m_d(x_l)=O(x_l^{d-1})$, so the summand is $O(|w|x_l^{d-1-2M})$ and $\sum x_l^{d-1-2M}<\infty$.

For the first series, expand the exponential to finite order $K$ with $K>\max(d/2,2)$ and $K\ge3$:
\[
e^{-w\sigma^{(M)}(x)}=\sum_{k=0}^{K-1}\frac{(-w\sigma^{(M)}(x))^k}{k!}+w^K H_K(w,x),
\tag{3.4}
\]
where $H_K$ is entire in $w$ and $|H_K(w,x)|\le C_K|\sigma^{(M)}(x)|^K$ for $|w|\le1$. The corresponding series over $l$ is holomorphic near $w=0$ (choose $K$ large enough that $d-1-2K< -1$, taking also the harmless factor $x^{-2s\operatorname{Re}w}$ close to $w=0$) and vanishes at $w=0$ because of the factor $w^K$.

For $0\le k\le K-1$, $(\sigma^{(M)})^k$ is a finite linear combination of $x^{-2n}$ with $n\ge k$; hence
\[
\sum_l m_d(x_l)x_l^{-2sw}\bigl(\sigma^{(M)}(x_l)\bigr)^k
=\sum_{n\ge k}A_{k,n}(s)\sum_{r=0}^{d-1}p_r\,\zeta_H(2sw+2n-r,a)
\tag{3.5}
\]
is meromorphic in $w$, with possible simple poles near $w=0$ only when $2sw+2n-r=1$ has a solution near $0$, i.e. $2n-r=1$ at $w=0$.

At $w=0$: the $k=0$ term contributes $\sum_r p_r\zeta_H(-r,a)$. The $k=1$ term is $-w\sum_m c_m\sum_r p_r\zeta_H(2sw+2m-r,a)$; a term with $2m-r=1$ is
\[
-w\,p_r c_m\left(\frac{1}{2sw}-\psi(a)+\text{analytic}\right)
=-\frac{p_rc_m}{2s}+O(w),
\]
giving the second term of (3.2); terms with $2m-r\ne1$ are $O(w)$ and vanish at $w=0$. For $k\ge2$, the pole factor is at most $1/w$, so the whole $k$-th term is $O(w^{k-1})$ and vanishes at $w=0$ for $k\ge2$. Adding the holomorphic tail proves (3.2). $\square$

The same argument is insensitive to the signs of a finite number of nonzero $\lambda_l$'s because only the positive quantities $|\lambda_l|$ enter; hence (3.2) holds for $\zeta_{|P_s|}$ also for $s>d/2$. Now
\[
\eta_{P_s}(w)=\zeta_{|P_s|}(w)-2\sum_{\lambda_l<0}|\lambda_l|^{-w}.
\tag{3.6}
\]
The finite sum at $w=0$ equals the number $N_-(d,s)$ of negative eigenvalues counted with multiplicity. Therefore, for noncritical $s$,
\[
\eta_{P_s}(0)=\zeta_{|P_s|}(0)-2N_-(d,s)=Q_d(s)-2N_-(d,s),
\tag{3.7}
\]
with $N_-=0$ when $0<s<d/2$ (Theorem 1 gives no negative modes there). This proves (0.5).

**Critical orders.** Let $s=d/2+m$, $m\in\mathbb Z_{\ge0}$. Choose noncritical $s_j\to s$. By Theorem 1 the zero modes are the finite set $Z=\{0,\dots,m\}$, with total multiplicity $N_0(d,m)$ from (0.4). For each $s_j$, $\zeta_{|P_s|}(0)=Q_d(s_j)$ counts each of these modes as $|\lambda|^0=1$; at the limit $\lambda_l(s_j)\to0$ for $l\in Z$, while the primed zeta omits them. Since $Q_d$ is continuous at $s>0$, the primed zeta value is $Q_d(s)-N_0(d,m)$. All nonzero eigenvalues at critical $s$ are strictly positive (Theorem 1), so $\eta_{P_s}(0)=\zeta'_{|P_s|}(0)$ there. This proves (0.8) and Theorem 2. $\square$

**Proof of the odd-$d$ vanishing.** For odd $d$, the polynomial $m_d(x)$ in (1.1) has only even powers of $x$ (see (1.2) for $d=3,5,6$ and the symbolic check for $d=7$), so the nonvanishing $p_r$ have even $r$. The archived identity $Q_d(s)=0$ for $0<s<d/2$ is then a rational identity in $s$ and extends to all noncritical $s>0$ by (3.2); we also verify it symbolically for $d=3,5,7$ in `verify.py`. For even $d$, substituting the listed polynomials $m_d$ into (3.2) gives the displayed $Q_2,Q_4,Q_6,Q_8$; these are checked symbolically in `verify.py`. $\square$

---

## 4. The absolute determinant formula: proof of Theorem 3

### 4.1 The regularization lemma

We prove a general lemma that yields (0.10).

**Lemma 4.1.** Let $m_d(x)=\sum_{r=0}^{d-1}p_r x^r$, $x_l=l+a$, and let $\lambda_l\ne0$ ($l\ge0$) be real numbers with asymptotic expansion as $l\to\infty$
\[
\log|\lambda_l|=2s\log x_l+\sum_{m=1}^{N}c_m x_l^{-2m}+O(x_l^{-2N-2})
\qquad\text{for every }N,
\tag{4.1}
\]
where $s>0$. For $\operatorname{Re}w$ large define $\zeta(w)=\sum_{l\ge0}m_d(x_l)|\lambda_l|^{-w}$ and continue meromorphically. Fix $M\ge1$ with $2M>d$ and put
\[
\sigma^{(M)}(x):=\sum_{m=1}^{M-1}c_m x^{-2m},\qquad
\rho_l:=\log|\lambda_l|-2s\log x_l-\sigma^{(M)}(x_l).
\tag{4.2}
\]
Then $\zeta$ is regular at $w=0$ and
\[
\boxed{
\begin{aligned}
-\zeta'(0)
={}&-2s\sum_{r=0}^{d-1}p_r\zeta_H'(-r,a)
+\sum_{m=1}^{M-1}c_m\sum_{r=0}^{d-1}p_r\,\mathrm{FP}\,\zeta_H(2m-r,a)\\
&-\frac{1}{4s}\sum_{\substack{m_1,m_2\ge1\\ 2(m_1+m_2)-1\le d-1}}
p_{2m_1+2m_2-1}\,c_{m_1}c_{m_2}
+\sum_{l=0}^\infty m_d(x_l)\rho_l .
\end{aligned}}
\tag{4.3}
\]
*Proof.* We use the split (3.3) with $c_m=c_m(s)$ and the expansion (3.4) for the first series. The second series is holomorphic near $w=0$; its value at $0$ is $0$, and its derivative at $0$ is
\[
\left.\frac{d}{dw}\right|_{0}\sum_l m_d(x_l)x_l^{-2sw}e^{-w\sigma^{(M)}(x_l)}\bigl(e^{-w\rho_l}-1\bigr)
=-\sum_l m_d(x_l)\rho_l,
\tag{4.4}
\]
the series converging absolutely because $\rho_l=O(x_l^{-2M})$ and $2M>d$. Thus it contributes $+\sum_l m_d(x_l)\rho_l$ to $-\zeta'(0)$.

For the first series, use (3.4) and the representation (3.5). Only derivatives at $w=0$ of the meromorphic functions (3.5) matter. We have seen that possible poles near $w=0$ are simple and occur only when $2n-r=1$ at $w=0$.

* $k=0$: $A_{0,0}=1$, so this term is $\sum_r p_r\zeta_H(2sw-r,a)$; its derivative at $0$ is $2s\sum_r p_r\zeta_H'(-r,a)$. Its contribution to $-\zeta'(0)$ is $-2s\sum_r p_r\zeta_H'(-r,a)$.

* $k=1$: the term is $-w\sum_m c_m\sum_r p_r\zeta_H(2sw+2m-r,a)$. If $2m-r\ne1$, the derivative at $0$ is $-\sum p_rc_m\zeta_H(2m-r,a)$, contribution $+$ that. If $2m-r=1$, using (1.9),
  \[
  -w\,p_rc_m\left(\frac1{2sw}-\psi(a)+O(w)\right)
  =-\frac{p_rc_m}{2s}+w\,p_rc_m\psi(a)+O(w^2),
  \]
  so the derivative at $0$ is $+p_rc_m\psi(a)=p_rc_m\,\mathrm{FP}\,\zeta_H(1,a)$; again the contribution to $-\zeta'(0)$ is $+\sum p_rc_m\,\mathrm{FP}\,\zeta_H(2m-r,a)$. Summing gives the second line of (4.3).

* $k=2$: the term is $\frac{w^2}{2}\sum_{n}\sum_{m_1+m_2=n}c_{m_1}c_{m_2}\sum_r p_r\zeta_H(2sw+2n-r,a)$. If $2n-r\ne1$, it is $O(w^2)$ and has zero derivative at $0$. If $r=2n-1$, the simple pole gives
  \[
  \frac{w^2}{2}\,A_{2,n}p_{2n-1}\left(\frac{1}{2sw}+O(1)\right)
  =\frac{p_{2n-1}A_{2,n}}{4s}\,w+O(w^2),
  \]
  whose derivative at $0$ is $\frac{p_{2n-1}A_{2,n}}{4s}$. The contribution to $-\zeta'(0)$ is therefore $-\frac{1}{4s}\sum_n p_{2n-1}\sum_{m_1+m_2=n}c_{m_1}c_{m_2}$, which is the third line of (4.3) (with the sum restricted to $2n-1\le d-1$, since $p_r=0$ otherwise).

* $k\ge3$: each term is $O(w^k)$ if regular, or $O(w^{k-1})$ if it has the simple pole; in either case its value and first derivative at $w=0$ vanish because $k\ge3$. The finite exponential remainder also vanishes to order at least two and contributes zero to the derivative at $0$ (choosing $K$ large enough as in Lemma 3.1).

Summing all contributions gives (4.3). $\square$

### 4.2 Proof of (0.10)

Apply Lemma 4.1 with $\lambda_l=\lambda_l(s)$ from (0.1) and $c_m=c_m(s)$ from (1.6)–(1.7). The expansion (4.1) is (1.6). The finite correction term is exactly the third line of (0.10). The remaining series is $\sum_l m_d(x_l)\rho_l$ with $\rho_l=O(x_l^{-2M})$, so it converges absolutely like $\sum_l l^{d-1-2M}$ because $2M>d$. This proves Theorem 3. The conditional convergence of the series for $M$ satisfying $2M>d$ and the identity for every such $M$ imply independence of $M$. $\square$

**Remark 4.2 (why the $k=2$ term is present).** In the archived $S^2$ formula one has $p_2=p_3=\cdots=0$, $p_1=2$; the condition $2(m_1+m_2)-1\le1$ has no solution with $m_1,m_2\ge1$, so the correction vanishes. For $d=3,5$ all nonzero $p_r$ have even $r$ while $2(m_1+m_2)-1$ is odd, so the correction again vanishes. For $d=4$ one has $p_3=\frac13$, giving the single term $-\frac{1}{4s}p_3c_1(s)^2=-c_1(s)^2/(12s)=-s(s^2-\frac14)^2/108$; it is checked in `verify.py` to be necessary to reproduce the archived critical $P_4$ determinant.

---

## 5. Critical primed determinant: proof of Corollary 4

Let $s_0=d/2+m$ with $m\in\mathbb Z_{\ge0}$, and let $Z=\{0,\dots,m\}$ be the zero-degree set of Theorem 1. By definition,
\[
\zeta_{|P_{s_0}|}'(w)=\sum_{l\notin Z}m_d(x_l)|\lambda_l(s_0)|^{-w}
\quad\text{for }\operatorname{Re}w\text{ large},
\tag{5.1}
\]
so $-\zeta'_{|P_{s_0}|}(0)=\log\det'_\zeta|P_{s_0}|$. The proof of Lemma 4.1 applies to this sum, with the finite set $Z$ removed from the three sums. Since the finite removal changes the analytic continuation of $\sum_l$ by the finite sum over $Z$, we obtain the following.

**Corollary 4.1 (primed critical determinant).** For $s_0=d/2+m$, $m\in\mathbb Z_{\ge0}$, and any $M$ with $2M>d$,
\[
\boxed{
\begin{aligned}
\log\det\nolimits_\zeta'|P_{s_0}^{S^d}|
={}&-2s_0\Bigl[\sum_{r=0}^{d-1}p_r\zeta_H'(-r,a)
      +\sum_{l=0}^m m_l\log x_l\Bigr]\\
&+\sum_{k=1}^{M-1}c_k(s_0)\Bigl[\sum_{r=0}^{d-1}p_r\,\mathrm{FP}\,\zeta_H(2k-r,a)
      -\sum_{l=0}^m m_l x_l^{-2k}\Bigr]\\
&-\frac{1}{4s_0}\sum_{\substack{m_1,m_2\ge1\\2(m_1+m_2)-1\le d-1}}
  p_{2m_1+2m_2-1}c_{m_1}(s_0)c_{m_2}(s_0)\\
&+\sum_{l=m+1}^{\infty}m_d(x_l)\Bigl[
   \log\lambda_l(s_0)-2s_0\log x_l-\sum_{k=1}^{M-1}c_k(s_0)x_l^{-2k}\Bigr],
\end{aligned}}
\tag{5.2}
\]
where the series now starts at $l=m+1$ and all $\lambda_l(s_0)>0$. In particular, the right side is finite and is independent of $M$.

*Proof.* Split the sum over $l\notin Z$ in the proof of Lemma 4.1. For a finite set $Z$, the analytic continuation of $\sum_{l\notin Z}f_l x_l^{-w}$ at $w=0$ differs from that of $\sum_l f_l x_l^{-w}$ by $-\sum_{l\in Z}f_l$ (value) and by $+\sum_{l\in Z}f_l\log x_l$ in the corresponding regularized logarithm; all other steps are unchanged. The remainder convergence is unaffected since $m_d(x_l)\lambda_l$-asymptotics are unchanged for large $l$. $\square$

**Check for $d=4$, $s_0=2$ ($P_4$).** Here $m=0$, $Z=\{0\}$, $a=3/2$, $p_3=1/3$, $p_1=-1/12$; (5.2) evaluated with $M=7$ gives
\[
\log\det{}' P_4^{S^4}=0.070256655119239156215480646027\ldots,
\tag{5.3}
\]
in agreement with the archived exact formula
\[
\log\det{}'P_4=-\frac43\zeta_R'(-3)-\frac{14}{3}\zeta_R'(-1)-\log6+\frac{79}{72}
\tag{5.4}
\]
(`swarm_smy50crzj` m1, (0.7)) to more than 20 digits. This check also confirms the $k=2$ correction: without it the value is shifted by $c_1(2)^2/(24)=6.25/24=0.260416\ldots$. The $d=3$ critical value at $s_0=3/2$ is new and equals $1.236075257024579986484181942766\ldots$.

---

## 6. Spectral-cut determinant: proof of Corollary 5

For noncritical $s$ with $N_-=N_-(d,s)<\infty$ negative eigenvalues, choose a spectral cut of argument $\theta\in(-\pi,\pi]$ on the nonzero spectrum:
\[
\zeta_{P_s}^{(\theta)}(w):=\sum_{\lambda_l>0}m_d(x_l)\lambda_l(s)^{-w}
+e^{-i\theta w}\!\!\sum_{\lambda_l<0}m_d(x_l)|\lambda_l(s)|^{-w}.
\tag{6.1}
\]
Then $\zeta^{(\theta)}(0)=\zeta_{|P_s|}(0)$ is independent of $\theta$ and, differentiating at $w=0$,
\[
-\bigl(\zeta_{P_s}^{(\theta)}\bigr)'(0)
=\log\det\nolimits_\zeta|P_s|+i\theta\,N_-(d,s).
\tag{6.2}
\]
Indeed, each negative eigenvalue contributes an extra factor $e^{-i\theta w}$ whose derivative at $0$ is $-i\theta$, hence $+i\theta$ to $-\zeta'(0)$. In the first supercritical window $d/2<s<d/2+1$ one has $N_-=1$ (Theorem 1), so with $\theta=\pi$ (cut along the negative axis) the principal-branch determinant satisfies
\[
\det_{\rm cut,\pi}P_s=-\det\nolimits_\zeta|P_s|.
\tag{6.3}
\]
For a general noncritical window the phase is $e^{i\theta N_-}$; at critical orders one uses the primed absolute determinant of Corollary 4.1 and there is no phase because all nonzero eigenvalues are positive. In finite dimension this reduces to the elementary identity $\log\det_{\rm branch} A=\sum_\lambda\log_{\rm branch}\lambda=\log|\det A|+i\theta N_-$; `verify.py` checks it on explicit diagonal matrices.

---

## 7. Explicit formulas in low dimensions

### 7.1 $d=2$

Here $a=1/2$, $m_2(x)=2x$, $p_1=2$. The $k=2$ correction vanishes. Formula (0.10) becomes the archived $S^2$ formula; its supercritical values include
\[
\begin{aligned}
\log\det\nolimits_\zeta|P_{5/4}^{S^2}|&=-0.114896467411269587297472390928902223\ldots,\\
\log\det\nolimits_\zeta|P_{7/4}^{S^2}|&=-0.733300475182923027904539799791561270\ldots.
\end{aligned}
\tag{7.1}
\]
In the window $1<s<2$ ($\alpha=s-1\in(0,1)$) one has $N_-=1$, $Q_2(s)=s^2/3$, hence
\[
\eta_{P_s}(0)=\frac{s^2}{3}-2,\qquad
\eta_{P_{5/4}}(0)=-\frac{71}{48},\qquad
\eta_{P_{7/4}}(0)=-\frac{47}{48}.
\tag{7.2}
\]
At the critical point $s=2$ ($\alpha=1$, zero degrees $l=0,1$) one has $N_0=m_0+m_1=1+3=4$ and $\eta_{P_2}(0)=Q_2(2)-4=\frac43-4=-\frac83$.

### 7.2 $d=3$

Here $a=1$, $m_3(x)=x^2$, $p_2=1$; $Q_3(s)\equiv0$; the $k=2$ correction vanishes. With $M=2$ formula (0.10) reads
\[
\boxed{
\log\det\nolimits_\zeta|P_s^{S^3}|
=\frac{s\,\zeta_R(3)}{2\pi^2}-\frac{c_1(s)}{2}
+\sum_{l=0}^{\infty}(l+1)^2\Bigl[
\log\Bigl|\frac{\Gamma(l+\frac32+s)}{\Gamma(l+\frac32-s)}\Bigr|
-2s\log(l+1)-\frac{c_1(s)}{(l+1)^2}\Bigr],
}
\tag{7.3}
\]
using $\zeta_R'(-2)=-\zeta_R(3)/(4\pi^2)$ and $c_1(s)=-s(4s^2-1)/12$. At $s=\frac12$, $c_1(\frac12)=0$ and $\lambda_l(\frac12)=l+1$, so the series vanishes identically and
\[
\log\det\nolimits_\zeta P_{1/2}^{S^3}=\frac{\zeta_R(3)}{4\pi^2}
=0.03044845705839327078025153047\ldots,
\qquad
\zeta_{P_{1/2}^{S^3}}(0)=\zeta_R(-2)=0.
\tag{7.4}
\]
At $s=2\in(3/2,5/2)$ (first supercritical window, only $l=0$ negative),
\[
\log\det\nolimits_\zeta|P_2^{S^3}|
=1.641522580224683461202325712231977094\ldots,
\qquad
\eta_{P_2}(0)=-2.
\tag{7.5}
\]
At $s=3$ ($\alpha=\frac32$, $n=1$) the negative degrees are $l=1$ with $m_1=4$, so $N_-=4$ and $\eta_{P_3}(0)=-8$. At critical $s=5/2$ ($\alpha=1$) the zero degrees are $l=0,1$, $N_0=1+4=5$, and $\eta_{P_{5/2}}(0)=-5$. The primed value at critical $s=3/2$ is $\log\det' P_{3/2}^{S^3}=1.236075257024579986484181942766\ldots$.

### 7.3 $d=4$

Here $a=3/2$, $m_4(x)=x^3/3-x/12$, $p_3=1/3$, $p_1=-1/12$. With $M=3$ (so $2M=6>4$), formula (0.10) is
\[
\boxed{
\begin{aligned}
\log\det\nolimits_\zeta|P_s^{S^4}|
={}&-2s\Bigl[\frac13\zeta_H'(-3,\tfrac32)-\frac1{12}\zeta_H'(-1,\tfrac32)\Bigr]\\
&+c_1(s)\Bigl[\frac13\zeta_H(-1,\tfrac32)+\frac1{12}\psi(\tfrac32)\Bigr]
+c_2(s)\Bigl[-\frac13\psi(\tfrac32)-\frac1{12}\zeta_H(3,\tfrac32)\Bigr]\\
&-\frac{s(s^2-\frac14)^2}{108}
+\sum_{l=0}^{\infty}m_4\bigl(l+\tfrac32\bigr)\Bigl[
\log|\lambda_l(s)|-2s\log\bigl(l+\tfrac32\bigr)\\
&\hspace{42mm}-\frac{c_1(s)}{(l+\frac32)^2}-\frac{c_2(s)}{(l+\frac32)^4}\Bigr],
\end{aligned}}
\tag{7.6}
\]
where $m_4(l+\frac32)=\frac{(l+\frac32)[(l+\frac32)^2-\frac14]}{3}$ and the $-\frac{s(s^2-\frac14)^2}{108}$ is the $k=2$ correction. At $s=\frac12$ one has $c_m(\frac12)=0$ and $\lambda_l(\frac12)=l+\frac32=x_l$, so the series vanishes and
\[
\log\det\nolimits_\zeta P_{1/2}^{S^4}
=-2s\sum_r p_r\zeta_H'(-r,\tfrac32)\Big|_{s=\frac12}
=-\Bigl[\frac13\zeta_H'(-3,\tfrac32)-\frac1{12}\zeta_H'(-1,\tfrac32)\Bigr]
=0.00581386194389761321645523\ldots.
\tag{7.7}
\]
In the first supercritical window $2<s<3$,
\[
\log\det\nolimits_\zeta|P_{5/2}^{S^4}|
=2.048924999775097791213171437431903141\ldots,
\qquad
\eta_{P_{5/2}}(0)=\frac{275}{576}-2=-\frac{877}{576},
\tag{7.8}
\]
because $N_-=m_0=1$ and $Q_4(5/2)=275/576$. At the critical order $s=2$ ($P_4$) Corollary 4.1 gives (5.3); at $s=3$ ($\alpha=1$) the zero degrees are $l=0,1$ with $N_0=1+5=6$, $Q_4(3)=11/10$, so $\eta_{P_3}(0)=-\frac{49}{10}$, and the primed absolute determinant equals $-13.668276920732725\ldots$.

---

## 8. What is new, what is imported, and what is not claimed

**New results of this report.**
1. The exact supercritical spectral sign classification of Theorem 1 (harmonic degrees, parity, multiplicities $N_-$ and $N_0$).
2. The extension of $\zeta_{|P_s|}(0)=Q_d(s)$ and the exact eta value (0.5)/(0.8) to all noncritical $s>0$ and to critical orders.
3. The exact general-$d$ absolute-value determinant formula (0.10) for all noncritical $s>0$, including its finite $k=2$ Hurwitz-residue correction; in particular the first general-$d$ determinant formula covering $s>d/2$.
4. The critical primed formula (5.2), the spectral-cut phase (6.2)–(6.3), the explicit $S^3$ and $S^4$ formulas (7.3), (7.6), and the new numerical values in (0.12).

**Imported / archived / classical.**
* Spectrum (0.1), multiplicities (0.2), the multiplicity polynomial (1.1), conformal covariance and the closed $Q_2,Q_4,Q_6,Q_8$: archived `swarm_smy53ro7n` m4 (and references therein to `swarm_smy45encj` m5, `swarm_smy50crzj` m2, `swarm_smy52f1ow` m2/m7).
* The $S^2$ general-order determinant formula and its $s=1/2$ value: archived `swarm_smy53ro7n` m4; used as a consistency limit of (0.10).
* The critical $P_4$ determinant on $S^4$: archived `swarm_smy50crzj` m1 and `swarm_smy52f1ow` m1; used as a nontrivial check of Corollary 4.1.
* Gamma recurrence/sign, Stirling–Binet expansion, Bernoulli polynomials and Hurwitz zeta: classical, listed in `sources.md`.

**Not claimed.**
* No claim of literature priority. No attempt to identify the anomaly density of $P_s$ with a specific $Q$-curvature normalization for $s>d/2$; the connectedness/Green's function of $P_s$ in the supercritical range (where $P_s$ is not positive) is not studied here.
* Only the round sphere is treated. Non-round metrics, higher-genus surfaces and the supercritical conformal fractional Yamabe problem are not addressed.
* For integer orders $s\ge3$ with $m\ge1$ zeros, the primed formula (5.2) is proved but only the $d=4,s=2$ and $d=4,s=3$ cases are evaluated numerically; no claim about the pole structure at negative integer orders is made.
* Numerical verification is corroborating only; the proofs in §§2–6 are analytic.

---

## 9. Deterministic verification

`verify.py` uses fixed precision `mpmath.mp.dps=60`, `sympy` for exact rational/polynomial identities, and fixed finite sums with explicit truncation bounds. It checks:

1. the multiplicity polynomials $m_d(x)$ and coefficients $p_r$ for $d=2,\dots,7$, and the rational polynomials $Q_2,Q_4,Q_6,Q_8$ and $Q_d=0$ for odd $d$;
2. the Gamma sign lemma and the exact negative/zero degree counts of Theorem 1 by direct enumeration for many $d,s$, including all critical integer $\alpha$;
3. the closed formulas for $N_0(d,m)$ and $N_-(d,s)$ and several exact rational values of $\eta(0)$;
4. the value formula (3.2) (Hurwitz finite parts and residues) and the agreement of $Q_d$ with the archived polynomials;
5. the determinant formula (0.10): $M$-independence, its reduction to the archived $S^2$ values at $s=\frac14,\frac12,\frac34$, the exact $S^3$ value (7.4), the archived critical $P_4$ value (5.3)–(5.4) including the $k=2$ correction, and the new supercritical values (0.12);
6. the primed formula (5.2) at $d=3,s=3/2$ and $d=4,s=2,3$;
7. the spectral-cut phase identity (6.2)–(6.3) on finite-dimensional diagonal models with one or several negative eigenvalues;
8. the convergence rate of the remainder series and the stability of all quoted decimal values under increase of $M$ and the truncation length.

The saved output `verify_output.txt` records each pass line and ends in `ALL CHECKS PASSED`.
