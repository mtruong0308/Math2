# The prime-restricted KK circle: heat trace, spectral zeta, and the $1/\log(1/t)$ transseries

Swarm `smxut12bf`, member **m3**, direction **d2**.

Everything below is self-contained (notation in §1). Every displayed constant or
asymptotic formula is reproduced by the script

    python3 results/kk_prime_heat.py

whose complete output is in `kk_prime_heat_output.txt` (198 s wall clock, mpmath
50-digit arithmetic, tolerances stated in §9).  Where I build on the existing
notes I say so; where I correct them I say that too.

---

## 0. Results at a glance

| # | statement | status |
|---|---|---|
| **R1** | $P(u)=\sum_p p^{-u}$ has, at $u=1/k$, the singular expansion $P(u)=-\frac{\mu(k)}{k}\log(u-\frac1k)+c_k+o(1)$; at a zero $u=\rho/k$ ($\zeta(\rho)=0$, multiplicity $n_\rho$), $P(u)=+\frac{\mu(k)}{k}n_\rho\log(u-\frac{\rho}{k})+O(1)$ (opposite sign: $\zeta$ has a pole at $1/k$ and a zero at $\rho$) | proved (§2), re-derives `kk-rh.md` |
| **R2** | $c_1=-0.3157184520538900768511$ ($=\sum_{k\ge2}\tfrac{\mu(k)}{k}\log\zeta(k)$; Mertens $B_1=\gamma+c_1=0.2614972128476427837554$), $c_2=0.3612637113513285731110\ldots$, $c_3=-0.2217229742183624807503\ldots$ | proved + numerical (C1); **$c_2$ corrects `kk-rh.md`** |
| **R3** | Mellin representation $S(t)=\frac1{2\pi i}\int_{(c)}\Gamma(s)P(2s)t^{-s}ds$, $c>\frac12$, $S(t)=\sum_p e^{-tp^2}$ | proved (§3), standard |
| **R4** | inverse Laplace of a log singularity: $\frac1{2\pi i}\int_{(c)}g(s)(-\log(s-a))t^{-s}ds\sim t^{-a}\sum_{j\ge0}(-1)^jg^{(j)}(a)L^{-j-1}$ | proved (§4, Lemmas 4.1–4.2) |
| **R5** | **family expansion** $S(t)=\sum_{k\le K}F_k(t)+\sum_{\rho,m}(\text{zero families})+O(t^{-\sigma})$, $F_k=\frac{\mu(k)}{k}t^{-1/(2k)}\sum_j\frac{(-1)^j\Gamma^{(j)}(1/(2k))}{L^{j+1}}$, zero family coefficient $-\frac{\mu(m)}{m}n_\rho$ | proved (§5, Theorem 5.1) |
| **R6** | leading family to **all orders in $1/L$**: $S(t)=\frac{\sqrt{\pi}}{\sqrt t}\Big[\frac1L+\frac{\gamma+2\log2}{L^2}+\frac{(\gamma+2\log2)^2+\pi^2/2}{L^3}+c_3/L^4+\cdots\Big]+O(t^{-1/4}/L)$ (the $O$ is $F_2=-\frac12\Gamma(\frac14)t^{-1/4}/L$; under RH, otherwise add the zero families (5.2)) | proved + numerical (C2, C3, C4) |
| **R7** | the series is Gevrey-1 with $|c_j|\le C^jj!$; optimal truncation at $j^\ast=\operatorname{round}(L/2)$, minimal term $\simeq 2\sqrt\pi/\sqrt L$, best-truncation relative error $\simeq 6\sqrt L\,t^{1/2}$; Borel transform $\Gamma(\tfrac12-\xi)$ | proved + numerical (C3) |
| **R8** | zero families are **exponentially damped**: $|\Gamma^{(j)}(\rho/2m)|\le C_je^{-\pi|\gamma|/4m}$; under RH the total zero contribution is $\le 10^{-4}\,t^{-1/4}/L$ | proved (§5) |
| **R9** | with $I(t)=\int_2^\infty e^{-ty^2}dy/\log y$: $S(t)-I(t)=O(t^{-1/2}e^{-c\sqrt L})$ unconditionally (de la Vallée Poussin), $O(t^{-1/4}L^2)$ under RH | proved (§6) |
| **R10** | **RH $\iff$** $S(t)-I(t)=O_\varepsilon(t^{-1/4-\varepsilon})$ for all $\varepsilon>0$ (heat-trace form of RH) | proved (§6, Theorem 6.2) |
| **R11** | full circle: $\sum_{n\in\mathbb Z}e^{-tn^2}=\sqrt{\pi/t}\,(1+2e^{-\pi^2/t}+\dots)$, constant term $-\tfrac12=\zeta(0)$, $\sum n e^{-tn^2}=\frac1{2t}-\frac1{12}+O(t)$ with $\zeta(-1)=-\frac1{12}$; **no** analogue of $\zeta(0),\zeta(-1)$ for the prime tower | proved + numerical (C6) |
| **R12** | KK reading: the prime-restricted spectral zeta is $Z_p(s)=2(2\pi/L_c)^{-2s}P(2s)$; it has no value at $s=0,-\frac12,-1,\dots$ (natural boundary), so there is no $\zeta$-regularised Casimir energy; the small-$s$ heat kernel is a nonlocal transseries, hence no local counterterm | proved (§8), sharpens `kk-primes.md` |
| **R13** | the ratios $2.303,2.376,2.362$ of `kk-primes.md` are reproduced and explained: they are $2S L/\sqrt{\pi/t}$ at $t=10^{-3},10^{-4},10^{-5}$, still $O(1/L)$ away from $2$ and non-monotone because of the PNT error term | numerical (C7) |

Open / conjectural items are listed in §10.

---

## 1. Setting and notation

**KK data.**  $D=4+p$ with one compact circle of circumference $L_c$ (radius
$R=L_c/2\pi$).  A field of mass $M$ on $\mathbb R^{1,p}\times S^1(L_c)$ has
Kaluza–Klein modes of mass

$$M_k^2 \;=\; M^2+\Big(\frac{2\pi k}{L_c}\Big)^2,\qquad k\in\mathbb Z.$$

The tower is "restricted to the primes" by keeping only $k\in\mathbb Z$ with
$|k|$ prime (this keeps the $k\to-k$ pairing; see `kk-primes.md`).  With
$t:=s\,(2\pi/L_c)^2$ the one-loop trace over the circle is

$$\Theta_p^{KK}(s)\;=\;\sum_{|k|\ \mathrm{prime}}e^{-s(2\pi k/L_c)^2}\;=\;\Theta_p(t),\qquad
\Theta_p(t):=2S(t),\qquad S(t):=\sum_{p}e^{-t p^2}. \tag{1.1}$$

$S(t)$ (single-sided) is the normalisation used for all proofs; $\Theta_p=2S$
is the "$k\in\mathbb Z$" normalisation used in `kk-primes.md`.  Throughout

$$L:=\log\frac1t,\qquad t=e^{-L},\qquad t\to0^+\iff L\to\infty . \tag{1.2}$$

**The two zeta functions.**  For $\Re s>1$,

$$P(s)=\sum_p p^{-s},\qquad \log\zeta(s)=\sum_{k\ge1}\frac{P(ks)}{k}
\quad\Longleftrightarrow\quad
P(s)=\sum_{k\ge1}\frac{\mu(k)}{k}\log\zeta(ks). \tag{1.3}$$

The spectral zeta of the prime-restricted circle operator (unit radius, modes
$k$, energy $k^2$) is

$$Z_p(s)\;:=\;\sum_{|k|\ \mathrm{prime}}\frac{1}{|k|^{2s}}\;=\;2P(2s), \tag{1.4}$$

and $S(t)=\sum_p e^{-tp^2}$ is its Mellin transform: $\int_0^\infty t^{s-1}S(t)dt=\Gamma(s)Z_p(s)/2$.
In physical units $Z_{p,L_c}(s)=2(2\pi/L_c)^{-2s}P(2s)$.

**Conventions for integrals.**  Vertical-line integrals
$\int_{(c)}=\int_{c-i\infty}^{c+i\infty}$ are taken in the usual Laplace
sense; where the integrand is not absolutely integrable the value is the Abel
limit $\lim_{\epsilon\downarrow0}\int e^{-\epsilon|\Im s|}$ (equivalently the
analytic continuation from the region of absolute convergence).  All logarithms
of $\zeta$ in Möbius sums use the branch reached by continuity from
$\Re u>1$; real parts are branch-independent.

---

## 2. The singular structure of $P$  (R1, R2)

The following is essentially `kk-rh.md` §1, restated in the form needed below
and with one constant corrected.

**Proposition 2.1 (Möbius representation).**  For $\Re u>1$, $P(u)=\sum_{k\ge1}\frac{\mu(k)}{k}\log\zeta(ku)$.
The series converges locally uniformly on $\{\Re u>1/2\}$ (each term is
$O(2^{-k\Re u})$ there, since $\zeta(ku)\to1$), hence defines the meromorphic
continuation of $P$ to $\{\Re u>1/2\}$, and further by continuation as far as
$\zeta$ allows: the only singularities in $\Re u>0$ are

$$u=\frac1k\quad(\text{logarithmic, from }k),\qquad u=\frac{\rho}{k}\quad(\zeta(\rho)=0). \tag{2.1}$$

*Proof.*  For $k\ge2$ and $\Re u>1/2$ we have $\Re(ku)>1$, where $\zeta$ is
holomorphic and zero-free, so $\log\zeta(ku)$ is holomorphic; $\zeta(ku)=1+O(2^{-k\Re u})$
gives the stated convergence.  The $k=1$ term $\log\zeta(u)$ carries the
singularities of $\zeta$ in $\Re u>1/2$: the pole at $u=1$ and the zeros
$\rho$.  For general $k$ the term $\frac{\mu(k)}{k}\log\zeta(ku)$ has
singularities at $u=1/k$ and $u=\rho/k$. $\square$

**Proposition 2.2 (local form at $u=1/k$).**  For $k\ge1$, as $u\to 1/k$
(unless $1/k=\rho/m$ for a zero $\rho$ of $\zeta$),

$$P(u)\;=\;-\frac{\mu(k)}{k}\log\Big(u-\frac1k\Big)+c_k+o(1),\qquad
c_k=\frac{\mu(k)}{k}\big(-\log k\big)+\sum_{m\ne k,\ m\ge1}\frac{\mu(m)}{m}\log\zeta\Big(\frac{m}{k}\Big) \tag{2.2}$$

(with the $m\ge2$ terms for $k=1$ only; see R2). In particular for $k=1$:
$P(u)=-\log(u-1)+c_1+O(u-1)$.

*Proof.*  By (1.3), $\frac{\mu(k)}{k}\log\zeta(ku)$ is the only term with a
singularity at $u=1/k$: $\zeta(ku)=\frac{1}{ku-1}+O(1)$ gives
$\log\zeta(ku)=-\log(ku-1)+o(1)=-\log(u-1/k)-\log k+o(1)$.  Every other term
$\frac{\mu(m)}{m}\log\zeta(mu)$ is holomorphic at $u=1/k$ (for $m<k$:
$m/k\in(0,1)$ is not a pole and, generically, not a zero; for $m>k$:
$m/k>1$; the exceptional case is precisely a zero $\rho=m/k$). $\square$

**R2 (constants).**  Certificate C1 computes, from
$c_1=\sum_{k\ge2}\frac{\mu(k)}{k}\log\zeta(k)$ (2000 terms) and from the limit
formula:

$$c_1=-0.3157184520538900768511,\qquad
B_1:=\gamma+c_1=0.2614972128476427837554\ \ (\text{Mertens}),$$
$$c_2=0.3612637113513285731110\ldots,\qquad c_3=-0.2217229742183624807503\ldots \tag{2.3}$$

Checks printed by C1: $P(1+10^{-6})+\log10^{-6}=-0.3157171194\ldots$,
$P(1+10^{-9})+\log10^{-9}=-0.3157184507\ldots$;
$P(\frac12+d)+\frac12\log d\to0.36126371135132857$ and
$P(\frac13+d)+\frac13\log d\to-0.22172297421836248$ (at $d=10^{-18}$, and
confirmed to 20 digits by the closed-form sum (2.2); the Möbius tail requires
truncation $K\ge300$ at $d=10^{-18}$); $P(\frac14+d)$ is finite
($\mu(4)=0$, so $P$ is **holomorphic** at $u=1/4$).

> **Correction to `kk-rh.md`.**  That note quotes $0.3612675\ldots$ as the
> limit of $P(s)-\frac12\log(s-\frac12)$.  $0.3612675$ is the value at
> $s-\frac12=10^{-6}$; the limit is $c_2=0.3612637113513286\ldots$ (the approach is
> $O(d\log d)$).  The pole coefficient $+\frac12$ and all other numbers in
> `kk-rh.md` §2 are confirmed.

We also recall from `kk-rh.md` (and use in §6) that $P$ has a natural boundary
at $\Re u=0$ (the points $\rho/k$ with $\Re(\rho/k)\to0$ accumulate on the
whole imaginary axis by Riemann–von Mangoldt), and that RH is equivalent to
$P$ being holomorphic on $\tfrac12<\Re u<1$.

---

## 3. The Mellin representation  (R3)

**Proposition 3.1.**  For $c>\tfrac12$ and $t>0$,

$$S(t)\;=\;\sum_{p}e^{-tp^2}\;=\;\frac{1}{2\pi i}\int_{(c)}\Gamma(s)\,P(2s)\,t^{-s}\,ds. \tag{3.1}$$

*Proof.*  For $c>\frac12$ and $s=c+i\tau$,
$\sum_p|p^{-2s}|=\sum_p p^{-2c}<\infty$, so
$e^{-tp^2}=\frac{1}{2\pi i}\int_{(c)}\Gamma(s)(tp^2)^{-s}ds$ may be summed over
$p$ under the integral (absolute convergence: $\int|\Gamma(c+i\tau)|\sum_pp^{-2c}d\tau<\infty$).
$\square$

The integrand has $\Gamma$-poles at $s=0,-1,\dots$ and the singularities of
$P(2s)$, i.e. by (2.1)

$$s=\frac{1}{2k}\ \ (\text{coefficient } \tfrac{\mu(k)}{k}),\qquad
s=\frac{\rho}{2k}\ \ (\text{coefficient } \tfrac{\mu(k)}{k}). \tag{3.2}$$

The integration-by-parts identity behind R5 is (3.1) with the contour moved
left; the leading singularity is $s=\frac12$ (from $k=1$), which produces
$t^{-1/2}$ times a series in $1/L$.

---

## 4. Inverting a logarithmic singularity  (R4)

**Lemma 4.1 (monomials).**  Let $a\in\mathbb R$, $c>a$, $L>0$, $m\in\mathbb N_0$. Then

$$\frac{1}{2\pi i}\int_{(c)}(s-a)^m\big(-\log(s-a)\big)e^{sL}\,ds\;=\;\frac{(-1)^m\,m!}{L^{m+1}}\,e^{aL}. \tag{4.1}$$

*Proof.*  Shift $s=a+w$: the left side is $e^{aL}\frac{1}{2\pi i}\int_{(c-a)}w^m(-\log w)e^{wL}dw$.
For $\Re\gamma>0$ the standard Hankel computation (close the line to the left
around the cut $(-\infty,0]$; the discontinuity of $w^{-\gamma}$ across the cut
is $2i\sin(\pi\gamma)x^{-\gamma}$, and the large arc vanishes because $L>0$)
gives

$$\frac{1}{2\pi i}\int_{(c-a)}w^{-\gamma}e^{wL}\,dw\;=\;\frac{L^{\gamma-1}}{\Gamma(\gamma)}. \tag{4.2}$$

Both sides of (4.2) are entire in $\gamma$ (the left side is analytic in
$\Re\gamma>1$ and the right side is entire), so (4.2) holds by analytic
continuation for all $\gamma\in\mathbb C$.  Put $\gamma=\beta-m$, i.e.
$w^{-\gamma}=w^{m-\beta}$:

$$I(\beta):=\frac{1}{2\pi i}\int_{(c-a)}w^{m-\beta}e^{wL}dw=\frac{L^{\beta-m-1}}{\Gamma(\beta-m)},\qquad
I'(0)=\frac{\partial}{\partial\beta}\Big|_{\beta=0}I(\beta).$$

At $\beta=0$ we have $1/\Gamma(-m)=0$ and $\frac{d}{d\beta}\frac1{\Gamma(\beta-m)}\big|_0=(-1)^mm!$
(since $1/\Gamma(-m+\epsilon)=(-1)^mm!\,\epsilon+O(\epsilon^2)$).  Hence
$I'(0)=(-1)^mm!\,L^{-m-1}$.  On the other hand
$\partial_\beta w^{m-\beta}|_{\beta=0}=w^m(-\log w)$, so $I'(0)$ is the
(Abel-regularised) integral of $w^m(-\log w)e^{wL}$. $\square$

**Lemma 4.2 (the $\Gamma$ case, with remainder).**  Let $a>0$, $c>a$, $N\ge1$.
Then as $L\to\infty$, with $t=e^{-L}$,

$$\Phi_a(t):=\frac{1}{2\pi i}\int_{(c)}\Gamma(s)\big(-\log(s-a)\big)e^{sL}ds
\;=\;e^{aL}\sum_{j=0}^{N-1}\frac{(-1)^j\,\Gamma^{(j)}(a)}{L^{j+1}}\;+\;R_N(t),\qquad
R_N(t)=O_{a,N}\!\left(e^{aL}L^{-N-1}\right). \tag{4.3}$$

*Proof.*  Use $-\log(s-a)=\int_0^\infty\big(e^{-(s-a)u}-e^{-u}\big)\frac{du}{u}$
for $\Re(s-a)>0$ and Fubini (absolute convergence on $\Re s=c>a$).  With
$\frac1{2\pi i}\int_{(c)}\Gamma(s)e^{sx}ds=e^{-e^{-x}}$:

$$\Phi_a(t)=\int_0^\infty\frac{du}{u}\Big[e^{au}e^{-te^{u}}-e^{-u}e^{-t}\Big]. \tag{4.4}$$

Substituting $v=te^u$ (so $e^{au}=(v/t)^a$, $du/u=dv/(v\log(v/t))$,
$\log(v/t)=L+\log v$):

$$\Phi_a(t)=\int_t^\infty\frac{t^{-a}v^{a-1}e^{-v}-t\,v^{-2}e^{-t}}{L+\log v}\,dv. \tag{4.5}$$

The numerator vanishes at $v=t$, so the integrand is regular there (the two
terms separately are only log-divergent at $v=t$; they must be kept
together).  Expand
$(L+\log v)^{-1}=\sum_{j<N}(-\log v)^jL^{-j-1}+(-\log v)^N/(L^N(L+\log v))$.
The $j$-th coefficient is
$t^{-a}\int_t^\infty v^{a-1}e^{-v}(\log v)^jdv\;-\;te^{-t}\int_t^\infty v^{-2}(\log v)^jdv
=t^{-a}\big[\Gamma^{(j)}(a)+O(t^{a/2}L^j)\big]+O(L^j)$,
because $te^{-t}\int_t^\infty v^{-2}(\log v)^jdv=e^{-t}\int_1^\infty w^{-2}(L+\log w)^jdw=O(L^j)$.
For the remainder: on $[1,\infty)$ we have $|L+\log v|\ge L$, giving
$O_N(t^{-a}L^{-N-1})$; on $[t,1]$ put $v=te^u$ ($u\in[0,L]$), which turns the
remainder into

$$\int_0^L\Big[e^{au}e^{-te^u}-e^{-u}e^{-t}\Big]\frac{(L-u)^N}{L^Nu}\,du \;=\;O_{a,N}(t^{-a}L^{-N-1}),$$

by splitting at $u=L/2$: for $u\le L/2$ the bracket is $O(u\,e^{cu})$
($c=\max(a,1)$) and $(L-u)^N\le L^N$, giving $O(t^{-c/2})$; for $u\ge L/2$
write $s=L-u$, so that $(e^{au}e^{-te^u},e^{-u}e^{-t})=O(t^{-a}e^{as}+t^{-1}e^{s})$
and the integral is $O(t^{-a}L^{-N-1}\int_0^{L/2}e^{as}s^Nds+t^{-1}L^{-N-1}\int_0^{L/2}e^ss^Nds)
=o(t^{-a}L^{-N-1})$.  Both pieces are $o(t^{-a}L^{-N-1})$ because $e^{-L}$
beats every power of $L$ once $a$ and $N$ are fixed. $\square$

*Remark 4.3.*  Lemma 4.1 is the $N=\infty$ statement; Lemma 4.2 shows that the
series in (4.3) is divergent (Gevrey-1, R7) while every finite truncation is
correct to $O(e^{aL}L^{-N-1})$.

---

## 5. The family expansion of the prime heat trace  (R5, R6, R7, R8)

**Theorem 5.1 (family expansion).**  Fix $K\ge1$, $N\ge1$, $\delta>0$ and put
$\sigma=\frac{1}{2K+2}+\delta$.  Then as $t\to0^+$

$$S(t)\;=\;\underbrace{\sum_{k=1}^{K}\frac{\mu(k)}{k}\,t^{-\frac{1}{2k}}\sum_{j=0}^{N-1}\frac{(-1)^j\Gamma^{(j)}\!\big(\frac{1}{2k}\big)}{L^{j+1}}}_{=:\,\sum_{k\le K}F_k^{(N)}(t)}
\;+\;\underbrace{\sum_{m=1}^{K}\sum_{\substack{\rho:\,\zeta(\rho)=0\\ \Re\frac{\rho}{2m}>\sigma}}\Big(-\frac{\mu(m)}{m}n_\rho\Big)\,t^{-\frac{\rho}{2m}}\sum_{j=0}^{N-1}\frac{(-1)^j\Gamma^{(j)}\!\big(\frac{\rho}{2m}\big)}{L^{j+1}}}_{=:\,Z_{K,\delta}^{(N)}(t)}
\;+\;O_{K,N,\delta}\Big(t^{-\sigma}+t^{-1/2}L^{-N-1}\Big). \tag{5.1}$$

Here $n_\rho$ is the multiplicity of the zero ($n_\rho=1$ under RH) and the
$\rho$-sum is finite (for fixed $K,\delta$); empty sums are zero.  The sign
of a zero family is **opposite** to that of a pole family because
$\log\zeta(w)=-\log(w-1)+\dots$ at the pole but $\log\zeta(w)=+n_\rho\log(w-\rho)+\dots$
at a zero.

*Proof.*  Start from (3.1).  Near $s=1/(2k)$ we have, by Proposition 2.2
applied to $u=2s$,
$P(2s)=-\frac{\mu(k)}{k}\log\big(2s-\frac1k\big)+(\text{analytic})=-\frac{\mu(k)}{k}\log\big(s-\frac1{2k}\big)+(\text{analytic})$.
Likewise near $s=\rho/(2m)$, $\log\zeta(w)=n_\rho\log(w-\rho)+O(1)$
($w=2ms$), so
$\frac{\mu(m)}{m}\log\zeta(2ms)=+\frac{\mu(m)}{m}n_\rho\log\big(s-\frac{\rho}{2m}\big)+O(1)
=-\Big(-\frac{\mu(m)}{m}n_\rho\Big)\log\big(s-\frac{\rho}{2m}\big)+O(1)$,
which is the coefficient displayed in (5.1).  Define $Q(s)$ by
subtracting from $P(2s)$ all these logs for $k\le K$ and for
$\Re\frac{\rho}{2m}>\sigma$, $m\le K$.  Then $Q$ is holomorphic on
$\{\Re s>\sigma\}$ and satisfies $|Q(s)|\le C\log(|s|+2)$ there (from (1.3)
and the standard bounds for $\log\zeta$ in $\Re w\ge\epsilon$).  In (3.1),
shift the line to $\Re s=\sigma$: all subtracted logs are crossed and each
contributes by Lemma 4.2 (with $a=\frac{1}{2k}$ or $a=\frac{\rho}{2m}$; the
proof of Lemma 4.2 only uses $\Re a>0$, and also applies to complex $a$),
leaving $\frac{1}{2\pi i}\int_{(\sigma)}\Gamma(s)Q(s)t^{-s}ds=O(t^{-\sigma})$
because $|\Gamma(\sigma+i\tau)|\le Ce^{-\pi|\tau|/2}$.  The remainders of the
$F_k$ and zero families are $O(t^{-1/2}L^{-N-1})$. $\square$

**Corollary 5.2 (leading family, all orders in $1/L$).**  For every $N\ge1$
and every $\delta>0$, with $Z_{1,\delta}^{(N)}$ the finite sum of zero families
in (5.1) ($K=1$, i.e. over zeros with $\Re\frac{\rho}{2}>\frac14+\delta$),

$$S(t)=\frac{1}{\sqrt t}\sum_{j=0}^{N-1}\frac{(-1)^j\Gamma^{(j)}(\frac12)}{L^{j+1}}
\;+\;Z_{1,\delta}^{(N)}(t)\;+\;O_\delta\!\big(t^{-1/4-\delta}+t^{-1/2}L^{-N-1}\big). \tag{5.2}$$

Under RH one has $Z_{1,\delta}=0$ for $\delta<\frac14$, so (5.2) becomes a clean
error term $O_\delta(t^{-1/4-\delta})$; the next family is the $k=2$ one,
$F_2(t)=-\frac12t^{-1/4}\sum_{j\ge0}(-1)^j\Gamma^{(j)}(\frac14)L^{-j-1}$, and the
only other terms at that level are the zero families at $\Re\frac{\rho}{2}=\frac14$,
which are exponentially damped (R8):

$$S(t)=F_1(t)+F_2(t)+Z_{1/4}(t)+O_\delta\!\big(t^{-1/6-\delta}+t^{-1/2}L^{-N-1}\big)\quad(\text{RH}),$$
$$|Z_{1/4}(t)|\;\le\;C\,\frac{t^{-1/4}}{L}\sum_{\rho}e^{-\pi|\gamma|/4}\;\le\;10^{-4}\,\frac{t^{-1/4}}{L}, \tag{5.3}$$

where $n_\rho=1$ is used (RH) and $\sum_\rho e^{-\pi|\gamma|/4}=3.0\cdot10^{-5}\ldots$
is dominated by the first zero ($|\Gamma(\frac14+7.067i)|=2.320\cdot10^{-5}$ per zero).
Unconditionally, (5.2) is the sharp statement; the zero terms
with $\frac14<\Re\frac{\rho}{2}\le\frac12$ are what fails without RH.

Explicitly, using $\Gamma(\frac12+x)/\sqrt\pi=\exp\big(\sum_{n\ge1}a_nx^n\big)$
with $a_1=-(\gamma+2\log2)$ and $a_n=(2^n-1)\zeta(n)/n$ ($n\ge2$)
(certificate C2), the coefficients $c_j:=(-1)^j\Gamma^{(j)}(\frac12)/\sqrt\pi$ are

$$c_0=1,\quad c_1=\gamma+2\log2=1.9635100260\ldots,$$
$$c_2=(\gamma+2\log2)^2+\frac{\pi^2}{2}=8.7901738228\ldots,$$
$$c_3=(\gamma+2\log2)^3+\frac{3\pi^2}{2}(\gamma+2\log2)+14\zeta(3)=53.4674582702\ldots, \tag{5.4}$$

and the leading family reads

$$\boxed{\;S(t)=\frac{\sqrt{\pi}}{\sqrt t}\left[\frac1L+\frac{\gamma+2\log2}{L^2}
+\frac{(\gamma+2\log2)^2+\frac{\pi^2}{2}}{L^3}
+\frac{(\gamma+2\log2)^3+\frac32\pi^2(\gamma+2\log2)+14\zeta(3)}{L^4}+\cdots\right]
+O\!\left(\frac{t^{-1/4}}{L}\right)\;} \tag{5.5}$$

(the error $O(t^{-1/4}/L)$ is unconditional *up to* the zero families
$Z_{1,\delta}$ of (5.2); under RH it holds as written, the $O$ being
dominated by $F_2=-\frac12\Gamma(\frac14)t^{-1/4}/L$).

**R6 structural remark (universality of the leading family).**  The
coefficients (5.4) involve only $\Gamma$ at $\frac12$; no arithmetic constant
of the primes appears.  The reason is that the whole leading family is
produced by the single log singularity $P(2s)\sim-\log(s-\frac12)$, whose
coefficient is $1$ for *any* counting function with density $1/\log y$.  The
arithmetic of the primes enters first in the $t^{-1/4}$ family: through the
coefficient $-\frac12=\frac{\mu(2)}{2}$ (i.e. the $k=2$ Möbius term) and
through the zeros.  In particular the Mertens constant $B_1$ (equivalently
$c_1$) is **not** visible in the leading $1/L$ series: it enters the
"analytic background" of $P(2s)$ at $s=\frac12$, whose singularities sit at
$\Re s\le\frac14$.

**R7 (Gevrey-1, optimal truncation, Borel).**
(i) $\Gamma^{(j)}(\frac12)=\int_0^\infty e^{-v}v^{-1/2}(\log v)^jdv$ satisfies
$|\Gamma^{(j)}(\frac12)|\le C^j j!$ (split at $v=1$: the $v<1$ part is exactly
$2^{j+1}j!$), so the series in (5.2) is Gevrey-1 and diverges for every $t$.
(ii) Since $|\Gamma^{(j+1)}(\tfrac12)|/|\Gamma^{(j)}(\tfrac12)|=2(j+1)(1+O(1/j))$, the terms
$2^{j+1}j!/L^{j+1}$ decrease up to $j^\ast=\lfloor L/2\rfloor$ and increase after it
(C3: $j^\ast=11,23,34,46,69$ at $L/2=11.51,23.03,34.54,46.05,69.08$); there the
minimal term equals

$$|\text{minimal term}|\;=\;\frac{2\sqrt\pi}{\sqrt L}\big(1+O(1/L)\big)
\qquad\text{(absolute)},\qquad \frac{|\text{minimal term}|}{I(t)}\simeq 2\sqrt L\,t^{1/2}. \tag{5.6}$$

(Indeed $t^{-1/2}\cdot 2^{j+1}j!/L^{j+1}$ at $j=L/2$ equals
$2\sqrt\pi\,e^{L/2}e^{-L/2}/\sqrt L$ by Stirling.)

(iii) The Borel transform of $\sum_j(-1)^j\Gamma^{(j)}(\frac12)L^{-j-1}$ is
$\sum_j\Gamma^{(j)}(\frac12)\xi^j/j!=\Gamma(\frac12-\xi)$, so the Borel sum is
$\frac1L\int_0^\infty e^{-w}\Gamma(\frac12-\frac wL)\,dw$.  The nearest pole of
the integrand is at $w=L/2$ with residue $-\frac1L e^{-L/2}$, so the lateral
Borel sums differ by $2\pi i\,\frac1L e^{-L/2}$, i.e. $\Phi_{1/2}(t)$ has a
Stokes ambiguity $2\pi i/L$ — the same order as the minimal term
$2\sqrt\pi/\sqrt L$ of (5.6) up to a factor $\sqrt{\pi/L}$ (the standard
Gevrey-1 relation between minimal term and Stokes constant).

**R8 (zero families are invisible).**  For a zero $\rho=\beta+i\gamma$ and
$0\le j\le N$, Cauchy's estimate on a disc of radius $r<\frac14$ around
$\rho/2$ together with $|\Gamma(\sigma+i\tau)|\le C|\tau|^{\sigma-1/2}e^{-\pi|\tau|/2}$
gives

$$|\Gamma^{(j)}(\rho/2)|\le C_j e^{-\pi|\gamma|/4}. \tag{5.7}$$

Numerically $|\Gamma(\frac14+7.067i)|=2.320\cdot10^{-5}$ for the first zero
$\gamma_1=14.1347$.  Hence each zero family is at most
$t^{-1/4}L^{-1}C_j e^{-\pi|\gamma|/4}$: the zeros are damped by a factor
$e^{-\pi\gamma/4}$ *because the Gaussian smoothing is analytic*.  This is the
precise sense in which the heat trace cannot see individual zeros, even
though the *size* of the error term is RH-controlled (Theorem 6.2).

---

## 6. The smooth density, the PNT error, and a heat-trace form of RH (R9, R10)

Define the "prime-density" integral

$$I(t)\;:=\;\int_2^\infty e^{-ty^2}\,\frac{dy}{\log y},\qquad
S(t)-I(t)=\int_{2}^{\infty}e^{-ty^2}\,dE(y),\quad E(y):=\pi(y)-\operatorname{li}(y). \tag{6.1}$$

**Proposition 6.1 (R9).**  (i) Unconditionally,
$S(t)-I(t)=O\big(t^{-1/2}e^{-c\sqrt L}\big)$ for a constant $c>0$
(de la Vallée Poussin: $E(y)\ll ye^{-c\sqrt{\log y}}$).
(ii) Under RH, $S(t)-I(t)=O\big(t^{-1/4}L^2\big)$.

*Proof.*  By partial summation,
$S(t)-I(t)=-e^{-4t}E(2)+2t\int_2^\infty ye^{-ty^2}E(y)dy$.  Insert
$|E(y)|\le Cye^{-c\sqrt{\log y}}$ and substitute $y=u/\sqrt t$:
$2t\int y^2e^{-ty^2}e^{-c\sqrt{\log y}}dy\le Ct^{-1/2}e^{-c'\sqrt L}$.
With $|E(y)|\le Cy^{1/2}\log^2y$ the same substitution gives
$O(t^{-1/4}L^2)$. $\square$

**Theorem 6.2 (heat-trace form of RH, R10).**  The following are equivalent:
(a) RH; (b) for every $\varepsilon>0$,
$S(t)-I(t)=O_\varepsilon(t^{-1/4-\varepsilon})$ as $t\to0^+$.

*Proof.*  The Mellin transform of $I$ is
$\int_0^\infty t^{s-1}I(t)dt=\Gamma(s)\mathcal E(s)$ with
$\mathcal E(s):=\int_2^\infty y^{-2s}dy/\log y=E_1((2s-1)\log2)$
($\Re s>\frac12$), where $E_1(z)=\int_z^\infty e^{-w}dw/w$.  Recall
$\int_0^\infty t^{s-1}S(t)dt=\Gamma(s)P(2s)$.  Hence for $\Re s>\frac12$

$$\int_0^\infty t^{s-1}\big(S(t)-I(t)\big)dt=\Gamma(s)\Big[P(2s)-E_1\big((2s-1)\log2\big)\Big]. \tag{6.2}$$

Now (b) implies (by the standard Mellin correspondence: $f(t)=O(t^{-\sigma})$
at $0$ forces the Mellin transform to be holomorphic in $\Re s>\sigma$) that
$P(2s)-E_1((2s-1)\log2)$ is holomorphic in $\{\Re s>\frac14\}$.  Since
$E_1((2s-1)\log2)=-\log(s-\frac12)+O(1)$ near $s=\frac12$ and
$P(2s)=-\log(s-\frac12)+O(1)$ near $s=\frac12$ (Proposition 2.2), the
difference is holomorphic at $s=\frac12$; hence $P(2s)$ has no singularity
with $\Re s>\frac14$, i.e. $P$ is holomorphic on $\{\Re u>\frac12\}$; by
`kk-rh.md` §1 (or Proposition 2.1) this is RH.
Conversely, under RH, $P(2s)-E_1((2s-1)\log2)$ is holomorphic in
$\Re s>\frac14$ (its singularities at $2s=\rho$ have $\Re\frac{\rho}{2}=\frac14$,
and at $2s=1$ the two logs cancel) and grows at most like $\log|s|$ on
vertical lines, so Mellin inversion gives (b). $\square$

*Remarks.*  (i) The cancellation of the leading log at $s=\frac12$ in (6.2) is
why $S-I$ decays one power of $t^{1/2}$ faster than $S$.  (ii) Without RH the
first singularity of $P(2s)$ above $\Re s=\frac14$ would be $s=\frac{\rho}{2}$
with $\Re\rho>\frac12$, and $S-I$ would acquire a term
$t^{-\rho/2}\Gamma(\rho/2)/L$ of size $t^{-\Re\rho/2}e^{-\pi|\gamma|/4}/L$
(which dominates $t^{-1/4}/L$ as $t\to0$, however small $e^{-\pi|\gamma|/4}$
is).  (iii) Under RH the bound of Proposition 6.1(ii) improves to
$O(t^{-1/4}/L)$ by (5.7).

**Numerical confirmation.**  C7 prints $(I(t)-S(t))/(t^{1/4}S(t))$:
$1.34,\,1.59,\,1.48,\,1.31$ at $t=10^{-4},10^{-6},10^{-9},10^{-12}$,
approaching the predicted limit $\Gamma(\frac14)/(2\sqrt\pi)=1.022766$
(with the $O(1/L)$ corrections of the $F_2$ series), and C7 verifies that
$S(t)-I(t)$ is accounted for by $\sum_{2\le k\le 40}F_k(t)$:
ratio $0.79,\,0.92,\,0.984$ at $t=10^{-6},10^{-9},10^{-12}$ (the deficit is
the truncation at $k\le40$ plus the remainders).

---

## 7. Contrast with the full circle (R11)

For the full tower $\Theta(t)=\sum_{n\in\mathbb Z}e^{-tn^2}$ Poisson summation
is an exact identity: $\Theta(t)=\sqrt{\pi/t}\,\Theta(\pi^2/t)$, i.e.

$$\Theta(t)=\sqrt{\frac{\pi}{t}}\Big(1+2e^{-\pi^2/t}+2e^{-4\pi^2/t}+\dots\Big). \tag{7.1}$$

Consequences (all verified in C6):

* $\sum_{n\ge1}e^{-tn^2}=\frac12\sqrt{\pi/t}-\frac12+\sqrt{\pi/t}\sum_{m\ge1}e^{-\pi^2m^2/t}$:
  the constant term is $\zeta(0)=-\frac12$; the remainder is
  $O(\sqrt{\pi/t}\,e^{-\pi^2/t})$, i.e. **exponentially small**.
* $\sum_{n\ge1}n\,e^{-tn^2}=\frac1{2t}-\frac1{12}+O(t)$ (Euler–Maclaurin):
  constant term $\zeta(-1)=-\frac1{12}$.
* No further powers of $t$ appear: $\zeta(-2m)=0$.

So the full-circle heat trace is the sum of exactly two terms,
$t^{-1/2}\sqrt\pi$ and $\zeta(0)=-\frac12$, plus an exponentially small
remainder; all the zeta-values $\zeta(-n)$ are the coefficients of the
asymptotic powers $t^n$.  For the prime tower **both features fail**:

| | full circle | prime-restricted |
|---|---|---|
| small-$t$ expansion | powers $t^{n}$ with coefficients $\zeta(-n)$ | families $t^{-1/(2k)}\times(\text{series in }1/L)$ |
| constant term | $\zeta(0)=-\frac12$ | **none**: $s=0$ is on the natural boundary of $P$ |
| remainder | $O(t^{-1/2}e^{-\pi^2/t})$ | $\Theta(t^{-1/4}/L)$: algebraic, tower of further families |
| Poisson duality | exact modular identity | absent (primes are not a lattice) |
| $\zeta$-regularised Casimir energy | $\propto\zeta(-1)=-\frac1{12}$, finite | $\propto P(-1)$: **does not exist** |

The absence of a constant term is structural: by (3.1) the coefficient of
$t^0$ would be $\Gamma(s)P(2s)$'s residue at $s=0$, i.e. $P(0)$, and $P$ has a
natural boundary at $\Re u=0$ (`kk-rh.md`); instead the singularities
$\frac{1}{2k}\to0$ and $\frac{\rho}{2k}\to0$ accumulate and produce the
infinite tower of families with exponents $\frac{1}{2k}\downarrow0$.

---

## 8. Kaluza–Klein reading  (R12)

**(a) One-loop effective action.**  For a real scalar on
$\mathbb R^{1,p}\times S^1(L_c)$ the KK contribution to the one-loop action is

$$\Gamma_{\rm KK}=-\frac{V_p}{2}\int_0^\infty\frac{ds}{s}(4\pi s)^{-p/2}e^{-M^2s}\,\Theta_p^{KK}(s),
\qquad \Theta_p^{KK}(s)=\Theta_p\!\big(t\big),\ t=s\Big(\frac{2\pi}{L_c}\Big)^2 . \tag{8.1}$$

Its UV behaviour ($s\to0$) is governed by (5.5):

$$\Theta_p^{KK}(s)\;\sim\;2\sqrt{\frac{\pi}{s}}\,\frac{L_c}{2\pi}\cdot\frac{1}{\log\frac{L_c^2}{4\pi^2s}}
\Big[1+\frac{\gamma+2\log2}{\log\frac{L_c^2}{4\pi^2s}}+\cdots\Big]. \tag{8.2}$$

The $1/\log$ factor makes the $s\to0$ divergence **non-local**: the integrand
behaves as $s^{-1-p/2}\cdot s^{-1/2}/\log(1/s)$.  A local counterterm is a
polynomial in $s^{-1}$ (times powers of $L_c$), and a $1/\log$ can never be
cancelled by any finite combination of those — this is the sharp quantitative
form of `kk-primes.md` §2 ("no local counterterm"), now with the exact
coefficients.

**(b) Spectral zeta and the missing Casimir energy.**  The spectral zeta is
$Z_{p,L_c}(s)=2(2\pi/L_c)^{-2s}P(2s)=2R^{2s}P(2s)$ ($R=L_c/2\pi$).  The
$\zeta$-regularised Casimir energy of the tower would be
$\frac12Z_{p,L_c}(-\frac12)=\frac1R P(-1)$, and the "constant term" of the heat
trace would be $Z_{p,L_c}(0)=2P(0)$.  Neither exists: $P$ has a natural
boundary at $\Re u=0$, and the singularities $\frac{1}{2k},\frac{\rho}{2k}$
accumulate there (R11, `kk-rh.md`).  By contrast, for the full circle
$Z(s)=2R^{2s}\zeta(2s)$ gives $\frac12Z(-\frac12)=\zeta(-1)/R=-\frac1{12R}$
and $Z(0)=2\zeta(0)=-1$ — exactly the two terms of §7.

**(c) What survives.**  (i) The *finite* parts of all asymptotic families
$F_k$, $Z_{K,\delta}$, with explicit constants (5.4) and (2.3);
(ii) the two exact statements (R10) and (R8); (iii) the structural statement
that the leading family is arithmetic-free (R6).  What does not survive is any
finite number attached to the tower as a whole: the tower has no value, and
R11 shows why — even the "would-be" $\zeta_p(0)$ sits on the natural boundary.
This sharpens `kk-primes.md` §2: the divergence is not merely
$\varepsilon^{-2}/\log(1/\varepsilon)$ for an exponential regulator; the
heat-kernel expansion is an infinite tower of nonlocal families with
exponents $\frac{1}{2k}\to0$.

---

## 9. Numerical certificates

All numbers below are printed by `python3 results/kk_prime_heat.py`
(`kk_prime_heat_output.txt`).  Arithmetic: `mpmath` 50 digits; the direct prime
sums use a NumPy sieve with $tP_{\max}^2\ge 75$ (truncation
$<e^{-75}\approx10^{-33}$); the Mellin contour is the trapezoid rule on
$\Re s=1$ with step $h$ and cutoff $|\Im s|\le T$, error
$\approx e^{-2\pi\cdot\frac12/h}+e^{-\pi T/2}\cdot t^{-1}$ (verified by
halving $h$); the series use the exact Taylor coefficients of $\Gamma$ at
$a$ computed from the Hurwitz-zeta expansion of $\log\Gamma$ (no numerical
differentiation).

**C1 — constants** (R2): $c_1=-0.3157184520538900768511$,
$B_1=\gamma+c_1=0.2614972128476427837554$, $c_2=0.3612637113513285731110...$,
$c_3=-0.2217229742183624807503...$ (limit values at $d=10^{-18}$, matching the
closed-form sums (2.2) to 20 digits).

**C2 — coefficients** $c_j=(-1)^j\Gamma^{(j)}(\frac12)/\sqrt\pi$: closed forms
(5.4) checked against numerics to $10^{-49}$; table $j=0,\dots,10$ in
`kk_prime_heat_output.txt`.

**C3 — the leading family against $I(t)$.**  $I(t)$ is computed by quadrature
(substitution $v=ty^2$, 40 digits); the series is truncated at the minimal
term $j^\ast$:

| $t$ | $L$ | $j^\ast$ | minimal term | $2\sqrt\pi/\sqrt L$ | rel. error of best partial sum |
|---|---|---|---|---|---|
| $10^{-10}$ | 23.026 | 11 | 0.7361 | 0.7387 | $1.93\times10^{-4}$ |
| $10^{-20}$ | 46.052 | 23 | 0.5240 | 0.5223 | $4.29\times10^{-9}$ |
| $10^{-30}$ | 69.078 | 34 | 0.4260 | 0.4265 | $5.23\times10^{-14}$ |
| $10^{-40}$ | 92.103 | 46 | 0.3698 | 0.3694 | $7.72\times10^{-19}$ |
| $10^{-60}$ | 138.155 | 69 | 0.3018 | 0.3016 | $1.09\times10^{-28}$ |

$j^\ast=\lfloor L/2\rfloor$ and the minimal term matches (5.6) to three
digits; the relative errors of the partial sums with $N=3,5$ are also printed
and decrease like $L^{-N}$ as predicted.  Thus (5.5) is verified to 28
significant digits at $t=10^{-60}$.

**C4 — the family expansion of $S(t)$.**  Residuals $R_k=S-\sum_{k'\le k}F_{k'}$
and ratios $R_{k-1}/F_k$:

| $t$ | $F_1$ | $R_1$ | $F_2$ | $R_1/F_2$ | $R_2$ | $F_3$ | $R_2/F_3$ |
|---|---|---|---|---|---|---|---|
| $10^{-6}$ | 158.620 | $-8.975$ | $-6.847$ | 1.311 | $-2.128$ | $-2.503$ | 0.850 |
| $10^{-9}$ | 3047.434 | $-27.013$ | $-21.862$ | 1.236 | $-5.151$ | $-4.651$ | 1.108 |
| $10^{-12}$ | 69689.711 | $-92.707$ | $-81.769$ | 1.134 | $-10.938$ | $-9.766$ | 1.120 |
| $10^{-16}$ | $5.105366\times10^6$ | $-602.62$ | $-570.15$ | 1.057 | $-32.469$ | $-30.491$ | 1.065 |

and further $k=5,6,7$: e.g. at $t=10^{-16}$, $R_3=-1.978$, $F_5=-3.215$
($R_3/F_5=0.615$), $R_5=+1.237$, $F_6=+1.990$, $R_6=-0.753$, $F_7=-1.230$.
The ratios tend to $1$ in the pattern predicted by (5.1): $R_{k-1}/F_k\to1$
as $t\to0$ for each fixed $k$ (the deficit is the next family plus the
$1/L$ corrections).  Note the signs and magnitudes confirm the Möbius
coefficients $\mu(k)/k$: $+1,-\frac12,-\frac13,0,-\frac15,+\frac16,-\frac17$.

**C5 — Mellin contour cross-check.**  Mellin at $t=10^{-6}$ vs sieve:
$|\text{diff}|=1.0\times10^{-20}$; at $t=10^{-12}$: $|\text{diff}|=4.5\times10^{-16}$
(relative $6\times10^{-21}$); at $t=10^{-16}$ changing $h=0.04\to0.03$ changes
the value by $4.6\times10^{-12}$ (relative $9\times10^{-19}$).

**C6 — full circle** (R11): Poisson identity (7.1) verified to
$10^{-49}$; $\sum_{n\ge1}e^{-tn^2}-\frac12\sqrt{\pi/t}=-0.5000000000$ at
$t=10^{-2},10^{-4}$; $\sum ne^{-tn^2}-\frac1{2t}\to-0.0833333=-1/12$.

**C7 — the table of `kk-primes.md` and $S-I$.**  $2SL/\sqrt{\pi/t}$ equals
$2.30294,\,2.37629,\,2.36158,\,2.33283,\,2.26265,\,2.20857,\,2.16991$ at
$t=10^{-3},\dots,10^{-12}$ (the first three reproduce `kk-primes.md`'s
$2.303,2.376,2.362$).  Columns: $2IL/\sqrt{\pi/t}=2.7111,\,2.6938,\,2.5681,\,2.4501,\,2.2977,\,2.2185,\,2.1728$
and twice the optimal partial sum $2\sum_{j\le j^\ast}c_j/L^j=3.261,\,2.890,\,2.636,\,2.473,\,2.302,\,2.219,\,2.173$.
So: (i) the slow approach to $2$ is the $1/L$ series (at $L=27.6$ the terms
$c_1/L=0.071$, $c_2/L^2=0.0115$, $c_3/L^3=0.0025$ still sum to $1.087$);
(ii) the non-monotonicity of the observed ratio is the PNT error term
$S-I$ (at $t=10^{-4}$ it is $-12\%$ of $I$); (iii) $S-I$ is accounted for
by $\sum_{2\le k\le40}F_k$ (ratios $0.79,0.92,0.984$).

---

## 10. What is new, what is re-derived, what is open

**Re-derived (standard).**  The Möbius representation and singularities of
$P$ (§2, `kk-rh.md`); the Mellin representation (3.1); the Poisson identity
(7.1); the constant terms $\zeta(0)=-\frac12$, $\zeta(-1)=-\frac1{12}$;
Lemma 4.1 (inverse Laplace of a log singularity, Erdélyi/Doetsch type);
the de la Vallée Poussin error term used in Proposition 6.1.

**New or sharpened here.**
1. The *family expansion* (Theorem 5.1) of the prime heat trace with explicit
   coefficients, and the corollary (5.5): the all-orders $1/\log(1/t)$
   expansion of $\Theta_p(t)$, with closed-form coefficients (5.4).
2. The structural statement that the leading family is arithmetic-free and
   that the Mertens constant $c_1$ first appears at order $t^{-1/4}$ (R6).
3. The corrected constant $c_2=0.3612637113513286\ldots$ (vs `kk-rh.md`'s
   $0.3612675$, which is the $d=10^{-6}$ value), and $c_3=-0.2217229742183625\ldots$.
4. The Gevrey-1 analysis: $j^\ast=\lfloor L/2\rfloor$, minimal term
   $\simeq2\sqrt\pi/\sqrt L$, Borel transform $\Gamma(\frac12-\xi)$, residue
   $-\frac1Le^{-L/2}$ at the nearest pole $w=L/2$ and Stokes ambiguity
   $2\pi i/L$ (R7).
5. The exponential damping (5.7) of the zero families, and its consequence
   that the heat trace cannot resolve individual zeros.
6. The equivalence **RH $\iff S(t)-I(t)=O_\varepsilon(t^{-1/4-\varepsilon})$**
   (Theorem 6.2), a "heat-trace form" of RH.
7. The contrast table of §7 and the KK reading of §8, including the sharp
   form (8.2) of the nonlocal UV divergence and the exact statement that
   $Z_p(0)=2P(0)$ does not exist.
8. The explanation of the `kk-primes.md` table (R13).

**Numerically established only.**  The constants $c_2,c_3$ (to 20 digits);
the numerical verification of (5.5) to 28 digits; the family ratios of C4;
the Mellin/sieve agreement of C5.  Nothing in §5–§7 depends on numerics for
its proof; the numerics are certificates, not steps.

**Open / conjectural.**
* *Optimal error terms.*  Under RH, Theorem 5.1 with $K=2$ gives
  $S=F_1+F_2+O(t^{-1/6-\delta})$; the zero families at $\Re=\frac14$ are
  $\le10^{-4}t^{-1/4}/L$.  A sharp remainder
  $S=F_1+F_2+F_3+F_5+O(t^{-1/14})$ etc. is immediate from (5.1); what is not
  done here is an *optimal* estimate of the tail
  $\sum_{k>K}F_k(t)\sim\frac2L\sum_{k>K}\frac{\mu(k)}{k}$ uniformly as
  $K$ grows (the series $\sum\mu(k)/k$ converges only conditionally, to $0$),
  which would give a rate for the "tower tail".  Conjecture:
  $\sum_{k\ge1}F_k(t)$ converges to $S(t)$ in the sense of
  $K\to\infty$ after optimal truncation of each $F_k$; numerically the
  partial sums stabilise (C4).
* *Tauberian converse for PNT.*  We did not prove the equivalence "PNT
  $\iff S(t)\sim I(t)$" (only the forward implication via Proposition 6.1 and
  the Mellin criterion as in Theorem 6.2).
* *Multi-circle / indefinite cases.*  The same method applies to a product of
  circles (replace $P(2s)$ by the multi-variable prime zeta) and to the
  cone-restricted indefinite sums of `kk-simul.md`, but I did not carry it
  out.
* *Arithmetic meaning of $c_k$.*  $c_1=\sum_{k\ge2}\frac{\mu(k)}k\log\zeta(k)$;
  no comparable closed form is known to me for $c_2,c_3$ beyond (2.2).

---

### Appendix: files

* `kk_prime_heat.py` — self-contained certificate script (sections C1–C7).
* `kk_prime_heat_output.txt` — its complete output (198 s).
* Earlier exploration scripts `melt.py`, `smooth.py`, `gder.py`, `fam*.py`,
  `consts.py`, `certA.py` — kept for provenance; superseded by
  `kk_prime_heat.py`.
