# All-order large-radius asymptotics of Bessel-tempered and untempered fractional heat kernels, with explicit third-order terms

**Member:** `m1` (swarm `smy550zgn`), direction `d3`, target **PDE5** (higher-order large-radius terms for the Bessel-tempered/untempered kernels of archive Part VI and follow-up `smy53rnyl/m6`).

**Files of this directory:** `report.md` (this file), `sources.md`, `verify.py`, `verify_output.txt`.

**Status.** Complete, self-contained proofs of Theorems 1–3 and Corollary 3.1 below for all $d\ge 1$, $0<s<1$, $t>0$ and $\lambda>0$ (tempered) or $\lambda=0$ (untempered).  The archived leading and second-order results are recovered as the first terms and are not claimed as new.  All new coefficients are explicit in Gamma functions and finite products; the deterministic script `verify.py` produces `verify_output.txt`, ending in `ALL CHECKS PASSED`.  No claim of literature priority is made.

---

## 0. Setting and statements of the results

Let $d\ge1$, $0<s<1$, $\lambda\ge0$, $t>0$.  With the Fourier convention $\widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx$, the Bessel-tempered operator is
$$
L_{\lambda,s}=(\lambda^2-\Delta)^s-\lambda^{2s},
\qquad
\widehat{L_{\lambda,s}u}(\xi)
 =\bigl[(\lambda^2+|\xi|^2)^s-\lambda^{2s}\bigr]\hat u(\xi),
$$
and $p_{\lambda,t}=p_{\lambda,s,t}$ is its fundamental solution,
$$
\widehat{p_{\lambda,t}}(\xi)
 =\exp\!\bigl(-t\bigl[(\lambda^2+|\xi|^2)^s-\lambda^{2s}\bigr]\bigr).
$$
It is radial and smooth; we write $p_{\lambda,t}(r)$, $r=|x|$.  In the untempered case $\lambda=0$ this is the usual fractional heat kernel $\widehat{p_{0,t}}(\xi)=e^{-t|\xi|^{2s}}$.

Let $q_t$ be the one-sided $s$-stable subordinator density of the archived setting, $\int_0^\infty e^{-au}q_t(u)\,du=e^{-ta^s}$.  We use the archived subordination representation
$$
p_{\lambda,t}(r)
 =e^{t\lambda^{2s}}\int_0^\infty (4\pi u)^{-d/2}
   e^{-\frac{r^2}{4u}-\lambda^2u}q_t(u)\,du
 \qquad(\lambda\ge0),
\tag{0.1}
$$
and Pollard's coefficients
$$
c_k:=(-1)^{k+1}\frac{\Gamma(ks+1)\sin(\pi ks)}{\pi\,k!}\,t^k
 =\frac{(-1)^k t^k}{k!\,\Gamma(-ks)}
 \qquad(k\ge1),
\tag{0.2}
$$
where $1/\Gamma$ is the entire reciprocal Gamma function (so $c_k=0$ whenever $ks\in\mathbb Z_{\ge1}$).  In particular
$$
c_1=\frac{s\,t}{\Gamma(1-s)}.
\tag{0.3}
$$
Put
$$
\nu_k:=\frac d2+ks
\tag{0.4}
$$
and define the entire functions of the integer $n\ge0$ (empty products equal $1$)
$$
a_n(\nu):=\frac1{8^n n!}\prod_{j=1}^{n}\bigl(4\nu^2-(2j-1)^2\bigr),
\qquad a_0(\nu)=1.
\tag{0.5}
$$
Thus
$$
a_1(\nu)=\frac{4\nu^2-1}{8},\qquad
a_2(\nu)=\frac{(4\nu^2-1)(4\nu^2-9)}{128},\qquad
a_3(\nu)=\frac{(4\nu^2-1)(4\nu^2-9)(4\nu^2-25)}{3072}.
\tag{0.6}
$$
For $\lambda>0$ define
$$
b_k:=b_k(s,\lambda,t)
 :=\frac{c_k}{c_1}(2\lambda)^{(k-1)s}
 =\frac{(-1)^{k+1}\Gamma(1-s)\,(2\lambda)^{(k-1)s}\,t^{k-1}}
        {(k-1)!\,\Gamma(1-ks)}
 \qquad(k\ge1),
\tag{0.7}
$$
again with the entire reciprocal Gamma; $b_1=1$, and $b_k=0$ whenever $ks\in\mathbb Z_{\ge1}$.  Set
$$
C_{d,s}(\lambda,t):=
\frac{s\,t}{\Gamma(1-s)}\,
2^{\,s+(1-d)/2}\pi^{(1-d)/2}\lambda^{\,s+(d-1)/2}e^{t\lambda^{2s}}
\qquad(\lambda>0),
\tag{0.8}
$$
and
$$
C^{0}_{d,s}(t):=
\frac{s\,t}{\Gamma(1-s)}\,
2^{2s}\pi^{-d/2}\Gamma\!\left(\frac d2+s\right)
\qquad(\lambda=0).
\tag{0.9}
$$
These are exactly the archived leading coefficients.

### Theorem 1 (tempered all-order expansion)

Fix $d\ge1$, $0<s<1$, $\lambda>0$, $t>0$ and any real $M>0$.  Then as $r\to\infty$,
$$
\frac{p_{\lambda,t}(r)}
 {C_{d,s}(\lambda,t)\,e^{-\lambda r}r^{-\frac{d+1}{2}-s}}
=
\sum_{\substack{k\ge1,\ n\ge0\\ (k-1)s+n<M}}
b_k\,a_n(\nu_k)\,(\lambda r)^{-n}\,r^{-(k-1)s}
+O_{d,s,t,\lambda,M}\!\left(r^{-M}\right).
\tag{1.1}
$$
The sum is finite.  In particular, $M$ may be chosen arbitrarily large, so (1.1) determines every term of the asymptotic power-log-free expansion in the weights $(k-1)s+n$.

### Theorem 2 (all-order at $s=\frac12$ and the explicit third term)

Let $s=\frac12$.  Then $b_k=0$ for even $k$, and for every $j\ge0$
$$
b_{2j+1}=\frac{(-1)^j}{j!}\Bigl(\frac{\lambda t^2}{2}\Bigr)^j.
\tag{2.1}
$$
Consequently, for every integer $N\ge1$,
$$
p_{\lambda,t}(r)
=C_{d,\frac12}(\lambda,t)e^{-\lambda r}r^{-\frac{d+2}{2}}
 \left[\sum_{n=0}^{N-1}E_n r^{-n}+O_{d,\lambda,t,N}(r^{-N})\right],
\tag{2.2}
$$
where $E_0=1$ and, for $n\ge1$,
$$
E_n=\sum_{j=0}^{n}
 \frac{(-1)^j}{j!}\Bigl(\frac{\lambda t^2}{2}\Bigr)^j
 \lambda^{-(n-j)}\,
 a_{n-j}\!\left(\frac{d+2j+1}{2}\right).
\tag{2.3}
$$
The first coefficients are
$$
E_1=\frac{d(d+2)}{8\lambda}-\frac{\lambda t^2}{2},
\tag{2.4}
$$
$$
E_2=
\frac{d(d+2)(d+4)(d-2)}{128\lambda^2}
-\frac{(d+2)(d+4)t^2}{16}
+\frac{\lambda^2t^4}{8},
\tag{2.5}
$$
and
$$
E_3=
\frac{d(d-4)(d-2)(d+2)(d+4)(d+6)}{3072\lambda^3}
-\frac{d(d+2)(d+4)(d+6)t^2}{256\lambda}
+\frac{(d+4)(d+6)\lambda t^4}{64}
-\frac{\lambda^3t^6}{48}.
\tag{2.6}
$$
Formula (2.4) is the archived coefficient of `smy53rnyl/m6`; (2.5)–(2.6) and the all-order law (2.3) are new.

### Theorem 3 (untempered all-order expansion)

Fix $d\ge1$, $0<s<1$, $t>0$ and an integer $K\ge1$.  Then as $r\to\infty$,
$$
p_{0,t}(r)
=C^{0}_{d,s}(t)\,r^{-d-2s}
\left[
 \sum_{k=1}^{K}\beta_k^0\,r^{-2(k-1)s}
 +O_{d,s,t,K}\!\left(r^{-2Ks}\right)
\right],
\tag{3.1}
$$
where $\beta_1^0=1$ and, for $k\ge2$,
$$
\beta_k^0
=\frac{(-1)^{k+1}\Gamma(1-s)\,2^{2(k-1)s}\,t^{k-1}}
       {(k-1)!\,\Gamma(1-ks)}
 \,\frac{\Gamma\!\left(\frac d2+ks\right)}
       {\Gamma\!\left(\frac d2+s\right)}.
\tag{3.2}
$$
In particular, taking $K=3$ gives the fully explicit formula through the $k=3$ term for every $s\in(0,1)$ (a coefficient vanishes when its reciprocal Gamma factor vanishes; e.g. $\beta_2^0=0$ at $s=\frac12$, $\beta_3^0=0$ at $s=\frac13,\frac23$); at $s=\frac12$ the sharper resonant statement is Corollary 3.1 below.

### Corollary 3.1 (untempered $s=\frac12$: all orders and third term)

For $s=\frac12$, $\beta^0_{2j}=0$ and, for every $j\ge0$,
$$
\beta^0_{2j+1}
=\frac{(-1)^j t^{2j}}{j!}\,
 \frac{\Gamma\!\left(\frac{d+1}{2}+j\right)}
      {\Gamma\!\left(\frac{d+1}{2}\right)} .
\tag{3.3}
$$
In particular,
$$
p_{0,t}(r)
=C^{0}_{d,\frac12}(t)\,r^{-d-1}
\left[
1-\frac{(d+1)t^2}{2}\,r^{-2}
 +\frac{(d+1)(d+3)t^4}{8}\,r^{-4}
 +O(r^{-6})
\right].
\tag{3.4}
$$

**Remarks.**  (i) Theorem 1 contains all higher-order terms of the open point in `smy53rnyl/m6`; Theorem 2 displays the third-order coefficient explicitly, and Corollary 3.1 does the same in the untempered resonant case.  (ii) Coefficients vanish exactly at the resonances $ks\in\mathbb Z_{\ge1}$ because $c_k=0$; this includes the archived $k=2$ resonance at $s=\frac12$ and the new resonances at $s=\frac13,\frac23$ visible in (3.1).  (iii) The $O$-constants depend on the fixed parameters $d,s,t,\lambda$ (and $M$ or $K$), but are not claimed uniform as any of these parameters varies.

---

## 1. Inputs

### 1.1 Archived inputs (used, not re-proved as new results)

From `results/fractional_pde_findings_iv/swarm_smy53rnyl_m6/report.md` (and its cited archive Part VI):

* **[A1]** The subordination formula (0.1), positivity/smoothness of $p_{\lambda,t}$ and its integral normalization.
* **[A2]** Pollard's series $q_t(u)=\sum_{k\ge1}c_k u^{-1-ks}$ with absolute convergence at fixed $t$ and the bound $0\le q_t(u)\le C_t(1+u)^{-1-s}$.
* **[A3]** The leading coefficients (0.8)–(0.9) and the archived first/second-order asymptotics.  These are recovered by Theorems 1–3 as the terms of weights $<1$ (and the resonant terms of weight $1$); no archived main theorem is re-proved here.

From `results/fractional_pde_findings_iii/swarm_smy52eqrp_m4/report.md` (**consistency check only**, in §4):

* **[A4]** The exact formulas for $d\ge1$, $s=\frac12$:
  $$
  p_{\lambda,t}(x)=e^{\lambda t}\frac{t}{\sqrt\pi(4\pi)^{d/2}}
   \left(\frac{2\lambda}{R}\right)^{\nu}K_\nu(\lambda R),
  \quad R=\sqrt{t^2+r^2},\quad \nu=\frac{d+1}{2},
  \tag{1.1a}
  $$
  and
  $$
  p_{0,t}(x)=\frac{\Gamma(\nu)}{\pi^{(d+1)/2}}\frac{t}{(t^2+r^2)^\nu}.
  \tag{1.1b}
  $$

### 1.2 Classical facts

* Gamma shift and reflection identities $\Gamma(z+1)=z\Gamma(z)$, $\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)$, and consequently the Taylor identity
  $\Gamma(\frac12-j)=(-4)^j j!\sqrt\pi/(2j)!$ for integers $j\ge0$.
* The modified Bessel integral representation for real index $\nu$ and $z>0$,
  $$
  K_\nu(z)=\int_0^\infty e^{-z\cosh v}\cosh(\nu v)\,dv .
  \tag{1.2}
  $$
  The complete large-$z$ expansion used below is **proved** in Lemma 2.3 from (1.2), not assumed.
* Standard Taylor's theorem with Lagrange remainder and elementary Laplace-integral bounds.

---

## 2. Auxiliary lemmas

### Lemma 2.1 (Pollard truncation and kernel decomposition)

Fix $0<s<1$, $t>0$, $\lambda\ge0$ and an integer $L\ge1$.  Then, as $r\to\infty$,
$$
p_{\lambda,t}(r)
=e^{t\lambda^{2s}}
 \left[
   \sum_{k=1}^{L}c_k\,J_{ks,d}(\lambda,r)
   +O_{d,s,t,L}\!\left(J_{(L+1)s,d}(\lambda,r)\right)
 \right],
\tag{2.7}
$$
where, for $\beta>0$,
$$
J_{\beta,d}(\lambda,r):=
\int_0^\infty (4\pi u)^{-d/2}u^{-1-\beta}
 e^{-\frac{r^2}{4u}-\lambda^2u}\,du .
\tag{2.8}
$$
The function $J_{\beta,d}(\lambda,r)$ is strictly positive; the $O$-term in (2.7) bounds an absolute value.

**Proof.**  For $u\ge1$, write $q_t(u)=\sum_{k=1}^L c_ku^{-1-ks}+R_L(u)$.  Since the Pollard series converges absolutely at the fixed positive value $t$, the same splitting as in `smy53rnyl/m6`, Lemma 2.1, gives
$$
|R_L(u)|\le C_{L,s,t}\,u^{-1-(L+1)s}\qquad(u\ge1).
\tag{2.9}
$$
Multiplying by $(4\pi u)^{-d/2}e^{-r^2/(4u)-\lambda^2u}\ge0$ and integrating over $u\ge1$ gives, in absolute value, at most $C_{L,s,t}J_{(L+1)s,d}(\lambda,r)$.

On $0<u\le1$ we use $q_t(u)\le C_t$ from **[A2]** and $|u^{-1-ks}|\le u^{-1-Ls}$ for $1\le k\le L$.  For any fixed $a>0$ and $\lambda\ge0$,
$$
\int_0^1 u^{-a}e^{-\frac{r^2}{4u}-\lambda^2u}\,du
 \le\int_0^1u^{-a}e^{-\frac{r^2}{4u}}\,du
 =O_a\!\left(e^{-r^2/8}r^{M_a}\right)
 \qquad(r\to\infty),
\tag{2.10}
$$
after the substitution $v=r^2/(8u)$.  The same estimate controls the difference between the integral over $(0,1)$ and the full monomial integral (2.8) over $(0,\infty)$.  By the bounds for $J_{\beta,d}$ proved in Lemma 2.2 below (for $\lambda>0$ it has at worst an $e^{-\lambda r}$ factor; for $\lambda=0$ it is a negative power of $r$), all $0<u\le1$ contributions are $O(e^{-r^2/8}r^{M})$, which is absorbed into $O(J_{(L+1)s,d}(\lambda,r))$.  This proves (2.7). $\square$

### Lemma 2.2 (exact monomial integrals)

Let $d\ge1$, $\beta>0$, $\nu=\frac d2+\beta$.

1. For $\lambda>0$ and $r>0$,
   $$
   J_{\beta,d}(\lambda,r)
   =2(4\pi)^{-d/2}\left(\frac{2\lambda}{r}\right)^{\nu}K_\nu(\lambda r).
   \tag{2.11}
   $$
2. For $\lambda=0$ and $r>0$,
   $$
   J_{\beta,d}(0,r)=2^{2\beta}\pi^{-d/2}
   \Gamma\!\left(\frac d2+\beta\right)r^{-d-2\beta}.
   \tag{2.12}
   $$

**Proof.**  For $\lambda>0$ substitute $y=\lambda^2u$ in (2.8).  Since $\nu=d/2+\beta$,
$$
J_{\beta,d}(\lambda,r)
=(4\pi)^{-d/2}\lambda^{2\nu}
 \int_0^\infty y^{-\nu-1}e^{-y-\frac{(\lambda r)^2}{4y}}\,dy.
$$
The classical Bessel representation
$K_\nu(z)=\frac12(z/2)^\nu\int_0^\infty y^{-\nu-1}e^{-y-z^2/(4y)}\,dy$
(with $z=\lambda r$) gives (2.11).  For $\lambda=0$, put $w=r^2/(4u)$; then $u=r^2/(4w)$ and $u^{-\nu-1}du=(r^2/4)^{-\nu}w^{\nu-1}dw$, so
$$
J_{\beta,d}(0,r)=(4\pi)^{-d/2}(r^2/4)^{-\nu}\Gamma(\nu)
 =2^{2\beta}\pi^{-d/2}\Gamma\!\left(\frac d2+\beta\right)r^{-d-2\beta}.
\square
$$

### Lemma 2.3 (all-order Bessel asymptotics with rigorous remainder)

For every real $\nu$, every integer $N\ge0$ and $z\ge1$,
$$
K_\nu(z)=\sqrt{\frac{\pi}{2z}}\,e^{-z}
\left[\sum_{n=0}^{N-1}a_n(\nu)z^{-n}+O_{\nu,N}(z^{-N})\right],
\tag{2.13}
$$
where $a_n$ is defined by (0.5), and the constant in $O_{\nu,N}$ is independent of $z\ge1$.

**Proof.**  Set $w=\sinh(v/2)$ in (1.2).  Then $\cosh v=1+2w^2$, $v=2\operatorname{arsinh}w$, $dv=2(1+w^2)^{-1/2}dw$, and hence
$$
K_\nu(z)=2e^{-z}\int_0^\infty e^{-2zw^2}h_\nu(w)\,dw,
\qquad
h_\nu(w):=\frac{\cosh(2\nu\operatorname{arsinh}w)}{\sqrt{1+w^2}}.
\tag{2.14}
$$
The function $h_\nu$ is even and real analytic on the disk $|w|<1$.  We claim that its Taylor coefficients satisfy
$$
h_\nu(w)=\sum_{m=0}^{\infty}c_m(\nu)w^{2m},
\qquad
c_m(\nu)=\frac{\prod_{j=1}^{m}\bigl(4\nu^2-(2j-1)^2\bigr)}{(2m)!}.
\tag{2.15}
$$
Indeed, $f_\nu(w):=\cosh(2\nu\operatorname{arsinh}w)$ satisfies
$(1+w^2)f_\nu''+wf_\nu'-4\nu^2f_\nu=0$ (differentiate $g(u)=\cosh(2\nu u)$, $w=\sinh u$).  Substituting $f_\nu=\sqrt{1+w^2}\,h_\nu$ gives
$$
(1+w^2)h_\nu''+3w h_\nu'+(1-4\nu^2)h_\nu=0.
\tag{2.16}
$$
Inserting $h_\nu=\sum c_mw^{2m}$ into (2.16) yields the recurrence
$$
(2m+2)(2m+1)c_{m+1}
 +\bigl((2m+1)^2-4\nu^2\bigr)c_m=0,
$$
whose solution with $c_0=1$ is (2.15).  Comparing (0.5) and (2.15),
$$
a_m(\nu)=\frac{(2m)!}{8^m m!}\,c_m(\nu).
\tag{2.17}
$$

Fix $N$ and put $\delta=\frac12$.  By Taylor's theorem on $[0,\delta]$,
$$
h_\nu(w)=\sum_{m=0}^{N-1}c_m(\nu)w^{2m}+R_N(w),
\qquad |R_N(w)|\le C_{\nu,N}|w|^{2N}\quad (0\le w\le\delta).
\tag{2.18}
$$
For each monomial, using $\int_0^\infty e^{-2zw^2}w^{2m}dw=\frac12(2z)^{-m-1/2}\Gamma(m+\frac12)$, one obtains
$$
2e^{-z}\int_0^\delta e^{-2zw^2}\sum_{m=0}^{N-1}c_m(\nu)w^{2m}\,dw
=\sqrt{\frac{\pi}{2z}}\,e^{-z}
 \sum_{m=0}^{N-1}a_m(\nu)z^{-m}
 +O_{\nu,N}\!\left(\sqrt{\frac{\pi}{2z}}e^{-z}z^{-N}\right),
\tag{2.19}
$$
where (2.17) and $\Gamma(m+\frac12)/\sqrt\pi=(2m)!/(4^m m!)$ were used; replacing $\int_0^\delta$ by $\int_0^\infty$ changes each monomial by an exponentially small amount $O(e^{-2z\delta^2})$, which is absorbed in the displayed remainder.  The remainder in (2.18) contributes at most
$$
2e^{-z}C_{\nu,N}\int_0^\infty e^{-2zw^2}w^{2N}dw
 \le C'_{\nu,N}e^{-z}z^{-N-1/2},
$$
which is of the required relative order $z^{-N}$.

Finally, for $w\ge\delta$ we have $|\operatorname{arsinh}w|\le C(1+\log(2+w))$, hence $|h_\nu(w)|\le C_\nu(1+w)^{2|\nu|}$, and $2w^2\ge w^2+\delta^2$ gives
$$
2e^{-z}\int_\delta^\infty e^{-2zw^2}|h_\nu(w)|\,dw
\le 2C_\nu e^{-z-z\delta^2}\int_0^\infty e^{-zw^2}(1+w)^{2|\nu|}\,dw .
$$
The last integral is $O_{\nu}(1)$ for $z\ge1$ (more precisely $O_\nu(z^{-|\nu|-1/2})$), so the tail is $O_{\nu,N}(e^{-z-z\delta^2})$, which is $o(e^{-z}z^{-N})$ as $z\to\infty$ and is absorbed into the stated remainder.  This proves (2.13). $\square$

### Lemma 2.4 (coefficient identities)

Let $0<s<1$ and $t>0$.

1. Identity (0.2) for $c_k$ holds, with the convention that both sides vanish when $ks\in\mathbb Z_{\ge1}$; in particular $c_1=st/\Gamma(1-s)$.
2. Formula (0.7) for $b_k$ holds, $b_1=1$, and $b_k=0$ whenever $ks\in\mathbb Z_{\ge1}$.
3. At $s=\frac12$, $b_{2j}=0$ and $b_{2j+1}=(-1)^j(\lambda t^2/2)^j/j!$.
4. At $s=\frac12$, for the untempered coefficients of (3.2), $\beta^0_{2j}=0$ and $\beta^0_{2j+1}=(-1)^jt^{2j}\Gamma(\frac{d+1}{2}+j)/(j!\Gamma(\frac{d+1}{2}))$.

**Proof.**  Part 1 uses $\Gamma(1+ks)\sin(\pi ks)=-\pi/\Gamma(-ks)$ (reflection with $z=-ks$); the value at positive integers is zero by both definitions.  Then $c_1=-t/\Gamma(-s)=st/\Gamma(1-s)$ because $\Gamma(1-s)=(-s)\Gamma(-s)$.  For part 2,
$$
\frac{c_k}{c_1}
=\frac{(-1)^k t^{k-1}\Gamma(1-s)}{s\,k!\,\Gamma(-ks)}
=\frac{(-1)^{k+1}t^{k-1}\Gamma(1-s)}{(k-1)!\,\Gamma(1-ks)},
$$
using $s\Gamma(-ks)=-\Gamma(1-ks)/k$.  Multiplying by $(2\lambda)^{(k-1)s}$ proves (0.7).  If $ks\in\mathbb Z_{\ge1}$, then $1-ks\in\mathbb Z_{\le0}$, so $1/\Gamma(1-ks)=0$.  Part 3: for $s=\frac12$ and even $k$, $1-k/2\in\mathbb Z_{\le0}$, giving zero; for $k=2j+1$,
$$
b_{2j+1}
=\frac{\Gamma(\frac12)(2\lambda)^jt^{2j}}
 {(2j)!\,\Gamma(\frac12-j)}
=\frac{\sqrt\pi\,(2\lambda)^jt^{2j}}{(2j)!\bigl((-4)^j j!\sqrt\pi/(2j)!\bigr)}
=\frac{(-1)^j}{j!}\Bigl(\frac{\lambda t^2}{2}\Bigr)^j .
$$
Part 4 follows similarly from (3.2), or by dividing the previous identity by $(2\lambda)^j$ and multiplying by $2^{2j}$; explicitly,
$\beta^0_{2j+1}=(-t^2/4)^j/j!\cdot \Gamma(\frac d2+j+\frac12)/\Gamma(\frac d2+\frac12)
=(-1)^jt^{2j}\Gamma(\frac{d+1}{2}+j)/(j!\Gamma(\frac{d+1}{2}))$. $\square$

---

## 3. Proofs of Theorems 1–3 and the corollaries

### 3.1 Proof of Theorem 1

Fix $M>0$, and choose integers
$$
L:=\left\lceil\frac{M}{s}\right\rceil\ge1,
\qquad
N:=\lfloor M\rfloor+1>M .
\tag{3.5}
$$
Then $Ls\ge M$.  Apply Lemma 2.1 with this $L$:
$$
p_{\lambda,t}(r)
=e^{t\lambda^{2s}}\sum_{k=1}^{L}c_kJ_{ks,d}(\lambda,r)
 +O\!\left(e^{t\lambda^{2s}}J_{(L+1)s,d}(\lambda,r)\right).
\tag{3.6}
$$
By Lemma 2.2, for each $k\ge1$ (with $\nu_k=d/2+ks$),
$$
J_{ks,d}(\lambda,r)
=2(4\pi)^{-d/2}\left(\frac{2\lambda}{r}\right)^{\nu_k}
 K_{\nu_k}(\lambda r).
\tag{3.7}
$$
Inserting Lemma 2.3 with $z=\lambda r$ and $N$ terms gives
$$
J_{ks,d}(\lambda,r)
=D_{ks,d}(\lambda)\,e^{-\lambda r}
 r^{-\frac{d+1}{2}-ks}
 \left[\sum_{n=0}^{N-1}a_n(\nu_k)(\lambda r)^{-n}
       +O_{\nu_k,N}(r^{-N})\right],
\tag{3.8}
$$
where
$$
D_{\beta,d}(\lambda)
 :=2^{\beta+(1-d)/2}\pi^{(1-d)/2}\lambda^{\beta+(d-1)/2}
\tag{3.9}
$$
satisfies $D_{\beta,d}(\lambda)r^{-(d+1)/2-\beta}=$ the leading simplification of (3.7).  Note that for $k=1$,
$$
e^{t\lambda^{2s}}c_1D_{s,d}(\lambda)
 =C_{d,s}(\lambda,t)
\tag{3.10}
$$
by (0.3), (0.8) and (3.9), and that
$$
\frac{D_{ks,d}(\lambda)}{D_{s,d}(\lambda)}=(2\lambda)^{(k-1)s}.
\tag{3.11}
$$
Hence, for $1\le k\le L$,
$$
\frac{e^{t\lambda^{2s}}c_kJ_{ks,d}(\lambda,r)}
 {C_{d,s}(\lambda,t)e^{-\lambda r}r^{-\frac{d+1}{2}-s}}
=
b_k r^{-(k-1)s}
 \left[\sum_{n=0}^{N-1}a_n(\nu_k)(\lambda r)^{-n}
       +O_{\nu_k,N}(r^{-N})\right],
\tag{3.12}
$$
by (0.7), (3.10), (3.11).  For $1\le k\le L$, the remainder in (3.12) is $O(r^{-(k-1)s-N})=O(r^{-N})\subset O(r^{-M})$ because $N>M$ and $(k-1)s\ge0$.  The truncation remainder in (3.6), divided by the leading $C_{d,s}(\lambda,t)e^{-\lambda r}r^{-(d+1)/2-s}$, is
$$
O\!\left(
\frac{J_{(L+1)s,d}(\lambda,r)}
 {D_{s,d}(\lambda)e^{-\lambda r}r^{-\frac{d+1}{2}-s}}
\right)
=O\!\left((2\lambda)^{Ls}r^{-Ls}\right)
=O(r^{-Ls})\subset O(r^{-M}),
\tag{3.13}
$$
using (3.8) with $k=L+1$, $n=0$ (the bracket has bounded leading term) and $Ls\ge M$.

It remains to drop from the finite double sum over $1\le k\le L$, $0\le n\le N-1$ the pairs with $(k-1)s+n\ge M$.  Each such term has modulus at most $C r^{-(k-1)s-n}\le C r^{-M}$, because $r\ge1$ eventually; the number of dropped pairs is finite.  The retained pairs are exactly those in the sum in (1.1): if $(k-1)s+n<M$, then $n<M<N$ and $(k-1)s<M\le Ls$, so $k\le L$.  This proves (1.1). $\square$

### 3.2 Proof of Theorem 2 and the explicit coefficients

Assume $s=\frac12$.  By Lemma 2.4(3), only odd $k$ survive and $b_{2j+1}=(-1)^j(\lambda t^2/2)^j/j!$.  For the pair $(k,n)=(2j+1,m)$, the weight is $(k-1)s+n=j+m$.  Thus grouping the sets $\{(k,n):(k-1)s+n<M\}$ of (1.1) by the total weight $n_{\mathrm{tot}}=j+m$, every pair with $j+m=n$ has coefficient
$b_{2j+1}a_m(\nu_{2j+1})(\lambda r)^{-m}r^{-j}$.  Thus, for fixed total weight $n$, the sum of all terms with $j+m=n$ equals
$$
\sum_{j=0}^{n}b_{2j+1}a_{n-j}(\nu_{2j+1})(\lambda r)^{-(n-j)}r^{-j}
=\left[\sum_{j=0}^{n}b_{2j+1}a_{n-j}(\nu_{2j+1})\lambda^{-(n-j)}\right]r^{-n},
$$
which is (2.3).  Taking a real $M>N$ in (1.1) collects all $0\le n\le N-1$ and gives (2.2).  Substituting $a_0=1$ and the values (0.6) gives:
* $n=1$: $E_1=a_1(\frac{d+1}{2})\lambda^{-1}+b_3
 =\frac{(d+1)^2-1}{8\lambda}-\frac{\lambda t^2}{2}
 =\frac{d(d+2)}{8\lambda}-\frac{\lambda t^2}{2}$;
* $n=2$:
  $$
  E_2=a_2\!\Bigl(\frac{d+1}{2}\Bigr)\lambda^{-2}
      +b_3a_1\!\Bigl(\frac{d+3}{2}\Bigr)\lambda^{-1}+b_5
  =\frac{d(d+2)(d+4)(d-2)}{128\lambda^2}
   -\frac{(d+2)(d+4)t^2}{16}
   +\frac{\lambda^2t^4}{8};
  $$
* $n=3$: using $b_3=-\lambda t^2/2$, $b_5=\lambda^2t^4/8$, $b_7=-\lambda^3t^6/48$ and (0.6) gives (2.6) after simplification. $\square$

### 3.3 Proof of Theorem 3 and Corollary 3.1

Fix $K\ge1$ and apply Lemma 2.1 with $L=K$:
$$
p_{0,t}(r)=\sum_{k=1}^{K}c_kJ_{ks,d}(0,r)
 +O\!\left(J_{(K+1)s,d}(0,r)\right).
\tag{3.14}
$$
By Lemma 2.2(2),
$$
J_{ks,d}(0,r)=2^{2ks}\pi^{-d/2}\Gamma\!\left(\frac d2+ks\right)r^{-d-2ks}.
\tag{3.15}
$$
The $k=1$ term equals $C^0_{d,s}(t)r^{-d-2s}$ by (0.3), (0.9) and (3.15).  For general $k\ge1$,
$$
\frac{c_kJ_{ks,d}(0,r)}{c_1J_{s,d}(0,r)}
=\beta_k^0\,r^{-2(k-1)s},
$$
with $\beta_k^0$ from (3.2); for $k=1$ this gives $\beta_1^0=1$.  The remainder satisfies
$$
\frac{J_{(K+1)s,d}(0,r)}{C^0_{d,s}(t)r^{-d-2s}}
=O\!\left(r^{-2Ks}\right),
\tag{3.16}
$$
which proves (3.1).

For $s=\frac12$, Lemma 2.4(4) gives (3.3).  Taking $K=6$ in (3.1) (so $2Ks=6$ and the even coefficients vanish) yields
$$
p_{0,t}(r)=C^0_{d,1/2}(t)r^{-d-1}
\left[1+\beta^0_3r^{-2}+\beta^0_5r^{-4}+O(r^{-6})\right],
$$
and $\beta^0_3=-\frac{(d+1)t^2}{2}$, $\beta^0_5=\frac{(d+1)(d+3)t^4}{8}$ by (3.3).  This is (3.4). $\square$

---

## 4. Consistency with the archived exact $s=\frac12$ kernels

At $s=\frac12$ the archived exact formula **[A4]**, (1.1a), reads
$$
p_{\lambda,t}(r)
=e^{\lambda t}\frac{t}{\sqrt\pi(4\pi)^{d/2}}
 \left(\frac{2\lambda}{R}\right)^{\nu}K_\nu(\lambda R),
\qquad R=\sqrt{r^2+t^2},\quad \nu=\frac{d+1}{2}.
\tag{4.1}
$$
Writing $R=r\sqrt{1+t^2/r^2}=r+\frac{t^2}{2r}-\frac{t^4}{8r^3}+O(r^{-5})$ and using Lemma 2.3 for $K_\nu(\lambda R)$ yields, after expanding $(r/R)^{(d+1)/2}$ and $e^{-\lambda(R-r)}$, precisely the coefficients (2.4)–(2.6).  This is checked symbolically and numerically in `verify.py`.  Likewise, the archived untempered exact formula **[A4]**, (1.1b),
$$
p_{0,t}(r)=\frac{\Gamma(\nu)}{\pi^{\nu}}\frac{t}{(t^2+r^2)^\nu},
\tag{4.2}
$$
gives $p_{0,t}(r)=\pi^{-\nu}\Gamma(\nu)t\,r^{-2\nu}(1+t^2/r^2)^{-\nu}$ with $2\nu=d+1$.  Since $(1+x)^{-\nu}=\sum_{j\ge0}(-1)^j\binom{\nu+j-1}{j}x^j$ and $\binom{\nu+j-1}{j}=\Gamma(\nu+j)/(j!\Gamma(\nu))$, its Taylor coefficients are exactly (3.3)–(3.4).

The archived second-order Theorem 1(2) of `smy53rnyl/m6` is recovered from (2.4) (the coefficient $E_1=D_d(\lambda,t)$), and its Theorem 2(2) is the first two terms of (3.4).  Thus no archived statement is reproved as new; the new content is the all-order laws (1.1), (2.2)–(2.3), (3.1)–(3.2) and the explicit third-order coefficients (2.5)–(2.6) and fourth-order untempered term in (3.4).

---

## 5. Deterministic verification

`verify.py` is deterministic (fixed parameters, no random sampling) and uses `sympy` for symbolic coefficient identities and `mpmath` at high precision for numerical ones.  It verifies:

1. the compact formulas (0.2), (0.3), (0.7), the vanishing at resonances $ks\in\mathbb Z_{\ge1}$, and the parity/closed formulas at $s=\frac12$;
2. the Taylor-coefficient formula (2.15) via its ODE recurrence and equality with (0.5);
3. the Bessel expansion (2.13) through several orders and several $\nu$ against high-precision `besselk`;
4. the exact monomial integral (2.11)–(2.12) against direct quadrature for representative parameters;
5. the tempered all-order theorem (1.1) for $d=1,2,3$, several $s$ (including the resonances $s=\frac13,\frac12,\frac23$), several $\lambda,t$ and large $r$, extracting the predicted remainder weight $r^{-M}$;
6. the explicit coefficients (2.4)–(2.6) both from (2.3) and from the exact archived $s=\frac12$ formula (4.1);
7. the untempered theorem (3.1) and the $s=\frac12$ expansion (3.4) against the exact formula (4.2) and truncated Pollard evaluations.

The saved output `verify_output.txt` ends in `ALL CHECKS PASSED`.

---

## 6. Scope, limitations, and what is not claimed

* Theorems 1–3 are pointwise as $r\to\infty$ for fixed $d,s,t,\lambda$ (with $\lambda>0$ in Theorem 1 and $\lambda=0$ in Theorem 3).  No uniformity of the $O$-constants is claimed as $\lambda\downarrow0$, $t\downarrow0$, $t\to\infty$ or $d\to\infty$.
* The theorems are asymptotic expansions truncated at arbitrary finite order; they do not assert convergence of the double series in (1.1) or of the Pollard series after termwise integration.
* The object is the full-space Bessel-tempered operator $(\lambda^2-\Delta)^s-\lambda^{2s}$ and the fractional Laplacian $(-\Delta)^s$ studied in archive Part VI and `smy53rnyl/m6`.  No restricted/bounded-interval kernel, obstacle problem, spectral comparison or nonlinear statement is claimed.
* The archived subordination representation, Pollard series/bounds and archimedean leading coefficients are inputs, not reproved here.  The exact $s=\frac12$ formulas from `smy52eqrp/m4` are used only as an independent consistency check.
* No literature-priority claim is made.
