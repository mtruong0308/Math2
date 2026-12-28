# Exact lateral Borel sums, median resummation and Stokes jump for the Lambert divisor series

**Member:** m5 (direction `d4`, swarm `smy57ytle`).
**Scope.** This note settles one narrow case of the open Borel/Stokes programme left open in archive `swarm_smy4wuytj_m6`: the resonant Lambert case $r=0$, $s=0$. We determine the two lateral Borel sums exactly, identify their median with $L_0(t)-P_{0,0}(t)$, and compute the exponentially small Stokes jump in closed form. General $r,s$ are not treated.

---

## 0. Statement of the result

Let
\[
d(N)=\sum_{n\mid N}1,\qquad
L(t):=L_0(t)=\sum_{N\ge1}d(N)e^{-Nt}=\sum_{n\ge1}\frac1{e^{nt}-1}
\quad(t>0),
\]
and
\[
P(t):=P_{0,0}(t)=\frac1t\Bigl(\log\frac1t+\gamma\Bigr),
\]
where $\gamma$ is Euler's constant. Let $a_N:=4\pi^2N$. For $z>0$ put
\[
E_1(z):=\int_z^\infty\frac{e^{-u}}u\,du,\qquad
\operatorname{Ei}(z):=\operatorname{PV}\!\int_{-\infty}^z\frac{e^{u}}u\,du,
\qquad
f(z):=e^zE_1(z)-e^{-z}\operatorname{Ei}(z).
\]
Let $B(w)$ be the archived Borel transform of the asymptotic series of $L(t)-P(t)$:
\[
B(w)=\sum_{k\ge0}\frac{a_k}{k!}w^k,\qquad
a_k=\frac{(-1)^k}{k!}\zeta(-k)^2,
\qquad |w|<4\pi^2,
\]
continued meromorphically by the archived partial fraction (Proposition 2.9 of archive `swarm_smy4wuytj_m6`)
\[
B(w)=\frac14+2\sum_{N\ge1}d(N)\Bigl(\frac1{w-a_N}+\frac1{w+a_N}\Bigr),
\]
which converges locally uniformly away from the simple poles $\pm a_N$, with residues $2d(N)$.

For $t>0$ define the median integral
\[
\mathcal M(t):=\frac14+\frac2t\sum_{N\ge1}d(N)\,
f\!\left(\frac{a_N}{t}\right),
\]
and the upper/lower lateral Borel sums
\[
S_\pm(t):=\lim_{\varepsilon\downarrow0}\frac1t
\int_0^{\infty e^{\pm i\varepsilon}}e^{-w/t}B(w)\,dw ,
\]
where the limit is taken along the rays $w=r e^{\pm i\varepsilon}$ with $r\in[0,\infty)$.

**Theorem 1 (exact Borel summation and Stokes jump).**
1. For every $t>0$, the series defining $\mathcal M(t)$ converges absolutely, and
   \[
   \boxed{\ \mathcal M(t)=L(t)-P(t)\ }.
   \]
   Equivalently,
   \[
   L(t)-P(t)=\frac14+\frac2t\sum_{N\ge1}d(N)
   \left[e^{a_N/t}E_1\!\left(\frac{a_N}{t}\right)
   -e^{-a_N/t}\operatorname{Ei}\!\left(\frac{a_N}{t}\right)\right].
   \tag{1.1}
   \]
2. Both lateral limits $S_\pm(t)$ exist and
   \[
   S_\pm(t)=L(t)-P(t)\mp\frac{2\pi i}{t}\,L\!\left(\frac{4\pi^2}{t}\right).
   \tag{1.2}
   \]
   In particular their median and jump are
   \[
   \frac{S_+(t)+S_-(t)}2=L(t)-P(t),\qquad
   \boxed{\ S_+(t)-S_-(t)=-\frac{4\pi i}{t}\,L\!\left(\frac{4\pi^2}{t}\right)\ }.
   \tag{1.3}
   \]
3. Explicitly, with $a_N=4\pi^2N$,
   \[
   S_\pm(t)=\frac14+\frac2t\sum_{N\ge1}d(N)
   \left[e^{a_N/t}E_1\!\left(\frac{a_N}{t}\right)
   -e^{-a_N/t}\operatorname{Ei}\!\left(\frac{a_N}{t}\right)
   \mp i\pi e^{-a_N/t}\right].
   \tag{1.4}
   \]
4. The jump is nonzero for every $t>0$ and is exponentially small:
   \[
   L\!\left(\frac{4\pi^2}{t}\right)=e^{-4\pi^2/t}\bigl(1+O(e^{-4\pi^2/t})\bigr)
   \qquad(t\to0^+),
   \]
   while all three quantities have the same asymptotic expansion to all orders,
   \[
   \mathcal M(t),\ \operatorname{Re}S_\pm(t)
   \sim \frac14-\frac{t}{144}-\frac{t^3}{86400}-\cdots
   \qquad(t\to0^+).
   \tag{1.5}
   \]
   Thus (1.1) and (1.3) give an exact median-resummation formula and an exact Stokes constant $4\pi$ for the resonant Lambert case.

---

## 1. Recalled archived inputs

We use only the following archived facts (see `sources.md` for exact locations).

**(R1) Archived Mellin representation.** For $\operatorname{Re}z>1$,
\[
\int_0^\infty t^{z-1}L(t)\,dt=\Gamma(z)\zeta(z)^2.
\tag{1.6}
\]
Consequently, for $c>1$,
\[
L(t)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}\Gamma(s)\zeta(s)^2t^{-s}\,ds.
\tag{1.7}
\]

**(R2) Archived cusp expansion.** With $P(t)=t^{-1}(\log(1/t)+\gamma)$,
\[
L(t)=P(t)+\frac14-\frac{t}{144}-\frac{t^3}{86400}+O(t^5)
\qquad(t\to0^+),
\tag{1.8}
\]
i.e. $L(t)-P(t)-\tfrac14=O(t)$.

**(R3) Archived partial fraction of the Borel transform.** The Taylor series
$B(w)=\sum_{k\ge0}\frac{(-1)^k}{(k!)^2}\zeta(-k)^2w^k$ has radius $4\pi^2$ and its meromorphic continuation is
\[
B(w)=\frac14+2\sum_{N\ge1}d(N)
\Bigl(\frac1{w-4\pi^2N}+\frac1{w+4\pi^2N}\Bigr),
\tag{1.9}
\]
locally uniformly for $w\notin 4\pi^2\mathbb Z\setminus\{0\}$; in particular the poles at $\pm4\pi^2N$ are simple with residue $2d(N)$. These are Proposition 2.9 and formula (2.18) of archive `swarm_smy4wuytj_m6`, together with Theorem 3.1 of archive `swarm_smy4v4gqj_m6`.

---

## 2. The auxiliary function $f$ and its Mellin transform

**Lemma 2.1.** Let $f(z)=e^zE_1(z)-e^{-z}\operatorname{Ei}(z)$ for $z>0$.
1. For every $z>0$,
   \[
   f(z)=\operatorname{PV}\!\int_0^\infty e^{-zt}\,
   \Bigl(\frac1{1+t}+\frac1{t-1}\Bigr)\,dt
   =\operatorname{PV}\!\int_0^\infty e^{-zt}\frac{2t}{t^2-1}\,dt.
   \tag{2.1}
   \]
2. $f$ is real analytic on $(0,\infty)$, and
   \[
   f(z)=-2(\log z+\gamma)+O(z|\log z|)\quad(z\to0^+),\qquad
   f(z)=-\frac2{z^2}+O(z^{-4})\quad(z\to\infty).
   \tag{2.2}
   \]
   In particular, for an absolute constant $C<\infty$,
   \[
   |f(z)|\le C\,\frac{1+|\log z|}{1+z^2}\qquad(z>0).
   \tag{2.3}
   \]
3. For $-1<\operatorname{Re}\lambda<1$,
   \[
   \boxed{\ J(\lambda):=\int_0^\infty z^{-\lambda}f(z)\,dz
   =\pi\tan\!\Bigl(\frac{\pi\lambda}{2}\Bigr)\Gamma(1-\lambda)\ }.
   \tag{2.4}
   \]

*Proof.*
1. The first identity is standard: substituting $u=1+t$ in the definition of $E_1$ gives
$e^zE_1(z)=\int_0^\infty e^{-zt}/(1+t)\,dt$. For the second term, put
\[
g(z):=\operatorname{PV}\!\int_0^\infty\frac{e^{-zt}}{t-1}\,dt\qquad(z>0).
\]
Differentiation under the integral (the principal value is locally uniform in $z$) gives
\[
g'(z)=-\operatorname{PV}\!\int_0^\infty\frac{t e^{-zt}}{t-1}\,dt
=-\frac1z-g(z),
\]
so $g'+g=-1/z$. The same differential equation is satisfied by
$h(z):=-e^{-z}\operatorname{Ei}(z)$ (use
$\operatorname{Ei}'(z)=e^z/z$), and both $g$ and $h$ are $O(1/z)$ as $z\to\infty$
(the first from the definition of the principal value, the second from
$\operatorname{Ei}(z)\sim e^z/z$). Hence $g-h$ solves $y'+y=0$ and tends to $0$,
so $g=h$. Adding the two representations yields (2.1).
2. The expansion at $z\to0^+$ follows from
$E_1(z)=-\gamma-\log z+O(z)$ and
$\operatorname{Ei}(z)=\gamma+\log z+O(z)$. At $z\to\infty$, expanding
$2t/(t^2-1)=-2\sum_{m\ge1}t^{2m-1}$ in (2.1) and using
$\int_0^\infty e^{-zt}t^{2m-1}dt=(2m-1)!/z^{2m}$ gives the stated asymptotic
series; keeping the first term and estimating the remainder gives
$f(z)=-2/z^2+O(z^{-4})$. The bound (2.3) is then immediate (enlarge $C$ if necessary).
3. For $-1<\operatorname{Re}\lambda<1$, insert (2.1) and use
\[
\int_0^\infty z^{-\lambda}e^{-tz}\,dz=\Gamma(1-\lambda)t^{\lambda-1}
\qquad(t>0).
\]
A standard principal-value Fubini argument (replace $(t-1)^{-1}$ by
$(t-1)/((t-1)^2+\delta^2)$, apply Fubini, and let $\delta\downarrow0$) gives
\[
J(\lambda)=2\Gamma(1-\lambda)\operatorname{PV}\!\int_0^\infty\frac{t^\lambda}{t^2-1}\,dt.
\]
With $y=t^2$ the remaining integral is
$\frac12\operatorname{PV}\int_0^\infty \frac{y^{a-1}}{y-1}dy$ with
$a=(\lambda+1)/2\in(0,1)$. Using the classical principal value
$\operatorname{PV}\int_0^\infty\frac{y^{a-1}}{1-y}dy=\pi\cot(\pi a)$
gives
\[
\operatorname{PV}\!\int_0^\infty\frac{t^\lambda}{t^2-1}\,dt
=-\frac{\pi}{2}\cot\!\Bigl(\frac{\pi(\lambda+1)}2\Bigr)
=\frac{\pi}{2}\tan\!\Bigl(\frac{\pi\lambda}{2}\Bigr),
\]
which proves (2.4). $\square$

---

## 3. The Mellin transforms of $\mathcal M-\tfrac14$ and $L-P-\tfrac14$

**Lemma 3.1.** For $-1<\operatorname{Re}z<0$,
\[
\int_0^\infty t^{z-1}\Bigl(\mathcal M(t)-\frac14\Bigr)\,dt
=\Gamma(z)\zeta(z)^2.
\tag{3.1}
\]

*Proof.* From the definition of $\mathcal M$,
\[
\mathcal M(t)-\frac14=\frac2t\sum_{N\ge1}d(N)f\!\left(\frac{a_N}{t}\right).
\tag{3.2}
\]
The series converges absolutely for every $t>0$ by (2.3) and
$\sum_N d(N)N^{-2}=\zeta(2)^2<\infty$, and locally uniformly on $(0,\infty)$.
For $-1<\sigma<0$ a substitution $u=a_N/t$ gives
\[
\int_0^\infty t^{\sigma-1}\frac2t\left|f\!\left(\frac{a_N}{t}\right)\right|dt
=2a_N^{\sigma-1}\int_0^\infty u^{-\sigma}|f(u)|\,du<\infty
\]
by (2.3) (near $u=0$ the logarithmic singularity is integrable since
$\sigma>-1$; at infinity $u^{-\sigma-2}$ is integrable since $\sigma<0<1$).
Moreover $\sum_Nd(N)a_N^{\sigma-1}<\infty$ because $\sigma-1<-1$.
Hence termwise integration is justified, and using (2.4) with $\lambda=z$,
\[
\begin{aligned}
\int_0^\infty t^{z-1}\Bigl(\mathcal M(t)-\frac14\Bigr)dt
&=2\sum_{N\ge1}d(N)a_N^{z-1}J(z)\\
&=2\pi\tan\!\Bigl(\frac{\pi z}{2}\Bigr)\Gamma(1-z)
(4\pi^2)^{z-1}\sum_{N\ge1}d(N)N^{z-1}\\
&=2\pi\tan\!\Bigl(\frac{\pi z}{2}\Bigr)\Gamma(1-z)
(4\pi^2)^{z-1}\zeta(1-z)^2,
\end{aligned}
\]
since $\sum_Nd(N)N^{z-1}=\zeta(1-z)^2$ absolutely for $\operatorname{Re}z<0$.
The functional equation
$\zeta(w)=2^w\pi^{w-1}\sin(\pi w/2)\Gamma(1-w)\zeta(1-w)$, applied twice,
yields
\[
\Gamma(z)\zeta(z)^2
=2\pi\tan\!\Bigl(\frac{\pi z}{2}\Bigr)\Gamma(1-z)
(4\pi^2)^{z-1}\zeta(1-z)^2.
\tag{3.3}
\]
This proves (3.1). $\square$

**Lemma 3.2.** Put $G(t):=L(t)-P(t)$. For $-1<\operatorname{Re}z<0$,
\[
\int_0^\infty t^{z-1}\Bigl(G(t)-\frac14\Bigr)\,dt
=\Gamma(z)\zeta(z)^2.
\tag{3.4}
\]

*Proof.* Start from the archived inverse Mellin representation (1.7) with $c>1$ and
shift the contour to a line $0<c_0<1$. The only singularity crossed is the
double pole of $\Gamma(s)\zeta(s)^2t^{-s}$ at $s=1$; its residue is
\[
\operatorname*{Res}_{s=1}\Gamma(s)\zeta(s)^2t^{-s}
=\frac1t\Bigl(\log\frac1t+\gamma\Bigr)=P(t)
\]
(using $\zeta(1+w)^2=w^{-2}+2\gamma w^{-1}+O(1)$ and
$\Gamma(1+w)=1-\gamma w+O(w^2)$). Hence, for $0<c_0<1$,
\[
G(t)=\frac1{2\pi i}\int_{c_0-i\infty}^{c_0+i\infty}
\Gamma(s)\zeta(s)^2t^{-s}\,ds.
\tag{3.5}
\]
Now shift once more to a line $c_1\in(-1,0)$. The only pole crossed is the
simple pole at $s=0$, whose residue is
$\operatorname{Res}_{s=0}\Gamma(s)\cdot\zeta(0)^2=\frac14$.
Thus
\[
G(t)-\frac14=\frac1{2\pi i}\int_{c_1-i\infty}^{c_1+i\infty}
\Gamma(s)\zeta(s)^2t^{-s}\,ds,\qquad -1<c_1<0.
\tag{3.6}
\]
On every vertical line in $-1<\operatorname{Re}s<0$, Stirling's formula and the
polynomial growth of $\zeta$ give $\Gamma(s)\zeta(s)^2\in L^1(\mathbb R)$ in the
imaginary direction. Also $G(t)-\frac14=O(t)$ as $t\to0^+$ by (1.8), and
$G(t)-\frac14\to-\frac14$ as $t\to\infty$ (since $L(t)\to0$ and $P(t)\to0$).
Hence the standard Mellin inversion theorem applies to (3.6)
in the strip $-1<\operatorname{Re}z<0$, and gives (3.4). $\square$

---

## 4. Proof of the exact median identity

We prove (1.1) by Mellin uniqueness.

**Step 1: local integrability.** From (2.3) and $a_N=4\pi^2N$, as $t\to0^+$
(so $a_N/t\ge1$ for all $N$ and $t\le1$),
\[
\left|\mathcal M(t)-\frac14\right|
\le \frac2t\sum_{N\ge1}d(N)\,\frac{C}{1+(a_N/t)^2}
\le \frac{2Ct}{16\pi^4}\sum_{N\ge1}\frac{d(N)}{N^2}
=O(t).
\tag{4.1}
\]
As $t\to\infty$ we claim the weaker bound
\[
\mathcal M(t)-\frac14=O((\log t)^2)\qquad(t\ge2).
\tag{4.2}
\]
Indeed, writing $T=t/(4\pi^2)\ge1$ and using (2.3),
\[
\left|\mathcal M(t)-\frac14\right|
\le \frac{2C}{t}\sum_{N\ge1}d(N)\,
\frac{T^2(1+|\log(N/T)|)}{T^2+N^2}
=\frac{2CT^2}{t}\sum_{N\ge1}d(N)\frac{1+|\log(N/T)|}{T^2+N^2}.
\]
For $N\le T$, the sum is at most
$T^{-2}\sum_{N\le T}d(N)(1+\log(T/N))$.
Using $\sum_{N\le X}d(N)=\sum_{m\le X}\lfloor X/m\rfloor\le X(1+\log X)$
and partial summation,
\[
\sum_{N\le T}d(N)\log\frac TN=O(T\log T).
\]
For $N>T$, partial summation from the same divisor bound gives
\[
\sum_{N>T}d(N)\frac{1+\log(N/T)}{(T+N)^2}
\le\sum_{N>T}\frac{d(N)(1+\log(N/T))}{N^2}
=O\!\left(\frac{\log T}{T}\right).
\]
Multiplying by $T^2/t=T/(4\pi^2)$ yields (4.2). In particular both
$\mathcal M(t)-\frac14$ and $G(t)-\frac14$ belong to
$L^1((0,\infty),t^{-3/2}dt)$ and are continuous on $(0,\infty)$; by
Lemmas 3.1 and 3.2 their Mellin transforms coincide on the whole line
$\operatorname{Re}z=-\tfrac12$:
\[
\int_0^\infty t^{-3/2+iy}\Bigl(\mathcal M(t)-\frac14\Bigr)dt
=\Gamma\!\left(-\frac12+iy\right)\zeta\!\left(-\frac12+iy\right)^2
=\int_0^\infty t^{-3/2+iy}\Bigl(G(t)-\frac14\Bigr)dt .
\]
**Step 2: Mellin uniqueness.** Put
$F_{\mathcal M}(x):=e^{-x/2}(\mathcal M(e^x)-\frac14)$ and
$F_G(x):=e^{-x/2}(G(e^x)-\frac14)$. Both lie in $L^1(\mathbb R)$. The equality
above says that their Fourier transforms at frequency $y$ are equal for every
$y\in\mathbb R$. By uniqueness of the Fourier transform on $L^1(\mathbb R)$,
$F_{\mathcal M}=F_G$ almost everywhere; by continuity they agree everywhere.
Hence $\mathcal M(t)=G(t)=L(t)-P(t)$ for every $t>0$, proving (1.1). $\square$

**Remark 4.1.** Formula (1.1) is an exact representation of the remainder: the
right-hand side is a convergent sum of exponentially small terms as $t\to0^+$.
For instance the leading term is
$-4t\sum_Nd(N)/(16\pi^4N^2)=-\frac{t}{144}$, in agreement with (1.8).

---

## 5. Lateral Borel sums and the Stokes jump

By (1.9), $B$ is meromorphic on $\mathbb C$ with simple poles at
$\pm a_N$, $a_N=4\pi^2N$, of residue $2d(N)$; away from the poles, for
each fixed $\varepsilon\in(0,\pi)$, (1.9) gives
$B(re^{i\varepsilon})=O_\varepsilon((\log r)^2)$ as $r\to\infty$
(the estimate follows by splitting the sum in (1.9) into
$N\le r/(2a_1)$, the middle range and $N\ge2r/a_1$, and using
$\sum_{N\le X}d(N)=O(X\log X)$). Hence the Laplace integral along
$w=re^{\pm i\varepsilon}$ converges absolutely for every $\varepsilon\ne0$.

For $a>0$ we need the two elementary Poisson-kernel formulas
\[
\operatorname{PV}\!\int_0^\infty\frac{e^{-w/t}}{w-a}\,dw
=-e^{-a/t}\operatorname{Ei}\!\left(\frac at\right),
\qquad
\int_0^\infty\frac{e^{-w/t}}{w+a}\,dw
=e^{a/t}E_1\!\left(\frac at\right).
\tag{5.1}
\]
Indeed, substituting $w=au$ in the first integral gives
$\operatorname{PV}\int_0^\infty e^{-(a/t)u}(u-1)^{-1}du
=-e^{-a/t}\operatorname{Ei}(a/t)$, which is the second representation used
in the proof of Lemma 2.1; the second formula is
$\int_0^\infty e^{-(a/t)u}(u+1)^{-1}du=e^{a/t}E_1(a/t)$.

When the real axis is replaced by the ray $w=r e^{i\varepsilon}$ and
$\varepsilon\downarrow0$, the path passes above the pole $a$; a small
semicircle contributes
\[
\lim_{\delta\downarrow0}\int_{\pi}^{0}
\frac{e^{-(a+\delta e^{i\theta})/t}}{\delta e^{i\theta}}\,
i\delta e^{i\theta}d\theta
=-i\pi e^{-a/t}.
\]
Thus the upper limit equals the principal value minus $i\pi e^{-a/t}$, while
the lower limit equals the principal value plus $i\pi e^{-a/t}$. Applying
this termwise to the locally uniformly convergent partial fraction (1.9)
(the resulting series converges absolutely because $f(a_N/t)=O((t/a_N)^2)$
and $\sum d(N)N^{-2}<\infty$; a truncation plus the bound (2.3) justifies
the interchange) gives
\[
S_\pm(t)=\frac14+\frac2t\sum_{N\ge1}d(N)
\left[e^{a_N/t}E_1\!\left(\frac{a_N}{t}\right)
-e^{-a_N/t}\operatorname{Ei}\!\left(\frac{a_N}{t}\right)
\mp i\pi e^{-a_N/t}\right].
\]
The bracket without the $\mp i\pi$ term is exactly $\mathcal M(t)$ by (1.1),
and
\[
\sum_{N\ge1}d(N)e^{-a_N/t}
=\sum_{N\ge1}d(N)e^{-N(4\pi^2/t)}
=L\!\left(\frac{4\pi^2}{t}\right).
\]
Therefore
\[
S_\pm(t)=L(t)-P(t)\mp\frac{2\pi i}{t}L\!\left(\frac{4\pi^2}{t}\right),
\]
which is (1.2), and the difference is (1.3). Since $d(N)\ge1$, the dual
Lambert series $L(4\pi^2/t)$ is strictly positive for every $t>0$, so the
Stokes jump never vanishes. Its leading behaviour as $t\to0^+$ is
$e^{-4\pi^2/t}$, i.e. it is beyond all orders of the asymptotic series
(1.5). $\square$

---

## 6. Scope, limitations and relation to archived work

* **New content.** The exact identity (1.1) (equivalently, the median
  resummation formula), the exact lateral sums (1.2)/(1.4), and the exact
  Stokes jump (1.3) are proved here for the resonant Lambert case $r=0,s=0$.
  Archive `swarm_smy4wuytj_m6` proved the partial fraction (1.9) and the
  non-summability statement, but explicitly listed the lateral sums, median
  resummation and exact exponentially small Stokes difference as not claimed
  (see its Section 4.3).
* **Not claimed.** We do not treat general $r\ge0$ or complex $s\ne0$, nor
  twisted root-of-unity or Dirichlet-character Lambert series. We make no
  literature-priority claim; (1.1) is an exact classical-type reciprocity
  identity proved here by Mellin inversion. The numerical checks in
  `verify.py` verify the identities and constants to high precision but are
  not a substitute for the proofs.
